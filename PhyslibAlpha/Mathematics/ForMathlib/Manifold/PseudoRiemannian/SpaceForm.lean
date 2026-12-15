/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.ExistUnique
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.QuadraticForm
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.LocalDiffeomorph
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Metric
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Exponential
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Isometry
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.ConstantCurvature

/-!
# Jacobi fields in normal coordinates and the local rigidity of space forms

Let `G` be the exponential map at a point read in a chart (`G(0)` the point, `dG(0) = id`), whose
rays solve the geodesic equations `d²G(y)(y, y) = -Γ(dG(y) y, dG(y) y)` of a metric `g` in the
chart.

## i. Overview

Along the ray `c(t) = G(t v)` with velocity `T = dG(t v) v`, the variation through the rays
`t ↦ G(t (v + s a))` has variation field `J_a(t) = t dG(t v) a`, and its covariant derivative
`∇J = J' + Γ(T, J)` satisfies the **Jacobi equation** `∇∇J = R(T, J) T` in coordinates
(`PseudoRiemannian.hasDerivAt_jacobi`, O'Neill, Lemma 8.3), with
`R(u, w) x = ∂_u Γ(w, x) - ∂_w Γ(u, x) + Γ(u, Γ(w, x)) - Γ(w, Γ(u, x))` the curvature of the chart
(the sign of `CovariantDerivative.curvature`).

For constant curvature `C`, `R(u, w) x = C (g(w, x) u - g(u, x) w)`, the Gram functions
`h = g(J_a, J_b)`, `k = h'` and `m = g(∇J_a, ∇J_b)` solve a closed linear system whose coefficients
are `C`, `q = g₀(v, v)`, `g₀(v, a)` and `g₀(v, b)`, from `(0, 0, g₀(a, b))`, because the Gauss lemma
makes `g(T, J_a) = t g₀(v, a)` linear (`PseudoRiemannian.exists_hasDerivAt_jacobi_gram`). Since
`h(1) = g(dG(v) a, dG(v) b)`, uniqueness of solutions of linear systems
(`ODE_solution_unique_of_mem_Icc_right_of_hasDerivAt`, the initial time being singular for the
formulas) shows that the metric in normal coordinates depends only on `C` and `g₀`
(`PseudoRiemannian.apply_fderiv_fderiv_eq_of_curvature`), null directions `v` included and with no
parallel frame. On manifolds, read through `exp_p` in the chart at `p`
(`CovariantDerivative.IsPseudoLeviCivitaConnection.exists_extChartAt_exp`), this is O'Neill's
Theorem 8.14 for constant curvature: the polar map `exp_p' ∘ L ∘ exp_p⁻¹` of a linear isometry is a
local isometry, and space forms of the same dimension, index and curvature are locally isometric
(Corollary 8.15). Constant curvature is only needed near `p` and `p'`, with the normal ball mapped
into the constant-curvature neighbourhood; the statements for constant curvature everywhere are
corollaries.

**Implementation notes**

O'Neill's Corollary 8.15 is for smooth manifolds of constant curvature; here the manifolds are
`C^(n+2)` with a `C^n` Levi-Civita connection, `3 ≤ n`, and constant curvature is asked only near
`p` and `p'`.

## ii. Key results

* `PseudoRiemannian.hasDerivAt_jacobi`: the **Jacobi equation** in normal coordinates.
* `PseudoRiemannian.exists_hasDerivAt_jacobi_gram`: the Gram system of a constant-curvature metric.
* `PseudoRiemannian.apply_fderiv_fderiv_eq_of_curvature`: constant curvature determines the
  metric in normal coordinates.

In `CovariantDerivative.IsPseudoLeviCivitaConnection`:
* `christoffel_curvature_eq_of_hasConstantCurvatureAt`,
  `christoffel_curvature_eq_of_hasConstantCurvature`: constant curvature in a chart.
* `exists_inner_mfderiv_exp_eq_of_eventually`, `exists_inner_mfderiv_exp_eq`: `exp_p^* g` and
  `(exp_p' ∘ L)^* g'` agree near `0` (O'Neill, Theorem 8.14), for constant curvature near `p`
  and `p'`, or everywhere.
* `exists_isometric_partialDiffeomorph_of_eventually`, `exists_isometric_partialDiffeomorph`: the
  polar map of a linear isometry is a local isometry between points of the same constant
  curvature.
* `exists_isometric_partialDiffeomorph_of_index_eq_of_eventually`,
  `exists_isometric_partialDiffeomorph_of_index_eq`: points of the same dimension, index and
  constant curvature have isometric neighbourhoods (O'Neill, Corollary 8.15).

## iii. Table of contents

- A. Jacobi fields in normal coordinates and the local rigidity of space forms
- B. Space forms in normal coordinates

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Lemma 8.3, Definition 8.12, Theorem 8.14 and Corollary 8.15.
-/

/-!
## A. Jacobi fields in normal coordinates and the local rigidity of space forms
-/
open Set Filter Metric ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

public section

/-- **The Jacobi equation in normal coordinates**: along the ray `c(t) = G(t v)`, with velocity
`T = dG(t v) v`, the variation field `J = t dG(t v) a` of the rays through `v + s a` has covariant
derivative `∇J = J' + Γ(T, J)`, `J' = dG(t v) a + t d²G(t v)(v, a)`, and `∇∇J = R(T, J) T` for
`t ≠ 0` with `t v` in the ball, where
`R(u, w) x = ∂_u Γ(w, x) - ∂_w Γ(u, x) + Γ(u, Γ(w, x)) - Γ(w, Γ(u, x))`. It is the derivative
across rays of the geodesic equations of the rays. -/
lemma hasDerivAt_jacobi {g : V → V →L[ℝ] V →L[ℝ] ℝ} {G : V → V} {r : ℝ} {U : Set V}
    (hG : ContDiffOn ℝ 3 G (ball 0 r)) (hU : IsOpen U) (hGU : ∀ y ∈ ball (0 : V) r, G y ∈ U)
    (hg : ContDiffOn ℝ 2 g U) (hgs : ∀ z ∈ U, ∀ u w, g z u w = g z w u)
    (hgi : ∀ z ∈ U, (g z).IsInvertible)
    (hray : ∀ y ∈ ball (0 : V) r, fderiv ℝ (fderiv ℝ G) y y y =
      -christoffel g (G y) (fderiv ℝ G y y) (fderiv ℝ G y y))
    {v : V} (a : V) {t : ℝ} (ht : t ≠ 0) (hy : t • v ∈ ball (0 : V) r) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (t • v) a + t • fderiv ℝ (fderiv ℝ G) (t • v) v a +
        christoffel g (G (t • v)) (fderiv ℝ G (t • v) v) (t • fderiv ℝ G (t • v) a))
      (fderiv ℝ (christoffel g) (G (t • v)) (fderiv ℝ G (t • v) v) (t • fderiv ℝ G (t • v) a)
          (fderiv ℝ G (t • v) v) -
        fderiv ℝ (christoffel g) (G (t • v)) (t • fderiv ℝ G (t • v) a) (fderiv ℝ G (t • v) v)
          (fderiv ℝ G (t • v) v) +
        christoffel g (G (t • v)) (fderiv ℝ G (t • v) v)
          (christoffel g (G (t • v)) (t • fderiv ℝ G (t • v) a) (fderiv ℝ G (t • v) v)) -
        christoffel g (G (t • v)) (t • fderiv ℝ G (t • v) a)
          (christoffel g (G (t • v)) (fderiv ℝ G (t • v) v) (fderiv ℝ G (t • v) v)) -
        christoffel g (G (t • v)) (fderiv ℝ G (t • v) v)
          (fderiv ℝ G (t • v) a + t • fderiv ℝ (fderiv ℝ G) (t • v) v a +
            christoffel g (G (t • v)) (fderiv ℝ G (t • v) v) (t • fderiv ℝ G (t • v) a))) t := by
  set Γ := christoffel g with hΓdef
  have hBo : IsOpen (ball (0 : V) r) := isOpen_ball
  set y := t • v with hydef
  set z := G y with hzdef
  -- regularity
  have hΓC : ContDiffOn ℝ 1 Γ U := contDiffOn_christoffel (n := 1) hU hg hgi
  have hzU : z ∈ U := hGU y hy
  have hΓd : HasFDerivAt Γ (fderiv ℝ Γ z) z :=
    ((hΓC.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero).hasFDerivAt
  have hG3 : ContDiffAt ℝ 3 G y := hG.contDiffAt (hBo.mem_nhds hy)
  have hD1 : HasFDerivAt G (fderiv ℝ G y) y :=
    (hG3.differentiableAt (by norm_num)).hasFDerivAt
  have hD2c : ContDiffAt ℝ 2 (fderiv ℝ G) y := hG3.fderiv_right (m := 2) (by norm_num)
  have hD2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) y) y :=
    (hD2c.differentiableAt (by norm_num)).hasFDerivAt
  have hD3 : HasFDerivAt (fderiv ℝ (fderiv ℝ G)) (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y) y :=
    ((hD2c.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  -- derivatives along the ray
  have hline : HasDerivAt (fun s : ℝ ↦ s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have hc : HasDerivAt (fun s : ℝ ↦ G (s • v)) (fderiv ℝ G y v) t :=
    HasFDerivAt.comp_hasDerivAt (l := G) (l' := fderiv ℝ G y) t hD1 hline
  have hD1s : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (s • v)) (fderiv ℝ (fderiv ℝ G) y v) t :=
    HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ G) (l' := fderiv ℝ (fderiv ℝ G) y) t hD2 hline
  have hD2s : HasDerivAt (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ G) (s • v))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y v) t :=
    HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ (fderiv ℝ G))
      (l' := fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y) t hD3 hline
  have hT : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (s • v) v) (fderiv ℝ (fderiv ℝ G) y v v) t := by
    simpa using hD1s.clm_apply (hasDerivAt_const t v)
  have hA : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (s • v) a) (fderiv ℝ (fderiv ℝ G) y v a) t := by
    simpa using hD1s.clm_apply (hasDerivAt_const t a)
  have hB : HasDerivAt (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ G) (s • v) v a)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y v v a) t := by
    simpa using (hD2s.clm_apply (hasDerivAt_const t v)).clm_apply (hasDerivAt_const t a)
  have hJ : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ G (s • v) a)
      (fderiv ℝ G y a + t • fderiv ℝ (fderiv ℝ G) y v a) t :=
    ((hasDerivAt_id t).smul hA).congr_deriv (by simp [add_comm, hydef])
  have hJ' : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (s • v) a + s • fderiv ℝ (fderiv ℝ G) (s • v) v a)
      (fderiv ℝ (fderiv ℝ G) y v a + (fderiv ℝ (fderiv ℝ G) y v a +
        t • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y v v a)) t :=
    (hA.add ((hasDerivAt_id t).smul hB)).congr_deriv (by simp [add_comm, hydef])
  have hΓJ := hasDerivAt_apply_apply (g := Γ) hΓd.differentiableAt hc hT hJ
  have hraw := hJ'.add hΓJ
  rw [← hydef, ← hzdef] at hraw
  -- the geodesic equations, differentiated across rays at `y` in the direction `a`
  have hE : fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y a y y + fderiv ℝ (fderiv ℝ G) y a y +
      fderiv ℝ (fderiv ℝ G) y y a +
      (fderiv ℝ Γ z (fderiv ℝ G y a) (fderiv ℝ G y y) (fderiv ℝ G y y) +
        Γ z (fderiv ℝ (fderiv ℝ G) y a y + fderiv ℝ G y a) (fderiv ℝ G y y) +
        Γ z (fderiv ℝ G y y) (fderiv ℝ (fderiv ℝ G) y a y + fderiv ℝ G y a)) = 0 := by
    have hp : HasDerivAt (fun s : ℝ ↦ y + s • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add y
    have e : y + (0 : ℝ) • a = y := by simp
    have hzero : (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ G) (y + s • a) (y + s • a) (y + s • a) +
        Γ (G (y + s • a)) (fderiv ℝ G (y + s • a) (y + s • a))
          (fderiv ℝ G (y + s • a) (y + s • a))) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [hp.continuousAt.preimage_mem_nhds (by rw [e]; exact hBo.mem_nhds hy)]
        with s hs
      rw [hray _ hs, neg_add_cancel]
    have h1 := hasDerivAt_apply_apply (g := fderiv ℝ (fderiv ℝ G))
      (c := fun s : ℝ ↦ y + s • a) (by rw [e]; exact hD3.differentiableAt) hp hp hp
    have hcG : HasDerivAt (fun s : ℝ ↦ G (y + s • a)) (fderiv ℝ G y a) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (l := G) (l' := fderiv ℝ G y) 0 hD1 hp e.symm
    have hdG : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (y + s • a)) (fderiv ℝ (fderiv ℝ G) y a) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (l := fderiv ℝ G) (l' := fderiv ℝ (fderiv ℝ G) y) 0 hD2
        hp e.symm
    have hu : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (y + s • a) (y + s • a))
        (fderiv ℝ (fderiv ℝ G) y a y + fderiv ℝ G y a) 0 := by
      convert hdG.clm_apply hp using 1
      rw [e]
    have h2 := hasDerivAt_apply_apply (g := Γ) (c := fun s : ℝ ↦ G (y + s • a))
      (by rw [e]; exact hΓd.differentiableAt) hcG hu hu
    have h := (h1.add h2).unique ((hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq hzero)
    simpa [e] using h
  -- symmetries
  have hGs := hG3.isSymmSndFDerivAt (by simp; norm_num)
  have hD2s3 := hD2c.isSymmSndFDerivAt (by simp)
  have hgsn (z' : V) (hz' : z' ∈ U) : ∀ᶠ x in 𝓝 z', ∀ u w, g x u w = g x w u := by
    filter_upwards [hU.mem_nhds hz'] with x hx using hgs x hx
  have hΓs (u w : V) : Γ z u w = Γ z w u := christoffel_comm (hgsn z hzU) u w
  have hΓev (u w : V) : (fun x ↦ Γ x u w) =ᶠ[𝓝 z] fun x ↦ Γ x w u := by
    filter_upwards [hU.mem_nhds hzU] with x hx using christoffel_comm (hgsn x hx) u w
  have hPs (h u w : V) : fderiv ℝ Γ z h u w = fderiv ℝ Γ z h w u := by
    rw [fderiv_apply₂ hΓd.differentiableAt, fderiv_apply₂ hΓd.differentiableAt,
      (hΓev u w).fderiv_eq]
  have hD3s (u w x : V) : fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y u w x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y u x w := by
    have hev : (fun y' ↦ fderiv ℝ (fderiv ℝ G) y' w x) =ᶠ[𝓝 y]
        fun y' ↦ fderiv ℝ (fderiv ℝ G) y' x w := by
      filter_upwards [hBo.mem_nhds hy] with y' hy'
      exact (hG.contDiffAt (hBo.mem_nhds hy')).isSymmSndFDerivAt (by simp; norm_num) w x
    rw [fderiv_apply₂ hD3.differentiableAt, fderiv_apply₂ hD3.differentiableAt, hev.fderiv_eq]
  -- the scaled forms of the geodesic equations and of their derivative
  have hR := hray y hy
  rw [hydef] at hR hE
  simp only [map_smul, smul_apply, map_add, add_apply, smul_add] at hR hE
  have hR' : fderiv ℝ (fderiv ℝ G) y v v = -Γ z (fderiv ℝ G y v) (fderiv ℝ G y v) :=
    smul_right_injective V (mul_ne_zero ht ht) (by
      dsimp only
      linear_combination (norm := module) hR)
  have hD3c : fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y a v v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y v v a := by
    rw [hD2s3 a v, hD3s v a v]
  refine hraw.congr_deriv ?_
  rw [hR']
  simp only [map_smul, smul_apply, map_add, map_neg, neg_apply] at hE ⊢
  rw [hD3c, hGs a v, hΓs (fderiv ℝ (fderiv ℝ G) y v a) (fderiv ℝ G y v)] at hE
  rw [hΓs (fderiv ℝ G y a) (fderiv ℝ G y v)] at hE ⊢
  rw [hPs (fderiv ℝ G y v) (fderiv ℝ G y a) (fderiv ℝ G y v),
    hΓs (Γ z (fderiv ℝ G y v) (fderiv ℝ G y v)) (fderiv ℝ G y a)]
  apply smul_right_injective V ht
  dsimp only
  linear_combination (norm := module) hE

/-- The Jacobi system of a constant-curvature metric in normal coordinates. Let `G` be the
exponential map read in a chart, as in `hasDerivAt_jacobi`, with `dG(0) = id`, for a metric `g` of
constant curvature `C`: `R(u, w) x = C (g(w, x) u - g(u, x) w)`. For the Jacobi fields
`J_a = t dG(t v) a`, `J_b`, with covariant derivatives `∇J_a`, `∇J_b`, the Gram functions
`h = g(J_a, J_b)`, `k = g(∇J_a, J_b) + g(J_a, ∇J_b)`, `m = g(∇J_a, ∇J_b)` solve on `(0, 1)` the
linear system `h' = k`, `k' = 2 m + 2 C (t² α β - q h)`, `m' = C (2 t α β - q k)` with
`q = g₀(v, v)`, `α = g₀(v, a)`, `β = g₀(v, b)`, `g₀ = g(G 0)`, from `(0, 0, g₀(a, b))` at `t = 0`,
and `h(1) = g(dG(v) a, dG(v) b)`. The coefficients use the Gauss lemma, `g(T, J_a) = t α`, and
`g(T, ∇J_a) = α`, `g(T, T) = q` along the geodesic `t ↦ G(t v)` with velocity `T`. -/
lemma exists_hasDerivAt_jacobi_gram {g : V → V →L[ℝ] V →L[ℝ] ℝ} {G : V → V} {r C : ℝ}
    {U : Set V} (hG : ContDiffOn ℝ 3 G (ball 0 r)) (hU : IsOpen U)
    (hGU : ∀ y ∈ ball (0 : V) r, G y ∈ U) (hg : ContDiffOn ℝ 2 g U)
    (hgs : ∀ z ∈ U, ∀ u w, g z u w = g z w u) (hgi : ∀ z ∈ U, (g z).IsInvertible)
    (hG0 : fderiv ℝ G 0 = ContinuousLinearMap.id ℝ V)
    (hray : ∀ y ∈ ball (0 : V) r, fderiv ℝ (fderiv ℝ G) y y y =
      -christoffel g (G y) (fderiv ℝ G y y) (fderiv ℝ G y y))
    (hK : ∀ z ∈ U, ∀ u w x, fderiv ℝ (christoffel g) z u w x -
        fderiv ℝ (christoffel g) z w u x + christoffel g z u (christoffel g z w x) -
        christoffel g z w (christoffel g z u x) = C • (g z w x • u - g z u x • w))
    {v : V} (hv : v ∈ ball (0 : V) r) (a b : V) :
    ∃ Φ : ℝ → ℝ × ℝ × ℝ, ContinuousOn Φ (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ ((Φ t).2.1,
        2 * (Φ t).2.2 + 2 * C * (t ^ 2 * (g (G 0) v a * g (G 0) v b) - g (G 0) v v * (Φ t).1),
        C * (2 * t * (g (G 0) v a * g (G 0) v b) - g (G 0) v v * (Φ t).2.1)) t) ∧
      Φ 0 = (0, 0, g (G 0) a b) ∧ (Φ 1).1 = g (G v) (fderiv ℝ G v a) (fderiv ℝ G v b) := by
  set Γ := christoffel g with hΓdef
  have hBo : IsOpen (ball (0 : V) r) := isOpen_ball
  have hΓC : ContDiffOn ℝ 1 Γ U := contDiffOn_christoffel (n := 1) hU hg hgi
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • v ∈ ball (0 : V) r := by
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖v‖ ≤ 1 * ‖v‖ := by gcongr; exact ht.2
      _ < r := by rwa [one_mul]
  have hgsn (z : V) (hz : z ∈ U) : ∀ᶠ x in 𝓝 z, ∀ u w, g x u w = g x w u := by
    filter_upwards [hU.mem_nhds hz] with x hx using hgs x hx
  -- the Gauss lemma along the ray
  have hgauss (s : ℝ) (hs : s • v ∈ ball (0 : V) r) (w : V) :
      s * g (G (s • v)) (fderiv ℝ G (s • v) v) (fderiv ℝ G (s • v) w) = s * g (G 0) v w := by
    have h := apply_fderiv_self_fderiv_eq (hG.of_le (by norm_num))
      (fun y hy ↦ ((hg.contDiffAt (hU.mem_nhds (hGU y hy))).differentiableAt
        (by norm_num)))
      (fun y hy ↦ hgsn _ (hGU y hy)) (fun y hy ↦ hgi _ (hGU y hy)) hG0 hray hs w
    simpa only [map_smul, smul_apply, smul_eq_mul] using h
  -- the Jacobi fields and their covariant derivatives
  set J : V → ℝ → V := fun a t ↦ t • fderiv ℝ G (t • v) a with hJdef
  set D : V → ℝ → V := fun a t ↦ fderiv ℝ G (t • v) a +
    t • fderiv ℝ (fderiv ℝ G) (t • v) v a + Γ (G (t • v)) (fderiv ℝ G (t • v) v) (J a t)
    with hDdef
  refine ⟨fun t ↦ (g (G (t • v)) (J a t) (J b t),
    g (G (t • v)) (D a t) (J b t) + g (G (t • v)) (J a t) (D b t),
    g (G (t • v)) (D a t) (D b t)), ?_, ?_, ?_, ?_⟩
  · -- continuity
    intro t ht
    have hy := hseg t ht
    have hzU := hGU _ hy
    have hG3 : ContDiffAt ℝ 3 G (t • v) := hG.contDiffAt (hBo.mem_nhds hy)
    have h0 : ContinuousAt G (t • v) := hG3.continuousAt
    have h1c : ContDiffAt ℝ 2 (fderiv ℝ G) (t • v) := hG3.fderiv_right (m := 2) (by norm_num)
    have h1 : ContinuousAt (fderiv ℝ G) (t • v) := h1c.continuousAt
    have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ G)) (t • v) :=
      (h1c.fderiv_right (m := 1) (by norm_num)).continuousAt
    have hgc : ContinuousAt g (G (t • v)) := (hg.contDiffAt (hU.mem_nhds hzU)).continuousAt
    have hΓc : ContinuousAt Γ (G (t • v)) := (hΓC.contDiffAt (hU.mem_nhds hzU)).continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    simp only [hJdef, hDdef]
    fun_prop
  · intro t ht
    have hy := hseg t (Ioo_subset_Icc_self ht)
    have ht0 : t ≠ 0 := ht.1.ne'
    have hzU : G (t • v) ∈ U := hGU _ hy
    have hG3 : ContDiffAt ℝ 3 G (t • v) := hG.contDiffAt (hBo.mem_nhds hy)
    have hD1 : HasFDerivAt G (fderiv ℝ G (t • v)) (t • v) :=
      (hG3.differentiableAt (by norm_num)).hasFDerivAt
    have hD2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (t • v)) (t • v) :=
      ((hG3.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    have hc : HasDerivAt (fun s : ℝ ↦ G (s • v)) (fderiv ℝ G (t • v) v) t :=
      HasFDerivAt.comp_hasDerivAt (l := G) (l' := fderiv ℝ G (t • v)) t hD1 hline
    have hD1s : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (s • v))
        (fderiv ℝ (fderiv ℝ G) (t • v) v) t :=
      HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ G) (l' := fderiv ℝ (fderiv ℝ G) (t • v)) t
        hD2 hline
    have hA (w : V) : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (s • v) w)
        (fderiv ℝ (fderiv ℝ G) (t • v) v w) t := by
      simpa using hD1s.clm_apply (hasDerivAt_const t w)
    have hJ (w : V) : HasDerivAt (J w)
        (fderiv ℝ G (t • v) w + t • fderiv ℝ (fderiv ℝ G) (t • v) v w) t :=
      ((hasDerivAt_id t).smul (hA w)).congr_deriv (by simp [add_comm])
    have hDJ (w : V) : fderiv ℝ G (t • v) w + t • fderiv ℝ (fderiv ℝ G) (t • v) v w +
        Γ (G (t • v)) (fderiv ℝ G (t • v) v) (J w t) = D w t := rfl
    -- the Jacobi equation, with constant curvature
    have hD (w : V) : HasDerivAt (D w)
        (C • (g (G (t • v)) (J w t) (fderiv ℝ G (t • v) v) • fderiv ℝ G (t • v) v -
            g (G (t • v)) (fderiv ℝ G (t • v) v) (fderiv ℝ G (t • v) v) • J w t) -
          Γ (G (t • v)) (fderiv ℝ G (t • v) v) (D w t)) t := by
      have h := hasDerivAt_jacobi hG hU hGU hg hgs hgi hray w ht0 hy
      rw [← hΓdef, hK _ hzU] at h
      exact h
    -- the ray is a geodesic: `∇T = 0`
    have hray' : fderiv ℝ (fderiv ℝ G) (t • v) v v =
        -Γ (G (t • v)) (fderiv ℝ G (t • v) v) (fderiv ℝ G (t • v) v) := by
      have h := hray _ hy
      simp only [map_smul, smul_apply, smul_smul, ← smul_neg] at h
      exact smul_right_injective V (mul_ne_zero ht0 ht0) h
    have hT := (hA v).congr_deriv hray'
    -- pairings with the velocity
    have hdg : DifferentiableAt ℝ g (G (t • v)) :=
      (hg.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by norm_num)
    have hTA (w : V) :
        g (G (t • v)) (fderiv ℝ G (t • v) v) (fderiv ℝ G (t • v) w) = g (G 0) v w :=
      mul_left_cancel₀ ht0 (hgauss t hy w)
    have hTJ (w : V) : g (G (t • v)) (fderiv ℝ G (t • v) v) (J w t) = t * g (G 0) v w := by
      simp only [hJdef, map_smul, smul_eq_mul, hTA]
    have hJT (w : V) : g (G (t • v)) (J w t) (fderiv ℝ G (t • v) v) = t * g (G 0) v w := by
      rw [hgs _ hzU, hTJ]
    have hTD (w : V) : g (G (t • v)) (fderiv ℝ G (t • v) v) (D w t) = g (G 0) v w := by
      have h1 := hasDerivAt_apply_apply_christoffel hdg (hgsn _ hzU) (hgi _ hzU) hc hT (hJ w)
      have hev : (fun s : ℝ ↦ g (G (s • v)) (fderiv ℝ G (s • v) v) (J w s)) =ᶠ[𝓝 t]
          fun s ↦ s * g (G 0) v w := by
        filter_upwards [(by fun_prop : Continuous fun s : ℝ ↦ s • v).continuousAt.eventually_mem
          (hBo.mem_nhds hy)] with s hs
        simp only [hJdef, map_smul, smul_eq_mul]
        exact hgauss s hs w
      have h3 := h1.unique (((hasDerivAt_id t).mul_const (g (G 0) v w)).congr_of_eventuallyEq hev)
      rw [neg_add_cancel, map_zero, zero_apply, zero_add, one_mul, hDJ] at h3
      exact h3
    have hDT (w : V) : g (G (t • v)) (D w t) (fderiv ℝ G (t • v) v) = g (G 0) v w := by
      rw [hgs _ hzU, hTD]
    -- the Gram functions
    have hh := hasDerivAt_apply_apply_christoffel hdg (hgsn _ hzU) (hgi _ hzU) hc (hJ a) (hJ b)
    have hk1 := hasDerivAt_apply_apply_christoffel hdg (hgsn _ hzU) (hgi _ hzU) hc (hD a) (hJ b)
    have hk2 := hasDerivAt_apply_apply_christoffel hdg (hgsn _ hzU) (hgi _ hzU) hc (hJ a) (hD b)
    have hm := hasDerivAt_apply_apply_christoffel hdg (hgsn _ hzU) (hgi _ hzU) hc (hD a) (hD b)
    refine (hh.prodMk ((hk1.add hk2).prodMk hm)).congr_deriv ?_
    rw [hDJ a, hDJ b, sub_add_cancel, sub_add_cancel]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hJT, hTJ, hTA]
      ring
    · simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hJT, hTD, hDT, hTA]
      ring
  · simp [hJdef, hDdef, hG0]
  · simp [hJdef]

/-- Constant curvature determines the metric in normal coordinates: let `G`, `G'` be
exponential maps read in charts, as in `exists_hasDerivAt_jacobi_gram`, for metrics `g`, `g'` of
the same constant curvature `C`, and `L` a linear map with `g'(G' 0)(L u, L w) = g(G 0)(u, w)`.
Then `g'(dG'(L v) (L a), dG'(L v) (L b)) = g(dG(v) a, dG(v) b)`: the pullbacks `G'^* g'` along `L`
and `G^* g` agree. Both Gram functions solve the same linear system with the same initial value,
so they agree by uniqueness of solutions; null directions `v` are included. -/
lemma apply_fderiv_fderiv_eq_of_curvature {V' : Type*} [NormedAddCommGroup V']
    [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {g : V → V →L[ℝ] V →L[ℝ] ℝ} {G : V → V}
    {r C : ℝ} {U : Set V} (hG : ContDiffOn ℝ 3 G (ball 0 r)) (hU : IsOpen U)
    (hGU : ∀ y ∈ ball (0 : V) r, G y ∈ U) (hg : ContDiffOn ℝ 2 g U)
    (hgs : ∀ z ∈ U, ∀ u w, g z u w = g z w u) (hgi : ∀ z ∈ U, (g z).IsInvertible)
    (hG0 : fderiv ℝ G 0 = ContinuousLinearMap.id ℝ V)
    (hray : ∀ y ∈ ball (0 : V) r, fderiv ℝ (fderiv ℝ G) y y y =
      -christoffel g (G y) (fderiv ℝ G y y) (fderiv ℝ G y y))
    (hK : ∀ z ∈ U, ∀ u w x, fderiv ℝ (christoffel g) z u w x -
        fderiv ℝ (christoffel g) z w u x + christoffel g z u (christoffel g z w x) -
        christoffel g z w (christoffel g z u x) = C • (g z w x • u - g z u x • w))
    {g' : V' → V' →L[ℝ] V' →L[ℝ] ℝ} {G' : V' → V'} {r' : ℝ} {U' : Set V'}
    (hG' : ContDiffOn ℝ 3 G' (ball 0 r')) (hU' : IsOpen U')
    (hGU' : ∀ y ∈ ball (0 : V') r', G' y ∈ U') (hg' : ContDiffOn ℝ 2 g' U')
    (hgs' : ∀ z ∈ U', ∀ u w, g' z u w = g' z w u) (hgi' : ∀ z ∈ U', (g' z).IsInvertible)
    (hG0' : fderiv ℝ G' 0 = ContinuousLinearMap.id ℝ V')
    (hray' : ∀ y ∈ ball (0 : V') r', fderiv ℝ (fderiv ℝ G') y y y =
      -christoffel g' (G' y) (fderiv ℝ G' y y) (fderiv ℝ G' y y))
    (hK' : ∀ z ∈ U', ∀ u w x, fderiv ℝ (christoffel g') z u w x -
        fderiv ℝ (christoffel g') z w u x + christoffel g' z u (christoffel g' z w x) -
        christoffel g' z w (christoffel g' z u x) = C • (g' z w x • u - g' z u x • w))
    (L : V →ₗ[ℝ] V') (hL : ∀ u w, g' (G' 0) (L u) (L w) = g (G 0) u w)
    {v : V} (hv : v ∈ ball (0 : V) r) (hLv : L v ∈ ball (0 : V') r') (a b : V) :
    g' (G' (L v)) (fderiv ℝ G' (L v) (L a)) (fderiv ℝ G' (L v) (L b)) =
      g (G v) (fderiv ℝ G v a) (fderiv ℝ G v b) := by
  obtain ⟨Φ, hΦc, hΦd, hΦ0, hΦ1⟩ :=
    exists_hasDerivAt_jacobi_gram hG hU hGU hg hgs hgi hG0 hray hK hv a b
  obtain ⟨Ψ, hΨc, hΨd, hΨ0, hΨ1⟩ :=
    exists_hasDerivAt_jacobi_gram hG' hU' hGU' hg' hgs' hgi' hG0' hray' hK' hLv (L a) (L b)
  simp only [hL] at hΨd hΨ0
  rw [← hΦ1, ← hΨ1]
  -- the common linear system and its Lipschitz constant
  set q := g (G 0) v v
  set p := g (G 0) v a * g (G 0) v b
  set A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).prod
      (((2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
          (2 * C * q) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (-(C * q) • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  set F : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t x ↦
    (x.2.1, 2 * x.2.2 + 2 * C * (t ^ 2 * p - q * x.1), C * (2 * t * p - q * x.2.1))
  have hFA (t : ℝ) (x y : ℝ × ℝ × ℝ) : F t x - F t y = A (x - y) := by
    ext <;> simp [F, A] <;> ring
  have hlip (t : ℝ) : LipschitzOnWith ‖A‖₊ (F t) univ := by
    refine (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, hFA, coe_nnNorm]
    exact A.le_opNorm (x - y)
  have h := ODE_solution_unique_of_mem_Icc_right_of_hasDerivAt (v := F) (s := fun _ ↦ univ)
    (fun t _ ↦ hlip t) hΨc hΨd (fun _ _ ↦ mem_univ _) hΦc hΦd (fun _ _ ↦ mem_univ _)
    (hΨ0.trans hΦ0.symm) (right_mem_Icc.2 zero_le_one)
  rw [h]

end

end VectorSpace

end PseudoRiemannian

/-!
## B. Space forms in normal coordinates
-/

section Manifold

open Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {n : ℕ∞} [IsManifold I (n + 2) M] [cov.ContMDiffCovariantDerivative n]
  [cov.ContMDiffCovariantDerivative 1]

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

open PseudoRiemannian

public section

/-- Constant curvature in a chart: for a Levi-Civita connection of constant curvature `K` at
the point `φ⁻¹ z` of the chart `φ` at `p`, the curvature of the chart at `z`, in terms of the
Christoffel symbols `Γ` of the metric `g` in the chart, is `R(u, w) x = K (g(w, x) u - g(u, x) w)`.
-/
lemma christoffel_curvature_eq_of_hasConstantCurvatureAt (hcov : cov.IsPseudoLeviCivitaConnection)
    {K : ℝ} (p : M) {z : E} (hK : cov.HasConstantCurvatureAt K ((extChartAt I p).symm z))
    (hz : z ∈ (extChartAt I p).target) (u w x : E) :
    fderiv ℝ (christoffel (metricInChart I p)) z u w x -
        fderiv ℝ (christoffel (metricInChart I p)) z w u x +
        christoffel (metricInChart I p) z u (christoffel (metricInChart I p) z w x) -
        christoffel (metricInChart I p) z w (christoffel (metricInChart I p) z u x) =
      K • (metricInChart I p z w x • u - metricInChart I p z u x • w) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := 3) (by norm_num)
  have : IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 2) (by norm_num)
  set y := (extChartAt I p).symm z with hydef
  have hy : y ∈ (chartAt H p).source := by
    rw [hydef, ← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target hz
  have hyT : y ∈ (trivializationAt E (TangentSpace I) p).baseSet := by simpa using hy
  have h := hcov.continuousLinearMapAt_curvatureTensor hy u w x
  have hzy : extChartAt I p y = z := (extChartAt I p).right_inv hz
  rw [hcov.isPseudoMetricCompatible.curvatureTensor_eq_of_hasConstantCurvatureAt hcov.torsion hK,
    map_smul, map_sub, map_smul, map_smul, Trivialization.continuousLinearMapAt_symmL _ hyT,
    Trivialization.continuousLinearMapAt_symmL _ hyT, ← metricInChart_apply hy,
    ← metricInChart_apply hy, hzy] at h
  exact h.symm

/-- Constant curvature in a chart, for constant curvature everywhere
(`christoffel_curvature_eq_of_hasConstantCurvatureAt`). -/
lemma christoffel_curvature_eq_of_hasConstantCurvature (hcov : cov.IsPseudoLeviCivitaConnection)
    {K : ℝ} (hK : cov.HasConstantCurvature K) (p : M) {z : E}
    (hz : z ∈ (extChartAt I p).target) (u w x : E) :
    fderiv ℝ (christoffel (metricInChart I p)) z u w x -
        fderiv ℝ (christoffel (metricInChart I p)) z w u x +
        christoffel (metricInChart I p) z u (christoffel (metricInChart I p) z w x) -
        christoffel (metricInChart I p) z w (christoffel (metricInChart I p) z u x) =
      K • (metricInChart I p z w x • u - metricInChart I p z u x • w) :=
  hcov.christoffel_curvature_eq_of_hasConstantCurvatureAt p (hK _) hz u w x

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M'] [IsManifold I' 3 M']
  [∀ x : M', PseudoInnerProductSpace ℝ (TangentSpace I' x)]
  [IsContMDiffPseudoRiemannianBundle I' 2 E' (TangentSpace I' : M' → Type _)]
  [ContMDiffVectorBundle 2 E' (TangentSpace I' : M' → Type _) I']
  {cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)}
  {n' : ℕ∞} [IsManifold I' (n' + 2) M'] [cov'.ContMDiffCovariantDerivative n']
  [cov'.ContMDiffCovariantDerivative 1]

/-- Constant curvature determines the metric in normal coordinates (O'Neill, Theorem 8.14
for constant curvature): for Levi-Civita connections of the same constant curvature `K` near `p`
and near `p'`, `C^n` with `3 ≤ n` on `C^(n+2)` manifolds with `C²` metrics, and a linear isometry
`L : T_pM → T_p'M'`, the pullbacks of the metrics by `exp_p` and by `exp_p' ∘ L` agree on a ball:
`⟪d(exp_p')_{L v} (L a), d(exp_p')_{L v} (L b)⟫ = ⟪d(exp_p)_v a, d(exp_p)_v b⟫`, in every
signature, null radial directions included. It is
`PseudoRiemannian.apply_fderiv_fderiv_eq_of_curvature` for `exp_p` and `exp_p'` read in the charts
at `p` and `p'`, on balls mapped into the constant-curvature neighbourhoods
(`exists_extChartAt_exp_of_mem_nhds`): Jacobi fields are compared through their Gram functions,
with no parallel frame. -/
lemma exists_inner_mfderiv_exp_eq_of_eventually (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcov' : cov'.IsPseudoLeviCivitaConnection) (hn : 3 ≤ n) (hn' : 3 ≤ n') {K : ℝ}
    {p : M} {p' : M'}
    (hK : ∀ᶠ x in 𝓝 p, cov.HasConstantCurvatureAt K x)
    (hK' : ∀ᶠ x in 𝓝 p', cov'.HasConstantCurvatureAt K x)
    (L : E →ₗ[ℝ] E') (hL : ∀ u w : E,
      pseudoInner ℝ (show TangentSpace I' p' from L u) (show TangentSpace I' p' from L w) =
        pseudoInner ℝ (show TangentSpace I p from u) (show TangentSpace I p from w)) :
    ∃ r > (0 : ℝ), ∀ v ∈ ball (0 : E) r, ∀ a b : E,
      pseudoInner ℝ (mfderiv 𝓘(ℝ, E') I' (fun u : E' ↦ cov'.exp ⟨p', u⟩) (L v) (L a))
          (mfderiv 𝓘(ℝ, E') I' (fun u : E' ↦ cov'.exp ⟨p', u⟩) (L v) (L b)) =
        pseudoInner ℝ (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) v a)
          (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) v b) := by
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have : IsManifold I' (2 + 1) M' := by norm_num; infer_instance
  have : IsManifold I 2 M := IsManifold.of_le (n := 3) (by norm_num)
  have : IsManifold I' 2 M' := IsManifold.of_le (n := 3) (by norm_num)
  have : IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 2) (by norm_num)
  have : IsContMDiffPseudoRiemannianBundle I' 1 E' (TangentSpace I' : M' → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 2) (by norm_num)
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  have hn2' : 2 ≤ n' := le_trans (by norm_num) hn'
  have hn3 : ((3 : ℕ∞) : ℕ∞ω) ≤ n := WithTop.coe_le_coe.mpr hn
  have hn3' : ((3 : ℕ∞) : ℕ∞ω) ≤ n' := WithTop.coe_le_coe.mpr hn'
  -- open neighbourhoods of constant curvature, and their chart images
  obtain ⟨O, hKO, hO, hpO⟩ := eventually_nhds_iff.mp hK
  obtain ⟨O', hKO', hO', hpO'⟩ := eventually_nhds_iff.mp hK'
  obtain ⟨r₁, hr₁, G, hGn, hGT, hGz, hG0, hray, hread⟩ :=
    hcov.exists_extChartAt_exp_of_mem_nhds hn2 p (hO.mem_nhds hpO)
  obtain ⟨r₂, hr₂, G', hGn', hGT', hGz', hG0', hray', hread'⟩ :=
    hcov'.exists_extChartAt_exp_of_mem_nhds hn2' p' (hO'.mem_nhds hpO')
  set φ := extChartAt I p with hφ
  set φ' := extChartAt I' p' with hφ'
  set U := φ.target ∩ φ.symm ⁻¹' O with hU
  set U' := φ'.target ∩ φ'.symm ⁻¹' O' with hU'
  -- a ball mapped by `L` into the second ball
  have hLc : Continuous L := LinearMap.continuous_of_finiteDimensional L
  obtain ⟨ρ, hρ, hρL⟩ := Metric.isOpen_iff.mp
    ((isOpen_ball (x := (0 : E')) (ε := r₂)).preimage hLc) 0
    (show L 0 ∈ ball (0 : E') r₂ by rw [map_zero]; exact mem_ball_self hr₂)
  refine ⟨min r₁ ρ, lt_min hr₁ hρ, fun v hv a b ↦ ?_⟩
  have hv₁ : v ∈ ball (0 : E) r₁ := ball_subset_ball (min_le_left _ _) hv
  have hv₂ : L v ∈ ball (0 : E') r₂ := hρL (ball_subset_ball (min_le_right _ _) hv)
  -- both pairings in the charts
  have hxs : cov.exp ⟨p, v⟩ ∈ (chartAt H p).source := by
    rw [(hGT v hv₁).2.1, ← extChartAt_source (I := I)]
    exact φ.map_target (hGT v hv₁).1
  have hxs' : cov'.exp ⟨p', L v⟩ ∈ (chartAt H' p').source := by
    rw [(hGT' _ hv₂).2.1, ← extChartAt_source (I := I')]
    exact φ'.map_target (hGT' _ hv₂).1
  have hfv : φ (cov.exp ⟨p, v⟩) = G v := by rw [(hGT v hv₁).2.1, φ.right_inv (hGT v hv₁).1]
  have hfv' : φ' (cov'.exp ⟨p', L v⟩) = G' (L v) := by
    rw [(hGT' _ hv₂).2.1, φ'.right_inv (hGT' _ hv₂).1]
  rw [inner_eq_metricInChart hxs, inner_eq_metricInChart hxs', hread v hv₁, hread v hv₁,
    hread' _ hv₂, hread' _ hv₂, hfv, hfv']
  -- the metrics at the base points
  have hp0 (u : E) : (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p
      (show TangentSpace I p from u) = u := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ (by simp)]
    exact TangentBundle.trivializationAt_mk_self_snd (I := I) p u
  have hp0' (u : E') : (trivializationAt E' (TangentSpace I') p').continuousLinearMapAt ℝ p'
      (show TangentSpace I' p' from u) = u := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ (by simp)]
    exact TangentBundle.trivializationAt_mk_self_snd (I := I') p' u
  have hgL (u w : E) : metricInChart I' p' (G' 0) (L u) (L w) = metricInChart I p (G 0) u w := by
    have h1 := inner_eq_metricInChart (mem_chart_source H p) (show TangentSpace I p from u)
      (show TangentSpace I p from w)
    have h2 := inner_eq_metricInChart (mem_chart_source H' p')
      (show TangentSpace I' p' from L u) (show TangentSpace I' p' from L w)
    rw [hp0, hp0] at h1
    rw [hp0', hp0'] at h2
    rw [hGz, hGz', ← h1, ← h2, hL]
  -- the coordinate comparison
  have hopen : IsOpen U :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hO
  have hopen' : IsOpen U' :=
    (continuousOn_extChartAt_symm p').isOpen_inter_preimage (isOpen_extChartAt_target p') hO'
  exact apply_fderiv_fderiv_eq_of_curvature (hGn.of_le hn3) hopen
    (fun y hy ↦ ⟨(hGT y hy).1, (hGT y hy).2.2⟩)
    ((contDiffOn_metricInChart (n := 2) p).mono inter_subset_left)
    (fun z hz ↦ metricInChart_comm hz.1) (fun z hz ↦ isInvertible_metricInChart hz.1) hG0 hray
    (fun z hz ↦ hcov.christoffel_curvature_eq_of_hasConstantCurvatureAt p (hKO _ hz.2) hz.1)
    (hGn'.of_le hn3') hopen' (fun y hy ↦ ⟨(hGT' y hy).1, (hGT' y hy).2.2⟩)
    ((contDiffOn_metricInChart (n := 2) p').mono inter_subset_left)
    (fun z hz ↦ metricInChart_comm hz.1) (fun z hz ↦ isInvertible_metricInChart hz.1) hG0' hray'
    (fun z hz ↦ hcov'.christoffel_curvature_eq_of_hasConstantCurvatureAt p' (hKO' _ hz.2) hz.1)
    L hgL hv₁ hv₂ a b

/-- Constant curvature determines the metric in normal coordinates, for constant curvature
everywhere (`exists_inner_mfderiv_exp_eq_of_eventually`). -/
lemma exists_inner_mfderiv_exp_eq (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcov' : cov'.IsPseudoLeviCivitaConnection) (hn : 3 ≤ n) (hn' : 3 ≤ n') {K : ℝ}
    (hK : cov.HasConstantCurvature K) (hK' : cov'.HasConstantCurvature K) (p : M) (p' : M')
    (L : E →ₗ[ℝ] E') (hL : ∀ u w : E,
      pseudoInner ℝ (show TangentSpace I' p' from L u) (show TangentSpace I' p' from L w) =
        pseudoInner ℝ (show TangentSpace I p from u) (show TangentSpace I p from w)) :
    ∃ r > (0 : ℝ), ∀ v ∈ ball (0 : E) r, ∀ a b : E,
      pseudoInner ℝ (mfderiv 𝓘(ℝ, E') I' (fun u : E' ↦ cov'.exp ⟨p', u⟩) (L v) (L a))
          (mfderiv 𝓘(ℝ, E') I' (fun u : E' ↦ cov'.exp ⟨p', u⟩) (L v) (L b)) =
        pseudoInner ℝ (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) v a)
          (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) v b) :=
  hcov.exists_inner_mfderiv_exp_eq_of_eventually hcov' hn hn' (.of_forall hK) (.of_forall hK') L hL

/-- The polar map of a linear isometry is a local isometry near points of constant curvature
(O'Neill, Definition 8.12 and Theorem 8.14 for constant curvature): for Levi-Civita connections of
the same constant curvature `K` near `p` and near `p'`, `C^n` with `3 ≤ n` on `C^(n+2)` manifolds
with `C²` metrics, and a linear isometry `L : T_pM ≃ T_p'M'`, `exp_p' ∘ L ∘ exp_p⁻¹` is a `C^n`
partial diffeomorphism from a neighbourhood of `p` onto a neighbourhood of `p'`, sending `p` to
`p'`, which preserves the metric. -/
lemma exists_isometric_partialDiffeomorph_of_eventually [IsManifold I' (n + 2) M']
    [cov'.ContMDiffCovariantDerivative n] (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcov' : cov'.IsPseudoLeviCivitaConnection) (hn : 3 ≤ n) {K : ℝ} {p : M} {p' : M'}
    (hK : ∀ᶠ x in 𝓝 p, cov.HasConstantCurvatureAt K x)
    (hK' : ∀ᶠ x in 𝓝 p', cov'.HasConstantCurvatureAt K x)
    (L : E ≃L[ℝ] E') (hL : ∀ u w : E,
      pseudoInner ℝ (show TangentSpace I' p' from L u) (show TangentSpace I' p' from L w) =
        pseudoInner ℝ (show TangentSpace I p from u) (show TangentSpace I p from w)) :
    ∃ Ψ : PartialDiffeomorph I I' M M' n, p ∈ Ψ.source ∧ Ψ p = p' ∧
      ∀ x ∈ Ψ.source, IsIsometricAt I I' Ψ x := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hn0 : (n : ℕ∞ω) ≠ 0 := by
    have : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn1
    exact (lt_of_lt_of_le zero_lt_one this).ne'
  obtain ⟨r₀, hr₀, hiso⟩ :=
    hcov.exists_inner_mfderiv_exp_eq_of_eventually hcov' hn hn hK hK' L.toLinearMap hL
  obtain ⟨r₁, hr₁, Φ, hΦs, hΦ⟩ :=
    cov.exists_partialDiffeomorph_exp hn1 (p := p) BoundarylessManifold.isInteriorPoint
  obtain ⟨r₂, hr₂, Φ', hΦs', hΦ'⟩ :=
    cov'.exists_partialDiffeomorph_exp hn1 (p := p') BoundarylessManifold.isInteriorPoint
  have hiso' : ∀ v ∈ ball (0 : E) r₀, ∀ a b : E,
      pseudoInner ℝ (mfderiv 𝓘(ℝ, E') I' Φ' (L v) (L a)) (mfderiv 𝓘(ℝ, E') I' Φ' (L v) (L b)) =
        pseudoInner ℝ (mfderiv 𝓘(ℝ, E) I Φ v a) (mfderiv 𝓘(ℝ, E) I Φ v b) := by
    rw [hΦ, hΦ']
    exact hiso
  set Φ₀ := Φ.restrOpen (ball (0 : E) r₀) isOpen_ball with hΦ₀
  let Λ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') E E' n :=
    { toPartialEquiv := L.toHomeomorph.toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := L.contDiff.contMDiff.contMDiffOn
      contMDiffOn_invFun := L.symm.contDiff.contMDiff.contMDiffOn }
  set Ψ := Φ₀.symm.trans (Λ.trans Φ') with hΨ
  have hΨf : (Ψ : M → M') = Φ' ∘ (L ∘ Φ.symm) := rfl
  have h0Φ : (0 : E) ∈ Φ.source := by rw [hΦs]; exact mem_ball_self hr₁
  have hΦ0 : Φ 0 = p := by rw [hΦ]; exact cov.exp_zero p
  have hpt : p ∈ Φ.target := hΦ0 ▸ Φ.map_source h0Φ
  have hsymm : Φ.symm p = 0 := by rw [← hΦ0]; exact Φ.left_inv h0Φ
  refine ⟨Ψ, ⟨⟨hpt, show Φ.symm p ∈ ball (0 : E) r₀ by rw [hsymm]; exact mem_ball_self hr₀⟩,
    trivial, show L (Φ.symm p) ∈ Φ'.source by
      rw [hsymm, map_zero, hΦs']; exact mem_ball_self hr₂⟩, ?_, ?_⟩
  · rw [hΨf, Function.comp_apply, Function.comp_apply, hsymm, map_zero, hΦ']
    exact cov'.exp_zero p'
  intro x hx u w
  obtain ⟨⟨hxt, hxr₀⟩, -, hxL⟩ := hx
  replace hxr₀ : Φ.symm x ∈ ball (0 : E) r₀ := hxr₀
  replace hxL : L (Φ.symm x) ∈ Φ'.source := hxL
  have hv₁ : Φ.symm x ∈ Φ.source := Φ.map_target hxt
  -- the chain rule
  have hdΦs : MDifferentiableAt I 𝓘(ℝ, E) Φ.symm x := Φ.symm.mdifferentiableAt hn0 hxt
  have hdΦ : MDifferentiableAt 𝓘(ℝ, E) I Φ (Φ.symm x) := Φ.mdifferentiableAt hn0 hv₁
  have hdΛ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') L (Φ.symm x) :=
    mdifferentiableAt_iff_differentiableAt.2 L.differentiableAt
  have hdΦ' : MDifferentiableAt 𝓘(ℝ, E') I' Φ' (L (Φ.symm x)) := Φ'.mdifferentiableAt hn0 hxL
  have hchain (u : TangentSpace I x) : mfderiv I I' Ψ x u =
      mfderiv 𝓘(ℝ, E') I' Φ' (L (Φ.symm x)) (L (mfderiv I 𝓘(ℝ, E) Φ.symm x u)) := by
    rw [hΨf, mfderiv_comp_apply x hdΦ' (hdΛ.comp x hdΦs), mfderiv_comp_apply x hdΛ hdΦs,
      mfderiv_eq_fderiv, L.fderiv]
    rfl
  -- `d(exp_p)` inverts `d(exp_p⁻¹)`
  have hinv (u : TangentSpace I x) :
      mfderiv 𝓘(ℝ, E) I Φ (Φ.symm x) (mfderiv I 𝓘(ℝ, E) Φ.symm x u) = u := by
    have hev : (Φ : E → M) ∘ Φ.symm =ᶠ[𝓝 x] id := by
      filter_upwards [Φ.open_target.mem_nhds hxt] with y hy using Φ.right_inv hy
    rw [← mfderiv_comp_apply x hdΦ hdΦs, hev.mfderiv_eq, mfderiv_id]
    rfl
  have htr : ∀ y : M, y = x → pseudoInner ℝ (show TangentSpace I y from u)
      (show TangentSpace I y from w) = pseudoInner ℝ u w := by
    rintro y rfl
    rfl
  rw [hchain u, hchain w]
  refine (hiso' _ hxr₀ (mfderiv I 𝓘(ℝ, E) Φ.symm x u) (mfderiv I 𝓘(ℝ, E) Φ.symm x w)).trans ?_
  rw [hinv u, hinv w]
  exact htr _ (Φ.right_inv hxt)

/-- The polar map of a linear isometry between space forms is a local isometry, for constant
curvature everywhere (`exists_isometric_partialDiffeomorph_of_eventually`). -/
lemma exists_isometric_partialDiffeomorph [IsManifold I' (n + 2) M']
    [cov'.ContMDiffCovariantDerivative n] (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcov' : cov'.IsPseudoLeviCivitaConnection) (hn : 3 ≤ n) {K : ℝ}
    (hK : cov.HasConstantCurvature K) (hK' : cov'.HasConstantCurvature K) (p : M) (p' : M')
    (L : E ≃L[ℝ] E') (hL : ∀ u w : E,
      pseudoInner ℝ (show TangentSpace I' p' from L u) (show TangentSpace I' p' from L w) =
        pseudoInner ℝ (show TangentSpace I p from u) (show TangentSpace I p from w)) :
    ∃ Ψ : PartialDiffeomorph I I' M M' n, p ∈ Ψ.source ∧ Ψ p = p' ∧
      ∀ x ∈ Ψ.source, IsIsometricAt I I' Ψ x :=
  hcov.exists_isometric_partialDiffeomorph_of_eventually hcov' hn (.of_forall hK)
    (.of_forall hK') L hL

/-- Points of the same dimension, index and constant curvature have isometric neighbourhoods
(O'Neill, Corollary 8.15): for Levi-Civita connections of the same constant curvature `K` near `p`
and near `p'`, `C^n` with `3 ≤ n` on `C^(n+2)` manifolds of the same dimension with `C²` metrics,
if `p` and `p'` have the same index, they have neighbourhoods related by a `C^n` isometric partial
diffeomorphism sending `p` to `p'`: Sylvester's classification gives a linear isometry
`T_pM ≃ T_p'M'` (`PseudoInnerProductSpace.exists_linearEquiv_inner_eq`), whose polar map is a
local isometry (`exists_isometric_partialDiffeomorph_of_eventually`). -/
lemma exists_isometric_partialDiffeomorph_of_index_eq_of_eventually
    [IsManifold I' (n + 2) M'] [cov'.ContMDiffCovariantDerivative n]
    (hcov : cov.IsPseudoLeviCivitaConnection) (hcov' : cov'.IsPseudoLeviCivitaConnection)
    (hn : 3 ≤ n)
    {K : ℝ} {p : M} {p' : M'} (hK : ∀ᶠ x in 𝓝 p, cov.HasConstantCurvatureAt K x)
    (hK' : ∀ᶠ x in 𝓝 p', cov'.HasConstantCurvatureAt K x)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') (hidx : index I p = index I' p') :
    ∃ Ψ : PartialDiffeomorph I I' M M' n, p ∈ Ψ.source ∧ Ψ p = p' ∧
      ∀ x ∈ Ψ.source, IsIsometricAt I I' Ψ x := by
  have hfin : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ (TangentSpace I' p') := hdim
  obtain ⟨L, hL⟩ := PseudoInnerProductSpace.exists_linearEquiv_inner_eq hfin hidx
  exact hcov.exists_isometric_partialDiffeomorph_of_eventually hcov' hn hK hK'
    (LinearEquiv.toContinuousLinearEquiv L) hL

/-- Space forms of the same dimension, index and curvature are locally isometric (O'Neill,
Corollary 8.15), for constant curvature everywhere
(`exists_isometric_partialDiffeomorph_of_index_eq_of_eventually`). -/
lemma exists_isometric_partialDiffeomorph_of_index_eq [IsManifold I' (n + 2) M']
    [cov'.ContMDiffCovariantDerivative n] (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcov' : cov'.IsPseudoLeviCivitaConnection) (hn : 3 ≤ n) {K : ℝ}
    (hK : cov.HasConstantCurvature K) (hK' : cov'.HasConstantCurvature K)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') {p : M} {p' : M'}
    (hidx : index I p = index I' p') :
    ∃ Ψ : PartialDiffeomorph I I' M M' n, p ∈ Ψ.source ∧ Ψ p = p' ∧
      ∀ x ∈ Ψ.source, IsIsometricAt I I' Ψ x :=
  hcov.exists_isometric_partialDiffeomorph_of_index_eq_of_eventually hcov' hn (.of_forall hK)
    (.of_forall hK') hdim hidx

end

end CovariantDerivative.IsPseudoLeviCivitaConnection

end Manifold
