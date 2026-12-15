/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Exponential
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Coordinates
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.GeodesicVariation
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricPullbackWithin
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-!
# The Gauss lemma

For a Levi-Civita connection of a pseudo-Riemannian manifold of any signature, the differential of
`exp_p` preserves the pairing with the radial direction at every point `v` of the domain `𝒟_p` of
`exp_p`: `⟪d(exp_p)_v v, d(exp_p)_v w⟫ = ⟪v, w⟫`, the derivative being taken within `𝒟_p` and `w`
any direction along which `𝒟_p` extends from `v`
(`CovariantDerivative.IsPseudoLeviCivitaConnection.inner_mfderivWithin_expAt_radial`, O'Neill,
Lemma 5.1); at interior points of `𝒟_p` this is the derivative of `exp_p`
(`CovariantDerivative.IsPseudoLeviCivitaConnection.inner_mfderiv_expAt_radial`). In particular
`exp_p` preserves the length of radial vectors, in every causal character.

## i. Overview

The proof is O'Neill's. Along a variation `x(s, τ)` through geodesics, with velocity `T = x_τ`
and variation field `J = x_s`, metric compatibility, `D_τ T = 0` and `D_τ J = D_s T`
(`CovariantDerivative.covDerivWithin_variation_eq`) give `∂_τ ⟪T, J⟫ = ⟪T, D_s T⟫`, which is half
the derivative in `s` of the speed `⟪T, T⟫`, constant along each geodesic
(`CovariantDerivative.IsPseudoMetricCompatible.pseudoInner_snd_eq_of_isMIntegralCurveOn`). So
`⟪T, J⟫` grows linearly along the geodesic
(`CovariantDerivative.IsPseudoLeviCivitaConnection.pseudoInner_velocityWithin_variation_eq`).
For the variation `exp_p (τ (v + s w))`, `s ≥ 0`, `J` vanishes at `τ = 0`, and at `τ = 1` the
vectors `T` and `J` are `d(exp_p)_v v` and `d(exp_p)_v w`.

The coordinate computation of the Gauss lemma for a map `G` of class `C²` on a ball
(`PseudoRiemannian.apply_fderiv_self_fderiv_eq`) and the reading of `exp_p` in the chart at `p`
(`CovariantDerivative.IsPseudoLeviCivitaConnection.exists_extChartAt_exp`) are kept for the
coordinate calculus of normal coordinates and of space forms.

**Implementation notes**

The Gauss lemma holds on the whole domain of `exp_p`, not only on a normal neighbourhood: no
inverse of `exp_p` and no invertibility of `d(exp_p)_v` enters, so vectors conjugate to `0` are
included. The connection is only `C¹` (a `C²` metric), so the variation is only `C¹` and its mixed
second derivatives are read off the variational equation of the spray; corners are allowed, the
geodesics running along the boundary, and the base point may lie on it. At a boundary point of the
domain the derivative is taken within it, along the directions into which the domain extends: on
the flat half-line `[0, ∞)`, `exp_1 (-1) = 0` reaches the boundary at time `1` and `exp_1` is not
differentiable at `-1`, but it is differentiable within `[-1, ∞)`.

## ii. Key results

* `CovariantDerivative.IsPseudoMetricCompatible.pseudoInner_snd_eq_of_isMIntegralCurveOn`: the
  speed of a geodesic is constant, within closed intervals.

In `CovariantDerivative.IsPseudoLeviCivitaConnection`:
* `hasDerivWithinAt_pseudoInner_velocityWithin_variation`,
  `pseudoInner_velocityWithin_variation_eq`: along a variation through geodesics, `⟪T, J⟫` grows
  linearly, at half the rate of the energy.
* `inner_mfderivWithin_expAt_radial_of_hasDerivWithinAt`: the **Gauss lemma** (O'Neill, Lemma 5.1)
  on the domain of `exp_p`, within it, along any `C¹` curve of initial vectors;
  `inner_mfderivWithin_expAt_radial` along the directions into which the domain extends;
  `inner_mfderiv_expAt_radial` at its interior points; `exists_inner_mfderiv_exp` on a ball,
  without boundary.

Elsewhere:
* `PseudoRiemannian.inner_mfderivWithin_expAt_radial`,
  `PseudoRiemannian.inner_mfderiv_expAt_radial`: the Gauss lemma for the exponential map of the
  metric.
* `PseudoRiemannian.hasDerivAt_apply_apply`,
  `PseudoRiemannian.fderiv_apply_eq_apply_christoffel_add`,
  `PseudoRiemannian.hasDerivAt_apply_apply_christoffel`: metric compatibility of the Christoffel
  symbols, pointwise and along a curve; `PseudoRiemannian.apply_fderiv_self_fderiv_eq`: the
  coordinate computation for a `C²` map on a ball.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.exists_extChartAt_exp`: `exp_p` read in the
  chart at `p` on a ball, with its geodesic equations and the readout of `d(exp_p)`;
  `exists_extChartAt_exp_of_mem_nhds` on a ball mapped into a given neighbourhood of `p`.

## iii. Table of contents

- A. The Gauss lemma in a vector space
- B. The Gauss lemma on the domain of the exponential map
- C. The Gauss lemma for the exponential map
- D. The Gauss lemma of the metric

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Lemma 5.1.
-/

open Set Filter Metric ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

/-!
## A. The Gauss lemma in a vector space
-/

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

public section

/-- The derivative of `t ↦ g(c t)(u t, w t)` for a differentiable field of bilinear maps. -/
lemma hasDerivAt_apply_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V → V →L[ℝ] V →L[ℝ] W} {c u w : ℝ → V} {c' u' w' : V}
    {t : ℝ} (hg : DifferentiableAt ℝ g (c t)) (hc : HasDerivAt c c' t) (hu : HasDerivAt u u' t)
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun t ↦ g (c t) (u t) (w t))
      (fderiv ℝ g (c t) c' (u t) (w t) + g (c t) u' (w t) + g (c t) (u t) w') t := by
  have h0 : HasDerivAt (g ∘ c) (fderiv ℝ g (c t) c') t :=
    HasFDerivAt.comp_hasDerivAt (l := g) (l' := fderiv ℝ g (c t)) t hg.hasFDerivAt hc
  convert (h0.clm_apply hu).clm_apply hw using 1
  · rfl
  · rw [Function.comp_apply, add_apply]

/-- Metric compatibility of the Christoffel symbols: for `g` symmetric near `x` and invertible
at `x`, `∂_u g(a, b) = g(Γ(u, a), b) + g(a, Γ(u, b))`. -/
lemma fderiv_apply_eq_apply_christoffel_add {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V}
    (hs : ∀ᶠ y in 𝓝 x, ∀ u v, g y u v = g y v u) (hx : (g x).IsInvertible) (u a b : V) :
    fderiv ℝ g x u a b = g x (christoffel g x u a) b + g x a (christoffel g x u b) := by
  rw [hs.self_of_nhds a (christoffel g x u b), apply_christoffel hx, apply_christoffel hx,
    fderiv_comm_of_eventually_symm hs u b a]
  ring

/-- Metric compatibility along a curve: for fields `X`, `Y` along a curve `c` in the domain of
a field of forms `g`, symmetric near `c t` and invertible at `c t`, the derivative of
`g(X, Y)` is `g(∇X, Y) + g(X, ∇Y)` with `∇X = X' + Γ(c', X)`. -/
lemma hasDerivAt_apply_apply_christoffel {g : V → V →L[ℝ] V →L[ℝ] ℝ} {c X Y : ℝ → V}
    {c' X' Y' : V} {t : ℝ} (hg : DifferentiableAt ℝ g (c t))
    (hs : ∀ᶠ z in 𝓝 (c t), ∀ u w, g z u w = g z w u) (hi : (g (c t)).IsInvertible)
    (hc : HasDerivAt c c' t) (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun t ↦ g (c t) (X t) (Y t))
      (g (c t) (X' + christoffel g (c t) c' (X t)) (Y t) +
        g (c t) (X t) (Y' + christoffel g (c t) c' (Y t))) t := by
  refine (hasDerivAt_apply_apply hg hc hX hY).congr_deriv ?_
  rw [fderiv_apply_eq_apply_christoffel_add hs hi, map_add, add_apply, map_add]
  ring

/-- The **Gauss lemma** in coordinates: let `G` be `C²` on a ball around `0`, with `dG(0) = id`,
whose rays `t ↦ G(t y)` solve the geodesic equations `d²G(y)(y, y) = -Γ(dG(y) y, dG(y) y)` of a
field of forms `g`, symmetric and invertible along `G`. Then `g(dG(y) y, dG(y) a) = g(G 0)(y, a)`
on the ball. This is O'Neill's variation argument (Lemma 5.1) with the variation
`(t, s) ↦ G(t (y + s a))`. -/
lemma apply_fderiv_self_fderiv_eq {g : V → V →L[ℝ] V →L[ℝ] ℝ} {G : V → V} {r : ℝ}
    (hG : ContDiffOn ℝ 2 G (ball 0 r))
    (hg : ∀ y ∈ ball (0 : V) r, DifferentiableAt ℝ g (G y))
    (hgs : ∀ y ∈ ball (0 : V) r, ∀ᶠ z in 𝓝 (G y), ∀ u v, g z u v = g z v u)
    (hgi : ∀ y ∈ ball (0 : V) r, (g (G y)).IsInvertible)
    (hG0 : fderiv ℝ G 0 = ContinuousLinearMap.id ℝ V)
    (hray : ∀ y ∈ ball (0 : V) r, fderiv ℝ (fderiv ℝ G) y y y =
      -christoffel g (G y) (fderiv ℝ G y y) (fderiv ℝ G y y))
    {y : V} (hy : y ∈ ball (0 : V) r) (a : V) :
    g (G y) (fderiv ℝ G y y) (fderiv ℝ G y a) = g (G 0) y a := by
  have hBo : IsOpen (ball (0 : V) r) := isOpen_ball
  have h0B : (0 : V) ∈ ball (0 : V) r := mem_ball_self (pos_of_mem_ball hy)
  -- regularity of `G` on the ball
  have hGd (z : V) (hz : z ∈ ball (0 : V) r) : ContDiffAt ℝ 2 G z := hG.contDiffAt (hBo.mem_nhds hz)
  have hD1 (z : V) (hz : z ∈ ball (0 : V) r) : HasFDerivAt G (fderiv ℝ G z) z :=
    ((hGd z hz).differentiableAt (by norm_num)).hasFDerivAt
  have hD2 (z : V) (hz : z ∈ ball (0 : V) r) :
      HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) z) z :=
    (((hGd z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsym (z : V) (hz : z ∈ ball (0 : V) r) (u v : V) :
      fderiv ℝ (fderiv ℝ G) z u v = fderiv ℝ (fderiv ℝ G) z v u :=
    (hGd z hz).isSymmSndFDerivAt (by simp) u v
  have hcompat (z : V) (hz : z ∈ ball (0 : V) r) :=
    fderiv_apply_eq_apply_christoffel_add (hgs z hz) (hgi z hz)
  have hΓs (z : V) (hz : z ∈ ball (0 : V) r) (u v : V) :
      christoffel g (G z) u v = christoffel g (G z) v u := christoffel_comm (hgs z hz) u v
  have hgsym (z : V) (hz : z ∈ ball (0 : V) r) (u v : V) : g (G z) u v = g (G z) v u :=
    (hgs z hz).self_of_nhds u v
  -- segments `[0, b]` stay in the ball
  have hseg (b : V) (hb : b ∈ ball (0 : V) r) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      t • b ∈ ball (0 : V) r := by
    rw [mem_ball_zero_iff] at hb ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖b‖ ≤ 1 * ‖b‖ := by gcongr; exact ht.2
      _ < r := by rwa [one_mul]
  have hline (b : V) (t : ℝ) : HasDerivAt (fun t : ℝ ↦ t • b) b t := by
    simpa using (hasDerivAt_id t).smul_const b
  have hcurve (b : V) (t : ℝ) (h : t • b ∈ ball (0 : V) r) :
      HasDerivAt (fun t : ℝ ↦ G (t • b)) (fderiv ℝ G (t • b) b) t :=
    (hD1 _ h).comp_hasDerivAt t (hline b t)
  have hvel (b w : V) (t : ℝ) (h : t • b ∈ ball (0 : V) r) :
      HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (t • b) w) (fderiv ℝ (fderiv ℝ G) (t • b) b w) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (t • b)) (fderiv ℝ (fderiv ℝ G) (t • b) b) t :=
      HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ G) (l' := fderiv ℝ (fderiv ℝ G) (t • b)) t
        (hD2 _ h) (hline b t)
    simpa using h1.clm_apply (hasDerivAt_const t w)
  -- the geodesic equation along segments
  have hray' (b : V) (hb : b ∈ ball (0 : V) r) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      fderiv ℝ (fderiv ℝ G) (t • b) b b =
        -christoffel g (G (t • b)) (fderiv ℝ G (t • b) b) (fderiv ℝ G (t • b) b) := by
    have h := hray (t • b) (hseg b hb t ⟨ht.1.le, ht.2.le⟩)
    simp only [map_smul, smul_apply, smul_smul, ← smul_neg] at h
    exact smul_right_injective V (mul_ne_zero ht.1.ne' ht.1.ne') h
  -- the speed is constant along rays
  have hspeed (b : V) (hb : b ∈ ball (0 : V) r) :
      g (G b) (fderiv ℝ G b b) (fderiv ℝ G b b) = g (G 0) b b := by
    set σ : ℝ → ℝ := fun t ↦ g (G (t • b)) (fderiv ℝ G (t • b) b) (fderiv ℝ G (t • b) b)
      with hσ
    have hσd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hasDerivAt_apply_apply (hg _ (hseg b hb t ht))
      (hcurve b t (hseg b hb t ht)) (hvel b b t (hseg b hb t ht)) (hvel b b t (hseg b hb t ht))
    have hσ0 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt σ 0 t := by
      convert hσd t ⟨ht.1.le, ht.2.le⟩ using 1
      rw [hcompat _ (hseg b hb t ⟨ht.1.le, ht.2.le⟩), hray' b hb t ht, map_neg, neg_apply,
        map_neg]
      ring
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope σ (fun _ ↦ (0 : ℝ)) zero_lt_one
      (fun t ht ↦ (hσd t ht).continuousAt.continuousWithinAt) hσ0
    have h10 : σ 1 = σ 0 := by
      rw [sub_zero, div_one] at hc'
      linarith
    simpa [hσ, hG0] using h10
  -- the speed identity, differentiated across rays
  have hI1 (b : V) (hb : b ∈ ball (0 : V) r) (a : V) :
      fderiv ℝ g (G b) (fderiv ℝ G b a) (fderiv ℝ G b b) (fderiv ℝ G b b) +
          g (G b) (fderiv ℝ (fderiv ℝ G) b a b + fderiv ℝ G b a) (fderiv ℝ G b b) +
          g (G b) (fderiv ℝ G b b) (fderiv ℝ (fderiv ℝ G) b a b + fderiv ℝ G b a) =
        g (G 0) a b + g (G 0) b a := by
    have e : b + (0 : ℝ) • a = b := by simp
    have hp : HasDerivAt (fun s : ℝ ↦ b + s • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add b
    have hc : HasDerivAt (fun s : ℝ ↦ G (b + s • a)) (fderiv ℝ G b a) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (l := G) (l' := fderiv ℝ G b) 0 (hD1 b hb) hp e.symm
    have hd : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (b + s • a))
        (fderiv ℝ (fderiv ℝ G) b a) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (l := fderiv ℝ G) (l' := fderiv ℝ (fderiv ℝ G) b) 0
        (hD2 b hb) hp e.symm
    have hu : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (b + s • a) (b + s • a))
        (fderiv ℝ (fderiv ℝ G) b a b + fderiv ℝ G b a) 0 := by
      convert hd.clm_apply hp using 1
      rw [e]
    have hQ := hasDerivAt_apply_apply (g := g) (by rw [e]; exact hg b hb) hc hu hu
    have hq₀ := hasDerivAt_apply_apply (g := g) (c := fun _ : ℝ ↦ G 0) (c' := 0)
      (hg 0 h0B) (hasDerivAt_const 0 (G 0)) hp hp
    have hev : (fun s : ℝ ↦ g (G (b + s • a)) (fderiv ℝ G (b + s • a) (b + s • a))
        (fderiv ℝ G (b + s • a) (b + s • a))) =ᶠ[𝓝 0]
        fun s ↦ g (G 0) (b + s • a) (b + s • a) := by
      have hcont : ContinuousAt (fun s : ℝ ↦ b + s • a) 0 := hp.continuousAt
      filter_upwards [hcont.preimage_mem_nhds (by rw [e]; exact hBo.mem_nhds hb)] with s hs
      exact hspeed _ hs
    have h := hQ.unique (hq₀.congr_of_eventuallyEq hev)
    simpa [e] using h
  -- the derivative of `t ↦ t g(dG(t y) y, dG(t y) a)` is `g(G 0)(y, a)`
  set f : ℝ → ℝ := fun t ↦ t * g (G (t • y)) (fderiv ℝ G (t • y) y) (fderiv ℝ G (t • y) a)
    with hf
  have hfd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (hasDerivAt_id t).mul
    (hasDerivAt_apply_apply (hg _ (hseg y hy t ht)) (hcurve y t (hseg y hy t ht))
      (hvel y y t (hseg y hy t ht)) (hvel y a t (hseg y hy t ht)))
  have hf' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt f (g (G 0) y a) t := by
    have hz := hseg y hy t ⟨ht.1.le, ht.2.le⟩
    have hI := hI1 (t • y) hz a
    simp only [map_smul, smul_apply, map_add, add_apply, smul_eq_mul] at hI
    rw [hcompat _ hz] at hI
    refine (hfd t ⟨ht.1.le, ht.2.le⟩).congr_deriv ?_
    rw [hcompat _ hz, hray' y hy t ht, map_neg, neg_apply]
    set z := t • y
    set T := fderiv ℝ G z y
    set A := fderiv ℝ G z a
    have e1 : g (G z) (christoffel g (G z) A T) T = g (G z) T (christoffel g (G z) T A) := by
      rw [hgsym z hz, hΓs z hz A T]
    have e2 : g (G z) T (christoffel g (G z) A T) = g (G z) T (christoffel g (G z) T A) := by
      rw [hΓs z hz A T]
    have e3 : g (G z) (fderiv ℝ (fderiv ℝ G) z a y) T =
        g (G z) T (fderiv ℝ (fderiv ℝ G) z y a) := by
      rw [hgsym z hz, hsym z hz a y]
    have e4 : g (G z) T (fderiv ℝ (fderiv ℝ G) z a y) =
        g (G z) T (fderiv ℝ (fderiv ℝ G) z y a) := by
      rw [hsym z hz a y]
    have e5 : g (G z) A T = g (G z) T A := hgsym z hz A T
    have e6 : g (G 0) a y = g (G 0) y a := hgsym 0 h0B a y
    apply mul_left_cancel₀ ht.1.ne'
    simp only [id]
    linear_combination (1 / 2) * hI - (1 / 2) * t ^ 2 * e1 - (1 / 2) * t ^ 2 * e2 -
      (1 / 2) * t ^ 2 * e3 - (1 / 2) * t * e5 - (1 / 2) * t ^ 2 * e4 + (1 / 2) * t * e6
  obtain ⟨c, -, hc'⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ g (G 0) y a) zero_lt_one
    (fun t ht ↦ (hfd t ht).continuousAt.continuousWithinAt) hf'
  have hf1 : f 1 = g (G y) (fderiv ℝ G y y) (fderiv ℝ G y a) := by simp [hf]
  have hf0 : f 0 = 0 := by simp [hf]
  rw [hf1, hf0, sub_zero, sub_zero, div_one] at hc'
  exact hc'.symm

end

end VectorSpace

end PseudoRiemannian

/-!
## B. The Gauss lemma on the domain of the exponential map
-/

section Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

namespace CovariantDerivative

public section

section Speed

variable [IsManifold I 2 M]

/-- The spray only differentiates sections constant in a local tangent frame.
All Levi-Civita connections of the same metric therefore induce the same spray. -/
lemma IsPseudoLeviCivitaConnection.geodesicSpray_eq
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : cov.IsPseudoLeviCivitaConnection) (h' : cov'.IsPseudoLeviCivitaConnection) :
    cov.geodesicSpray = cov'.geodesicSpray := by
  funext v
  refine Prod.ext rfl ?_
  rw [snd_geodesicSpray, snd_geodesicSpray]
  refine congrArg Neg.neg (h.uniqueness I h' ?_ v.2)
  exact (((trivializationAt E (TangentSpace I) v.proj).contMDiffOn_symmL_const
    (I := I) (n := 1) v.2).contMDiffAt
    ((trivializationAt E (TangentSpace I) v.proj).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E _ _))).mdifferentiableAt one_ne_zero

/-- **The speed of a geodesic is constant** within a closed interval, for a metric connection:
along an integral curve `c` of the spray on `[a, b]`, `⟪c t, c t⟫ = ⟪c a, c a⟫`, in every signature
and with the curve allowed to run along the boundary. -/
lemma IsPseudoMetricCompatible.pseudoInner_snd_eq_of_isMIntegralCurveOn
    (hcov : cov.IsPseudoMetricCompatible) {c : ℝ → TangentBundle I M} {a b : ℝ}
    (hc : IsMIntegralCurveOn c cov.geodesicSpray (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    pseudoInner ℝ (c t).2 (c t).2 = pseudoInner ℝ (c a).2 (c a).2 := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with hab | hab
  · rw [le_antisymm (ht.2.trans_eq hab.symm) ht.1]
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hacc := (isGeodesicOn_iff_accelerationWithin_eq_zero.1 (hc.isGeodesicOn_proj hU)).2
  have hcd (u : ℝ) (hu : u ∈ Icc a b) : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun u ↦ (⟨(c u).proj, (c u).2⟩ : TangentBundle I M)) (Icc a b) u :=
    (hc u hu).mdifferentiableWithinAt
  have hD (u : ℝ) (hu : u ∈ Icc a b) :
      cov.covDerivWithin (fun u ↦ (c u).proj) (Icc a b) (fun u ↦ (c u).2) u = 0 :=
    (cov.covDerivWithin_congr_of_mem (fun w hw ↦ by rw [hc.velocityWithin_proj_eq hw (hU w hw)])
      hu).trans (hacc u hu)
  refine constant_of_derivWithin_zero (fun u hu ↦
    mdifferentiableWithinAt_iff_differentiableWithinAt.1
      ((hcd u hu).pseudoInner_bundle (hcd u hu))) (fun u hu ↦ ?_) t ht
  rw [hcov.derivWithin_inner_covDerivWithin (γ := fun u ↦ (c u).proj) (σ := fun u ↦ (c u).2)
    (τ := fun u ↦ (c u).2) (hU u (Ico_subset_Icc_self hu)) (hcd u (Ico_subset_Icc_self hu))
    (hcd u (Ico_subset_Icc_self hu)), hD u (Ico_subset_Icc_self hu), pseudoInner_zero_left,
    pseudoInner_zero_right, add_zero]

end Speed

variable [T2Space M] [IsManifold I 3 M] [ContMDiffCovariantDerivative cov 1]

/-- **The pairing of the velocity with the variation field has half the derivative of the energy**
along a variation through geodesics of a Levi-Civita connection (the computation of O'Neill,
Lemma 5.1): let `Φ s`, for `s` near `s₀` in a parameter set `A` with unique derivatives at `s₀`, be
integral curves of the spray on `[a, b]`, `a < b`, differentiable within `A` in `s` at `s₀`, with
projections `x(s, τ)`. Along `x(s₀, ·)`, `τ ↦ ⟪T(τ), J(τ)⟫` has derivative `ε'(s₀) / 2` within
`[a, b]`, where `T = x_τ`, `J = x_s`, and `ε(s) = ⟪T(a), T(a)⟫` along `x(·, a)` is the energy of
the geodesic `x(s, ·)`, `ε'` its derivative within `A`. -/
lemma IsPseudoLeviCivitaConnection.hasDerivWithinAt_pseudoInner_velocityWithin_variation
    (hcov : cov.IsPseudoLeviCivitaConnection) {Φ : ℝ → ℝ → TangentBundle I M} {A : Set ℝ}
    {s₀ a b : ℝ} (hs₀ : s₀ ∈ A) (hA : UniqueDiffWithinAt ℝ A s₀)
    (hΦ : ∀ᶠ s in 𝓝[A] s₀, IsMIntegralCurveOn (Φ s) cov.geodesicSpray (Icc a b))
    (hd : ∀ τ ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ) I.tangent (fun s ↦ Φ s τ) A s₀)
    (hab : a < b) {τ : ℝ} (hτ : τ ∈ Icc a b) :
    HasDerivWithinAt
      (fun τ ↦ pseudoInner ℝ (Φ s₀ τ).2 (velocityWithin I (fun s ↦ (Φ s τ).proj) A s₀).2)
      (derivWithin (fun s ↦ pseudoInner ℝ (Φ s a).2 (Φ s a).2) A s₀ / 2) (Icc a b) τ := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hΦ₀ : IsMIntegralCurveOn (Φ s₀) cov.geodesicSpray (Icc a b) := hΦ.self_of_nhdsWithin hs₀
  have hacc := (isGeodesicOn_iff_accelerationWithin_eq_zero.1 (hΦ₀.isGeodesicOn_proj hU)).2
  have hTd : MDifferentiableWithinAt 𝓘(ℝ) I.tangent (Φ s₀) (Icc a b) τ :=
    (hΦ₀ τ hτ).mdifferentiableWithinAt
  have hJd := cov.mdifferentiableWithinAt_velocityWithin_variation hs₀ hA hΦ hd hτ
  have hfd := mdifferentiableWithinAt_iff_differentiableWithinAt.1 (hTd.pseudoInner_bundle hJd)
  -- metric compatibility along the geodesic, where `D_t T = 0` and `D_t J = D_s T`
  have h1 := hcov.isPseudoMetricCompatible.derivWithin_inner_covDerivWithin
    (γ := fun u ↦ (Φ s₀ u).proj) (σ := fun u ↦ (Φ s₀ u).2)
    (τ := fun u ↦ mfderivWithin 𝓘(ℝ) I (fun s ↦ (Φ s u).proj) A s₀
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s₀).symm 1)) (hU τ hτ) hTd hJd
  have hDT : cov.covDerivWithin (fun u ↦ (Φ s₀ u).proj) (Icc a b) (fun u ↦ (Φ s₀ u).2) τ = 0 :=
    (cov.covDerivWithin_congr_of_mem (fun w hw ↦ by rw [hΦ₀.velocityWithin_proj_eq hw (hU w hw)])
      hτ).trans (hacc τ hτ)
  rw [hDT, pseudoInner_zero_left, zero_add,
    covDerivWithin_variation_eq hcov.torsion hs₀ hA hΦ hd hab hτ] at h1
  -- metric compatibility along the transverse curve, where the speed is the energy
  have h2 := hcov.isPseudoMetricCompatible.derivWithin_inner_covDerivWithin
    (γ := fun s ↦ (Φ s τ).proj) (σ := fun s ↦ (Φ s τ).2) (τ := fun s ↦ (Φ s τ).2)
    hA (hd τ hτ) (hd τ hτ)
  have hev : (fun s ↦ pseudoInner ℝ (Φ s τ).2 (Φ s τ).2) =ᶠ[𝓝[A] s₀]
      fun s ↦ pseudoInner ℝ (Φ s a).2 (Φ s a).2 :=
    hΦ.mono fun s hs ↦
      hcov.isPseudoMetricCompatible.pseudoInner_snd_eq_of_isMIntegralCurveOn hs hτ
  rw [hev.derivWithin_eq
      (hcov.isPseudoMetricCompatible.pseudoInner_snd_eq_of_isMIntegralCurveOn hΦ₀ hτ),
    real_pseudoInner_comm (Φ s₀ τ).2
      (cov.covDerivWithin (fun s ↦ (Φ s τ).proj) A (fun s ↦ (Φ s τ).2) s₀)] at h2
  refine hfd.hasDerivWithinAt.congr_deriv ?_
  rw [h1, h2]
  ring

/-- **The pairing of the velocity with the variation field grows linearly** along a variation
through geodesics of a Levi-Civita connection (the computation of O'Neill, Lemma 5.1): let `Φ s`,
for `s` near `s₀` in a parameter set `A` with unique derivatives at `s₀`, be integral curves of the
spray on `[a, b]`, differentiable within `A` in `s` at `s₀`, with projections `x(s, τ)`. Then for
`t ∈ [a, b]`, with `J = x_s` along `x(s₀, ·)`,
`⟪Φ s₀ t, J(t)⟫ = ⟪Φ s₀ a, J(a)⟫ + (t - a) ε'(s₀) / 2`, where `ε(s) = ⟪Φ s a, Φ s a⟫` is the energy
of the geodesic `x(s, ·)` and `ε'` its derivative within `A`; for `a < b`, `Φ s₀ τ` is the velocity
`T = x_τ`. The connection is `C¹`, of any signature; the base points of the geodesics may vary,
and the geodesics may run along the boundary. -/
lemma IsPseudoLeviCivitaConnection.pseudoInner_velocityWithin_variation_eq
    (hcov : cov.IsPseudoLeviCivitaConnection) {Φ : ℝ → ℝ → TangentBundle I M} {A : Set ℝ}
    {s₀ a b : ℝ} (hs₀ : s₀ ∈ A) (hA : UniqueDiffWithinAt ℝ A s₀)
    (hΦ : ∀ᶠ s in 𝓝[A] s₀, IsMIntegralCurveOn (Φ s) cov.geodesicSpray (Icc a b))
    (hd : ∀ τ ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ) I.tangent (fun s ↦ Φ s τ) A s₀)
    {t : ℝ} (ht : t ∈ Icc a b) :
    pseudoInner ℝ (Φ s₀ t).2 (velocityWithin I (fun s ↦ (Φ s t).proj) A s₀).2 =
      pseudoInner ℝ (Φ s₀ a).2 (velocityWithin I (fun s ↦ (Φ s a).proj) A s₀).2 +
        (t - a) / 2 * derivWithin (fun s ↦ pseudoInner ℝ (Φ s a).2 (Φ s a).2) A s₀ := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with hab | hab
  · rw [le_antisymm (ht.2.trans_eq hab.symm) ht.1, sub_self, zero_div, zero_mul, add_zero]
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hg (τ : ℝ) (hτ : τ ∈ Icc a b) : HasDerivWithinAt
      (fun τ ↦ pseudoInner ℝ (Φ s₀ τ).2 (velocityWithin I (fun s ↦ (Φ s τ).proj) A s₀).2 -
        (τ - a) * (derivWithin (fun s ↦ pseudoInner ℝ (Φ s a).2 (Φ s a).2) A s₀ / 2))
      0 (Icc a b) τ := by
    have h := (hcov.hasDerivWithinAt_pseudoInner_velocityWithin_variation hs₀ hA hΦ hd hab
      hτ).sub (((hasDerivWithinAt_id τ (Icc a b)).sub_const a).mul_const
        (derivWithin (fun s ↦ pseudoInner ℝ (Φ s a).2 (Φ s a).2) A s₀ / 2))
    rwa [one_mul, sub_self] at h
  have hc := constant_of_derivWithin_zero (fun τ hτ ↦ (hg τ hτ).differentiableWithinAt)
    (fun τ hτ ↦ (hg τ (Ico_subset_Icc_self hτ)).derivWithin (hU τ (Ico_subset_Icc_self hτ))) t ht
  rw [sub_self, zero_mul, sub_zero] at hc
  linear_combination hc

/-- **The Gauss lemma along a curve of initial vectors** (O'Neill, Lemma 5.1, in the form used for
his Lemma 5.34): for a Levi-Civita connection and a curve `β` of class `C¹` within a parameter set
`A`, with values in the domain `𝒟_p` of `exp_p`, `β s₀ = v` and derivative `w` within `A` at `s₀`,
the derivative of `exp_p` within `𝒟_p` at `v` satisfies `⟪d(exp_p)_v v, d(exp_p)_v w⟫ = ⟪v, w⟫`.

The vector `v` may be conjugate to `0`, and `exp_p` need not be injective near `v`: no normal
neighbourhood enters. At a point of the boundary of `𝒟_p`, where the radial geodesic runs into the
boundary of `M`, the derivatives are taken within `𝒟_p`, and `A` may be one-sided, as at the
breaks of a broken curve. Beats O'Neill (smooth metrics, no boundary) and TauCeti (`C^∞`
Riemannian, no boundary) by holding in every signature, for a `C¹` Levi-Civita connection, on
manifolds with corners, on all of `𝒟_p`. -/
lemma IsPseudoLeviCivitaConnection.inner_mfderivWithin_expAt_radial_of_hasDerivWithinAt
    (hcov : cov.IsPseudoLeviCivitaConnection) {p : M} {v w : TangentSpace I p} {β : ℝ → E}
    {A : Set ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ A) (hA : UniqueDiffWithinAt ℝ A s₀)
    (hβ : ContDiffWithinAt ℝ 1 β A s₀) (hβA : MapsTo β A (cov.expDomainAt p))
    (hβv : β s₀ = v) (hβw : HasDerivWithinAt β w A s₀) :
    pseudoInner ℝ
      (mfderivWithin 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) (cov.expDomainAt p) v v)
      (mfderivWithin 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) (cov.expDomainAt p) v w) =
      pseudoInner ℝ v w := by
  subst hβv
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  have : IsManifold I ((1 : ℕ∞) + 2) M := by norm_num; infer_instance
  have : IsManifold I.tangent ((1 : ℕ∞) : ℕ∞ω) (TangentBundle I M) := by
    norm_num
    infer_instance
  have hS := cov.contMDiff_geodesicSpray_one
  have hvD : β s₀ ∈ cov.expDomainAt p := hβA hs₀
  have hexp : MDifferentiableWithinAt 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u)
      (cov.expDomainAt p) (β s₀) :=
    (cov.contMDiffWithinAt_expAt (n := 1) le_rfl hvD).mdifferentiableWithinAt one_ne_zero
  have hdom (s : ℝ) (hs : s ∈ A) :
      Icc 0 1 ⊆ cov.geodesicDomain (⟨p, β s⟩ : TangentBundle I M) :=
    (cov.ordConnected_geodesicDomain _).out (cov.zero_mem_geodesicDomain _) (hβA hs)
  -- the variation `(s, τ) ↦ γ_{β s}(τ)` through geodesics on `[0, 1]`, `s ∈ A`
  have hξ : ContMDiffWithinAt 𝓘(ℝ) I.tangent 1
      (fun s : ℝ ↦ (⟨p, β s⟩ : TangentBundle I M)) A s₀ :=
    (Bundle.contMDiffAt_fiberInclusion_tangentBundle p (β s₀)).comp_contMDiffWithinAt s₀
      (contMDiffWithinAt_iff_contDiffWithinAt.2 hβ)
  have hΦ : ∀ᶠ s in 𝓝[A] s₀, IsMIntegralCurveOn
      (maximalIntegralCurve cov.geodesicSpray (⟨p, β s⟩ : TangentBundle I M))
      cov.geodesicSpray (Icc 0 1) :=
    eventually_nhdsWithin_of_forall fun s hs ↦
      (isMIntegralCurveOn_maximalIntegralCurve hS _).mono (hdom s hs)
  have hd (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun s : ℝ ↦ maximalIntegralCurve cov.geodesicSpray (⟨p, β s⟩ : TangentBundle I M) τ)
      A s₀ :=
    (hξ.maximalIntegralCurve (n := 1) le_rfl hS hs₀
      (eventually_nhdsWithin_of_forall fun s hs ↦ hdom s hs hτ)).mdifferentiableWithinAt
        one_ne_zero
  have hcore := hcov.pseudoInner_velocityWithin_variation_eq
    (Φ := fun s ↦ maximalIntegralCurve cov.geodesicSpray (⟨p, β s⟩ : TangentBundle I M))
    hs₀ hA hΦ hd (t := 1) ⟨zero_le_one, le_rfl⟩
  -- at time `0` the variation field vanishes and the energy is `⟪β s, β s⟫`
  have hJ0 : pseudoInner ℝ
      (maximalIntegralCurve cov.geodesicSpray (⟨p, β s₀⟩ : TangentBundle I M) 0).2
      (velocityWithin I (fun s : ℝ ↦ (maximalIntegralCurve cov.geodesicSpray
        (⟨p, β s⟩ : TangentBundle I M) 0).proj) A s₀).2 = 0 := by
    have h : (fun s : ℝ ↦ (maximalIntegralCurve cov.geodesicSpray
        (⟨p, β s⟩ : TangentBundle I M) 0).proj) = fun _ ↦ p :=
      funext fun _ ↦ congrArg Bundle.TotalSpace.proj (maximalIntegralCurve_zero _ _)
    rw [h, velocityWithin, mfderivWithin_const]
    exact pseudoInner_zero_right _
  have hE : derivWithin (fun s : ℝ ↦ pseudoInner ℝ
      (maximalIntegralCurve cov.geodesicSpray (⟨p, β s⟩ : TangentBundle I M) 0).2
      (maximalIntegralCurve cov.geodesicSpray (⟨p, β s⟩ : TangentBundle I M) 0).2) A s₀ =
      2 * pseudoInner ℝ w (β s₀) := by
    -- metric compatibility along the constant curve at `p`, where `D_s β = β'`
    have hfun : (fun s : ℝ ↦ pseudoInner ℝ
        (maximalIntegralCurve cov.geodesicSpray (⟨p, β s⟩ : TangentBundle I M) 0).2
        (maximalIntegralCurve cov.geodesicSpray (⟨p, β s⟩ : TangentBundle I M) 0).2) =
        fun s : ℝ ↦ pseudoInner ℝ ((⟨p, β s⟩ : TangentBundle I M).2)
          ((⟨p, β s⟩ : TangentBundle I M).2) :=
      funext fun s ↦ by rw [maximalIntegralCurve_zero]
    have hσ : MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E)) (fun s ↦ (⟨(fun _ : ℝ ↦ p) s,
        (⟨p, β s⟩ : TangentBundle I M).2⟩ : TangentBundle I M)) A s₀ :=
      hξ.mdifferentiableWithinAt one_ne_zero
    have h := hcov.isPseudoMetricCompatible.derivWithin_inner_covDerivWithin
      (γ := fun _ : ℝ ↦ p) (σ := fun s ↦ (⟨p, β s⟩ : TangentBundle I M).2)
      (τ := fun s ↦ (⟨p, β s⟩ : TangentBundle I M).2) hA hσ hσ
    have hD : cov.covDerivWithin (fun _ : ℝ ↦ p) A
        (fun s ↦ (⟨p, β s⟩ : TangentBundle I M).2) s₀ = w := by
      rw [covDerivWithin_def, pullbackWithin_eq_localConnectionForm, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mfderivWithin_const,
        zero_apply, map_zero, add_zero,
        TangentBundle.continuousLinearMapAt_trivializationAt_self,
        TangentBundle.symmL_trivializationAt_self, mvfderivWithin_eq_fderivWithin]
      exact hβw.derivWithin hA
    rw [hfun]
    exact h.trans (by rw [hD, real_pseudoInner_comm w (β s₀)]; ring)
  rw [hJ0, zero_add, hE] at hcore
  -- at time `1` the velocity and the variation field are the derivatives of `exp_p`
  have hJ1 : mfderivWithin 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) (cov.expDomainAt p) (β s₀) w =
      (velocityWithin I (fun s : ℝ ↦ (maximalIntegralCurve cov.geodesicSpray
        (⟨p, β s⟩ : TangentBundle I M) 1).proj) A s₀).2 := by
    have hl : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, E) β A s₀ ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hβw.hasFDerivWithinAt
    have h2 := DFunLike.congr_fun ((hexp.hasMFDerivWithinAt.comp s₀ hl hβA).mfderivWithin
      hA.uniqueMDiffWithinAt) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s₀).symm 1)
    exact (congrArg (mfderivWithin 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) (cov.expDomainAt p)
      (β s₀)) (one_smul ℝ w).symm).trans h2.symm
  rw [cov.mfderivWithin_expAt_apply_self hvD, hJ1]
  exact hcore.trans (by rw [real_pseudoInner_comm w (β s₀)]; ring)

/-- **The Gauss lemma** (O'Neill, Lemma 5.1) on the domain `𝒟_p` of the exponential map, within
`𝒟_p`: for a Levi-Civita connection and every `v ∈ 𝒟_p`, the derivative of `exp_p` within `𝒟_p`
at `v` preserves the pairing of the radial direction with every direction `w` along which `𝒟_p`
extends from `v`, `⟪d(exp_p)_v v, d(exp_p)_v w⟫ = ⟪v, w⟫`, conjugate vectors and corners
included. -/
lemma IsPseudoLeviCivitaConnection.inner_mfderivWithin_expAt_radial
    (hcov : cov.IsPseudoLeviCivitaConnection) {p : M} {v w : TangentSpace I p}
    (hw : ∀ᶠ s in 𝓝[≥] (0 : ℝ), v + s • w ∈ cov.expDomainAt p) :
    pseudoInner ℝ
      (mfderivWithin 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) (cov.expDomainAt p) v v)
      (mfderivWithin 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) (cov.expDomainAt p) v w) =
      pseudoInner ℝ v w := by
  let v₀ : E := v
  let w₀ : E := w
  obtain ⟨ε, hε, hεD⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hw
  have hs₀ : (0 : ℝ) ∈ Ico 0 ε := left_mem_Ico.2 hε
  exact hcov.inner_mfderivWithin_expAt_radial_of_hasDerivWithinAt (β := fun s ↦ v₀ + s • w₀)
    hs₀ (uniqueDiffOn_Ico 0 ε 0 hs₀)
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffWithinAt
    (fun _ hs ↦ hεD hs) ((congrArg (v₀ + ·) (zero_smul ℝ w₀)).trans (add_zero v₀))
    ((((hasDerivAt_id (0 : ℝ)).smul_const w₀).const_add v₀).hasDerivWithinAt.congr_deriv
      (one_smul ℝ w₀))

/-- **The Gauss lemma** (O'Neill, Lemma 5.1) at every interior point `v` of the domain of the
exponential map: for a Levi-Civita connection, the differential of `exp_p` at `v` preserves the
pairing with the radial direction, `⟪d(exp_p)_v v, d(exp_p)_v w⟫ = ⟪v, w⟫`, with no hypothesis on
the base point, on the radial geodesic or on `d(exp_p)_v`; the form of
`IsPseudoLeviCivitaConnection.inner_mfderivWithin_expAt_radial` where `exp_p` is differentiable. -/
lemma IsPseudoLeviCivitaConnection.inner_mfderiv_expAt_radial
    (hcov : cov.IsPseudoLeviCivitaConnection) {p : M} {v : TangentSpace I p}
    (hv : v ∈ interior (cov.expDomainAt p)) (w : TangentSpace I p) :
    pseudoInner ℝ (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) v v)
      (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) v w) = pseudoInner ℝ v w := by
  have hD : cov.expDomainAt p ∈ 𝓝 v := mem_interior_iff_mem_nhds.1 hv
  have hline : Tendsto (fun s : ℝ ↦ v + s • w) (𝓝 0) (𝓝 v) := by
    have hc : Continuous fun s : ℝ ↦ v + s • w := by fun_prop
    exact hc.tendsto' 0 v (by rw [zero_smul, add_zero])
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), v + s • w ∈ cov.expDomainAt p := hline.eventually hD
  have h := hcov.inner_mfderivWithin_expAt_radial (nhdsWithin_le_nhds hev)
  have hm : mfderivWithin 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) (cov.expDomainAt p) v =
      mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) v :=
    mfderivWithin_of_mem_nhds hD
  rwa [hm] at h

end

end CovariantDerivative

end Gauss

/-!
## C. The Gauss lemma for the exponential map
-/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {n : ℕ∞} [IsManifold I (n + 2) M] [cov.ContMDiffCovariantDerivative n]

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

open PseudoRiemannian

public section

/-- `exp_p` read in the chart at `p`: for the Levi-Civita connection of a pseudo-Riemannian
manifold, `C^n` on a `C^(n+2)` manifold (`2 ≤ n`), there are `r > 0` and a `C^n` map `G` on
`ball 0 r ⊆ T_pM = E`, with values in the chart target, such that `exp_p = φ⁻¹ ∘ G` on the ball,
`G 0 = φ p` and `dG(0) = id`; the rays of `G` solve the geodesic equations
`d²G(y)(y, y) = -Γ(dG(y) y, dG(y) y)` of the metric in the chart, and the chart readout of
`d(exp_p)_v` is `dG(v)`. Here `G = X(φ p, ·)` (`CovariantDerivative.exists_exp_eq_extChartAt_symm`)
and the rays are geodesics (`CovariantDerivative.exp_smul_velocity`). -/
lemma exists_extChartAt_exp (hcov : cov.IsPseudoLeviCivitaConnection) (hn : 2 ≤ n) (p : M) :
    ∃ r > (0 : ℝ), ∃ G : E → E, ContDiffOn ℝ n G (ball 0 r) ∧
      (∀ y ∈ ball (0 : E) r, G y ∈ (extChartAt I p).target ∧
        cov.exp ⟨p, y⟩ = (extChartAt I p).symm (G y)) ∧
      G 0 = extChartAt I p p ∧ fderiv ℝ G 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ y ∈ ball (0 : E) r, fderiv ℝ (fderiv ℝ G) y y y =
        -christoffel (metricInChart I p) (G y) (fderiv ℝ G y y) (fderiv ℝ G y y)) ∧
      ∀ v ∈ ball (0 : E) r, ∀ u : E,
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (cov.exp ⟨p, v⟩)
          (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) v u) = fderiv ℝ G v u := by
  have hn1' : 1 ≤ n := le_trans (by norm_num) hn
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn1'
  have hninf : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := n + 2) (add_le_add_right (show (1 : ℕ∞ω) ≤ 2 by norm_num) _)
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivative cov 1 := ContMDiffCovariantDerivative.of_le cov hn1 hninf
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  obtain ⟨V, hV, hV0, X, hX, hXT, hexp⟩ :=
    cov.exists_exp_eq_extChartAt_symm hn1' (p := p) BoundarylessManifold.isInteriorPoint
  set φ := extChartAt I p with hφ
  set eT := trivializationAt E (TangentSpace I) p with heT
  set z₀ := φ p with hz₀
  set G : E → E := fun w ↦ X (z₀, w) with hGdef
  set Vf : Set E := (fun w : E ↦ (z₀, w)) ⁻¹' V with hVf
  have hVfo : IsOpen Vf := hV.preimage (continuous_const.prodMk continuous_id)
  have h0Vf : (0 : E) ∈ Vf := hV0
  have hpw (w : E) : (eT ⟨p, w⟩).2 = w := TangentBundle.trivializationAt_mk_self_snd (I := I) p w
  have hexpV (w : E) (hw : w ∈ Vf) := hexp ⟨p, w⟩ (mem_chart_source H p) (by rw [hpw]; exact hw)
  have hGT (w : E) (hw : w ∈ Vf) : G w ∈ φ.target := hXT hw
  have hrep (w : E) (hw : w ∈ Vf) : cov.exp ⟨p, w⟩ = φ.symm (G w) := by
    rw [(hexpV w hw).2, hpw]
  have hGn : ContDiffOn ℝ n G Vf :=
    hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun w hw ↦ hw
  have hGd : ContDiffOn ℝ 2 G Vf :=
    hGn.of_le (by simpa using (WithTop.coe_le_coe.mpr hn : ((2 : ℕ∞) : ℕ∞ω) ≤ n))
  -- `dG(0) = id` and `G 0 = φ p`
  have hφexp : (fun w : E ↦ φ (cov.exp ⟨p, w⟩)) =ᶠ[𝓝 0] G := by
    filter_upwards [hVfo.mem_nhds h0Vf] with w hw
    rw [hrep w hw]
    exact φ.right_inv (hGT w hw)
  have hG0 : fderiv ℝ G 0 = ContinuousLinearMap.id ℝ E :=
    ((cov.hasFDerivAt_extChartAt_exp (p := p) BoundarylessManifold.isInteriorPoint)
      |>.congr_of_eventuallyEq hφexp.symm).fderiv
  have hGz : G 0 = z₀ := by
    rw [← hφexp.eq_of_nhds]
    exact congrArg φ (cov.exp_zero p)
  -- a ball inside `Vf`
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hVfo 0 h0Vf
  -- the metric in the chart
  set g := metricInChart I p with hgdef
  have hgopen : IsOpen φ.target := isOpen_extChartAt_target p
  -- the rays of `G` are geodesics
  have hray (y : E) (hy : y ∈ ball (0 : E) r) : fderiv ℝ (fderiv ℝ G) y y y =
      -christoffel g (G y) (fderiv ℝ G y y) (fderiv ℝ G y y) := by
    have hyV := hrB hy
    obtain ⟨γ, hvel, s, hs, hsc, hs01, hgeo⟩ := (hexpV y hyV).1
    have h0s : (0 : ℝ) ∈ s := hs01 ⟨le_rfl, zero_le_one⟩
    have h1s : (1 : ℝ) ∈ s := hs01 ⟨zero_le_one, le_rfl⟩
    -- along `s`, `γ` is the ray of `exp_p` through `y`
    have hexpγ (t : ℝ) (ht : t ∈ s) : cov.exp ⟨p, t • y⟩ = γ t := by
      have h := cov.exp_smul_velocity hs hsc h0s (fun t ht ↦ (hgeo t ht).1)
        (fun t ht ↦ (hgeo t ht).2) ht
      have hpt : (⟨γ 0, t • (velocity I γ 0).2⟩ : TangentBundle I M) = ⟨p, t • y⟩ := by
        change (⟨(velocity I γ 0).proj, t • (velocity I γ 0).2⟩ : TangentBundle I M) = _
        rw [hvel]
        rfl
      rwa [hpt] at h
    set J := s ∩ (fun t : ℝ ↦ t • y) ⁻¹' Vf with hJdef
    have hJ : IsOpen J := hs.inter (hVfo.preimage (continuous_id.smul continuous_const))
    have h1J : (1 : ℝ) ∈ J := ⟨h1s, by simpa using hyV⟩
    have hloc : (φ ∘ γ) =ᶠ[𝓝 1] fun t ↦ G (t • y) := by
      filter_upwards [hJ.mem_nhds h1J] with t ht
      rw [Function.comp_apply, ← hexpγ t ht.1, hrep _ ht.2, φ.right_inv (hGT _ ht.2)]
    have hγs : γ 1 ∈ (chartAt H p).source := by
      rw [← hexpγ 1 h1s, one_smul, hrep y hyV, ← extChartAt_source (I := I)]
      exact φ.map_target (hGT y hyV)
    have hode := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt 1
      (cov.hasDerivAt_extChartAt_of_acceleration_eq_zero γ hγs (hgeo 1 h1s).1 (hgeo 1 h1s).2)
    -- the chart velocity of `γ` near `1` is `dG(t y) y`
    have hcurve (t : ℝ) (ht : t ∈ J) :
        HasDerivAt (fun t : ℝ ↦ G (t • y)) (fderiv ℝ G (t • y) y) t :=
      HasFDerivAt.comp_hasDerivAt (l := G) (l' := fderiv ℝ G (t • y)) t
        ((hGd.differentiableOn (by norm_num) _ ht.2).differentiableAt
          (hVfo.mem_nhds ht.2)).hasFDerivAt
        (by simpa using (hasDerivAt_id t).smul_const y)
    have hdev : deriv (φ ∘ γ) =ᶠ[𝓝 1] fun t ↦ fderiv ℝ G (t • y) y := by
      filter_upwards [hloc.deriv, hJ.mem_nhds h1J] with t h1 h2
      rw [h1, (hcurve t h2).deriv]
    have hode' : HasDerivAt (deriv (φ ∘ γ))
        (-cov.connectionCoeff p (φ (γ 1)) (deriv (φ ∘ γ) 1) (deriv (φ ∘ γ) 1)) 1 := hode
    have h2 := hode'.congr_of_eventuallyEq hdev.symm
    have hGy2 : ContDiffAt ℝ 2 G y := hGd.contDiffAt (hVfo.mem_nhds hyV)
    have h3 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (t • y) y)
        (fderiv ℝ (fderiv ℝ G) y y y) 1 := by
      have hD2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) y) ((1 : ℝ) • y) := by
        rw [one_smul]
        exact ((hGy2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have h1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (t • y)) (fderiv ℝ (fderiv ℝ G) y y) 1 :=
        HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ G) (l' := fderiv ℝ (fderiv ℝ G) y) 1 hD2
          (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const y)
      simpa using h1.clm_apply (hasDerivAt_const (1 : ℝ) y)
    have hz1 : φ (γ 1) = G y := by simpa using hloc.eq_of_nhds
    have hd1 : deriv (φ ∘ γ) 1 = fderiv ℝ G y y := by simpa using hdev.eq_of_nhds
    rw [h3.unique h2, hz1, hd1, hcov.connectionCoeff_eq_christoffel (hGT y hyV)]
  refine ⟨r, hr, G, hGn.mono hrB, fun y hy ↦ ⟨hGT y (hrB hy), hrep y (hrB hy)⟩, hGz, hG0, hray,
    fun v hv u ↦ ?_⟩
  have hvV := hrB hv
  set f : E → M := fun u ↦ cov.exp ⟨p, u⟩ with hf
  have hxs : f v ∈ (chartAt H p).source := by
    change cov.exp ⟨p, v⟩ ∈ _
    rw [hrep v hvV, ← extChartAt_source (I := I)]
    exact φ.map_target (hGT v hvV)
  -- the chart readout of `d(exp_p)_v` is `dG(v)`
  have hfeq : f =ᶠ[𝓝 v] φ.symm ∘ G := by
    filter_upwards [hVfo.mem_nhds hvV] with u hu using hrep u hu
  have hφf : φ ∘ f =ᶠ[𝓝 v] G := by
    filter_upwards [hVfo.mem_nhds hvV] with u hu
    change φ (cov.exp ⟨p, u⟩) = G u
    rw [hrep u hu, φ.right_inv (hGT u hu)]
  have hGv : DifferentiableAt ℝ G v :=
    (hGd.differentiableOn (by norm_num) _ hvV).differentiableAt (hVfo.mem_nhds hvV)
  have hfm : MDifferentiableAt 𝓘(ℝ, E) I f v := by
    have hs : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (G v) :=
      (mdifferentiableOn_extChartAt_symm (I := I) (x := p) (G v) (hGT v hvV)).mdifferentiableAt
        (hgopen.mem_nhds (hGT v hvV))
    exact (hs.comp v hGv.mdifferentiableAt).congr_of_eventuallyEq hfeq
  have hc := mfderiv_comp v (mdifferentiableAt_extChartAt (I := I) hxs) hfm
  rw [hφf.mfderiv_eq, mfderiv_eq_fderiv] at hc
  rw [← VectorField.mfderiv_extChartAt_apply_eq_trivializationAt hxs]
  exact (ContinuousLinearMap.ext_iff.mp hc u).symm

/-- `exp_p` read in the chart at `p`, on a small ball: `exists_extChartAt_exp` with the ball
shrunk so that `exp_p` maps it into a prescribed neighbourhood `s` of `p`. -/
lemma exists_extChartAt_exp_of_mem_nhds (hcov : cov.IsPseudoLeviCivitaConnection) (hn : 2 ≤ n)
    (p : M) {s : Set M} (hs : s ∈ 𝓝 p) :
    ∃ r > (0 : ℝ), ∃ G : E → E, ContDiffOn ℝ n G (ball 0 r) ∧
      (∀ y ∈ ball (0 : E) r, G y ∈ (extChartAt I p).target ∧
        cov.exp ⟨p, y⟩ = (extChartAt I p).symm (G y) ∧ (extChartAt I p).symm (G y) ∈ s) ∧
      G 0 = extChartAt I p p ∧ fderiv ℝ G 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ y ∈ ball (0 : E) r, fderiv ℝ (fderiv ℝ G) y y y =
        -christoffel (metricInChart I p) (G y) (fderiv ℝ G y y) (fderiv ℝ G y y)) ∧
      ∀ v ∈ ball (0 : E) r, ∀ u : E,
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (cov.exp ⟨p, v⟩)
          (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) v u) = fderiv ℝ G v u := by
  obtain ⟨r, hr, G, hGn, hGT, hGz, hG0, hray, hread⟩ := hcov.exists_extChartAt_exp hn p
  have hGc : ContinuousAt G 0 := hGn.continuousOn.continuousAt (ball_mem_nhds _ hr)
  have hc : ContinuousAt ((extChartAt I p).symm ∘ G) 0 :=
    ContinuousAt.comp (by rw [hGz]; exact continuousAt_extChartAt_symm p) hGc
  have hs' : s ∈ 𝓝 (((extChartAt I p).symm ∘ G) 0) := by
    rw [Function.comp_apply, hGz, extChartAt_to_inv]
    exact hs
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : E) hr) (hc.preimage_mem_nhds hs'))
  refine ⟨ρ, hρ, G, hGn.mono fun y hy ↦ (hρs hy).1, fun y hy ↦
    ⟨(hGT y (hρs hy).1).1, (hGT y (hρs hy).1).2, (hρs hy).2⟩, hGz, hG0,
    fun y hy ↦ hray y (hρs hy).1, fun v hv ↦ hread v (hρs hv).1⟩

/-- **The Gauss lemma on a ball** around `0` in `T_pM`, on a manifold without boundary: the
domain of `exp_p` is open, so it contains a ball around `0`, on which
`CovariantDerivative.IsPseudoLeviCivitaConnection.inner_mfderiv_expAt_radial` applies. -/
lemma exists_inner_mfderiv_exp (hcov : cov.IsPseudoLeviCivitaConnection) (hn : 2 ≤ n) (p : M) :
    ∃ r > (0 : ℝ), ∀ v ∈ ball (0 : E) r, ∀ w : E,
      pseudoInner ℝ (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) v v)
          (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) v w) =
        pseudoInner ℝ (show TangentSpace I p from v) (show TangentSpace I p from w) := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast le_trans (by norm_num) hn
  have hn2 : (n : ℕ∞ω) + 1 ≤ n + 2 := add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) _
  have : IsManifold I (n + 1) M := IsManifold.of_le (n := n + 2) hn2
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hninf : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have : ContMDiffCovariantDerivative cov 1 := ContMDiffCovariantDerivative.of_le cov hn1 hninf
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff (α := E)).1 (cov.isOpen_expDomainAt p) 0
    (cov.zero_mem_expDomainAt p)
  refine ⟨r, hr, fun v hv w ↦ hcov.inner_mfderiv_expAt_radial (v := v) ?_ w⟩
  rw [(cov.isOpen_expDomainAt p).interior_eq]
  exact hball hv

end

end CovariantDerivative.IsPseudoLeviCivitaConnection

end Manifold

/-!
## D. The Gauss lemma of the metric
-/

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [CovariantDerivative.ContMDiffCovariantDerivative
    (CovariantDerivative.pseudoLeviCivitaConnection I M) 1]

namespace PseudoRiemannian

public section

open CovariantDerivative

/-- **The Gauss lemma** (O'Neill, Lemma 5.1) for the exponential map of the metric, on its
domain `𝒟_p`, within `𝒟_p`: `⟪d(exp_p)_v v, d(exp_p)_v w⟫ = ⟪v, w⟫` for every direction `w` along
which `𝒟_p` extends from `v`, in every signature, corners included. The proof uses a `C¹`
Levi-Civita connection; the instance
`CovariantDerivative.instContMDiffCovariantDerivativePseudoLeviCivitaConnectionOne` supplies it
for a `C²` metric on a `C³` manifold. -/
lemma inner_mfderivWithin_expAt_radial {p : M} {v w : TangentSpace I p}
    (hw : ∀ᶠ s in 𝓝[≥] (0 : ℝ), v + s • w ∈ (pseudoLeviCivitaConnection I M).expDomainAt p) :
    pseudoInner ℝ
      (mfderivWithin 𝓘(ℝ, E) I (fun u : E ↦ (pseudoLeviCivitaConnection I M).expAt p u)
        ((pseudoLeviCivitaConnection I M).expDomainAt p) v v)
      (mfderivWithin 𝓘(ℝ, E) I (fun u : E ↦ (pseudoLeviCivitaConnection I M).expAt p u)
        ((pseudoLeviCivitaConnection I M).expDomainAt p) v w) =
      pseudoInner ℝ v w :=
  (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I).inner_mfderivWithin_expAt_radial hw

/-- **The Gauss lemma** (O'Neill, Lemma 5.1) for the exponential map of the metric, at every
interior point of its domain: `⟪d(exp_p)_v v, d(exp_p)_v w⟫ = ⟪v, w⟫`, in every signature, corners
included. -/
lemma inner_mfderiv_expAt_radial {p : M} {v : TangentSpace I p}
    (hv : v ∈ interior ((pseudoLeviCivitaConnection I M).expDomainAt p)) (w : TangentSpace I p) :
    pseudoInner ℝ (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ (pseudoLeviCivitaConnection I M).expAt p u) v v)
      (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ (pseudoLeviCivitaConnection I M).expAt p u) v w) =
      pseudoInner ℝ v w :=
  (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I).inner_mfderiv_expAt_radial hv w

end

end PseudoRiemannian

end Metric
