/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Christoffel symbols of a field of bilinear forms

A field of bilinear forms `g : V → (V →L[ℝ] V →L[ℝ] ℝ)` on a finite-dimensional real vector space,
of any signature and not necessarily constant, has Christoffel symbols (O'Neill, Definition 3.12)
given by the Koszul formula `g(Γ(u, v), w) = (∂_u g(v, w) + ∂_v g(u, w) - ∂_w g(u, v)) / 2`, raised
with the inverse of `g` (O'Neill, Proposition 3.13(2)). The formula makes sense for any field of
forms: `christoffel g x` depends only on the germ of `g` at `x`; the Koszul identity needs only
`g x` invertible and symmetry needs `g` symmetric near `x`.

## i. Overview

They describe the Levi-Civita connection in coordinates. The metric of a pseudo-Riemannian
manifold in the chart at `x₀` is the field `PseudoRiemannian.metricInChart I x₀`, and the connection
coefficients of every Levi-Civita connection in that chart are `christoffel (metricInChart I x₀)`
(`CovariantDerivative.IsPseudoLeviCivitaConnection.connectionCoeff_eq_christoffel`); vector spaces
and their open subsets read the metric through a field of forms in the identity chart
(`VectorSpace.lean`, `OpenSubset.lean`).

* `PseudoRiemannian.christoffel g x`: the Christoffel symbols `Γ(x) : V →L[ℝ] V →L[ℝ] V` of a
  field of forms `g : V → (V →L[ℝ] V →L[ℝ] ℝ)`.

**Implementation notes**

`christoffel g` is a map `V → V →L[ℝ] V →L[ℝ] V`, so its derivative is an ordinary `fderiv`.
Its definition sums bilinear maps, never trilinear ones: at Lean's default
`maxSynthPendingDepth`, which this library keeps (Mathlib builds with `3`), instance search does
not find the norm on a triple `→L` tower.

## ii. Key results

* `PseudoRiemannian.apply_christoffel`: the Koszul formula where `g x` is invertible;
  `christoffel_apply` writes `Γ` with `(g x)⁻¹`.
* `PseudoRiemannian.fderiv_apply₂`, `fderiv_comm_of_eventually_symm`, `christoffel_comm`:
  evaluation and symmetry of `∂g`, and symmetry of `Γ` for `g` symmetric near `x`.
* `PseudoRiemannian.isInvertible_of_nondegenerate`, `contDiffOn_christoffel`,
  `fderiv_christoffel_apply`, `Filter.EventuallyEq.christoffel_eq`: invertibility from
  nondegeneracy, regularity on an open set, derivatives read componentwise, and locality.
* `PseudoRiemannian.christoffel_smul`: the Christoffel symbols of a conformal change `φ g`.
* `PseudoRiemannian.christoffel_eq_zero_of_fderiv_eq_zero`, `christoffel_const`: a form with
  vanishing derivative has zero symbols; constant forms (O'Neill, Lemma 3.14).

## iii. Table of contents

- A. The Christoffel symbols of a field of forms

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 3.
-/

open ContinuousLinearMap
open scoped ContDiff Topology

/-!
## A. The Christoffel symbols of a field of forms
-/

section Field

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace PseudoRiemannian

@[expose] public section

/-- The Christoffel symbols of a field of forms `g : V → (V →L[ℝ] V →L[ℝ] ℝ)` at `x`, by the
Koszul formula `g(Γ(u, v), w) = (∂_u g(v, w) + ∂_v g(u, w) - ∂_w g(u, v)) / 2`, raised with
`(g x)⁻¹` (O'Neill, Proposition 3.13(2)). Only the germ of `g` at `x` enters, so `g` may be a
metric on an open subset read in the chart and extended arbitrarily. -/
noncomputable def christoffel (g : V → V →L[ℝ] V →L[ℝ] ℝ) (x : V) : V →L[ℝ] V →L[ℝ] V :=
  let D := fderiv ℝ g x
  let S : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] V :=
    compL ℝ V (V →L[ℝ] ℝ) V (g x).inverse
  let C : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
    ((flipₗᵢ ℝ V V ℝ : (V →L[ℝ] V →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) :
      (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) ∘L D.flip
  (2⁻¹ : ℝ) • (S ∘L D + S ∘L D.flip - S ∘L C)

end

public section

variable {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V}

/-- `Γ(u, v)` raises the Koszul covector `w ↦ (∂_u g(v, w) + ∂_v g(u, w) - ∂_w g(u, v)) / 2`. -/
lemma christoffel_apply (g : V → V →L[ℝ] V →L[ℝ] ℝ) (x u v : V) :
    christoffel g x u v = (g x).inverse ((2⁻¹ : ℝ) •
      (fderiv ℝ g x u v + fderiv ℝ g x v u - ((fderiv ℝ g x).flip u).flip v)) := by
  simp only [christoffel, smul_apply, sub_apply, add_apply, comp_apply, compL_apply, map_smul,
    map_sub, map_add]
  simp

/-- The **Koszul formula** at a point where `g x` is invertible; symmetry is not used. -/
lemma apply_christoffel (hx : (g x).IsInvertible) (u v w : V) :
    g x (christoffel g x u v) w =
      (fderiv ℝ g x u v w + fderiv ℝ g x v u w - fderiv ℝ g x w u v) / 2 := by
  rw [christoffel_apply, hx.self_apply_inverse]
  simp only [smul_apply, sub_apply, add_apply, flip_apply, smul_eq_mul]
  ring

/-- At a point of differentiability, `∂_h f(u, v)` is the derivative of `f(u, v)`. -/
lemma fderiv_apply₂ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → V →L[ℝ] V →L[ℝ] W} (hd : DifferentiableAt ℝ f x) (h u v : V) :
    fderiv ℝ f x h u v = fderiv ℝ (fun y ↦ f y u v) x h := by
  rw [fderiv_clm_apply (hd.clm_apply (differentiableAt_const u)) (differentiableAt_const v),
    fderiv_clm_apply hd (differentiableAt_const u)]
  simp

/-- A field of forms symmetric near `x` has a symmetric derivative at `x`. -/
lemma fderiv_comm_of_eventually_symm (hs : ∀ᶠ y in 𝓝 x, ∀ u v, g y u v = g y v u)
    (h u v : V) : fderiv ℝ g x h u v = fderiv ℝ g x h v u := by
  by_cases hd : DifferentiableAt ℝ g x
  · have he : (fun y ↦ g y u v) =ᶠ[𝓝 x] fun y ↦ g y v u := by
      filter_upwards [hs] with y hy using hy u v
    rw [fderiv_apply₂ hd, fderiv_apply₂ hd, he.fderiv_eq]
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- The Christoffel symbols are symmetric where the form is symmetric near `x`; at a
degenerate point both sides vanish, `(g x).inverse` being `0`. -/
lemma christoffel_comm (hs : ∀ᶠ y in 𝓝 x, ∀ u v, g y u v = g y v u) (u v : V) :
    christoffel g x u v = christoffel g x v u := by
  by_cases hx : (g x).IsInvertible
  · refine hx.injective (ext fun w ↦ ?_)
    rw [apply_christoffel hx, apply_christoffel hx, fderiv_comm_of_eventually_symm hs w u v]
    ring
  · simp [christoffel_apply, inverse_of_not_isInvertible hx]

/-- A nondegenerate form on a finite-dimensional space is an isomorphism onto the dual:
`v ↦ B v` is injective, and `V` and its dual have the same dimension. No symmetry is needed. -/
lemma isInvertible_of_nondegenerate [FiniteDimensional ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ}
    (nondegenerate : ∀ v, (∀ w, B v w = 0) → v = 0) : B.IsInvertible := by
  have hinj : Function.Injective B := fun v w h ↦ sub_eq_zero.mp
    (nondegenerate _ fun u ↦ by simp [show B v = B w from h])
  have hrank : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq B.toLinearMap hinj hrank).toContinuousLinearEquiv,
    rfl⟩

/-- Regularity of the Christoffel symbols: on an open set where `g` is `C^{n+1}` and
invertible, `Γ` is `C^n`. -/
lemma contDiffOn_christoffel [FiniteDimensional ℝ V] {n : ℕ∞ω} {s : Set V} (hs : IsOpen s)
    (hg : ContDiffOn ℝ (n + 1) g s) (hinv : ∀ x ∈ s, (g x).IsInvertible) :
    ContDiffOn ℝ n (christoffel g) s := by
  have hD := hg.fderiv_of_isOpen hs le_rfl
  have hI : ContDiffOn ℝ n (fun x ↦ (g x).inverse) s := fun x hx ↦
    ((hinv x hx).contDiffAt_map_inverse.comp x
      ((hg.of_le le_self_add).contDiffAt (hs.mem_nhds hx))).contDiffWithinAt
  have hD2 (a b : V) : ContDiffOn ℝ n (fun x ↦ fderiv ℝ g x a b) s :=
    (hD.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hD3 (a b : V) : ContDiffOn ℝ n (fun x ↦ ((fderiv ℝ g x).flip a).flip b) s := by
    rw [contDiffOn_clm_apply]
    intro w
    simpa only [flip_apply] using
      ((hD.clm_apply contDiffOn_const).clm_apply contDiffOn_const).clm_apply contDiffOn_const
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro v
  simp_rw [christoffel_apply]
  exact hI.clm_apply ((((hD2 u v).add (hD2 v u)).sub (hD3 u v)).const_smul _)

/-- At a point of differentiability, `∂_h Γ(u, v)` is the derivative of the vector `Γ(u, v)`. -/
lemma fderiv_christoffel_apply (hd : DifferentiableAt ℝ (christoffel g) x) (h u v : V) :
    fderiv ℝ (christoffel g) x h u v = fderiv ℝ (fun y ↦ christoffel g y u v) x h :=
  fderiv_apply₂ hd h u v

/-- The Christoffel symbols of a conformal change `φ g`, at a point where `φ x ≠ 0`, `g x` is
invertible and both are differentiable:
`Γ^{φ g}(u, v) = Γ^g(u, v) + (dφ(u) v + dφ(v) u - g(u, v) dφ♯) / (2φ)`, with `dφ♯` raised through
the first slot of `g` (`g(dφ♯, w) = dφ(w)`). Neither symmetry nor a sign of `φ` is used; for
`φ = e^{2f}` the correction is `df(u) v + df(v) u - g(u, v) df♯`. -/
lemma christoffel_smul {φ : V → ℝ} (hφ : DifferentiableAt ℝ φ x) (hg : DifferentiableAt ℝ g x)
    (hφx : φ x ≠ 0) (hx : (g x).IsInvertible) (u v : V) :
    christoffel (fun y ↦ φ y • g y) x u v = christoffel g x u v +
      (2 * φ x)⁻¹ • (fderiv ℝ φ x u • v + fderiv ℝ φ x v • u -
        g x u v • (g x).inverse (fderiv ℝ φ x)) := by
  have hx' : (φ x • g x).IsInvertible := .of_inverse (g := (φ x)⁻¹ • (g x).inverse)
    (by rw [smul_comp, comp_smul, smul_smul, mul_inv_cancel₀ hφx, one_smul,
      hx.self_comp_inverse])
    (by rw [smul_comp, comp_smul, smul_smul, inv_mul_cancel₀ hφx, one_smul,
      hx.inverse_comp_self])
  -- At the lakefile's `maxSynthPendingDepth` this instance is not found by search.
  have : IsBoundedSMul ℝ (V →L[ℝ] V →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] ℝ)
  refine hx'.injective (ext fun w ↦ ?_)
  rw [apply_christoffel (g := fun y ↦ φ y • g y) hx',
    fderiv_fun_smul (F := V →L[ℝ] V →L[ℝ] ℝ) hφ hg]
  simp only [smul_apply, add_apply, smulRight_apply, map_add, map_smul, map_sub, smul_eq_mul,
    sub_apply, apply_christoffel hx, hx.self_apply_inverse]
  field_simp
  ring

/-- A field of forms with vanishing derivative at `x` has vanishing Christoffel symbols there. -/
lemma christoffel_eq_zero_of_fderiv_eq_zero (h : fderiv ℝ g x = 0) : christoffel g x = 0 := by
  simp [christoffel, h]

/-- A constant form has vanishing Christoffel symbols (O'Neill, Lemma 3.14). -/
lemma christoffel_const (B : V →L[ℝ] V →L[ℝ] ℝ) : christoffel (fun _ ↦ B) = 0 := by
  funext x
  simp [christoffel, fderiv_const_apply]

end

end PseudoRiemannian

open PseudoRiemannian in
/-- The Christoffel symbols at `x` depend only on the germ of the form at `x`. -/
public lemma Filter.EventuallyEq.christoffel_eq {g₁ g₂ : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V}
    (h : g₁ =ᶠ[𝓝 x] g₂) : christoffel g₁ x = christoffel g₂ x := by
  simp only [christoffel, h.fderiv_eq, h.eq_of_nhds]

end Field
