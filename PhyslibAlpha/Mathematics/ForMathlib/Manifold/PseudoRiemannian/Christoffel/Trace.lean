/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Christoffel
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Deriv.Det
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.Trace

/-!
# The contracted Christoffel symbols and the volume density

For a field of bilinear forms `g : V → (V →L[ℝ] V →L[ℝ] ℝ)`, of any signature, the contraction
of its Christoffel symbols `Γ = PseudoRiemannian.christoffel g` is the logarithmic derivative of
its volume density.

## i. Overview

In a basis `b` of `V`, with Gram matrix `G(y) = (g y (b i) (b j))`,

`tr (u ↦ Γ(u, v)) = ½ tr (g⁻¹ ∘ ∂_v g) = ∂_v √|det G| / √|det G|`,

i.e. `Γ^i_{ij} = ∂_j log √|det G|`. The first equality is the Koszul formula: of its three terms,
the two that differentiate along the traced slot are transposes of each other, and the trace
against the symmetric form `g⁻¹` does not see transposition
(`ContinuousLinearMap.trace_inverse_comp_flip`). The second is Jacobi's formula
(`Matrix.hasDerivAt_det`) along the lines `s ↦ x + s • v`, with
`tr (adj G · ∂_v G) = det G · tr (g⁻¹ ∘ ∂_v g)` (`ContinuousLinearMap.trace_adjugate_mul_gram`).
In a chart, it identifies the divergence of a Levi-Civita connection with the divergence of the
volume density
(`CovariantDerivative.IsPseudoLeviCivitaConnection.divergence_eq_trace_fderiv_sqrt_smul_div`);
`√|det G|` on frames is the shape of the volume density of a field of forms.

No nondegeneracy is assumed in the contracted identities. At a degenerate form the junk value
`(g x).inverse = 0` makes the left sides vanish; then `det G(x) = 0`, `√|det G|` has a minimum at
`x`, its derivative vanishes and `a / 0 = 0`. Off finite dimension `LinearMap.trace` is `0`.

## ii. Key results

* `ContinuousLinearMap.apply_inverse_comm`, `trace_inverse_comp_flip`: the inverse of a
  symmetric form is symmetric, and the trace against it does not see transposition,
  `tr (B⁻¹ ∘ βᵗ) = tr (B⁻¹ ∘ β)`.
* `ContinuousLinearMap.det_gram_ne_zero_iff`, `trace_adjugate_mul_gram`: the Gram determinant
  of a form in a basis is nonzero exactly when the form is invertible, and
  `tr (adj G_B · G_H) = det G_B · tr (B⁻¹ ∘ H)`.
* `PseudoRiemannian.trace_christoffel`, `trace_christoffel_flip`: the contracted Christoffel
  symbols, `Γ^i_{ji} = ½ tr (g⁻¹ ∂_j g)` for `g x` symmetric, and `Γ^i_{ij}` likewise for `g`
  symmetric near `x`.
* `PseudoRiemannian.fderiv_det_gram_apply`, `fderiv_det_gram_apply_of_isInvertible`: Jacobi's
  formula for a field of forms, `∂_v det G = tr (adj G · ∂_v G) = det G · tr (g⁻¹ ∂_v g)`.
* `PseudoRiemannian.differentiableAt_sqrt_abs_det_gram`, `fderiv_sqrt_abs_det_gram_apply`:
  `√|det G|` is differentiable where `g` is and is nondegenerate, and
  `∂_v √|det G| = ½ tr (g⁻¹ ∂_v g) √|det G|` wherever `g` is differentiable.
* `PseudoRiemannian.trace_christoffel_flip_eq_div`: `Γ^i_{ij} = ∂_j √|det G| / √|det G|`.

## iii. Table of contents

- A. Traces against a symmetric form
- B. The contracted Christoffel symbols
- C. Jacobi's formula and the volume density

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Proposition 3.13 (the Christoffel symbols of a metric), Lemma 7.19 (the volume
  element `√|det g|`) and Exercise 7.5.
* Shlomo Sternberg, *Semi-Riemann Geometry and General Relativity*, lecture notes (2003).
-/

open ContinuousLinearMap
open scoped Topology

public section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-!
## A. Traces against a symmetric form
-/

namespace ContinuousLinearMap

/-- The inverse of a symmetric form is symmetric: `ω (B⁻¹ η) = η (B⁻¹ ω)`, since
`ω = B (B⁻¹ ω)`. At a degenerate form both sides are `0`, the junk value of `inverse`. -/
lemma apply_inverse_comm {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ u w, B u w = B w u)
    (ω η : V →L[ℝ] ℝ) : ω (B.inverse η) = η (B.inverse ω) := by
  by_cases h : B.IsInvertible
  · conv_lhs => rw [← h.self_apply_inverse ω]
    conv_rhs => rw [← h.self_apply_inverse η]
    exact hB _ _
  · simp [inverse_of_not_isInvertible h]

/-- The trace against a symmetric form does not see transposition:
`tr (B⁻¹ ∘ βᵗ) = tr (B⁻¹ ∘ β)` for every bilinear form `β`, `βᵗ = β.flip`. The transpose of
`B⁻¹ ∘ βᵗ` is `β ∘ B⁻¹` on the dual, because `B⁻¹` is symmetric, and `tr (β ∘ B⁻¹) =
tr (B⁻¹ ∘ β)`. For `B` a metric this is `PseudoInnerProductSpace.metricTrace_eq_of_apply_eq`.
In infinite dimension both traces are `0`. -/
lemma trace_inverse_comp_flip {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ u w, B u w = B w u)
    (β : V →L[ℝ] V →L[ℝ] ℝ) :
    LinearMap.trace ℝ V (B.inverse ∘L β.flip).toLinearMap =
      LinearMap.trace ℝ V (B.inverse ∘L β).toLinearMap := by
  by_cases hV : FiniteDimensional ℝ V
  · let e : (V →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ V := LinearMap.toContinuousLinearMap.symm
    have key : Module.Dual.transpose (R := ℝ) (B.inverse ∘L β.flip).toLinearMap =
        e.conj (β ∘L B.inverse).toLinearMap := by
      refine LinearMap.ext fun φ ↦ LinearMap.ext fun u ↦ ?_
      rw [LinearEquiv.conj_apply, Module.Dual.transpose_apply]
      have h := apply_inverse_comm hB (LinearMap.toContinuousLinearMap φ) (β.flip u)
      rw [LinearMap.coe_toContinuousLinearMap', flip_apply] at h
      simpa [e] using h
    rw [← LinearMap.trace_transpose', key, LinearMap.trace_conj']
    exact LinearMap.trace_comp_comm' (B.inverse : (V →L[ℝ] ℝ) →ₗ[ℝ] V)
      (β : V →ₗ[ℝ] V →L[ℝ] ℝ)
  · have h : ¬∃ s : Finset V, Nonempty (Module.Basis s ℝ V) :=
      fun ⟨_, ⟨b⟩⟩ ↦ hV (Module.Finite.of_basis b)
    rw [LinearMap.trace, dite_eq_right h, LinearMap.zero_apply, LinearMap.zero_apply]

section Gram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)

/-- The Gram determinant detects invertibility: in a basis `b`, `det (B (b i) (b j)) ≠ 0`
exactly when `B : V →L V⋆` is invertible, in every signature. -/
lemma det_gram_ne_zero_iff {B : V →L[ℝ] V →L[ℝ] ℝ} :
    (Matrix.of fun i j ↦ B (b i) (b j)).det ≠ 0 ↔ B.IsInvertible := by
  have := Module.Finite.of_basis b
  have hM : (Matrix.of fun i j ↦ B (b i) (b j)) =
      LinearMap.toMatrix₂ b b (ContinuousLinearMap.toLinearMap₁₂ B) := by
    ext i j
    rw [LinearMap.toMatrix₂_apply]
    rfl
  rw [hM, ← LinearMap.separatingLeft_iff_det_ne_zero]
  refine ⟨fun h ↦ PseudoRiemannian.isInvertible_of_nondegenerate fun v hv ↦ h v hv,
    fun h v hv ↦ h.injective (ext fun w ↦ ?_)⟩
  simpa using hv w

/-- The trace against an invertible form in a basis: with Gram matrices `G_B`, `G_H`,
`tr (adj G_B · G_H) = det G_B · tr (B⁻¹ ∘ H)`. Indeed `G_H = Mᵀ G_B` for `M` the matrix of
`B⁻¹ ∘ H`, and `G_B · adj G_B = det G_B`. No symmetry is used. For `B` a metric this is
`PseudoInnerProductSpace.trace_inv_gram_mul_gram_eq_metricTrace` times `det G_B`. -/
lemma trace_adjugate_mul_gram {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : B.IsInvertible)
    (H : V →L[ℝ] V →L[ℝ] ℝ) :
    ((Matrix.of fun i j ↦ B (b i) (b j)).adjugate * Matrix.of fun i j ↦ H (b i) (b j)).trace =
      (Matrix.of fun i j ↦ B (b i) (b j)).det *
        LinearMap.trace ℝ V (B.inverse ∘L H).toLinearMap := by
  have hG : (Matrix.of fun i j ↦ H (b i) (b j)) =
      (LinearMap.toMatrix b b (B.inverse ∘L H).toLinearMap).transpose *
        Matrix.of fun i j ↦ B (b i) (b j) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply, Matrix.of_apply, coe_coe,
      comp_apply]
    conv_lhs => rw [← hB.self_apply_inverse (H (b i)), ← b.sum_repr (B.inverse (H (b i)))]
    rw [map_sum, sum_apply]
    simp only [map_smul, smul_apply, smul_eq_mul]
  rw [hG, LinearMap.trace_eq_matrix_trace ℝ b, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_transpose, smul_eq_mul]

end Gram

end ContinuousLinearMap

/-!
## B. The contracted Christoffel symbols
-/

namespace PseudoRiemannian

variable {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V}

/-- The contracted Christoffel symbols `Γ^i_{ji} = ½ tr (g⁻¹ ∂_j g)`: with `β u = ∂_u g (v, ·)`,
the Koszul formula reads `Γ(v, ·) = ½ g⁻¹ ∘ (β + ∂_v g - βᵗ)`, and the trace against the symmetric
`(g x)⁻¹` cancels `β` against `βᵗ` (`trace_inverse_comp_flip`). Only symmetry of `g x` is used; at
a degenerate form both sides are `0`. -/
lemma trace_christoffel (hx : ∀ u w, g x u w = g x w u) (v : V) :
    LinearMap.trace ℝ V (christoffel g x v).toLinearMap =
      2⁻¹ * LinearMap.trace ℝ V ((g x).inverse ∘L fderiv ℝ g x v).toLinearMap := by
  have h : christoffel g x v = (2⁻¹ : ℝ) • ((g x).inverse ∘L (fderiv ℝ g x).flip v +
      (g x).inverse ∘L fderiv ℝ g x v - (g x).inverse ∘L ((fderiv ℝ g x).flip v).flip) := by
    ext u
    rw [christoffel_apply]
    simp only [smul_apply, sub_apply, add_apply, comp_apply, flip_apply, map_smul, map_sub,
      map_add]
    rw [add_comm ((g x).inverse (fderiv ℝ g x u v))]
  rw [h, toLinearMap_smul, map_smul, toLinearMap_sub, toLinearMap_add, map_sub, map_add,
    trace_inverse_comp_flip hx, smul_eq_mul]
  ring

/-- The contraction over the first slot, `Γ^i_{ij} = ½ tr (g⁻¹ ∂_j g)`, the one a divergence
uses: where `g` is symmetric near `x` the symbols are symmetric (`christoffel_comm`). -/
lemma trace_christoffel_flip (hs : ∀ᶠ y in 𝓝 x, ∀ u v, g y u v = g y v u) (v : V) :
    LinearMap.trace ℝ V ((christoffel g x).flip v).toLinearMap =
      2⁻¹ * LinearMap.trace ℝ V ((g x).inverse ∘L fderiv ℝ g x v).toLinearMap := by
  have h : (christoffel g x).flip v = christoffel g x v := by
    ext u
    rw [flip_apply, christoffel_comm hs]
  rw [h, trace_christoffel hs.self_of_nhds v]

/-!
## C. Jacobi's formula and the volume density
-/

section Gram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)

/-- The Gram determinant of a field of forms is differentiable where the field is: it is a
polynomial in the entries. -/
lemma differentiableAt_det_gram (hd : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ (Matrix.of fun i j ↦ g y (b i) (b j)).det) x := by
  have he (i j : ι) : DifferentiableAt ℝ (fun y ↦ g y (b i) (b j)) x :=
    (hd.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
  exact (HasFDerivAt.finsetProd fun i _ ↦ (he (σ i) i).hasFDerivAt).differentiableAt

/-- **Jacobi's formula** for a field of forms: `∂_v det G = tr (adj G · ∂_v G)`, read along the
line `s ↦ x + s • v` (`Matrix.hasDerivAt_det`). No invertibility is assumed. -/
lemma fderiv_det_gram_apply (hd : DifferentiableAt ℝ g x) (v : V) :
    fderiv ℝ (fun y ↦ (Matrix.of fun i j ↦ g y (b i) (b j)).det) x v =
      ((Matrix.of fun i j ↦ g x (b i) (b j)).adjugate *
        Matrix.of fun i j ↦ fderiv ℝ g x v (b i) (b j)).trace := by
  have he (i j : ι) : DifferentiableAt ℝ (fun y ↦ g y (b i) (b j)) x :=
    (hd.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  have hline := Matrix.hasDerivAt_det
    (A := fun s : ℝ ↦ Matrix.of fun i j ↦ g (x + s • v) (b i) (b j))
    (A' := Matrix.of fun i j ↦ fderiv ℝ g x v (b i) (b j)) (s₀ := 0) fun i j ↦ by
      simp only [Matrix.of_apply]
      rw [fderiv_apply₂ hd]
      exact (he i j).hasFDerivAt.hasLineDerivAt v
  simp only [zero_smul, add_zero] at hline
  exact ((differentiableAt_det_gram b hd).hasFDerivAt.hasLineDerivAt v).unique hline

/-- **Jacobi's formula** at a nondegenerate form: `∂_v det G = det G · tr (g⁻¹ ∘ ∂_v g)`. -/
lemma fderiv_det_gram_apply_of_isInvertible (hd : DifferentiableAt ℝ g x)
    (hx : (g x).IsInvertible) (v : V) :
    fderiv ℝ (fun y ↦ (Matrix.of fun i j ↦ g y (b i) (b j)).det) x v =
      (Matrix.of fun i j ↦ g x (b i) (b j)).det *
        LinearMap.trace ℝ V ((g x).inverse ∘L fderiv ℝ g x v).toLinearMap := by
  rw [fderiv_det_gram_apply b hd, trace_adjugate_mul_gram b hx]

/-- The volume density `√|det G|` is differentiable where `g` is differentiable and
nondegenerate. -/
lemma differentiableAt_sqrt_abs_det_gram (hd : DifferentiableAt ℝ g x)
    (hx : (g x).IsInvertible) :
    DifferentiableAt ℝ (fun y ↦ √|(Matrix.of fun i j ↦ g y (b i) (b j)).det|) x := by
  have hf0 := (det_gram_ne_zero_iff b).2 hx
  exact (((differentiableAt_det_gram b hd).hasFDerivAt.abs hf0).sqrt
    (abs_ne_zero.2 hf0)).differentiableAt

/-- The first variation of the volume density along a field of forms:
`∂_v √|det G| = ½ tr (g⁻¹ ∂_v g) √|det G|`, in every signature. At a degenerate form both sides
vanish: `√|det G| ≥ 0` has a minimum `0` at `x`, and `(g x).inverse = 0`. -/
lemma fderiv_sqrt_abs_det_gram_apply (hd : DifferentiableAt ℝ g x) (v : V) :
    fderiv ℝ (fun y ↦ √|(Matrix.of fun i j ↦ g y (b i) (b j)).det|) x v =
      2⁻¹ * LinearMap.trace ℝ V ((g x).inverse ∘L fderiv ℝ g x v).toLinearMap *
        √|(Matrix.of fun i j ↦ g x (b i) (b j)).det| := by
  by_cases hx : (g x).IsInvertible
  · have hf0 := (det_gram_ne_zero_iff b).2 hx
    rw [(((differentiableAt_det_gram b hd).hasFDerivAt.abs hf0).sqrt (abs_ne_zero.2 hf0)).fderiv]
    simp only [smul_apply, smul_eq_mul]
    rw [fderiv_det_gram_apply_of_isInvertible b hd hx]
    set D := (Matrix.of fun i j ↦ g x (b i) (b j)).det
    have hpos : 0 < √|D| := Real.sqrt_pos.2 (abs_pos.2 hf0)
    have hsq : √|D| * √|D| = |D| := Real.mul_self_sqrt (abs_nonneg D)
    rw [← mul_assoc (SignType.sign D : ℝ), sign_mul_self]
    field_simp
    linear_combination (-(LinearMap.trace ℝ V ((g x).inverse ∘L fderiv ℝ g x v).toLinearMap)) *
      hsq
  · have hf0 : (Matrix.of fun i j ↦ g x (b i) (b j)).det = 0 :=
      not_not.1 (mt (det_gram_ne_zero_iff b).1 hx)
    have hmin : IsLocalMin (fun y ↦ √|(Matrix.of fun i j ↦ g y (b i) (b j)).det|) x :=
      Filter.Eventually.of_forall fun y ↦ by simp [hf0]
    rw [hmin.fderiv_eq_zero]
    simp [hf0]

/-- The contracted Christoffel symbols are the logarithmic derivative of the volume density:
`Γ^i_{ij} = ∂_j √|det G| / √|det G|`, i.e. `∂_j log √|det G|`, for `g` differentiable at `x` and
symmetric near `x`, in every signature. At a degenerate form both sides are `0` (`a / 0 = 0`). -/
lemma trace_christoffel_flip_eq_div (hd : DifferentiableAt ℝ g x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ u v, g y u v = g y v u) (v : V) :
    LinearMap.trace ℝ V ((christoffel g x).flip v).toLinearMap =
      fderiv ℝ (fun y ↦ √|(Matrix.of fun i j ↦ g y (b i) (b j)).det|) x v /
        √|(Matrix.of fun i j ↦ g x (b i) (b j)).det| := by
  rw [fderiv_sqrt_abs_det_gram_apply b hd, trace_christoffel_flip hs]
  by_cases hx : (g x).IsInvertible
  · have hpos : 0 < √|(Matrix.of fun i j ↦ g x (b i) (b j)).det| :=
      Real.sqrt_pos.2 (abs_pos.2 ((det_gram_ne_zero_iff b).2 hx))
    field_simp
  · simp [inverse_of_not_isInvertible hx]

end Gram

end PseudoRiemannian
