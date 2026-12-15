/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoSum
public import Mathlib.LinearAlgebra.Trace

/-!
# Adjoints of maps between pseudo-inner product spaces, and tangential and normal parts

For a continuous linear map `L : U → W` between pseudo-inner product spaces, `U` of finite
dimension, the _adjoint_ `L^† : W → U` is characterized by `⟪L^† z, u⟫ = ⟪z, L u⟫`; it raises
the covector `z ↦ ⟪z, L ·⟫` with the inverse metric of `U`.

## i. Overview

No positivity is used.

When `L` is isometric, `⟪L u, L v⟫ = ⟪u, v⟫`, it is injective, `L^† L = 1`, and every `z ∈ W`
splits orthogonally as `z = L (L^† z) + nor z` with `nor z ⊥ L U`: this is O'Neill's splitting
`T_p M̄ = T_p M ⊕ T_p M^⊥` of the tangent space of a semi-Riemannian submanifold, here for an
abstract isometric embedding. When moreover `L U` is the orthogonal complement of a non-null
vector `n` (codimension one), the normal part is `nor z = (⟪z, n⟫ / ⟪n, n⟫) n` and the trace of an
endomorphism splits as `tr A = tr (L^† A L) + ⟪A n, n⟫ / ⟪n, n⟫`.

* `PseudoInnerProductSpace.adjoint L`: the adjoint `L^†` of `L : U →L[ℝ] W`.
* `PseudoInnerProductSpace.normalPart L`: the normal part `z ↦ z - L (L^† z)`.

## ii. Key results

* `PseudoInnerProductSpace.inner_adjoint_left`, `inner_adjoint_right`: the defining identity.
* `PseudoInnerProductSpace.adjoint_apply_apply`: `L^† L = 1` for an isometry.
* `PseudoInnerProductSpace.inner_normalPart_apply`, `normalPart_apply`,
  `apply_adjoint_add_normalPart`: the orthogonal splitting.
* `PseudoInnerProductSpace.isOrthogonal_toBilinForm_iff`,
  `PseudoInnerProductSpace.isSkewAdjoint_toBilinForm_iff`: Mathlib's orthogonal and skew-adjoint
  maps of the form; `inner_self_apply_eq_zero_of_isSkewAdjoint`.
* `PseudoInnerProductSpace.normalPart_eq_smul`: in codimension one, the normal part is the
  projection on the normal line.
* `PseudoInnerProductSpace.trace_eq_trace_adjoint_comp_add`: in codimension one the trace splits
  into a tangential trace and a normal term.

## iii. Table of contents

- A. Adjoints of maps between pseudo-inner product spaces, and tangential and normal parts
- B. Codimension one
- C. Orthogonal and skew-adjoint endomorphisms

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapters 2 and 4.
-/

/-!
## A. Adjoints of maps between pseudo-inner product spaces, and tangential and normal parts
-/

public section

open Module

namespace PseudoInnerProductSpace

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  [IsTopologicalAddGroup U] [ContinuousSMul ℝ U] [T2Space U] [FiniteDimensional ℝ U]
  [PseudoInnerProductSpace ℝ U]
  {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [PseudoInnerProductSpace ℝ W]

@[expose] public section

/-- The adjoint `L^† : W → U` of a continuous linear map `L : U → W` between pseudo-inner
product spaces, `⟪L^† z, u⟫ = ⟪z, L u⟫`: the covector `⟪z, L ·⟫` raised by the inverse metric of
`U`. -/
noncomputable def adjoint (L : U →L[ℝ] W) : W →L[ℝ] U :=
  sharpL U ∘L ContinuousLinearMap.precomp ℝ L ∘L (pseudoInnerSL : W →L[ℝ] W →L[ℝ] ℝ)

end

lemma adjoint_apply (L : U →L[ℝ] W) (z : W) :
    adjoint L z = sharpL U ((pseudoInnerSL : W →L[ℝ] W →L[ℝ] ℝ) z ∘L L) :=
  rfl

/-- The defining identity of the adjoint, `⟪L^† z, u⟫ = ⟪z, L u⟫`. -/
@[simp]
lemma inner_adjoint_left (L : U →L[ℝ] W) (z : W) (u : U) :
    pseudoInner ℝ (adjoint L z) u = pseudoInner ℝ z (L u) := by
  rw [adjoint_apply, pseudoInner_sharpL_left]
  exact pseudoInnerSL_apply z (L u)

@[simp]
lemma inner_adjoint_right (L : U →L[ℝ] W) (z : W) (u : U) :
    pseudoInner ℝ u (adjoint L z) = pseudoInner ℝ (L u) z := by
  rw [real_pseudoInner_comm, inner_adjoint_left, real_pseudoInner_comm]

/-- An isometry is left-inverted by its adjoint, `L^† L = 1`. -/
@[simp]
lemma adjoint_apply_apply {L : U →L[ℝ] W} (hL : ∀ u v,
    pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v)
    (u : U) : adjoint L (L u) = u := by
  refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun v ↦ ?_)
  rw [pseudoInner_sub_left, inner_adjoint_left, hL, sub_self]

/-- The adjoint kills the vectors normal to the image. -/
lemma adjoint_eq_zero {L : U →L[ℝ] W} {z : W} (hz : ∀ u, pseudoInner ℝ z (L u) = 0) :
    adjoint L z = 0 :=
  eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun v ↦ by rw [inner_adjoint_left, hz]

variable [IsTopologicalAddGroup W]

@[expose] public section

/-- The normal part relative to `L`, `z ↦ z - L (L^† z)`; for an isometric `L` it is the
orthogonal projection onto `(L U)^⊥` (O'Neill's `nor`). -/
noncomputable def normalPart (L : U →L[ℝ] W) : W →L[ℝ] W :=
  ContinuousLinearMap.id ℝ W - L ∘L adjoint L

end

lemma normalPart_apply' (L : U →L[ℝ] W) (z : W) : normalPart L z = z - L (adjoint L z) :=
  rfl

/-- The tangential and normal parts add up: `z = L (L^† z) + nor z`. -/
lemma apply_adjoint_add_normalPart (L : U →L[ℝ] W) (z : W) :
    L (adjoint L z) + normalPart L z = z := by
  rw [normalPart_apply']
  abel

/-- The normal part is self-adjoint, in the form `⟪nor z, k⟫ = ⟪z, k⟫ - ⟪z, L (L^† k)⟫`. -/
lemma pseudoInner_normalPart_left (L : U →L[ℝ] W) (z k : W) :
    pseudoInner ℝ (normalPart L z) k = pseudoInner ℝ z k - pseudoInner ℝ z (L (adjoint L k)) := by
  rw [normalPart_apply', pseudoInner_sub_left, ← inner_adjoint_right, inner_adjoint_left]

variable {L : U →L[ℝ] W}

/-- The normal part is normal: `⟪nor z, L u⟫ = 0` for an isometry `L`. -/
@[simp]
lemma inner_normalPart_apply (hL : ∀ u v,
    pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v) (z : W) (u : U) :
    pseudoInner ℝ (normalPart L z) (L u) = 0 := by
  rw [normalPart_apply', pseudoInner_sub_left, hL, inner_adjoint_left, sub_self]

/-- The normal part kills the image of an isometry. -/
@[simp]
lemma normalPart_apply (hL : ∀ u v, pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v) (u : U) :
    normalPart L (L u) = 0 := by
  rw [normalPart_apply', adjoint_apply_apply hL, sub_self]

/-- A vector normal to the image is its own normal part. -/
lemma normalPart_eq_self {z : W} (hz : ∀ u, pseudoInner ℝ z (L u) = 0) : normalPart L z = z := by
  rw [normalPart_apply', adjoint_eq_zero hz, map_zero, sub_zero]

/-!
## B. Codimension one
-/

section Hyperplane

variable [FiniteDimensional ℝ W] {n : W}

/-- In codimension one the normal part is the projection on the normal line,
`nor z = (⟪z, n⟫ / ⟪n, n⟫) n`. -/
lemma normalPart_eq_smul (hL : ∀ u v, pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v)
    (hn : ∀ u, pseudoInner ℝ n (L u) = 0) (hnn : pseudoInner ℝ n n ≠ 0)
    (hdim : finrank ℝ W = finrank ℝ U + 1) (z : W) :
    normalPart L z = (pseudoInner ℝ z n / pseudoInner ℝ n n) • n := by
  have hinj : Function.Injective L.toLinearMap :=
    injective_of_inner_eq one_ne_zero fun u v ↦ by rw [one_mul]; exact hL u v
  obtain ⟨u, hu⟩ := exists_eq_smul_add_of_injective hinj hn hnn hdim z
  have hn' : ∀ u, pseudoInner ℝ (L u) n = 0 := fun u ↦ by rw [real_pseudoInner_comm, hn]
  change z = _ • n + L u at hu
  rw [hu, map_add, normalPart_apply hL, add_zero, map_smul,
    normalPart_eq_self (z := n) hn, pseudoInner_add_left, pseudoInner_smul_left, hn', add_zero,
    real_pseudoInner_comm z n]
  simp only [conj_trivial]
  field_simp

/-- In codimension one, `z = L (L^† z) + (⟪z, n⟫ / ⟪n, n⟫) n`. -/
lemma apply_adjoint_add_smul (hL : ∀ u v, pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v)
    (hn : ∀ u, pseudoInner ℝ n (L u) = 0) (hnn : pseudoInner ℝ n n ≠ 0)
    (hdim : finrank ℝ W = finrank ℝ U + 1) (z : W) :
    L (adjoint L z) + (pseudoInner ℝ z n / pseudoInner ℝ n n) • n = z := by
  rw [← normalPart_eq_smul hL hn hnn hdim, apply_adjoint_add_normalPart]

/-- The trace splits into a tangential trace and a normal term:
`tr A = tr (L^† A L) + ⟪A n, n⟫ / ⟪n, n⟫` in codimension one. -/
lemma trace_eq_trace_adjoint_comp_add (hL : ∀ u v, pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v)
    (hn : ∀ u, pseudoInner ℝ n (L u) = 0) (hnn : pseudoInner ℝ n n ≠ 0)
    (hdim : finrank ℝ W = finrank ℝ U + 1) (A : W →ₗ[ℝ] W) :
    LinearMap.trace ℝ W A =
      LinearMap.trace ℝ U ((adjoint L).toLinearMap ∘ₗ A ∘ₗ L.toLinearMap) +
        pseudoInner ℝ (A n) n / pseudoInner ℝ n n := by
  let φ : W →ₗ[ℝ] ℝ := (pseudoInner ℝ n n)⁻¹ • ((pseudoInnerSL : W →L[ℝ] W →L[ℝ] ℝ) n).toLinearMap
  have hφ' (z : W) : φ z = pseudoInner ℝ z n / pseudoInner ℝ n n := by
    change (pseudoInner ℝ n n)⁻¹ * (pseudoInnerSL : W →L[ℝ] W →L[ℝ] ℝ) n z = _
    rw [pseudoInnerSL_apply, real_pseudoInner_comm z n, div_eq_inv_mul]
  have hid : (LinearMap.id : W →ₗ[ℝ] W) =
      L.toLinearMap ∘ₗ (adjoint L).toLinearMap + φ.smulRight n := by
    ext z
    rw [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smulRight_apply, hφ']
    exact (apply_adjoint_add_smul hL hn hnn hdim z).symm
  have hφ : A ∘ₗ φ.smulRight n = φ.smulRight (A n) := by
    ext z
    simp
  calc LinearMap.trace ℝ W A = LinearMap.trace ℝ W (A ∘ₗ LinearMap.id) := by
        rw [LinearMap.comp_id]
    _ = LinearMap.trace ℝ W ((A ∘ₗ L.toLinearMap) ∘ₗ (adjoint L).toLinearMap) +
        LinearMap.trace ℝ W (A ∘ₗ φ.smulRight n) := by
        rw [hid, LinearMap.comp_add, map_add, LinearMap.comp_assoc]
    _ = _ := by
        rw [← LinearMap.trace_comp_comm', hφ, LinearMap.trace_smulRight, hφ']

end Hyperplane

/-!
## C. Orthogonal and skew-adjoint endomorphisms

Mathlib's `LinearMap.IsOrthogonal` and `LinearMap.IsSkewAdjoint`, for the bilinear form
`(innerSL ℝ).toBilinForm`, read through the pseudo-inner product.
-/

section Orthogonal

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [PseudoInnerProductSpace ℝ V]

/-- Mathlib's orthogonal maps of the form (`LinearMap.IsOrthogonal`): `⟪f x, f y⟫ = ⟪x, y⟫`. -/
lemma isOrthogonal_toBilinForm_iff {f : V → V} :
    (pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm.IsOrthogonal f ↔
      ∀ x y, pseudoInner ℝ (f x) (f y) = pseudoInner ℝ x y := by
  simp only [LinearMap.IsOrthogonal, ContinuousLinearMap.toBilinForm_apply,
    pseudoInnerSL_apply (𝕜 := ℝ)]

/-- Mathlib's skew-adjoint maps of the form (`LinearMap.IsSkewAdjoint`): `⟪A x, y⟫ = -⟪x, A y⟫`. -/
lemma isSkewAdjoint_toBilinForm_iff {A : V → V} :
    LinearMap.IsSkewAdjoint (pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm A ↔
      ∀ x y, pseudoInner ℝ (A x) y = -pseudoInner ℝ x (A y) := by
  simp only [LinearMap.IsSkewAdjoint, LinearMap.IsAdjointPair,
    ContinuousLinearMap.toBilinForm_apply, Pi.neg_apply, map_neg, pseudoInnerSL_apply (𝕜 := ℝ)]

/-- A skew-adjoint map is orthogonal to the position: `⟪x, A x⟫ = 0`, so it is tangent to every
pseudosphere. -/
lemma inner_self_apply_eq_zero_of_isSkewAdjoint {A : V → V}
    (hA : LinearMap.IsSkewAdjoint (pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm A) (x : V) :
    pseudoInner ℝ x (A x) = 0 := by
  have h := isSkewAdjoint_toBilinForm_iff.mp hA x x
  rw [real_pseudoInner_comm] at h
  linarith

end Orthogonal

end PseudoInnerProductSpace
