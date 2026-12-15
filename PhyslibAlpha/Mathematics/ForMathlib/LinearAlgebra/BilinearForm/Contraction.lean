/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.DualBasis
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Trace.Contraction
public import Mathlib.LinearAlgebra.Trace

/-!
# Contraction by the inverse of a nondegenerate bilinear form

A nondegenerate bilinear form `B` on a finite-dimensional vector space `V`, over any field and
not necessarily symmetric, identifies `V` with its dual through its left slot, `v ↦ B v`
(`LinearMap.BilinForm.toDual`).

## i. Overview

The inverse identification contracts the two arguments of every
bilinear map `Φ : V → V → N`, with values in any vector space `N`:
`LinearMap.BilinForm.contraction`, which in a basis `bᵢ` and its `B`-dual basis `bⁱ`
(`B bⁱ bⱼ = δᵢⱼ`) is `∑ᵢ Φ bᵢ bⁱ` (`LinearMap.BilinForm.contraction_eq_sum`).

The two slots of `B` stay distinguished. Contracting by `B` puts the dual basis in the second
argument of `Φ`; contracting by `B.flip` does the same to `Φ.flip`, and the two agree
(`LinearMap.BilinForm.contraction_flip`). Only for symmetric `B` does the contraction forget the
order of the arguments of `Φ` (`LinearMap.BilinForm.contraction_flip_of_isSymm`).

For `N` the scalars this is the trace of a bilinear form against `B`: the trace of `B.flip`
itself is the dimension (`LinearMap.BilinForm.contraction_flip_self`), and the trace of an
endomorphism `f` is the contraction of `(x, y) ↦ B y (f x)`
(`LinearMap.BilinForm.trace_eq_contraction`).

* `LinearMap.BilinForm.contraction`: the contraction `Φ ↦ B^{ab} Φ(eₐ, e_b)`, a linear map
  `(V →ₗ V →ₗ N) →ₗ N`.

**Implementation notes**

The definition is Mathlib's coevaluation paired with `Φ` through `(B.toDual hB).symm`, by the
contraction `LinearMap.contractBilinear`; no basis enters it, and it needs neither symmetry nor
scalar values.

## ii. Key results

* `LinearMap.BilinForm.contraction_eq_sum`, `contraction_eq_sum_dualBasis_left`: the contraction
  in a basis and its dual basis, in the second slot always, in the first for symmetric `B`.
* `LinearMap.BilinForm.contraction_flip`, `contraction_flip_of_isSymm`: the slots of `B` and
  those of `Φ` are exchanged together.
* `LinearMap.BilinForm.map_contraction`: contraction commutes with linear maps of `N`.
* `LinearMap.BilinForm.contraction_flip_self`, `contraction_self`: `B^{ab} B_{ba} = n`, and
  `B^{ab} B_{ab} = n` for symmetric `B`.
* `LinearMap.BilinForm.trace_eq_contraction`: the trace of an endomorphism as a contraction.

## iii. Table of contents

- A. Contraction by the inverse of a nondegenerate bilinear form

## iv. References

* `Mathlib.LinearAlgebra.Trace`
-/

/-!
## A. Contraction by the inverse of a nondegenerate bilinear form
-/

@[expose] public section

open Module

namespace LinearMap.BilinForm

variable {K V N N' : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup N] [Module K N] [AddCommGroup N'] [Module K N'] (B : LinearMap.BilinForm K V)
  (hB : B.Nondegenerate)

omit [FiniteDimensional K V] in
/-- In a basis `b` and its `B`-dual basis: `∑ᵢ B v bᵢ • bⁱ = v`. -/
lemma sum_apply_smul_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K V)
    (v : V) : ∑ i, B v (b i) • B.dualBasis hB b i = v := by
  simpa [dualBasis_repr_apply] using (B.dualBasis hB b).sum_repr v

omit [FiniteDimensional K V] in
/-- The `B`-dual basis reads coordinates in its first slot: `B bⁱ v = (b.repr v) i`. -/
lemma apply_dualBasis_left_eq_repr {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K V)
    (i : ι) (v : V) : B (B.dualBasis hB b i) v = b.repr v i := by
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, apply_dualBasis_left, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [FiniteDimensional K V] in
/-- In a basis `b` and its `B`-dual basis: `∑ᵢ B bⁱ v • bᵢ = v`. -/
lemma sum_dualBasis_apply_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K V)
    (v : V) : ∑ i, B (B.dualBasis hB b i) v • b i = v := by
  simp [apply_dualBasis_left_eq_repr]

/-- The *contraction* `Φ ↦ B^{ab} Φ(eₐ, e_b)` of a bilinear map by the inverse of `B`; in a basis
`bᵢ` and its `B`-dual basis `bⁱ` it is `∑ᵢ Φ bᵢ bⁱ` (`contraction_eq_sum`). -/
noncomputable def contraction : (V →ₗ[K] V →ₗ[K] N) →ₗ[K] N where
  toFun Φ := Φ.contractBilinear (B.toDual hB).symm.toLinearMap
  map_add' Φ Ψ := by
    simp [contractBilinear_eq_sum (Module.finBasis K V), Finset.sum_add_distrib]
  map_smul' c Φ := by
    simp [contractBilinear_eq_sum (Module.finBasis K V), Finset.smul_sum]

lemma contraction_apply (Φ : V →ₗ[K] V →ₗ[K] N) :
    B.contraction hB Φ = Φ.contractBilinear (B.toDual hB).symm.toLinearMap :=
  rfl

/-- The contraction in a basis `bᵢ` and its `B`-dual basis `bⁱ`: `∑ᵢ Φ bᵢ bⁱ`. -/
lemma contraction_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K V)
    (Φ : V →ₗ[K] V →ₗ[K] N) :
    B.contraction hB Φ = ∑ i, Φ (b i) (B.dualBasis hB b i) := by
  rw [contraction_apply, contractBilinear_eq_sum b]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (Φ (b i)) ?_
  refine (B.toDual hB).injective (b.ext fun j ↦ ?_)
  simp [toDual_def, apply_dualBasis_left, Finsupp.single_apply]

/-- The slots of `B` and of `Φ` are exchanged together: `(B.flip)^{ab} Φ_{ba} = B^{ab} Φ_{ab}`. -/
lemma contraction_flip (Φ : V →ₗ[K] V →ₗ[K] N) :
    B.flip.contraction hB.flip Φ.flip = B.contraction hB Φ := by
  let b := Module.finBasis K V
  rw [B.flip.contraction_eq_sum hB.flip (B.dualBasis hB b), dualBasis_flip_dualBasis,
    B.contraction_eq_sum hB b]
  rfl

variable {B} in
/-- For symmetric `B` the dual basis may sit in the first slot: `∑ᵢ Φ bⁱ bᵢ`. -/
lemma contraction_eq_sum_dualBasis_left (hs : B.IsSymm) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι K V) (Φ : V →ₗ[K] V →ₗ[K] N) :
    B.contraction hB Φ = ∑ i, Φ (B.dualBasis hB b i) (b i) := by
  rw [B.contraction_eq_sum hB (B.dualBasis hB b), dualBasis_dualBasis hB hs]

variable {B} in
/-- A symmetric form contracts `Φ` and `Φ.flip` alike. -/
lemma contraction_flip_of_isSymm (hs : B.IsSymm) (Φ : V →ₗ[K] V →ₗ[K] N) :
    B.contraction hB Φ.flip = B.contraction hB Φ := by
  rw [B.contraction_eq_sum hB (Module.finBasis K V),
    contraction_eq_sum_dualBasis_left hB hs (Module.finBasis K V)]
  rfl

/-- Contraction commutes with linear maps of the values. -/
lemma map_contraction (f : N →ₗ[K] N') (Φ : V →ₗ[K] V →ₗ[K] N) :
    f (B.contraction hB Φ) = B.contraction hB (Φ.compr₂ f) := by
  simp [B.contraction_eq_sum hB (Module.finBasis K V)]

/-- The trace of `B.flip` against `B` is the dimension: `B^{ab} B_{ba} = n`. -/
lemma contraction_flip_self : B.contraction hB B.flip = finrank K V := by
  rw [B.contraction_eq_sum hB (Module.finBasis K V)]
  simp [apply_dualBasis_left]

variable {B} in
/-- The trace of a symmetric `B` against itself is the dimension: `B^{ab} B_{ab} = n`. -/
lemma contraction_self (hs : B.IsSymm) : B.contraction hB B = finrank K V := by
  rw [← contraction_flip_of_isSymm hB hs, ← B.contraction_flip_self hB]
  rfl

/-- The trace of an endomorphism `f` is the contraction of `(x, y) ↦ B y (f x)`. -/
lemma trace_eq_contraction (f : V →ₗ[K] V) :
    LinearMap.trace K V f = B.contraction hB (B.flip ∘ₗ f) := by
  let b := Module.finBasis K V
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace, B.contraction_eq_sum hB b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, flip_apply,
    apply_dualBasis_left_eq_repr]

variable {B} in
/-- For symmetric `B`, the trace of `f` is the contraction of `(x, y) ↦ B (f x) y`. -/
lemma trace_eq_contraction_of_isSymm (hs : B.IsSymm) (f : V →ₗ[K] V) :
    LinearMap.trace K V f = B.contraction hB (B ∘ₗ f) := by
  rw [B.trace_eq_contraction hB]
  congr 1
  ext x y
  exact hs.eq y (f x)

end LinearMap.BilinForm
