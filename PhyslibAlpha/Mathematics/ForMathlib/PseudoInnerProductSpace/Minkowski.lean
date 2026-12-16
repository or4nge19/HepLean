/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.DoubleCone
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.IndefiniteDiagonal
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MassShell

/-!
# Minkowski space in coordinates

On `Fin 1 ⊕ q → ℝ` with the form of signature `(1, card q)`, `⟪x, y⟫ = x⁰ y⁰ - ∑ᵢ xⁱ yⁱ`
(`PseudoInnerProductSpace.ofIndefiniteDiagonal (Fin 1) q`), time-oriented by
`e₀ = Pi.single (Sum.inl 0) 1`, the objects of the Lorentz layer read in coordinates:

## i. Overview

* the open future cone is `{y | √(∑ᵢ (yⁱ)²) < y⁰}` and the closed one `{y | √(∑ᵢ (yⁱ)²) ≤ y⁰}`;
* strict spacelike separation is `(x⁰ - y⁰)² < ∑ᵢ (xⁱ - yⁱ)²`;
* the proper orthochronous group is the group of linear maps whose matrix lies in
  `Matrix.indefiniteOrthogonalGroup (Fin 1) q ℝ`, with determinant `1` and `0 < Λ₀₀`.

For `q = Fin d` this is lgt's `Wightman.Spacetime d` with `minkowskiProduct`, so its objects are
ours by `Set.ext`, with the instance `ofIndefiniteDiagonal (Fin 1) (Fin d)`:
```
theorem openForwardCone_eq (d : ℕ) : openForwardCone d =
    (futureTimelikeCone (coindex_fin_one_sum (q := Fin d)) isTimelike_single : Set _) :=
  Set.ext fun _ ↦ (mem_futureTimelikeCone_fin_one_sum_iff _).symm
theorem closedForwardCone_eq (d : ℕ) : closedForwardCone d =
    (closedFutureCone (coindex_fin_one_sum (q := Fin d)) isTimelike_single : Set _) :=
  Set.ext fun _ ↦ (mem_closedFutureCone_fin_one_sum_iff _).symm
theorem areSpacelikeSeparated_iff {s t : Set (Spacetime d)} :
    AreSpacelikeSeparated s t ↔ s ⊆ causalComplement t :=
  subset_causalComplement_fin_one_sum_iff.symm
theorem minkowskiProduct_eq (x y : Spacetime d) : minkowskiProduct x y = pseudoInner ℝ x y :=
  (pseudoInner_fin_one_sum x y).symm
```
and Physlib's restricted Lorentz group `LorentzGroup.restricted d` (determinant `1`, `0 < Λ₀₀`) is
the matrix form of `properOrthochronousGroup e₀` (`mem_properOrthochronousGroup_iff_toMatrix'`).
The cone-structure form of the separation is
`Manifold.ConeStructure.areCausallySeparated_fin_one_sum_iff`.

## ii. Key results

* `PseudoInnerProductSpace.pseudoInner_fin_one_sum`: `⟪x, y⟫ = x⁰ y⁰ - ∑ᵢ xⁱ yⁱ`.
* `PseudoInnerProductSpace.coindex_fin_one_sum`, `isTimelike_single`: a Lorentz vector space,
  time-oriented by `e₀`.
* `PseudoInnerProductSpace.mem_futureTimelikeCone_fin_one_sum_iff`,
  `mem_closedFutureCone_fin_one_sum_iff`: the cones in coordinates.
* `PseudoInnerProductSpace.subset_causalComplement_fin_one_sum_iff`: spacelike separation.
* `PseudoInnerProductSpace.mem_properOrthochronousGroup_iff_toMatrix'`: the group in coordinates.

## iii. Table of contents

- A. Minkowski space in coordinates

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.DoubleCone`
* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.IndefiniteDiagonal`
* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MassShell`
-/

/-!
## A. Minkowski space in coordinates
-/

@[expose] public section

open Module Set Matrix

namespace PseudoInnerProductSpace

variable {q : Type*} [Fintype q] [DecidableEq q]

attribute [local instance] ofIndefiniteDiagonal

/-- The Minkowski form in coordinates: `⟪x, y⟫ = x⁰ y⁰ - ∑ᵢ xⁱ yⁱ`. -/
lemma pseudoInner_fin_one_sum (x y : Fin 1 ⊕ q → ℝ) :
    pseudoInner ℝ x y = x (Sum.inl 0) * y (Sum.inl 0) - ∑ i, x (Sum.inr i) * y (Sum.inr i) := by
  rw [ofIndefiniteDiagonal_inner, LieAlgebra.Orthogonal.indefiniteDiagonal]
  simp [dotProduct, mulVec_diagonal, Fintype.sum_sum_type, sub_eq_add_neg]

/-- The square of `y`: `⟪y, y⟫ = (y⁰)² - ∑ᵢ (yⁱ)²`. -/
lemma pseudoInner_self_fin_one_sum (y : Fin 1 ⊕ q → ℝ) :
    pseudoInner ℝ y y = y (Sum.inl 0) ^ 2 - ∑ i, y (Sum.inr i) ^ 2 := by
  simp only [pseudoInner_fin_one_sum, sq]

/-- `ℝ^{1, q}` is a Lorentz vector space. -/
lemma coindex_fin_one_sum : coindex (Fin 1 ⊕ q → ℝ) = 1 := by
  rw [coindex_ofIndefiniteDiagonal, Fintype.card_fin]

/-- Pairing with `e₀` reads the time coordinate. -/
@[simp↓]
lemma pseudoInner_single_right (y : Fin 1 ⊕ q → ℝ) :
    pseudoInner ℝ y (Pi.single (Sum.inl 0) 1) = y (Sum.inl 0) := by
  rw [pseudoInner_fin_one_sum]
  simp

/-- `e₀` is timelike. -/
lemma isTimelike_single : IsTimelike (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ q → ℝ) := by
  rw [IsTimelike, pseudoInner_single_right]
  simp

/-- The open future cone of `ℝ^{1, q}`: `√(∑ᵢ (yⁱ)²) < y⁰`. -/
lemma mem_futureTimelikeCone_fin_one_sum_iff (y : Fin 1 ⊕ q → ℝ) :
    y ∈ futureTimelikeCone coindex_fin_one_sum isTimelike_single ↔
      √(∑ i, y (Sum.inr i) ^ 2) < y (Sum.inl 0) := by
  rw [mem_futureTimelikeCone, IsFutureTimelike, IsTimelike, pseudoInner_single_right,
    pseudoInner_self_fin_one_sum, sub_pos]
  refine ⟨fun ⟨h, h0⟩ ↦ (Real.sqrt_lt' h0).2 h, fun h ↦ ?_⟩
  have h0 : 0 < y (Sum.inl 0) := (Real.sqrt_nonneg _).trans_lt h
  exact ⟨(Real.sqrt_lt' h0).1 h, h0⟩

/-- The closed future cone of `ℝ^{1, q}`: `√(∑ᵢ (yⁱ)²) ≤ y⁰`. -/
lemma mem_closedFutureCone_fin_one_sum_iff (y : Fin 1 ⊕ q → ℝ) :
    y ∈ closedFutureCone coindex_fin_one_sum isTimelike_single ↔
      √(∑ i, y (Sum.inr i) ^ 2) ≤ y (Sum.inl 0) := by
  rw [mem_closedFutureCone, pseudoInner_single_right, pseudoInner_self_fin_one_sum, sub_nonneg,
    Real.sqrt_le_iff, and_comm]

/-- Strict spacelike separation in coordinates: `(x⁰ - y⁰)² < ∑ᵢ (xⁱ - yⁱ)²`. -/
lemma pseudoInner_sub_self_neg_iff_fin_one_sum (x y : Fin 1 ⊕ q → ℝ) :
    pseudoInner ℝ (x - y) (x - y) < 0 ↔
      (x (Sum.inl 0) - y (Sum.inl 0)) ^ 2 < ∑ i, (x (Sum.inr i) - y (Sum.inr i)) ^ 2 := by
  rw [pseudoInner_self_fin_one_sum, sub_neg]
  simp only [Pi.sub_apply]

/-- Spacelike separation of two sets of `ℝ^{1, q}` in coordinates (lgt's `AreSpacelikeSeparated`
at `q = Fin d`). -/
lemma subset_causalComplement_fin_one_sum_iff {s t : Set (Fin 1 ⊕ q → ℝ)} :
    s ⊆ causalComplement t ↔ ∀ x ∈ s, ∀ y ∈ t,
      (x (Sum.inl 0) - y (Sum.inl 0)) ^ 2 < ∑ i, (x (Sum.inr i) - y (Sum.inr i)) ^ 2 := by
  simp only [subset_def, mem_causalComplement, pseudoInner_sub_self_neg_iff_fin_one_sum]

/-- The proper orthochronous group of `ℝ^{1, q}` in coordinates: the matrix lies in `O(1, q)`, has
determinant `1` and a positive time-time entry. -/
lemma mem_properOrthochronousGroup_iff_toMatrix' (f : (Fin 1 ⊕ q → ℝ) ≃ₗ[ℝ] Fin 1 ⊕ q → ℝ) :
    f ∈ properOrthochronousGroup (Pi.single (Sum.inl 0) 1) ↔
      LinearMap.toMatrix' f.toLinearMap ∈ indefiniteOrthogonalGroup (Fin 1) q ℝ ∧
        (LinearMap.toMatrix' f.toLinearMap).det = 1 ∧
        0 < LinearMap.toMatrix' f.toLinearMap (Sum.inl 0) (Sum.inl 0) := by
  rw [mem_properOrthochronousGroup_iff coindex_fin_one_sum isTimelike_single,
    mem_isometryGroup_iff_isOrthogonal, mem_indefiniteOrthogonalGroup_iff_isOrthogonal,
    LinearMap.det_toMatrix', LinearMap.toMatrix'_apply, pseudoInner_single_right, Units.ext_iff,
    LinearEquiv.coe_det, Units.val_one]
  simp only [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]

end PseudoInnerProductSpace
