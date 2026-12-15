/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Musical
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.ProdDiff
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Frames adapted to a null vector

In a pseudo-inner product space `V`, a frame indexed by `Option (Option ι)` is adapted to a null
vector `l` when `b none = l`, the vector `n = b (some none)` satisfies `⟪l, n⟫ = -1`, and the
_screen_ vectors `w i = b (some (some i))` are orthogonal to `l`.

## i. Overview

The coordinate along `n` is then
`-⟪l, ·⟫`, and, for an orthonormal screen orthogonal to `n`, the screen coordinates are the
pairings `⟪w i, ·⟫`. Such a frame exists when the Gram matrix of the `w i` is invertible and
`dim V = card ι + 2`; conversely the screen of an adapted frame is nondegenerate. These are the
frames of the null Raychaudhuri equation `CovariantDerivative.raychaudhuri_null`.

**Implementation notes**

The orthonormality of the screen in `det_gram_nonneg` is needed: in signature `(2, 2)` the screen
of a null vector has signature `(1, 1)`, and every adapted screen has negative Gram determinant.

## ii. Key results

* `PseudoInnerProductSpace.repr_some_none_eq_neg_inner`,
  `PseudoInnerProductSpace.repr_some_some_eq_inner`: the coordinates in an adapted frame.
* `PseudoInnerProductSpace.exists_basis_of_null_cut`: `l`, `n` and a screen with invertible Gram
  matrix form a basis when `dim V = card ι + 2`.
* `PseudoInnerProductSpace.det_gram_screen_ne_zero`: the screen of an adapted frame has invertible
  Gram matrix.
* `PseudoInnerProductSpace.gram_eq_transpose_mul`, `PseudoInnerProductSpace.det_gram_nonneg`:
  against an orthonormal screen, the Gram matrix of a family orthogonal to `l` is `Mᵀ M`, so its
  determinant is nonnegative.

## iii. Table of contents

- A. Frames adapted to a null vector

## iv. References

* `Mathlib.LinearAlgebra.Dimension.Constructions`
* `Mathlib.LinearAlgebra.Matrix.ToLin`
-/

/-!
## A. Frames adapted to a null vector
-/

public section

open Module

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [PseudoInnerProductSpace ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The pairing with a vector `l` of an expansion in a frame indexed by `Option (Option ι)`. -/
lemma inner_eq_sum_repr (b : Basis (Option (Option ι)) ℝ V) (l v : V) :
    pseudoInner ℝ l v = b.repr v none * pseudoInner ℝ l (b none) +
      b.repr v (some none) * pseudoInner ℝ l (b (some none)) +
      ∑ i, b.repr v (some (some i)) * pseudoInner ℝ l (b (some (some i))) := by
  conv_lhs => rw [← pseudoInnerSL_apply, ← b.sum_repr v, map_sum]
  simp only [map_smul, smul_eq_mul, pseudoInnerSL_apply, Fintype.sum_option]
  ring

omit [DecidableEq ι] in
/-- The transverse coordinate of a null-adapted frame: if `b none = l` is null,
`⟪l, b (some none)⟫ = -1` and the remaining vectors are orthogonal to `l`, then the coordinate
along `b (some none)` is `-⟪l, ·⟫`. -/
lemma repr_some_none_eq_neg_inner (b : Basis (Option (Option ι)) ℝ V)
    (hl : pseudoInner ℝ (b none) (b none) = 0) (hln : pseudoInner ℝ (b none) (b (some none)) = -1)
    (hlw : ∀ i, pseudoInner ℝ (b none) (b (some (some i))) = 0) (v : V) :
    b.repr v (some none) = -pseudoInner ℝ (b none) v := by
  rw [inner_eq_sum_repr b (b none) v, hl, hln]
  simp [hlw]

/-- The screen coordinates of an orthonormal null-adapted frame are the pairings with the
screen vectors, when these are orthonormal and orthogonal to the first two frame vectors. -/
lemma repr_some_some_eq_inner (b : Basis (Option (Option ι)) ℝ V)
    (h₁ : ∀ i, pseudoInner ℝ (b (some (some i))) (b none) = 0)
    (h₂ : ∀ i, pseudoInner ℝ (b (some (some i))) (b (some none)) = 0)
    (h₃ : ∀ i j, pseudoInner ℝ (b (some (some i))) (b (some (some j))) = if i = j then 1 else 0)
    (v : V) (i : ι) : b.repr v (some (some i)) = pseudoInner ℝ (b (some (some i))) v := by
  rw [inner_eq_sum_repr b (b (some (some i))) v, h₁, h₂]
  simp [h₃]

/-- A null vector, a transverse vector and a nondegenerate cut form a frame: if `l` is null,
`⟪l, n⟫ ≠ 0`, the `w i` are orthogonal to `l` with invertible Gram matrix, and
`dim V = card ι + 2`, then `(l, n, w)` is a basis of `V`. -/
lemma exists_basis_of_null_cut {l n : V} {w : ι → V} (hl : pseudoInner ℝ l l = 0)
    (hln : pseudoInner ℝ l n ≠ 0) (hlw : ∀ i, pseudoInner ℝ l (w i) = 0)
    (hG : (Matrix.of fun i j ↦ pseudoInner ℝ (w i) (w j)).det ≠ 0)
    (hdim : finrank ℝ V = Fintype.card ι + 2) :
    ∃ b : Basis (Option (Option ι)) ℝ V, b none = l ∧ b (some none) = n ∧
      ∀ i, b (some (some i)) = w i := by
  let f : Option (Option ι) → V := fun o ↦ o.elim l fun o ↦ o.elim n w
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fintype.sum_option, f, Option.elim] at hg
    have hn : g (some none) = 0 := by
      have h := congrArg (fun v ↦ pseudoInnerSL (𝕜 := ℝ) l v) hg
      simp only [map_add, map_smul, map_sum, map_zero, pseudoInnerSL_apply, smul_eq_mul, hl, hlw,
        mul_zero, Finset.sum_const_zero, zero_add, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hln
    have hw : (fun i ↦ g (some (some i))) = 0 := by
      refine Matrix.eq_zero_of_vecMul_eq_zero hG (funext fun j ↦ ?_)
      have h := congrArg (fun v ↦ pseudoInnerSL (𝕜 := ℝ) v (w j)) hg
      simp only [map_add, map_smul, map_sum, map_zero, pseudoInnerSL_apply, smul_eq_mul, hn, hlw,
        mul_zero, zero_mul, zero_add, add_apply, sum_apply, smul_apply, zero_apply] at h
      simpa [Matrix.vecMul, dotProduct] using h
    have hl0 : l ≠ 0 := fun h0 ↦ hln (by simp [h0])
    intro o
    rcases o with _ | _ | i
    · have h0 : g none • l = 0 := by
        simpa [hn, show ∀ i, g (some (some i)) = 0 from fun i ↦ congrFun hw i] using hg
      exact (smul_eq_zero.mp h0).resolve_right hl0
    · exact hn
    · exact congrFun hw i
  have hcard : Fintype.card (Option (Option ι)) = finrank ℝ V := by
    rw [hdim, Fintype.card_option, Fintype.card_option]
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard, ?_, ?_, fun i ↦ ?_⟩ <;>
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  all_goals rfl

/-- The screen of a null-adapted frame is nondegenerate: if the coordinate along
`b (some none)` is `-⟪b none, ·⟫`, the Gram matrix of the screen vectors `b (some (some i))` is
invertible. A screen combination `w` orthogonal to the screen has `w + ⟪w, b (some none)⟫ b none`
orthogonal to the whole frame, so `w` is a multiple of `b none`, and its screen coordinates
vanish. -/
lemma det_gram_screen_ne_zero (b : Basis (Option (Option ι)) ℝ V)
    (hn : ∀ v, b.repr v (some none) = -pseudoInner ℝ (b none) v) :
    (Matrix.of fun i j ↦ pseudoInner ℝ (b (some (some i))) (b (some (some j)))).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg0, hg⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  have hb (o : Option (Option ι)) : pseudoInner ℝ (b none) (b o) = -b.repr (b o) (some none) := by
    rw [hn]; ring
  have hll : pseudoInner ℝ (b none) (b none) = 0 := by simp [hb]
  have hln : pseudoInner ℝ (b none) (b (some none)) = -1 := by simp [hb]
  have hlw (i : ι) : pseudoInner ℝ (b none) (b (some (some i))) = 0 := by simp [hb]
  set w := ∑ i, g i • b (some (some i)) with hw
  have hwj (j : ι) : pseudoInner ℝ w (b (some (some j))) = 0 := by
    have h := congrFun hg j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
    rw [real_pseudoInner_comm, hw, ← pseudoInnerSL_apply, map_sum]
    simpa only [map_smul, smul_eq_mul, pseudoInnerSL_apply,
      real_pseudoInner_comm _ (b (some (some j)))] using h
  have hwl : pseudoInner ℝ w (b none) = 0 := by
    rw [real_pseudoInner_comm, hw, ← pseudoInnerSL_apply, map_sum]
    simp only [map_smul, smul_eq_mul, pseudoInnerSL_apply, hlw, mul_zero, Finset.sum_const_zero]
  set c := pseudoInner ℝ w (b (some none))
  have hz : w + c • b none = 0 := by
    refine eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun u ↦ ?_
    rw [inner_eq_sum_repr b _ u]
    simp only [pseudoInner_add_left, real_pseudoInner_smul_left, hwl, hll, hwj, hlw, hln, c,
      mul_zero,
      add_zero, mul_neg, mul_one, add_neg_cancel, Finset.sum_const_zero]
  apply hg0
  funext i
  have h := congrArg (fun v ↦ b.repr v (some (some i))) hz
  simpa [hw, Finsupp.single_apply] using h

omit [DecidableEq ι] in
/-- Gram matrices against an orthonormal null screen: if `o` is adapted to the null vector
`o none` with orthonormal screen (`hn`, `hs`), the Gram matrix of a family orthogonal to `o none`
is `Mᵀ M`, where `M k i = ⟪o (some (some k)), w i⟫` are its screen coordinates. -/
lemma gram_eq_transpose_mul {κ : Type*} (o : Basis (Option (Option ι)) ℝ V)
    (hn : ∀ v, o.repr v (some none) = -pseudoInner ℝ (o none) v)
    (hs : ∀ i v, o.repr v (some (some i)) = pseudoInner ℝ (o (some (some i))) v)
    {w : κ → V} (hw : ∀ i, pseudoInner ℝ (o none) (w i) = 0) :
    (Matrix.of fun i j ↦ pseudoInner ℝ (w i) (w j)) =
      (Matrix.of fun k i ↦ pseudoInner ℝ (o (some (some k))) (w i)).transpose *
        Matrix.of fun k i ↦ pseudoInner ℝ (o (some (some k))) (w i) := by
  ext i j
  rw [Matrix.of_apply, inner_eq_sum_repr o (w i) (w j), Matrix.mul_apply]
  simp only [hn, hs, hw, real_pseudoInner_comm _ (w i), neg_zero, zero_mul, add_zero, zero_add,
    Matrix.transpose_apply, Matrix.of_apply, mul_comm]

/-- The Gram determinant against an orthonormal null screen is nonnegative: it is
`(det M)²` (`gram_eq_transpose_mul`). -/
lemma det_gram_nonneg (o : Basis (Option (Option ι)) ℝ V)
    (hn : ∀ v, o.repr v (some none) = -pseudoInner ℝ (o none) v)
    (hs : ∀ i v, o.repr v (some (some i)) = pseudoInner ℝ (o (some (some i))) v)
    {w : ι → V} (hw : ∀ i, pseudoInner ℝ (o none) (w i) = 0) :
    0 ≤ (Matrix.of fun i j ↦ pseudoInner ℝ (w i) (w j)).det := by
  rw [gram_eq_transpose_mul o hn hs hw, Matrix.det_mul, Matrix.det_transpose]
  exact mul_self_nonneg _

end PseudoInnerProductSpace
