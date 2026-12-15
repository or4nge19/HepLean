/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.NullCone

/-!
# Wick rotation along a covector

For signature `(+, −, …, −)`, a timelike covector `α` singles out a positive line.

## i. Overview

The spatial form discards this line and reverses the sign on its orthogonal complement.
The Wick form keeps the positive line and rescales both summands by the dual square of `α`.

## ii. Key results

* `spatialForm_self_eq_zero_iff` identifies the radical.
* `wickForm_pos` proves positivity on every nonzero vector.
* `abs_le_sqrt_wickForm` is sharp on the raised covector.
* `sqrt_wickForm_le` is sharp on every null ray, as quantified by `sqrt_two_le_of_wickForm_le`.

## iii. Table of contents

- A. Wick rotation along a covector

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.NullCone`
-/

/-!
## A. Wick rotation along a covector
-/

@[expose] public noncomputable section

open Module

namespace PseudoInnerProductSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
  [PseudoInnerProductSpace ℝ E]

/-- The spatial form associated to a covector. -/
def spatialForm (α : E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  -pseudoInnerSL + (α (sharpL E α))⁻¹ • α.smulRight α

/-- The Wick form, with scale chosen so that a null vector has square `2 * (α v)²`. -/
def wickForm (α : E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (-(α (sharpL E α))) • pseudoInnerSL + (2 : ℝ) • α.smulRight α

/-- Evaluation of the spatial form. -/
lemma spatialForm_apply (α : E →L[ℝ] ℝ) (v w : E) :
    spatialForm α v w = -pseudoInner ℝ v w + (α (sharpL E α))⁻¹ * (α v * α w) :=
  rfl

/-- Evaluation of the Wick form. -/
lemma wickForm_apply (α : E →L[ℝ] ℝ) (v w : E) :
    wickForm α v w = -(α (sharpL E α)) * pseudoInner ℝ v w + 2 * (α v * α w) :=
  rfl

/-- Symmetry of the spatial part. -/
lemma spatialForm_comm (α : E →L[ℝ] ℝ) (v w : E) :
    spatialForm α v w = spatialForm α w v := by
  rw [spatialForm_apply, spatialForm_apply, real_pseudoInner_comm, mul_comm (α v)]

/-- Symmetry of the rotated form. -/
lemma wickForm_comm (α : E →L[ℝ] ℝ) (v w : E) :
    wickForm α v w = wickForm α w v := by
  rw [wickForm_apply, wickForm_apply, real_pseudoInner_comm, mul_comm (α v)]

variable {α : E →L[ℝ] ℝ} {v : E}

/-- The dual square is positive in the timelike case. -/
lemma IsTimelike.apply_sharpL_pos (hα : IsTimelike (sharpL E α)) : 0 < α (sharpL E α) := by
  simpa only [isTimelike_def, pseudoInner_sharpL_left] using hα

/-- The raised covector lies in the radical of the spatial form. -/
lemma spatialForm_sharpL (hα : IsTimelike (sharpL E α)) (w : E) :
    spatialForm α (sharpL E α) w = 0 := by
  rw [spatialForm_apply, pseudoInner_sharpL_left,
    inv_mul_cancel_left₀ hα.apply_sharpL_pos.ne', neg_add_cancel]

/-- Removing the time component makes the vector spatial. -/
lemma apply_sub_smul_sharpL (hα : IsTimelike (sharpL E α)) (v : E) :
    α (v - (α v / α (sharpL E α)) • sharpL E α) = 0 := by
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hα.apply_sharpL_pos.ne', sub_self]

/-- Strict positivity on the kernel of the covector. -/
lemma spatialForm_pos_of_apply_eq_zero (hE : coindex E = 1) (hα : IsTimelike (sharpL E α))
    (hv : v ≠ 0) (h : α v = 0) : 0 < spatialForm α v v := by
  have hn := inner_self_neg_of_inner_eq_zero hE hα ((pseudoInner_sharpL_left v α).trans h) hv
  rw [spatialForm_apply, h, zero_mul, mul_zero, add_zero]
  exact neg_pos.mpr hn

/-- The spatial form has no negative directions. -/
lemma spatialForm_nonneg (hE : coindex E = 1) (hα : IsTimelike (sharpL E α)) (v : E) :
    0 ≤ spatialForm α v v := by
  have hc := inner_self_mul_inner_self_le hE hα v
  rw [pseudoInner_sharpL_left, pseudoInner_sharpL_left, sq] at hc
  rw [spatialForm_apply, add_comm, ← sub_eq_add_neg, sub_nonneg,
    le_inv_mul_iff₀ hα.apply_sharpL_pos]
  exact hc

/-- The zero directions are exactly the multiples of the raised covector. -/
lemma spatialForm_self_eq_zero_iff (hE : coindex E = 1) (hα : IsTimelike (sharpL E α))
    (v : E) : spatialForm α v v = 0 ↔ ∃ c : ℝ, v = c • sharpL E α := by
  constructor
  · intro h
    refine ⟨α v / α (sharpL E α), sub_eq_zero.mp ?_⟩
    by_contra hn
    have hp := spatialForm_pos_of_apply_eq_zero hE hα hn (apply_sub_smul_sharpL hα v)
    rw [map_sub, map_smul, spatialForm_comm α _ (sharpL E α), spatialForm_sharpL hα,
      smul_zero, sub_zero, spatialForm_comm, map_sub, map_smul, h,
      spatialForm_comm α v (sharpL E α), spatialForm_sharpL hα, smul_zero, sub_zero] at hp
    exact lt_irrefl _ hp
  · rintro ⟨c, rfl⟩
    rw [map_smul, spatialForm_comm, spatialForm_sharpL hα, smul_zero]

/-- The square of the evaluation bounds the Wick square from below. -/
lemma sq_le_wickForm (hE : coindex E = 1) (hα : IsTimelike (sharpL E α)) (v : E) :
    (α v) ^ 2 ≤ wickForm α v v := by
  have hc := inner_self_mul_inner_self_le hE hα v
  rw [pseudoInner_sharpL_left, pseudoInner_sharpL_left] at hc
  rw [wickForm_apply]
  linarith

/-- Positive definiteness, including the spatial directions where the lower bound vanishes. -/
lemma wickForm_pos (hE : coindex E = 1) (hα : IsTimelike (sharpL E α))
    (hv : v ≠ 0) : 0 < wickForm α v v := by
  by_cases h : α v = 0
  · have hn := inner_self_neg_of_inner_eq_zero hE hα ((pseudoInner_sharpL_left v α).trans h) hv
    rw [wickForm_apply, h, zero_mul, mul_zero, add_zero]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hα.apply_sharpL_pos) hn
  · exact (sq_pos_of_ne_zero h).trans_le (sq_le_wickForm hE hα v)

/-- Evaluation has norm at most one for the rotated metric. -/
lemma abs_le_sqrt_wickForm (hE : coindex E = 1) (hα : IsTimelike (sharpL E α)) (v : E) :
    |α v| ≤ √(wickForm α v v) :=
  (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (sq_le_wickForm hE hα v))

/-- The lower estimate is attained on the distinguished line. -/
lemma sqrt_wickForm_sharpL (α : E →L[ℝ] ℝ) :
    √(wickForm α (sharpL E α) (sharpL E α)) = |α (sharpL E α)| := by
  rw [wickForm_apply, pseudoInner_sharpL_left, ← Real.sqrt_sq_eq_abs]
  congr 1
  ring

/-- Sharp upper estimate on both causal cones, including the apex. -/
lemma sqrt_wickForm_le (hα : IsTimelike (sharpL E α)) (hv : 0 ≤ pseudoInner ℝ v v) :
    √(wickForm α v v) ≤ √2 * |α v| := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  rw [wickForm_apply, sq]
  exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hα.apply_sharpL_pos.le) hv)

/-- Every null direction realizes the upper estimate. -/
lemma sqrt_wickForm_of_null (α : E →L[ℝ] ℝ) (hv : pseudoInner ℝ v v = 0) :
    √(wickForm α v v) = √2 * |α v| := by
  rw [wickForm_apply, hv, mul_zero, zero_add, ← sq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq_eq_abs]

/-- In dimension at least two the constant cannot be decreased. -/
lemma sqrt_two_le_of_wickForm_le (hE : coindex E = 1) (hdim : 2 ≤ finrank ℝ E)
    (hα : IsTimelike (sharpL E α)) {c : ℝ}
    (hc : ∀ v, IsCausal v → √(wickForm α v v) ≤ c * |α v|) : √2 ≤ c := by
  obtain ⟨v, hv⟩ := exists_isNull_of_coindex_eq_one hE hdim
  have hn := hα.inner_ne_zero hE hv.isCausal
  rw [pseudoInner_sharpL_left] at hn
  exact le_of_mul_le_mul_right ((sqrt_wickForm_of_null α hv.1).symm.le.trans
    (hc v hv.isCausal)) (abs_pos.mpr hn)

/-- The largest multiplier of the Wick form dominated by the squared time increment
on the future cone is one half in the presence of a null ray, and one on a time line. -/
lemma mul_wickForm_le_sq_iff (hE : coindex E = 1) (hα : IsTimelike (sharpL E α)) {c : ℝ} :
    (∀ v, IsFutureCausal (sharpL E α) v → c * wickForm α v v ≤ (α v) ^ 2) ↔
      c ≤ if 2 ≤ finrank ℝ E then 1 / 2 else 1 := by
  by_cases hd : 2 ≤ finrank ℝ E
  · rw [ite_eq_left hd]
    constructor
    · intro h
      obtain ⟨u, hu⟩ := exists_isNull_of_coindex_eq_one hE hd
      obtain ⟨v, hv, hf⟩ : ∃ v, IsNull v ∧ IsFutureCausal (sharpL E α) v := by
        rcases hu.isCausal.isFutureCausal_or_neg hE hα with hf | hf
        · exact ⟨u, hu, hf⟩
        · exact ⟨-u, isNull_neg_iff.mpr hu, hf⟩
      have hn := hα.inner_ne_zero hE hv.isCausal
      rw [pseudoInner_sharpL_left] at hn
      have he := h v hf
      rw [wickForm_apply, hv.1, mul_zero, zero_add, ← sq] at he
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * (α v) ^ 2)
      linarith
    · intro hc v hv
      apply (mul_le_mul_of_nonneg_right hc (wickForm_pos hE hα hv.ne_zero).le).trans
      rw [wickForm_apply]
      linarith [mul_nonneg hα.apply_sharpL_pos.le hv.1.1]
  · rw [ite_eq_right hd]
    have hdim : finrank ℝ E = 1 := by
      have := coindex_add_index_eq_finrank E
      omega
    have he (v : E) : wickForm α v v = (α v) ^ 2 := by
      obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one hdim hα.ne_zero v
      rw [wickForm_apply, pseudoInner_smul_self, pseudoInner_sharpL_left, map_smul, smul_eq_mul]
      ring
    simp only [he]
    constructor
    · intro h
      exact le_of_mul_le_mul_right
        ((h _ hα.isFutureTimelike_self.isFutureCausal).trans_eq (one_mul _).symm)
        (pow_pos hα.apply_sharpL_pos 2)
    · exact fun hc v _ ↦ mul_le_of_le_one_left (sq_nonneg _) hc

end PseudoInnerProductSpace
