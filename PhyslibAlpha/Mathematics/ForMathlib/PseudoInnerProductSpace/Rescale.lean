/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricTrace
public import PhyslibAlpha.Mathematics.ForMathlib.Algebra.Group.Basic

/-!
# Rescaled pseudo-inner products

A nonzero multiple `c ⟪·, ·⟫` of a pseudo-inner product is again one.

## i. Overview

Raising an index with it is
`c⁻¹` times raising with `⟪·, ·⟫`, so metric traces scale by `c⁻¹`. By the _scaling rule_, `c > 0`
keeps the inertia indices and `c < 0` exchanges them. For `c = -1` this relates the
`(-, +, …, +)` and `(+, -, …, -)` conventions for Lorentzian metrics; for `c = f² > 0` it is the
fibre of a warped product.

* `PseudoInnerProductSpace.rescale c`: the form `c ⟪·, ·⟫`, for `[NeZero c]`.

**Implementation notes**

The rescaled forms are `def`s used through `letI`, never instances, since `V` already carries
`⟪·, ·⟫`. Nonvanishing of `c` is the class `NeZero c`, which `NeZero.neg` supplies for `-1`.

## ii. Key results

* `PseudoInnerProductSpace.pseudoInner_rescale`, `pseudoInnerSL_rescale`: the rescaled pairing.
* `PseudoInnerProductSpace.sharpL_rescale`, `metricTrace_rescale`: raising with `c g` is `c⁻¹`
  times raising with `g`.
* `sigPos_smul_of_pos`, `sigNeg_smul_of_pos`, `sigPos_smul_of_neg`, `sigNeg_smul_of_neg`: the
  scaling rule for the inertia indices of a real quadratic form.
* `PseudoInnerProductSpace.toQuadraticForm_rescale`, `index_rescale_of_pos`,
  `index_rescale_of_neg`, `coindex_rescale_of_pos`, `coindex_rescale_of_neg`: the scaling rule
  for `c ⟪·, ·⟫`.

## iii. Table of contents

- A. The scaling rule

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapters 2 and 3.
-/

public section

/-!
## A. The scaling rule
-/

section Signature

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M] (Q : QuadraticForm ℝ M)
  {c : ℝ}

/-- A positive multiple of a real quadratic form has the same positive index: a subspace is
positive definite for `c • Q`, `c > 0`, exactly when it is for `Q`. -/
lemma sigPos_smul_of_pos (hc : 0 < c) : sigPos (c • Q) = sigPos Q := by
  have key (N : Submodule ℝ M) : ((c • Q).restrict N).PosDef ↔ (Q.restrict N).PosDef := by
    simp only [QuadraticMap.PosDef, QuadraticMap.restrict_apply, smul_apply, smul_eq_mul]
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ mul_pos_iff_of_pos_left hc
  obtain ⟨N, hN, hNd⟩ := exists_finrank_eq_sigPos_and_posDef (c • Q)
  obtain ⟨P, hP, hPd⟩ := exists_finrank_eq_sigPos_and_posDef Q
  exact le_antisymm (hN ▸ le_sigPos_of_posDef Q ((key N).1 hNd))
    (hP ▸ le_sigPos_of_posDef (c • Q) ((key P).2 hPd))

/-- A positive multiple of a real quadratic form has the same negative index. -/
lemma sigNeg_smul_of_pos (hc : 0 < c) : sigNeg (c • Q) = sigNeg Q := by
  have h : -(c • Q) = c • -Q := by
    ext v
    simp
  rw [← sigPos_neg, ← sigPos_neg (Q := Q), h, sigPos_smul_of_pos _ hc]

/-- A negative multiple of a real quadratic form exchanges the inertia indices: its positive
index is the negative index of the form. -/
lemma sigPos_smul_of_neg (hc : c < 0) : sigPos (c • Q) = sigNeg Q := by
  have h : c • Q = (-c) • -Q := by
    ext v
    simp
  rw [h, sigPos_smul_of_pos _ (neg_pos.mpr hc), sigPos_neg]

/-- A negative multiple of a real quadratic form has the positive index as negative index. -/
lemma sigNeg_smul_of_neg (hc : c < 0) : sigNeg (c • Q) = sigPos Q := by
  have h : -(c • Q) = c • -Q := by
    ext v
    simp
  rw [← sigPos_neg, h, sigPos_smul_of_neg _ hc, sigNeg_neg]

end Signature

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [PseudoInnerProductSpace ℝ V]

@[expose] public section

/-- The rescaled pseudo-inner product `c ⟪·, ·⟫` for `c ≠ 0`. Deliberately a `def`: use it
through `letI`. -/
@[reducible] noncomputable def rescale (c : ℝ) [NeZero c] : PseudoInnerProductSpace ℝ V where
  pseudoInnerSL := c • pseudoInnerSL
  pseudoInner_conj_symm w v := by
    simp [pseudoInnerSL_apply, real_pseudoInner_comm w v]
  pseudoInner_nondegenerate v h := by
    refine eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_
    have := h w
    simp only [smul_apply, smul_eq_mul, pseudoInnerSL_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (NeZero.ne c)

end

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
@[simp]
lemma pseudoInner_rescale (c : ℝ) [NeZero c] (v w : V) :
    (letI := rescale (V := V) c; pseudoInner ℝ v w) = c * pseudoInner ℝ v w :=
  rfl

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- The rescaled form, read as a real bilinear map. -/
lemma pseudoInnerSL_rescale (c : ℝ) [NeZero c] :
    (letI := rescale (V := V) c; (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ)) =
      c • (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) :=
  rfl

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- Rescaling by `-1` is the negated form `PseudoInnerProductSpace.neg ℝ V`. -/
lemma rescale_neg_one_eq_neg : rescale (V := V) (-1) = neg ℝ V := by
  unfold rescale neg
  congr 1
  exact neg_one_smul ℝ (pseudoInnerSL : V →L⋆[ℝ] V →L[ℝ] ℝ)

variable [T2Space V] [FiniteDimensional ℝ V]

/-- Raising an index with `c g` is `c⁻¹` times raising it with `g`. -/
lemma sharpL_rescale (c : ℝ) [NeZero c] (η : V →L[ℝ] ℝ) :
    (letI := rescale (V := V) c; sharpL V η) = c⁻¹ • sharpL V η := by
  have hc : c ≠ 0 := NeZero.ne c
  have h (w : V) : c * pseudoInner ℝ (letI := rescale (V := V) c; sharpL V η) w = η w := by
    rw [← pseudoInner_rescale c]
    let _ := rescale (V := V) c
    exact pseudoInner_sharpL_left _ _
  refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  rw [pseudoInner_sub_left, real_pseudoInner_smul_left, pseudoInner_sharpL_left, ← h w]
  field_simp
  ring

/-- The metric trace for `c g` is `c⁻¹` times the metric trace for `g`. -/
lemma metricTrace_rescale (c : ℝ) [NeZero c] (h : V →L[ℝ] V →L[ℝ] ℝ) :
    (letI := rescale (V := V) c; metricTrace h) = c⁻¹ * metricTrace h := by
  have hs : (letI := rescale (V := V) c; (sharpL V).comp h) = c⁻¹ • (sharpL V).comp h := by
    ext v
    exact sharpL_rescale c (h v)
  simp only [metricTrace_eq_trace_sharpL]
  rw [hs]
  simp

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- The quadratic form of `c ⟪·, ·⟫` is `c` times the quadratic form. -/
lemma toQuadraticForm_rescale (c : ℝ) [NeZero c] :
    (letI := rescale (V := V) c; toQuadraticForm V) = c • toQuadraticForm V := by
  ext v
  have h₁ := (letI := rescale (V := V) c; toQuadraticForm_apply (E := V) v)
  rw [smul_apply, h₁, toQuadraticForm_apply, smul_eq_mul]
  exact pseudoInner_rescale c v v

variable {c : ℝ} [NeZero c]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
/-- The scaling rule: a positive multiple of the form has the same index. -/
lemma index_rescale_of_pos (hc : 0 < c) : (letI := rescale (V := V) c; index V) = index V := by
  rw [show (letI := rescale (V := V) c; index V) = sigNeg (letI := rescale (V := V) c;
    toQuadraticForm V) from rfl, toQuadraticForm_rescale, sigNeg_smul_of_pos _ hc]
  rfl

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
/-- A positive multiple of the form has the same coindex. -/
lemma coindex_rescale_of_pos (hc : 0 < c) :
    (letI := rescale (V := V) c; coindex V) = coindex V := by
  rw [show (letI := rescale (V := V) c; coindex V) = sigPos (letI := rescale (V := V) c;
    toQuadraticForm V) from rfl, toQuadraticForm_rescale, sigPos_smul_of_pos _ hc]
  rfl

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
/-- The scaling rule: a negative multiple of the form has the coindex as index. -/
lemma index_rescale_of_neg (hc : c < 0) : (letI := rescale (V := V) c; index V) = coindex V := by
  rw [show (letI := rescale (V := V) c; index V) = sigNeg (letI := rescale (V := V) c;
    toQuadraticForm V) from rfl, toQuadraticForm_rescale, sigNeg_smul_of_neg _ hc]
  rfl

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
/-- A negative multiple of the form has the index as coindex. -/
lemma coindex_rescale_of_neg (hc : c < 0) :
    (letI := rescale (V := V) c; coindex V) = index V := by
  rw [show (letI := rescale (V := V) c; coindex V) = sigPos (letI := rescale (V := V) c;
    toQuadraticForm V) from rfl, toQuadraticForm_rescale, sigPos_smul_of_neg _ hc]
  rfl

end PseudoInnerProductSpace
