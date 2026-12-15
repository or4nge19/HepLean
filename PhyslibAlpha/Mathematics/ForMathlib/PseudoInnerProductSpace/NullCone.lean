/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Causal
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricTrace
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoFinrankOne
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.NullCone
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Bilinear forms vanishing on the null cone of a pseudo-inner product

On a real pseudo-inner product space `V` with form `g = ⟪·, ·⟫`, a continuous symmetric bilinear
form `B` with `B v v = 0` for every null `v` is a multiple of `g` as soon as `V` has a nonzero null
vector, and every bilinear form is such a multiple when `V` has rank at most one.

## i. Overview

These are exactly
the cases in which the conclusion holds for every such `B`: otherwise `B = ⟪u, ·⟫ ⟪u, ·⟫` vanishes
on the null cone `{0}` and is not a multiple of `g`. In finite dimension a nonzero null vector
exists exactly when `g` is indefinite, so rigidity holds in every signature `(p, q)` with
`p, q ≥ 1`, and in a Lorentz space of any dimension.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`.

**Implementation notes**

O'Neill (Exercise 2.14) states the rigidity for an indefinite scalar product on a
finite-dimensional space; here `V` may be infinite-dimensional, and the iff characterizes the
spaces where it holds. Symmetry of `B` is needed: a nonzero antisymmetric form vanishes on every
vector.

## ii. Key results

* `PseudoInnerProductSpace.exists_isNull_of_inner_self_neg_of_pos`: a timelike and a spacelike
  vector span a null direction.
* `PseudoInnerProductSpace.exists_isNull_iff_index_ne_zero_and_coindex_ne_zero`: in finite
  dimension, a nonzero null vector exists iff the index and the coindex are positive.
* `PseudoInnerProductSpace.exists_eq_smul_pseudoInnerSL_of_isNull`: with a nonzero null vector, a
  symmetric form vanishing on the null cone is a multiple of `g`.
* `PseudoInnerProductSpace.exists_eq_smul_pseudoInnerSL_of_rank_le_one`: in rank at most one every
  bilinear form is a multiple of `g`.
* `PseudoInnerProductSpace.forall_exists_eq_smul_pseudoInnerSL_iff`,
  `PseudoInnerProductSpace.forall_exists_eq_smul_pseudoInnerSL_iff_of_finiteDimensional`: the sharp
  dichotomy, in general and in finite dimension.
* `PseudoInnerProductSpace.exists_eq_smul_pseudoInnerSL_of_index_ne_zero_of_coindex_ne_zero`,
  `PseudoInnerProductSpace.exists_eq_smul_pseudoInnerSL_of_coindex_eq_one`: rigidity in every
  indefinite signature, and in the Lorentzian case in every dimension.
* `PseudoInnerProductSpace.eq_metricTrace_div_smul_pseudoInnerSL`: in finite dimension the factor is
  the metric trace over the dimension.

## iii. Table of contents

- A. Null vectors from the signature
- B. Rigidity on the null cone

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press,
  1983, Chapter 2, Exercise 14.
-/
public section

open Module

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [PseudoInnerProductSpace ℝ V]

/-!
## A. Null vectors from the signature
-/

/-- A timelike and a spacelike vector span a null direction: with `u'` the projection of `u`
orthogonal to `t`, the vector `√(-⟪t, t⟫) u' + √⟪u', u'⟫ t` is null and pairs nontrivially with
`t`, `⟪k, t⟫ = √⟪u', u'⟫ ⟪t, t⟫`. -/
lemma exists_isNull_of_inner_self_neg_of_pos {t u : V} (ht : pseudoInner ℝ t t < 0)
    (hu : 0 < pseudoInner ℝ u u) : ∃ k : V, IsNull k ∧ pseudoInner ℝ k t ≠ 0 := by
  have htt : pseudoInner ℝ t t ≠ 0 := ht.ne
  set u' := u - (pseudoInner ℝ u t / pseudoInner ℝ t t) • t
  have hu't : pseudoInner ℝ u' t = 0 := by
    simp only [u', pseudoInner_sub_left, real_pseudoInner_smul_left]
    field_simp
    ring
  have hu'u' : pseudoInner ℝ u u ≤ pseudoInner ℝ u' u' := by
    have e : pseudoInner ℝ u' u' = pseudoInner ℝ u u
        - pseudoInner ℝ u t ^ 2 / pseudoInner ℝ t t := by
      simp only [u', pseudoInner_sub_left, pseudoInner_sub_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right,
        real_pseudoInner_comm u t]
      field_simp
      ring
    rw [e, sub_eq_add_neg, le_add_iff_nonneg_right, neg_nonneg]
    exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht.le
  have hpos : 0 < pseudoInner ℝ u' u' := hu.trans_le hu'u'
  have htu' : pseudoInner ℝ t u' = 0 := by rw [real_pseudoInner_comm]; exact hu't
  have hkt : pseudoInner ℝ (√(-pseudoInner ℝ t t) • u' + √(pseudoInner ℝ u' u') • t) t ≠ 0 := by
    simp only [pseudoInner_add_left, real_pseudoInner_smul_left, hu't, mul_zero, zero_add]
    exact mul_ne_zero (Real.sqrt_pos.mpr hpos).ne' ht.ne
  refine ⟨√(-pseudoInner ℝ t t) • u' + √(pseudoInner ℝ u' u') • t, ⟨?_, fun h0 ↦ hkt ?_⟩, hkt⟩
  · simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
    pseudoInner_smul_right, hu't,
      htu']
    have h1 := Real.mul_self_sqrt (neg_nonneg.mpr ht.le)
    have h2 := Real.mul_self_sqrt hpos.le
    linear_combination (pseudoInner ℝ u' u') * h1 + (pseudoInner ℝ t t) * h2
  · rw [h0, pseudoInner_zero_left]

/-- A positive coindex gives a timelike vector: a maximal positive definite subspace is
nonzero. -/
lemma exists_isTimelike_of_coindex_ne_zero (h : coindex V ≠ 0) : ∃ t : V, IsTimelike t :=
  exists_inner_self_pos_of_coindex_ne_zero h

/-- An indefinite metric has a null vector: positive index and coindex give a spacelike and a
timelike vector (`exists_isNull_of_inner_self_neg_of_pos`). -/
lemma exists_isNull_of_index_ne_zero_of_coindex_ne_zero (hind : index V ≠ 0)
    (hcoind : coindex V ≠ 0) : ∃ k : V, IsNull k := by
  obtain ⟨t, ht⟩ := exists_inner_self_neg_of_index_ne_zero hind
  obtain ⟨u, hu⟩ := exists_inner_self_pos_of_coindex_ne_zero hcoind
  obtain ⟨k, hk, -⟩ := exists_isNull_of_inner_self_neg_of_pos ht hu
  exact ⟨k, hk⟩

/-- A nonzero null vector exists exactly when the metric is indefinite, in finite dimension:
`(∃ k, IsNull k) ↔ index V ≠ 0 ∧ coindex V ≠ 0`. For the forward direction, a null `k` pairs
nontrivially with some `x` by nondegeneracy, `p = ⟪k, x⟫ ≠ 0`, and with `c = 1 / (|⟪x, x⟫| + 1)`
the vectors `k ∓ c p x` have `⟪·, ·⟫ = c p² (∓2 + c ⟪x, x⟫)`, of both signs
(`one_le_index_of_neg`, `one_le_coindex_of_pos`). -/
lemma exists_isNull_iff_index_ne_zero_and_coindex_ne_zero [FiniteDimensional ℝ V] :
    (∃ k : V, IsNull k) ↔ index V ≠ 0 ∧ coindex V ≠ 0 := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ exists_isNull_of_index_ne_zero_of_coindex_ne_zero h.1 h.2⟩
  obtain ⟨x, hx⟩ : ∃ x : V, pseudoInner ℝ k x ≠ 0 := by
    by_contra! h
    exact hk.2 (eq_zero_of_pseudoInner_eq_zero h)
  set p := pseudoInner ℝ k x
  set q := pseudoInner ℝ x x
  set c : ℝ := 1 / (|q| + 1)
  have hc : 0 < c := by positivity
  have hcq : |c * q| < 1 := by
    rw [abs_mul, abs_of_pos hc, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    exact lt_add_one _
  have hp2 : 0 < p ^ 2 := by positivity
  have hval (s : ℝ) : pseudoInner ℝ (k + s • x) (k + s • x) = s * (2 * p + s * q) := by
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right,
      real_pseudoInner_comm k x, hk.1, p, q]
    ring
  obtain ⟨hcq1, hcq2⟩ := abs_lt.mp hcq
  have hneg : pseudoInner ℝ (k + (-(c * p)) • x) (k + (-(c * p)) • x) < 0 := by
    rw [hval]
    nlinarith [mul_pos hc hp2]
  have hpos : 0 < pseudoInner ℝ (k + (c * p) • x) (k + (c * p) • x) := by
    rw [hval]
    nlinarith [mul_pos hc hp2]
  refine ⟨Nat.one_le_iff_ne_zero.mp (one_le_index_of_neg (fun h0 ↦ ?_) hneg),
    Nat.one_le_iff_ne_zero.mp (one_le_coindex_of_pos (fun h0 ↦ ?_) hpos)⟩
  · rw [h0, pseudoInner_zero_left] at hneg
    exact lt_irrefl 0 hneg
  · rw [h0, pseudoInner_zero_left] at hpos
    exact lt_irrefl 0 hpos

/-- A Lorentz vector space of dimension at least two has a null vector: coindex `1` and
dimension `≥ 2` give index `≥ 1` (`exists_isNull_of_index_ne_zero_of_coindex_ne_zero`). -/
lemma exists_isNull_of_coindex_eq_one (hcoind : coindex V = 1) (hdim : 2 ≤ finrank ℝ V) :
    ∃ k : V, IsNull k := by
  have : FiniteDimensional ℝ V := finiteDimensional_of_coindex_pos (by omega)
  have hc := coindex_add_index_eq_finrank V
  exact exists_isNull_of_index_ne_zero_of_coindex_ne_zero (by omega) (by omega)

/-!
## B. Rigidity on the null cone
-/

/-- A symmetric form vanishing on the null cone is a multiple of the metric once there is a
nonzero null vector. No dimension, signature or finiteness is assumed: the null vector and
nondegeneracy give a hyperbolic pair, and
`LinearMap.BilinForm.exists_eq_smul_of_apply_self_eq_zero` applies. -/
lemma exists_eq_smul_pseudoInnerSL_of_isNull {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u)
    {k : V} (hk : IsNull k) (hnull : ∀ v, pseudoInner ℝ v v = 0 → B v v = 0) :
    ∃ c : ℝ, B = c • (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) := by
  set g : LinearMap.BilinForm ℝ V := (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ).toBilinForm
  have hgv (v w : V) : g v w = pseudoInner ℝ v w := pseudoInnerSL_apply v w
  have hg : g.IsSymm := ⟨fun v w ↦ by rw [hgv, hgv, real_pseudoInner_comm]⟩
  have hk' : g k ≠ 0 := fun h0 ↦ hk.2 (eq_zero_of_pseudoInner_eq_zero fun w ↦ by
    rw [← hgv, h0, LinearMap.zero_apply])
  obtain ⟨c, hc⟩ := LinearMap.BilinForm.exists_eq_smul_of_apply_self_eq_zero (B := B.toBilinForm)
    hg ⟨hB⟩ ⟨2, two_ne_zero, by norm_num⟩ ((hgv k k).trans hk.1) hk'
    fun v hv ↦ hnull v ((hgv v v).symm.trans hv)
  refine ⟨c, ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  have h := LinearMap.congr_fun₂ hc u v
  rw [ContinuousLinearMap.toBilinForm_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    hgv] at h
  rw [h, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, pseudoInnerSL_apply]

/-- In rank at most one every bilinear form is a multiple of the metric: the zero space, or
a line, where it is `eq_smul_pseudoInnerSL_of_finrank_eq_one`. -/
lemma exists_eq_smul_pseudoInnerSL_of_rank_le_one (h : Module.rank ℝ V ≤ 1)
    (B : V →L[ℝ] V →L[ℝ] ℝ) : ∃ c : ℝ, B = c • (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) := by
  obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp h
  by_cases h0 : v₀ = 0
  · refine ⟨0, ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hv₀ u
    simp [h0]
  · exact ⟨_, eq_smul_pseudoInnerSL_of_finrank_eq_one
    ((finrank_eq_one_iff_of_ne_zero' v₀ h0).mpr hv₀)
      h0 B⟩

/-- The sharp form of null-cone rigidity: every continuous symmetric bilinear form vanishing
on the null cone is a multiple of the metric if and only if `V` has a nonzero null vector or rank
at most one. Otherwise `B = ⟪u, ·⟫ ⟪u, ·⟫`, for any `u ≠ 0`, is a counterexample: it vanishes on
the null cone `{0}`, and `B w w = 0 ≠ ⟪u, u⟫ ⟪w, w⟫` for `w ⊥ u`, `w ≠ 0`. -/
lemma forall_exists_eq_smul_pseudoInnerSL_iff :
    (∀ B : V →L[ℝ] V →L[ℝ] ℝ, (∀ u v, B u v = B v u) → (∀ v, pseudoInner ℝ v v = 0 → B v v = 0) →
      ∃ c : ℝ, B = c • (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ)) ↔
      (∃ k : V, IsNull k) ∨ Module.rank ℝ V ≤ 1 := by
  refine ⟨fun H ↦ ?_, ?_⟩
  · by_contra! hc
    obtain ⟨hnn, hrank⟩ := hc
    have hiso : ∀ v : V, pseudoInner ℝ v v = 0 → v = 0 := fun v hv ↦ by
      by_contra hv0
      exact hnn v ⟨hv, hv0⟩
    have hrank : ¬ ∃ v₀ : V, ∀ v, ∃ r : ℝ, r • v₀ = v := fun h ↦
      (not_le.mpr hrank) (rank_le_one_iff.mpr h)
    push Not at hrank
    obtain ⟨u, hu⟩ := hrank 0
    have hu0 : u ≠ 0 := fun h ↦ (hu 0) (by simp [h])
    obtain ⟨w', hw'⟩ := hrank u
    have huu : pseudoInner ℝ u u ≠ 0 := fun h ↦ hu0 (hiso u h)
    set w := w' - (pseudoInner ℝ u w' / pseudoInner ℝ u u) • u
    have huw : pseudoInner ℝ u w = 0 := by
      simp only [w, pseudoInner_sub_right, pseudoInner_smul_right]
      field_simp
      ring
    have hw0 : w ≠ 0 := fun h ↦ hw' _ (sub_eq_zero.mp h).symm
    let φ : V →L[ℝ] ℝ := (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) u
    obtain ⟨c, hc⟩ := H (φ.smulRight φ) (fun a b ↦ by simp [mul_comm])
      fun v hv ↦ by simp [hiso v hv]
    have h1 := congrArg (fun C : V →L[ℝ] V →L[ℝ] ℝ ↦ C u u) hc
    have h2 := congrArg (fun C : V →L[ℝ] V →L[ℝ] ℝ ↦ C w w) hc
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      φ, real_pseudoInnerSL_apply, huw, mul_zero] at h1 h2
    rw [pseudoInnerSL_apply] at h1 h2
    have hcu : c = pseudoInner ℝ u u := mul_right_cancel₀ huu h1.symm
    rw [hcu] at h2
    exact (mul_ne_zero huu fun h ↦ hw0 (hiso w h)) h2.symm
  · rintro (⟨k, hk⟩ | h) B hB hnull
    · exact exists_eq_smul_pseudoInnerSL_of_isNull hB hk hnull
    · exact exists_eq_smul_pseudoInnerSL_of_rank_le_one h B

/-- The sharp form of null-cone rigidity in finite dimension: every continuous symmetric
bilinear form vanishing on the null cone is a multiple of the metric if and only if the metric is
indefinite (`index V ≠ 0 ∧ coindex V ≠ 0`) or `finrank ℝ V ≤ 1`.
`forall_exists_eq_smul_pseudoInnerSL_iff` with
`exists_isNull_iff_index_ne_zero_and_coindex_ne_zero`. -/
lemma forall_exists_eq_smul_pseudoInnerSL_iff_of_finiteDimensional [FiniteDimensional ℝ V] :
    (∀ B : V →L[ℝ] V →L[ℝ] ℝ, (∀ u v, B u v = B v u) → (∀ v, pseudoInner ℝ v v = 0 → B v v = 0) →
      ∃ c : ℝ, B = c • (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ)) ↔
      (index V ≠ 0 ∧ coindex V ≠ 0) ∨ finrank ℝ V ≤ 1 := by
  rw [forall_exists_eq_smul_pseudoInnerSL_iff, exists_isNull_iff_index_ne_zero_and_coindex_ne_zero,
    ← finrank_eq_rank, Nat.cast_le_one]

/-- Null-cone rigidity in every indefinite signature `(p, q)`, `p, q ≥ 1`: positive index and
coindex give a null vector (`exists_isNull_of_index_ne_zero_of_coindex_ne_zero`). -/
lemma exists_eq_smul_pseudoInnerSL_of_index_ne_zero_of_coindex_ne_zero (hind : index V ≠ 0)
    (hcoind : coindex V ≠ 0) {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u)
    (hnull : ∀ v, pseudoInner ℝ v v = 0 → B v v = 0) :
    ∃ c : ℝ, B = c • (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) :=
  have ⟨_, hk⟩ := exists_isNull_of_index_ne_zero_of_coindex_ne_zero hind hcoind
  exists_eq_smul_pseudoInnerSL_of_isNull hB hk hnull

/-- Null-cone rigidity in a Lorentz vector space, in every dimension: in dimension `≥ 2`,
coindex `1` leaves index `≥ 1`
(`exists_eq_smul_pseudoInnerSL_of_index_ne_zero_of_coindex_ne_zero`), and dimension `≤ 1` is rank
at most one. -/
lemma exists_eq_smul_pseudoInnerSL_of_coindex_eq_one (hcoind : coindex V = 1)
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u)
    (hnull : ∀ v, pseudoInner ℝ v v = 0 → B v v = 0) :
    ∃ c : ℝ, B = c • (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) := by
  have : FiniteDimensional ℝ V := finiteDimensional_of_coindex_pos (by omega)
  rcases le_or_gt 2 (finrank ℝ V) with h | h
  · have hc := coindex_add_index_eq_finrank V
    exact exists_eq_smul_pseudoInnerSL_of_index_ne_zero_of_coindex_ne_zero (by omega) (by omega) hB
      hnull
  · refine exists_eq_smul_pseudoInnerSL_of_rank_le_one ?_ B
    rw [← finrank_eq_rank]
    exact_mod_cast Nat.lt_succ_iff.mp h

/-- The factor is the metric trace over the dimension: `B = c g` forces
`c n = tr_g B`. For `V = 0` both sides vanish. -/
lemma eq_metricTrace_div_smul_pseudoInnerSL [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [T2Space V] [FiniteDimensional ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ}
    (h : B = c • (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ)) :
    B = (metricTrace B / finrank ℝ V) • (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) := by
  rcases eq_or_ne (finrank ℝ V) 0 with h0 | h0
  · have : Subsingleton V := finrank_zero_iff.mp h0
    exact ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
      simp [Subsingleton.elim u 0]
  · rw [h, metricTrace_smul_pseudoInnerSL]
    field_simp

end PseudoInnerProductSpace
