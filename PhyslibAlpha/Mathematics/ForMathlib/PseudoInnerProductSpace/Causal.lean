/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoSum
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Causal character and timecones

A vector `v` of a pseudo-inner product space is *timelike* if `0 < ⟪v, v⟫`, *null* if
`⟪v, v⟫ = 0` and `v ≠ 0`, *spacelike* if `⟪v, v⟫ < 0` or `v = 0`, and *causal* if it is timelike
or null.

## i. Overview

The signature convention is `(+, -, …, -)`: a Lorentz vector space has coindex `1`.
Relative to a timelike `t`, a causal `v` is *future-directed* when `0 < ⟪v, t⟫`, that is, when it
lies in the causal cone of `t`: the time orientation is the vector `t`, data, with no quotient.

In a Lorentz vector space (`coindex E = 1`), the orthogonal complement of a timelike vector is
spacelike (O'Neill, Lemma 5.26), whence the Cauchy–Schwarz inequality on it. From this:
* two future-directed causal vectors have `0 ≤ ⟪v, w⟫`, strictly if one is timelike (O'Neill,
  Lemma 5.29 and Exercise 5.3), so the future causal cone is a convex cone and the time
  orientation of `t` is that of every future timelike `t'`;
* a causal vector is future- or past-directed;
* Cauchy–Schwarz runs backwards on timelike vectors (O'Neill, Proposition 5.30), and so does the
  triangle inequality on future causal vectors (O'Neill, Corollary 5.31);
* a vector pairing non-negatively with every future causal vector is causal or zero, in every
  signature. The converse, and with it the self-duality of the closed future cone, needs coindex `1`
  (`PseudoInnerProductSpace.dual_closedFutureCone`).

* `PseudoInnerProductSpace.IsTimelike`, `IsNull`, `IsSpacelike`, `IsCausal`: causal character.
* `PseudoInnerProductSpace.IsFutureCausal t v`, `IsFutureTimelike t v`: future-directed relative
  to `t`.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`, and the
numbering is his.

## ii. Key results

* `isCausal_iff`, `isSpacelike_iff_not_isCausal`: the trichotomy.
* `inner_self_neg_of_inner_eq_zero`: `t^⊥` is spacelike for timelike `t` (O'Neill 5.26).
* `inner_sq_le_of_inner_eq_zero`: Cauchy–Schwarz on `t^⊥`.
* `inner_self_mul_inner_self_le`: the **reversed Cauchy–Schwarz inequality** (O'Neill 5.30).
* `IsFutureCausal.inner_nonneg`, `IsFutureCausal.inner_pos_of_isTimelike`: the timecones
  (O'Neill 5.29).
* `IsFutureCausal.add`, `IsFutureTimelike.add`, `isFutureCausal_congr`, `isFutureTimelike_congr`,
  `IsCausal.isFutureCausal_or_neg`: convexity of the cones, change of reference vector, and the
  past/future dichotomy.
* `inner_self_nonneg_of_forall_inner_nonneg`: the dual of the future causal cone lies in
  `0 ≤ ⟪v, v⟫`, in every signature.
* `sqrt_inner_add_le`: the **reversed triangle inequality** (O'Neill 5.31).
* `isTimelike_rescale_neg_iff`, `isCausal_rescale_neg_iff`, `isFutureCausal_rescale_neg_iff`,
  `isFutureTimelike_rescale_neg_iff`: the causal character of `-⟪·, ·⟫`, O'Neill's of `⟪·, ·⟫`.

## iii. Table of contents

- A. Causal character and timecones
- B. Causal character
- C. Unfolding, the zero vector and scaling
- D. Lorentz vector spaces
- E. The opposite sign convention

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definition 3.3, Lemmas 5.26–5.29, Proposition 5.30, Corollary 5.31.
-/

/-!
## A. Causal character and timecones
-/

open Module

namespace PseudoInnerProductSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E]

@[expose] public section

/-- A timelike vector: `0 < ⟪v, v⟫` (O'Neill, Definition 3.3, for `-g`). -/
def IsTimelike (v : E) : Prop := 0 < pseudoInner ℝ v v

/-- A null (lightlike) vector: `⟪v, v⟫ = 0` and `v ≠ 0` (O'Neill, Definition 3.3). -/
def IsNull (v : E) : Prop := pseudoInner ℝ v v = 0 ∧ v ≠ 0

/-- A spacelike vector: `⟪v, v⟫ < 0` or `v = 0` (O'Neill, Definition 3.3, for `-g`). -/
def IsSpacelike (v : E) : Prop := pseudoInner ℝ v v < 0 ∨ v = 0

/-- A causal (nonspacelike) vector: timelike or null (O'Neill, §5). -/
def IsCausal (v : E) : Prop := 0 ≤ pseudoInner ℝ v v ∧ v ≠ 0

/-- A causal vector future-directed relative to `t`: `0 < ⟪v, t⟫`, the causal cone of a
timelike `t` (O'Neill, §5). -/
def IsFutureCausal (t v : E) : Prop := IsCausal v ∧ 0 < pseudoInner ℝ v t

/-- A timelike vector future-directed relative to `t`: in the timecone of `t` (O'Neill, §5). -/
def IsFutureTimelike (t v : E) : Prop := IsTimelike v ∧ 0 < pseudoInner ℝ v t

end

public section

variable {t t' u v w x y : E}

/-!
## B. Causal character
-/

lemma IsTimelike.ne_zero (h : IsTimelike v) : v ≠ 0 := by
  rintro rfl
  simp [IsTimelike] at h

lemma IsTimelike.isCausal (h : IsTimelike v) : IsCausal v := ⟨h.le, h.ne_zero⟩

lemma IsNull.isCausal (h : IsNull v) : IsCausal v := ⟨h.1.ge, h.2⟩

lemma isCausal_iff : IsCausal v ↔ IsTimelike v ∨ IsNull v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim IsTimelike.isCausal IsNull.isCausal⟩
  rcases h.1.lt_or_eq with h' | h'
  · exact .inl h'
  · exact .inr ⟨h'.symm, h.2⟩

lemma isSpacelike_iff_not_isCausal : IsSpacelike v ↔ ¬ IsCausal v := by
  simp only [IsSpacelike, IsCausal, not_and_or, not_le, not_not]

lemma IsFutureTimelike.isFutureCausal (h : IsFutureTimelike t v) : IsFutureCausal t v :=
  ⟨h.1.isCausal, h.2⟩

lemma IsFutureCausal.ne_zero (h : IsFutureCausal t v) : v ≠ 0 := h.1.2

lemma IsFutureCausal.smul (h : IsFutureCausal t v) {c : ℝ} (hc : 0 < c) :
    IsFutureCausal t (c • v) := by
  refine ⟨⟨?_, smul_ne_zero hc.ne' h.ne_zero⟩, ?_⟩
  · rw [real_pseudoInner_smul_left, pseudoInner_smul_right, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg c) h.1.1
  · rw [real_pseudoInner_smul_left]
    exact mul_pos hc h.2

/-- A timelike vector is future-directed relative to itself. -/
lemma IsTimelike.isFutureTimelike_self (h : IsTimelike t) : IsFutureTimelike t t := ⟨h, h⟩

/-!
## C. Unfolding, the zero vector and scaling
-/

/-- The defining condition of `IsTimelike`. -/
lemma isTimelike_def : IsTimelike v ↔ 0 < pseudoInner ℝ v v := Iff.rfl

/-- The defining condition of `IsNull`. -/
lemma isNull_def : IsNull v ↔ pseudoInner ℝ v v = 0 ∧ v ≠ 0 := Iff.rfl

/-- The defining condition of `IsSpacelike`. -/
lemma isSpacelike_def : IsSpacelike v ↔ pseudoInner ℝ v v < 0 ∨ v = 0 := Iff.rfl

/-- The defining condition of `IsCausal`. -/
lemma isCausal_def : IsCausal v ↔ 0 ≤ pseudoInner ℝ v v ∧ v ≠ 0 := Iff.rfl

/-- The defining condition of `IsFutureCausal`. -/
lemma isFutureCausal_def : IsFutureCausal t v ↔ IsCausal v ∧ 0 < pseudoInner ℝ v t := Iff.rfl

/-- The defining condition of `IsFutureTimelike`. -/
lemma isFutureTimelike_def : IsFutureTimelike t v ↔ IsTimelike v ∧ 0 < pseudoInner ℝ v t :=
  Iff.rfl

/-- The zero vector is not timelike. -/
@[simp] lemma not_isTimelike_zero : ¬ IsTimelike (0 : E) := fun h ↦ h.ne_zero rfl

/-- The zero vector is not null. -/
@[simp] lemma not_isNull_zero : ¬ IsNull (0 : E) := fun h ↦ h.2 rfl

/-- The zero vector is spacelike. -/
@[simp] lemma isSpacelike_zero : IsSpacelike (0 : E) := .inr rfl

/-- The zero vector is not causal. -/
@[simp] lemma not_isCausal_zero : ¬ IsCausal (0 : E) := fun h ↦ h.2 rfl

/-- The zero vector is not future causal. -/
@[simp] lemma not_isFutureCausal_zero : ¬ IsFutureCausal t (0 : E) := fun h ↦ h.ne_zero rfl

/-- The zero vector is not future timelike. -/
@[simp] lemma not_isFutureTimelike_zero : ¬ IsFutureTimelike t (0 : E) :=
  fun h ↦ h.1.ne_zero rfl

/-- The square of `c • v` is `c * c` times that of `v`. -/
lemma pseudoInner_smul_self (c : ℝ) (v : E) :
    pseudoInner ℝ (c • v) (c • v) = c * c * pseudoInner ℝ v v := by
  rw [real_pseudoInner_smul_left, pseudoInner_smul_right, ← mul_assoc]

/-- Scaling by a nonzero real preserves timelike vectors. -/
lemma isTimelike_smul_iff {c : ℝ} (hc : c ≠ 0) : IsTimelike (c • v) ↔ IsTimelike v := by
  rw [isTimelike_def, isTimelike_def, pseudoInner_smul_self,
    mul_pos_iff_of_pos_left (mul_self_pos.mpr hc)]

/-- Scaling by a nonzero real preserves null vectors. -/
lemma isNull_smul_iff {c : ℝ} (hc : c ≠ 0) : IsNull (c • v) ↔ IsNull v := by
  rw [isNull_def, isNull_def, pseudoInner_smul_self, mul_eq_zero_iff_left (mul_self_ne_zero.mpr hc),
    smul_ne_zero_iff_right hc]

/-- Scaling by a nonzero real preserves causal vectors. -/
lemma isCausal_smul_iff {c : ℝ} (hc : c ≠ 0) : IsCausal (c • v) ↔ IsCausal v := by
  rw [isCausal_iff, isCausal_iff, isTimelike_smul_iff hc, isNull_smul_iff hc]

/-- Scaling by a nonzero real preserves spacelike vectors. -/
lemma isSpacelike_smul_iff {c : ℝ} (hc : c ≠ 0) : IsSpacelike (c • v) ↔ IsSpacelike v := by
  rw [isSpacelike_iff_not_isCausal, isSpacelike_iff_not_isCausal, isCausal_smul_iff hc]

/-- `-v` is timelike iff `v` is. -/
@[simp] lemma isTimelike_neg_iff : IsTimelike (-v) ↔ IsTimelike v := by
  rw [← neg_one_smul ℝ v, isTimelike_smul_iff (neg_ne_zero.mpr one_ne_zero)]

/-- `-v` is null iff `v` is. -/
@[simp] lemma isNull_neg_iff : IsNull (-v) ↔ IsNull v := by
  rw [← neg_one_smul ℝ v, isNull_smul_iff (neg_ne_zero.mpr one_ne_zero)]

/-- `-v` is causal iff `v` is. -/
@[simp] lemma isCausal_neg_iff : IsCausal (-v) ↔ IsCausal v := by
  rw [← neg_one_smul ℝ v, isCausal_smul_iff (neg_ne_zero.mpr one_ne_zero)]

/-- `-v` is spacelike iff `v` is. -/
@[simp] lemma isSpacelike_neg_iff : IsSpacelike (-v) ↔ IsSpacelike v := by
  rw [← neg_one_smul ℝ v, isSpacelike_smul_iff (neg_ne_zero.mpr one_ne_zero)]

/-- A positive multiple of a future timelike vector is future timelike. -/
lemma IsFutureTimelike.smul (h : IsFutureTimelike t v) {c : ℝ} (hc : 0 < c) :
    IsFutureTimelike t (c • v) :=
  ⟨(isTimelike_smul_iff hc.ne').mpr h.1, by
    rw [real_pseudoInner_smul_left]
    exact mul_pos hc h.2⟩

/-!
## D. Lorentz vector spaces
-/

/-- No two orthogonal timelike vectors in a Lorentz vector space: they would span a positive
definite plane, of dimension `2 > coindex E`. -/
lemma not_isTimelike_of_inner_eq_zero (hE : coindex E = 1) (hu : IsTimelike u)
    (huv : pseudoInner ℝ u v = 0) : ¬ IsTimelike v := by
  intro hv
  have hvu : pseudoInner ℝ v u = 0 := by rw [real_pseudoInner_comm]; exact huv
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro s r h
    have h1 := congrArg (pseudoInner ℝ u) h
    have h2 := congrArg (pseudoInner ℝ v) h
    simp only [pseudoInner_add_right, pseudoInner_smul_right, huv, hvu, pseudoInner_zero_right,
      mul_zero, add_zero, zero_add] at h1 h2
    exact ⟨(mul_eq_zero.mp h1).resolve_right hu.ne', (mul_eq_zero.mp h2).resolve_right hv.ne'⟩
  have hP : ∀ z ∈ Submodule.span ℝ (Set.range ![u, v]), z ≠ 0 → 0 < pseudoInner ℝ z z := by
    intro z hz hz0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hz0 ⊢
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, huv, hvu, mul_zero, add_zero, zero_add]
    have hc : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hz0 (by simp [h.1, h.2])
    have h0 : 0 ≤ c 0 * (c 0 * pseudoInner ℝ u u) := by
      rw [← mul_assoc]
      exact mul_nonneg (mul_self_nonneg _) hu.le
    have h1 : 0 ≤ c 1 * (c 1 * pseudoInner ℝ v v) := by
      rw [← mul_assoc]
      exact mul_nonneg (mul_self_nonneg _) hv.le
    rcases hc with hc | hc
    · refine add_pos_of_pos_of_nonneg ?_ h1
      rw [← mul_assoc]
      exact mul_pos (mul_self_pos.mpr hc) hu
    · refine add_pos_of_nonneg_of_pos h0 ?_
      rw [← mul_assoc]
      exact mul_pos (mul_self_pos.mpr hc) hv
  have : FiniteDimensional ℝ E := finiteDimensional_of_coindex_pos (hE.symm ▸ zero_lt_one)
  have h := finrank_le_coindex hP
  rw [finrank_span_eq_card hli, Fintype.card_fin, hE] at h
  exact Nat.not_succ_le_self 1 h

/-- The orthogonal complement of a timelike vector is spacelike (O'Neill, Lemma 5.26). A
null `v ⊥ u` is perturbed inside `u^⊥` to a timelike vector, using nondegeneracy. -/
lemma inner_self_neg_of_inner_eq_zero (hE : coindex E = 1) (hu : IsTimelike u)
    (huv : pseudoInner ℝ u v = 0) (hv : v ≠ 0) : pseudoInner ℝ v v < 0 := by
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hpos | hnull
  · exact not_isTimelike_of_inner_eq_zero hE hu huv hpos
  obtain ⟨z, hz⟩ : ∃ z, pseudoInner ℝ v z ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (eq_zero_of_pseudoInner_eq_zero h)
  have hvu : pseudoInner ℝ v u = 0 := by rw [real_pseudoInner_comm]; exact huv
  set z' := z - (pseudoInner ℝ u z / pseudoInner ℝ u u) • u with hz'
  have huz' : pseudoInner ℝ u z' = 0 := by
    rw [hz', pseudoInner_sub_right, pseudoInner_smul_right, div_mul_cancel₀ _ hu.ne', sub_self]
  have hvz' : pseudoInner ℝ v z' = pseudoInner ℝ v z := by
    rw [hz', pseudoInner_sub_right, pseudoInner_smul_right, hvu, mul_zero, sub_zero]
  set a := pseudoInner ℝ v z'
  have ha : a ≠ 0 := by rw [hvz']; exact hz
  set ε := 1 / (|pseudoInner ℝ z' z'| + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεz : -1 < ε * pseudoInner ℝ z' z' := by
    have h1 : ε * |pseudoInner ℝ z' z'| < 1 := by
      rw [hε, one_div, inv_mul_lt_iff₀ (by positivity), mul_one]
      linarith
    nlinarith [neg_abs_le (pseudoInner ℝ z' z')]
  set w := v + (ε * a) • z'
  refine not_isTimelike_of_inner_eq_zero hE hu (v := w) ?_ ?_
  · simp only [w, pseudoInner_add_right, pseudoInner_smul_right, huv, huz', mul_zero, add_zero]
  · have hz'v : pseudoInner ℝ z' v = a := real_pseudoInner_comm _ _
    have e : pseudoInner ℝ w w = ε * a ^ 2 * (ε * pseudoInner ℝ z' z' + 2) := by
      simp only [w, pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right, ← hnull, hz'v]
      ring
    rw [IsTimelike, e]
    exact mul_pos (by positivity) (by linarith)

/-- A causal vector is not orthogonal to a timelike vector. -/
lemma IsTimelike.inner_ne_zero (hE : coindex E = 1) (hu : IsTimelike u) (hv : IsCausal v) :
    pseudoInner ℝ u v ≠ 0 :=
  fun h ↦ (inner_self_neg_of_inner_eq_zero hE hu h hv.2).not_ge hv.1

/-- A map preserving squares into the orthogonal complement of a causal vector in
Lorentz signature has negative definite source. A nonzero null vector in the source
would force a timelike vector whose image cannot be orthogonal to a causal vector. -/
lemma IsCausal.inner_self_neg_of_orthogonal_image
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [PseudoInnerProductSpace ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [PseudoInnerProductSpace ℝ W]
    {k : W} (hk : IsCausal k) (hw : coindex W = 1) {f : V → W}
    (hf : ∀ u, pseudoInner ℝ (f u) (f u) = pseudoInner ℝ u u)
    (ho : ∀ u, pseudoInner ℝ k (f u) = 0) {u : V} (hu : u ≠ 0) :
    pseudoInner ℝ u u < 0 := by
  have hn (v : V) (hv : IsTimelike v) : False := by
    have h : IsTimelike (f v) := by unfold IsTimelike; rw [hf]; exact hv
    exact h.inner_ne_zero hw hk ((real_pseudoInner_comm _ _).trans (ho v))
  rcases lt_trichotomy (pseudoInner ℝ u u) 0 with h | h | h
  · exact h
  · obtain ⟨z, hz⟩ : ∃ z, pseudoInner ℝ u z ≠ 0 := by
      by_contra! hz
      exact hu (eq_zero_of_pseudoInner_eq_zero hz)
    let c := (1 - pseudoInner ℝ z z) / (2 * pseudoInner ℝ u z)
    apply (hn (z + c • u) _).elim
    have he : pseudoInner ℝ (z + c • u) (z + c • u) = 1 := by
      simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right, real_pseudoInner_comm u z, h, c]
      field_simp
      ring
    unfold IsTimelike
    rw [he]
    exact zero_lt_one
  · exact (hn u h).elim

/-- The annihilator of a timelike velocity is spacelike for the inverse metric.
In particular the nonzero material characteristics of a timelike flow are disjoint
from the null characteristics of a Lorentzian wave operator. -/
lemma IsTimelike.dualPseudoInnerSL_neg_of_annihilates [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] (hE : coindex E = 1)
    (hu : IsTimelike u) {ξ : E →L[ℝ] ℝ} (hξ : ξ ≠ 0) (hz : ξ u = 0) :
    dualPseudoInnerSL E ξ ξ < 0 := by
  rw [dualPseudoInnerSL_eq_pseudoInner_sharpL]
  apply inner_self_neg_of_inner_eq_zero hE hu ((pseudoInner_sharpL_right u ξ).trans hz)
  intro h
  apply hξ
  rw [← pseudoInnerSL_sharpL ξ, h, map_zero]

/-- Cauchy–Schwarz on `u^⊥`, a spacelike subspace for timelike `u`. -/
lemma inner_sq_le_of_inner_eq_zero (hE : coindex E = 1) (hu : IsTimelike u)
    (hx : pseudoInner ℝ u x = 0) (hy : pseudoInner ℝ u y = 0) :
    pseudoInner ℝ x y ^ 2 ≤ pseudoInner ℝ x x * pseudoInner ℝ y y := by
  have h (s : ℝ) : 0 ≤ -pseudoInner ℝ y y * (s * s) + -(2 * pseudoInner ℝ x y) * s +
      -pseudoInner ℝ x x := by
    have hz : pseudoInner ℝ u (x + s • y) = 0 := by
      simp only [pseudoInner_add_right, pseudoInner_smul_right, hx, hy, mul_zero, add_zero]
    have hneg : pseudoInner ℝ (x + s • y) (x + s • y) ≤ 0 := by
      by_cases h0 : x + s • y = 0
      · rw [h0, pseudoInner_zero_left]
      · exact (inner_self_neg_of_inner_eq_zero hE hu hz h0).le
    have e : pseudoInner ℝ (x + s • y) (x + s • y) =
        pseudoInner ℝ y y * (s * s) + 2 * pseudoInner ℝ x y * s + pseudoInner ℝ x x := by
      simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right]
      rw [real_pseudoInner_comm x y]
      ring
    linarith
  have hd := discrim_le_zero h
  rw [discrim] at hd
  nlinarith

/-- The orthogonal decomposition along a timelike `u`: `v = (⟪u, v⟫ / ⟪u, u⟫) u + v'`,
`v' ⊥ u`. -/
lemma inner_sub_smul_eq_zero (hu : IsTimelike u) (v : E) :
    pseudoInner ℝ u (v - (pseudoInner ℝ u v / pseudoInner ℝ u u) • u) = 0 := by
  rw [pseudoInner_sub_right, pseudoInner_smul_right, div_mul_cancel₀ _ hu.ne', sub_self]

/-- **The reversed Cauchy–Schwarz inequality** (O'Neill, Proposition 5.30):
`⟪u, u⟫ ⟪v, v⟫ ≤ ⟪u, v⟫²` for timelike `u` and every `v`. -/
lemma inner_self_mul_inner_self_le (hE : coindex E = 1) (hu : IsTimelike u) (v : E) :
    pseudoInner ℝ u u * pseudoInner ℝ v v ≤ pseudoInner ℝ u v ^ 2 := by
  set a := pseudoInner ℝ u v / pseudoInner ℝ u u
  set v' := v - a • u
  have h0 : pseudoInner ℝ u v' = 0 := inner_sub_smul_eq_zero hu v
  have h0' : pseudoInner ℝ v' u = 0 := by rw [real_pseudoInner_comm]; exact h0
  have hv : v = a • u + v' := by simp [v']
  have hv' : pseudoInner ℝ v' v' ≤ 0 := by
    by_cases h : v' = 0
    · rw [h, pseudoInner_zero_left]
    · exact (inner_self_neg_of_inner_eq_zero hE hu h0 h).le
  have e1 : pseudoInner ℝ v v = a ^ 2 * pseudoInner ℝ u u + pseudoInner ℝ v' v' := by
    rw [hv]
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, h0, h0']
    ring
  have e2 : pseudoInner ℝ u v = a * pseudoInner ℝ u u := by
    rw [hv, pseudoInner_add_right, pseudoInner_smul_right, h0, add_zero]
  rw [e1, e2]
  nlinarith [hu.le, mul_nonpos_of_nonneg_of_nonpos hu.le hv']

/-- The decomposition of a future causal `v` along a timelike `t`: `v = a t + v'` with `a > 0`,
`v' ⊥ t` and `-⟪v', v'⟫ ≤ a² ⟪t, t⟫`. -/
lemma IsFutureCausal.exists_decomp (ht : IsTimelike t) (hv : IsFutureCausal t v) :
    ∃ a v', 0 < a ∧ pseudoInner ℝ t v' = 0 ∧ v = a • t + v' ∧
      -pseudoInner ℝ v' v' ≤ a ^ 2 * pseudoInner ℝ t t := by
  set a := pseudoInner ℝ t v / pseudoInner ℝ t t
  set v' := v - a • t
  have h0 : pseudoInner ℝ t v' = 0 := inner_sub_smul_eq_zero ht v
  have h0' : pseudoInner ℝ v' t = 0 := by rw [real_pseudoInner_comm]; exact h0
  have hv' : v = a • t + v' := by simp [v']
  have ha : 0 < a := div_pos (by rw [real_pseudoInner_comm]; exact hv.2) ht
  refine ⟨a, v', ha, h0, hv', ?_⟩
  have e1 : pseudoInner ℝ v v = a ^ 2 * pseudoInner ℝ t t + pseudoInner ℝ v' v' := by
    rw [hv']
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, h0, h0']
    ring
  linarith [hv.1.1]

/-- Future causal vectors pair non-negatively (O'Neill, Lemma 5.29 and Exercise 5.3). -/
lemma IsFutureCausal.inner_nonneg (hE : coindex E = 1) (ht : IsTimelike t)
    (hv : IsFutureCausal t v) (hw : IsFutureCausal t w) : 0 ≤ pseudoInner ℝ v w := by
  obtain ⟨a, v', ha, hv0, rfl, hva⟩ := hv.exists_decomp ht
  obtain ⟨b, w', hb, hw0, rfl, hwb⟩ := hw.exists_decomp ht
  have hv0' : pseudoInner ℝ v' t = 0 := by rw [real_pseudoInner_comm]; exact hv0
  have hcs := inner_sq_le_of_inner_eq_zero hE ht hv0 hw0
  have hv'0 : pseudoInner ℝ v' v' ≤ 0 := by
    by_cases h : v' = 0
    · rw [h, pseudoInner_zero_left]
    · exact (inner_self_neg_of_inner_eq_zero hE ht hv0 h).le
  have hw'0 : pseudoInner ℝ w' w' ≤ 0 := by
    by_cases h : w' = 0
    · rw [h, pseudoInner_zero_left]
    · exact (inner_self_neg_of_inner_eq_zero hE ht hw0 h).le
  set c := pseudoInner ℝ t t
  have hc : 0 < c := ht
  have hprod : pseudoInner ℝ v' w' ^ 2 ≤ (a * b * c) ^ 2 := by
    calc pseudoInner ℝ v' w' ^ 2 ≤ pseudoInner ℝ v' v' * pseudoInner ℝ w' w' := hcs
      _ = (-pseudoInner ℝ v' v') * (-pseudoInner ℝ w' w') := by ring
      _ ≤ (a ^ 2 * c) * (b ^ 2 * c) :=
        mul_le_mul hva hwb (neg_nonneg.mpr hw'0) (by positivity)
      _ = (a * b * c) ^ 2 := by ring
  have hle : -(a * b * c) ≤ pseudoInner ℝ v' w' :=
    (abs_le_of_sq_le_sq' hprod (by positivity)).1
  have e : pseudoInner ℝ (a • t + v') (b • t + w') = a * b * c + pseudoInner ℝ v' w' := by
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, hv0', hw0, c]
    ring
  rw [e]
  linarith

/-- A future timelike and a future causal vector pair positively (O'Neill, Lemma 5.29). -/
lemma IsFutureCausal.inner_pos_of_isTimelike (hE : coindex E = 1) (ht : IsTimelike t)
    (hv : IsFutureCausal t v) (hv' : IsTimelike v) (hw : IsFutureCausal t w) :
    0 < pseudoInner ℝ v w := by
  rcases (hv.inner_nonneg hE ht hw).lt_or_eq with h | h
  · exact h
  · exfalso
    -- `w ⊥ v` with `v` timelike forces `w` spacelike
    exact hv'.inner_ne_zero hE hw.1 h.symm

/-- The future causal cone is convex: sums of future causal vectors are future causal. -/
lemma IsFutureCausal.add (hE : coindex E = 1) (ht : IsTimelike t) (hv : IsFutureCausal t v)
    (hw : IsFutureCausal t w) : IsFutureCausal t (v + w) := by
  have hvw := hv.inner_nonneg hE ht hw
  have hlt : 0 < pseudoInner ℝ (v + w) t := by
    rw [pseudoInner_add_left]
    linarith [hv.2, hw.2]
  refine ⟨⟨?_, fun h ↦ by rw [h, pseudoInner_zero_left] at hlt; exact lt_irrefl _ hlt⟩, hlt⟩
  have e : pseudoInner ℝ (v + w) (v + w) =
      pseudoInner ℝ v v + 2 * pseudoInner ℝ v w + pseudoInner ℝ w w := by
    simp only [pseudoInner_add_left, pseudoInner_add_right]
    rw [real_pseudoInner_comm v w]
    ring
  rw [e]
  linarith [hv.1.1, hw.1.1]

/-- The future timecone is convex: sums of future timelike vectors are future timelike. -/
lemma IsFutureTimelike.add (hE : coindex E = 1) (ht : IsTimelike t)
    (hv : IsFutureTimelike t v) (hw : IsFutureTimelike t w) : IsFutureTimelike t (v + w) := by
  have hvw := hv.isFutureCausal.inner_nonneg hE ht hw.isFutureCausal
  refine ⟨?_, (hv.isFutureCausal.add hE ht hw.isFutureCausal).2⟩
  have e : pseudoInner ℝ (v + w) (v + w) =
      pseudoInner ℝ v v + 2 * pseudoInner ℝ v w + pseudoInner ℝ w w := by
    simp only [pseudoInner_add_left, pseudoInner_add_right]
    rw [real_pseudoInner_comm v w]
    ring
  rw [IsTimelike, e]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg hv.1 (mul_nonneg zero_le_two hvw)) hw.1.le

/-- Change of reference vector: the time orientation of `t` is that of every future timelike
`t'`. -/
lemma isFutureCausal_congr (hE : coindex E = 1) (ht : IsTimelike t)
    (ht' : IsFutureTimelike t t') : IsFutureCausal t v ↔ IsFutureCausal t' v := by
  have htt' : IsFutureTimelike t' t := ⟨ht, by rw [real_pseudoInner_comm]; exact ht'.2⟩
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  · rw [real_pseudoInner_comm]
    exact ht'.isFutureCausal.inner_pos_of_isTimelike hE ht ht'.1 h
  · rw [real_pseudoInner_comm]
    exact htt'.isFutureCausal.inner_pos_of_isTimelike hE ht'.1 ht h

/-- A causal vector is future- or past-directed. -/
lemma IsCausal.isFutureCausal_or_neg (hE : coindex E = 1) (ht : IsTimelike t)
    (hv : IsCausal v) : IsFutureCausal t v ∨ IsFutureCausal t (-v) := by
  have h : pseudoInner ℝ v t ≠ 0 := by rw [real_pseudoInner_comm]; exact ht.inner_ne_zero hE hv
  rcases h.lt_or_gt with h | h
  · refine .inr ⟨⟨?_, neg_ne_zero.mpr hv.2⟩, ?_⟩
    · rw [pseudoInner_neg_left, pseudoInner_neg_right, neg_neg]
      exact hv.1
    · rw [pseudoInner_neg_left]
      linarith
  · exact .inl ⟨hv, h⟩

/-- Change of reference vector for timelike vectors: the timelike vectors future-directed for
a causal `t` are those future-directed for every future timelike `t'`. The reference `t` may be
null; for causal vectors it must be timelike (`isFutureCausal_congr`). -/
lemma isFutureTimelike_congr (hE : coindex E = 1) (ht : IsCausal t)
    (ht' : IsFutureTimelike t t') : IsFutureTimelike t v ↔ IsFutureTimelike t' v := by
  have htf : IsFutureCausal t' t := ⟨ht, by rw [real_pseudoInner_comm]; exact ht'.2⟩
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  · rcases h.1.isCausal.isFutureCausal_or_neg hE ht'.1 with h' | h'
    · exact h'.2
    · have hneg : IsTimelike (-v) := by
        rw [IsTimelike, pseudoInner_neg_left, pseudoInner_neg_right, neg_neg]
        exact h.1
      have hlt := h'.inner_pos_of_isTimelike hE ht'.1 hneg htf
      rw [pseudoInner_neg_left] at hlt
      linarith [h.2]
  · exact IsFutureCausal.inner_pos_of_isTimelike hE ht'.1 ⟨h.1.isCausal, h.2⟩ h.1 htf

/-- A vector pairing non-negatively with every future causal vector is causal or zero. If
`Δ = α t + δ` were spacelike, the future null vector `μ t + δ`, `μ² ⟪t, t⟫ = -⟪δ, δ⟫`, would pair
negatively with it. No signature is assumed. This is one half of self-duality; the other half, and
the self-duality of the closed future cone, holds in coindex `1`
(`PseudoInnerProductSpace.dual_closedFutureCone`) and fails otherwise: in the positive definite
plane with `t = (1, 0)` the future causal vectors `(1, 2)` and `(1, -2)` pair to `-3`. -/
lemma inner_self_nonneg_of_forall_inner_nonneg (ht : IsTimelike t)
    {Δ : E} (h : ∀ w, IsFutureCausal t w → 0 ≤ pseudoInner ℝ Δ w) : 0 ≤ pseudoInner ℝ Δ Δ := by
  set α := pseudoInner ℝ t Δ / pseudoInner ℝ t t
  set δ := Δ - α • t
  have h0 : pseudoInner ℝ t δ = 0 := inner_sub_smul_eq_zero ht Δ
  have h0' : pseudoInner ℝ δ t = 0 := by rw [real_pseudoInner_comm]; exact h0
  have hΔ : Δ = α • t + δ := by simp [δ]
  set c := pseudoInner ℝ t t
  have hc : 0 < c := ht
  have e1 : pseudoInner ℝ Δ Δ = α ^ 2 * c + pseudoInner ℝ δ δ := by
    rw [hΔ]
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, h0, h0', c]
    ring
  rw [e1]
  by_contra hneg
  push Not at hneg
  set μ := √(-pseudoInner ℝ δ δ / c)
  have hδ : pseudoInner ℝ δ δ < 0 := by nlinarith [sq_nonneg α]
  have hμ2 : μ ^ 2 * c = -pseudoInner ℝ δ δ := by
    rw [Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hδ.le) hc.le), div_mul_cancel₀ _ hc.ne']
  have hμ : 0 < μ := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hδ) hc)
  have hμα : α < μ := by
    have : α ^ 2 < μ ^ 2 := by nlinarith
    exact (abs_lt_of_sq_lt_sq' this hμ.le).2
  set w := μ • t + δ
  have hwt : pseudoInner ℝ w t = μ * c := by
    simp only [w, pseudoInner_add_left, real_pseudoInner_smul_left, h0', c]
    ring
  have hw : IsFutureCausal t w := by
    refine ⟨⟨?_, fun h ↦ ?_⟩, ?_⟩
    · have e : pseudoInner ℝ w w = μ ^ 2 * c + pseudoInner ℝ δ δ := by
        simp only [w, pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
          pseudoInner_smul_right, h0, h0', c]
        ring
      rw [e, hμ2]
      simp
    · rw [h, pseudoInner_zero_left] at hwt
      nlinarith
    · rw [hwt]
      positivity
  have hΔw : pseudoInner ℝ Δ w = α * μ * c + pseudoInner ℝ δ δ := by
    rw [hΔ]
    simp only [w, pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, h0, h0', c]
    ring
  have := h w hw
  rw [hΔw, ← neg_neg (pseudoInner ℝ δ δ), ← hμ2] at this
  nlinarith

/-- Reversed Cauchy–Schwarz in square-root form, including null vectors in the same cone. -/
lemma IsFutureCausal.sqrt_mul_sqrt_le_inner (hE : coindex E = 1) (ht : IsTimelike t)
    (hv : IsFutureCausal t v) (hw : IsFutureCausal t w) :
    √(pseudoInner ℝ v v) * √(pseudoInner ℝ w w) ≤ pseudoInner ℝ v w := by
  have hcs : pseudoInner ℝ v v * pseudoInner ℝ w w ≤ pseudoInner ℝ v w ^ 2 := by
    rcases hv.1.1.lt_or_eq with h | h
    · exact inner_self_mul_inner_self_le hE h w
    · rw [← h, zero_mul]
      exact sq_nonneg _
  rw [← Real.sqrt_mul hv.1.1]
  exact Real.sqrt_le_iff.mpr ⟨hv.inner_nonneg hE ht hw, hcs⟩

/-- Dual characterization of proper time by future timelike supporting covectors.
The null case follows by testing against `v + ε t`; it needs no timelike endpoint assumption. -/
lemma IsFutureCausal.le_sqrt_inner_of_forall (ht : IsTimelike t)
    (hv : IsFutureCausal t v) {L : ℝ}
    (h : ∀ u, IsFutureTimelike t u → L * √(pseudoInner ℝ u u) ≤ pseudoInner ℝ v u) :
    L ≤ √(pseudoInner ℝ v v) := by
  rcases hv.1.1.lt_or_eq with hvv | hvv
  · have htest := h v ⟨hvv, hv.2⟩
    have hs : 0 < √(pseudoInner ℝ v v) := Real.sqrt_pos.mpr hvv
    have hsq := Real.sq_sqrt hvv.le
    nlinarith
  · rw [← hvv, Real.sqrt_zero]
    by_contra hnot
    have hLp : 0 < L := lt_of_not_ge hnot
    let ε : ℝ := L ^ 2 / pseudoInner ℝ v t
    have hε : 0 < ε := div_pos (sq_pos_of_pos hLp) hv.2
    have hεeq : ε * pseudoInner ℝ v t = L ^ 2 := div_mul_cancel₀ _ hv.2.ne'
    have hpair : pseudoInner ℝ v (v + ε • t) = ε * pseudoInner ℝ v t := by
      rw [pseudoInner_add_right, pseudoInner_smul_right, ← hvv, zero_add]
    have hnorm : pseudoInner ℝ (v + ε • t) (v + ε • t) =
        2 * ε * pseudoInner ℝ v t + ε ^ 2 * pseudoInner ℝ t t := by
      simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right, ← hvv]
      rw [real_pseudoInner_comm v t]
      ring
    have hpos : 0 < pseudoInner ℝ (v + ε • t) (v + ε • t) := by
      rw [hnorm]
      have := mul_pos (sq_pos_of_pos hε) ht
      have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hε) hv.2
      linarith
    have hu : IsFutureTimelike t (v + ε • t) := by
      refine ⟨hpos, ?_⟩
      rw [pseudoInner_add_left, real_pseudoInner_smul_left]
      exact add_pos hv.2 (mul_pos hε ht)
    have htest := h (v + ε • t) hu
    rw [hpair] at htest
    have hsq := mul_self_le_mul_self (mul_nonneg hLp.le (Real.sqrt_nonneg _)) htest
    have hs := Real.sq_sqrt hpos.le
    have htest' : L ^ 2 * (2 * ε * pseudoInner ℝ v t + ε ^ 2 * pseudoInner ℝ t t) ≤
        ε ^ 2 * pseudoInner ℝ v t ^ 2 := by
      nlinarith [hs]
    have he : ε ^ 2 * pseudoInner ℝ v t ^ 2 = L ^ 4 := by
      calc
        _ = (ε * pseudoInner ℝ v t) ^ 2 := by ring
        _ = _ := by rw [hεeq]; ring
    have hnonneg : 0 ≤ L ^ 2 * (ε ^ 2 * pseudoInner ℝ t t) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ht.le)
    have hmain : L ^ 2 * (2 * ε * pseudoInner ℝ v t) = 2 * L ^ 4 := by
      calc
        _ = 2 * L ^ 2 * (ε * pseudoInner ℝ v t) := by ring
        _ = _ := by rw [hεeq]; ring
    nlinarith [pow_pos hLp 4]

/-- **The reversed triangle inequality** (O'Neill, Corollary 5.31): for future causal `v` and
`w`, `√⟪v, v⟫ + √⟪w, w⟫ ≤ √⟪v + w, v + w⟫`. -/
lemma sqrt_inner_add_le (hE : coindex E = 1) (ht : IsTimelike t) (hv : IsFutureCausal t v)
    (hw : IsFutureCausal t w) :
    √(pseudoInner ℝ v v) + √(pseudoInner ℝ w w) ≤ √(pseudoInner ℝ (v + w) (v + w)) := by
  have hvw := hv.inner_nonneg hE ht hw
  have hA : 0 ≤ pseudoInner ℝ v v := hv.1.1
  have hB : 0 ≤ pseudoInner ℝ w w := hw.1.1
  have hAB := hv.sqrt_mul_sqrt_le_inner hE ht hw
  have e : pseudoInner ℝ (v + w) (v + w) =
      pseudoInner ℝ v v + 2 * pseudoInner ℝ v w + pseudoInner ℝ w w := by
    simp only [pseudoInner_add_left, pseudoInner_add_right]
    rw [real_pseudoInner_comm v w]
    ring
  have hS : 0 ≤ pseudoInner ℝ (v + w) (v + w) := by rw [e]; linarith
  rw [Real.le_sqrt (by positivity) hS, e, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  linarith

/-!
## E. The opposite sign convention

The causal character of the negated form `-⟪·, ·⟫` (`rescale (-1)`) is O'Neill's causal character
of `⟪·, ·⟫`, of signature `(-, +, …, +)`.
-/

/-- `v` is timelike for `-⟪·, ·⟫` iff `⟪v, v⟫ < 0`. -/
lemma isTimelike_rescale_neg_iff :
    (letI := rescale (V := E) (-1); IsTimelike v) ↔ pseudoInner ℝ v v < 0 :=
  Iff.trans (b := 0 < (letI := rescale (V := E) (-1); pseudoInner ℝ v v)) Iff.rfl
    (by rw [pseudoInner_rescale, neg_one_mul, neg_pos])

/-- Null vectors do not depend on the sign convention. -/
lemma isNull_rescale_neg_iff : (letI := rescale (V := E) (-1); IsNull v) ↔ IsNull v :=
  and_congr_left' (by rw [pseudoInner_rescale, neg_one_mul, neg_eq_zero])

/-- `v` is spacelike for `-⟪·, ·⟫` iff `0 < ⟪v, v⟫` or `v = 0`. -/
lemma isSpacelike_rescale_neg_iff :
    (letI := rescale (V := E) (-1); IsSpacelike v) ↔ 0 < pseudoInner ℝ v v ∨ v = 0 :=
  or_congr_left (by rw [pseudoInner_rescale, neg_one_mul, neg_lt_zero])

/-- `v` is causal for `-⟪·, ·⟫` iff `⟪v, v⟫ ≤ 0` and `v ≠ 0`. -/
lemma isCausal_rescale_neg_iff :
    (letI := rescale (V := E) (-1); IsCausal v) ↔ pseudoInner ℝ v v ≤ 0 ∧ v ≠ 0 :=
  and_congr_left' (by rw [pseudoInner_rescale, neg_one_mul, neg_nonneg])

/-- `v` is future causal relative to `t` for `-⟪·, ·⟫` iff it is causal for `-⟪·, ·⟫` and
`⟪v, t⟫ < 0`. -/
lemma isFutureCausal_rescale_neg_iff :
    (letI := rescale (V := E) (-1); IsFutureCausal t v) ↔
      (pseudoInner ℝ v v ≤ 0 ∧ v ≠ 0) ∧ pseudoInner ℝ v t < 0 :=
  and_congr isCausal_rescale_neg_iff (by rw [pseudoInner_rescale, neg_one_mul, neg_pos])

/-- `v` is future timelike relative to `t` for `-⟪·, ·⟫` iff `⟪v, v⟫ < 0` and `⟪v, t⟫ < 0`. -/
lemma isFutureTimelike_rescale_neg_iff :
    (letI := rescale (V := E) (-1); IsFutureTimelike t v) ↔
      pseudoInner ℝ v v < 0 ∧ pseudoInner ℝ v t < 0 :=
  and_congr isTimelike_rescale_neg_iff (by rw [pseudoInner_rescale, neg_one_mul, neg_pos])

end

end PseudoInnerProductSpace
