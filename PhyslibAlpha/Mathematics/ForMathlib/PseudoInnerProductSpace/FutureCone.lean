/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.NullCone
public import Mathlib.Analysis.Convex.Cone.Dual

/-!
# The future cones of a Lorentz vector space

In a Lorentz vector space `E` (`coindex E = 1`, signature `(+, -, …, -)`) time-oriented by a
timelike vector `t`, the future timelike vectors form the open future cone `V⁺`, a Mathlib
`ConvexCone`; the future causal vectors form a blunt `ConvexCone`, the cone of a cone structure;
and with `0` they form the closed future cone `V̄⁺ = {v | 0 ≤ ⟪v, v⟫, 0 ≤ ⟪v, t⟫}`, a Mathlib
`ProperCone`. The closed future cone is **self-dual** for the pseudo-inner product,
`(V̄⁺)* = V̄⁺`, and it is also the dual of the open cone, `(V⁺)* = V̄⁺`, with Mathlib's
`PointedCone.dual` of the bilinear form `⟪·, ·⟫`; in finite dimension `⟪·, ·⟫` is a continuous
perfect pairing, and the same holds for `ProperCone.dual`. The cones depend on `t` only through
its time orientation. The coindex hypothesis is forced: in the Euclidean plane two future causal
vectors pair negatively (`Counterexample.FutureCone`).

## i. Overview

In a Hausdorff topological vector space the open cone is open, it is the interior of the closed
cone, and the closed cone is the closure of the open one and of the future causal cone. Every
vector is a difference of two future timelike vectors. The closed cone is closed with no
topological hypothesis beyond the continuity of `⟪u, ·⟫` built into the class: it is an
intersection of closed half-spaces, by self-duality.

* `PseudoInnerProductSpace.futureTimelikeCone hE ht`: the open future cone `V⁺` of `t`.
* `PseudoInnerProductSpace.futureCausalCone hE ht`: the future causal vectors, a blunt cone.
* `PseudoInnerProductSpace.closedFutureCone hE ht`: the closed future cone `V̄⁺`, a proper cone.

## ii. Key results

* `PseudoInnerProductSpace.dual_closedFutureCone`, `ProperCone.dual_closedFutureCone`:
  **self-duality**, `(V̄⁺)* = V̄⁺`.
* `PseudoInnerProductSpace.dual_futureTimelikeCone`: `(V⁺)* = V̄⁺`.
* `PseudoInnerProductSpace.isFutureTimelike_iff_forall_inner_pos`: `V⁺` is the strict dual of
  `V̄⁺ \ {0}`.
* `PseudoInnerProductSpace.exists_isNull_inner_nonpos`: in dimension at least `2`, a vector
  outside `V⁺` pairs non-positively with a future null vector.
* `PseudoInnerProductSpace.add_mem_futureTimelikeCone_of_mem_closedFutureCone`: `V̄⁺ + V⁺ ⊆ V⁺`.
* `PseudoInnerProductSpace.futureTimelikeCone_congr`, `closedFutureCone_congr`: the cones of two
  timelike vectors in the same time orientation agree.
* `PseudoInnerProductSpace.isOpen_futureTimelikeCone`, `interior_closedFutureCone`,
  `closure_futureTimelikeCone`, `closure_futureCausalCone`: the topology of the cones.
* `PseudoInnerProductSpace.isContPerfPair_toBilinForm`: in finite dimension `⟪·, ·⟫` is a
  continuous perfect pairing.

Beats lgt's coordinate cones `openForwardCone`, `closedForwardCone` (one Minkowski space
`ℝ^{1+d}`, sets with no cone structure and no duality) and Physlib's Minkowski-only causal
character by holding in every Lorentz vector space, as Mathlib cones with Mathlib's duality.

## iii. Table of contents

- A. Continuity of the form
- B. Future vectors in a Lorentz vector space
- C. The cones
- D. Duality
- E. Change of reference vector
- F. Topology

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 5, Lemmas 5.26–5.29 (timecones).
-/

@[expose] public section

open Module Set Filter Topology

namespace PseudoInnerProductSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E] {t t' u v w : E}

/-!
## A. Continuity of the form
-/

/-- The form is continuous in its second argument. -/
lemma continuous_pseudoInner_right (u : E) : Continuous fun w ↦ pseudoInner ℝ u w :=
  (pseudoInnerSL (𝕜 := ℝ) u).continuous

/-- The form is continuous in its first argument. -/
lemma continuous_pseudoInner_left (u : E) : Continuous fun w ↦ pseudoInner ℝ w u :=
  (continuous_pseudoInner_right u).congr fun w ↦ real_pseudoInner_comm w u

/-- In finite dimension the form is jointly continuous. -/
lemma continuous_pseudoInner [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] : Continuous fun p : E × E ↦ pseudoInner ℝ p.1 p.2 := by
  have : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
  exact IsModuleTopology.continuous_bilinear_of_finite_left
    (pseudoInnerSL (𝕜 := ℝ) (E := E)).toBilinForm

/-- In finite dimension, `x ↦ ⟪f x, g x⟫` is continuous for continuous `f` and `g`. -/
lemma _root_.Continuous.pseudoInner {X : Type*} [TopologicalSpace X] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] {f g : X → E} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x ↦ pseudoInner ℝ (f x) (g x) :=
  continuous_pseudoInner.comp (hf.prodMk hg)

/-!
## B. Future vectors in a Lorentz vector space
-/

section Lorentz

/-- In a Lorentz vector space a vector with `0 ≤ ⟪v, v⟫` and `0 ≤ ⟪v, t⟫` is `0` or future
causal: a causal vector is never orthogonal to a timelike one. -/
lemma eq_zero_or_isFutureCausal (hE : coindex E = 1) (ht : IsTimelike t)
    (hv : 0 ≤ pseudoInner ℝ v v) (hvt : 0 ≤ pseudoInner ℝ v t) : v = 0 ∨ IsFutureCausal t v := by
  by_cases h : v = 0
  · exact .inl h
  · refine .inr ⟨⟨hv, h⟩, hvt.lt_of_ne ?_⟩
    rw [real_pseudoInner_comm]
    exact (ht.inner_ne_zero hE ⟨hv, h⟩).symm

/-- **Self-duality, pointwise.** In a Lorentz vector space `0 ≤ ⟪w, w⟫ ∧ 0 ≤ ⟪w, t⟫` iff `w`
pairs non-negatively with every such `v`. -/
lemma nonneg_and_nonneg_iff_forall (hE : coindex E = 1) (ht : IsTimelike t) :
    (0 ≤ pseudoInner ℝ w w ∧ 0 ≤ pseudoInner ℝ w t) ↔
      ∀ v, 0 ≤ pseudoInner ℝ v v → 0 ≤ pseudoInner ℝ v t → 0 ≤ pseudoInner ℝ v w := by
  refine ⟨fun hw v hv hvt ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · rcases eq_zero_or_isFutureCausal hE ht hv hvt with rfl | hv'
    · rw [pseudoInner_zero_left]
    rcases eq_zero_or_isFutureCausal hE ht hw.1 hw.2 with rfl | hw'
    · rw [pseudoInner_zero_right]
    exact hv'.inner_nonneg hE ht hw'
  · exact inner_self_nonneg_of_forall_inner_nonneg ht fun v hv ↦ by
      rw [real_pseudoInner_comm]
      exact h v hv.1.1 hv.2.le
  · rw [real_pseudoInner_comm]
    exact h t ht.le ht.le

/-- A future timelike vector pairs positively with every nonzero vector of the closed cone. -/
lemma IsFutureTimelike.inner_pos (hE : coindex E = 1) (ht : IsTimelike t)
    (hv : IsFutureTimelike t v) (hw : 0 ≤ pseudoInner ℝ w w) (hwt : 0 ≤ pseudoInner ℝ w t)
    (hw0 : w ≠ 0) : 0 < pseudoInner ℝ v w := by
  rcases eq_zero_or_isFutureCausal hE ht hw hwt with h | h
  · exact absurd h hw0
  · exact hv.isFutureCausal.inner_pos_of_isTimelike hE ht hv.1 h

/-- A future timelike vector pairs positively with every future causal vector. -/
lemma IsFutureTimelike.inner_pos_of_isFutureCausal (hE : coindex E = 1) (ht : IsTimelike t)
    (hv : IsFutureTimelike t v) (hw : IsFutureCausal t w) : 0 < pseudoInner ℝ v w :=
  hv.isFutureCausal.inner_pos_of_isTimelike hE ht hv.1 hw

/-- A vector off the line of `t` and outside the open future cone pairs non-positively with a
future null vector. Write `w = α t + δ` with `δ ⊥ t`, `δ ≠ 0`; then `k = μ t + δ`,
`μ² ⟪t, t⟫ = -⟪δ, δ⟫`, is future null and `⟪w, k⟫ = μ (α - μ) ⟪t, t⟫`, while `w ∉ V⁺` forces
`α ≤ μ`. -/
lemma exists_isNull_inner_nonpos_of_ne_smul (hE : coindex E = 1) (ht : IsTimelike t)
    (hw : ¬ IsFutureTimelike t w) (hwt : ∀ a : ℝ, w ≠ a • t) :
    ∃ k, IsFutureCausal t k ∧ pseudoInner ℝ k k = 0 ∧ pseudoInner ℝ w k ≤ 0 := by
  obtain ⟨α, δ, h0, rfl⟩ : ∃ (α : ℝ) (δ : E), pseudoInner ℝ t δ = 0 ∧ w = α • t + δ :=
    ⟨pseudoInner ℝ t w / pseudoInner ℝ t t, _, inner_sub_smul_eq_zero ht w, by simp⟩
  have hδ0 : δ ≠ 0 := fun h ↦ hwt α (by rw [h, add_zero])
  have hδ : pseudoInner ℝ δ δ < 0 := inner_self_neg_of_inner_eq_zero hE ht h0 hδ0
  have h0' : pseudoInner ℝ δ t = 0 := by rw [real_pseudoInner_comm]; exact h0
  have hc : 0 < pseudoInner ℝ t t := ht
  obtain ⟨μ, hμ, hμ2⟩ : ∃ μ, 0 < μ ∧ μ ^ 2 * pseudoInner ℝ t t = -pseudoInner ℝ δ δ :=
    ⟨_, Real.sqrt_pos.2 (div_pos (neg_pos.2 hδ) hc), by
      rw [Real.sq_sqrt (div_pos (neg_pos.2 hδ) hc).le, div_mul_cancel₀ _ hc.ne']⟩
  have hkt : pseudoInner ℝ (μ • t + δ) t = μ * pseudoInner ℝ t t := by
    simp only [pseudoInner_add_left, real_pseudoInner_smul_left, h0', add_zero]
  have hkk : pseudoInner ℝ (μ • t + δ) (μ • t + δ) = 0 := by
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, h0, h0', mul_zero, add_zero, zero_add]
    linear_combination hμ2
  have hk0 : μ • t + δ ≠ 0 := fun hk ↦ by
    rw [hk, pseudoInner_zero_left] at hkt
    nlinarith [mul_pos hμ hc]
  refine ⟨μ • t + δ, ⟨⟨hkk.ge, hk0⟩, by rw [hkt]; positivity⟩, hkk, ?_⟩
  have e : pseudoInner ℝ (α • t + δ) (μ • t + δ) =
      α * μ * pseudoInner ℝ t t - μ ^ 2 * pseudoInner ℝ t t := by
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, h0, h0', mul_zero, add_zero, zero_add]
    linear_combination hμ2
  rw [e]
  by_contra hlt
  refine hw ⟨?_, ?_⟩
  · have e1 : pseudoInner ℝ (α • t + δ) (α • t + δ) =
        α ^ 2 * pseudoInner ℝ t t + pseudoInner ℝ δ δ := by
      simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right, h0, h0']
      ring
    rw [IsTimelike, e1]
    nlinarith [mul_pos hμ hc]
  · simp only [pseudoInner_add_left, real_pseudoInner_smul_left, h0', add_zero]
    nlinarith [mul_pos hμ hc]

/-- **The open cone is the strict dual of the null cone**, used for causal completeness.
In a Lorentz vector space of dimension at least `2`, a vector outside the open future cone pairs
non-positively with a future null vector. In dimension `1` there is no null vector. -/
lemma exists_isNull_inner_nonpos (hE : coindex E = 1) (ht : IsTimelike t)
    (hdim : 2 ≤ finrank ℝ E) (hw : ¬ IsFutureTimelike t w) :
    ∃ k, IsFutureCausal t k ∧ pseudoInner ℝ k k = 0 ∧ pseudoInner ℝ w k ≤ 0 := by
  by_cases hwt : ∀ a : ℝ, w ≠ a • t
  · exact exists_isNull_inner_nonpos_of_ne_smul hE ht hw hwt
  push Not at hwt
  obtain ⟨a, rfl⟩ := hwt
  have ha : a ≤ 0 := not_lt.1 fun ha ↦ hw (IsFutureTimelike.smul ht.isFutureTimelike_self ha)
  obtain ⟨k, hk⟩ := exists_isNull_of_coindex_eq_one hE hdim
  have hkk : pseudoInner ℝ k k = 0 := hk.1
  rcases hk.isCausal.isFutureCausal_or_neg hE ht with hk' | hk'
  · refine ⟨k, hk', hkk, ?_⟩
    rw [real_pseudoInner_smul_left, real_pseudoInner_comm]
    exact mul_nonpos_of_nonpos_of_nonneg ha hk'.2.le
  · refine ⟨-k, hk', by rw [pseudoInner_neg_left, pseudoInner_neg_right, neg_neg, hkk], ?_⟩
    rw [real_pseudoInner_smul_left, real_pseudoInner_comm]
    exact mul_nonpos_of_nonpos_of_nonneg ha hk'.2.le

/-- `V⁺` is the strict dual of `V̄⁺ \ {0}`: a vector is future timelike iff it pairs positively
with every nonzero vector `v` with `0 ≤ ⟪v, v⟫` and `0 ≤ ⟪v, t⟫`. -/
lemma isFutureTimelike_iff_forall_inner_pos (hE : coindex E = 1) (ht : IsTimelike t) :
    IsFutureTimelike t w ↔ ∀ v, 0 ≤ pseudoInner ℝ v v → 0 ≤ pseudoInner ℝ v t → v ≠ 0 →
      0 < pseudoInner ℝ v w := by
  refine ⟨fun hw v hv hvt hv0 ↦ ?_, fun h ↦ by_contra fun hw ↦ ?_⟩
  · rw [real_pseudoInner_comm]
    exact hw.inner_pos hE ht hv hvt hv0
  have hwt : 0 < pseudoInner ℝ w t := by
    rw [real_pseudoInner_comm]
    exact h t ht.le ht.le ht.ne_zero
  have hne : ∀ a : ℝ, w ≠ a • t := by
    rintro a rfl
    rw [real_pseudoInner_smul_left] at hwt
    exact hw (IsFutureTimelike.smul ht.isFutureTimelike_self (pos_of_mul_pos_left hwt ht.le))
  obtain ⟨k, hk, hkk, hwk⟩ := exists_isNull_inner_nonpos_of_ne_smul hE ht hw hne
  have := h k hkk.ge hk.2.le hk.ne_zero
  rw [real_pseudoInner_comm] at this
  linarith

/-- A Lorentz vector space is finite-dimensional. -/
lemma finiteDimensional_of_coindex_eq_one (hE : coindex E = 1) : FiniteDimensional ℝ E :=
  finiteDimensional_of_coindex_pos (by omega)

end Lorentz

/-!
## C. The cones
-/

section Cones

variable (hE : coindex E = 1) (ht : IsTimelike t)

/-- The open future cone `V⁺` of a Lorentz vector space time-oriented by the timelike `t`: the
future timelike vectors, `0 < ⟪v, v⟫` and `0 < ⟪v, t⟫`. -/
def futureTimelikeCone : ConvexCone ℝ E where
  carrier := {v | IsFutureTimelike t v}
  smul_mem' _ hc _ hv := IsFutureTimelike.smul hv hc
  add_mem' _ hv _ hw := hv.add hE ht hw

/-- The future causal vectors, `0 ≤ ⟪v, v⟫`, `v ≠ 0` and `0 < ⟪v, t⟫`: a blunt convex cone, the
cone of a cone structure. -/
def futureCausalCone : ConvexCone ℝ E where
  carrier := {v | IsFutureCausal t v}
  smul_mem' _ hc _ hv := IsFutureCausal.smul hv hc
  add_mem' _ hv _ hw := hv.add hE ht hw

/-- The closed future cone `V̄⁺ = {v | 0 ≤ ⟪v, v⟫, 0 ≤ ⟪v, t⟫}`, the future causal vectors and
`0`: a proper cone. It is closed with no further hypothesis, as the intersection of the closed
half-spaces `0 ≤ ⟪u, ·⟫`, `u ∈ V̄⁺` (`nonneg_and_nonneg_iff_forall`). -/
def closedFutureCone : ProperCone ℝ E where
  carrier := {v | 0 ≤ pseudoInner ℝ v v ∧ 0 ≤ pseudoInner ℝ v t}
  add_mem' {v w} hv hw := (nonneg_and_nonneg_iff_forall hE ht).2 fun u hu hut ↦ by
    rw [pseudoInner_add_right]
    exact add_nonneg ((nonneg_and_nonneg_iff_forall hE ht).1 hv u hu hut)
      ((nonneg_and_nonneg_iff_forall hE ht).1 hw u hu hut)
  zero_mem' := by simp
  smul_mem' c v hv := by
    rw [← Nonneg.coe_smul]
    refine ⟨?_, ?_⟩
    · rw [pseudoInner_smul_self]
      exact mul_nonneg (mul_self_nonneg _) hv.1
    · rw [real_pseudoInner_smul_left]
      exact mul_nonneg c.2 hv.2
  isClosed' := by
    have h : {v : E | 0 ≤ pseudoInner ℝ v v ∧ 0 ≤ pseudoInner ℝ v t} =
        ⋂ u ∈ {v : E | 0 ≤ pseudoInner ℝ v v ∧ 0 ≤ pseudoInner ℝ v t},
          {w | 0 ≤ pseudoInner ℝ u w} := by
      ext w
      simp only [mem_iInter, mem_ofPred_eq]
      exact (nonneg_and_nonneg_iff_forall hE ht).trans
        ⟨fun h u hu ↦ h u hu.1 hu.2, fun h u hu hut ↦ h u ⟨hu, hut⟩⟩
    rw [h]
    exact isClosed_biInter fun u _ ↦ isClosed_le continuous_const (continuous_pseudoInner_right u)

@[simp]
lemma mem_futureTimelikeCone : v ∈ futureTimelikeCone hE ht ↔ IsFutureTimelike t v :=
  Iff.rfl

@[simp]
lemma mem_futureCausalCone : v ∈ futureCausalCone hE ht ↔ IsFutureCausal t v :=
  Iff.rfl

@[simp]
lemma mem_closedFutureCone :
    v ∈ closedFutureCone hE ht ↔ 0 ≤ pseudoInner ℝ v v ∧ 0 ≤ pseudoInner ℝ v t :=
  Iff.rfl

@[simp]
lemma coe_futureTimelikeCone : (futureTimelikeCone hE ht : Set E) = {v | IsFutureTimelike t v} :=
  rfl

@[simp]
lemma coe_futureCausalCone : (futureCausalCone hE ht : Set E) = {v | IsFutureCausal t v} :=
  rfl

lemma coe_closedFutureCone :
    (closedFutureCone hE ht : Set E) = {v | 0 ≤ pseudoInner ℝ v v ∧ 0 ≤ pseudoInner ℝ v t} :=
  rfl

/-- The closed future cone consists of `0` and the future causal vectors. -/
lemma mem_closedFutureCone_iff_eq_zero_or :
    v ∈ closedFutureCone hE ht ↔ v = 0 ∨ IsFutureCausal t v := by
  refine ⟨fun h ↦ eq_zero_or_isFutureCausal hE ht h.1 h.2, ?_⟩
  rintro (rfl | h)
  · exact (closedFutureCone hE ht).zero_mem
  · exact ⟨h.1.1, h.2.le⟩

lemma coe_closedFutureCone_eq_insert :
    (closedFutureCone hE ht : Set E) = insert 0 (futureCausalCone hE ht : Set E) := by
  ext v
  exact mem_closedFutureCone_iff_eq_zero_or hE ht

lemma futureTimelikeCone_le_futureCausalCone :
    futureTimelikeCone hE ht ≤ futureCausalCone hE ht :=
  fun _ hv ↦ IsFutureTimelike.isFutureCausal hv

lemma futureCausalCone_subset_closedFutureCone :
    (futureCausalCone hE ht : Set E) ⊆ closedFutureCone hE ht :=
  fun _ hv ↦ ⟨hv.1.1, hv.2.le⟩

lemma futureTimelikeCone_subset_closedFutureCone :
    (futureTimelikeCone hE ht : Set E) ⊆ closedFutureCone hE ht :=
  fun _ hv ↦ ⟨hv.1.le, hv.2.le⟩

/-- The reference vector lies in its open cone. -/
lemma self_mem_futureTimelikeCone : t ∈ futureTimelikeCone hE ht :=
  ht.isFutureTimelike_self

lemma blunt_futureTimelikeCone : (futureTimelikeCone hE ht).Blunt :=
  not_isFutureTimelike_zero

lemma blunt_futureCausalCone : (futureCausalCone hE ht).Blunt :=
  not_isFutureCausal_zero

/-- The closed future cone is salient: `V̄⁺ ∩ -V̄⁺ = {0}`. -/
lemma salient_closedFutureCone : (closedFutureCone hE ht : ConvexCone ℝ E).Salient := by
  intro v hv hv0 hnv
  have hv' : v ∈ closedFutureCone hE ht := hv
  have hnv' : -v ∈ closedFutureCone hE ht := hnv
  have h2 := hnv'.2
  rw [pseudoInner_neg_left] at h2
  rcases eq_zero_or_isFutureCausal hE ht hv'.1 hv'.2 with h | h
  · exact hv0 h
  · linarith [h.2]

lemma salient_futureCausalCone : (futureCausalCone hE ht).Salient := fun v hv _ hnv ↦ by
  have h := hnv.2
  rw [pseudoInner_neg_left] at h
  linarith [hv.2]

lemma salient_futureTimelikeCone : (futureTimelikeCone hE ht).Salient := fun v hv hv0 hnv ↦
  salient_futureCausalCone hE ht v (IsFutureTimelike.isFutureCausal hv) hv0
    (IsFutureTimelike.isFutureCausal hnv)

/-- `V̄⁺ + V⁺ ⊆ V⁺`. -/
lemma add_mem_futureTimelikeCone_of_mem_closedFutureCone (hv : v ∈ closedFutureCone hE ht)
    (hw : w ∈ futureTimelikeCone hE ht) : v + w ∈ futureTimelikeCone hE ht := by
  rcases (mem_closedFutureCone_iff_eq_zero_or hE ht).1 hv with rfl | hv'
  · rwa [zero_add]
  have hvw := hv'.inner_nonneg hE ht (IsFutureTimelike.isFutureCausal hw)
  refine ⟨?_, ?_⟩
  · have e : pseudoInner ℝ (v + w) (v + w) =
        pseudoInner ℝ v v + 2 * pseudoInner ℝ v w + pseudoInner ℝ w w := by
      simp only [pseudoInner_add_left, pseudoInner_add_right]
      rw [real_pseudoInner_comm v w]
      ring
    have hww : 0 < pseudoInner ℝ w w := hw.1
    rw [IsTimelike, e]
    linarith [hv'.1.1]
  · rw [pseudoInner_add_left]
    linarith [hv'.2, hw.2]

/-- `V⁺ + V̄⁺ ⊆ V⁺`. -/
lemma add_mem_futureTimelikeCone_of_mem_closedFutureCone' (hv : v ∈ futureTimelikeCone hE ht)
    (hw : w ∈ closedFutureCone hE ht) : v + w ∈ futureTimelikeCone hE ht := by
  rw [add_comm]
  exact add_mem_futureTimelikeCone_of_mem_closedFutureCone hE ht hw hv

/-- A vector of the closed cone plus a positive multiple of `t` is future timelike. -/
lemma add_smul_mem_futureTimelikeCone (hv : v ∈ closedFutureCone hE ht) {ε : ℝ} (hε : 0 < ε) :
    v + ε • t ∈ futureTimelikeCone hE ht :=
  add_mem_futureTimelikeCone_of_mem_closedFutureCone hE ht hv
    (IsFutureTimelike.smul ht.isFutureTimelike_self hε)

/-- A vector and its negative both lie in the closed future cone only if it is `0`. -/
lemma neg_mem_and_mem_closedFutureCone_iff :
    -v ∈ closedFutureCone hE ht ∧ v ∈ closedFutureCone hE ht ↔ v = 0 := by
  refine ⟨fun h ↦ by_contra fun hv0 ↦ salient_closedFutureCone hE ht v h.2 hv0 h.1, ?_⟩
  rintro rfl
  simp

end Cones

/-!
## D. Duality
-/

section Duality

variable (hE : coindex E = 1) (ht : IsTimelike t)

/-- **Self-duality of the closed future cone**: `(V̄⁺)* = V̄⁺` for the pseudo-inner product. -/
lemma dual_closedFutureCone :
    PointedCone.dual (pseudoInnerSL (𝕜 := ℝ) (E := E)).toBilinForm
      (closedFutureCone hE ht : Set E) =
      (closedFutureCone hE ht).toPointedCone := by
  ext w
  simp only [PointedCone.mem_dual, ContinuousLinearMap.toBilinForm_apply,
    pseudoInnerSL_apply (𝕜 := ℝ), SetLike.mem_coe, ProperCone.mem_toPointedCone,
    mem_closedFutureCone]
  exact ((nonneg_and_nonneg_iff_forall hE ht).trans
    ⟨fun h u hu ↦ h u hu.1 hu.2, fun h u hu hut ↦ h ⟨hu, hut⟩⟩).symm

/-- The dual of the open future cone is the closed future cone: `(V⁺)* = V̄⁺`. -/
lemma dual_futureTimelikeCone :
    PointedCone.dual (pseudoInnerSL (𝕜 := ℝ) (E := E)).toBilinForm
      (futureTimelikeCone hE ht : Set E) =
      (closedFutureCone hE ht).toPointedCone := by
  rw [← dual_closedFutureCone hE ht]
  refine le_antisymm (fun w hw v hv ↦ ?_) (PointedCone.dual_le_dual
    (futureTimelikeCone_subset_closedFutureCone hE ht))
  simp only [PointedCone.mem_dual, ContinuousLinearMap.toBilinForm_apply,
    pseudoInnerSL_apply (𝕜 := ℝ), SetLike.mem_coe, mem_futureTimelikeCone] at hw ⊢
  have htw : 0 ≤ pseudoInner ℝ t w := hw ht.isFutureTimelike_self
  by_contra hneg
  push Not at hneg
  obtain ⟨ε, hε, e⟩ : ∃ ε, 0 < ε ∧ ε * (pseudoInner ℝ t w + 1) = -pseudoInner ℝ v w :=
    ⟨_, div_pos (neg_pos.2 hneg) (by linarith), div_mul_cancel₀ _ (by linarith)⟩
  have h := hw (add_smul_mem_futureTimelikeCone hE ht hv hε)
  rw [pseudoInner_add_left, real_pseudoInner_smul_left] at h
  nlinarith

/-- The dual of the future causal cone is the closed future cone. -/
lemma dual_futureCausalCone :
    PointedCone.dual (pseudoInnerSL (𝕜 := ℝ) (E := E)).toBilinForm
      (futureCausalCone hE ht : Set E) =
      (closedFutureCone hE ht).toPointedCone := by
  refine le_antisymm ?_ ?_
  · rw [← dual_futureTimelikeCone hE ht]
    exact PointedCone.dual_le_dual (futureTimelikeCone_le_futureCausalCone hE ht)
  · rw [← dual_closedFutureCone hE ht]
    exact PointedCone.dual_le_dual (futureCausalCone_subset_closedFutureCone hE ht)

end Duality

/-!
## E. Change of reference vector
-/

section Congr

variable (hE : coindex E = 1) (ht : IsTimelike t)

/-- The open cones of two timelike vectors in the same time orientation agree. -/
lemma futureTimelikeCone_congr (ht' : IsFutureTimelike t t') :
    futureTimelikeCone hE ht = futureTimelikeCone hE ht'.1 :=
  ConvexCone.ext fun _ ↦ isFutureTimelike_congr hE ht.isCausal ht'

/-- The future causal cones of two timelike vectors in the same time orientation agree. -/
lemma futureCausalCone_congr (ht' : IsFutureTimelike t t') :
    futureCausalCone hE ht = futureCausalCone hE ht'.1 :=
  ConvexCone.ext fun _ ↦ isFutureCausal_congr hE ht ht'

/-- The closed cones of two timelike vectors in the same time orientation agree. -/
lemma closedFutureCone_congr (ht' : IsFutureTimelike t t') :
    closedFutureCone hE ht = closedFutureCone hE ht'.1 :=
  ProperCone.ext fun _ ↦ by
    rw [mem_closedFutureCone_iff_eq_zero_or, mem_closedFutureCone_iff_eq_zero_or,
      isFutureCausal_congr hE ht ht']

/-- The cones of `-t` are the past cones of `t`. -/
lemma mem_futureTimelikeCone_neg : v ∈ futureTimelikeCone hE (isTimelike_neg_iff.2 ht) ↔
    -v ∈ futureTimelikeCone hE ht := by
  simp only [mem_futureTimelikeCone, IsFutureTimelike, isTimelike_neg_iff, pseudoInner_neg_right,
    pseudoInner_neg_left]

lemma mem_futureCausalCone_neg : v ∈ futureCausalCone hE (isTimelike_neg_iff.2 ht) ↔
    -v ∈ futureCausalCone hE ht := by
  simp only [mem_futureCausalCone, IsFutureCausal, isCausal_neg_iff, pseudoInner_neg_right,
    pseudoInner_neg_left]

lemma mem_closedFutureCone_neg : v ∈ closedFutureCone hE (isTimelike_neg_iff.2 ht) ↔
    -v ∈ closedFutureCone hE ht := by
  simp only [mem_closedFutureCone, pseudoInner_neg_right, pseudoInner_neg_left, neg_neg]

end Congr

/-!
## F. Topology
-/

section Topology

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable (hE : coindex E = 1) (ht : IsTimelike t)

/-- The open future cone is open. -/
lemma isOpen_futureTimelikeCone [T2Space E] : IsOpen (futureTimelikeCone hE ht : Set E) := by
  have := finiteDimensional_of_coindex_eq_one hE
  exact (isOpen_lt continuous_const (continuous_id.pseudoInner continuous_id)).inter
    (isOpen_lt continuous_const (continuous_pseudoInner_left t))

include hE ht in
/-- Every vector is a difference of future timelike vectors: `v = s⁻¹ (t + s v) - s⁻¹ t`. -/
lemma exists_isFutureTimelike_add_smul [T2Space E] (v : E) :
    ∃ s : ℝ, 0 < s ∧ IsFutureTimelike t (t + s • v) := by
  have hc : Tendsto (fun s : ℝ ↦ t + s • v) (𝓝[>] 0) (𝓝 t) :=
    ((Continuous.tendsto' (by fun_prop) 0 t (by simp))).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hsv⟩ := ((hc.eventually ((isOpen_futureTimelikeCone hE ht).mem_nhds
    (self_mem_futureTimelikeCone hE ht))).and self_mem_nhdsWithin).exists
  exact ⟨s, hsv, hs⟩

/-- The interior of the closed future cone is the open future cone. -/
lemma interior_closedFutureCone [T2Space E] :
    interior (closedFutureCone hE ht : Set E) = futureTimelikeCone hE ht := by
  refine subset_antisymm (fun v hv ↦ ?_) (interior_maximal
    (futureTimelikeCone_subset_closedFutureCone hE ht) (isOpen_futureTimelikeCone hE ht))
  have hc : Tendsto (fun s : ℝ ↦ v - s • t) (𝓝[>] 0) (𝓝 v) :=
    ((Continuous.tendsto' (by fun_prop) 0 v (by simp))).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hsv⟩ :=
    ((hc.eventually (isOpen_interior.mem_nhds hv)).and self_mem_nhdsWithin).exists
  have h := add_smul_mem_futureTimelikeCone hE ht (interior_subset hs) hsv
  rwa [sub_add_cancel] at h

/-- The closed future cone is the closure of the open future cone. -/
lemma closure_futureTimelikeCone :
    closure (futureTimelikeCone hE ht : Set E) = closedFutureCone hE ht := by
  refine subset_antisymm (closure_minimal (futureTimelikeCone_subset_closedFutureCone hE ht)
    (closedFutureCone hE ht).isClosed) fun v hv ↦ ?_
  have hc : Tendsto (fun s : ℝ ↦ v + s • t) (𝓝[>] 0) (𝓝 v) :=
    ((Continuous.tendsto' (by fun_prop) 0 v (by simp))).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hc (eventually_nhdsWithin_of_forall fun s hs ↦
    add_smul_mem_futureTimelikeCone hE ht hv hs)

/-- The closed future cone is the closure of the future causal cone. -/
lemma closure_futureCausalCone :
    closure (futureCausalCone hE ht : Set E) = closedFutureCone hE ht :=
  subset_antisymm (closure_minimal (futureCausalCone_subset_closedFutureCone hE ht)
    (closedFutureCone hE ht).isClosed)
    ((closure_futureTimelikeCone hE ht).symm.subset.trans
      (closure_mono (futureTimelikeCone_le_futureCausalCone hE ht)))

/-- In finite dimension the pseudo-inner product is a continuous perfect pairing. -/
instance isContPerfPair_toBilinForm [T2Space E] [FiniteDimensional ℝ E] :
    (pseudoInnerSL (𝕜 := ℝ) (E := E)).toBilinForm.IsContPerfPair where
  continuous_uncurry := continuous_pseudoInner
  bijective_left := by
    convert (flatEquiv ℝ E).bijective using 1
    ext v w
    rfl
  bijective_right := by
    convert (flatEquiv ℝ E).bijective using 1
    ext v w
    exact real_pseudoInner_comm v w

/-- **Self-duality of the closed future cone** as proper cones, for Mathlib's topological dual.
The instance `FiniteDimensional ℝ E`, which `hE` implies (`finiteDimensional_of_coindex_eq_one`),
makes the form a continuous perfect pairing. -/
lemma _root_.ProperCone.dual_closedFutureCone [T2Space E] [FiniteDimensional ℝ E] :
    ProperCone.dual (pseudoInnerSL (𝕜 := ℝ) (E := E)).toBilinForm
      (closedFutureCone hE ht : Set E) = closedFutureCone hE ht :=
  ProperCone.toPointedCone_injective (PseudoInnerProductSpace.dual_closedFutureCone hE ht)

end Topology

end PseudoInnerProductSpace
