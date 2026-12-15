/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Cauchy
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.LocalTime

/-!
# Time functions on cone structures

Strict increase along connectors detects loops even if only distinct related points are
tested.

## i. Overview

No differentiability or regularity of the cones enters this equivalence.

* `IsTimeFunction` and `IsTemporalFunction` distinguish order from differential positivity.
* `HasCauchyLevels` tests attained levels on inextendible timelike curves.
  `IsCauchyTimeFunction` requires surjectivity and crossing on inextendible causal curves.
  Causal plainness gives the converse for a surjective time function when each point has
  chronological past and future on a metrizable manifold.
* `IsProperTimeFunction` uses the topology of the image. For interval images this is
  equivalent to compactness of the slabs between attained values.

## ii. Key results

* `IsTimeFunction`
* `IsCauchyTimeFunction.hasCauchyLevels`
* `IsTimeFunction.isCauchyTimeFunction_iff_hasCauchyLevels`
* `IsTimeFunction.forall_isCauchyHypersurface_iff`

## iii. Table of contents

- A. Time functions on cone structures

## iv. References

* `Mathlib.Topology.Maps.Proper.CompactlyGenerated`
-/

/-!
## A. Time functions on cone structures
-/

@[expose] public section

open Set Filter
open scoped Manifold Topology

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {C : ConeStructure I M} {T : M → ℝ} {γ : ℝ → M} {s : Set ℝ} {p q : M}

variable (C) in
/-- A continuous real function strictly increasing on every genuine causal connector. -/
def IsTimeFunction (T : M → ℝ) : Prop :=
  Continuous T ∧ ∀ ⦃p q⦄, C.CausalPrec p q → T p < T q

/-- A time function excludes causal loops. -/
lemma IsTimeFunction.isCausal (h : C.IsTimeFunction T) : C.IsCausal :=
  fun p hp ↦ lt_irrefl (T p) (h.2 hp)

/-- Weak monotonicity on the reflexive causal relation. -/
lemma IsTimeFunction.le (h : C.IsTimeFunction T) (hpq : C.CausalLE p q) : T p ≤ T q := by
  rcases C.causalLE_iff.mp hpq with rfl | hpq
  · exact le_rfl
  · exact (h.2 hpq).le

/-- A time level is acausal, including at a point on a potential loop. -/
lemma IsTimeFunction.isAcausal (h : C.IsTimeFunction T) (r : ℝ) :
    C.IsAcausal (T ⁻¹' {r}) := by
  intro p hp q hq hpq
  exact (h.2 hpq).ne ((mem_singleton_iff.mp hp).trans (mem_singleton_iff.mp hq).symm)

/-- Strict increase on every causal curve, on arbitrary parameter intervals. -/
lemma IsTimeFunction.strictMonoOn (h : C.IsTimeFunction T) (hγ : C.IsCausalCurveOn γ s) :
    StrictMonoOn (T ∘ γ) s :=
  fun _ ha _ hb hab ↦ h.2 (hγ.causalPrec_of_lt ha hb hab)

/-- Testing curves is equivalent to testing connectors. -/
lemma isTimeFunction_iff_strictMonoOn :
    C.IsTimeFunction T ↔ Continuous T ∧
      ∀ γ : ℝ → M, ∀ s, C.IsCausalCurveOn γ s → StrictMonoOn (T ∘ γ) s := by
  refine ⟨fun h ↦ ⟨h.1, fun _ _ ↦ h.strictMonoOn⟩, ?_⟩
  rintro ⟨hc, hm⟩
  refine ⟨hc, ?_⟩
  rintro _ _ ⟨γ, hγ, rfl, rfl⟩
  exact hm γ _ hγ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one

/-- Checking distinct endpoints suffices. A loop splits at a point different from its
base, forcing two contradictory strict inequalities. -/
lemma isTimeFunction_iff_causalLE :
    C.IsTimeFunction T ↔ Continuous T ∧
      ∀ ⦃p q⦄, C.CausalLE p q → p ≠ q → T p < T q := by
  refine ⟨fun h ↦ ⟨h.1, fun _ _ hpq hn ↦ h.2 ((C.causalLE_iff.mp hpq).resolve_left hn)⟩, ?_⟩
  rintro ⟨hc, hm⟩
  refine ⟨hc, fun p q hpq ↦ ?_⟩
  rcases ne_or_eq p q with hn | rfl
  · exact hm hpq.causalLE hn
  obtain ⟨γ, hγ, rfl, he⟩ := hpq
  obtain ⟨t, ht, hn⟩ := hγ.exists_ne zero_lt_one
  have h₁ := hγ.causalLE_of_le (left_mem_Icc.2 zero_le_one) ht ht.1
  have h₂ := hγ.causalLE_of_le ht (right_mem_Icc.2 zero_le_one) ht.2
  rw [he] at h₂
  exact (hm h₁ hn.symm).trans (hm h₂ hn)

/-- Reversing the cones reverses the sign of a clock. -/
lemma IsTimeFunction.neg (h : C.IsTimeFunction T) : C.reverse.IsTimeFunction (-T) :=
  ⟨h.1.neg, fun _ _ hpq ↦ neg_lt_neg (h.2 ((reverse_causalPrec_iff C).mp hpq))⟩

/-- Continuous strictly increasing recalibrations preserve time functions. -/
lemma IsTimeFunction.comp (h : C.IsTimeFunction T) {f : ℝ → ℝ} (hc : Continuous f)
    (hm : StrictMono f) : C.IsTimeFunction (f ∘ T) :=
  ⟨hc.comp h.1, fun _ _ hpq ↦ hm (h.2 hpq)⟩

variable (C) in
/-- A temporal function has positive differential on the blunt cones. -/
def IsTemporalFunction (T : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) 1 T ∧ ∀ x, ∀ v ∈ C.cone x, 0 < mvfderiv I T x v

/-- Positivity of the differential suffices on Lipschitz connectors. -/
lemma IsTemporalFunction.isTimeFunction [IsManifold I 1 M] (h : C.IsTemporalFunction T) :
    C.IsTimeFunction T :=
  ⟨h.1.continuous, fun _ _ hpq ↦
    hpq.lt_of_mvfderiv_pos h.1 (ContinuousLinearMap.id ℝ ℝ) h.2⟩

variable (C) in
/-- Proper time relative to its image with its subspace topology. -/
def IsProperTimeFunction (T : M → ℝ) : Prop :=
  C.IsTimeFunction T ∧ IsProperMap (rangeFactorization T)

/-- A relatively proper time is proper into the real line precisely when its image is
closed. -/
lemma IsProperTimeFunction.isProperMap_iff (h : C.IsProperTimeFunction T) :
    IsProperMap T ↔ IsClosed (range T) :=
  ⟨fun hp ↦ hp.isClosedMap.isClosed_range, fun hc ↦ hc.isProperMap_subtypeVal.comp h.2⟩

/-- Every attained fibre of a relatively proper time is compact. -/
lemma IsProperTimeFunction.isCompact_level (h : C.IsProperTimeFunction T) (x : M) :
    IsCompact (T ⁻¹' {T x}) := by
  have he : T ⁻¹' {T x} = rangeFactorization T ⁻¹' {rangeFactorization T x} := by
    ext y
    simp [Subtype.ext_iff, rangeFactorization]
  rw [he]
  exact h.2.isCompact_preimage isCompact_singleton

/-- Compact slabs between attained values imply properness into the image, even for
disconnected images. -/
lemma IsTimeFunction.isProperTimeFunction (h : C.IsTimeFunction T)
    (hk : ∀ a ∈ range T, ∀ b ∈ range T, IsCompact (T ⁻¹' Icc a b)) :
    C.IsProperTimeFunction T := by
  refine ⟨h, isProperMap_iff_isCompact_preimage.mpr ⟨h.1.rangeFactorization, ?_⟩⟩
  intro K hK
  rcases K.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hn continuous_subtype_val.continuousOn
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hn continuous_subtype_val.continuousOn
  exact (hk a a.prop b b.prop).of_isClosed_subset
    (hK.isClosed.preimage h.1.rangeFactorization) fun _ hx ↦ ⟨hmin hx, hmax hx⟩

/-- With an interval image, every closed slab between attained values is compact. -/
lemma IsProperTimeFunction.isCompact_slab (h : C.IsProperTimeFunction T)
    {a b : ℝ} (hab : Icc a b ⊆ range T) : IsCompact (T ⁻¹' Icc a b) := by
  have hk : IsCompact ((Subtype.val : range T → ℝ) ⁻¹' Icc a b) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.mpr hab]
    exact isCompact_Icc
  exact h.2.isCompact_preimage hk

/-- On a nonempty causal curve, full time range is equivalent to divergence at both
ends of the parameter interval. -/
lemma IsTimeFunction.surjOn_iff_tendsto (h : C.IsTimeFunction T)
    (hγ : C.IsCausalCurveOn γ s) (hs : s.Nonempty) :
    SurjOn (T ∘ γ) s univ ↔ Tendsto (fun t : s ↦ T (γ t)) atBot atBot ∧
      Tendsto (fun t : s ↦ T (γ t)) atTop atTop := by
  let : Nonempty s := hs.to_subtype
  have hm : Monotone (fun u : s ↦ T (γ u)) :=
    fun u v huv ↦ (h.strictMonoOn hγ).monotoneOn u.prop v.prop huv
  rw [hm.tendsto_atBot_atBot_iff, hm.tendsto_atTop_atTop_iff]
  constructor
  · intro hsurj
    constructor <;> intro r
    · obtain ⟨u, hu, he⟩ := hsurj (mem_univ r)
      exact ⟨⟨u, hu⟩, he.le⟩
    · obtain ⟨u, hu, he⟩ := hsurj (mem_univ r)
      exact ⟨⟨u, hu⟩, he.ge⟩
  · rintro ⟨hp, hf⟩ r -
    obtain ⟨u, hu⟩ := hp r
    obtain ⟨v, hv⟩ := hf r
    have hi := ((isPreconnected_iff_ordConnected.mpr hγ.ordConnected).image (T ∘ γ)
      (h.1.comp_continuousOn hγ.continuousOn)).ordConnected
    exact hi.out (mem_image_of_mem _ u.prop) (mem_image_of_mem _ v.prop) ⟨hu, hv⟩

variable [IsManifold I 1 M]

/-- Chronological increase follows from causal increase. -/
lemma IsTimeFunction.lt_of_chronoLT (h : C.IsTimeFunction T) (hpq : C.ChronoLT p q) :
    T p < T q :=
  h.2 hpq.causalPrec

variable (C) in
/-- Cauchy hypersurfaces at all attained values. -/
def HasCauchyLevels (T : M → ℝ) : Prop :=
  ∀ r ∈ range T, C.IsCauchyHypersurface (T ⁻¹' {r})

variable (C) in
/-- A time function onto the real line that covers it on every inextendible causal curve.
Surjectivity excludes bounded clocks even if no such curve exists. -/
def IsCauchyTimeFunction (T : M → ℝ) : Prop :=
  C.IsTimeFunction T ∧ Function.Surjective T ∧
    ∀ γ : ℝ → M, ∀ s, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → SurjOn (T ∘ γ) s univ

omit [IsManifold I 1 M] in
/-- With one inextendible causal curve, the crossing condition forces surjectivity. -/
lemma IsTimeFunction.isCauchyTimeFunction_iff (h : C.IsTimeFunction T)
    (hγ : C.IsCausalCurveOn γ s) (hp : IsPastInextendibleOn γ s)
    (hf : IsFutureInextendibleOn γ s) :
    C.IsCauchyTimeFunction T ↔
      ∀ δ : ℝ → M, ∀ u, C.IsCausalCurveOn δ u → IsPastInextendibleOn δ u →
        IsFutureInextendibleOn δ u → SurjOn (T ∘ δ) u univ := by
  refine ⟨fun ht ↦ ht.2.2, fun hs ↦ ⟨h, fun r ↦ ?_, hs⟩⟩
  obtain ⟨t, -, ht⟩ := hs γ s hγ hp hf (mem_univ r)
  exact ⟨γ t, ht⟩

omit [IsManifold I 1 M] in
/-- Every inextendible causal curve meets each level of a Cauchy time exactly once. -/
lemma IsCauchyTimeFunction.existsUnique (h : C.IsCauchyTimeFunction T)
    (hγ : C.IsCausalCurveOn γ s) (hp : IsPastInextendibleOn γ s)
    (hf : IsFutureInextendibleOn γ s) (r : ℝ) :
    ∃! t, t ∈ s ∧ γ t ∈ T ⁻¹' {r} :=
  (h.1.isAcausal r).existsUnique hγ (h.2.2 γ s hγ hp hf (mem_univ r))

/-- Every real level of a Cauchy time is a Cauchy hypersurface. -/
lemma IsCauchyTimeFunction.isCauchyHypersurface (h : C.IsCauchyTimeFunction T) (r : ℝ) :
    C.IsCauchyHypersurface (T ⁻¹' {r}) :=
  fun _ _ hγ hp hf ↦ h.existsUnique hγ.isCausalCurveOn hp hf r

/-- Restrict the crossing theorem to the levels used in the compactness criterion. -/
lemma IsCauchyTimeFunction.hasCauchyLevels (h : C.IsCauchyTimeFunction T) :
    C.HasCauchyLevels T :=
  fun r _ ↦ h.isCauchyHypersurface r

/-- Causal plainness lets timelike crossing detect causal crossing. -/
lemma IsTimeFunction.isCauchyTimeFunction_iff_hasCauchyLevels
    [TopologicalSpace.MetrizableSpace M]
    (h : C.IsTimeFunction T) (hs : Function.Surjective T)
    (he : ∀ x : M, (C.chronoPast {x}).Nonempty ∧ (C.chronoFuture {x}).Nonempty)
    (hP : C.IsCausallyPlain) : C.IsCauchyTimeFunction T ↔ C.HasCauchyLevels T := by
  refine ⟨fun ht ↦ ht.hasCauchyLevels, fun hl ↦ ⟨h, hs, ?_⟩⟩
  intro γ s hγ hp hf r _
  exact (hl r (hs r)).exists_mem_of_isCausalCurveOn he hP hγ hp hf

/-- All real levels are Cauchy exactly when each inextendible timelike curve covers
the real line in the time coordinate. -/
lemma IsTimeFunction.forall_isCauchyHypersurface_iff (h : C.IsTimeFunction T) :
    (∀ r : ℝ, C.IsCauchyHypersurface (T ⁻¹' {r})) ↔
      ∀ γ : ℝ → M, ∀ s, C.IsTimelikeCurveOn γ s → IsPastInextendibleOn γ s →
        IsFutureInextendibleOn γ s → SurjOn (T ∘ γ) s univ := by
  constructor
  · intro hs γ s hγ hp hf r _
    exact (hs r γ s hγ hp hf).exists
  · intro hs r γ s hγ hp hf
    exact (h.isAcausal r).existsUnique hγ.isCausalCurveOn (hs γ s hγ hp hf (mem_univ r))

end Manifold.ConeStructure
