/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.CausalCompactness
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Riemannian.ArcLength

/-!
# Steep functions and Cauchy hypersurfaces

The auxiliary metric is the Riemannian bundle on the tangent spaces.

## i. Overview

Its induced distance
may be infinite between components. The curve parameter is arbitrary.

## ii. Key results

* `IsCausalCurveOn.mul_length_le` integrates a differential bound along a Lipschitz curve.
* `IsSteep.tendsto_atTop` and `IsSteep.tendsto_atBot` use the infinite variation of a
  half-curve without an endpoint in a complete space.
* `IsSteep.isCauchyHypersurface` holds for every real level. The stronger
  `IsSteep.existsUnique` tests all inextendible causal curves.

## iii. Table of contents

- A. Steep functions and Cauchy hypersurfaces

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.CausalCompactness`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.Riemannian.ArcLength`
-/

/-!
## A. Steep functions and Cauchy hypersurfaces
-/

@[expose] public section

open Set Filter MeasureTheory Manifold Bundle
open scoped Topology Manifold NNReal ENNReal

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Fibre

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {C : ConeStructure I M} {T : M → ℝ}

variable (C) in
/-- Steepness for the auxiliary Riemannian metric. The inequality already implies
strict positivity on the blunt cone. -/
def IsSteep (T : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) 1 T ∧ ∀ x, ∀ v ∈ C.cone x, ‖v‖ ≤ mvfderiv I T x v

/-- A steep function is temporal. -/
lemma IsSteep.isTemporalFunction (h : C.IsSteep T) : C.IsTemporalFunction T := by
  refine ⟨h.1, fun x v hv ↦ lt_of_lt_of_le (norm_pos_iff.mpr ?_) (h.2 x v hv)⟩
  rintro rfl
  exact C.blunt x hv

/-- Squaring loses no information once the positive time orientation is fixed. -/
lemma IsTemporalFunction.isSteep_iff (h : C.IsTemporalFunction T) :
    C.IsSteep T ↔ ∀ x, ∀ v ∈ C.cone x, inner ℝ v v ≤ (mvfderiv I T x v) ^ 2 := by
  constructor
  · intro hs x v hv
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hs.2 x v hv) 2
  · intro hs
    refine ⟨h.1, fun x v hv ↦ ?_⟩
    rw [norm_eq_sqrt_real_inner, Real.sqrt_le_left (h.2 x v hv).le]
    exact hs x v hv

end Fibre

variable {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {C : ConeStructure I M} {T : M → ℝ} {a b : ℝ} {γ : ℝ → M} {s : Set ℝ}

/-- Intrinsic variation of a causal curve is its integrated speed on every
parameter interval. Causality supplies a.e. differentiability in any dimension. -/
lemma IsCausalCurveOn.eVariationOn_eq_lintegral_eNorm_velocity
    (hγ : C.IsCausalCurveOn γ s) :
    eVariationOn γ s = ∫⁻ t in s, ‖(velocity I γ t).2‖ₑ := by
  have hl := isLocallyLipschitzCurveOn_iff_locallyLipschitzOn_edist.mp
    hγ.isLocallyLipschitzCurveOn
  have hv := hγ.ae_velocity_mem.mono fun _ ht ↦ ht.1.tendsto_edist_div
  simpa only [ofReal_norm] using
    hl.eVariationOn_eq_lintegral_of_tendsto_edist_div hγ.ordConnected hv

/-- Integrate a lower bound along a causal curve. Only the cones over its image enter. -/
lemma IsCausalCurveOn.mul_length_le (hγ : C.IsCausalCurveOn γ (Icc a b))
    (hab : a ≤ b) (hT : ContMDiff I 𝓘(ℝ) 1 T) {c : ℝ}
    (hc : ∀ t ∈ Icc a b, ∀ v ∈ C.cone (γ t), c * ‖v‖ ≤ mvfderiv I T (γ t) v) :
    c * (eVariationOn γ (Icc a b)).toReal ≤ T (γ b) - T (γ a) := by
  have hl := hγ.isLocallyLipschitzCurveOn
  have hlT : LocallyLipschitzOn (Icc a b) (T ∘ γ) :=
    hl.locallyLipschitzOn_comp fun x ↦ (hT x).exists_dist_le le_rfl (mem_extChartAt_source x)
  obtain ⟨K, hK⟩ := hlT.exists_lipschitzOnWith_of_compact isCompact_Icc
  rw [← uIcc_of_le hab] at hK
  have hac := hK.absolutelyContinuousOnInterval
  have he := hac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc] at he
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith
  have hv := hγ.ae_velocity_mem.mono fun _ ht ↦ ht.1.tendsto_edist_div
  rw [hL.toReal_eVariationOn_eq_integral_of_tendsto_edist_div hv, ← integral_const_mul]
  refine le_trans ?_ he.le
  refine integral_mono_ae ((hL.integrableOn_of_tendsto_edist_div hv).integrable.const_mul c)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      hac.intervalIntegrable_deriv).integrable ?_
  filter_upwards [hγ.ae_velocity_mem, ae_restrict_mem measurableSet_Icc] with t ⟨hd, hv⟩ ht
  have hdT : HasDerivAt (T ∘ γ) (mvfderiv I T (γ t) (velocity I γ t).2) t :=
    hasDerivAt_comp_velocity ((hT _).mdifferentiableAt one_ne_zero) hd
  rw [hdT.deriv]
  exact hc t ht _ hv

/-- The intrinsic length of any compact causal subarc is bounded by the time gained. -/
lemma IsSteep.eVariationOn_le (h : C.IsSteep T) (hγ : C.IsCausalCurveOn γ s)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) :
    eVariationOn γ (Icc a b) ≤ ENNReal.ofReal (T (γ b) - T (γ a)) := by
  have hseg := hγ.mono (hγ.ordConnected.out ha hb) ordConnected_Icc
  have he := hseg.mul_length_le hab h.1 (c := 1) fun _ _ v hv ↦ by
    rw [one_mul]
    exact h.2 _ v hv
  rw [one_mul] at he
  exact (ENNReal.ofReal_toReal hseg.isLocallyLipschitzCurveOn.boundedVariationOn).symm.le.trans
    (ENNReal.ofReal_le_ofReal he)

/-- Global distance control along the ambient causal relation. -/
lemma IsSteep.edist_le (h : C.IsSteep T) {p q : M} (hpq : C.CausalLE p q) :
    edist p q ≤ ENNReal.ofReal (T q - T p) := by
  rcases C.causalLE_iff.mp hpq with rfl | ⟨γ, hγ, rfl, rfl⟩
  · simp
  have h₀ := left_mem_Icc.mpr (zero_le_one' ℝ)
  have h₁ := right_mem_Icc.mpr (zero_le_one' ℝ)
  exact (eVariationOn.edist_le γ h₀ h₁).trans (h.eVariationOn_le hγ h₀ h₁ zero_le_one)

/-- A time slab bounds the total variation on any interval, open or unbounded. -/
lemma IsSteep.eVariationOn_le_of_mapsTo (h : C.IsSteep T) (hγ : C.IsCausalCurveOn γ s)
    (hslab : MapsTo (T ∘ γ) s (Icc a b)) :
    eVariationOn γ s ≤ ENNReal.ofReal (b - a) := by
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun q hq ↦ ?_
  rw [inter_eq_right.mpr (hγ.ordConnected.out hq.1 hq.2.1)]
  exact (h.eVariationOn_le hγ hq.1 hq.2.1 hq.2.2).trans
    (ENNReal.ofReal_le_ofReal (sub_le_sub (hslab hq.2.1).2 (hslab hq.1).1))

variable [CompleteSpace M]

/-- With no future endpoint the time tends to positive infinity, even on a finite
parameter interval. -/
lemma IsSteep.tendsto_atTop (h : C.IsSteep T) (hγ : C.IsCausalCurveOn γ s)
    (hf : IsFutureInextendibleOn γ s) : Tendsto (fun t : s ↦ T (γ t)) atTop atTop := by
  have hm := (h.isTemporalFunction.isTimeFunction.strictMonoOn hγ).monotoneOn
  refine tendsto_atTop_atTop_of_monotone (fun u v huv ↦ hm u.prop v.prop huv) fun r ↦ ?_
  by_contra! hlt
  obtain ⟨t, ht⟩ := hf.nonempty ⟨γ 0, mem_univ _⟩
  have hslab : MapsTo (T ∘ γ) (s ∩ Ici t) (Icc (T (γ t)) r) :=
    fun u hu ↦ ⟨hm ht hu.1 hu.2, (hlt ⟨u, hu.1⟩).le⟩
  exact (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.eVariationOn_le_of_mapsTo
    (hγ.mono inter_subset_left (hγ.ordConnected.inter ordConnected_Ici)) hslab))
    (hf.eVariationOn_inter_Ici_eq_top ht)

/-- With no past endpoint the time tends to negative infinity. -/
lemma IsSteep.tendsto_atBot (h : C.IsSteep T) (hγ : C.IsCausalCurveOn γ s)
    (hp : IsPastInextendibleOn γ s) : Tendsto (fun t : s ↦ T (γ t)) atBot atBot := by
  have hm := (h.isTemporalFunction.isTimeFunction.strictMonoOn hγ).monotoneOn
  refine tendsto_atBot_atBot_of_monotone (fun u v huv ↦ hm u.prop v.prop huv) fun r ↦ ?_
  by_contra! hlt
  obtain ⟨t, ht⟩ := hp.nonempty ⟨γ 0, mem_univ _⟩
  have hslab : MapsTo (T ∘ γ) (s ∩ Iic t) (Icc r (T (γ t))) :=
    fun u hu ↦ ⟨(hlt ⟨u, hu.1⟩).le, hm hu.1 ht hu.2⟩
  exact (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.eVariationOn_le_of_mapsTo
    (hγ.mono inter_subset_left (hγ.ordConnected.inter ordConnected_Iic)) hslab))
    (hp.eVariationOn_inter_Iic_eq_top ht)

/-- A complete auxiliary metric gives the strict causal crossing criterion. -/
lemma IsSteep.existsUnique (h : C.IsSteep T) (hγ : C.IsCausalCurveOn γ s)
    (hp : IsPastInextendibleOn γ s) (hf : IsFutureInextendibleOn γ s) (r : ℝ) :
    ∃! t, t ∈ s ∧ γ t ∈ T ⁻¹' {r} := by
  have ht := h.isTemporalFunction.isTimeFunction
  have hs := hf.nonempty ⟨γ 0, mem_univ _⟩
  have hsurj := (ht.surjOn_iff_tendsto hγ hs).mpr ⟨h.tendsto_atBot hγ hp, h.tendsto_atTop hγ hf⟩
  exact (ht.isAcausal r).existsUnique hγ (hsurj (mem_univ r))

/-- Every level of a function steep for a complete metric is a Cauchy hypersurface. -/
lemma IsSteep.isCauchyHypersurface (h : C.IsSteep T) (r : ℝ) :
    C.IsCauchyHypersurface (T ⁻¹' {r}) :=
  fun _ _ hγ hp hf ↦ h.existsUnique hγ.isCausalCurveOn hp hf r

/-- One inextendible causal curve suffices for actual surjectivity. -/
lemma IsSteep.isCauchyTimeFunction (h : C.IsSteep T) (hγ : C.IsCausalCurveOn γ s)
    (hp : IsPastInextendibleOn γ s) (hf : IsFutureInextendibleOn γ s) :
    C.IsCauchyTimeFunction T := by
  apply (h.isTemporalFunction.isTimeFunction.isCauchyTimeFunction_iff hγ hp hf).mpr
  exact fun _ _ hδ hp' hf' r _ ↦ (h.existsUnique hδ hp' hf' r).exists

/-- In a nonempty boundaryless proper cone structure, complete steep time is onto and
Cauchy. The timelike curves used here are provided by the cone structure itself. -/
lemma IsSteep.isCauchyTimeFunction_of_isProper [Nonempty M] [BoundarylessManifold I M]
    (h : C.IsSteep T) (hc : C.IsProper) : C.IsCauchyTimeFunction T := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨γ, -, hγ, hp, hf⟩ := C.exists_isTimelikeCurveOn_univ
    (fun y ↦ ⟨closure_nonempty_iff.mp ⟨y, hc.mem_closure_chronoPast y⟩,
      closure_nonempty_iff.mp ⟨y, hc.mem_closure_chronoFuture y⟩⟩) x
  exact h.isCauchyTimeFunction hγ.isCausalCurveOn hp hf

variable [FiniteDimensional ℝ E]

/-- Steepness for a complete metric gives compact emeralds even when there are
no timelike directions. -/
lemma IsSteep.isGloballyHyperbolic (h : C.IsSteep T) (hc : C.IsClosedConeBundle) :
    C.IsGloballyHyperbolic :=
  hc.isGloballyHyperbolic_of_tendsto_atTop h.1.continuous
    (fun _ _ hpq ↦ h.isTemporalFunction.isTimeFunction.le hpq)
    (fun _ hγ hi ↦ h.tendsto_atTop hγ hi)

/-- A time bound confines the entire causal future of a compact set below that
level to a compact set, for any steep function and complete auxiliary metric. -/
lemma IsSteep.isCompact_causalFuture_inter (h : C.IsSteep T) (hc : C.IsClosedConeBundle)
    {K : Set M} (hK : IsCompact K) (r : ℝ) :
    IsCompact (C.causalFuture K ∩ T ⁻¹' Iic r) :=
  ((hc.tendsto_atTop_iff_isCompact_causalFuture_inter h.1.continuous
    (fun _ _ hpq ↦ h.isTemporalFunction.isTimeFunction.le hpq)).mp
      (fun _ hγ hi ↦ h.tendsto_atTop hγ hi)).2 K hK r

end Manifold.ConeStructure
