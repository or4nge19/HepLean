/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CausalPlain
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LorentzianLength

/-!
# Lorentzian length of locally Lipschitz curves and time separation

The integrand of `lorentzianLength` is integrable on locally Lipschitz segments.

## i. Overview

The
calculation uses chart derivatives almost everywhere, so it also works at corners and for
curves with no smooth subarcs. The same integral serves smooth curves and limit curves.

* `IsLocallyLipschitzCurveOn.integrableOn_sqrt_inner_velocity` gives integrability.
* `PseudoRiemannian.TimeOrientation.timeSeparation` takes the supremum over causal curves.
* `TimeOrientation.add_timeSeparation_le` is the reverse triangle inequality.

## ii. Key results

* `lorentzianLength_congr`
* `isCausallyPlain_iff_timeSeparation_pos`
* `exists_chronoLT_lt_timeSeparation`
* `lowerSemicontinuous_timeSeparation`

## iii. Table of contents

- A. Lorentzian length of locally Lipschitz curves and time separation

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, chapter 14.
-/

/-!
## A. Lorentzian length of locally Lipschitz curves and time separation
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral Manifold Manifold.ConeStructure
open scoped Manifold Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {γ δ : ℝ → M} {a b c : ℝ}

namespace PseudoRiemannian

/-- Only the values of a curve on the closed interval enter its length. -/
lemma lorentzianLength_congr (hab : a ≤ b) (h : EqOn γ δ (Icc a b)) :
    lorentzianLength I γ a b = lorentzianLength I δ a b := by
  refine integral_congr_Ioo_of_le hab fun t ht ↦ ?_
  have hn := Icc_mem_nhds ht.1 ht.2
  have he : velocity I γ t = velocity I δ t := by
    rw [← velocityWithin_of_mem_nhds hn, ← velocityWithin_of_mem_nhds hn]
    exact velocityWithin_congr_of_mem (fun u hu ↦ h hu) (Ioo_subset_Icc_self ht)
  exact congrArg (fun v : TangentBundle I M ↦ √(pseudoInner ℝ v.2 v.2)) he

/-- Affine substitution for a curve differentiable almost everywhere. -/
lemma lorentzianLength_comp_mul_add {k d : ℝ} (hk : 0 < k) (hab : a ≤ b)
    (h : ∀ᵐ t ∂volume.restrict (Icc (k * a + d) (k * b + d)), MDifferentiableAt 𝓘(ℝ) I γ t) :
    lorentzianLength I (fun t ↦ γ (k * t + d)) a b =
      lorentzianLength I γ (k * a + d) (k * b + d) := by
  let f := fun t ↦ √(pseudoInner ℝ (velocity I γ t).2 (velocity I γ t).2)
  have he : (∫ t in a..b, k * f (k * t + d)) =
      lorentzianLength I γ (k * a + d) (k * b + d) := by
    rw [intervalIntegral.integral_const_mul, integral_comp_mul_add f hk.ne', smul_eq_mul,
      mul_inv_cancel_left₀ hk.ne']
    rfl
  rw [← he]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  have hs : uIoc a b ⊆ (fun t ↦ k * t + d) ⁻¹' Icc (k * a + d) (k * b + d) := by
    rw [uIoc_of_le hab]
    exact fun t ht ↦ ⟨by dsimp; gcongr; exact ht.1.le, by dsimp; gcongr; exact ht.2⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs
    (ae_restrict_preimage_mul_add hk.ne' d measurableSet_Icc h)] with t ht
  have hd : HasDerivAt (fun u ↦ k * u + d) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).add_const d
  have he' := sqrt_inner_velocity_comp (φ := fun u ↦ k * u + d) (t := t) ht hd.differentiableAt
  rw [hd.deriv, abs_of_pos hk] at he'
  exact he'

end PseudoRiemannian

open PseudoRiemannian

variable [IsManifold I 1 M]

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- At almost every parameter the ordinary chart derivative is the coordinate velocity. -/
lemma IsLocallyLipschitzCurveOn.ae_deriv_extChartAt [FiniteDimensional ℝ E]
    (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) {x : M}
    (hs : MapsTo γ (Icc a b) (chartAt H x).source) :
    ∀ᵐ t ∂volume.restrict (Icc a b), deriv (extChartAt I x ∘ γ) t =
      (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ (γ t)
        (velocity I γ t).2 := by
  filter_upwards [h.ae_mdifferentiableWithinAt ordConnected_Icc,
    ordConnected_Icc.ae_restrict_mem_interior, ae_restrict_mem measurableSet_Icc] with t hd hi ht
  rw [interior_Icc] at hi
  have hn := Icc_mem_nhds hi.1 hi.2
  have hv := (hd.hasDerivWithinAt_extChartAt_of_mem (hi.1.trans hi.2) ht (hs ht)).hasDerivAt hn
  rw [velocityWithin_of_mem_nhds hn] at hv
  exact hv.deriv

variable [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]

/-- On each compact locally Lipschitz segment the speed used in `lorentzianLength` is
integrable, in arbitrary signature. -/
lemma IsLocallyLipschitzCurveOn.integrableOn_sqrt_inner_velocity [FiniteDimensional ℝ E]
    (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) :
    IntegrableOn (fun t ↦ √(pseudoInner ℝ (velocity I γ t).2 (velocity I γ t).2)) (Icc a b) := by
  have : IsManifold I (0 + 1) M := by rw [zero_add]; infer_instance
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have := FiniteDimensional.completeSpace ℝ E
  apply LocallyIntegrableOn.integrableOn_isCompact _ isCompact_Icc
  intro u hu
  obtain ⟨U, hU, K, hm, hl⟩ := h u hu
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hU
  obtain ⟨d, e, hde, hn⟩ :=
    (ordConnected_Icc.inter (ordConnected_Ioo (a := u - r) (b := u + r))).exists_Icc_mem_nhdsWithin
      (t := u) ⟨hu, by constructor <;> linarith⟩
  have hu' : Ioo (u - r) (u + r) ∈ 𝓝 u := Ioo_mem_nhds (by linarith) (by linarith)
  rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hu')] at hn
  refine ⟨Icc d e, hn, ?_⟩
  have hU' : Icc d e ⊆ U := fun t ht ↦ hsub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [(hde ht).2.1, (hde ht).2.2], (hde ht).1⟩
  let z := extChartAt I (γ u) ∘ γ
  let G := metricInChart I (γ u) ∘ z
  have hK : LipschitzOnWith K z (Icc d e) := hl.mono hU'
  have hg : ContinuousOn G (Icc d e) :=
    (contDiffOn_metricInChart (I := I) (n := 0) (γ u)).continuousOn.comp hK.continuousOn
      fun _ ht ↦ (extChartAt I (γ u)).map_source (hm (hU' ht))
  have hs : MapsTo γ (Icc d e) (chartAt H (γ u)).source := by
    rw [← extChartAt_source (I := I)]
    exact hm.mono_left hU'
  have hd := (h.mono (hde.trans inter_subset_left)).ae_deriv_extChartAt hs
  let F := fun p : (E →L[ℝ] E →L[ℝ] ℝ) × E ↦ √(p.1 p.2 p.2)
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨B, hB⟩ := ((isCompact_Icc.image_of_continuousOn hg).prod
    (isCompact_closedBall (0 : E) K)).exists_bound_of_continuousOn hc.continuousOn
  have hi : IntegrableOn (fun t ↦ F (G t, deriv z t)) (Icc d e) := by
    refine (integrableOn_const (C := B) (s := Icc d e) (μ := volume)
      isCompact_Icc.measure_lt_top.ne).mono'
      (hc.comp_aestronglyMeasurable ((hg.aestronglyMeasurable measurableSet_Icc).prodMk
        (measurable_deriv z).aestronglyMeasurable)) ?_
    filter_upwards [ordConnected_Icc.ae_restrict_mem_interior] with t ht
    refine hB _ ⟨mem_image_of_mem G (interior_subset ht), ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_deriv_le_of_lipschitzOn (mem_interior_iff_mem_nhds.1 ht) hK
  refine Integrable.congr hi ?_
  filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with t ht hts
  simp only [F, G, z, Function.comp_apply, ht]
  exact congrArg Real.sqrt (inner_eq_metricInChart (hs hts) (velocity I γ t).2
    (velocity I γ t).2).symm

/-- Additivity for adjacent locally Lipschitz segments, including a corner at the join. -/
lemma IsLocallyLipschitzCurveOn.lorentzianLength_add [FiniteDimensional ℝ E]
    (h : IsLocallyLipschitzCurveOn I γ (Icc a c)) (hab : a ≤ b) (hbc : b ≤ c) :
    lorentzianLength I γ a b + lorentzianLength I γ b c = lorentzianLength I γ a c :=
  integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (h.mono (Icc_subset_Icc_right hbc)).integrableOn_sqrt_inner_velocity)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hbc).2
      (h.mono (Icc_subset_Icc_left hab)).integrableOn_sqrt_inner_velocity)

namespace PseudoRiemannian.TimeOrientation

variable [IsLorentzian I M] (o : TimeOrientation I M) {p q r : M} {l : ℝ≥0∞}

/-- The time separation is the supremum of proper times of future causal curves.
The empty supremum is zero. -/
noncomputable def timeSeparation (p q : M) : ℝ≥0∞ :=
  sSup {l | ∃ γ : ℝ → M, o.coneStructure.IsCausalCurveOn γ (Icc 0 1) ∧
    γ 0 = p ∧ γ 1 = q ∧ ENNReal.ofReal (lorentzianLength I γ 0 1) = l}

omit [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)] in
/-- Strict lower bounds are witnessed by individual causal curves. -/
lemma lt_timeSeparation_iff :
    l < o.timeSeparation p q ↔ ∃ γ : ℝ → M, o.coneStructure.IsCausalCurveOn γ (Icc 0 1) ∧
      γ 0 = p ∧ γ 1 = q ∧ l < ENNReal.ofReal (lorentzianLength I γ 0 1) := by
  rw [timeSeparation, lt_sSup_iff]
  exact ⟨fun ⟨_, ⟨γ, h, ha, hb, he⟩, hl⟩ ↦ ⟨γ, h, ha, hb, he.symm ▸ hl⟩,
    fun ⟨γ, h, ha, hb, hl⟩ ↦ ⟨_, ⟨γ, h, ha, hb, rfl⟩, hl⟩⟩

omit [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)] in
/-- In the absence of a causal curve the time separation vanishes. -/
lemma timeSeparation_eq_zero (h : ¬ o.coneStructure.CausalPrec p q) :
    o.timeSeparation p q = 0 := by
  by_contra! hne
  obtain ⟨γ, hγ, hp, hq, -⟩ := o.lt_timeSeparation_iff.1 (pos_iff_ne_zero.2 hne)
  exact h ⟨γ, hγ, hp, hq⟩

omit [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)] in
/-- Every future causal segment, on any compact interval, bounds separation from below. -/
lemma lorentzianLength_le_timeSeparation (hab : a ≤ b)
    (h : o.coneStructure.IsCausalCurveOn γ (Icc a b)) :
    ENNReal.ofReal (lorentzianLength I γ a b) ≤ o.timeSeparation (γ a) (γ b) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hk := sub_pos.2 hab
  have hc := h.comp_mul_add_of_pos hk a
  rw [preimage_mul_add_Icc hk, sub_self, zero_div, div_self hk.ne'] at hc
  refine le_sSup ⟨_, hc, by simp, by simp, congrArg ENNReal.ofReal ?_⟩
  have hd := h.ae_velocity_mem.mono fun _ ht ↦ ht.1
  simpa only [mul_zero, zero_add, mul_one, sub_add_cancel] using
    lorentzianLength_comp_mul_add (γ := γ) (d := a) hk zero_le_one
      (by simpa only [mul_zero, zero_add, mul_one, sub_add_cancel] using hd)

/-- The nonnegative integral of the a.e. causal speed is exactly the existing
proper time. In particular this recovers the classical formula on every `C¹`
causal segment without any condition on the extension beyond the endpoints. -/
lemma ofReal_lorentzianLength_eq_lintegral (hab : a ≤ b)
    (h : o.coneStructure.IsCausalCurveOn γ (Icc a b)) :
    ENNReal.ofReal (lorentzianLength I γ a b) =
      ∫⁻ t in Icc a b, ENNReal.ofReal √|pseudoInner ℝ
        (velocityWithin I γ (Icc a b) t).2 (velocityWithin I γ (Icc a b) t).2| := by
  have := finiteDimensional_of_isLorentzian (I := I) (γ a)
  rw [lorentzianLength, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal
      h.isLocallyLipschitzCurveOn.integrableOn_sqrt_inner_velocity
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [h.ae_velocity_mem, ordConnected_Icc.ae_restrict_mem_interior]
    with t ht' ht
  obtain ⟨_, -, hc⟩ := o.mem_coneStructure_cone.mp ht'.2
  rw [velocityWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)]
  exact congrArg (fun r : ℝ ↦ ENNReal.ofReal √r) (abs_of_nonneg hc.1.1).symm

/-- **Reverse triangle inequality** for causally ordered triples, including infinite
separations and closed causal curves. -/
lemma add_timeSeparation_le (hpq : o.coneStructure.CausalLE p q)
    (hqr : o.coneStructure.CausalLE q r) :
    o.timeSeparation p q + o.timeSeparation q r ≤ o.timeSeparation p r := by
  have := finiteDimensional_of_isLorentzian (I := I) p
  by_cases h : o.coneStructure.CausalPrec p q
  case neg =>
    rw [o.timeSeparation_eq_zero h, zero_add, (o.coneStructure.causalLE_iff.1 hpq).resolve_right h]
  by_cases g : o.coneStructure.CausalPrec q r
  case neg =>
    rw [o.timeSeparation_eq_zero g, add_zero, (o.coneStructure.causalLE_iff.1 hqr).resolve_right g]
  unfold timeSeparation
  rw [ENNReal.sSup_add (by obtain ⟨γ, hc, h₀, h₁⟩ := h; exact ⟨_, γ, hc, h₀, h₁, rfl⟩)]
  refine iSup₂_le fun _ ⟨γ, hγ, hp, hq, he⟩ ↦ ?_
  rw [ENNReal.add_sSup (by obtain ⟨δ, hc, h₀, h₁⟩ := g; exact ⟨_, δ, hc, h₀, h₁, rfl⟩)]
  refine iSup₂_le fun _ ⟨δ, hδ, hq', hr, he'⟩ ↦ ?_
  let η := fun t : ℝ ↦ δ (1 * t + -1)
  have hc : o.coneStructure.IsCausalCurveOn η (Icc 1 2) := by
    have hc := hδ.comp_mul_add_of_pos one_pos (-1)
    rw [preimage_mul_add_Icc one_pos] at hc
    norm_num only [sub_neg_eq_add, zero_add, one_add_one_eq_two, div_one] at hc
    exact hc
  have ht : γ 1 = η 1 := by simp [η, hq, hq']
  let ζ := (Iic (1 : ℝ)).piecewise γ η
  have hl : EqOn γ ζ (Icc 0 1) := fun _ hx ↦ (piecewise_eq_of_mem _ _ _ hx.2).symm
  have hu : EqOn η ζ (Icc 1 2) := (eqOn_piecewise_Iic ht).mono Icc_subset_Ici_self
  have hz := (hγ.congr hl).union_Icc (hc.congr hu)
  have hb := o.lorentzianLength_le_timeSeparation (by norm_num : (0 : ℝ) ≤ 2) hz
  have heη : lorentzianLength I η 1 2 = lorentzianLength I δ 0 1 := by
    have hd := hδ.ae_velocity_mem.mono fun _ ht ↦ ht.1
    have htwo : (2 : ℝ) + -1 = 1 := by norm_num
    have hlen := lorentzianLength_comp_mul_add (γ := δ) (d := -1) one_pos
      (by norm_num : (1 : ℝ) ≤ 2) (by rw [one_mul, one_mul, add_neg_cancel, htwo]; exact hd)
    rw [one_mul, one_mul, add_neg_cancel, htwo] at hlen
    exact hlen
  rw [← hz.isLocallyLipschitzCurveOn.lorentzianLength_add zero_le_one one_le_two,
    ← lorentzianLength_congr zero_le_one hl, ← lorentzianLength_congr one_le_two hu, heη,
    ENNReal.ofReal_add (lorentzianLength_nonneg _ zero_le_one)
      (lorentzianLength_nonneg _ zero_le_one), he, he',
    ← hl (left_mem_Icc.2 zero_le_one), ← hu (right_mem_Icc.2 one_le_two), hp,
    (by norm_num [η, hr] : η 2 = r)] at hb
  exact hb

/-- Every subarc of a maximizing causal curve maximizes, without any causality
condition on the ambient spacetime. This includes null subarcs. -/
lemma lorentzianLength_eq_timeSeparation_of_subset {s t : ℝ}
    (hγ : o.coneStructure.IsCausalCurveOn γ (Icc a b))
    (hmax : ENNReal.ofReal (lorentzianLength I γ a b) = o.timeSeparation (γ a) (γ b))
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    ENNReal.ofReal (lorentzianLength I γ s t) = o.timeSeparation (γ s) (γ t) := by
  have := finiteDimensional_of_isLorentzian (I := I) (γ a)
  have hat := has.trans hst
  have hsb := hst.trans htb
  have hab := hat.trans htb
  have h₁ := hγ.mono (Icc_subset_Icc_right hsb) ordConnected_Icc
  have h₂ := hγ.mono (Icc_subset_Icc has htb) ordConnected_Icc
  have h₃ := hγ.mono (Icc_subset_Icc_left hat) ordConnected_Icc
  refine le_antisymm (o.lorentzianLength_le_timeSeparation hst h₂) ?_
  have hle := (add_le_add (o.lorentzianLength_le_timeSeparation has h₁)
    ((add_le_add le_rfl (o.lorentzianLength_le_timeSeparation htb h₃)).trans
      (o.add_timeSeparation_le (h₂.causalLE_of_le (left_mem_Icc.mpr hst)
        (right_mem_Icc.mpr hst) hst)
        (h₃.causalLE_of_le (left_mem_Icc.mpr htb) (right_mem_Icc.mpr htb) htb)))).trans
          (o.add_timeSeparation_le (h₁.causalLE_of_le (left_mem_Icc.mpr has)
            (right_mem_Icc.mpr has) has)
            (hγ.causalLE_of_le ⟨has, hsb⟩ (right_mem_Icc.mpr hab) hsb))
  have hsb' := (hγ.mono (Icc_subset_Icc_left has) ordConnected_Icc).isLocallyLipschitzCurveOn
  rw [← hmax, ← hγ.isLocallyLipschitzCurveOn.lorentzianLength_add has hsb,
    ENNReal.ofReal_add (lorentzianLength_nonneg _ has) (lorentzianLength_nonneg _ hsb),
    ← hsb'.lorentzianLength_add hst htb,
    ENNReal.ofReal_add (lorentzianLength_nonneg _ hst) (lorentzianLength_nonneg _ htb),
    ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top,
    ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top] at hle
  exact hle

/-- A timelike curve has strictly positive proper time even across its breakpoints. -/
lemma lorentzianLength_pos (hab : a < b)
    (h : o.coneStructure.IsTimelikeCurveOn γ (Icc a b)) : 0 < lorentzianLength I γ a b := by
  have := finiteDimensional_of_isLorentzian (I := I) (γ a)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2
    h.isCausalCurveOn.isLocallyLipschitzCurveOn.integrableOn_sqrt_inner_velocity
  refine (lorentzianLength_nonneg γ hab.le).lt_of_ne fun he ↦ ?_
  have hz := (integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hi).1 he.symm
  have hv := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    h.isCausalCurveOn_timelike.ae_velocity_mem
  have hn : (volume.restrict (Ioc a b)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  let : NeZero (volume.restrict (Ioc a b)) := ⟨hn⟩
  obtain ⟨t, ⟨-, ht⟩, heq⟩ := (hv.and hz).exists
  have ht' := (Set.ext_iff.1 (o.timelike_coneStructure (γ t)) _).1 ht
  exact (Real.sqrt_pos.2 (o.isTimelike_of_mem_timecone ht')).ne' heq

/-- A timelike subdirection at one interior parameter gives chronological endpoints
by pushing up the causal pieces on either side. -/
lemma chronoLT_of_lorentzianLength_pos (hP : o.coneStructure.IsCausallyPlain)
    (hab : a ≤ b) (h : o.coneStructure.IsCausalCurveOn γ (Icc a b))
    (hl : 0 < lorentzianLength I γ a b) : o.coneStructure.ChronoLT (γ a) (γ b) := by
  by_contra hn
  apply hl.ne'
  refine intervalIntegral.integral_zero_ae ?_
  rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
  refine ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self ?_
  filter_upwards [h.ae_velocity_mem, ordConnected_Icc.ae_restrict_mem_interior]
    with t ⟨hd, hv⟩ ht
  rw [interior_Icc] at ht
  by_cases hp : 0 < pseudoInner ℝ (velocity I γ t).2 (velocity I γ t).2
  · obtain ⟨v, hvt, hc⟩ := (o.mem_coneStructure_cone).1 hv
    have htim : (velocity I γ t).2 ∈ o.timecone (γ t) := by
      rw [o.timecone_eq_of_mem hvt]
      exact ⟨hp, hc.2⟩
    have he := o.coneStructure.eventually_chronoLT_of_sub_velocityWithin_mem
      (c := fun _ ↦ γ t) (s := univ) mdifferentiableWithinAt_const
      hd.mdifferentiableWithinAt rfl (by
        dsimp only
        rw [velocityWithin_const, velocityWithin_univ]
        exact (congrArg (fun w : E ↦ w ∈ o.coneStructure.timelike.cone (γ t))
          (sub_zero ((velocity I γ t).2 : E))).mpr (o.timecone_subset_timelike _ htim))
    rw [univ_inter] at he
    obtain ⟨u, htu, hu⟩ := (he.and (Ioc_mem_nhdsGT ht.2)).exists
    have ha := h.causalLE_of_le (left_mem_Icc.2 hab) (Ioo_subset_Icc_self ht) ht.1.le
    have hb := h.causalLE_of_le ⟨ht.1.le.trans hu.1.le, hu.2⟩ (right_mem_Icc.2 hab) hu.2
    exact (hn ((ha.trans_chronoLT hP htu).trans_causalLE hP hb)).elim
  exact Real.sqrt_eq_zero_of_nonpos (not_lt.1 hp)

/-- Timelike related points have positive time separation for every continuous metric. -/
lemma timeSeparation_pos_of_chronoLT (h : o.coneStructure.ChronoLT p q) :
    0 < o.timeSeparation p q := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  exact (ENNReal.ofReal_pos.2 (o.lorentzianLength_pos zero_lt_one hγ)).trans_le
    (o.lorentzianLength_le_timeSeparation zero_le_one hγ.isCausalCurveOn)

/-- **Chronological characterization of positive separation** under push-up. -/
lemma timeSeparation_pos_iff (hP : o.coneStructure.IsCausallyPlain) :
    0 < o.timeSeparation p q ↔ o.coneStructure.ChronoLT p q := by
  refine ⟨fun h ↦ ?_, o.timeSeparation_pos_of_chronoLT⟩
  obtain ⟨γ, hγ, rfl, rfl, hl⟩ := o.lt_timeSeparation_iff.1 h
  exact o.chronoLT_of_lorentzianLength_pos hP zero_le_one hγ (ENNReal.ofReal_pos.1 hl)

/-- Without boundary, the chronological characterization for all pairs is equivalent to
causal plainness. The converse follows from the reverse triangle inequality. -/
lemma isCausallyPlain_iff_timeSeparation_pos [BoundarylessManifold I M] :
    o.coneStructure.IsCausallyPlain ↔
      ∀ p q, 0 < o.timeSeparation p q ↔ o.coneStructure.ChronoLT p q := by
  refine ⟨fun h _ _ ↦ o.timeSeparation_pos_iff h, fun h ↦ ?_⟩
  have ht := o.isContinuous_coneStructure.nonempty_timelike
  refine o.coneStructure.isCausallyPlain_of_trans
    (fun x ↦ o.coneStructure.mem_closure_chronoFuture_self
      BoundarylessManifold.isInteriorPoint (ht x))
    (fun x ↦ o.coneStructure.mem_closure_chronoPast_self
      BoundarylessManifold.isInteriorPoint (ht x)) ?_ ?_
  · intro p q r hp hq
    exact (h p r).1 (((h p q).2 hp).trans_le
      (le_self_add.trans (o.add_timeSeparation_le hp.causalLE hq)))
  · intro p q r hp hq
    exact (h p r).1 (((h q r).2 hq).trans_le
      (le_add_self.trans (o.add_timeSeparation_le hp hq.causalLE)))

/-- Strict lower bounds persist after moving both endpoints strictly inside the
chronological interval. This also applies when the separation is infinite. -/
lemma exists_chronoLT_lt_timeSeparation (hP : o.coneStructure.IsCausallyPlain)
    (hl : l < o.timeSeparation p q) :
    ∃ x y, o.coneStructure.ChronoLT p x ∧ o.coneStructure.ChronoLT y q ∧
      l < o.timeSeparation x y := by
  have := finiteDimensional_of_isLorentzian (I := I) p
  obtain ⟨γ, hg, rfl, rfl, hh⟩ := o.lt_timeSeparation_iff.1 hl
  have hn := hh.trans_le le_top
  have hL : l.toReal < lorentzianLength I γ 0 1 := by
    have ht := (ENNReal.toReal_lt_toReal hn.ne ENNReal.ofReal_ne_top).2 hh
    rwa [ENNReal.toReal_ofReal (lorentzianLength_nonneg _ zero_le_one)] at ht
  let L := lorentzianLength I γ 0
  have hc : ContinuousOn L (Icc 0 1) := by
    have hi := hg.isLocallyLipschitzCurveOn.integrableOn_sqrt_inner_velocity
    rw [← uIcc_of_le zero_le_one] at hi ⊢
    exact continuousOn_primitive_interval hi
  let d := (L 1 - l.toReal) / 3
  have hd : 0 < d := div_pos (sub_pos.2 hL) (by norm_num)
  have he : L 1 = 3 * d + l.toReal := by unfold d; ring
  have hn' := ENNReal.toReal_nonneg (a := l)
  have hz : L 0 = 0 := lorentzianLength_self _ _
  obtain ⟨s, hs, hLs⟩ := intermediate_value_Icc zero_le_one hc
    (mem_Icc.mpr ⟨hz.trans_le hd.le, (by linarith : d ≤ L 1)⟩)
  obtain ⟨t, ht, hLt⟩ := intermediate_value_Icc hs.2 (hc.mono (Icc_subset_Icc_left hs.1))
    (mem_Icc.mpr ⟨by linarith, (by linarith : L 1 - d ≤ L 1)⟩)
  have h0t := hs.1.trans ht.1
  have hst : L s + lorentzianLength I γ s t = L t :=
    (hg.isLocallyLipschitzCurveOn.mono (Icc_subset_Icc_right ht.2)).lorentzianLength_add
      hs.1 ht.1
  have ht1 : L t + lorentzianLength I γ t 1 = L 1 :=
    hg.isLocallyLipschitzCurveOn.lorentzianLength_add h0t ht.2
  refine ⟨γ s, γ t, o.chronoLT_of_lorentzianLength_pos hP hs.1
    (hg.mono (Icc_subset_Icc_right hs.2) ordConnected_Icc) (hd.trans_eq hLs.symm),
    o.chronoLT_of_lorentzianLength_pos hP ht.2
      (hg.mono (Icc_subset_Icc_left h0t) ordConnected_Icc) (by linarith),
    lt_of_lt_of_le ?_ (o.lorentzianLength_le_timeSeparation ht.1
      (hg.mono (Icc_subset_Icc hs.1 ht.2) ordConnected_Icc))⟩
  exact (ENNReal.ofReal_toReal hn.ne).symm.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))

/-- **Joint lower semicontinuity** in a causally plain spacetime. -/
lemma lowerSemicontinuous_timeSeparation (hP : o.coneStructure.IsCausallyPlain) :
    LowerSemicontinuous (fun z : M × M ↦ o.timeSeparation z.1 z.2) := by
  rintro ⟨p, q⟩ l hl
  obtain ⟨x, y, hx, hy, hxy⟩ := o.exists_chronoLT_lt_timeSeparation hP hl
  have ha := (o.coneStructure.isOpen_chronoPast {x}).mem_nhds
    (o.coneStructure.mem_chronoPast_singleton.2 hx)
  have hb := (o.coneStructure.isOpen_chronoFuture {y}).mem_nhds
    (o.coneStructure.mem_chronoFuture_singleton.2 hy)
  filter_upwards [prod_mem_nhds ha hb] with z hz
  have hp := (o.coneStructure.mem_chronoPast_singleton.1 hz.1).causalLE
  have hq := (o.coneStructure.mem_chronoFuture_singleton.1 hz.2).causalLE
  obtain ⟨γ, hc, h₀, h₁, -⟩ := o.lt_timeSeparation_iff.1 hxy
  have hc' : o.coneStructure.CausalLE x y := CausalPrec.causalLE ⟨γ, hc, h₀, h₁⟩
  exact hxy.trans_le ((le_add_self.trans (o.add_timeSeparation_le hp hc')).trans
    (le_self_add.trans (o.add_timeSeparation_le (hp.trans hc') hq)))

end PseudoRiemannian.TimeOrientation
