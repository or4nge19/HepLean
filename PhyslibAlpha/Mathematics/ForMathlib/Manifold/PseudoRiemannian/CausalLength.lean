/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CausalDisplacement
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TimeSeparation

/-!
# Proper time in convex normal neighbourhoods

The radial geodesic maximizes proper time among all causal competitors in a convex
open set.

## i. Overview

Move the centre to the past before integrating the radial derivative.
This avoids differentiating the square root on the null cone and works for curves
with only almost everywhere velocities.

## ii. Key results

* `IsGeodesicOn.lorentzianLength_eq`
* `IsConvexOpen.lorentzianLength_le_sqrt_radialQuadric`
* `IsConvexOpen.exists_isGeodesicOn_maximizing`
* `IsPseudoLeviCivitaConnection.eventually_exists_isGeodesicOn_timeSeparation`

## iii. Table of contents

- A. Proper time in convex normal neighbourhoods

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CausalDisplacement`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TimeSeparation`
-/

/-!
## A. Proper time in convex normal neighbourhoods
-/

public section

open Bundle Set Filter MeasureTheory Manifold intervalIntegral
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {γ : ℝ → M} {a b : ℝ}

namespace CovariantDerivative

section ConstantSpeed

variable [IsManifold I 2 M] [FiniteDimensional ℝ E]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- Proper time of an affinely parametrized geodesic from its initial velocity. -/
lemma IsGeodesicOn.lorentzianLength_eq (hg : cov.IsGeodesicOn γ (Icc a b))
    (hm : cov.IsPseudoMetricCompatible) (hab : a ≤ b) :
    lorentzianLength I γ a b = (b - a) * √(pseudoInner ℝ
      (velocityWithin I γ (Icc a b) a).2 (velocityWithin I γ (Icc a b) a).2) := by
  rw [lorentzianLength, ← smul_eq_mul, ← intervalIntegral.integral_const]
  refine integral_congr_Ioo_of_le hab fun t ht ↦ ?_
  have hv := velocityWithin_of_mem_nhds (I := I) (γ := γ) (Icc_mem_nhds ht.1 ht.2)
  rw [← hv]
  exact congrArg Real.sqrt (hg.pseudoInner_velocityWithin_eq hm hg.isParallelOn_velocityWithin
    ordConnected_Icc (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self ht))

end ConstantSpeed

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] [IsLorentzian I M]
  {p q : M} {U : Set (TangentSpace I p)} {V : Set M}
  {o : TimeOrientation I M}

local notation "C" => TimeOrientation.coneStructure o

/-- On the radial timelike future, the increase of the proper time radius
dominates the proper time of a locally Lipschitz causal curve. -/
lemma IsNormalDomain.lorentzianLength_le_sub (hU : cov.IsNormalDomain p U)
    (hcov : cov.IsPseudoLeviCivitaConnection) (hγ : (C).IsCausalCurveOn γ (Icc a b))
    (hab : a ≤ b) (hγU : MapsTo γ (Icc a b) (cov.expAt p '' U))
    (ha : cov.logAt p U (γ a) ∈ o.timecone p) :
    lorentzianLength I γ a b ≤
      √(cov.radialQuadric p U (γ b)) - √(cov.radialQuadric p U (γ a)) := by
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := IsManifold.of_le (n := 3) (by norm_num)
  have : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) := ‹ContMDiffCovariantDerivative cov 1›
  have : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 1) zero_le
  let Q := cov.radialQuadric p U
  let f := Real.sqrt ∘ Q
  have hL := (hU.logAt_mem_timecone_of_isCausalCurveOn hcov hγ hγU ha).1
  have hpos (t) (ht : t ∈ Icc a b) : 0 < Q (γ t) := o.isTimelike_of_mem_timecone (hL t ht)
  have hQ (t) (ht : t ∈ Icc a b) : ContMDiffAt I 𝓘(ℝ) 1 Q (γ t) :=
    (hU.contMDiffOn_radialQuadric (n := 1) le_rfl).contMDiffAt
      (hU.isOpen_image.mem_nhds (hγU ht))
  have hloc : LocallyLipschitzOn (Icc a b) (f ∘ γ) := by
    intro t ht
    have hf : ContMDiffAt I 𝓘(ℝ) 1 f (γ t) :=
      (Real.contDiffAt_sqrt (n := 1) (hpos t ht).ne').contMDiffAt.comp _ (hQ t ht)
    obtain ⟨N, hN, A, hA⟩ := hf.exists_dist_le le_rfl (mem_extChartAt_source (γ t))
    obtain ⟨W, hW, K, -, hlip⟩ := hγ.isLocallyLipschitzCurveOn t ht
    refine ⟨A * K, W ∩ γ ⁻¹' N, inter_mem hW ((hγ.continuousOn _ ht).preimage_mem_nhdsWithin hN),
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
    refine (hA _ hu.2 _ hv.2).trans ?_
    rw [NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip.dist_le_mul u hu.1 v hv.1) A.coe_nonneg
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact isCompact_Icc
  rw [← uIcc_of_le hab] at hK
  have hac := hK.absolutelyContinuousOnInterval
  refine le_trans ?_ hac.integral_deriv_eq_sub.le
  refine integral_mono_ae_restrict hab
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      hγ.isLocallyLipschitzCurveOn.integrableOn_sqrt_inner_velocity)
    hac.intervalIntegrable_deriv ?_
  filter_upwards [hγ.ae_velocity_mem, ae_restrict_mem measurableSet_Icc] with t ⟨hd, hv⟩ ht
  have hder := (hasDerivAt_comp_velocity ((hQ t ht).mdifferentiableAt one_ne_zero)
    hd).sqrt (hpos t ht).ne'
  have hr := hU.radialField_mem_timecone hcov.isPseudoMetricCompatible (hγU ht) (hL t ht)
  have he := gradient_eq_iff.mp (hU.gradient_radialQuadric hcov (hγU ht)) (velocity I γ t).2
  replace he := (real_pseudoInner_smul_left (2 : ℝ) (cov.radialField p U (γ t))
    (velocity I γ t).2).symm.trans he
  have hn := hU.pseudoInner_gradient_radialQuadric hcov (hγU ht)
  rw [hU.gradient_radialQuadric hcov (hγU ht), real_pseudoInner_smul_left,
    pseudoInner_smul_right] at hn
  have hnorm : pseudoInner ℝ (cov.radialField p U (γ t)) (cov.radialField p U (γ t)) =
      Q (γ t) := by unfold Q; linarith
  have htim := o.isTimelike_of_mem_timecone hr
  have hcs := ((o.mem_coneStructure_cone_iff hr).mp hv).sqrt_mul_sqrt_le_inner
    (coindex_eq_one _) htim htim.isFutureTimelike_self.isFutureCausal
  rw [hnorm] at hcs
  replace hcs := hcs.trans_eq (real_pseudoInner_comm (cov.radialField p U (γ t))
    (velocity I γ t).2)
  have hd' : HasDerivAt (f ∘ γ) _ t := hder
  rw [hd'.deriv]
  apply (le_div_iff₀ (mul_pos zero_lt_two (Real.sqrt_pos.2 (hpos t ht)))).2
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hcs zero_le_two).trans_eq he

/-- The proper time of a causal curve in a convex open set is bounded above by
the Lorentzian norm of the displacement of its endpoints, also for null displacement. -/
lemma IsConvexOpen.lorentzianLength_le_sqrt_radialQuadric (hV : cov.IsConvexOpen V)
    (hcov : cov.IsPseudoLeviCivitaConnection) (hγ : (C).IsCausalCurveOn γ (Icc a b))
    (hab : a ≤ b) (hγV : MapsTo γ (Icc a b) V) :
    lorentzianLength I γ a b ≤ √(cov.radialQuadric (γ a) (cov.normalDomain (γ a) V) (γ b)) := by
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := IsManifold.of_le (n := 3) (by norm_num)
  have : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) := ‹ContMDiffCovariantDerivative cov 1›
  have ha := hγV (left_mem_Icc.mpr hab)
  have hb := hγV (right_mem_Icc.mpr hab)
  have hU := hV.isNormalDomain_normalDomain ha
  obtain ⟨v, hv⟩ := (-o).nonempty_timecone (γ a)
  let z : E := v
  let c : ℝ → M := fun r ↦ cov.expAt (γ a) (r • z)
  have hz : Tendsto (fun r : ℝ ↦ r • z) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous fun r : ℝ ↦ r • z := by fun_prop
    exact (hh.tendsto' 0 0 (zero_smul ℝ z)).mono_left nhdsWithin_le_nhds
  have hc : Tendsto c (𝓝[>] 0) (𝓝 (γ a)) := by
    have h := (hU.mdifferentiableAt hU.zero_mem).continuousAt.tendsto.comp hz
    rw [expAt_eq_exp, exp_zero] at h
    exact h
  have hd := ((hV.contMDiffOn_displacement (n := 1) le_rfl).continuousOn.continuousAt
    ((hV.isOpen.prod hV.isOpen).mem_nhds (x := (γ a, γ b)) ⟨ha, hb⟩)).tendsto.comp
      (hc.prodMk_nhds (tendsto_const_nhds (x := γ b)))
  refine ge_of_tendsto
    (continuous_pseudoInner_self_tangentBundle.sqrt.continuousAt.tendsto.comp hd) ?_
  filter_upwards [hz.eventually (hU.isOpen.mem_nhds hU.zero_mem), self_mem_nhdsWithin,
    hc.eventually (hV.isOpen.mem_nhds ha)] with r hr hr0 hrc
  have hp : cov.logAt (γ a) (cov.normalDomain (γ a) V) (c r) ∈ (-o).timecone (γ a) := by
    rw [hU.logAt_expAt hr, (-o).timecone_eq_of_mem hv]
    exact ((-o).isTimelike_of_mem_timecone hv).isFutureTimelike_self.smul hr0
  have hp' : cov.logAt (c r) (cov.normalDomain (c r) V) (γ a) ∈ o.timecone (c r) := by
    have ht := hU.radialField_mem_timecone hcov.isPseudoMetricCompatible
      (hV.mem_image_normalDomain ha hrc) hp
    exact (congrArg (fun w : TangentBundle I M ↦ w.2 ∈ o.timecone w.proj)
      (hV.displacement_swap ha hrc)).mpr ht
  have hm : MapsTo γ (Icc a b) (cov.expAt (c r) '' cov.normalDomain (c r) V) :=
    by rw [hV.image_normalDomain hrc]; exact hγV
  exact ((hV.isNormalDomain_normalDomain hrc).lorentzianLength_le_sub hcov hγ hab hm hp').trans
    (sub_le_self _ (Real.sqrt_nonneg _))

/-- The radial geodesic is a future causal maximizer among competitors in the same
convex open set. Its proper time is the square root of the radial quadric. -/
lemma IsConvexOpen.exists_isGeodesicOn_maximizing (hV : cov.IsConvexOpen V)
    (hcov : cov.IsPseudoLeviCivitaConnection) (hγ : (C).IsCausalCurveOn γ (Icc a b))
    (hab : a < b) (hγV : MapsTo γ (Icc a b) V) :
    ∃ δ : ℝ → M, cov.IsGeodesicOn δ (Icc 0 1) ∧ (C).IsCausalCurveOn δ (Icc 0 1) ∧
      MapsTo δ (Icc 0 1) V ∧ δ 0 = γ a ∧ δ 1 = γ b ∧
      lorentzianLength I δ 0 1 = √(cov.radialQuadric (γ a) (cov.normalDomain (γ a) V) (γ b)) ∧
      lorentzianLength I γ a b ≤ lorentzianLength I δ 0 1 := by
  have : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  have hp := hγV (left_mem_Icc.mpr hab.le)
  have hq := hγV (right_mem_Icc.mpr hab.le)
  obtain ⟨hg, h0, h1, hm, hv, -⟩ :=
    (hV.isNormalDomain_normalDomain hp).isGeodesicOn_radial_and_unique
      (hV.mem_image_normalDomain hp hq)
  rw [hV.image_normalDomain hp] at hm
  have hc := hV.displacement_mem_of_isCausalCurveOn hcov hγ hab hγV
  refine ⟨_, hg, hg.isCausalCurveOn hcov.isPseudoMetricCompatible ordConnected_Icc
    (left_mem_Icc.mpr zero_le_one) ?_, hm, h0, h1, ?_⟩
  · exact (congrArg (fun w : TangentBundle I M ↦ w.2 ∈ (C).cone w.proj) hv).mpr hc
  · rw [hg.lorentzianLength_eq hcov.isPseudoMetricCompatible zero_le_one, sub_zero, one_mul]
    have he := congrArg (fun w : TangentBundle I M ↦ √(pseudoInner ℝ w.2 w.2)) hv
    exact ⟨he, (hV.lorentzianLength_le_sqrt_radialQuadric hcov hγ hab.le hγV).trans_eq he.symm⟩

/-- Near any interior point of strong causality, every pair joined by a nontrivial
causal curve admits a causal geodesic realizing the full spacetime separation.
All such geodesic witnesses can be chosen in a prescribed neighbourhood. -/
lemma IsPseudoLeviCivitaConnection.eventually_exists_isGeodesicOn_timeSeparation
    (hcov : cov.IsPseudoLeviCivitaConnection) (hp : I.IsInteriorPoint p)
    (hs : (C).IsStronglyCausalAt p) (hV : V ∈ 𝓝 p) :
    ∀ᶠ z in 𝓝 (p, p), (C).CausalPrec z.1 z.2 →
      ∃ δ : ℝ → M, cov.IsGeodesicOn δ (Icc 0 1) ∧ (C).IsCausalCurveOn δ (Icc 0 1) ∧
        MapsTo δ (Icc 0 1) V ∧ δ 0 = z.1 ∧ δ 1 = z.2 ∧
        ENNReal.ofReal (lorentzianLength I δ 0 1) = o.timeSeparation z.1 z.2 := by
  obtain ⟨W, hWV, hpW, hw⟩ := cov.exists_isConvexOpen_subset hp hV
  obtain ⟨N, hN, -, hn⟩ := hs W (hw.isOpen.mem_nhds hpW)
  filter_upwards [prod_mem_nhds hN hN] with z hz
  rintro ⟨γ, hγ, h0, h1⟩
  have hm := hn γ hγ (h0.symm ▸ hz.1) (h1.symm ▸ hz.2)
  obtain ⟨δ, hg, hc, hδ, h₀, h₁, he, -⟩ :=
    hw.exists_isGeodesicOn_maximizing hcov hγ zero_lt_one hm
  have ha := h₀.trans h0
  have hb := h₁.trans h1
  refine ⟨δ, hg, hc, hδ.mono_right hWV, ha, hb, le_antisymm ?_ ?_⟩
  · have h := o.lorentzianLength_le_timeSeparation zero_le_one hc
    rwa [ha, hb] at h
  · by_contra! h
    obtain ⟨η, hη, ha', hb', hlt⟩ := o.lt_timeSeparation_iff.mp h
    have hm' := hn η hη (ha'.symm ▸ hz.1) (hb'.symm ▸ hz.2)
    have hle := hw.lorentzianLength_le_sqrt_radialQuadric hcov hη zero_le_one hm'
    rw [ha', hb'] at hle
    rw [he, h0, h1] at hlt
    exact hlt.not_ge (ENNReal.ofReal_le_ofReal hle)

end CovariantDerivative
