/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Ladder
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LengthLimit

/-!
# Maximizing causal curves in globally hyperbolic spacetimes

The compact emerald of the two converging sequences of endpoints contains every
approximating path.

## i. Overview

For distinct limiting endpoints the limit curve theorem and
upper semicontinuity preserve a lower bound for proper time. At coincident endpoints
strong causality keeps every sufficiently late path in a single chart.

* `exists_isCausalPath_timeSeparation` realizes the supremum for causally related
  distinct points, even when the supremum is zero.
* `exists_isCausalCurveOn_timeSeparation` includes the diagonal by allowing singleton
  parameter intervals.
* `timeSeparation_lt_top` and `upperSemicontinuous_timeSeparation` use a continuous
  Lorentzian metric. Joint continuity follows with causal plainness.

## ii. Key results

* `tendsto_lorentzianLength_zero`
* `timeSeparation_lt_top`
* `upperSemicontinuous_timeSeparation`
* `continuous_timeSeparation`

## iii. Table of contents

- A. Maximizing causal curves in globally hyperbolic spacetimes

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, chapter 14.
-/

/-!
## A. Maximizing causal curves in globally hyperbolic spacetimes
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral Manifold Manifold.ConeStructure
open scoped Manifold Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {γ δ : ℝ → M} {a b c : ℝ}

namespace PseudoRiemannian.TimeOrientation

variable [IsManifold I 1 M] [IsLorentzian I M]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  (o : TimeOrientation I M) {p q : M}

/-- Lengths of causal paths tend to zero when both endpoints converge to the
same strongly causal point. -/
lemma tendsto_lorentzianLength_zero {ι : Type*} {L : Filter ι}
    (hp : o.coneStructure.IsStronglyCausalAt p) {c : ι → C(unitInterval, M)}
    (hc : ∀ i, o.coneStructure.IsCausalPath (c i))
    (h₀ : Tendsto (fun i ↦ c i 0) L (𝓝 p)) (h₁ : Tendsto (fun i ↦ c i 1) L (𝓝 p)) :
    Tendsto (fun i ↦ lorentzianLength I (IccExtend zero_le_one (c i)) 0 1) L (𝓝 0) := by
  obtain ⟨l, hl⟩ := o.exists_sqrt_inner_lt p
  obtain ⟨U, ho, hm, -, hU⟩ := o.exists_open_lorentzianLength_le hl
  obtain ⟨V, hV, -, h⟩ := hp U (ho.mem_nhds hm)
  have he := (l.continuous.continuousAt.comp (continuousAt_extChartAt (I := I) p)).tendsto
  have hb := (he.comp h₁).sub (he.comp h₀)
  rw [sub_self] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ ↦ lorentzianLength_nonneg _ zero_le_one) ?_
  filter_upwards [h₀ hV, h₁ hV] with i hi hj
  have e₀ : IccExtend zero_le_one (c i) 0 = c i 0 := IccExtend_val _ _ 0
  have e₁ : IccExtend zero_le_one (c i) 1 = c i 1 := IccExtend_val _ _ 1
  have hle := hU _ _ _ zero_le_one (hc i)
    (h _ (hc i) (e₀.symm ▸ hi) (e₁.symm ▸ hj))
  rw [e₀, e₁] at hle
  exact hle

variable [T2Space M]

/-- A limit of lower bounds on proper times is attained or exceeded by a causal
path between the distinct limiting endpoints. -/
lemma exists_isCausalPath_le_of_tendsto
    (hG : o.coneStructure.IsGloballyHyperbolic) {c : ℕ → C(unitInterval, M)}
    (hc : ∀ n, o.coneStructure.IsCausalPath (c n))
    (hp : Tendsto (fun n ↦ c n 0) atTop (𝓝 p)) (hq : Tendsto (fun n ↦ c n 1) atTop (𝓝 q))
    (hne : p ≠ q) {u : ℕ → ℝ≥0∞} {r : ℝ≥0∞} (hu : Tendsto u atTop (𝓝 r))
    (hle : ∀ n, u n ≤ ENNReal.ofReal (lorentzianLength I (IccExtend zero_le_one (c n)) 0 1)) :
    ∃ Γ : C(unitInterval, M), o.coneStructure.IsCausalPath Γ ∧ Γ 0 = p ∧ Γ 1 = q ∧
      r ≤ ENNReal.ofReal (lorentzianLength I (IccExtend zero_le_one Γ) 0 1) := by
  have := finiteDimensional_of_isLorentzian (I := I) p
  have hK := hG.isCompact_causalFuture_inter_causalPast hp.isCompact_insert_range
    hq.isCompact_insert_range
  obtain ⟨φ, σ, Γ, hφ, hσ, hΓ, h₀, h₁, ht⟩ := o.coneStructure.exists_tendsto_isCausalPath
    o.isClosedConeBundle_coneStructure hK (hG.isStronglyCausalOn.mono (subset_univ _))
    hc (by
      intro n t
      have ha := (hc n).causalLE_of_le (left_mem_Icc.2 zero_le_one) t.2 t.2.1
      have hb := (hc n).causalLE_of_le t.2 (right_mem_Icc.2 zero_le_one) t.2.2
      have e₀ : IccExtend zero_le_one (c n) 0 = c n 0 := IccExtend_val _ _ 0
      have e₁ : IccExtend zero_le_one (c n) 1 = c n 1 := IccExtend_val _ _ 1
      rw [e₀, IccExtend_val] at ha
      rw [e₁, IccExtend_val] at hb
      exact ⟨⟨_, mem_insert_of_mem _ (mem_range_self n), ha⟩,
        ⟨_, mem_insert_of_mem _ (mem_range_self n), hb⟩⟩) hp hq hne
  refine ⟨Γ, hΓ, h₀, h₁, ?_⟩
  let d := lorentzianLength I (IccExtend zero_le_one Γ) 0 1
  refine ge_of_tendsto (ENNReal.continuous_ofReal.continuousWithinAt
    (s := Ioi d) (x := d)) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  refine le_of_tendsto (hu.comp hφ.tendsto_atTop) ?_
  have hlt := o.eventually_lorentzianLength_lt_of_tendsto (fun i ↦ hc (φ i))
    (fun i ↦ ⟨(hσ i).1.monotone, (hσ i).2⟩) hΓ ht (r := b) hb
  exact hlt.mono fun i hi ↦ (hle _).trans (ENNReal.ofReal_le_ofReal hi.le)

/-- **Attainment of time separation** on nondegenerate causal paths. The maximizing
sequence and limit path may both be null. -/
lemma exists_isCausalPath_timeSeparation (hG : o.coneStructure.IsGloballyHyperbolic)
    (hpq : o.coneStructure.CausalPrec p q) :
    ∃ Γ : C(unitInterval, M), o.coneStructure.IsCausalPath Γ ∧ Γ 0 = p ∧ Γ 1 = q ∧
      ENNReal.ofReal (lorentzianLength I (IccExtend zero_le_one Γ) 0 1) =
        o.timeSeparation p q := by
  have hne : p ≠ q := by rintro rfl; exact hG.isCausal _ hpq
  let S := {l | ∃ γ : ℝ → M, o.coneStructure.IsCausalCurveOn γ (Icc 0 1) ∧
    γ 0 = p ∧ γ 1 = q ∧ ENNReal.ofReal (lorentzianLength I γ 0 1) = l}
  have hs : S.Nonempty := by
    obtain ⟨γ, hg, ha, hb⟩ := hpq
    exact ⟨_, γ, hg, ha, hb, rfl⟩
  obtain ⟨u, -, hu, hm⟩ := exists_seq_tendsto_sSup hs (OrderTop.bddAbove S)
  have hc : ∀ n, ∃ c : C(unitInterval, M), o.coneStructure.IsCausalPath c ∧
      c 0 = p ∧ c 1 = q ∧ u n = ENNReal.ofReal
        (lorentzianLength I (IccExtend zero_le_one c) 0 1) := by
    intro n
    obtain ⟨γ, hg, ha, hb, he⟩ := hm n
    let c : C(unitInterval, M) :=
      ⟨(Icc 0 1).domRestrict γ, continuousOn_iff_continuous_domRestrict.1 hg.continuousOn⟩
    have heq : EqOn γ (IccExtend zero_le_one c) (Icc 0 1) :=
      fun _ ht ↦ (IccExtend_of_mem _ c ht).symm
    exact ⟨c, hg.congr heq, ha, hb, he.symm.trans
      (congrArg ENNReal.ofReal (lorentzianLength_congr zero_le_one heq))⟩
  choose c hc h₀ h₁ he using hc
  obtain ⟨Γ, hΓ, ha, hb, hle⟩ := o.exists_isCausalPath_le_of_tendsto hG hc
    (tendsto_const_nhds.congr fun n ↦ (h₀ n).symm)
    (tendsto_const_nhds.congr fun n ↦ (h₁ n).symm) hne hu (fun n ↦ (he n).le)
  refine ⟨Γ, hΓ, ha, hb, le_antisymm ?_ hle⟩
  exact le_sSup ⟨_, hΓ, (IccExtend_val _ Γ 0).trans ha,
    (IccExtend_val _ Γ 1).trans hb, rfl⟩

/-- Attainment for the reflexive causal order. A singleton interval realizes the
diagonal, since a future causal path on the unit interval cannot be constant. -/
lemma exists_isCausalCurveOn_timeSeparation (hG : o.coneStructure.IsGloballyHyperbolic)
    (hpq : o.coneStructure.CausalLE p q) :
    ∃ (γ : ℝ → M) (b : ℝ), 0 ≤ b ∧ o.coneStructure.IsCausalCurveOn γ (Icc 0 b) ∧
      γ 0 = p ∧ γ b = q ∧ ENNReal.ofReal (lorentzianLength I γ 0 b) = o.timeSeparation p q := by
  rcases o.coneStructure.causalLE_iff.1 hpq with rfl | h
  · refine ⟨fun _ ↦ p, 0, le_rfl, ⟨ordConnected_Icc, ?_, ?_⟩, rfl, rfl, ?_⟩
    · intro t _
      exact ⟨univ, univ_mem, 0, fun _ _ ↦ mem_extChartAt_source p,
        LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩
    · simp
    · simp [o.timeSeparation_eq_zero (hG.isCausal p)]
  obtain ⟨Γ, hΓ, h₀, h₁, he⟩ := o.exists_isCausalPath_timeSeparation hG h
  exact ⟨_, 1, zero_le_one, hΓ, (IccExtend_val _ Γ 0).trans h₀,
    (IccExtend_val _ Γ 1).trans h₁, he⟩

/-- Global hyperbolicity makes time separation finite, without a push-up hypothesis. -/
lemma timeSeparation_lt_top (hG : o.coneStructure.IsGloballyHyperbolic) (p q : M) :
    o.timeSeparation p q < ∞ := by
  by_cases h : o.coneStructure.CausalPrec p q
  · obtain ⟨_, -, -, -, he⟩ := o.exists_isCausalPath_timeSeparation hG h
    exact he ▸ ENNReal.ofReal_lt_top
  rw [o.timeSeparation_eq_zero h]
  exact ENNReal.zero_lt_top

/-- **Joint upper semicontinuity of time separation** for a continuous metric on a
globally hyperbolic spacetime. -/
lemma upperSemicontinuous_timeSeparation (hG : o.coneStructure.IsGloballyHyperbolic) :
    UpperSemicontinuous (fun z : M × M ↦ o.timeSeparation z.1 z.2) := by
  have := I.firstCountableTopology M
  refine upperSemicontinuous_iff_isClosed_preimage.2 fun r ↦
    isClosed_of_closure_subset fun ⟨p, q⟩ hpq ↦ ?_
  rcases (bot_le : (0 : ℝ≥0∞) ≤ r).eq_or_lt with he | hr
  · subst r; exact (bot_le : (0 : ℝ≥0∞) ≤ o.timeSeparation p q)
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.1 hpq
  have hc : ∀ n, ∃ c : C(unitInterval, M), o.coneStructure.IsCausalPath c ∧
      c 0 = (u n).1 ∧ c 1 = (u n).2 ∧
      r ≤ ENNReal.ofReal (lorentzianLength I (IccExtend zero_le_one c) 0 1) := by
    intro n
    have hn : r ≤ o.timeSeparation (u n).1 (u n).2 := hu n
    have h : o.coneStructure.CausalPrec (u n).1 (u n).2 := by
      by_contra h
      exact hr.not_ge (hn.trans_eq (o.timeSeparation_eq_zero h))
    obtain ⟨c, hc, ha, hb, he⟩ := o.exists_isCausalPath_timeSeparation hG h
    exact ⟨c, hc, ha, hb, hn.trans_eq he.symm⟩
  choose c hc h₀ h₁ hlen using hc
  have hp : Tendsto (fun n ↦ c n 0) atTop (𝓝 p) :=
    ((continuous_fst.tendsto _).comp ht).congr fun n ↦ (h₀ n).symm
  have hq : Tendsto (fun n ↦ c n 1) atTop (𝓝 q) :=
    ((continuous_snd.tendsto _).comp ht).congr fun n ↦ (h₁ n).symm
  rcases eq_or_ne p q with rfl | hne
  · have hz := o.tendsto_lorentzianLength_zero (hG.isStronglyCausalOn p (mem_univ p)) hc hp hq
    have hle := ge_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz)
      (Eventually.of_forall hlen)
    exact (hr.not_ge (hle.trans_eq ENNReal.ofReal_zero)).elim
  obtain ⟨Γ, hΓ, ha, hb, hle⟩ := o.exists_isCausalPath_le_of_tendsto hG hc hp hq hne
    tendsto_const_nhds hlen
  exact hle.trans (le_sSup ⟨_, hΓ, (IccExtend_val _ Γ 0).trans ha,
    (IccExtend_val _ Γ 1).trans hb, rfl⟩ : _ ≤ o.timeSeparation p q)

/-- **Continuity of time separation** for globally hyperbolic, causally plain cones.
For boundaryless locally Lipschitz metrics plainness follows from
`isCausallyPlain_coneStructure_of_locallyLipschitz`. -/
lemma continuous_timeSeparation (hG : o.coneStructure.IsGloballyHyperbolic)
    (hP : o.coneStructure.IsCausallyPlain) :
    Continuous (fun z : M × M ↦ o.timeSeparation z.1 z.2) :=
  continuous_iff_continuousAt.2 fun z ↦ tendsto_order.2
    ⟨o.lowerSemicontinuous_timeSeparation hP z, o.upperSemicontinuous_timeSeparation hG z⟩

end PseudoRiemannian.TimeOrientation
