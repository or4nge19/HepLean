/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Connected.HausdorffMeasure
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-!
# Metric derivatives and variation

For a Lipschitz curve in an extended metric space, any almost everywhere metric
derivative is the derivative of accumulated variation almost everywhere.

## i. Overview

In particular
its integral is the length of the curve. There is no measurability assumption on
the given speed. The proof uses distance from the left endpoint of each subinterval
for one inequality and variation itself for the other.

## ii. Key results

* `LocallyLipschitzOn.exists_lipschitzOnWith_of_isCompact_isPreconnected`
* `integrableOn_of_tendsto_edist_div`
* `toReal_eVariationOn_eq_integral_of_tendsto_edist_div`
* `LocallyLipschitzOn.eVariationOn_eq_lintegral_of_tendsto_edist_div`

## iii. Table of contents

- A. Metric derivatives and variation

## iv. References

* `Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun`
* `Mathlib.Topology.Connected.HausdorffMeasure`
* `Mathlib.Topology.EMetricSpace.VariationOnFromTo`
-/

/-!
## A. Metric derivatives and variation
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

variable {X : Type*} [EMetricSpace X] {f : ℝ → X} {K : ℝ≥0}
  {a b t : ℝ} {s : Set ℝ}

/-- Compactness gives a single Lipschitz constant even with infinite distances in the
target, since a preconnected image lies in a single finite-distance component. -/
lemma LocallyLipschitzOn.exists_lipschitzOnWith_of_isCompact_isPreconnected
    (h : LocallyLipschitzOn s f) (hc : IsCompact s) (hs : IsPreconnected s) :
    ∃ K, LipschitzOnWith K f s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, lipschitzOnWith_empty _ _⟩
  have him := hs.image f h.continuousOn
  let : MetricSpace (f '' s) := EMetricSpace.toMetricSpace
    (fun y z : f '' s ↦ him.edist_ne_top y.2 z.2)
  let g : ℝ → f '' s := fun t ↦ if ht : t ∈ s then ⟨f t, mem_image_of_mem _ ht⟩
    else ⟨f x, mem_image_of_mem _ hx⟩
  have he : ∀ t ∈ s, (g t).val = f t := fun t ht ↦ by simp [g, ht]
  have hg : LocallyLipschitzOn s g := by
    intro t ht
    obtain ⟨L, U, hU, hL⟩ := h ht
    refine ⟨L, U ∩ s, inter_mem hU self_mem_nhdsWithin, fun u hu v hv ↦ ?_⟩
    have := hL hu.1 hv.1
    rw [← he u hu.2, ← he v hv.2] at this
    exact this
  obtain ⟨L, hL⟩ := hg.exists_lipschitzOnWith_of_compact hc
  refine ⟨L, fun u hu v hv ↦ ?_⟩
  rw [← he u hu, ← he v hv]
  exact hL hu hv

/-- Variation increments on an interval, with no global bound on its length. -/
lemma LocallyBoundedVariationOn.eVariationOn_eq_ofReal_sub
    (hf : LocallyBoundedVariationOn f s) (hs : s.OrdConnected) (ht : t ∈ s)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) :
    eVariationOn f (Icc a b) =
      ENNReal.ofReal (variationOnFromTo f s t b - variationOnFromTo f s t a) := by
  have hfin := hf a b ha hb
  rw [inter_eq_right.2 (hs.out ha hb)] at hfin
  rw [variationOnFromTo.sub_right hf ht hb ha, variationOnFromTo.eq_of_le _ _ hab,
    inter_eq_right.2 (hs.out ha hb), ENNReal.ofReal_toReal hfin]

/-- Accumulated variation has the same Lipschitz bound as the original curve. -/
lemma LipschitzOnWith.variationOnFromTo (hf : LipschitzOnWith K f s)
    (hs : s.OrdConnected) (ht : t ∈ s) :
    LipschitzOnWith K (_root_.variationOnFromTo f s t) s := by
  have hl := hf.locallyBoundedVariationOn
  intro u hu v hv
  wlog huv : u ≤ v generalizing u v
  · rw [edist_comm, edist_comm u]
    exact this hv hu (le_of_not_ge huv)
  rw [edist_dist, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (variationOnFromTo.monotoneOn hl ht hu hv huv)),
    ← hl.eVariationOn_eq_ofReal_sub hs ht hu hv huv, edist_dist u, Real.dist_eq,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv), ← eVariationOn_id_Icc]
  exact hf.comp_eVariationOn_le (g := id) (hs.out hu hv)

namespace LipschitzOnWith

variable {γ : ℝ → X} {v : ℝ → ℝ}
  (h : LipschitzOnWith K γ (Icc a b))
  (hv : ∀ᵐ t ∂volume.restrict (Icc a b),
    Tendsto (fun u ↦ (edist (γ u) (γ t)).toReal / |u - t|) (𝓝[≠] t) (𝓝 (v t)))

include h hv

/-- Scalar 1-Lipschitz observations have absolute derivative bounded by the metric speed. -/
lemma abs_deriv_comp_le_of_tendsto_edist_div (hab : a ≤ b)
    {g : X → ℝ} (hg : LipschitzOnWith 1 g (γ '' Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), |deriv (g ∘ γ) t| ≤ v t := by
  have hac : AbsolutelyContinuousOnInterval (g ∘ γ) a b := by
    rw [← uIcc_of_le hab] at h hg
    exact (hg.comp h (mapsTo_image _ _)).absolutelyContinuousOnInterval
  have hd := hac.ae_differentiableAt
  rw [uIcc_of_le hab] at hd
  have hi : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hv, hi, ae_restrict_of_ae hd] with t ht hti hdt
  have hn := Icc_mem_nhds hti.1 hti.2
  have hm := Ioo_subset_Icc_self hti
  have hs := (hasDerivAt_iff_tendsto_slope.1 (hdt hm).hasDerivAt).norm
  rw [Real.norm_eq_abs] at hs
  refine le_of_tendsto_of_tendsto hs ht ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with u hu
  have he := hg (mem_image_of_mem γ hu) (mem_image_of_mem γ hm)
  rw [ENNReal.coe_one, one_mul] at he
  have hfin := (isPreconnected_Icc.image γ h.continuousOn).edist_ne_top
    (mem_image_of_mem γ hu) (mem_image_of_mem γ hm)
  rw [slope_def_field, Real.norm_eq_abs, abs_div, ← Real.dist_eq, dist_edist]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin he) (abs_nonneg _)

/-- The integral of metric speed bounds endpoint distance. -/
lemma edist_le_lintegral_of_tendsto_edist_div (hab : a ≤ b) :
    edist (γ a) (γ b) ≤ ∫⁻ t in Icc a b, ENNReal.ofReal (v t) := by
  let g : X → ℝ := fun x ↦ (edist (γ a) x).toReal
  have him := isPreconnected_Icc.image γ h.continuousOn
  have ha := mem_image_of_mem γ (left_mem_Icc.2 hab)
  have hg : LipschitzOnWith 1 g (γ '' Icc a b) := lipschitzOnWith_toReal_edist him ha
  have hac : AbsolutelyContinuousOnInterval (g ∘ γ) a b := by
    rw [← uIcc_of_le hab] at h hg
    exact (hg.comp h (mapsTo_image _ _)).absolutelyContinuousOnInterval
  have he : edist (γ a) (γ b) = ‖(g ∘ γ) b - (g ∘ γ) a‖ₑ := by
    simp [g, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_toReal (him.edist_ne_top ha (mem_image_of_mem γ (right_mem_Icc.2 hab)))]
  rw [he, ← hac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    restrict_Ioc_eq_restrict_Icc]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [h.abs_deriv_comp_le_of_tendsto_edist_div hv hab hg] with t ht
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal ht

/-- The derivative of accumulated variation dominates metric speed. -/
lemma le_deriv_variationOnFromTo_of_tendsto_edist_div (hab : a ≤ b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), v t ≤ deriv (_root_.variationOnFromTo γ (Icc a b) a) t := by
  let V := _root_.variationOnFromTo γ (Icc a b) a
  have ha := left_mem_Icc.2 hab
  have hL : LipschitzOnWith K V (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact h.variationOnFromTo ordConnected_Icc ha
  have hd := hL.absolutelyContinuousOnInterval.ae_differentiableAt
  rw [uIcc_of_le hab] at hd
  have hi : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hv, hi, ae_restrict_of_ae hd] with t hm hti hdt
  have hn := Icc_mem_nhds hti.1 hti.2
  have ht' := Ioo_subset_Icc_self hti
  have hs := hasDerivAt_iff_tendsto_slope.1 (hdt ht').hasDerivAt
  refine le_of_tendsto_of_tendsto (hm.mono_left (nhdsGT_le_nhdsNE t))
    (hs.mono_left (nhdsGT_le_nhdsNE t)) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with u hu hu'
  have htu : t < u := hu
  have hvar : eVariationOn γ (Icc t u) = ENNReal.ofReal (V u - V t) :=
    h.locallyBoundedVariationOn.eVariationOn_eq_ofReal_sub ordConnected_Icc ha ht' hu' htu.le
  have hle := eVariationOn.edist_le γ (right_mem_Icc.2 htu.le) (left_mem_Icc.2 htu.le)
  rw [hvar] at hle
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (sub_nonneg.2 (variationOnFromTo.monotoneOn
    h.locallyBoundedVariationOn ha ht' hu' htu.le))] at hreal
  rw [slope_def_field, abs_of_pos (sub_pos.2 htu)]
  exact div_le_div_of_nonneg_right hreal (sub_nonneg.2 htu.le)

omit hv in
/-- Integrating the derivative of accumulated variation recovers variation. -/
lemma lintegral_deriv_variationOnFromTo (hab : a ≤ b) :
    ∫⁻ t in Icc a b, ENNReal.ofReal (deriv (_root_.variationOnFromTo γ (Icc a b) a) t) =
      eVariationOn γ (Icc a b) := by
  have hL := h.variationOnFromTo ordConnected_Icc (left_mem_Icc.2 hab)
  have hac : AbsolutelyContinuousOnInterval (_root_.variationOnFromTo γ (Icc a b) a) a b := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    rwa [uIcc_of_le hab]
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hac.intervalIntegrable_deriv
  have hn : 0 ≤ᵐ[volume.restrict (Icc a b)] deriv (_root_.variationOnFromTo γ (Icc a b) a) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hm := variationOnFromTo.monotoneOn h.locallyBoundedVariationOn (left_mem_Icc.2 hab)
    rw [Pi.zero_apply, ← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hm.derivWithin_nonneg
  have he := hac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc] at he
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, he,
    ← h.locallyBoundedVariationOn.eVariationOn_eq_ofReal_sub ordConnected_Icc
      (left_mem_Icc.2 hab) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab]

/-- **Length from the metric derivative** on a compact interval. -/
lemma eVariationOn_eq_lintegral_of_tendsto_edist_div :
    eVariationOn γ (Icc a b) = ∫⁻ t in Icc a b, ENNReal.ofReal (v t) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨n, u, hu, hs⟩ ↦ ?_
    have hsum : ∀ k : ℕ, ∑ i ∈ Finset.range k, edist (γ (u (i + 1))) (γ (u i)) ≤
        ∫⁻ t in Icc a (u k), ENNReal.ofReal (v t) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hle := hu (Nat.le_succ k)
        have hsub := Icc_subset_Icc (hs k).1 (hs (k + 1)).2
        have hseg := (h.mono hsub).edist_le_lintegral_of_tendsto_edist_div
          (ae_restrict_of_ae_restrict_of_subset hsub hv) hle
        rw [Finset.sum_range_succ, ← Icc_union_Ioc_eq_Icc (hs k).1 hle,
          lintegral_union measurableSet_Ioc, restrict_Ioc_eq_restrict_Icc,
          edist_comm (γ (u (k + 1)))]
        · exact add_le_add ih hseg
        · exact disjoint_iff_forall_ne.mpr fun _ hx _ hy ↦ (hx.2.trans_lt hy.1).ne
    exact (hsum n).trans (lintegral_mono_set (Icc_subset_Icc_right (hs n).2))
  rcases le_or_gt a b with hab | hba
  · rw [← h.lintegral_deriv_variationOnFromTo hab]
    exact lintegral_mono_ae ((h.le_deriv_variationOnFromTo_of_tendsto_edist_div hv hab).mono
      fun _ ht ↦ ENNReal.ofReal_le_ofReal ht)
  · simp [Icc_eq_empty hba.not_ge]

/-- Metric speed is the derivative of accumulated variation almost everywhere. -/
lemma hasDerivAt_variationOnFromTo_of_tendsto_edist_div (hab : a ≤ b) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (_root_.variationOnFromTo γ (Icc a b) a) (v t) t := by
  let V := _root_.variationOnFromTo γ (Icc a b) a
  have hL : LipschitzOnWith K V (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact h.variationOnFromTo ordConnected_Icc (left_mem_Icc.2 hab)
  have hac := hL.absolutelyContinuousOnInterval
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hac.intervalIntegrable_deriv
  have hd := hac.ae_differentiableAt
  rw [uIcc_of_le hab] at hd
  have hle := h.le_deriv_variationOnFromTo_of_tendsto_edist_div hv hab
  have he : (fun t ↦ ENNReal.ofReal (v t)) =ᵐ[volume.restrict (Icc a b)]
      fun t ↦ ENNReal.ofReal (deriv V t) := by
    have hl := h.eVariationOn_eq_lintegral_of_tendsto_edist_div hv
    have hb := h.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc a b)
    exact ae_eq_of_ae_le_of_lintegral_le (hle.mono fun _ ht ↦ ENNReal.ofReal_le_ofReal ht)
      (hl ▸ hb) hi.aemeasurable.ennreal_ofReal
      ((h.lintegral_deriv_variationOnFromTo hab).trans hl).le
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Icc, he, hle, hv]
    with t ht hti heq ht' hv'
  have hn : 0 ≤ v t := ge_of_tendsto hv' (Eventually.of_forall fun _ ↦
    div_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
  have heq' := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal hn, ENNReal.toReal_ofReal (hn.trans ht')] at heq'
  exact (ht hti).hasDerivAt.congr_deriv heq'.symm

/-- Speed is integrable on compact intervals, including for curves with stops. -/
lemma integrableOn_of_tendsto_edist_div :
    IntegrableOn v (Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · have hL : LipschitzOnWith K (_root_.variationOnFromTo γ (Icc a b) a) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact h.variationOnFromTo ordConnected_Icc (left_mem_Icc.2 hab)
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1
      hL.absolutelyContinuousOnInterval.intervalIntegrable_deriv
    exact hi.integrable.congr
      ((h.hasDerivAt_variationOnFromTo_of_tendsto_edist_div hv hab).mono fun _ ht ↦ ht.deriv)
  · simp [Icc_eq_empty hba.not_ge]

/-- The ordinary speed integral is finite and equals the real variation. -/
lemma toReal_eVariationOn_eq_integral_of_tendsto_edist_div :
    (eVariationOn γ (Icc a b)).toReal = ∫ t in Icc a b, v t := by
  have hn : 0 ≤ᵐ[volume.restrict (Icc a b)] v := hv.mono fun _ ht ↦
    ge_of_tendsto ht (Eventually.of_forall fun _ ↦ div_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
  rw [h.eVariationOn_eq_lintegral_of_tendsto_edist_div hv,
    integral_eq_lintegral_of_nonneg_ae hn (h.integrableOn_of_tendsto_edist_div hv).1]

end LipschitzOnWith

/-- On an arbitrary interval the length of a locally Lipschitz curve is the
integral of its metric speed, even when both are infinite. -/
lemma LocallyLipschitzOn.eVariationOn_eq_lintegral_of_tendsto_edist_div
    {v : ℝ → ℝ} (h : LocallyLipschitzOn s f) (hs : s.OrdConnected)
    (hv : ∀ᵐ t ∂volume.restrict s,
      Tendsto (fun u ↦ (edist (f u) (f t)).toReal / |u - t|) (𝓝[≠] t) (𝓝 (v t))) :
    eVariationOn f s = ∫⁻ t in s, ENNReal.ofReal (v t) := by
  have he {a b : ℝ} (hsub : Icc a b ⊆ s) :
      eVariationOn f (Icc a b) = ∫⁻ t in Icc a b, ENNReal.ofReal (v t) := by
    obtain ⟨K, hK⟩ := (h.mono hsub).exists_lipschitzOnWith_of_isCompact_isPreconnected
      isCompact_Icc isPreconnected_Icc
    exact hK.eVariationOn_eq_lintegral_of_tendsto_edist_div
      (ae_restrict_of_ae_restrict_of_subset hsub hv)
  refine le_antisymm ?_ ?_
  · rw [eVariationOn.eq_biSup_inter_Icc]
    refine iSup₂_le fun q hq ↦ ?_
    have hsub := hs.out hq.1 hq.2.1
    rw [inter_eq_right.2 hsub, he hsub]
    exact lintegral_mono_set hsub
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have : Nonempty s := hne.to_subtype
  obtain ⟨l, hl, hleft⟩ := exists_seq_antitone_tendsto_atTop_atBot s
  obtain ⟨r, hr, hright⟩ := exists_seq_monotone_tendsto_atTop_atTop s
  let J := fun n ↦ Icc (l n : ℝ) (r n)
  have hsub : ∀ n, J n ⊆ s := fun n ↦ hs.out (l n).2 (r n).2
  have hm : Monotone J := fun _ _ hle ↦ Icc_subset_Icc (hl hle) (hr hle)
  have hcov : ⋃ n, J n = s := by
    refine Subset.antisymm (iUnion_subset hsub) fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := ((hleft.eventually (eventually_le_atBot (⟨x, hx⟩ : s))).and
      (hright.eventually (eventually_ge_atTop (⟨x, hx⟩ : s)))).exists
    exact mem_iUnion.2 ⟨n, hn⟩
  conv_lhs => rw [← hcov, setLIntegral_iUnion_of_directed _ hm.directed_le]
  exact iSup_le fun n ↦ (he (hsub n)).ge.trans (eVariationOn.mono f (hsub n))
