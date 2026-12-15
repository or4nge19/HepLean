/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Riemannian.Length

/-!
# Arc length on arbitrary real intervals

Signed variation from a chosen parameter gives the new parameter, including for
half-open and unbounded intervals.

## i. Overview

Constant stretches collapse to one parameter.
The range, not a chosen completion of it, is the domain of the new curve.

## ii. Key results

* `LocallyBoundedVariationOn.exists_unitSpeed` factors a continuous rectifiable curve
  through its variation, preserving the image and giving unit speed almost everywhere.
* `IsLocallyLipschitzCurveOn.exists_orderIso_unitSpeed` gives the increasing inverse
  when speed is nonzero almost everywhere.
* `IsFutureInextendibleOn.lintegral_eNorm_velocity_eq_top` gives infinite length on
  a complete target. The analogous result holds at the past end.

## iii. Table of contents

- A. Arc length on arbitrary real intervals

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.Riemannian.Length`
-/

/-!
## A. Arc length on arbitrary real intervals
-/

@[expose] public section

open Set Filter MeasureTheory Manifold Bundle
open scoped Topology Manifold NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {a b t : ℝ} {γ : ℝ → M} {s : Set ℝ}

section Metric

variable {X : Type*} [EMetricSpace X] {f : ℝ → X}

/-- On an arbitrary interval the signed variation of a continuous, locally rectifiable
curve is continuous, even if the total length is infinite. -/
lemma LocallyBoundedVariationOn.continuousOn_variationOnFromTo
    (hf : LocallyBoundedVariationOn f s) (hs : s.OrdConnected) (hc : ContinuousOn f s)
    (ht : t ∈ s) : ContinuousOn (variationOnFromTo f s t) s := by
  intro u hu
  obtain ⟨l, r, hsub, hmem⟩ := hs.exists_Icc_mem_nhdsWithin hu
  have hu' := mem_of_mem_nhdsWithin hu hmem
  have hl := hsub (left_mem_Icc.2 (hu'.1.trans hu'.2))
  have hr := hsub (right_mem_Icc.2 (hu'.1.trans hu'.2))
  have hfin := hf l r hl hr
  rw [inter_eq_right.2 hsub] at hfin
  have hcont := (hfin.continuousWithinAt_variationOnFromTo_iff hu' hu').2 ((hc u hu).mono hsub)
  have heq : EqOn (variationOnFromTo f s t)
      (fun x ↦ variationOnFromTo f s t u + variationOnFromTo f (Icc l r) u x)
      (Icc l r) := by
    intro x hx
    dsimp only
    rw [← variationOnFromTo.add hf ht hu (hsub hx)]
    rcases le_total u x with h | h
    · rw [variationOnFromTo.eq_of_le _ _ h, variationOnFromTo.eq_of_le _ _ h,
        inter_eq_right.2 (hs.out hu (hsub hx)), inter_eq_right.2 (Icc_subset_Icc hu'.1 hx.2)]
    · rw [variationOnFromTo.eq_of_ge _ _ h, variationOnFromTo.eq_of_ge _ _ h,
        inter_eq_right.2 (hs.out (hsub hx) hu), inter_eq_right.2 (Icc_subset_Icc hx.1 hu'.2)]
  exact ((continuousWithinAt_const.add hcont).congr heq (heq hu')).mono_of_mem_nhdsWithin hmem

/-- Factoring through variation removes all stops. The new curve has variation exactly
the parameter difference on every compact subinterval of its domain. -/
lemma LocallyBoundedVariationOn.exists_lipschitzOnWith_eVariationOn_eq
    (hf : LocallyBoundedVariationOn f s) (hs : s.OrdConnected) (hc : ContinuousOn f s)
    (ht : t ∈ s) :
    let V := variationOnFromTo f s t
    ∃ η : ℝ → X, EqOn (η ∘ V) f s ∧ η '' (V '' s) = f '' s ∧ LipschitzOnWith 1 η (V '' s) ∧
      ∀ a ∈ V '' s, ∀ b ∈ V '' s, a ≤ b → eVariationOn η (Icc a b) = ENNReal.ofReal (b - a) := by
  intro V
  let η := f ∘ Function.invFunOn V s
  have hm : MonotoneOn V s := variationOnFromTo.monotoneOn hf ht
  have hv : ContinuousOn V s := hf.continuousOn_variationOnFromTo hs hc ht
  have he : EqOn (η ∘ V) f s := by
    intro x hx
    have hx' := mem_image_of_mem V hx
    have hy := (surjOn_image V s).mapsTo_invFunOn hx'
    have hxy := (surjOn_image V s).rightInvOn_invFunOn hx'
    exact edist_eq_zero.1 (variationOnFromTo.edist_zero_of_eq_zero hf hy hx
      ((variationOnFromTo.eq_left_iff hf ht hy hx).1 hxy))
  have hvar : ∀ a ∈ V '' s, ∀ b ∈ V '' s, a ≤ b →
      eVariationOn η (Icc a b) = ENNReal.ofReal (b - a) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rcases hxy.eq_or_lt with heq | hlt
    · simp [heq]
    have hle : x ≤ y := le_of_not_gt fun h ↦ hlt.not_ge (hm hy hx h.le)
    have hsub := hs.out hx hy
    rw [← (hv.mono hsub).image_Icc_of_monotoneOn hle (hm.mono hsub),
      ← eVariationOn.comp_eq_of_monotoneOn η V (hm.mono hsub),
      eVariationOn.congr (he.mono hsub)]
    exact hf.eVariationOn_eq_ofReal_sub hs ht hx hy hle
  refine ⟨η, he, by rw [← image_comp, he.image_eq], ?_, hvar⟩
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [edist_comm, edist_comm x]
    exact this hy hx (le_of_not_ge hxy)
  rw [ENNReal.coe_one, one_mul, edist_dist x, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 hxy), ← hvar x hx y hy hxy]
  exact eVariationOn.edist_le _ (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy)

/-- Variation from the left end takes precisely the values from zero to total length. -/
lemma BoundedVariationOn.image_variationOnFromTo_Icc (hf : BoundedVariationOn f (Icc a b))
    (hc : ContinuousOn f (Icc a b)) (hab : a ≤ b) :
    variationOnFromTo f (Icc a b) a '' Icc a b = Icc 0 (eVariationOn f (Icc a b)).toReal := by
  have ha := left_mem_Icc.2 hab
  have hv := hf.locallyBoundedVariationOn.continuousOn_variationOnFromTo ordConnected_Icc hc ha
  rw [hv.image_Icc_of_monotoneOn hab (variationOnFromTo.monotoneOn
    hf.locallyBoundedVariationOn ha), variationOnFromTo.self, variationOnFromTo.eq_of_le _ _ hab,
    inter_self]

/-- No future endpoint in a complete space implies infinite variation on every final
segment, for any parameter set. -/
lemma IsFutureInextendibleOn.eVariationOn_inter_Ici_eq_top [CompleteSpace X]
    (h : IsFutureInextendibleOn f s) (ht : t ∈ s) : eVariationOn f (s ∩ Ici t) = ⊤ := by
  by_contra hf
  have hfin : BoundedVariationOn f (s ∩ Ici t) := hf
  obtain ⟨x, hx⟩ := hfin.exists_tendsto_left_of_filter (map (Subtype.val : s → ℝ) atTop)
    (fun y hy ↦ mem_map.2 (mem_of_superset (Ici_mem_atTop (⟨y, hy.1⟩ : s))
      fun u hu ↦ ⟨⟨u.2, le_trans hy.2 hu⟩, hu⟩)) ⟨t, ht, le_rfl⟩
  exact h x (mem_univ _) (hx.comp tendsto_map)

/-- The past version of the endpoint criterion, including finite missing endpoints. -/
lemma IsPastInextendibleOn.eVariationOn_inter_Iic_eq_top [CompleteSpace X]
    (h : IsPastInextendibleOn f s) (ht : t ∈ s) : eVariationOn f (s ∩ Iic t) = ⊤ := by
  by_contra hf
  have hfin : BoundedVariationOn f (s ∩ Iic t) := hf
  obtain ⟨x, hx⟩ := hfin.ofDual.exists_tendsto_left_of_filter
    (map (fun u : s ↦ OrderDual.toDual (u : ℝ)) atBot)
    (fun y hy ↦ mem_map.2 (mem_of_superset (Iic_mem_atBot (⟨OrderDual.ofDual y, hy.1⟩ : s))
      fun u hu ↦ ⟨⟨u.2, le_trans hu hy.2⟩, hu⟩)) ⟨OrderDual.toDual t, ht, le_rfl⟩
  exact h x (mem_univ _) (hx.comp tendsto_map)

/-- Starting at any point, the arc length parameter covers the entire positive ray
if the curve has no future endpoint. The original interval may be bounded. -/
lemma IsFutureInextendibleOn.image_variationOnFromTo_inter_Ici [CompleteSpace X]
    (h : IsFutureInextendibleOn f s) (hs : s.OrdConnected) (hc : ContinuousOn f s)
    (hf : LocallyBoundedVariationOn f s) (ht : t ∈ s) :
    variationOnFromTo f s t '' (s ∩ Ici t) = Ici 0 := by
  let V := variationOnFromTo f s t
  have hm : MonotoneOn V s := variationOnFromTo.monotoneOn hf ht
  have hv : V t = 0 := variationOnFromTo.self _ _ _
  have hn : ∀ u ∈ s ∩ Ici t, 0 ≤ V u := fun u hu ↦ hv.symm.trans_le (hm ht hu.1 hu.2)
  refine Subset.antisymm (image_subset_iff.2 fun _ hu ↦ hn _ hu) fun y hy ↦ ?_
  have hu : ∃ u ∈ s ∩ Ici t, y ≤ V u := by
    by_contra! hle
    refine absurd (h.eVariationOn_inter_Ici_eq_top ht)
      (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := y)) ?_)
    rw [eVariationOn.eq_biSup_inter_Icc]
    refine iSup₂_le fun q hq ↦ ?_
    have hsub := (hs.inter ordConnected_Ici).out hq.1 hq.2.1
    rw [inter_eq_right.2 hsub, hf.eVariationOn_eq_ofReal_sub hs ht hq.1.1 hq.2.1.1 hq.2.2]
    exact ENNReal.ofReal_le_ofReal
      ((sub_le_self _ (hn _ hq.1)).trans (hle _ hq.2.1).le)
  obtain ⟨u, hu, hyu⟩ := hu
  have hi : (V '' (s ∩ Ici t)).OrdConnected :=
    ((isPreconnected_iff_ordConnected.2 (hs.inter ordConnected_Ici)).image V
    ((hf.continuousOn_variationOnFromTo hs hc ht).mono inter_subset_left)).ordConnected
  exact hi.out (mem_image_of_mem V ⟨ht, le_rfl⟩) (mem_image_of_mem V hu) ⟨hv.trans_le hy, hyu⟩

/-- Without a past endpoint, signed variation toward the past covers the negative ray. -/
lemma IsPastInextendibleOn.image_variationOnFromTo_inter_Iic [CompleteSpace X]
    (h : IsPastInextendibleOn f s) (hs : s.OrdConnected) (hc : ContinuousOn f s)
    (hf : LocallyBoundedVariationOn f s) (ht : t ∈ s) :
    variationOnFromTo f s t '' (s ∩ Iic t) = Iic 0 := by
  let V := variationOnFromTo f s t
  have hm : MonotoneOn V s := variationOnFromTo.monotoneOn hf ht
  have hv : V t = 0 := variationOnFromTo.self _ _ _
  have hn : ∀ u ∈ s ∩ Iic t, V u ≤ 0 := fun u hu ↦ (hm hu.1 ht hu.2).trans_eq hv
  refine Subset.antisymm (image_subset_iff.2 fun _ hu ↦ hn _ hu) fun y hy ↦ ?_
  have hu : ∃ u ∈ s ∩ Iic t, V u ≤ y := by
    by_contra! hle
    refine absurd (h.eVariationOn_inter_Iic_eq_top ht)
      (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := -y)) ?_)
    rw [eVariationOn.eq_biSup_inter_Icc]
    refine iSup₂_le fun q hq ↦ ?_
    have hsub := (hs.inter ordConnected_Iic).out hq.1 hq.2.1
    rw [inter_eq_right.2 hsub, hf.eVariationOn_eq_ofReal_sub hs ht hq.1.1 hq.2.1.1 hq.2.2]
    apply ENNReal.ofReal_le_ofReal
    exact (sub_le_sub (hn _ hq.2.1) (hle _ hq.1).le).trans_eq (zero_sub _)
  obtain ⟨u, hu, huy⟩ := hu
  have hi : (V '' (s ∩ Iic t)).OrdConnected :=
    ((isPreconnected_iff_ordConnected.2 (hs.inter ordConnected_Iic)).image V
    ((hf.continuousOn_variationOnFromTo hs hc ht).mono inter_subset_left)).ordConnected
  exact hi.out (mem_image_of_mem V hu) (mem_image_of_mem V ⟨ht, le_rfl⟩)
    ⟨huy, (mem_Iic.1 hy).trans_eq hv.symm⟩

end Metric

variable [FiniteDimensional ℝ E]

/-- Exact variation on subintervals forces unit speed almost everywhere. -/
lemma IsLocallyLipschitzCurveOn.norm_velocity_eq_one_ae
    (h : IsLocallyLipschitzCurveOn I γ s) (hs : s.OrdConnected)
    (hv : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → eVariationOn γ (Icc a b) = ENNReal.ofReal (b - a)) :
    ∀ᵐ u ∂volume.restrict s, ‖(velocity I γ u).2‖ = 1 := by
  refine hs.ae_restrict_of_forall_Icc fun a b hsub ↦ ?_
  rcases le_or_gt a b with hab | hba
  · have he : EqOn (variationOnFromTo γ (Icc a b) a) (fun u ↦ u - a) (Icc a b) := by
      intro u hu
      rw [variationOnFromTo.eq_of_le _ _ hu.1, inter_eq_right.2 (Icc_subset_Icc le_rfl hu.2),
        hv a (hsub (left_mem_Icc.2 hab)) u (hsub hu) hu.1,
        ENNReal.toReal_ofReal (sub_nonneg.2 hu.1)]
    filter_upwards [(h.mono hsub).hasDerivAt_variationOnFromTo_ae hab,
      ordConnected_Icc.ae_restrict_mem_interior] with u hu hi
    exact hu.unique (((hasDerivAt_id' u).sub_const a).congr_of_eventuallyEq
      (eventually_of_mem (mem_interior_iff_mem_nhds.1 hi) fun _ hx ↦ he hx))
  · simp [Icc_eq_empty hba.not_ge]

/-- **Arc length parametrization.** Continuous curves of locally bounded variation on
any interval factor through a curve of unit speed with precisely the same range. -/
lemma LocallyBoundedVariationOn.exists_unitSpeed (hf : LocallyBoundedVariationOn γ s)
    (hs : s.OrdConnected) (hc : ContinuousOn γ s) (ht : t ∈ s) :
    let V := variationOnFromTo γ s t
    ∃ η : ℝ → M, EqOn (η ∘ V) γ s ∧ η '' (V '' s) = γ '' s ∧ LipschitzOnWith 1 η (V '' s) ∧
      (∀ a ∈ V '' s, ∀ b ∈ V '' s, a ≤ b → pathELength I η a b = ENNReal.ofReal (b - a)) ∧
      ∀ᵐ u ∂volume.restrict (V '' s), ‖(velocity I η u).2‖ = 1 := by
  intro V
  obtain ⟨η, he, hi, hL, hv⟩ := hf.exists_lipschitzOnWith_eVariationOn_eq hs hc ht
  have hη : IsLocallyLipschitzCurveOn I η (V '' s) :=
    isLocallyLipschitzCurveOn_iff_locallyLipschitzOn_edist.2
      (fun _ _ ↦ ⟨1, _, self_mem_nhdsWithin, hL⟩)
  have hconn := ((isPreconnected_iff_ordConnected.2 hs).image V
    (hf.continuousOn_variationOnFromTo hs hc ht)).ordConnected
  refine ⟨η, he, hi, hL, fun x hx y hy hxy ↦ ?_, hη.norm_velocity_eq_one_ae hconn hv⟩
  rw [← (hη.mono (hconn.out hx hy)).eVariationOn_eq_pathELength]
  exact hv x hx y hy hxy

namespace IsLocallyLipschitzCurveOn

omit [FiniteDimensional ℝ E] in
/-- Local Lipschitz regularity gives locally bounded variation on any interval. -/
lemma locallyBoundedVariationOn (h : IsLocallyLipschitzCurveOn I γ s) (hs : s.OrdConnected) :
    LocallyBoundedVariationOn γ s := by
  intro x y hx hy
  rw [inter_eq_right.2 (hs.out hx hy)]
  exact (h.mono (hs.out hx hy)).boundedVariationOn

/-- Almost everywhere nonzero speed rules out every interval of constancy. -/
lemma strictMonoOn_variationOnFromTo (h : IsLocallyLipschitzCurveOn I γ s)
    (hs : s.OrdConnected) (ht : t ∈ s)
    (hne : ∀ᵐ u ∂volume.restrict s, (velocity I γ u).2 ≠ 0) :
    StrictMonoOn (variationOnFromTo γ s t) s := by
  intro x hx y hy hxy
  have hf := h.locallyBoundedVariationOn hs
  have hm := variationOnFromTo.monotoneOn hf ht
  refine (hm hx hy hxy.le).lt_of_ne fun he ↦ ?_
  have hzero := hf.eVariationOn_eq_ofReal_sub hs ht hx hy hxy.le
  rw [he, sub_self, ENNReal.ofReal_zero] at hzero
  have heq : EqOn (variationOnFromTo γ (Icc x y) x) (fun _ ↦ 0) (Icc x y) := by
    intro u hu
    have hu0 := (eVariationOn.mono γ (inter_subset_left (t := Icc x u))).trans hzero.le
    rw [variationOnFromTo.eq_of_le _ _ hu.1, nonpos_iff_eq_zero.1 hu0, ENNReal.toReal_zero]
  have hne' := ae_restrict_of_ae_restrict_of_subset (hs.out hx hy) hne
  have hd := (h.mono (hs.out hx hy)).hasDerivAt_variationOnFromTo_ae hxy.le
  have hn : (ae (volume.restrict (Icc x y))).NeBot := by
    rw [ae_neBot, ne_eq, Measure.restrict_eq_zero, Real.volume_Icc]
    simpa using hxy
  obtain ⟨u, ⟨hu, hdu⟩, hi⟩ := ((hne'.and hd).and ordConnected_Icc.ae_restrict_mem_interior).exists
  exact (norm_ne_zero_iff.2 hu) (hdu.unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
    (eventually_of_mem (mem_interior_iff_mem_nhds.1 hi) fun _ hx ↦ heq hx)))

/-- The inverse arc length parameter as an increasing homeomorphism of intervals.
Its composition with the original curve has speed one almost everywhere, even when
the original speed has no uniform positive lower bound. -/
lemma exists_orderIso_unitSpeed (h : IsLocallyLipschitzCurveOn I γ s)
    (hs : s.OrdConnected) (ht : t ∈ s)
    (hne : ∀ᵐ u ∂volume.restrict s, (velocity I γ u).2 ≠ 0) :
    let V := variationOnFromTo γ s t
    ∃ (σ : (V '' s) ≃o s) (η : ℝ → M), (∀ u, V (σ u) = (u : ℝ)) ∧
      (∀ u : V '' s, η (u : ℝ) = γ (σ u)) ∧ LipschitzOnWith 1 η (V '' s) ∧
      (∀ a ∈ V '' s, ∀ b ∈ V '' s, a ≤ b → pathELength I η a b = ENNReal.ofReal (b - a)) ∧
      ∀ᵐ u ∂volume.restrict (V '' s), ‖(velocity I η u).2‖ = 1 := by
  intro V
  let e := StrictMonoOn.orderIso V s (h.strictMonoOn_variationOnFromTo hs ht hne)
  have he : ∀ u, V (e.symm u) = (u : ℝ) := fun u ↦ congrArg Subtype.val (e.apply_symm_apply u)
  obtain ⟨η, hη, _, hL, hv, hu⟩ := (h.locallyBoundedVariationOn hs).exists_unitSpeed
    (I := I) hs h.continuousOn ht
  refine ⟨e.symm, η, he, fun u ↦ ?_, hL, hv, hu⟩
  exact (congrArg η (he u).symm).trans (hη (e.symm u).2)

/-- Speed is integrable on compact intervals, including for curves with stops. -/
lemma integrableOn_norm_velocity (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) :
    IntegrableOn (fun u ↦ ‖(velocity I γ u).2‖) (Icc a b) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  exact hK.integrableOn_of_tendsto_edist_div (h.ae_tendsto_edist_div ordConnected_Icc)

/-- The length identity extends to arbitrary intervals, even with infinite length. -/
lemma eVariationOn_eq_lintegral_eNorm_velocity (h : IsLocallyLipschitzCurveOn I γ s)
    (hs : s.OrdConnected) :
    eVariationOn γ s = ∫⁻ u in s, ‖(velocity I γ u).2‖ₑ := by
  have hl := isLocallyLipschitzCurveOn_iff_locallyLipschitzOn_edist.mp h
  simpa only [ofReal_norm] using
    hl.eVariationOn_eq_lintegral_of_tendsto_edist_div hs (h.ae_tendsto_edist_div hs)

end IsLocallyLipschitzCurveOn

/-- In a complete auxiliary metric every future tail of a locally Lipschitz curve
without a future endpoint has infinite length. -/
lemma IsFutureInextendibleOn.lintegral_eNorm_velocity_eq_top [CompleteSpace M]
    (h : IsFutureInextendibleOn γ s) (hs : s.OrdConnected)
    (hγ : IsLocallyLipschitzCurveOn I γ s) (ht : t ∈ s) :
    ∫⁻ u in s ∩ Ici t, ‖(velocity I γ u).2‖ₑ = ⊤ := by
  rw [← (hγ.mono inter_subset_left).eVariationOn_eq_lintegral_eNorm_velocity
    (hs.inter ordConnected_Ici), h.eVariationOn_inter_Ici_eq_top ht]

/-- The speed integral over every past tail is infinite in the absence of a past
endpoint for a complete auxiliary metric. -/
lemma IsPastInextendibleOn.lintegral_eNorm_velocity_eq_top [CompleteSpace M]
    (h : IsPastInextendibleOn γ s) (hs : s.OrdConnected)
    (hγ : IsLocallyLipschitzCurveOn I γ s) (ht : t ∈ s) :
    ∫⁻ u in s ∩ Iic t, ‖(velocity I γ u).2‖ₑ = ⊤ := by
  rw [← (hγ.mono inter_subset_left).eVariationOn_eq_lintegral_eNorm_velocity
    (hs.inter ordConnected_Iic), h.eVariationOn_inter_Iic_eq_top ht]
