/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.LocalTime

/-!
# Riemannian distance in a chart

The norm on the tangent space at the centre measures chart chords.

## i. Overview

On a sufficiently
small neighbourhood its distortion relative to the intrinsic distance is at most any
prescribed factor greater than one. The estimates work for pairs of moving points,
including at corners. Only continuity of the bundle metric is used.

## ii. Key results

* `Manifold.exists_edist_extChartAt_bounds` compares both distances on one neighbourhood.
* `MDifferentiableAt.tendsto_edist_div` identifies the metric derivative with the speed.

## iii. Table of contents

- A. Riemannian distance in a chart

## iv. References

* `Mathlib.Analysis.Calculus.Deriv.AffineMap`
* `Mathlib.Geometry.Manifold.Riemannian.Basic`
* `Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff`
-/

/-!
## A. Riemannian distance in a chart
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

namespace Manifold

variable (I) in
/-- The extended chart read in the tangent space at its centre, with the fibre norm. -/
noncomputable def tangentChart (x : M) : M → TangentSpace I x :=
  (trivializationAt E (TangentSpace I) x).symmL ℝ x ∘ extChartAt I x

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- On a chart segment, the inverse chart distorts the norm at the centre by at most
the maximal distortion of the inverse tangent trivializations on the segment. -/
lemma edist_le_mul_edist_tangentChart {x y z : M} {r : ℝ} (hr : 0 ≤ r)
    (hy : y ∈ (extChartAt I x).source) (hz : z ∈ (extChartAt I x).source)
    (hs : ∀ u ∈ segment ℝ (extChartAt I x y) (extChartAt I x z),
      u ∈ (extChartAt I x).target ∧
      ∀ w : E, ‖(trivializationAt E (TangentSpace I) x).symmL ℝ ((extChartAt I x).symm u) w‖ ≤
        r * ‖(trivializationAt E (TangentSpace I) x).symmL ℝ x w‖) :
    edist y z ≤ ENNReal.ofReal r * edist (tangentChart I x y) (tangentChart I x z) := by
  let φ := extChartAt I x
  let e := trivializationAt E (TangentSpace I) x
  let η := ContinuousAffineMap.lineMap (R := ℝ) (φ y) (φ z)
  let γ := φ.symm ∘ η
  have hη : MapsTo η (Icc 0 1) (segment ℝ (φ y) (φ z)) := by
    rw [mapsTo_iff_image_subset, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap]
  have htar : MapsTo η (Icc 0 1) φ.target := fun _ ht ↦ (hs _ (hη ht)).1
  have hsm : CMDiff[Icc 0 1] 1 γ :=
    (contMDiffOn_extChartAt_symm x).comp
      (contMDiffOn_iff_contDiffOn.2 η.contDiff.contDiffOn) htar
  have h0 : γ 0 = y := by simpa [γ, η, ContinuousAffineMap.coe_lineMap_eq] using φ.left_inv hy
  have h1 : γ 1 = z := by simpa [γ, η, ContinuousAffineMap.coe_lineMap_eq] using φ.left_inv hz
  rw [IsRiemannianManifold.out (I := I)]
  refine (riemannianEDist_le_pathELength hsm h0 h1 zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, ‖(velocityWithin I γ (Icc 0 1) t).2‖ ≤
      r * ‖tangentChart I x z - tangentChart I x y‖ := by
    intro t ht
    have hsrc : γ t ∈ (chartAt H x).source := by
      rw [← extChartAt_source (I := I)]
      exact φ.map_target (htar ht)
    have hd := (hsm.mdifferentiableOn one_ne_zero t ht).hasDerivWithinAt_extChartAt_of_mem
      zero_lt_one ht hsrc
    have hline : HasDerivWithinAt (φ ∘ γ) (φ z - φ y) (Icc 0 1) t := by
      have hη' : HasDerivWithinAt η (φ z - φ y) (Icc 0 1) t :=
        AffineMap.hasDerivWithinAt_lineMap
      exact hη'.congr (fun _ hu ↦ φ.right_inv (htar hu)) (φ.right_inv (htar ht))
    have heq : e.continuousLinearMapAt ℝ (γ t) (velocityWithin I γ (Icc 0 1) t).2 =
        φ z - φ y := by
      have hu := uniqueDiffOn_Icc zero_lt_one t ht
      exact (hd.derivWithin hu).symm.trans (hline.derivWithin hu)
    have hbase : γ t ∈ e.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hsrc
    have h : ‖e.symmL ℝ (γ t) (φ z - φ y)‖ ≤ r * ‖e.symmL ℝ x (φ z - φ y)‖ :=
      (hs _ (hη ht)).2 (φ z - φ y)
    have hv : e.symmL ℝ (γ t) (φ z - φ y) = (velocityWithin I γ (Icc 0 1) t).2 :=
      (congrArg (e.symmL ℝ (γ t)) heq.symm).trans
        (e.symmL_continuousLinearMapAt (R := ℝ) hbase _)
    rw [hv, map_sub] at h
    exact h
  calc
    _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal
        (r * ‖tangentChart I x z - tangentChart I x y‖) := by
      refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
      simpa only [ofReal_norm] using! ENNReal.ofReal_le_ofReal (hc t ht)
    _ = _ := by
      rw [edist_comm, eDist_eq_eNorm_sub]
      simp [ENNReal.ofReal_mul hr]

/-- At every scale larger than one, nearby pairs admit a chart segment of controlled
length. Convexity of the model range keeps the segment in the manifold. -/
lemma exists_edist_le_mul_edist_tangentChart (x : M) {r : ℝ} (hr : 1 < r) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      edist y z ≤ ENNReal.ofReal r * edist (tangentChart I x y) (tangentChart I x z) := by
  let φ := extChartAt I x
  let e := trivializationAt E (TangentSpace I) x
  have h : ∀ᶠ u in 𝓝[range I] (φ x), u ∈ φ.target ∧
      ∀ w : E, ‖e.symmL ℝ (φ.symm u) w‖ ≤ r * ‖e.symmL ℝ x w‖ := by
    have hcont : Tendsto φ.symm (𝓝[range I] (φ x)) (𝓝 x) := by
      simpa [φ] using (continuousAt_extChartAt_symm (I := I) x).continuousWithinAt
        (s := range I) |>.tendsto
    have hnorm := eventually_norm_symmL_trivializationAt_comp_self_lt E (TangentSpace I) x hr
    filter_upwards [extChartAt_target_mem_nhdsWithin x, hcont.eventually hnorm] with u hu hb
    refine ⟨hu, fun w ↦ ?_⟩
    have hle := (ContinuousLinearMap.le_opNorm _ (e.symmL ℝ x w)).trans
      (mul_le_mul_of_nonneg_right hb.le (norm_nonneg _))
    rw [ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_symmL _
      (mem_baseSet_trivializationAt E (TangentSpace I) x)] at hle
    exact hle
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 h
  have hu : φ ⁻¹' (Metric.ball (φ x) δ ∩ range I) ∈ 𝓝 x := by
    apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hδ)
  refine ⟨_, inter_mem (extChartAt_source_mem_nhds (I := I) x) hu, fun y hy z hz ↦
    edist_le_mul_edist_tangentChart (zero_le_one.trans hr.le) hy.1 hz.1 fun _ hw ↦ ?_⟩
  exact hball (((convex_ball _ _).inter I.convex_range).segment_subset hy.2 hz.2 hw)

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- The chord of a smooth path in a chart is controlled by its length when the
trivialization carries tangent vectors to the centre with distortion at most `r`. -/
lemma edist_tangentChart_le_mul_pathELength {x : M} {γ : ℝ → M}
    (hγ : CMDiff[Icc 0 1] 1 γ) {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (chartAt H x).source ∧
      ‖((trivializationAt E (TangentSpace I) x).symmL ℝ x) ∘L
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ (γ t))‖ < r) :
    edist (tangentChart I x (γ 0)) (tangentChart I x (γ 1)) ≤
      ENNReal.ofReal r * pathELength I γ 0 1 := by
  let e := trivializationAt E (TangentSpace I) x
  let L := e.symmL ℝ x
  let g := L ∘ (extChartAt I x ∘ γ)
  have hc : CMDiff[Icc 0 1] 1 (extChartAt I x ∘ γ) :=
    contMDiffOn_extChartAt.comp hγ (fun _ ht ↦ (hs _ ht).1)
  have hdiff : ContDiffOn ℝ 1 g (Icc 0 1) :=
    L.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 hc)
  rw [edist_comm, eDist_eq_eNorm_sub, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hdiff zero_le_one).trans
    (setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_)
  have hd := (hγ.mdifferentiableOn one_ne_zero t ht).hasDerivWithinAt_extChartAt_of_mem
    zero_lt_one ht (hs t ht).1
  have hdL : HasDerivWithinAt g
      ((L ∘L e.continuousLinearMapAt ℝ (γ t)) (velocityWithin I γ (Icc 0 1) t).2)
      (Icc 0 1) t := L.hasFDerivAt.comp_hasDerivWithinAt t hd
  rw [hdL.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  have hb := (ContinuousLinearMap.le_opNorm _ (velocityWithin I γ (Icc 0 1) t).2).trans
    (mul_le_mul_of_nonneg_right (hs t ht).2.le (norm_nonneg _))
  simpa only [ENNReal.ofReal_mul hr, ofReal_norm] using! ENNReal.ofReal_le_ofReal hb

/-- A path shorter than the distance to the complement stays in the chart. Thus even
the infimum over unrestricted competitors controls the chord in the frozen norm. -/
lemma exists_edist_tangentChart_le_mul_edist (x : M) {r : ℝ} (hr : 1 < r) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      edist (tangentChart I x y) (tangentChart I x z) ≤ ENNReal.ofReal r * edist y z := by
  obtain ⟨ε, hε, hsub⟩ := EMetric.mem_nhds_iff.1 (inter_mem (chart_source_mem_nhds H x)
    (eventually_norm_symmL_trivializationAt_self_comp_lt E (TangentSpace I) x hr))
  have hpair : ∀ᶠ p : M × M in 𝓝 (x, x), edist x p.1 + edist p.1 p.2 < ε := by
    have hc : Continuous (fun p : M × M ↦ edist x p.1 + edist p.1 p.2) :=
      (continuous_const.edist continuous_fst).add (continuous_fst.edist continuous_snd)
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  rw [nhds_prod_eq] at hpair
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 hpair
  refine ⟨U ∩ V, inter_mem hU hV, fun y hy z hz ↦ ?_⟩
  have hlt : edist x y + edist y z < ε := hUV (by exact ⟨hy.1, hz.2⟩ : (y, z) ∈ U ×ˢ V)
  have hfin : edist y z < ⊤ := (le_add_self.trans_lt hlt).trans_le le_top
  have : (𝓝[>] (edist y z)).NeBot := nhdsGT_neBot_of_exists_gt ⟨⊤, hfin⟩
  have hid : Tendsto id (𝓝[>] (edist y z)) (𝓝 (edist y z)) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  refine ge_of_tendsto (ENNReal.Tendsto.const_mul hid (Or.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_const_nhds.add hid).eventually (gt_mem_nhds hlt)] with d hd hd'
  have hlt' : riemannianEDist I y z < d := by
    rw [← IsRiemannianManifold.out]
    exact hd
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hlt'
  have hstay : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.eball x ε := by
    intro t ht
    rw [Metric.mem_eball']
    refine (edist_triangle _ y _).trans_lt ((add_le_add le_rfl ?_).trans_lt hd')
    rw [IsRiemannianManifold.out (I := I)]
    exact (riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) h0 rfl
      ht.1).trans ((pathELength_mono le_rfl ht.2).trans hlen.le)
  have hb := edist_tangentChart_le_mul_pathELength hγ (zero_le_one.trans hr.le)
    (x := x) (fun t ht ↦ hsub (hstay t ht))
  rw [h0, h1] at hb
  exact hb.trans (mul_le_mul_right hlen.le _)

variable (I) in
/-- The chart is locally bi-Lipschitz for the intrinsic extended distance, also when the
model norm differs from the Riemannian norm. -/
lemma exists_edist_extChartAt_bounds (x : M) :
    ∃ U ∈ 𝓝 x, ∃ A B : ℝ≥0, ∀ y ∈ U, ∀ z ∈ U,
      edist y z ≤ A * edist (extChartAt I x y) (extChartAt I x z) ∧
      edist (extChartAt I x y) (extChartAt I x z) ≤ B * edist y z := by
  obtain ⟨U, hU, hu⟩ := exists_edist_le_mul_edist_tangentChart (I := I) x one_lt_two
  obtain ⟨V, hV, hv⟩ := exists_edist_tangentChart_le_mul_edist (I := I) x one_lt_two
  let e := trivializationAt E (TangentSpace I) x
  let L := e.symmL ℝ x
  let K := e.continuousLinearMapAt ℝ x
  refine ⟨U ∩ V, inter_mem hU hV, 2 * ‖L‖₊, ‖K‖₊ * 2, fun y hy z hz ↦ ⟨?_, ?_⟩⟩
  · have h := (hu y hy.1 z hz.1).trans (mul_le_mul_right
      (L.lipschitzWith (extChartAt I x y) (extChartAt I x z)) _)
    simpa [mul_assoc] using h
  · have h := (K.lipschitzWith (tangentChart I x y) (tangentChart I x z)).trans
      (mul_le_mul_right (hv y hy.2 z hz.2) _)
    have heq : ∀ w, K (tangentChart I x w) = extChartAt I x w := fun w ↦
      e.continuousLinearMapAt_symmL (mem_baseSet_trivializationAt E (TangentSpace I) x) _
    simpa [heq, mul_assoc] using h

end Manifold

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- The derivative of the chart curve read in the fibre at its centre is the velocity. -/
lemma MDifferentiableAt.hasDerivAt_tangentChart {γ : ℝ → M} {t : ℝ}
    (h : MDifferentiableAt 𝓘(ℝ) I γ t) :
    HasDerivAt (tangentChart I (γ t) ∘ γ) (velocity I γ t).2 t := by
  let e := trivializationAt E (TangentSpace I) (γ t)
  have ht : t ∈ Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hn : Icc (t - 1) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hd := (h.mdifferentiableWithinAt.hasDerivWithinAt_extChartAt_of_mem
    (by linarith) ht (mem_chart_source H (γ t))).hasDerivAt hn
  rw [velocityWithin_of_mem_nhds hn] at hd
  have hL := (e.symmL ℝ (γ t)).hasFDerivAt.comp_hasDerivAt t hd
  exact hL.congr_deriv (e.symmL_continuousLinearMapAt (R := ℝ)
    (mem_baseSet_trivializationAt E (TangentSpace I) (γ t)) _)

/-- At every differentiability point the two-sided metric derivative exists and equals
the Riemannian speed. The distance is finite on a neighbourhood of the parameter. -/
lemma MDifferentiableAt.tendsto_edist_div {γ : ℝ → M} {t : ℝ}
    (h : MDifferentiableAt 𝓘(ℝ) I γ t) :
    Tendsto (fun u ↦ (edist (γ u) (γ t)).toReal / |u - t|) (𝓝[≠] t)
      (𝓝 ‖(velocity I γ t).2‖) := by
  let f := tangentChart I (γ t) ∘ γ
  have hlim : Tendsto (fun u ↦ dist (f u) (f t) / |u - t|) (𝓝[≠] t)
      (𝓝 ‖(velocity I γ t).2‖) := by
    simpa only [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, div_eq_inv_mul,
      dist_eq_norm, f] using! (hasDerivAt_iff_tendsto_slope.1 h.hasDerivAt_tangentChart).norm
  have hc : Tendsto γ (𝓝[≠] t) (𝓝 (γ t)) := h.continuousAt.continuousWithinAt
  have hfin : ∀ᶠ u in 𝓝[≠] t, edist (γ u) (γ t) ≠ ⊤ :=
    (hc.eventually (Metric.eball_mem_nhds _ ENNReal.zero_lt_top)).mono
      fun _ hu ↦ (Metric.mem_eball.1 hu).ne
  have hmul : Tendsto (fun r : ℝ ↦ r * ‖(velocity I γ t).2‖) (𝓝[>] 1)
      (𝓝 ‖(velocity I γ t).2‖) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (1 : ℝ)) (a := 1) tendsto_id).mul_const ‖(velocity I γ t).2‖
  have hright : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hm : Tendsto (fun r : ℝ ↦ r * a) (𝓝[>] 1) (𝓝 a) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (1 : ℝ)) (a := 1) tendsto_id).mul_const a
    obtain ⟨r, hr, hra⟩ := (hright.and (hm.eventually (gt_mem_nhds ha))).exists
    have hr' : 0 < r := zero_lt_one.trans hr
    obtain ⟨U, hU, hbound⟩ := exists_edist_tangentChart_le_mul_edist (I := I) (γ t) hr
    filter_upwards [hc.eventually hU, hlim.eventually (lt_mem_nhds hra), hfin] with u hu hl hf
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
      (hbound _ hu _ (mem_of_mem_nhds hU))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr'.le, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg] at hle
    refine lt_of_mul_lt_mul_left ?_ hr'.le
    rw [← mul_div_assoc]
    exact hl.trans_le (div_le_div_of_nonneg_right hle (abs_nonneg _))
  · obtain ⟨r, hr, hrb⟩ := (hright.and (hmul.eventually (gt_mem_nhds hb))).exists
    have hr' : 0 < r := zero_lt_one.trans hr
    obtain ⟨U, hU, hbound⟩ := exists_edist_le_mul_edist_tangentChart (I := I) (γ t) hr
    filter_upwards [hc.eventually hU, (hlim.const_mul r).eventually (gt_mem_nhds hrb)]
      with u hu hl
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _))
      (hbound _ hu _ (mem_of_mem_nhds hU))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr'.le, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg] at hle
    exact (div_le_div_of_nonneg_right hle (abs_nonneg _)).trans_lt
      (by rw [mul_div_assoc]; exact hl)
