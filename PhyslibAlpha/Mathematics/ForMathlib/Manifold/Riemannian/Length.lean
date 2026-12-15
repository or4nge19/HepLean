/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Riemannian.ChartDistance
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.EMetricSpace.MetricDerivative

/-!
# Variation and length of locally Lipschitz curves

In the induced extended metric the metric derivative agrees with Riemannian speed
at every differentiability point.

## i. Overview

The metric length theorem therefore applies in
arbitrary dimension provided the curve is differentiable almost everywhere.
In finite dimension Rademacher's theorem supplies this for locally Lipschitz curves.

## ii. Key results

* `isLocallyLipschitzCurveOn_iff_locallyLipschitzOn_edist` compares the two local conditions.
* `IsLocallyLipschitzCurveOn.eVariationOn_eq_pathELength` identifies the extended lengths.
* `IsLocallyLipschitzCurveOn.hasDerivAt_variationOnFromTo_ae` identifies the density.
* `IsLocallyLipschitzCurveOn.toReal_eVariationOn_eq_integral` gives the real integral.

## iii. Table of contents

- A. Variation and length of locally Lipschitz curves

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.Riemannian.ChartDistance`
* `PhyslibAlpha.Mathematics.ForMathlib.Topology.EMetricSpace.MetricDerivative`
-/

/-!
## A. Variation and length of locally Lipschitz curves
-/

@[expose] public section

open Set Filter MeasureTheory Manifold Bundle
open scoped Topology Manifold NNReal ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {a b t : ℝ} {γ : ℝ → M} {s : Set ℝ}

/-- The intrinsic and chart definitions of locally Lipschitz agree on any parameter set. -/
lemma isLocallyLipschitzCurveOn_iff_locallyLipschitzOn_edist :
    IsLocallyLipschitzCurveOn I γ s ↔ LocallyLipschitzOn s γ := by
  constructor
  · intro h t ht
    obtain ⟨U, hU, A, -, hu⟩ := h t ht
    obtain ⟨V, hV, B, _D, hv⟩ := exists_edist_extChartAt_bounds I (γ t)
    refine ⟨B * A, U ∩ γ ⁻¹' V, inter_mem hU (h.continuousOn _ ht hV), fun u hu' v hv' ↦ ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    exact (hv _ hu'.2 _ hv'.2).1.trans (mul_le_mul_right (hu hu'.1 hv'.1) _)
  · intro h t ht
    obtain ⟨A, U, hU, hu⟩ := h ht
    obtain ⟨V, hV, _D, B, hv⟩ := exists_edist_extChartAt_bounds I (γ t)
    refine ⟨U ∩ γ ⁻¹' (V ∩ (extChartAt I (γ t)).source), inter_mem hU
      (h.continuousOn _ ht (inter_mem hV (extChartAt_source_mem_nhds _))),
      B * A, fun _ hx ↦ hx.2.2, fun u hu' v hv' ↦ ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    exact (hv _ hu'.2.1 _ hv'.2.1).2.trans (mul_le_mul_right (hu hu'.1 hv'.1) _)

/-- A continuously differentiable map to a normed space is locally Lipschitz for
the induced extended distance. The model may be infinite-dimensional. -/
lemma ContMDiff.locallyLipschitz_of_normedSpace {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : M → F} {n : ℕ∞ω} (h : ContMDiff I 𝓘(ℝ, F) n f)
    (hn : 1 ≤ n) : LocallyLipschitz f := by
  intro x
  obtain ⟨U, hU, A, ha⟩ := (h x).exists_dist_le hn (mem_extChartAt_source x)
  obtain ⟨V, hV, _, B, hb⟩ := exists_edist_extChartAt_bounds I x
  refine ⟨A * B, U ∩ V, inter_mem hU hV, fun p hp q hq ↦ ?_⟩
  have h₁ : edist (f p) (f q) ≤ A * edist (extChartAt I x p) (extChartAt I x q) := by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul A.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (ha p hp.1 q hq.1)
  rw [ENNReal.coe_mul, mul_assoc]
  exact h₁.trans (mul_le_mul_right (hb p hp.2 q hq.2).2 _)

namespace IsLocallyLipschitzCurveOn

/-- On a compact interval a chart-locally Lipschitz curve is intrinsically Lipschitz. -/
lemma exists_lipschitzOnWith (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) :
    ∃ K, LipschitzOnWith K γ (Icc a b) :=
  (isLocallyLipschitzCurveOn_iff_locallyLipschitzOn_edist.1 h)
    |>.exists_lipschitzOnWith_of_isCompact_isPreconnected isCompact_Icc isPreconnected_Icc

/-- On compact intervals intrinsic variation is finite. -/
lemma boundedVariationOn (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) :
    BoundedVariationOn γ (Icc a b) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  exact hK.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc a b)

/-- The derivative of accumulated variation integrates to the variation, in any dimension. -/
lemma lintegral_deriv_variationOnFromTo (h : IsLocallyLipschitzCurveOn I γ (Icc a b))
    (hab : a ≤ b) :
    ∫⁻ t in Icc a b, ENNReal.ofReal (deriv (variationOnFromTo γ (Icc a b) a) t) =
      eVariationOn γ (Icc a b) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  exact hK.lintegral_deriv_variationOnFromTo hab

/-- In any dimension, a.e. differentiability identifies intrinsic length with the
integral of Riemannian speed. -/
lemma eVariationOn_eq_pathELength_of_ae_mdifferentiableAt
    (h : IsLocallyLipschitzCurveOn I γ (Icc a b))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), MDifferentiableAt 𝓘(ℝ) I γ t) :
    eVariationOn γ (Icc a b) = pathELength I γ a b := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  simpa only [ofReal_norm] using! hK.eVariationOn_eq_lintegral_of_tendsto_edist_div
    (hd.mono fun _ ht ↦ ht.tendsto_edist_div)

variable [FiniteDimensional ℝ E]

/-- A locally Lipschitz curve on an interval has a metric derivative almost
everywhere, equal to Riemannian speed. -/
lemma ae_tendsto_edist_div (h : IsLocallyLipschitzCurveOn I γ s) (hs : s.OrdConnected) :
    ∀ᵐ t ∂volume.restrict s, Tendsto (fun u ↦ (edist (γ u) (γ t)).toReal / |u - t|)
      (𝓝[≠] t) (𝓝 ‖(velocity I γ t).2‖) := by
  filter_upwards [h.ae_mdifferentiableWithinAt hs, hs.ae_restrict_mem_interior] with t ht hi
  exact (ht.mdifferentiableAt (mem_interior_iff_mem_nhds.mp hi)).tendsto_edist_div

/-- A scalar 1-Lipschitz observable of a curve has absolute derivative bounded by speed. -/
lemma abs_deriv_comp_le_ae (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) (hab : a ≤ b)
    {f : M → ℝ} (hf : LipschitzOnWith 1 f (γ '' Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), |deriv (f ∘ γ) t| ≤ ‖(velocity I γ t).2‖ := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  exact hK.abs_deriv_comp_le_of_tendsto_edist_div (h.ae_tendsto_edist_div ordConnected_Icc) hab hf

/-- Intrinsic distance is bounded by the speed integral, for Lipschitz competitors. -/
lemma edist_le_pathELength (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) (hab : a ≤ b) :
    edist (γ a) (γ b) ≤ pathELength I γ a b := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  simpa only [ofReal_norm] using!
    hK.edist_le_lintegral_of_tendsto_edist_div (h.ae_tendsto_edist_div ordConnected_Icc) hab

/-- **Length identity.** The variation in the induced extended metric is the lower
Lebesgue integral of speed, with no extra measurability or smoothness hypothesis. -/
lemma eVariationOn_eq_pathELength (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) :
    eVariationOn γ (Icc a b) = pathELength I γ a b := by
  apply h.eVariationOn_eq_pathELength_of_ae_mdifferentiableAt
  filter_upwards [h.ae_mdifferentiableWithinAt ordConnected_Icc,
    ordConnected_Icc.ae_restrict_mem_interior] with t ht hi
  exact ht.mdifferentiableAt (mem_interior_iff_mem_nhds.mp hi)

/-- Every inscribed polygon is bounded by the speed integral. -/
lemma eVariationOn_le_pathELength (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) :
    eVariationOn γ (Icc a b) ≤ pathELength I γ a b :=
  h.eVariationOn_eq_pathELength.le

/-- The derivative of accumulated variation dominates Riemannian speed. -/
lemma norm_velocity_le_deriv_variationOnFromTo_ae
    (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) (hab : a ≤ b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ‖(velocity I γ t).2‖ ≤
      deriv (variationOnFromTo γ (Icc a b) a) t := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  exact hK.le_deriv_variationOnFromTo_of_tendsto_edist_div
    (h.ae_tendsto_edist_div ordConnected_Icc) hab

/-- The speed is the almost everywhere derivative of accumulated variation. -/
lemma hasDerivAt_variationOnFromTo_ae (h : IsLocallyLipschitzCurveOn I γ (Icc a b))
    (hab : a ≤ b) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (variationOnFromTo γ (Icc a b) a) ‖(velocity I γ t).2‖ t := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  exact hK.hasDerivAt_variationOnFromTo_of_tendsto_edist_div
    (h.ae_tendsto_edist_div ordConnected_Icc) hab

/-- The ordinary speed integral is finite and equals the real variation. -/
lemma toReal_eVariationOn_eq_integral (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) :
    (eVariationOn γ (Icc a b)).toReal = ∫ t in Icc a b, ‖(velocity I γ t).2‖ := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  exact hK.toReal_eVariationOn_eq_integral_of_tendsto_edist_div
    (h.ae_tendsto_edist_div ordConnected_Icc)

end IsLocallyLipschitzCurveOn
