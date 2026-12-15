/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.DifferentialForm.IntegrationByParts

/-!
# The fundamental theorem of calculus on a half-space

For a compactly supported `C¹` map `F` on `ℝ × E₀` and a measure `μ₀` on `E₀` finite on compacts,
`∫_{t ≤ c} ∂ₜ F = ∫ F (c, ·) ∂μ₀`, by Fubini and
`MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto`.

## i. Overview

The same holds for a map `C¹` only on the
closed half-space `Iic c ×ˢ univ`, such as a form `C¹` up to the boundary of a polyhedron and
arbitrary outside it, and there the tangential derivatives integrate to zero, by integration by
parts on each slice `t < c`.

**Implementation notes**

`MeasureTheory.integral_Iic_prod_fderiv_eq` asks no finite dimension, Haar measure, `BorelSpace`
or completeness: a compactly supported continuous map on an infinite-dimensional space is `0`
(`HasCompactSupport.eq_zero_or_finiteDimensional`), and Bochner integrals into an incomplete space
are `0`. The half-space versions ask `FiniteDimensional ℝ E₀`, so that `μ₀` is σ-finite for
Fubini, and the tangential one an additive Haar measure, for integration by parts. Finiteness on
compacts is needed: for `μ₀ = δ₁ + ∞ • δ₀` on `ℝ` and `F (t, z) = φ t ψ₁ z + χ t ψ₀ z` (bumps,
`ψᵢ` near `i` only, `φ c = 1`, `χ c = 0`, `χ' ≠ 0` below `c`) the left side is the junk `0` and
the right side is `1`.

## ii. Key results

* `MeasureTheory.integral_Iic_prod_fderiv_eq`: the fundamental theorem of calculus on a
  half-space.
* `MeasureTheory.integral_Iic_prod_fderiv_eq_of_contDiffOn`,
  `MeasureTheory.integrableOn_Iic_prod_fderiv_apply`: the same, with its integrability, for a map
  `C¹` only on the closed half-space.
* `MeasureTheory.integral_Iic_prod_fderiv_inr_eq_zero`: tangential derivatives integrate to zero.

## iii. Table of contents

- A. The fundamental theorem of calculus on a half-space

## iv. References

* `Mathlib.Analysis.Calculus.ContDiff.Basic`
* `Mathlib.Analysis.Calculus.Deriv.Prod`
* `Mathlib.MeasureTheory.Integral.IntegralEqImproper`
-/

/-!
## A. The fundamental theorem of calculus on a half-space
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

/-- **Fundamental theorem of calculus on a half-space**: for a compactly supported `C^1` map on
`ℝ × E₀`, integrating `∂ₜ F` over `{t ≤ c}` gives the integral of `F (c, ·)`. -/
lemma MeasureTheory.integral_Iic_prod_fderiv_eq {E₀ W : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [MeasurableSpace E₀] [OpensMeasurableSpace E₀]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (μ₀ : Measure E₀) [IsFiniteMeasureOnCompacts μ₀]
    {F : ℝ × E₀ → W} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (c : ℝ) :
    ∫ p in Iic c ×ˢ univ, fderiv ℝ F p (1, 0) ∂(volume.prod μ₀) = ∫ z, F (c, z) ∂μ₀ := by
  by_cases hW : CompleteSpace W
  swap
  · simp [integral_of_not_completeSpace hW]
  rcases hc.eq_zero_or_finiteDimensional ℝ hF.continuous with rfl | hfin
  · simp
  have : FiniteDimensional ℝ E₀ :=
    Module.Finite.of_surjective (LinearMap.snd ℝ ℝ E₀) LinearMap.snd_surjective
  have hg : Integrable (fun p ↦ fderiv ℝ F p (1, 0)) ((volume.restrict (Iic c)).prod μ₀) :=
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) (1, 0))
  rw [← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hg]
  refine integral_congr_ae ?_
  filter_upwards [hg.prod_left_ae] with z hz
  exact (integral_Iic_of_hasDerivAt_of_tendsto
    (hF.continuous.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
    (fun t _ ↦ ((hF.differentiable one_ne_zero) (t, z)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))) hz
    ((HasCompactSupport.intro (hc.image continuous_fst) fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ ht ⟨(t, z), h, rfl⟩).is_zero_at_infty.mono_left
      atBot_le_cocompact)).trans (sub_zero _)

section HalfSpace

variable {E₀ W : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A map `C¹` on the closed half-space `Iic c ×ˢ univ`, with compact support, has every
directional derivative integrable over it. -/
lemma MeasureTheory.integrableOn_Iic_prod_fderiv_apply (μ₀ : Measure E₀)
    [IsFiniteMeasureOnCompacts μ₀] {F : ℝ × E₀ → W} {c : ℝ}
    (hF : ContDiffOn ℝ 1 F (Iic c ×ˢ univ)) (hc : HasCompactSupport F) (v : ℝ × E₀) :
    IntegrableOn (fun p ↦ fderiv ℝ F p v) (Iic c ×ˢ univ) (volume.prod μ₀) := by
  have hsc : IsClosed (Iic c ×ˢ univ : Set (ℝ × E₀)) := isClosed_Iic.prod isClosed_univ
  have hg : IntegrableOn (fun q ↦ fderivWithin ℝ F (Iic c ×ˢ univ) q v) (Iic c ×ˢ univ)
      (volume.prod μ₀) :=
    IntegrableOn.of_forall_sdiff_eq_zero (s := Iic c ×ˢ univ ∩ tsupport F)
      (((hF.continuousOn_fderivWithin ((uniqueDiffOn_Iic c).prod uniqueDiffOn_univ)
        le_rfl).clm_apply continuousOn_const).mono inter_subset_left |>.integrableOn_compact
          (hc.isCompact.inter_left hsc)) hsc.measurableSet fun q hq ↦ by
      rw [(HasFDerivWithinAt.of_notMem_tsupport ℝ (f := F) fun h ↦ hq.2 ⟨hq.1, h⟩).fderivWithin
        (((uniqueDiffOn_Iic c).prod uniqueDiffOn_univ) q hq.1)]
      simp
  rw [IntegrableOn, ← Measure.restrict_congr_set (Measure.set_prod_ae_eq
    (Iio_ae_eq_Iic (μ := volume)) (Filter.EventuallyEqSet.refl _ (univ : Set E₀)))] at hg ⊢
  exact hg.congr ((ae_restrict_mem (measurableSet_Iio.prod MeasurableSet.univ)).mono fun q hq ↦
    congrArg (fun L : ℝ × E₀ →L[ℝ] W ↦ L v) (fderivWithin_of_mem_nhds (mem_of_superset
      ((isOpen_Iio.prod isOpen_univ).mem_nhds hq) (prod_mono Iio_subset_Iic_self subset_rfl))))

/-- **The fundamental theorem of calculus on a half-space**, for a map `C¹` only on the closed
half-space: `∫_{t ≤ c} ∂ₜ F = F (c, ·)`. -/
lemma MeasureTheory.integral_Iic_prod_fderiv_eq_of_contDiffOn (μ₀ : Measure E₀)
    [IsFiniteMeasureOnCompacts μ₀] {F : ℝ × E₀ → W} {c : ℝ}
    (hF : ContDiffOn ℝ 1 F (Iic c ×ˢ univ)) (hc : HasCompactSupport F) :
    ∫ p in Iic c ×ˢ univ, fderiv ℝ F p (1, 0) ∂(volume.prod μ₀) = ∫ z, F (c, z) ∂μ₀ := by
  by_cases hW : CompleteSpace W
  swap
  · simp [integral_of_not_completeSpace hW]
  have hg : Integrable (fun p ↦ fderiv ℝ F p (1, 0)) ((volume.restrict (Iic c)).prod μ₀) := by
    rw [← Measure.restrict_univ (μ := μ₀), Measure.prod_restrict]
    exact MeasureTheory.integrableOn_Iic_prod_fderiv_apply μ₀ hF hc (1, 0)
  rw [← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hg]
  refine integral_congr_ae ?_
  filter_upwards [hg.prod_left_ae] with z hz
  have hd : ∀ t ∈ Iio c, HasDerivAt (fun t ↦ F (t, z)) (fderiv ℝ F (t, z) (1, 0)) t :=
    fun t ht ↦ (((hF.contDiffAt (prod_mem_nhds (Iic_mem_nhds ht) univ_mem)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z)))
  exact (integral_Iic_of_hasDerivAt_of_tendsto
    ((hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦
      ⟨ht, mem_univ z⟩) c (mem_Iic.2 le_rfl)) hd hz
    ((HasCompactSupport.intro (hc.image continuous_fst) fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ ht ⟨(t, z), h, rfl⟩).is_zero_at_infty.mono_left
      atBot_le_cocompact)).trans (sub_zero _)

/-- Tangential derivatives integrate to zero on a half-space: for a map `C¹` on the closed
half-space with compact support, `∫_{t ≤ c} D_{(0, w)} F = 0`. -/
lemma MeasureTheory.integral_Iic_prod_fderiv_inr_eq_zero (μ₀ : Measure E₀)
    [μ₀.IsAddHaarMeasure] {F : ℝ × E₀ → W} {c : ℝ}
    (hF : ContDiffOn ℝ 1 F (Iic c ×ˢ univ)) (hc : HasCompactSupport F) (w : E₀) :
    ∫ p in Iic c ×ˢ univ, fderiv ℝ F p (0, w) ∂(volume.prod μ₀) = 0 := by
  have hg : Integrable (fun p ↦ fderiv ℝ F p (0, w)) ((volume.restrict (Iic c)).prod μ₀) := by
    rw [← Measure.restrict_univ (μ := μ₀), Measure.prod_restrict]
    exact MeasureTheory.integrableOn_Iic_prod_fderiv_apply μ₀ hF hc (0, w)
  rw [← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ hg,
    integral_Iic_eq_integral_Iio]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  have hD : ∀ z, HasFDerivAt (fun z ↦ F (t, z)) ((fderiv ℝ F (t, z)).comp
      (ContinuousLinearMap.inr ℝ ℝ E₀)) z := fun z ↦
    ((hF.contDiffAt (prod_mem_nhds (Iic_mem_nhds ht) univ_mem)).differentiableAt
      one_ne_zero).hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)
  have hcz : HasCompactSupport fun z ↦ F (t, z) :=
    HasCompactSupport.intro (hc.image continuous_snd) fun z hz ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hz ⟨(t, z), h, rfl⟩
  have hcont : Continuous fun z ↦ fderiv ℝ F (t, z) :=
    continuous_iff_continuousAt.2 fun z ↦ ((hF.mono (prod_mono Iio_subset_Iic_self
      subset_rfl)).continuousOn_fderiv_of_isOpen (isOpen_Iio.prod isOpen_univ) le_rfl).continuousAt
        (prod_mem_nhds (Iio_mem_nhds ht) univ_mem) |>.comp (Continuous.prodMk_right t).continuousAt
  have hfd : ∀ z, fderiv ℝ (fun z ↦ F (t, z)) z w = fderiv ℝ F (t, z) (0, w) := fun z ↦ by
    rw [(hD z).fderiv]
    rfl
  have hcd : Continuous fun z ↦ fderiv ℝ (fun z ↦ F (t, z)) z w := by
    simpa only [hfd] using hcont.clm_apply continuous_const
  have hcs : Continuous fun z ↦ F (t, z) :=
    continuousOn_univ.1 (hF.continuousOn.comp (Continuous.prodMk_right t).continuousOn
      fun z _ ↦ ⟨mem_Iic.2 (mem_Iio.1 ht).le, mem_univ z⟩)
  simp_rw [← hfd]
  exact integral_fderiv_apply_eq_zero_of_integrable μ₀ (fun z ↦ (hD z).differentiableAt)
    (hcs.integrable_of_hasCompactSupport hcz) w
    (hcd.integrable_of_hasCompactSupport (hcz.fderiv_apply (𝕜 := ℝ) w))

end HalfSpace
