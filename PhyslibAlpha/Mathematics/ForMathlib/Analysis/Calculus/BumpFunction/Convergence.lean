/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Vanishing of cutoff derivative errors

Let `χᵢ ≤ 1` be cutoffs equal to `1` off the `rᵢ`-thickening of a set `s`, with
`‖Dχᵢ‖ ≤ D / rᵢ` and `rᵢ → 0`.

## i. Overview

A function `g` vanishing on `closure s` and bounded by a multiple of
the distance to `s` near `s` cancels the inverse radius:
`∫ ‖Dχᵢ‖ ‖g‖ dμ → 0` for every finite measure `μ`
(`MeasureTheory.tendsto_integral_norm_fderiv_mul_of_le_infDist`). The integrands vanish on
`closure s`, eventually vanish at every other point, and are bounded by a constant.

Measurability and the bounds on `g` are asked only almost everywhere; neither finite dimension,
completeness nor a Borel structure enters.

## ii. Key results

* `MeasureTheory.tendsto_integral_norm_fderiv_mul_of_le_infDist`

## iii. Table of contents

- A. Vanishing of cutoff derivative errors

## iv. References

* `Mathlib.Analysis.Calculus.LocalExtr.Basic`
* `Mathlib.MeasureTheory.Integral.DominatedConvergence`
* `Mathlib.Topology.MetricSpace.Thickening`
-/

/-!
## A. Vanishing of cutoff derivative errors
-/

@[expose] public section

open Set Filter Metric MeasureTheory
open scoped Topology NNReal

/-- A shrinking cutoff's derivative, multiplied by a function vanishing linearly at its centre
set, tends to zero in integral for any finite measure and countably generated limit filter. -/
lemma MeasureTheory.tendsto_integral_norm_fderiv_mul_of_le_infDist
    {E W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [SeminormedAddCommGroup W]
    {μ : Measure E} [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    {s : Set E} {g : E → W} (hg : AEStronglyMeasurable (fun x ↦ ‖g x‖) μ)
    (hg0 : ∀ᵐ x ∂μ, x ∈ closure s → g x = 0) {δ : ℝ} (hδ : 0 < δ) {C : ℝ≥0}
    (hbound : ∀ᵐ x ∂μ, x ∈ thickening δ s → ‖g x‖ ≤ C * infDist x s)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hrlim : Tendsto r l (𝓝 0))
    {χ : ι → E → ℝ}
    (hDmeas : ∀ i, AEStronglyMeasurable (fun x ↦ ‖fderiv ℝ (χ i) x‖) μ)
    (hχle : ∀ i x, χ i x ≤ 1)
    (hχ1 : ∀ i x, x ∉ thickening (r i) s → χ i x = 1)
    {D : ℝ≥0} (hD : ∀ i x, ‖fderiv ℝ (χ i) x‖ ≤ D / r i) :
    Tendsto (fun i ↦ ∫ x, ‖fderiv ℝ (χ i) x‖ * ‖g x‖ ∂μ) l (𝓝 0) := by
  have hDz : ∀ i x, x ∉ thickening (r i) s → fderiv ℝ (χ i) x = 0 :=
    fun i x hx ↦ IsLocalMax.fderiv_eq_zero
      (Eventually.of_forall fun y ↦ (hχle i y).trans_eq (hχ1 i x hx).symm)
  have hdom : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖‖fderiv ℝ (χ i) x‖ * ‖g x‖‖ ≤ D * C := by
    filter_upwards [hrlim.eventually (gt_mem_nhds hδ)] with i hi
    filter_upwards [hbound] with x hxbound
    rw [norm_mul, norm_norm, norm_norm]
    by_cases hx : x ∈ thickening (r i) s
    · calc ‖fderiv ℝ (χ i) x‖ * ‖g x‖
          ≤ (D / r i) * (C * infDist x s) := mul_le_mul (hD i x)
            (hxbound (thickening_mono hi.le s hx)) (norm_nonneg _)
            (div_nonneg D.2 (hr i).le)
          _ ≤ (D / r i) * (C * r i) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              ((mem_thickening_iff_infDist_lt
                ((mem_thickening_iff.1 hx).imp fun _ h ↦ h.1)).1 hx).le C.2)
            (div_nonneg D.2 (hr i).le)
          _ = D * C := by field_simp [(hr i).ne']
    · rw [hDz i x hx, norm_zero, zero_mul]
      positivity
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ ‖fderiv ℝ (χ i) x‖ * ‖g x‖) l (𝓝 0) := by
    filter_upwards [hg0] with x hx0
    by_cases hx : x ∈ closure s
    · simpa only [hx0 hx, norm_zero, mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℝ)) l (𝓝 0))
    · refine tendsto_const_nhds.congr' ((hrlim.eventually
        (eventually_notMem_thickening_of_infEDist_pos hx)).mono
          fun i hi ↦ ?_)
      simp only [hDz i x hi, norm_zero, zero_mul]
  simpa only [integral_zero, Pi.mul_apply] using tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ ↦ (D * C : ℝ))
    (Eventually.of_forall fun i ↦ (hDmeas i).mul hg)
    hdom (integrable_const _) hlim
