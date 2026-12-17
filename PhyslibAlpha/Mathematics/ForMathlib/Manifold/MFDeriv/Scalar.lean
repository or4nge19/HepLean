/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Recovering a scalar equation at critical points

A continuous coefficient in `A dφ = V'(φ) dφ` agrees with `V'(φ)` wherever the field
is not locally constant.

## i. Overview

Differentiability of `V` at attained values suffices. On a chart segment, the values where
the derivative bound fails lie in the image of the critical set of a function of one
variable. This image has measure zero. Integration bounds the secants even when the
derivative of `V` is discontinuous. All segments stay within the model range.

## ii. Key results

* `abs_sub_le_mul_of_deriv_le_on_regular_values` bounds increments along a real path.
* `eventuallyEq_of_mfderiv_eq_zero_of_deriv_ne` detects constant germs on manifolds.

## iii. Table of contents

- A. Secants along a path
- B. Scalar fields on manifolds with corners

## iv. References

* The one-dimensional critical value estimate uses
  `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`.
-/

public section

open Set Filter MeasureTheory
open scoped Manifold Topology Interval ContDiff

/-!
## A. Secants along a path
-/

/-- A derivative bound on the values of a continuous real path suffices to bound the
increment between its endpoints, even if the bound fails at values attained only
where the path has derivative zero. No monotonicity of the path is required. -/
lemma abs_sub_le_mul_of_deriv_le_on_regular_values {f V : ℝ → ℝ} {a b C : ℝ}
    (hf : ContinuousOn f [[a, b]]) (hV : ∀ t ∈ [[a, b]], DifferentiableAt ℝ V (f t))
    (h : ∀ t ∈ [[a, b]], C < |deriv V (f t)| →
      HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℝ) [[a, b]] t) :
    |V (f b) - V (f a)| ≤ C * |f b - f a| := by
  let s := {t ∈ [[a, b]] | C < |deriv V (f t)|}
  have hs : volume (f '' s) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ ↦ 0) (fun t ht ↦ (h t ht.1 ht.2).mono fun _ hz ↦ hz.1) ?_
    intro t _
    simp
  have hb : ∀ᵐ y, y ∈ Ι (f a) (f b) → ‖deriv V y‖ ≤ C := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with y hy
    intro hy'
    obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc hf (uIoc_subset_uIcc hy')
    rw [Real.norm_eq_abs]
    exact le_of_not_gt fun hlt ↦ hy ⟨t, ⟨ht, hlt⟩, rfl⟩
  have hi : IntervalIntegrable (deriv V) volume (f a) (f b) := by
    refine intervalIntegrable_iff.mpr (Integrable.mono'
      (intervalIntegrable_iff.mp (intervalIntegrable_const (c := C)))
      (aestronglyMeasurable_deriv _ _) ?_)
    exact (ae_restrict_iff' measurableSet_uIoc).mpr hb
  have hd : ∀ y ∈ [[f a, f b]], DifferentiableAt ℝ V y := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc hf hy
    exact hV t ht
  rw [← intervalIntegral.integral_deriv_eq_sub hd hi, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const_ae hb

/-!
## B. Scalar fields on manifolds with corners
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M}

/-- Nearby points can be joined inside a prescribed neighbourhood by paths of the
regularity of the atlas, including at a corner. -/
lemma eventually_exists_contMDiffOn_path {n : ℕ∞ω} [IsManifold I n M]
    {s : Set M} (hs : s ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧
      MapsTo γ (Icc 0 1) s ∧ ContMDiffOn 𝓘(ℝ) I n γ (Icc 0 1) := by
  let e := extChartAt I x
  have hu : e.symm ⁻¹' s ∩ e.target ∈ 𝓝[range I] (e x) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds hs))
      (extChartAt_target_mem_nhdsWithin x)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hu
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    (continuousAt_extChartAt (I := I) x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)]
    with y hy hyr
  let l := ContinuousAffineMap.lineMap (R := ℝ) (e x) (e y)
  have hl : MapsTo l (Icc 0 1) (segment ℝ (e x) (e y)) := by
    rw [mapsTo_iff_image_subset, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
  have hm : MapsTo l (Icc 0 1) (e.symm ⁻¹' s ∩ e.target) := by
    have hc := (convex_ball (e x) r).inter I.convex_range
    exact fun _ ht ↦ hball (hc.segment_subset ⟨Metric.mem_ball_self hr, mem_range_self _⟩
      ⟨hyr, mem_range_self _⟩ (hl ht))
  refine ⟨e.symm ∘ l, ?_, ?_, fun _ ht ↦ (hm ht).1, ?_⟩
  · simpa [l, ContinuousAffineMap.coe_lineMap_eq] using e.left_inv (mem_extChartAt_source x)
  · simpa [l, ContinuousAffineMap.coe_lineMap_eq] using e.left_inv hy
  exact (contMDiffOn_extChartAt_symm x).comp
    (contMDiffOn_iff_contDiffOn.mpr l.contDiff.contDiffOn) (fun _ ht ↦ (hm ht).2)

/-- If `A = V' ∘ φ` wherever `dφ ≠ 0` near `x`, then failure of that equality at
`x` forces the field to be locally constant. Only `A` needs continuity at `x`. -/
lemma eventuallyEq_of_mfderiv_eq_zero_of_deriv_ne [IsManifold I 1 M]
    {φ A : M → ℝ} {V : ℝ → ℝ}
    (hφ : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) φ y)
    (hV : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V (φ y))
    (hA : ContinuousAt A x)
    (h : ∀ᶠ y in 𝓝 x, A y ≠ deriv V (φ y) → mfderiv I 𝓘(ℝ) φ y = 0)
    (hx : A x ≠ deriv V (φ x)) :
    φ =ᶠ[𝓝 x] fun _ ↦ φ x := by
  let W := fun r ↦ V r - A x * r
  have hw (y) (hy : DifferentiableAt ℝ V (φ y)) :
      HasDerivAt W (deriv V (φ y) - A x) (φ y) := by
    simpa only [mul_one, Pi.sub_def, W] using
      hy.hasDerivAt.sub ((hasDerivAt_id' (φ y)).const_mul (A x))
  obtain ⟨ε, hε, hlt⟩ := exists_between (abs_pos.mpr (sub_ne_zero.mpr hx.symm))
  have hs := (hasDerivAt_iff_tendsto_slope.mp (hw x hV.self_of_nhds)).abs.eventually
    (Ioi_mem_nhds hlt)
  have ha : ∀ᶠ y in 𝓝 x, |A y - A x| < ε := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hA.eventually (Metric.ball_mem_nhds _ hε)
  have hu := hφ.and (hV.and (h.and ha))
  filter_upwards [eventually_exists_contMDiffOn_path (I := I) (n := 1) hu,
    hφ.self_of_nhds.continuousAt.preimage_mem_nhds (eventually_nhdsWithin_iff.mp hs)]
    with y hy hy'
  obtain ⟨γ, h0, h1, hm, hγ⟩ := hy
  have hd := hγ.mdifferentiableOn one_ne_zero
  let f := φ ∘ γ
  have hf : ContinuousOn f [[0, 1]] := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht ↦ (hm ht).1.continuousAt.comp_continuousWithinAt (hd t ht).continuousWithinAt
  have hbound : |W (f 1) - W (f 0)| ≤ ε * |f 1 - f 0| := by
    refine abs_sub_le_mul_of_deriv_le_on_regular_values hf ?_ ?_
    · rw [uIcc_of_le zero_le_one]
      exact fun t ht ↦ (hw _ (hm ht).2.1).differentiableAt
    rw [uIcc_of_le zero_le_one]
    intro t ht hbad
    obtain ⟨hf', hv, he, hb⟩ := hm ht
    have hz := he (fun heq ↦ by
      rw [show f t = φ (γ t) from rfl, (hw _ hv).deriv, ← heq] at hbad
      exact (not_lt_of_ge hbad.le) hb)
    have hcomp := (hz ▸ hf'.hasMFDerivAt).comp_hasMFDerivWithinAt t
      (hd t ht).hasMFDerivWithinAt
    exact (hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hcomp).congr_fderiv
      (ContinuousLinearMap.zero_comp _)
  simp only [f, Function.comp_apply, h0, h1] at hbound
  by_contra hne
  have hsl : ε < |slope W (φ x) (φ y)| := hy' hne
  rw [slope_def_field, abs_div] at hsl
  exact (not_lt_of_ge hbound) ((lt_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mp hsl)
