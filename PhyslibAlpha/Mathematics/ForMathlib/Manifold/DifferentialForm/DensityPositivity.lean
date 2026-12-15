/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Density

/-!
# Positivity and integrability of the density integral

For real densities, `Manifold.densityIntegral` is nonnegative and monotone, and it is positive
exactly when the support is not chart-null, that is Haar-null in every chart (Bourbaki's
*localement négligeable*, *Variétés* 10.1.3).

## i. Overview

A density whose chart densities are continuous is
integrable near every point, and integrable when it has compact support (10.1.5: a continuous top
form is locally of integrable modulus).

**Implementation notes**

Continuity of the chart density cannot be dropped from `Manifold.densityIntegral_pos`:
`Manifold.exists_densityIntegral_smul_eq_zero_of_ne_zero` is a point mass on `ℝ`, nonzero at `0`
with integral `0`. Only `Manifold.densityIntegrable_of_continuousWithinAt` asks `T2Space M`, to
make the compact support closed.

## ii. Key results

* `Manifold.densityIntegral_neg`, `Manifold.densityIntegrable_sub_and_densityIntegral_sub`: the
  integral of a difference.
* `Manifold.densityIntegral_nonneg`, `Manifold.densityIntegral_mono`: order.
* `Manifold.densityIntegral_pos_iff`: an integrable nonnegative density has positive integral iff
  its support is not chart-null; `Manifold.densityIntegral_pos` at a point where the chart density
  is continuous.
* `Manifold.eq_zero_of_continuousWithinAt_chartDensity`: a chart-null support misses every point
  where the chart density is continuous, corners included.
* `Manifold.exists_integrableOn_chartDensity_of_continuousWithinAt`,
  `Manifold.densityIntegrable_of_continuousWithinAt`: densities with continuous chart densities
  are locally integrable, and integrable when compactly supported on a Hausdorff manifold.

## iii. Table of contents

- A. Signs
- B. Order
- C. Integrability of chart-continuous densities
- D. A point mass

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.1.3 and
  10.1.5.
-/

@[expose] public section

open Set MeasureTheory Module Function Filter Metric
open scoped Manifold Topology

noncomputable section

section Positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} [Fact (finrank ℝ E = n)]

/-!
## A. Signs
-/

omit [NormedSpace ℝ W] in
/-- The negative of an integrable density is integrable: the same chart partition serves. -/
lemma Manifold.DensityIntegrable.neg [Module ℝ W]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ) : Manifold.DensityIntegrable I (-ρ) := by
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := hi
  exact ⟨(s, P), hP.mono I (N := ∅) (fun x hx ↦ Or.inl fun h ↦ hx (neg_eq_zero.2 h))
      (fun _ ↦ by simp), fun x hx ↦ (hint x hx).neg,
    hsum.congr fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦
      (norm_neg (Manifold.chartDensity I ρ x y)).symm)⟩

omit [NormedSpace ℝ W] in
/-- A density is integrable exactly when its negative is. -/
lemma Manifold.densityIntegrable_neg_iff [Module ℝ W]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} :
    Manifold.DensityIntegrable I (-ρ) ↔ Manifold.DensityIntegrable I ρ :=
  ⟨fun h ↦ neg_neg ρ ▸ h.neg, fun h ↦ h.neg⟩

/-- The integral of the negative of a density is the negative integral. -/
lemma Manifold.densityIntegral_neg {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} :
    Manifold.densityIntegral I (-ρ) = -Manifold.densityIntegral I ρ := by
  by_cases hi : Manifold.DensityIntegrable I ρ
  · obtain ⟨⟨s, P⟩, hP, -, -⟩ := id hi
    rw [Manifold.densityIntegral_eq_tsum I hi.neg
        (hP.mono I (N := ∅) (fun x hx ↦ Or.inl fun h ↦ hx (neg_eq_zero.2 h)) (fun _ ↦ by simp)),
      Manifold.densityIntegral_eq_tsum I hi hP, ← tsum_neg]
    exact tsum_congr fun x ↦ integral_neg _
  · rw [Manifold.densityIntegral, Manifold.densityIntegral, dite_eq_right hi,
      dite_eq_right fun h ↦ hi ((Manifold.densityIntegrable_neg_iff I).1 h), neg_zero]

/-- The difference of two integrable densities is integrable, with the
difference of the integrals. -/
lemma Manifold.densityIntegrable_sub_and_densityIntegral_sub
    {ρ₁ ρ₂ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (h₁ : Manifold.DensityIntegrable I ρ₁) (h₂ : Manifold.DensityIntegrable I ρ₂) :
    Manifold.DensityIntegrable I (ρ₁ - ρ₂) ∧
      Manifold.densityIntegral I (ρ₁ - ρ₂) =
        Manifold.densityIntegral I ρ₁ - Manifold.densityIntegral I ρ₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← Manifold.densityIntegral_neg I]
  exact Manifold.densityIntegrable_add_and_densityIntegral_add I h₁ h₂.neg

/-!
## B. Order
-/

/-- A nonnegative density has nonnegative integral; no integrability is asked. -/
lemma Manifold.densityIntegral_nonneg
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n)}
    (hρ : ∀ x b, 0 ≤ ρ x b) : 0 ≤ Manifold.densityIntegral I ρ := by
  unfold Manifold.densityIntegral
  split_ifs
  · exact tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ hρ _ _
  · exact le_rfl

/-- The density integral is monotone on integrable densities. -/
lemma Manifold.densityIntegral_mono
    {ρ₁ ρ₂ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n)}
    (h₁ : Manifold.DensityIntegrable I ρ₁) (h₂ : Manifold.DensityIntegrable I ρ₂)
    (h : ∀ x b, ρ₁ x b ≤ ρ₂ x b) :
    Manifold.densityIntegral I ρ₁ ≤ Manifold.densityIntegral I ρ₂ := by
  rw [← sub_nonneg, ← (Manifold.densityIntegrable_sub_and_densityIntegral_sub I h₂ h₁).2]
  exact Manifold.densityIntegral_nonneg I fun x b ↦ sub_nonneg.2 (h x b)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The chart density at a point of the chart target vanishes exactly when the density vanishes
there. -/
lemma Manifold.chartDensity_eq_zero_iff
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {x : M} {w : E}
    (hw : w ∈ (extChartAt I x).target) :
    Manifold.chartDensity I ρ x w = 0 ↔ ρ ((extChartAt I x).symm w) = 0 :=
  (Iff.of_eq (congrArg (· = 0) ((ρ ((extChartAt I x).symm w)).map_comp
    (tangentCoordChange I x ((extChartAt I x).symm w) ((extChartAt I x).symm w) : E →ₗ[ℝ] E)
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))))).trans
    ((smul_eq_zero_iff_right (abs_ne_zero.2 (Manifold.det_tangentCoordChange_ne_zero I
      ⟨(extChartAt I x).map_target hw, mem_extChartAt_source _⟩))).trans
      (Module.Density.eq_zero_iff_apply_basis_eq_zero
        (V := TangentSpace I ((extChartAt I x).symm w))
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))).symm)

/-- For a density and `A` measurable in the chart at `x`, if the chart
density vanishes almost everywhere on the reading of `A`, the support of `ρ` in `A` is Haar-null
in that chart. -/
lemma Manifold.addHaar_extChartAt_target_inter_eq_zero_of_ae_chartDensity_eq_zero
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {x : M} {A : Set M}
    (hA : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A))
    (h : Manifold.chartDensity I ρ x =ᵐ[μ.restrict
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A)] 0) :
    Measure.addHaar ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (A ∩ {y | ρ y ≠ 0})) =
      0 := by
  apply Measure.absolutelyContinuous_isAddHaarMeasure Measure.addHaar μ
  exact measure_mono_null (t := {w | w ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A ∧
      Manifold.chartDensity I ρ x w ≠ 0})
    (fun _ hw ↦ ⟨⟨hw.1, hw.2.1⟩, fun h0 ↦ hw.2.2 ((Manifold.chartDensity_eq_zero_iff I hw.1).1
      h0)⟩)
    (measure_eq_zero_iff_ae_notMem.2 (((ae_restrict_iff' hA).1 h).mono fun _ hw hw' ↦
      hw'.2 (hw hw'.1)))

/-- An integrable nonnegative density has positive integral exactly when its
support is not chart-null. -/
lemma Manifold.densityIntegral_pos_iff
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ) (h0 : ∀ x b, 0 ≤ ρ x b) :
    0 < Manifold.densityIntegral I ρ ↔ ∃ x₀ : M,
      Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' {x | ρ x ≠ 0}) ≠
        0 := by
  refine ⟨fun hpos ↦ ?_, fun ⟨x₀, hx₀⟩ ↦ ?_⟩
  · by_contra hn
    simp only [not_exists, ne_eq, not_not] at hn
    rw [Manifold.densityIntegral_congr I (ρ' := 0) hn fun x hx ↦ not_not.1 hx,
      Manifold.densityIntegral_zero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := id hi
  rw [Manifold.densityIntegral_eq_tsum I hi hP]
  refine (tsum_nonneg fun x ↦ integral_nonneg fun _ ↦ h0 _ _).lt_of_ne fun h ↦ hx₀ ?_
  have h0P := (hasSum_zero_iff_of_nonneg fun x ↦ integral_nonneg fun _ ↦ h0 _ _).1
    ((hsum.congr fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦
      Real.norm_of_nonneg (h0 _ _))).hasSum_iff.2 h.symm)
  refine measure_mono_null (fun z hz ↦ ?_) (measure_union_null
    ((measure_biUnion_null_iff hP.1).2 fun x hx ↦ Manifold.addHaar_extChartAt_target_inter_eq_zero
      I (inter_subset_left.trans (hP.2.2.1 x hx))
      (Manifold.addHaar_extChartAt_target_inter_eq_zero_of_ae_chartDensity_eq_zero I _
        (hP.2.1 x hx) ((setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ h0 _ _)
          (hint x hx)).1 (congrFun h0P ⟨x, hx⟩))) x₀) (hP.2.2.2.2 x₀))
  by_cases hzP : (extChartAt I x₀).symm z ∈ ⋃ x ∈ s, P x
  · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hzP
    exact Or.inl (mem_iUnion₂.2 ⟨x, hx, hz.1, hzx, hz.2⟩)
  · exact Or.inr ⟨hz.1, hz.2, hzP⟩

/-- A density, whose support is Haar-null in the chart at `x` and whose chart
density is continuous at the centre within the model range, vanishes at `x`. Boundary points are
included: the model range is the closure of its interior. -/
lemma Manifold.eq_zero_of_continuousWithinAt_chartDensity
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {x : M}
    (h0 : Measure.addHaar ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' {y | ρ y ≠ 0}) =
      0)
    (hc : ContinuousWithinAt (Manifold.chartDensity I ρ x) (range I) (extChartAt I x x)) :
    ρ x = 0 := by
  refine (extChartAt I x).left_inv (mem_extChartAt_source x) ▸
    (Manifold.chartDensity_eq_zero_iff I (mem_extChartAt_target x)).1 (by_contra fun hne ↦ ?_)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1
    ((hc.tendsto.eventually_ne hne).and (extChartAt_target_mem_nhdsWithin x))
  obtain ⟨w, hw⟩ := mem_closure_iff.1 (I.range_subset_closure_interior
    (extChartAt_target_subset_range x (mem_extChartAt_target x))) _ isOpen_ball
    (mem_ball_self hε)
  refine (isOpen_ball.inter isOpen_interior).measure_ne_zero Measure.addHaar ⟨w, hw⟩
    (measure_mono_null (fun v hv ↦ ?_) h0)
  obtain ⟨hv₁, hv₂⟩ := hεs ⟨hv.1, interior_subset hv.2⟩
  exact ⟨hv₂, fun h ↦ hv₁ ((Manifold.chartDensity_eq_zero_iff I hv₂).2 h)⟩

/-- An integrable nonnegative density, nonzero at `x` and with chart density
continuous at `x`, has positive integral. -/
lemma Manifold.densityIntegral_pos {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ) (h0 : ∀ x b, 0 ≤ ρ x b) {x : M} (hx : ρ x ≠ 0)
    (hc : ContinuousWithinAt (Manifold.chartDensity I ρ x) (range I) (extChartAt I x x)) :
    0 < Manifold.densityIntegral I ρ :=
  (Manifold.densityIntegral_pos_iff I hi h0).2
    ⟨x, fun hn ↦ hx (Manifold.eq_zero_of_continuousWithinAt_chartDensity I hn hc)⟩

/-!
## C. Integrability of chart-continuous densities
-/

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a density, a chart density continuous at the centre of the chart at
`y` is continuous at `y` in the chart at every `x` whose domain contains `y`, within the model
range. -/
lemma Manifold.continuousWithinAt_chartDensity_of_mem_source
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {x y : M}
    (hy : y ∈ (extChartAt I x).source)
    (hc : ContinuousWithinAt (Manifold.chartDensity I ρ y) (range I) (extChartAt I y y)) :
    ContinuousWithinAt (Manifold.chartDensity I ρ x) (range I) (extChartAt I x y) := by
  have hs : ContinuousWithinAt (extChartAt I x).symm (range I) (extChartAt I x y) :=
    ((continuousOn_extChartAt_symm x).continuousWithinAt ((extChartAt I x).map_source hy)
      ).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin' hy)
  refine ContinuousWithinAt.congr_of_eventuallyEq_of_mem (ContinuousWithinAt.smul
    ((continuous_abs.comp ContinuousLinearMap.continuous_det).continuousAt.comp_continuousWithinAt
      (((continuousOn_tangentCoordChange (I := I) x y).continuousAt (inter_mem
        (extChartAt_source_mem_nhds' hy) (extChartAt_source_mem_nhds (I := I) y)
          )).comp_continuousWithinAt_of_eq hs ((extChartAt I x).left_inv hy)))
    (hc.comp_of_eq ((continuousAt_extChartAt (I := I) y).comp_continuousWithinAt_of_eq hs
      ((extChartAt I x).left_inv hy)) (fun w _ ↦ ⟨chartAt H y ((extChartAt I x).symm w),
        (congrFun (extChartAt_coe (I := I) y) _).symm⟩)
      (congrArg (extChartAt I y) ((extChartAt I x).left_inv hy)))) ?_
    (extChartAt_target_subset_range x ((extChartAt I x).map_source hy))
  filter_upwards [extChartAt_target_mem_nhdsWithin' hy, mem_nhdsWithin_of_mem_nhds
    (extChartAt_preimage_mem_nhds' hy (extChartAt_source_mem_nhds (I := I) y))] with w hw hw'
  exact ((Manifold.abs_det_smul_chartDensity I (a := x) (b := y)
    ⟨(extChartAt I x).map_target hw, hw'⟩).trans
      (congrArg (Manifold.chartDensity I ρ x) ((extChartAt I x).right_inv hw))).symm

/-- A density vanishing off a closed `K`, whose chart density at each point
of `K` is continuous at the centre within the model range, has chart densities integrable near
every point (Bourbaki, *Variétés* 10.1.5). -/
lemma Manifold.exists_integrableOn_chartDensity_of_continuousWithinAt
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {K : Set M}
    (hK : IsClosed K) (hρK : ∀ x ∉ K, ρ x = 0)
    (hc : ∀ x ∈ K, ContinuousWithinAt (Manifold.chartDensity I ρ x) (range I)
      (extChartAt I x x)) (x : M) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ (extChartAt I x).source ∧
      IntegrableOn (Manifold.chartDensity I ρ x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
  have hD : closedBall (extChartAt I x x) (ε / 2) ∩ range I ⊆ (extChartAt I x).target :=
    fun w hw ↦ hεs ⟨closedBall_subset_ball (half_lt_self hε) hw.1, hw.2⟩
  have hC : IsClosed (closedBall (extChartAt I x x) (ε / 2) ∩ range I ∩
      (extChartAt I x).symm ⁻¹' K) :=
    ((continuousOn_extChartAt_symm x).mono hD).preimage_isClosed_of_isClosed
      (isClosed_closedBall.inter I.isClosed_range) hK
  refine ⟨_, isOpen_extChartAt_preimage' x isOpen_ball,
    ⟨mem_extChartAt_source x, mem_ball_self (half_pos hε)⟩, inter_subset_left,
    (((integrable_indicator_iff (f := Manifold.chartDensity I ρ x) hC.measurableSet).2
      (ContinuousOn.integrableOn_compact
      (((isCompact_closedBall _ _).inter_right I.isClosed_range).of_isClosed_subset hC
        inter_subset_left) fun w hw ↦ ?_)).integrableOn.congr_fun (fun w hw ↦ ?_)
      ((isOpen_extChartAt_preimage' x isOpen_ball).measurableSet_extChartAt_target_inter I x))⟩
  · simpa only [(extChartAt I x).right_inv (hD hw.1)] using
      (Manifold.continuousWithinAt_chartDensity_of_mem_source I
        ((extChartAt I x).map_target (hD hw.1)) (hc _ hw.2)).mono fun _ hv ↦ by exact hv.1.2
  by_cases hK' : (extChartAt I x).symm w ∈ K
  · rw [indicator_of_mem]
    exact ⟨⟨ball_subset_closedBall ((extChartAt I x).right_inv hw.1 ▸ hw.2.2),
      extChartAt_target_subset_range x hw.1⟩, hK'⟩
  · rw [indicator_of_notMem fun h ↦ by exact hK' h.2]
    exact ((Manifold.chartDensity_eq_zero_iff I hw.1).2 (hρK _ hK')).symm

/-- A density vanishing off a compact `K`, whose chart density at each point
of `K` is continuous at the centre within the model range, is integrable. -/
lemma Manifold.densityIntegrable_of_continuousWithinAt [T2Space M]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {K : Set M}
    (hK : IsCompact K) (hρK : ∀ x ∉ K, ρ x = 0)
    (hc : ∀ x ∈ K, ContinuousWithinAt (Manifold.chartDensity I ρ x) (range I)
      (extChartAt I x x)) :
    Manifold.DensityIntegrable I ρ := by
  choose V hVo hxV hVs hVi using
    Manifold.exists_integrableOn_chartDensity_of_continuousWithinAt I hK.isClosed hρK hc
  obtain ⟨t, -, hcov⟩ := hK.elim_nhds_subcover V fun x _ ↦ (hVo x).mem_nhds (hxV x)
  obtain ⟨P, hP, -, hPV⟩ := Manifold.exists_isChartPartition_of_subset I (t := (t : Set M))
    t.countable_toSet (fun x _ ↦ hVo x) (fun x _ ↦ hVs x) subset_rfl
    fun x _ ↦ (isOpen_biUnion fun y _ ↦ hVo y).measurableSet_extChartAt_target_inter I x
  exact ⟨((t : Set M), P), hP.mono I (N := ∅)
      (fun x hx ↦ Or.inl (hcov (by_contra fun h ↦ hx (hρK x h)))) (fun _ ↦ by simp),
    fun x hx ↦ (hVi x).mono_set (inter_subset_inter_right _ (preimage_mono (hPV x hx))),
    Summable.of_finite⟩

end Positivity

/-!
## D. A point mass
-/

/-- `ℝ` is a line over itself. -/
local instance : Fact (finrank ℝ ℝ = 1) := ⟨finrank_self ℝ⟩

/-- A counterexample: on `ℝ`, the density `ρ x b = |det b|` at `x = 0` and `0` elsewhere is
nonnegative, integrable and nonzero at `0`, and `h • ρ` integrates to `0` for every function `h`.
So continuity of the chart density cannot be dropped from `Manifold.densityIntegral_pos`. -/
lemma Manifold.exists_densityIntegral_smul_eq_zero_of_ne_zero :
    ∃ ρ : Π x : ℝ, Module.AbsDensity ℝ (TangentSpace 𝓘(ℝ, ℝ) x) ℝ (Fin 1),
      (∀ x b, 0 ≤ ρ x b) ∧ Manifold.DensityIntegrable 𝓘(ℝ, ℝ) ρ ∧ ρ 0 ≠ 0 ∧
        ∀ h : ℝ → ℝ, Manifold.densityIntegral 𝓘(ℝ, ℝ) (fun x ↦ h x • ρ x) = 0 := by
  set e : Basis (Fin 1) ℝ ℝ := Basis.singleton (Fin 1) ℝ
  set ρ : Π x : ℝ, Module.AbsDensity ℝ (TangentSpace 𝓘(ℝ, ℝ) x) ℝ (Fin 1) :=
    fun x ↦ if x = 0 then Module.Density.ofBasis e 1 else 0 with hρdef
  have hN : ∀ x₀ : ℝ, Measure.addHaar ((extChartAt 𝓘(ℝ, ℝ) x₀).target ∩
      (extChartAt 𝓘(ℝ, ℝ) x₀).symm ⁻¹' ({0} : Set ℝ)) = 0 := fun x₀ ↦ by
    rw [extChartAt_model_space_eq_id]
    simp
  have hz : ∀ x ∉ ({0} : Set ℝ), ρ x = 0 := fun x hx ↦
    ite_eq_right (Set.mem_singleton_iff.not.1 hx)
  refine ⟨ρ, fun x b ↦ ?_, ?_, ?_, fun h ↦ ?_⟩
  · by_cases hx : x = 0
    · simp only [hρdef, hx, ↓reduceIte]
      exact (smul_nonneg (abs_nonneg (e.det b)) zero_le_one).trans_eq
        (Module.Density.ofBasis_apply (χ := MulChar.abs ℝ) e (1 : ℝ) b).symm
    · simp [hρdef, hx]
  · exact (Manifold.densityIntegrable_zero 𝓘(ℝ, ℝ)).congr 𝓘(ℝ, ℝ) hN fun x hx ↦ (hz x hx).symm
  · intro h0
    have h1 := DFunLike.congr_fun h0 ⇑e
    simp only [hρdef, ↓reduceIte] at h1
    exact one_ne_zero ((Module.Density.ofBasis_apply_self (χ := MulChar.abs ℝ) e (1 : ℝ)).symm.trans
      h1)
  · rw [Manifold.densityIntegral_congr 𝓘(ℝ, ℝ) (ρ := fun x ↦ h x • ρ x) (ρ' := 0) hN
      fun x hx ↦ by rw [hz x hx]; exact smul_zero (h x)]
    exact Manifold.densityIntegral_zero 𝓘(ℝ, ℝ)
