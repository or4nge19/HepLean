/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.DensityNaturality
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.Inclusion

/-!
# Locality of the density integral

The density integral of a density `ρ` on `M` only sees the support of `ρ`.

## i. Overview

This file computes it
on an open subset containing the support, and in a single chart of the maximal atlas.

**Implementation notes**

The integral is read on a chosen chart partition, and is independent of the choice. A chart
partition of `U` is carried to `M` by the inclusion (`Manifold.IsChartPartition.image_subtypeVal`);
conversely the pieces of a chart partition of `M` inside `U` are Lindelöf and are re-cut by
countably many charts of `U` (`Manifold.IsChartPartition.exists_subtype`). No separation or
countability is asked of `M` or `U`. The single-chart formula is naturality along the inverse
chart, a partial diffeomorphism (`Manifold.densityIntegral_comp_partialDiffeomorph_of_subset`). A
dominating density on `M` is restricted to `U` before it is read on `U`
(`Manifold.DensityIntegrable.ite`).

## ii. Key results

* `Manifold.zeroExtendDensity` extends a density by zero from an open submanifold.
  `Manifold.densityIntegral_zeroExtendDensity` identifies the ambient and submanifold integrals.
* `Manifold.densityIntegrable_subtype_iff`, `Manifold.densityIntegral_subtype`: a density
  supported in an open `U` has the same integrability and the same integral on the manifold `U`
  (`TopologicalSpace.Opens.instChartedSpace`) as on `M`, the manifold form of
  `MeasureTheory.integral_subtype`.
  `DifferentialForm.densityIntegrable_orientedDensity_subtype_iff_and_densityIntegral_subtype` is
  the statement for top forms against an orientation.
* `Manifold.densityIntegral_eq_setIntegral_of_mem_maximalAtlas`: a density supported in the source
  of a chart `e` of the maximal atlas integrates over `(e.extend I).target` as its value on the
  chart frame of any basis `b`, against `b.addHaar`.
  `Manifold.densityIntegral_eq_sum_setIntegral_of_mem_maximalAtlas` does the same through finitely
  many charts and weights, and `DifferentialForm.densityIntegral_orientedDensity_eq_sum_setIntegral`
  for an oriented top form on positively oriented charts.
* `Manifold.DensityIntegrable.ite`: an integrable density restricted to a set measurable in every
  chart is integrable.
* `Manifold.DensityIntegrable.subtype`: an integrable density restricts to every open subset;
  `Manifold.DensityIntegrable.exists_subtype_dominating`: a density dominated by an integrable one
  is dominated on `U` by an integrable density on `U`.

## iii. Table of contents

- A. Locality of the density integral

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.4.
-/

/-!
## A. Locality of the density integral
-/

@[expose] public section

open Set Filter Module
open TopologicalSpace (Opens)
open scoped Manifold Topology

noncomputable section

section Opens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} {U : Opens M}

open MeasureTheory

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The reading of a set in the chart of an open subset at `x` is the reading of its image in the
ambient chart at `x`. -/
lemma TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage (x : U) {P : Set U}
    (hP : P ⊆ (extChartAt I x).source) :
    (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P =
      (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' (Subtype.val '' P) := by
  ext z
  refine ⟨fun hz ↦ ⟨?_, ?_⟩, fun hz ↦ ?_⟩
  · rw [extChartAt_target] at hz ⊢
    exact ⟨(chartAt H (x : M)).subtypeRestr_target_subset ⟨x⟩ hz.1.1, hz.1.2⟩
  · rw [mem_preimage, ← TopologicalSpace.Opens.val_extChartAt_symm x hz.1]
    exact mem_image_of_mem _ hz.2
  · obtain ⟨p, hp, hpz⟩ := hz.2
    have hz' : z = extChartAt I x p := by
      rw [← (extChartAt I (x : M)).right_inv hz.1, ← hpz]
      rfl
    rw [hz']
    exact ⟨(extChartAt I x).map_source (hP hp), by
      rw [mem_preimage, (extChartAt I x).left_inv (hP hp)]; exact hp⟩

omit [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- The chart density of the restriction of a density to an open subset is the ambient chart
density, on the chart target of the subset. -/
lemma Manifold.chartDensity_subtype [Zero W] [SMul ℝ W] [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) (x : U) {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    Manifold.chartDensity I (fun y : U ↦ ρ y) x z = Manifold.chartDensity I ρ x z := by
  unfold Manifold.chartDensity
  dsimp only
  rw [TopologicalSpace.Opens.tangentCoordChange_subtype_val (x := x) (z := (extChartAt I x).symm z)
      _ ((extChartAt_source I x) ▸ (extChartAt I x).map_target hz),
    TopologicalSpace.Opens.val_extChartAt_symm x hz]
  rfl

/-- **A chart partition of an open subset is one of the manifold**: centres and pieces carried by
the inclusion. -/
lemma Manifold.IsChartPartition.image_subtypeVal [IsManifold I 1 M] {s : Set U} {P : U → Set U}
    {A : Set U} (hP : Manifold.IsChartPartition I s P A) :
    Manifold.IsChartPartition I (Subtype.val '' s)
      (Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) fun _ ↦ ∅) (Subtype.val '' A) := by
  have hext : ∀ x : U, Function.extend Subtype.val (fun x ↦ Subtype.val '' P x)
      (fun _ ↦ (∅ : Set M)) (x : M) = Subtype.val '' P x :=
    fun x ↦ Subtype.val_injective.extend_apply _ _ x
  refine ⟨hP.1.image _, ?_, ?_, ?_, fun x₀ ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hext, ← TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage x (hP.2.2.1 x hx)]
    exact hP.2.1 x hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [hext]
    rintro _ ⟨p, hp, rfl⟩
    have h := hP.2.2.1 x hx hp
    rw [extChartAt_source, Opens.chartAt_source_eq] at h
    rw [extChartAt_source]
    exact h
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne
    simp only [Function.onFun, hext]
    exact (disjoint_image_iff Subtype.val_injective).2
      (hP.2.2.2.1 hx hx' fun h ↦ hne (congrArg _ h))
  · refine measure_mono_null (inter_subset_inter_right _ (preimage_mono
      (t := Subtype.val '' (A \ ⋃ x ∈ s, P x)) ?_)) ?_
    · rintro _ ⟨⟨a, ha, rfl⟩, hU⟩
      refine ⟨a, ⟨ha, fun h ↦ hU ?_⟩, rfl⟩
      obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨x, mem_image_of_mem _ hx, by rw [hext]; exact mem_image_of_mem _ hax⟩
    refine Manifold.addHaar_extChartAt_target_inter_eq_zero_of_forall_mem_nhds I
      fun y hy ↦ ?_
    obtain ⟨⟨u, hu, rfl⟩, -⟩ := hy
    refine ⟨(extChartAt I (u : M)).source ∩ U, inter_mem (extChartAt_source_mem_nhds _)
      (U.isOpen.mem_nhds u.2), Manifold.addHaar_extChartAt_target_inter_eq_zero I
        (inter_subset_left.trans inter_subset_left) ?_ x₀⟩
    refine measure_mono_null ?_ (measure_mono_null (inter_subset_inter_right _
      (preimage_mono (inter_subset_left (t := (extChartAt I u).source)))) (hP.2.2.2.2 u))
    rw [TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage u
      (inter_subset_right : (A \ ⋃ x ∈ s, P x) ∩ (extChartAt I u).source ⊆ _)]
    refine inter_subset_inter_right _ (preimage_mono ?_)
    rintro _ ⟨⟨hz, -⟩, ⟨a, ha, rfl⟩⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    rw [extChartAt_source, Opens.chartAt_source_eq]
    rw [extChartAt_source] at hz
    exact hz

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The reading of a preimage in the chart of `U` at `u` is the ambient reading of the set cut by
the chart domain and by `U`. -/
lemma TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage_preimage (u : U)
    (B : Set M) :
    (extChartAt I u).target ∩ (extChartAt I u).symm ⁻¹' (Subtype.val ⁻¹' B) =
      (extChartAt I (u : M)).target ∩
        (extChartAt I (u : M)).symm ⁻¹' (B ∩ (extChartAt I (u : M)).source ∩ U) := by
  calc (extChartAt I u).target ∩ (extChartAt I u).symm ⁻¹' (Subtype.val ⁻¹' B)
      = (extChartAt I u).target ∩
          (extChartAt I u).symm ⁻¹' (Subtype.val ⁻¹' B ∩ (extChartAt I u).source) := by
        ext z
        exact ⟨fun h ↦ ⟨h.1, h.2, (extChartAt I u).map_target h.1⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
    _ = (extChartAt I (u : M)).target ∩ (extChartAt I (u : M)).symm ⁻¹'
          (Subtype.val '' (Subtype.val ⁻¹' B ∩ (extChartAt I u).source)) :=
        TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage u inter_subset_right
    _ = _ := by
        rw [extChartAt_source, extChartAt_source, Opens.chartAt_source_eq, ← preimage_inter,
          image_preimage_eq_inter_range, Subtype.range_coe_subtype]
        rfl

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ W] in
/-- On a piece inside the chart of `U` at `x`, measurable there, the chart density of the
restriction is integrable iff the ambient chart density is integrable on the image of the piece. -/
lemma Manifold.integrableOn_chartDensity_subtype_iff [SMul ℝ W] [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)]
    [MeasurableSpace E] (μ : Measure E)
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) (x : U)
    {P : Set U} (hP : P ⊆ (extChartAt I x).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P)) :
    IntegrableOn (Manifold.chartDensity I (fun y : U ↦ ρ y) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P) μ ↔
      IntegrableOn (Manifold.chartDensity I ρ x)
        ((extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' (Subtype.val '' P)) μ := by
  rw [← TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage x hP]
  exact integrableOn_congr_fun (fun z hz ↦ Manifold.chartDensity_subtype ρ x hz.1) hm

omit [MeasurableSpace E] [BorelSpace E] in
/-- On a piece inside the chart of `U` at `x`, measurable there, the chart integral of the
restriction is the ambient chart integral over the image of the piece. -/
lemma Manifold.setIntegral_chartDensity_subtype [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    [MeasurableSpace E] (μ : Measure E)
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) (x : U)
    {P : Set U} (hP : P ⊆ (extChartAt I x).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P)) :
    ∫ z in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P,
        Manifold.chartDensity I (fun y : U ↦ ρ y) x z ∂μ =
      ∫ z in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' (Subtype.val '' P),
        Manifold.chartDensity I ρ x z ∂μ := by
  rw [← TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage x hP]
  exact setIntegral_congr_fun hm fun z hz ↦ Manifold.chartDensity_subtype ρ x hz.1

/-- **Chart partitions of an open subset from those of the manifold**: the part in `U` of a set
covered by a chart partition of `M` has a chart partition of `U`. Countably many charts of `U`
cover the Lindelöf chart domains of the partition inside `U`. -/
lemma Manifold.IsChartPartition.exists_subtype [IsManifold I 1 M] {s : Set M} {P : M → Set M}
    {A : Set M} (hP : Manifold.IsChartPartition I s P A) :
    ∃ t : Set U, ∃ Q : U → Set U, Manifold.IsChartPartition I t Q (Subtype.val ⁻¹' A) := by
  obtain ⟨t, ht, htK, hKt⟩ := (hP.1.isLindelof_biUnion fun x _ ↦ Manifold.isLindelof_of_subset I
    (Manifold.isLindelof_extChartAt_source I x)
    (inter_subset_left : (extChartAt I x).source ∩ U ⊆ _)).elim_nhds_subcover
    (fun y ↦ (extChartAt I y).source) fun y _ ↦ extChartAt_source_mem_nhds y
  have hS : (Subtype.val ⁻¹' (⋃ x ∈ s, P x) : Set U) ⊆
      ⋃ u ∈ (Subtype.val ⁻¹' t : Set U), (extChartAt I u).source := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hKt (mem_iUnion₂.2 ⟨x, hx, hP.2.2.1 x hx hzx, z.2⟩))
    obtain ⟨x', -, -, hyU⟩ := mem_iUnion₂.1 (htK y hy)
    refine mem_iUnion₂.2 ⟨⟨y, hyU⟩, hy, ?_⟩
    rw [extChartAt_source, Opens.chartAt_source_eq]
    rw [extChartAt_source] at hzy
    exact hzy
  have hm : ∀ u ∈ (Subtype.val ⁻¹' t : Set U), MeasurableSet ((extChartAt I u).target ∩
      (extChartAt I u).symm ⁻¹' (Subtype.val ⁻¹' ⋃ x ∈ s, P x)) := fun u _ ↦ by
    rw [TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage_preimage, preimage_inter,
      inter_inter_distrib_left]
    refine MeasurableSet.inter ?_ (U.isOpen.measurableSet_extChartAt_target_inter I u)
    rw [preimage_inter, inter_inter_distrib_left, preimage_iUnion₂, inter_iUnion₂]
    exact (MeasurableSet.biUnion hP.1 fun x hx ↦ Manifold.measurableSet_extChartAt_target_inter I
      (hP.2.2.1 x hx) (hP.2.1 x hx) u).inter
      ((isOpen_extChartAt_source (u : M)).measurableSet_extChartAt_target_inter I u)
  obtain ⟨Q, hQ, -⟩ := Manifold.exists_isChartPartition I (ht.preimage Subtype.val_injective) hS hm
  refine ⟨Subtype.val ⁻¹' t, Q, hQ.mono I (N := Subtype.val ⁻¹' (A \ ⋃ x ∈ s, P x))
    (fun z hz ↦ (em ((z : M) ∈ ⋃ x ∈ s, P x)).elim Or.inl fun h ↦ Or.inr ⟨hz, h⟩)
    fun u ↦ ?_⟩
  rw [TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage_preimage]
  exact measure_mono_null (inter_subset_inter_right _ (preimage_mono
    (inter_subset_left.trans inter_subset_left))) (hP.2.2.2.2 u)

/-- **Pieces over an open subset**: for a chart partition of the support of the restriction of `ρ`
to `U`, the pieces are integrable with summable norms iff their images in `M` are, and then the
two sums of chart integrals agree. -/
lemma Manifold.integrableOn_and_tsum_chartDensity_subtype [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] (μ : Measure E)
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n))
    {s : Set U} {P : U → Set U} (hP : Manifold.IsChartPartition I s P {x : U | ρ x ≠ 0}) :
    (((∀ x ∈ s, IntegrableOn (Manifold.chartDensity I (fun y : U ↦ ρ y) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x) μ) ∧
      Summable fun x : s ↦ ∫ z in (extChartAt I (x : U)).target ∩
        (extChartAt I (x : U)).symm ⁻¹' P x, ‖Manifold.chartDensity I (fun y : U ↦ ρ y) x z‖ ∂μ) ↔
      ((∀ y ∈ Subtype.val '' s, IntegrableOn (Manifold.chartDensity I ρ y)
        ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹'
          Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) (fun _ ↦ ∅) y) μ) ∧
      Summable fun y : Subtype.val '' s ↦ ∫ z in (extChartAt I (y : M)).target ∩
        (extChartAt I (y : M)).symm ⁻¹'
          Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) (fun _ ↦ ∅) y,
        ‖Manifold.chartDensity I ρ y z‖ ∂μ)) ∧
      ∑' y : Subtype.val '' s, ∫ z in (extChartAt I (y : M)).target ∩
        (extChartAt I (y : M)).symm ⁻¹'
          Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) (fun _ ↦ ∅) y,
        Manifold.chartDensity I ρ y z ∂μ =
      ∑' x : s, ∫ z in (extChartAt I (x : U)).target ∩ (extChartAt I (x : U)).symm ⁻¹' P x,
        Manifold.chartDensity I (fun y : U ↦ ρ y) x z ∂μ := by
  have hext : ∀ x : U, Function.extend Subtype.val (fun x ↦ Subtype.val '' P x)
      (fun _ ↦ (∅ : Set M)) (x : M) = Subtype.val '' P x :=
    fun x ↦ Subtype.val_injective.extend_apply _ _ x
  have hI : ∀ x ∈ s, (IntegrableOn (Manifold.chartDensity I (fun y : U ↦ ρ y) x)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x) μ ↔
        IntegrableOn (Manifold.chartDensity I ρ x) ((extChartAt I (x : M)).target ∩
          (extChartAt I (x : M)).symm ⁻¹'
            Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) (fun _ ↦ ∅) x) μ) :=
    fun x hx ↦ by
      rw [hext]
      exact Manifold.integrableOn_chartDensity_subtype_iff μ ρ x (hP.2.2.1 x hx) (hP.2.1 x hx)
  have hN : ∀ x ∈ s, ∫ z in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹'
      Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) (fun _ ↦ ∅) (x : M),
        ‖Manifold.chartDensity I ρ x z‖ ∂μ = ∫ z in (extChartAt I x).target ∩
          (extChartAt I x).symm ⁻¹' P x, ‖Manifold.chartDensity I (fun y : U ↦ ρ y) x z‖ ∂μ :=
    fun x hx ↦ by
      rw [hext, ← TopologicalSpace.Opens.extChartAt_target_inter_symm_preimage x (hP.2.2.1 x hx)]
      exact setIntegral_congr_fun (hP.2.1 x hx) fun z hz ↦
        congrArg norm (Manifold.chartDensity_subtype ρ x hz.1).symm
  have hE : ∀ x ∈ s, ∫ z in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹'
      Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) (fun _ ↦ ∅) (x : M),
        Manifold.chartDensity I ρ x z ∂μ = ∫ z in (extChartAt I x).target ∩
          (extChartAt I x).symm ⁻¹' P x, Manifold.chartDensity I (fun y : U ↦ ρ y) x z ∂μ :=
    fun x hx ↦ by
      rw [hext]
      exact (Manifold.setIntegral_chartDensity_subtype μ ρ x (hP.2.2.1 x hx) (hP.2.1 x hx)).symm
  refine ⟨and_congr ⟨fun h y hy ↦ ?_, fun h x hx ↦ (hI x hx).2 (h x (mem_image_of_mem _ hx))⟩ ?_,
    (tsum_image (fun p : M ↦ ∫ z in (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹'
      Function.extend Subtype.val (fun x ↦ Subtype.val '' P x) (fun _ ↦ ∅) p,
        Manifold.chartDensity I ρ p z ∂μ) Subtype.val_injective.injOn).trans
      (tsum_congr fun x ↦ hE x x.2)⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    exact (hI x hx).1 (h x hx)
  · rw [← (Equiv.Set.imageOfInjOn Subtype.val s Subtype.val_injective.injOn).summable_iff]
    exact summable_congr fun x ↦ (hN x x.2).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The support of the restriction of a section to an open subset containing its support, carried
by the inclusion, is its support. -/
lemma Manifold.image_subtypeVal_support {Y : M → Type*} [∀ x, Zero (Y x)] {ρ : Π x, Y x}
    (hρU : ∀ x, ρ x ≠ 0 → x ∈ U) :
    Subtype.val '' {x : U | ρ x ≠ 0} = {x | ρ x ≠ 0} :=
  Subset.antisymm (image_subset_iff.2 fun _ hx ↦ hx) fun x hx ↦ ⟨⟨x, hρU x hx⟩, hx, rfl⟩

/-- **Integrability over an open subset**: a density supported in an open `U` is integrable on the
manifold `U` iff it is integrable on `M`. -/
lemma Manifold.densityIntegrable_subtype_iff [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} (hρU : ∀ x, ρ x ≠ 0 → x ∈ U) :
    Manifold.DensityIntegrable I (fun x : U ↦ ρ x) ↔ Manifold.DensityIntegrable I ρ := by
  refine ⟨fun ⟨⟨s, P⟩, hP, hint, hsum⟩ ↦ ?_, fun hi ↦ ?_⟩
  · obtain ⟨hint', hsum'⟩ := ((Manifold.integrableOn_and_tsum_chartDensity_subtype _ ρ hP).1.1
      ⟨hint, hsum⟩)
    exact ⟨(_, _), (Manifold.image_subtypeVal_support hρU) ▸ hP.image_subtypeVal, hint', hsum'⟩
  · obtain ⟨t, Q, hQ⟩ := hi.choose_spec.1.exists_subtype (U := U)
    exact ⟨(t, Q), hQ, ((Manifold.integrableOn_and_tsum_chartDensity_subtype _ ρ hQ).1.2
      ((Manifold.densityIntegrable_iff I
        ((Manifold.image_subtypeVal_support hρU) ▸ hQ.image_subtypeVal)).1 hi)).1,
      ((Manifold.integrableOn_and_tsum_chartDensity_subtype _ ρ hQ).1.2
      ((Manifold.densityIntegrable_iff I
        ((Manifold.image_subtypeVal_support hρU) ▸ hQ.image_subtypeVal)).1 hi)).2⟩

/-- **The density integral over an open subset**: a density supported in an open `U` has the same
integral on the manifold `U` as on `M`. -/
lemma Manifold.densityIntegral_subtype [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} (hρU : ∀ x, ρ x ≠ 0 → x ∈ U) :
    Manifold.densityIntegral I (fun x : U ↦ ρ x) = Manifold.densityIntegral I ρ := by
  by_cases hi : Manifold.DensityIntegrable I (fun x : U ↦ ρ x)
  · rw [Manifold.densityIntegral_eq_tsum I ((Manifold.densityIntegrable_subtype_iff hρU).1 hi)
      ((Manifold.image_subtypeVal_support hρU) ▸ hi.choose_spec.1.image_subtypeVal),
      (Manifold.integrableOn_and_tsum_chartDensity_subtype _ ρ hi.choose_spec.1).2,
      Manifold.densityIntegral_eq_tsum I (ρ := fun x : U ↦ ρ x) hi hi.choose_spec.1]
  · unfold Manifold.densityIntegral
    rw [dite_eq_right hi, dite_eq_right ((Manifold.densityIntegrable_subtype_iff hρU).not.1 hi)]

section ZeroExtension

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open Classical in
/-- Extend a density on an open submanifold by zero in every fibre outside it. -/
def Manifold.zeroExtendDensity (I : ModelWithCorners ℝ E H) (U : Opens M)
    (ρ : Π x : U, Module.AbsDensity ℝ (TangentSpace I x) F (Fin n)) (x : M) :
    Module.AbsDensity ℝ (TangentSpace I x) F (Fin n) :=
  if hx : x ∈ U then ρ ⟨x, hx⟩ else 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The extension agrees with the given density on the open submanifold. -/
@[simp]
lemma Manifold.zeroExtendDensity_apply_coe
    (ρ : Π x : U, Module.AbsDensity ℝ (TangentSpace I x) F (Fin n)) (x : U) :
    Manifold.zeroExtendDensity I U ρ x = ρ x := by
  unfold Manifold.zeroExtendDensity
  exact dite_eq_left x.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The extension vanishes outside the open submanifold. -/
@[simp]
lemma Manifold.zeroExtendDensity_of_notMem
    (ρ : Π x : U, Module.AbsDensity ℝ (TangentSpace I x) F (Fin n)) {x : M} (hx : x ∉ U) :
    Manifold.zeroExtendDensity I U ρ x = 0 := by
  unfold Manifold.zeroExtendDensity
  exact dite_eq_right hx

variable [IsManifold I 1 M] [Fact (finrank ℝ E = n)]

/-- Extension by zero preserves and reflects integrability. -/
@[simp]
lemma Manifold.densityIntegrable_zeroExtendDensity_iff
    (ρ : Π x : U, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) :
    Manifold.DensityIntegrable I (Manifold.zeroExtendDensity I U ρ) ↔
      Manifold.DensityIntegrable I ρ := by
  rw [← Manifold.densityIntegrable_subtype_iff (U := U) (ρ := Manifold.zeroExtendDensity I U ρ)
    (fun _ h ↦ of_not_not fun hx ↦ h (Manifold.zeroExtendDensity_of_notMem ρ hx))]
  simp only [Manifold.zeroExtendDensity_apply_coe]

/-- The integral of the extension by zero is the integral on the open submanifold,
including when the integral is defined to be zero for lack of integrability. -/
@[simp]
lemma Manifold.densityIntegral_zeroExtendDensity
    (ρ : Π x : U, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) :
    Manifold.densityIntegral I (Manifold.zeroExtendDensity I U ρ) =
      Manifold.densityIntegral I ρ := by
  rw [← Manifold.densityIntegral_subtype (U := U) (ρ := Manifold.zeroExtendDensity I U ρ)
    (fun _ h ↦ of_not_not fun hx ↦ h (Manifold.zeroExtendDensity_of_notMem ρ hx))]
  simp only [Manifold.zeroExtendDensity_apply_coe]

end ZeroExtension

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open Classical in
/-- Extending an oriented density from an open set by zero amounts to cutting down the
form. Only the values of the pointwise orientations on the open set have to agree. -/
lemma DifferentialForm.zeroExtendDensity_orientedDensity
    (o : U → Orientation ℝ E (Fin n)) (ω : M → Orientation ℝ E (Fin n))
    (hω : ∀ x : U, ω x = o x)
    (τ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) :
    Manifold.zeroExtendDensity I U
      (DifferentialForm.orientedDensity I o (fun x : U ↦ τ x)) =
        DifferentialForm.orientedDensity I ω (fun x ↦ if x ∈ U then τ x else 0) := by
  funext x
  by_cases hx : x ∈ U
  · refine (Manifold.zeroExtendDensity_apply_coe _ (⟨x, hx⟩ : U)).trans ?_
    rw [DifferentialForm.orientedDensity_eq_ofOrientation, ite_eq_left hx]
    exact congrArg (fun ξ : Orientation ℝ E (Fin n) ↦
      Module.Density.ofOrientation ξ (τ x).toAlternatingMap) (hω ⟨x, hx⟩).symm
  · rw [Manifold.zeroExtendDensity_of_notMem _ hx,
      DifferentialForm.orientedDensity_eq_ofOrientation, ite_eq_right hx]
    exact (Module.Density.ofOrientation_zero (ω x)).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a form vanishing off the open set, extending the oriented density recovers the
ambient density for every extension of the pointwise orientations. -/
lemma DifferentialForm.zeroExtendDensity_orientedDensity_of_eq_zero
    (o : U → Orientation ℝ E (Fin n)) (ω : M → Orientation ℝ E (Fin n))
    (hω : ∀ x : U, ω x = o x)
    (τ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x)
    (hτ : ∀ x ∉ U, τ x = 0) :
    Manifold.zeroExtendDensity I U
      (DifferentialForm.orientedDensity I o (fun x : U ↦ τ x)) =
        DifferentialForm.orientedDensity I ω τ := by
  classical
  rw [DifferentialForm.zeroExtendDensity_orientedDensity o ω hω τ]
  exact congrArg (DifferentialForm.orientedDensity I ω)
    (funext fun x ↦ by by_cases hx : x ∈ U <;> simp [hx, hτ])

end Opens

section MaximalAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}

open MeasureTheory Function

/-- **The density integral in one chart of the maximal atlas**: a density supported in the source
of a chart `e` of the maximal atlas integrates over the chart target as its value on the chart
frame of any basis `b`, against `b.addHaar`. -/
lemma Manifold.densityIntegral_eq_setIntegral_of_mem_maximalAtlas [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M)
    (hs : {x | ρ x ≠ 0} ⊆ e.source) (b : Module.Basis (Fin n) ℝ E) :
    Manifold.densityIntegral I ρ = ∫ y in (e.extend I).target,
      ρ ((e.extend I).symm y)
        (⇑(fderivWithin ℝ (extChartAt I ((e.extend I).symm y) ∘ (e.extend I).symm) (range I) y) ∘
          ⇑b) ∂b.addHaar := by
  classical
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · rw [Manifold.densityIntegral_of_isEmpty, e.extend_target_eq_image_source,
      eq_empty_of_isEmpty e.source, image_empty, Measure.restrict_empty, integral_zero_measure]
  set Φ : PartialDiffeomorph I I H M 1 :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas he
      contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas he }
  set σ : Π z : H, Module.AbsDensity ℝ (TangentSpace I z) W (Fin n) :=
    fun z ↦ if z ∈ Φ.source then (ρ (Φ z)).comap (mfderiv I I Φ z).toLinearMap else 0
  calc Manifold.densityIntegral I ρ = Manifold.densityIntegral I σ :=
        (Manifold.densityIntegral_comp_partialDiffeomorph_of_subset one_ne_zero Φ hs).symm
    _ = ∫ y in (extChartAt I (chartAt H x x)).target,
          Manifold.chartDensity I σ (chartAt H x x) y
            ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar :=
        Manifold.densityIntegral_eq_setIntegral I fun z _ ↦ by simp [chartAt_self_eq]
    _ = ∫ y in range I, σ (I.symm y) (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
            ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
        rw [(by simp [chartAt_self_eq] : (extChartAt I (chartAt H x x)).target = range I)]
        refine setIntegral_congr_fun I.isClosed_range.measurableSet fun y _ ↦ ?_
        unfold Manifold.chartDensity
        exact congrArg ⇑(σ (I.symm y)) (funext fun i ↦
          tangentCoordChange_self (I := I) (mem_extChartAt_source (I.symm y)))
    _ = ∫ y in (e.extend I).target, σ (I.symm y)
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
            ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar :=
        (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero I.isClosed_range.measurableSet
          (f := fun y ↦ σ (I.symm y) (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))
          e.extend_target_subset_range fun y hy ↦ (DFunLike.congr_fun (ite_eq_right fun h ↦ hy.2 (by
            rw [e.extend_target]
            exact ⟨h, hy.1⟩)) _).trans (Module.Density.zero_apply _))
    _ = ∫ y in (e.extend I).target, σ (I.symm y) b ∂b.addHaar :=
        (Module.Basis.setIntegral_addHaar_eq_of_abs_det (ρ := fun y ↦ σ (I.symm y)) _ b _).symm
    _ = _ := by
        refine setIntegral_congr_fun (by
          rw [e.extend_target]
          exact (e.open_target.preimage I.continuous_symm).measurableSet.inter
            I.isClosed_range.measurableSet) fun y hy ↦ ?_
        rw [e.extend_target] at hy
        refine ((DFunLike.congr_fun (ite_eq_left hy.1) _).trans
          (Module.Density.comap_apply _ _ _)).trans ?_
        rw [ContinuousLinearMap.coe_coe, (Φ.mdifferentiableAt one_ne_zero hy.1).mfderiv,
          extChartAt_self_apply, I.right_inv hy.2]
        rfl

/-- **The density integral through finitely many charts**: weights supported in the chart
sources, summing to `1` where the density is nonzero and with integrable pieces, split the
integral into chart integrals against any basis. -/
lemma Manifold.densityIntegral_eq_sum_setIntegral_of_mem_maximalAtlas [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {ι : Type*} (s : Finset ι) {e : ι → OpenPartialHomeomorph M H}
    (he : ∀ i ∈ s, e i ∈ IsManifold.maximalAtlas I 1 M) {χ : ι → M → ℝ}
    (hχ : ∀ i ∈ s, support (χ i) ⊆ (e i).source) (h1 : ∀ x, ρ x ≠ 0 → ∑ i ∈ s, χ i x = 1)
    (hi : ∀ i ∈ s, Manifold.DensityIntegrable I fun x ↦ χ i x • ρ x)
    (b : Module.Basis (Fin n) ℝ E) :
    Manifold.densityIntegral I ρ = ∑ i ∈ s, ∫ y in ((e i).extend I).target,
      χ i (((e i).extend I).symm y) • ρ (((e i).extend I).symm y)
        (⇑(fderivWithin ℝ (extChartAt I (((e i).extend I).symm y) ∘ ((e i).extend I).symm)
          (range I) y) ∘ ⇑b) ∂b.addHaar :=
  calc Manifold.densityIntegral I ρ =
        Manifold.densityIntegral I (fun x ↦ ∑ i ∈ s, χ i x • ρ x) :=
      congrArg (Manifold.densityIntegral I) (funext fun x ↦ by
        by_cases h : ρ x = 0
        · simp [h]
        · rw [← Finset.sum_smul, h1 x h, one_smul])
    _ = ∑ i ∈ s, Manifold.densityIntegral I (fun x ↦ χ i x • ρ x) :=
      (Manifold.densityIntegrable_finset_sum_and_densityIntegral_finset_sum I s hi).2
    _ = _ := Finset.sum_congr rfl fun i hi ↦
      Manifold.densityIntegral_eq_setIntegral_of_mem_maximalAtlas I (he i hi)
        (fun x hx ↦ hχ i hi (mem_support.2 fun h0 ↦ hx (by simp [h0]))) b

/-- **The integral of an oriented top form through charts**: on charts positive for `o` where
the weight is nonzero, the chart integrands carry no frame sign. -/
lemma DifferentialForm.densityIntegral_orientedDensity_eq_sum_setIntegral [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)]
    {σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x}
    {o : M → Orientation ℝ E (Fin n)} {ι : Type*} (s : Finset ι)
    {e : ι → OpenPartialHomeomorph M H} (he : ∀ i ∈ s, e i ∈ IsManifold.maximalAtlas I 1 M)
    {χ : ι → M → ℝ} (hχ : ∀ i ∈ s, support (χ i) ⊆ (e i).source)
    (h1 : ∀ x, σ x ≠ 0 → ∑ i ∈ s, χ i x = 1)
    (hi : ∀ i ∈ s, Manifold.DensityIntegrable I
      (DifferentialForm.orientedDensity I o fun x ↦ χ i x • σ x))
    (b : Module.Basis (Fin n) ℝ E)
    (ho : ∀ i ∈ s, ∀ y ∈ ((e i).extend I).target, χ i (((e i).extend I).symm y) ≠ 0 →
      (o (((e i).extend I).symm y)).frameSign
        (⇑(fderivWithin ℝ (extChartAt I (((e i).extend I).symm y) ∘ ((e i).extend I).symm)
          (range I) y) ∘ ⇑b) = 1) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o σ) =
      ∑ i ∈ s, ∫ y in ((e i).extend I).target,
        χ i (((e i).extend I).symm y) • σ (((e i).extend I).symm y)
          (⇑(fderivWithin ℝ (extChartAt I (((e i).extend I).symm y) ∘ ((e i).extend I).symm)
            (range I) y) ∘ ⇑b) ∂b.addHaar := by
  rw [Manifold.densityIntegral_eq_sum_setIntegral_of_mem_maximalAtlas I
    (ρ := DifferentialForm.orientedDensity I o σ) s he hχ
    (fun x hx ↦ h1 x fun h0 ↦ hx (Module.Density.ext fun v ↦ by simp [h0]))
    (fun i hi' ↦ (congrArg (Manifold.DensityIntegrable I) (funext fun x ↦
      Module.Density.ext fun v ↦ by
        rw [DifferentialForm.orientedDensity_apply, Module.Density.smul_apply,
          DifferentialForm.orientedDensity_apply, ContinuousAlternatingMap.smul_apply]
        exact smul_comm ((o x).frameSign v) (χ i x) (σ x v))).mp (hi i hi'))
    b]
  refine Finset.sum_congr rfl fun i hi' ↦ setIntegral_congr_fun (by
    rw [(e i).extend_target]
    exact ((e i).open_target.preimage I.continuous_symm).measurableSet.inter
      I.isClosed_range.measurableSet) fun y hy ↦ ?_
  by_cases h0 : χ i (((e i).extend I).symm y) = 0
  · rw [h0, zero_smul, zero_smul]
  · exact congrArg (χ i _ • ·) ((DifferentialForm.orientedDensity_apply _ _ _ _ _).trans
      ((congrArg (· • _) (ho i hi' y hy h0)).trans (one_smul ℝ _)))

end MaximalAtlas

section Domination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} [Fact (finrank ℝ E = n)]

open MeasureTheory Function

/-- **The integral of a top form over an open subset**: a form `τ` on `U` agreeing with a top
form `σ` vanishing off `U` has the same integrability and integral against the restricted
orientation. -/
lemma DifferentialForm.densityIntegrable_orientedDensity_subtype_iff_and_densityIntegral_subtype
    (U : TopologicalSpace.Opens M) (o : M → Orientation ℝ E (Fin n))
    {σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x}
    {τ : Π x : U, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial U W x}
    (hτ : ∀ x : U, τ x = σ x) (hσ : ∀ x ∉ U, σ x = 0) :
    (Manifold.DensityIntegrable I (DifferentialForm.orientedDensity I (fun x : U ↦ o x) τ) ↔
      Manifold.DensityIntegrable I (DifferentialForm.orientedDensity I o σ)) ∧
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I (fun x : U ↦ o x) τ) =
      Manifold.densityIntegral I (DifferentialForm.orientedDensity I o σ) := by
  obtain rfl : τ = fun x ↦ (σ x : TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial U W x) :=
    funext hτ
  have hU : ∀ x, DifferentialForm.orientedDensity I o σ x ≠ 0 → x ∈ U := fun x ↦
    Not.imp_symm fun hx ↦ Module.Density.ext fun b ↦ by simp [hσ x hx]
  exact ⟨Manifold.densityIntegrable_subtype_iff (ρ := DifferentialForm.orientedDensity I o σ) hU,
    Manifold.densityIntegral_subtype (ρ := DifferentialForm.orientedDensity I o σ) hU⟩

open Classical in
/-- **Restriction to a chart-measurable set**: an integrable density restricted to a set `V`
measurable in every chart is integrable, on the chart partition of the density. -/
lemma Manifold.DensityIntegrable.ite
    {ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ₀) {V : Set M}
    (hV : ∀ x, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V)) :
    Manifold.DensityIntegrable I (fun x ↦ if x ∈ V then ρ₀ x else 0) := by
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := hi
  have hread : ∀ c z, Manifold.chartDensity I (fun x ↦ if x ∈ V then ρ₀ x else 0) c z =
      if (extChartAt I c).symm z ∈ V then Manifold.chartDensity I ρ₀ c z else 0 :=
    fun c z ↦ by
      by_cases hz : (extChartAt I c).symm z ∈ V
      · rw [ite_eq_left hz]
        exact DFunLike.congr_fun (ite_eq_left hz) _
      · rw [ite_eq_right hz]
        exact (DFunLike.congr_fun (ite_eq_right hz) _).trans (Module.Density.zero_apply _)
  have hint' : ∀ c ∈ s, IntegrableOn
      (Manifold.chartDensity I (fun x ↦ if x ∈ V then ρ₀ x else 0) c)
      ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' P c)
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := fun c hc ↦
    ((hint c hc).indicator (hV c)).congr_fun (fun z hz ↦ by
        rw [hread c z, indicator_apply]
        by_cases hzV : (extChartAt I c).symm z ∈ V
        · rw [ite_eq_left hzV, ite_eq_left ⟨hz.1, hzV⟩]
        · rw [ite_eq_right hzV, ite_eq_right fun h ↦ hzV h.2]) (hP.2.1 c hc)
  exact ⟨(s, P), hP.mono I (fun x hx ↦ Or.inl fun h0 ↦ hx (by simp only [h0, ite_self]))
      (N := ∅) (fun _ ↦ by simp), hint',
    Summable.of_nonneg_of_le (fun c ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun c ↦ setIntegral_mono_on (hint' c c.2).norm (hint c c.2).norm (hP.2.1 c c.2)
        fun z _ ↦ by
          rw [hread c z]
          split_ifs
          exacts [le_rfl, by simp]) hsum⟩

/-- **An integrable density restricts to an integrable density on every open subset.** -/
lemma Manifold.DensityIntegrable.subtype
    {ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ₀) (U : TopologicalSpace.Opens M) :
    Manifold.DensityIntegrable I (fun x : U ↦ ρ₀ x) := by
  classical
  exact (congrArg (Manifold.DensityIntegrable I)
    (funext fun x : U ↦ ite_eq_left (t := ρ₀ x) (e := 0) x.2)).mp
      ((Manifold.densityIntegrable_subtype_iff (ρ := fun x ↦ if x ∈ U then ρ₀ x else 0)
        fun x h ↦ of_not_not fun hx ↦ h (ite_eq_right hx)).2
          (hi.ite I (IsOpen.measurableSet_extChartAt_target_inter I U.isOpen)))

/-- **A dominated density restricts with a dominating integrable density on an open subset**: the
restriction of the dominating density (`Manifold.DensityIntegrable.subtype`). -/
lemma Manifold.DensityIntegrable.exists_subtype_dominating
    {ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ₀)
    (U : TopologicalSpace.Opens M) {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {σ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W' (Fin n)} {C : ℝ}
    (hdom : ∀ x b, ‖σ x b‖ ≤ C * ‖ρ₀ x b‖) :
    ∃ ρ : Π x : U, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n),
      Manifold.DensityIntegrable I ρ ∧ ∀ (x : U) b, ‖σ x b‖ ≤ C * ‖ρ x b‖ :=
  ⟨fun x ↦ ρ₀ x, hi.subtype I U, fun x ↦ hdom x⟩

end Domination
