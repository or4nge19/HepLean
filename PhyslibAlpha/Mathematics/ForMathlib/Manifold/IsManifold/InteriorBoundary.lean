/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The boundary of a manifold is chart-null

On a real finite-dimensional model, every chart reads the boundary `I.boundary M` of a manifold of
class `n ≠ 0` inside the frontier of the convex model range, which is null for every additive Haar
measure (`Convex.addHaar_frontier`).

## i. Overview

Since the convex model range lies in the closure of its
interior (`ModelWithCorners.range_subset_closure_interior`) and nonempty open sets have positive
Haar measure, every nonempty open set of such a manifold contains an interior point off any set
that is Haar-null in the charts at its points.

## ii. Key results

* `ModelWithCorners.addHaar_extChartAt_target_inter_preimage_boundary_eq_zero`: the boundary is
  Haar-null in every chart.
* `ModelWithCorners.exists_isInteriorPoint_notMem`: interior points off a chart-null set exist in
  every nonempty open set.

## iii. Table of contents

- A. The boundary of a manifold is chart-null

## iv. References

* `Mathlib.Analysis.Convex.Measure`
* `Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary`
-/

/-!
## A. The boundary of a manifold is chart-null
-/

@[expose] public section

open Set MeasureTheory
open scoped Topology

/-- The boundary of a manifold is chart-null: a chart reads it in the frontier of the convex
model range, which is Haar-null. -/
lemma ModelWithCorners.addHaar_extChartAt_target_inter_preimage_boundary_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞} [IsManifold I n M]
    (hn : n ≠ 0) (y : M) :
    μ ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' I.boundary M) = 0 := by
  refine measure_mono_null (fun z ⟨hz, hzb⟩ ↦ ?_) (Convex.addHaar_frontier μ I.convex_range)
  have hx : (extChartAt I y).symm z ∈ (chartAt H y).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I y).map_target hz
  have hb : extChartAt I y ((extChartAt I y).symm z) ∈ frontier (extChartAt I y).target :=
    (I.isBoundaryPoint_iff_of_mem_atlas hn (chart_mem_atlas H y) hx).1 hzb
  rw [(extChartAt I y).right_inv hz] at hb
  refine ⟨subset_closure (extChartAt_target_subset_range y hz), fun hint ↦ hb.2 ?_⟩
  exact mem_interior_iff_mem_nhds.2 ((nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)) ▸
    extChartAt_target_mem_nhdsWithin_of_mem hz)

/-- Every nonempty open set holds an interior point off a chart-null set: the model range lies
in the closure of its interior, which meets the chart reading of the open set in a set of positive
Haar measure, while the set and the boundary are null in the chart. -/
lemma ModelWithCorners.exists_isInteriorPoint_notMem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞} [IsManifold I n M]
    (hn : n ≠ 0) {u : Set M} (hu : IsOpen u) (hne : u.Nonempty) {N : Set M}
    (hN : ∀ y ∈ u, μ ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' N) = 0) :
    ∃ y ∈ u, I.IsInteriorPoint y ∧ y ∉ N := by
  obtain ⟨y₁, hy₁⟩ := hne
  obtain ⟨O₁, hO₁s, hO₁o, hzO₁⟩ := _root_.mem_nhds_iff.1
    (extChartAt_preimage_mem_nhds (I := I) (hu.mem_nhds hy₁))
  obtain ⟨O₂, hO₂o, hzO₂, hO₂s⟩ := mem_nhdsWithin.1 (extChartAt_target_mem_nhdsWithin (I := I) y₁)
  have hpos : 0 < μ (O₁ ∩ O₂ ∩ interior (range I)) :=
    ((hO₁o.inter hO₂o).inter isOpen_interior).measure_pos μ
      (mem_closure_iff.1 (I.range_subset_closure_interior
        (extChartAt_target_subset_range y₁ (mem_extChartAt_target y₁))) _ (hO₁o.inter hO₂o)
        ⟨hzO₁, hzO₂⟩)
  by_contra hcon
  push Not at hcon
  refine hpos.ne' (measure_mono_null (fun z hz ↦ ?_) (measure_union_null (hN y₁ hy₁)
    (I.addHaar_extChartAt_target_inter_preimage_boundary_eq_zero μ hn y₁)))
  rcases I.isInteriorPoint_or_isBoundaryPoint ((extChartAt I y₁).symm z) with h | h
  · exact Or.inl ⟨hO₂s ⟨hz.1.2, interior_subset hz.2⟩,
      hcon _ (hO₁s hz.1.1) h⟩
  · exact Or.inr ⟨hO₂s ⟨hz.1.2, interior_subset hz.2⟩, h⟩
