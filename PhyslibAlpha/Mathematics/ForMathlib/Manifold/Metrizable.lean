/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.MetricSpace.Gluing
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IsManifold.Basic

/-!
# Metrizability and dimension of manifolds

* `isSigmaCompact_connectedComponent` uses a locally finite refinement of a cover by
  relatively compact open sets.

## i. Overview

Iterating stars of a compact set gives a clopen
  σ-compact neighbourhood of the set.
* `Manifold.metrizableSpace_of_paracompactSpace` metrizes the disjoint union of the
  connected components. Their number is arbitrary.
* `FiniteDimensional.of_sigmaCompactSpace_manifold` applies Baire's theorem in the
  interior of a chart and Riesz's theorem in the model space.

## ii. Key results

* `IsCompact.exists_isClopen_isSigmaCompact`
* `Manifold.paracompactSpace_iff_isSigmaCompact_connectedComponent`
* `Manifold.metrizableSpace_of_paracompactSpace`
* `FiniteDimensional.of_sigmaCompactSpace_manifold`

## iii. Table of contents

- A. Metrizability and dimension of manifolds

## iv. References

* `Mathlib.Geometry.Manifold.Metrizable`
* `Mathlib.Geometry.Manifold.IsManifold.ExtChartAt`
* `Mathlib.Topology.Baire.Lemmas`
-/

/-!
## A. Metrizability and dimension of manifolds
-/

public section

open Set Filter TopologicalSpace Topology
open scoped Manifold

/-- In a weakly locally compact paracompact space every compact set lies in a clopen
σ-compact set. No separation or local connectedness is needed. -/
lemma IsCompact.exists_isClopen_isSigmaCompact {X : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [ParacompactSpace X] {K : Set X} (hK : IsCompact K) :
    ∃ U, K ⊆ U ∧ IsClopen U ∧ IsSigmaCompact U := by
  choose L hL hx using fun x : X ↦ exists_compact_mem_nhds x
  obtain ⟨V, ho, hc, hf, hs⟩ := precise_refinement (fun x ↦ interior (L x))
    (fun _ ↦ isOpen_interior) (iUnion_eq_univ_iff.2 fun x ↦ ⟨x, mem_interior_iff_mem_nhds.2 (hx x)⟩)
  let F (A : Set X) := ⋃ i ∈ {i | (V i ∩ A).Nonempty}, L i
  let A (n : ℕ) := F^[n] K
  have hA : ∀ n, IsCompact (A n) := by
    intro n
    induction n with
    | zero => exact hK
    | succ n ih =>
      unfold A
      rw [Function.iterate_succ_apply']
      exact (hf.finite_nonempty_inter_compact ih).isCompact_biUnion (fun i _ ↦ hL i)
  let U := ⋃ n, A n
  have hV (i : X) (hi : (V i ∩ U).Nonempty) : V i ⊆ U := by
    obtain ⟨y, hy, hy'⟩ := hi
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy'
    have hi' : L i ⊆ F (A n) := by
      exact fun _ h ↦ mem_iUnion₂.2 ⟨i, ⟨y, hy, hn⟩, h⟩
    refine (hs i).trans (interior_subset.trans (hi'.trans ?_))
    have he : F (A n) = A (n + 1) := (Function.iterate_succ_apply' F n K).symm
    exact he.le.trans (subset_iUnion A _)
  refine ⟨U, subset_iUnion A 0, ⟨?_, ?_⟩, ⟨A, hA, rfl⟩⟩
  · refine isClosed_of_closure_subset fun x h ↦ ?_
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.1 hc x
    exact hV i (mem_closure_iff.1 h _ (ho i) hi) hi
  · refine isOpen_iff_mem_nhds.2 fun x h ↦ ?_
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.1 hc x
    exact mem_of_superset ((ho i).mem_nhds hi) (hV i ⟨x, hi, h⟩)

/-- Each connected component of a weakly locally compact paracompact space is σ-compact. -/
lemma isSigmaCompact_connectedComponent {X : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [ParacompactSpace X] (x : X) :
    IsSigmaCompact (connectedComponent x) := by
  obtain ⟨U, h, hU, hσ⟩ := (isCompact_singleton (x := x)).exists_isClopen_isSigmaCompact
  exact hσ.of_isClosed_subset isClosed_connectedComponent (hU.connectedComponent_subset (h rfl))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

include I

/-- A Hausdorff manifold with finite-dimensional real model and σ-compact connected
components is metrizable, even with uncountably many components. -/
lemma Manifold.metrizableSpace_of_isSigmaCompact_connectedComponent [FiniteDimensional ℝ E]
    [T2Space M] (h : ∀ x : M, IsSigmaCompact (connectedComponent x)) : MetrizableSpace M := by
  have := I.locallyPathConnectedSpace
  have := ChartedSpace.locallyConnectedSpace H M
  let f : M → ConnectedComponents M := (↑)
  have hopen (i : ConnectedComponents M) : IsOpen {x | f x = i} := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
    have he : {y | f y = f x} = connectedComponent x := connectedComponents_preimage_singleton
    rw [he]
    exact isOpen_connectedComponent
  have hm (i : ConnectedComponents M) : MetrizableSpace {x // f x = i} := by
    let U : Opens M := ⟨_, hopen i⟩
    have : SigmaCompactSpace U := by
      refine isSigmaCompact_iff_sigmaCompactSpace.1 ?_
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
      have he : (U : Set M) = connectedComponent x := connectedComponents_preimage_singleton
      rw [he]
      exact h x
    exact Manifold.metrizableSpace I U
  let := fun i ↦ metrizableSpaceMetric {x // f x = i}
  let : MetricSpace (Σ i, {x // f x = i}) := Metric.Sigma.metricSpace
  let e := (Equiv.sigmaFiberEquiv f).toHomeomorphOfContinuousOpen
    (continuous_sigma fun _ ↦ continuous_subtype_val)
    (isOpenMap_sigma.2 fun i ↦ (hopen i).isOpenMap_subtype_val)
  exact e.symm.isEmbedding.metrizableSpace

/-- On a finite-dimensional real Hausdorff manifold, paracompactness is exactly
σ-compactness of each connected component. -/
lemma Manifold.paracompactSpace_iff_isSigmaCompact_connectedComponent [FiniteDimensional ℝ E]
    [T2Space M] : ParacompactSpace M ↔ ∀ x : M, IsSigmaCompact (connectedComponent x) := by
  constructor
  · intro h
    have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    exact isSigmaCompact_connectedComponent
  · intro h
    have := Manifold.metrizableSpace_of_isSigmaCompact_connectedComponent I M h
    let := metrizableSpaceMetric M
    infer_instance

/-- A paracompact Hausdorff manifold with finite-dimensional real model is metrizable. -/
lemma Manifold.metrizableSpace_of_paracompactSpace [FiniteDimensional ℝ E]
    [T2Space M] [ParacompactSpace M] : MetrizableSpace M := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  exact Manifold.metrizableSpace_of_isSigmaCompact_connectedComponent I M
    isSigmaCompact_connectedComponent

/-- A nonempty Hausdorff σ-compact manifold over a real Baire normed space has finite
dimension. The model may have corners. Completeness of the model suffices for Baire. -/
lemma FiniteDimensional.of_sigmaCompactSpace_manifold [BaireSpace E] [T2Space M]
    [Nonempty M] [SigmaCompactSpace M] : FiniteDimensional ℝ E := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let V := interior (extChartAt I x).target
  have ho : IsOpen V := isOpen_interior
  have : Nonempty V := (interior_extChartAt_target_nonempty I x).coe_sort
  have := ho.baireSpace
  let g : V → M := fun y ↦ (extChartAt I x).symm y
  have hg : Continuous g := continuous_iff_continuousAt.2 fun y ↦
    (continuousAt_extChartAt_symm'' (interior_subset y.2)).comp continuous_subtype_val.continuousAt
  obtain ⟨K, hc, hcov⟩ := SigmaCompactSpace.exists_compact_covering (X := M)
  obtain ⟨n, y, hy⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n ↦ (hc n).isClosed.preimage hg) (by rw [← preimage_iUnion, hcov, preimage_univ])
  have hy' := (extChartAt I x).map_target (interior_subset y.2)
  have hn : K n ∈ 𝓝 (g y) := by
    have h := ho.isOpenEmbedding_subtypeVal.image_mem_nhds.2 (mem_interior_iff_mem_nhds.1 hy)
    have he : extChartAt I x (g y) = y := (extChartAt I x).right_inv (interior_subset y.2)
    rw [← he] at h
    filter_upwards [(continuousAt_extChartAt' hy').preimage_mem_nhds h,
      extChartAt_source_mem_nhds' hy'] with z hz hz'
    obtain ⟨u, hu, heq⟩ := hz
    have eu : g u = z := (congrArg (extChartAt I x).symm heq).trans
      ((extChartAt I x).left_inv hz')
    exact eu ▸ (hu : g u ∈ K n)
  obtain ⟨L, ⟨hL, hcL, -⟩, hsub⟩ := ((hc n).isCompact_isClosed_basis_nhds hn).mem_iff.1
    (extChartAt_source_mem_nhds' hy')
  have hci := hcL.image_of_continuousOn ((continuousOn_extChartAt x).mono hsub)
  have := hci.locallyCompactSpace_of_mem_nhds_of_addGroup
    (extChartAt_image_nhds_mem_nhds_of_mem_interior_range hy' (by
      rw [(extChartAt I x).right_inv (interior_subset y.2)]
      exact interior_mono (extChartAt_target_subset_range x) y.2) hL)
  exact FiniteDimensional.of_locallyCompactSpace ℝ
