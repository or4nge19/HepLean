/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Extended charts: embeddings and coordinate changes of the maximal atlas

`extChartAt I x`, restricted to its source, is a topological embedding into the model vector
space: the chart is a homeomorphism onto its target and the model with corners is a closed
embedding.

## i. Overview

Hence every subset of a chart domain is Hausdorff, with no `T2Space M`.

The coordinate changes between charts of the maximal atlas, read within `range I` as
`tangentCoordChange` reads those of the preferred charts, compose, depend continuously on the
point and are invertible at every class `n ≥ 1`.

## ii. Key results

* `isEmbedding_restrict_extChartAt`, `ModelWithCorners.t2Space_of_subset_source`: the embedding,
  and Hausdorffness of the subsets of a chart domain.
* `ModelWithCorners.fderivWithin_extend_comp_extend_symm_comp`: the chain rule for coordinate
  changes of the maximal atlas.
* `ModelWithCorners.continuousOn_fderivWithin_extend_comp_extend_symm`,
  `ModelWithCorners.isInvertible_fderivWithin_extend_comp_extend_symm`,
  `ModelWithCorners.det_fderivWithin_extend_comp_extend_symm_ne_zero`: continuity and invertibility
  on the overlap of the two sources.

## iii. Table of contents

- A. Extended charts

## iv. References

* `Mathlib.Geometry.Manifold.IsManifold.ExtChartAt`
-/

/-!
## A. Extended charts
-/

@[expose] public section

open Set Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The extended chart at `x`, restricted to its source, is an embedding into the model vector
space. -/
lemma isEmbedding_restrict_extChartAt (x : M) :
    IsEmbedding ((extChartAt I x).source.domRestrict (extChartAt I x)) := by
  rw [extChartAt_source]
  exact (I.isClosedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal).comp
    (chartAt H x).toHomeomorphSourceTarget.isEmbedding

include I in
/-- **Every subset of a chart domain is Hausdorff**, with no `T2Space M`: the source of a partial
homeomorphism into the model embeds in the model vector space through `I`, and so does every
subset of it (the chart domain itself at `hs := subset_rfl`). -/
lemma ModelWithCorners.t2Space_of_subset_source {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X H) {s : Set X} (hs : s ⊆ e.source) : T2Space s :=
  (((I.isClosedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal).comp
    e.toHomeomorphSourceTarget.isEmbedding).comp (IsEmbedding.inclusion hs)).t2Space

variable {I} in
/-- The inverse extended chart sends its target into the chart source. -/
lemma extChartAt_symm_mem_chart_source {x : M} {y : E} (hy : y ∈ (extChartAt I x).target) :
    (extChartAt I x).symm y ∈ (chartAt H x).source := by
  rw [← extChartAt_source (I := I)]
  exact (extChartAt I x).map_target hy

section CoordChange

open IsManifold

variable {I} {n : WithTop ℕ∞} {e e' e'' : OpenPartialHomeomorph M H}

/-- **The chain rule for coordinate changes** between charts of the maximal atlas, at a point of
the three sources: `tangentCoordChange_comp` beyond the preferred charts. -/
lemma ModelWithCorners.fderivWithin_extend_comp_extend_symm_comp (hn : n ≠ 0)
    (he : e ∈ maximalAtlas I n M) (he' : e' ∈ maximalAtlas I n M)
    (he'' : e'' ∈ maximalAtlas I n M) {x : M} (hx : x ∈ e.source ∩ e'.source ∩ e''.source)
    (v : E) :
    fderivWithin 𝕜 (e''.extend I ∘ (e'.extend I).symm) (range I) (e'.extend I x)
        (fderivWithin 𝕜 (e'.extend I ∘ (e.extend I).symm) (range I) (e.extend I x) v) =
      fderivWithin 𝕜 (e''.extend I ∘ (e.extend I).symm) (range I) (e.extend I x) v := by
  obtain ⟨⟨hxe, hxe'⟩, hxe''⟩ := hx
  rw [fderivWithin_fderivWithin, Filter.EventuallyEq.fderivWithin_eq]
  · filter_upwards [nhdsWithin_le_nhds (e.extend_preimage_mem_nhds (I := I) hxe
      (e'.extend_source_mem_nhds (I := I) hxe'))] with y hy
    simp_rw [Function.comp_apply, (e'.extend I).left_inv hy]
  · simp_rw [Function.comp_apply, e.extend_left_inv hxe, e'.extend_left_inv hxe']
  · exact (I.contDiffWithinAt_extendCoordChange' he' he'' hxe' hxe'').differentiableWithinAt hn
  · exact (I.contDiffWithinAt_extendCoordChange' he he' hxe hxe').differentiableWithinAt hn
  · exact fun _ _ ↦ mem_range_self _
  · exact I.uniqueDiffWithinAt_image
  · rw [Function.comp_apply, e.extend_left_inv hxe]

/-- The derivative of the coordinate change between two charts of the maximal atlas is continuous
on the overlap of their sources: `continuousOn_coordChange` of `tangentBundleCore` beyond the
atlas. -/
lemma ModelWithCorners.continuousOn_fderivWithin_extend_comp_extend_symm (hn : 1 ≤ n)
    (he : e ∈ maximalAtlas I n M) (he' : e' ∈ maximalAtlas I n M) :
    ContinuousOn
      (fun x ↦ fderivWithin 𝕜 (e'.extend I ∘ (e.extend I).symm) (range I) (e.extend I x))
      (e.source ∩ e'.source) :=
  ContinuousOn.comp (t := (I.extendCoordChange e e').source)
    (fun _ hy ↦ ((I.contDiffWithinAt_extendCoordChange he he' hy).fderivWithin_right (m := 0)
      I.uniqueDiffOn (by simpa using hn) (I.extendCoordChange_source.trans_subset
        (image_subset_range _ _) hy)).continuousWithinAt.mono
          (I.extendCoordChange_source.trans_subset (image_subset_range _ _)))
    (e.continuousOn_extend.mono (by rw [e.extend_source]; exact inter_subset_left))
    (mapsTo_iff_image_subset.2 (e.extend_image_source_inter (I := I) e').subset)

/-- The derivative of the coordinate change between two charts of the maximal atlas is invertible
on the overlap of their sources: `ModelWithCorners.isInvertible_fderivWithin_extendCoordChange`,
read within `range I`. -/
lemma ModelWithCorners.isInvertible_fderivWithin_extend_comp_extend_symm (hn : n ≠ 0)
    (he : e ∈ maximalAtlas I n M) (he' : e' ∈ maximalAtlas I n M) {x : M}
    (hx : x ∈ e.source ∩ e'.source) :
    (fderivWithin 𝕜 (e'.extend I ∘ (e.extend I).symm) (range I) (e.extend I x)).IsInvertible :=
  fderivWithin_subset (I.extendCoordChange_source.trans_subset (image_subset_range _ _))
    (I.uniqueDiffOn_extendCoordChange_source _ ((e.extend_image_source_inter (I := I) e') ▸
      mem_image_of_mem _ hx))
    ((I.contDiffWithinAt_extendCoordChange he he' ((e.extend_image_source_inter (I := I) e') ▸
      mem_image_of_mem _ hx)).differentiableWithinAt hn) ▸
    I.isInvertible_fderivWithin_extendCoordChange hn he he'
      ((e.extend_image_source_inter (I := I) e') ▸ mem_image_of_mem _ hx)

/-- The coordinate change between two charts of the maximal atlas has nonzero determinant on the
overlap of their sources. -/
lemma ModelWithCorners.det_fderivWithin_extend_comp_extend_symm_ne_zero (hn : n ≠ 0)
    (he : e ∈ maximalAtlas I n M) (he' : e' ∈ maximalAtlas I n M) {x : M}
    (hx : x ∈ e.source ∩ e'.source) :
    (fderivWithin 𝕜 (e'.extend I ∘ (e.extend I).symm) (range I) (e.extend I x)).det ≠ 0 := by
  obtain ⟨L, hL⟩ := I.isInvertible_fderivWithin_extend_comp_extend_symm hn he he' hx
  rw [← hL, ContinuousLinearMap.det]
  exact L.toLinearEquiv.isUnit_det'.ne_zero

end CoordChange
