/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# The charts of an open subset

An open subset `U` of a charted space is charted by the restrictions of the ambient charts
(`TopologicalSpace.Opens.instChartedSpace`).

## i. Overview

Mathlib records the source of these restrictions;
this file reads their target and inverse through the ambient chart as well.

## ii. Key results

* `OpenPartialHomeomorph.subtypeRestr_target`: the target of the restriction of a partial
  homeomorphism to an open subset.
* `TopologicalSpace.Opens.chartAt_source_eq`, `TopologicalSpace.Opens.chartAt_target_eq`,
  `TopologicalSpace.Opens.coe_chartAt_symm`: the chart of `U` at `a`, read through the ambient
  chart at `a`.
* `StructureGroupoid.subtypeRestr_mem_maximalAtlas_of_mem_maximalAtlas`: the restriction of a chart
  of the maximal atlas lies in the maximal atlas of the open subset, with no `HasGroupoid`
  instance.

## iii. Table of contents

- A. The charts of an open subset

## iv. References

* `Mathlib.Geometry.Manifold.HasGroupoid`
-/

/-!
## A. The charts of an open subset
-/

@[expose] public section

open Set TopologicalSpace

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The target of the restriction of a chart to an open subset: the ambient target, cut by the
points whose ambient preimage lies in the subset. -/
lemma subtypeRestr_target (e : OpenPartialHomeomorph X Y) {s : Opens X} (hs : Nonempty s) :
    (e.subtypeRestr hs).target = e.target ∩ e.symm ⁻¹' s := by
  simp only [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
    Opens.openPartialHomeomorphSubtypeCoe_target]

end OpenPartialHomeomorph

namespace TopologicalSpace.Opens

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace Y X]
variable (Y) (U : Opens X) (a : U)

/-- The source of the chart of an open subset is the preimage of the ambient source. -/
lemma chartAt_source_eq : (chartAt Y a).source = Subtype.val ⁻¹' (chartAt Y (a : X)).source :=
  (chartAt Y (a : X)).subtypeRestr_source _

/-- The target of the chart of an open subset is the ambient target, cut by the subset. -/
lemma chartAt_target_eq :
    (chartAt Y a).target = (chartAt Y (a : X)).target ∩ (chartAt Y (a : X)).symm ⁻¹' (U : Set X) :=
  (chartAt Y (a : X)).subtypeRestr_target _

/-- The inverse of the chart of an open subset is the ambient inverse. -/
lemma coe_chartAt_symm {w : Y} (hw : w ∈ (chartAt Y a).target) :
    ((chartAt Y a).symm w : X) = (chartAt Y (a : X)).symm w :=
  (chartAt Y (a : X)).subtypeRestr_symm_apply _ hw

/-- The cut an open subset makes in the ambient chart target is open. -/
lemma isOpen_chartAt_target_inter_symm_preimage :
    IsOpen ((chartAt Y (a : X)).target ∩ (chartAt Y (a : X)).symm ⁻¹' (U : Set X)) :=
  (chartAt Y (a : X)).isOpen_inter_preimage_symm U.2

end TopologicalSpace.Opens

section MaximalAtlas

variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Restricting a chart of the maximal atlas to an open subset** gives a chart of the maximal
atlas of the subset. This generalizes `StructureGroupoid.subtypeRestr_mem_maximalAtlas`, which asks
`e ∈ atlas H M` and `HasGroupoid M G`. -/
lemma StructureGroupoid.subtypeRestr_mem_maximalAtlas_of_mem_maximalAtlas
    {G : StructureGroupoid H} [ClosedUnderRestriction G] {e : OpenPartialHomeomorph M H}
    (he : e ∈ G.maximalAtlas M) {s : Opens M} (hs : Nonempty s) :
    e.subtypeRestr hs ∈ G.maximalAtlas s := by
  intro e' he'
  obtain ⟨x, rfl⟩ := Opens.chart_eq hs he'
  exact ⟨G.mem_of_eqOnSource (closedUnderRestriction'
      (G.compatible_of_mem_maximalAtlas_left (x := (x : M)) he)
      (e.isOpen_inter_preimage_symm s.2)) (e.subtypeRestr_symm_trans_subtypeRestr hs _),
    G.mem_of_eqOnSource (closedUnderRestriction'
      (G.compatible_of_mem_maximalAtlas_right (x := (x : M)) he)
      ((chartAt H (x : M)).isOpen_inter_preimage_symm s.2))
      ((chartAt H (x : M)).subtypeRestr_symm_trans_subtypeRestr hs e)⟩

end MaximalAtlas
