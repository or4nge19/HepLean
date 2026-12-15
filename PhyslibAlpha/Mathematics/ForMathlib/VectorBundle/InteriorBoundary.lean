/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.VerticalLift
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Interior points of the total space of a fibre bundle

A point of the total space of a fibre bundle whose model fibre is a normed space is an interior
point exactly when its base point is: in the charts of the total space the fibre coordinate ranges
over the whole model fibre.

## i. Overview

Hence the total space over a boundaryless base is boundaryless.

## ii. Key results

* `Bundle.isInteriorPoint_totalSpace_iff`

## iii. Table of contents

- A. Interior points of the total space of a fibre bundle

## iv. References

* `Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary`
-/

/-!
## A. Interior points of the total space of a fibre bundle
-/

public section

open Bundle Set
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- A vector-space fibre adds no boundary to the total space. -/
lemma Bundle.isInteriorPoint_totalSpace_iff (v : TotalSpace F V) :
    (I.prod 𝓘(𝕜, F)).IsInteriorPoint v ↔ I.IsInteriorPoint v.proj := by
  rw [ModelWithCorners.IsInteriorPoint, extChartAt_totalSpace_apply
    (mem_baseSet_trivializationAt F V v.proj)]
  rw [modelWithCorners_prod_coe, Set.range_prodMap, interior_prod_eq]
  simp only [modelWithCornersSelf_coe, range_id, interior_univ, mem_prod, mem_univ,
    and_true, ModelWithCorners.IsInteriorPoint]

/-- A fibre bundle with vector-space model fibre over a boundaryless base is boundaryless. -/
instance Bundle.boundarylessManifold_totalSpace [BoundarylessManifold I M] :
    BoundarylessManifold (I.prod 𝓘(𝕜, F)) (TotalSpace F V) :=
  ⟨fun v ↦ (Bundle.isInteriorPoint_totalSpace_iff v).mpr BoundarylessManifold.isInteriorPoint⟩

end
