/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.Pullback

/-!
# Differentiability of the chart representative of a vector field

On a `C²` manifold, at every point `z` of the target of the chart at `x₀`, not only at its centre,
the chart representative of a vector field `V` is differentiable within `range I` at `z` iff `V`
is differentiable at `(extChartAt I x₀).symm z`
(`differentiableWithinAt_mpullbackWithin_extChartAt_symm_iff`).

## i. Overview

On the chart target the
representative is the reading of `V` in the tangent trivialization at `x₀`
(`mpullbackWithin_extChartAt_symm_eqOn`), and the class `2` of the manifold makes the tangent
bundle `C¹`, as `Bundle.Trivialization.mdifferentiableAt_section_iff` asks.

## ii. Key results

* `differentiableWithinAt_mpullbackWithin_extChartAt_symm_iff`

## iii. Table of contents

- A. Differentiability of the chart representative of a vector field

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable`
-/

/-!
## A. Differentiability of the chart representative of a vector field
-/

@[expose] public section

open Bundle Set Filter
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- The chart representative of a vector field is differentiable within `range I` at a point of the
chart target iff the field is differentiable at the corresponding point of the manifold. -/
lemma differentiableWithinAt_mpullbackWithin_extChartAt_symm_iff
    {V : Π y : M, TangentSpace I y} {x₀ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    DifferentiableWithinAt 𝕜
        (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm V (range I)) (range I) z ↔
      MDifferentiableAt I (I.prod 𝓘(𝕜, E)) (fun y ↦ TotalSpace.mk' E y (V y))
        ((extChartAt I x₀).symm z) := by
  have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa [extChartAt_source (I := I)] using (extChartAt I x₀).map_target hz
  rw [(trivializationAt E (TangentSpace I) x₀).mdifferentiableAt_section_iff I V
      (by simpa [TangentBundle.trivializationAt_baseSet] using hy),
    mdifferentiableAt_iff_source_of_mem_source hy, (extChartAt I x₀).right_inv hz,
    mdifferentiableWithinAt_iff_differentiableWithinAt]
  exact ((mpullbackWithin_extChartAt_symm_eqOn I V x₀).eventuallyEq_of_mem
    (extChartAt_target_mem_nhdsWithin_of_mem hz)).differentiableWithinAt_iff
      (mpullbackWithin_extChartAt_symm_eqOn I V x₀ hz)
