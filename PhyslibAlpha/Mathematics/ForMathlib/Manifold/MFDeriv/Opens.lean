/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Differentiability of maps into an open subset

The inclusion of an open submanifold detects differentiability.

## i. Overview

A map into an open subset `U` of a manifold is differentiable at a point iff its composition
with the inclusion is (`mdifferentiableAt_subtypeVal_comp_iff`), the differentiable analogue of
`ContMDiffAt.subtypeVal_comp_iff`; both are `ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff`.

For an open subset `U` of a normed space `V`, the inclusion read in charts is the identity near
every point (`TopologicalSpace.Opens.writtenInExtChartAt_val`), so its derivative is the
canonical identification `tangentSpaceCastModel` followed by the inverse of
`NormedSpace.fromTangentSpace` (`TopologicalSpace.Opens.mfderiv_val`).

## ii. Key results

* `mdifferentiableAt_subtypeVal_comp_iff`
* `writtenInExtChartAt_val`
* `mfderiv_val`

## iii. Table of contents

- A. Differentiability of maps into an open subset

## iv. References

* `Mathlib.Geometry.Manifold.MFDeriv.Basic`
* `Mathlib.Geometry.Manifold.MFDeriv.FDeriv`
* `Mathlib.Geometry.Manifold.ContMDiff.Constructions`
-/

/-!
## A. Differentiability of maps into an open subset
-/

public section

open TopologicalSpace Filter
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A map into an open subset is differentiable iff it is as a map into the manifold. -/
lemma mdifferentiableAt_subtypeVal_comp_iff (U : Opens M') (f : M → U) (x : M) :
    MDifferentiableAt I I' (Subtype.val ∘ f) x ↔ MDifferentiableAt I I' f x := by
  rw [← mdifferentiableWithinAt_univ, ← mdifferentiableWithinAt_univ]
  exact ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..

namespace TopologicalSpace.Opens

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] (U : Opens V)

/-- The inclusion of an open subset of a normed space, written in charts, is the identity near
every point. -/
lemma writtenInExtChartAt_val (x : U) :
    writtenInExtChartAt 𝓘(𝕜, V) 𝓘(𝕜, V) x (Subtype.val : U → V) =ᶠ[𝓝 (x : V)] id := by
  filter_upwards [U.chartAt_subtype_val_symm_eventuallyEq (H := V) (x := x)] with y hy
  exact hy.symm

/-- The inclusion of an open subset of a normed space has the identity derivative, read through
`tangentSpaceCastModel` and the inverse of `NormedSpace.fromTangentSpace`. -/
lemma mfderiv_val (x : U) :
    mfderiv 𝓘(𝕜, V) 𝓘(𝕜, V) (Subtype.val : U → V) x =
      ((tangentSpaceCastModel 𝓘(𝕜, V) x).trans (NormedSpace.fromTangentSpace (x : V)).symm :
        TangentSpace 𝓘(𝕜, V) x →L[𝕜] TangentSpace 𝓘(𝕜, V) (x : V)) := by
  have hd : MDifferentiableAt 𝓘(𝕜, V) 𝓘(𝕜, V) (Subtype.val : U → V) x :=
    (contMDiff_subtype_val (n := 1) x).mdifferentiableAt one_ne_zero
  rw [hd.mfderiv, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ,
    show (extChartAt 𝓘(𝕜, V) x) x = (x : V) from rfl,
    (U.writtenInExtChartAt_val x).fderiv_eq, fderiv_id]
  rfl

end TopologicalSpace.Opens
