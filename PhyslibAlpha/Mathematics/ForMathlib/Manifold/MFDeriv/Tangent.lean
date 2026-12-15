/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# The derivative in tangent coordinates is the chart derivative

On the chart domain, not only at its centre, `inTangentCoordinates I I' id f (mfderiv I I' f) x₀ x`
is the `fderivWithin (range I)` of `writtenInExtChartAt I I' x₀ f` at `extChartAt I x₀ x`; at the
centre this is `MDifferentiableAt.mfderiv`.

## i. Overview

The inverse of the chart at `x` has derivative
`tangentCoordChange I x w w` at `w`, the companion of `mfderiv_chartAt_eq_tangentCoordChange`.

## ii. Key results

* `inTangentCoordinates_mfderiv_eq_fderivWithin`: the derivative in tangent coordinates is the
  chart derivative.
* `mfderivWithin_extChartAt_symm`: the derivative of the inverse chart.

## iii. Table of contents

- A. The derivative in tangent coordinates is the chart derivative

## iv. References

* `Mathlib.Geometry.Manifold.MFDeriv.Tangent`
-/

/-!
## A. The derivative in tangent coordinates is the chart derivative
-/

@[expose] public section

open Set
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']

/-- On the chart domain, the derivative of `f` in tangent coordinates at `x₀` is the derivative
of `f` written in the extended charts at `x₀` and `f x₀`. -/
lemma inTangentCoordinates_mfderiv_eq_fderivWithin {f : M → M'} {x₀ x : M}
    (hx : x ∈ (chartAt H x₀).source) (hfx : f x ∈ (chartAt H' (f x₀)).source)
    (hf : MDifferentiableAt I I' f x) :
    inTangentCoordinates I I' id f (mfderiv I I' f) x₀ x =
      fderivWithin 𝕜 (writtenInExtChartAt I I' x₀ f) (range I) (extChartAt I x₀ x) := by
  have hx' : x ∈ (extChartAt I x₀).source := by simpa [extChartAt_source] using hx
  have hz := (extChartAt I x₀).map_source hx'
  have hsymm := mdifferentiableWithinAt_extChartAt_symm (I := I) hz
  have hleft : (extChartAt I x₀).symm (extChartAt I x₀ x) = x := (extChartAt I x₀).left_inv hx'
  have huniq := I.uniqueMDiffOn _ (extChartAt_target_subset_range x₀ hz)
  refine (inTangentCoordinates_eq_mfderiv_comp hx hfx).trans
    (.trans ?_ mfderivWithin_eq_fderivWithin)
  rw [writtenInExtChartAt, mfderiv_comp_mfderivWithin_of_eq (mdifferentiableAt_extChartAt hfx)
      ((hleft ▸ hf).comp_mdifferentiableWithinAt _ hsymm) huniq (congrArg f hleft),
    mfderiv_comp_mfderivWithin_of_eq (hleft ▸ hf) hsymm huniq hleft]
  rfl

/-- The inverse of the chart at `x` has derivative `tangentCoordChange I x w w` at
`w = (extChartAt I x).symm z`, within the model range. -/
lemma mfderivWithin_extChartAt_symm {x : M} {z : E} (hz : z ∈ (extChartAt I x).target) :
    mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) z =
      tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z) := by
  have hw : (extChartAt I x).symm z ∈ (extChartAt I x).source := (extChartAt I x).map_target hz
  have hS := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) hz
  rw [(hasMFDerivAt_extChartAt (I := I) (by rwa [← extChartAt_source (I := I)])).mfderiv,
    mfderiv_chartAt_eq_tangentCoordChange (by rwa [← extChartAt_source (I := I)])] at hS
  ext v
  exact (congrArg (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) z)
    ((tangentCoordChange_comp ⟨⟨hw, mem_extChartAt_source _⟩, hw⟩).trans
      (tangentCoordChange_self hw)).symm).trans (DFunLike.congr_fun hS _)
