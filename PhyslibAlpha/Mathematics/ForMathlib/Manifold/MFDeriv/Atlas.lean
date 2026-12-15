/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Derivatives read in charts

The extension `e.extend I` of a chart `e` of the maximal `C^n` atlas, `1 ≤ n`, has invertible
manifold derivative at every point of its source, as the preferred charts do
(`isInvertible_mfderiv_extChartAt`).

## i. Overview

A manifold derivative of a map into a normed space is the
derivative, within the model range, of the map read through the inverse preferred chart. A map
with tangent map `f'` at `p`, read in the extended charts at any `x₀` and `y₀` whose sources
contain `p` and `f p`, has derivative
`tangentCoordChange I' (f p) y₀ (f p) ∘ f' ∘ tangentCoordChange I x₀ p p` within `range I`.

**Implementation notes**

In `HasMFDerivAt.hasFDerivWithinAt_extChartAt_comp` the tangent map is a continuous linear map of
the models, so the statement involves no `TangentSpace`: two maps with the same value and the
same tangent map at `p` have the same derivative in every pair of fixed charts.

## ii. Key results

* `OpenPartialHomeomorph.isInvertible_mfderiv_extend`: charts of the maximal atlas have invertible
  derivative.
* `HasMFDerivAt.hasFDerivWithinAt_comp_extChartAt_symm`: a manifold derivative into a normed space
  is a derivative in the chart; no `IsManifold` hypothesis is needed.
* `HasMFDerivAt.hasFDerivWithinAt_extChartAt_comp`: the derivative of a map read in a fixed pair
  of extended charts.

## iii. Table of contents

- A. Derivatives read in charts

## iv. References

* `Mathlib.Geometry.Manifold.ContMDiff.Atlas`
* `Mathlib.Geometry.Manifold.MFDeriv.Atlas`
* `Mathlib.Geometry.Manifold.VectorBundle.Tangent`
-/

/-!
## A. Derivatives read in charts
-/

@[expose] public section

open Set Filter
open scoped Manifold Topology ContDiff

section Preferred

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A chart of the maximal atlas has invertible derivative: `isInvertible_mfderiv_extChartAt`
for the maximal atlas. -/
lemma OpenPartialHomeomorph.isInvertible_mfderiv_extend {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I n M)
    {x : M} (hx : x ∈ e.source) : (mfderiv I 𝓘(𝕜, E) (e.extend I) x).IsInvertible := by
  have he1 := StructureGroupoid.maximalAtlas_mono (contDiffGroupoid_le hn) he
  have hmd : e.MDifferentiable I I :=
    ⟨fun y hy ↦ (mdifferentiableAt_of_mem_maximalAtlas he1 hy).mdifferentiableWithinAt,
      fun z hz ↦ (mdifferentiableAt_symm_of_mem_maximalAtlas he1 hz).mdifferentiableWithinAt⟩
  rw [OpenPartialHomeomorph.extend_coe, ((I.hasMFDerivAt (x := e x)).comp x
    (hmd.mdifferentiableAt hx).hasMFDerivAt).mfderiv]
  exact ⟨hmd.mfderiv hx, rfl⟩

variable {I}

/-- A manifold derivative into a normed space is a derivative in the chart: the reading
`f ∘ (extChartAt I x).symm` has derivative `f'` within `range I` at the chart image of `x`. -/
lemma HasMFDerivAt.hasFDerivWithinAt_comp_extChartAt_symm {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {x : M} {f' : E →L[𝕜] F}
    (hf : HasMFDerivAt I 𝓘(𝕜, F) f x f') :
    HasFDerivWithinAt (f ∘ (extChartAt I x).symm) f' (Set.range I) (extChartAt I x x) :=
  hf.2

end Preferred

section Fixed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I 1 M] [IsManifold I' 1 M']

/-- The derivative of a map read in fixed extended charts: the chain rule through the
coordinate changes of the charts at `x₀` and `y₀` to the preferred charts at `p` and `f p`. -/
lemma HasMFDerivAt.hasFDerivWithinAt_extChartAt_comp {f : M → M'} {p x₀ : M} {y₀ : M'}
    {f' : E →L[𝕜] E'} (hf : HasMFDerivAt I I' f p f') (hp : p ∈ (chartAt H x₀).source)
    (hq : f p ∈ (chartAt H' y₀).source) :
    HasFDerivWithinAt (extChartAt I' y₀ ∘ f ∘ (extChartAt I x₀).symm)
      (tangentCoordChange I' (f p) y₀ (f p) ∘L f' ∘L tangentCoordChange I x₀ p p)
      (range I) (extChartAt I x₀ p) := by
  have hp' : p ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hq' : f p ∈ (extChartAt I' y₀).source := by rwa [extChartAt_source]
  have h₁ : HasFDerivWithinAt (writtenInExtChartAt I I' p f) f' (range I)
      ((extChartAt I p ∘ (extChartAt I x₀).symm) (extChartAt I x₀ p)) := by
    rw [Function.comp_apply, (extChartAt I x₀).left_inv hp']
    exact hf.2
  have h₂ : HasFDerivWithinAt (extChartAt I' y₀ ∘ (extChartAt I' (f p)).symm)
      (tangentCoordChange I' (f p) y₀ (f p)) (range I')
      ((writtenInExtChartAt I I' p f ∘ extChartAt I p ∘ (extChartAt I x₀).symm)
        (extChartAt I x₀ p)) := by
    rw [Function.comp_apply, Function.comp_apply, (extChartAt I x₀).left_inv hp',
      writtenInExtChartAt, Function.comp_apply, Function.comp_apply,
      (extChartAt I p).left_inv (mem_extChartAt_source p)]
    exact hasFDerivWithinAt_tangentCoordChange ⟨mem_extChartAt_source (f p), hq'⟩
  refine (h₂.comp _ (h₁.comp _
    (hasFDerivWithinAt_tangentCoordChange ⟨hp', mem_extChartAt_source p⟩) fun _ _ ↦ ⟨_, rfl⟩)
    fun _ _ ↦ ⟨_, rfl⟩).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [(map_extChartAt_symm_nhdsWithin_range' hp').le
      (inter_mem (extChartAt_source_mem_nhds (I := I) p) (hf.1.preimage_mem_nhds
        (extChartAt_source_mem_nhds (I := I') (f p))))] with w hw
    simp only [Function.comp_apply, writtenInExtChartAt, (extChartAt I p).left_inv hw.1,
      (extChartAt I' (f p)).left_inv hw.2]
  · simp only [Function.comp_apply, writtenInExtChartAt, (extChartAt I x₀).left_inv hp',
      (extChartAt I p).left_inv (mem_extChartAt_source p),
      (extChartAt I' (f p)).left_inv (mem_extChartAt_source (f p))]

end Fixed
