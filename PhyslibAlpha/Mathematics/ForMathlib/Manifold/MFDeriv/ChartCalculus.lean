/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.Topology.LocallyConstant.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tangent

/-!
# Differentiation in extended charts

## i. Overview

These lemmas describe composition in tangent coordinates, inverse-chart pullback,
constant vectors over a model space and the chart derivative of a map with zero derivative.

## ii. Key results

* `ContMDiffAt.contDiffWithinAt_comp_extChartAt_symm`
* `mpullbackWithin_extChartAt_symm_eq_inverse_apply`
* `ContMDiff.tangentBundle_model_space_mk_const`
* `hasFDerivWithinAt_range_comp_extChartAt_symm`

## iii. Table of contents

- A. Differentiation in extended charts

## iv. References

* `Mathlib.Analysis.Calculus.MeanValue`
* `Mathlib.Geometry.Manifold.ContMDiff.Atlas`
* `Mathlib.Geometry.Manifold.ContMDiff.NormedSpace`
-/

/-!
## A. Differentiation in extended charts
-/

@[expose] public section

section Chart

open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Local smoothness transports to any compatible chart, with derivatives within the model range. -/
lemma ContMDiffAt.contDiffWithinAt_comp_extChartAt_symm
    {n : ℕ∞ω} [IsManifold I n M] {f : M → F} {x₀ x : M}
    (hf : ContMDiffAt I 𝓘(𝕜, F) n f x) (hx : x ∈ (chartAt H x₀).source) :
    ContDiffWithinAt 𝕜 n (f ∘ (extChartAt I x₀).symm) (Set.range I) (extChartAt I x₀ x) := by
  have hx' : x ∈ (extChartAt I x₀).source := by
    simpa only [extChartAt_source] using hx
  exact (hf.comp_contMDiffWithinAt_of_eq
    (contMDiffWithinAt_extChartAt_symm_range x₀ ((extChartAt I x₀).map_source hx'))
    ((extChartAt I x₀).left_inv hx')).contDiffWithinAt

end Chart

section Composition

open Bundle Filter Set
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''} {M'' : Type*} [TopologicalSpace M'']
  [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- **Composition in tangent coordinates.** If `ϕ` is `C^m` read in the frames at `g x₀`, `h x₀`
and `ψ` is `C^m` read in the frames at `f x₀`, `g x₀`, then `ϕ ∘ ψ` is `C^m` read in the frames at
`f x₀`, `h x₀`, provided `g` is continuous at `x₀`. -/
lemma ContMDiffAt.clm_comp_inTangentCoordinates {f : N → M} {g : N → M'} {h : N → M''}
    {ϕ : N → E' →L[𝕜] E''} {ψ : N → E →L[𝕜] E'} {x₀ : N} {m : WithTop ℕ∞}
    (hg : ContinuousAt g x₀)
    (hϕ : ContMDiffAt J 𝓘(𝕜, E' →L[𝕜] E'') m (inTangentCoordinates I' I'' g h ϕ x₀) x₀)
    (hψ : ContMDiffAt J 𝓘(𝕜, E →L[𝕜] E') m (inTangentCoordinates I I' f g ψ x₀) x₀) :
    ContMDiffAt J 𝓘(𝕜, E →L[𝕜] E'') m
      (inTangentCoordinates I I'' f h (fun x => (ϕ x).comp (ψ x)) x₀) x₀ := by
  refine (hϕ.clm_comp hψ).congr_of_eventuallyEq ?_
  filter_upwards [hg.preimage_mem_nhds
    ((chartAt H' (g x₀)).open_source.mem_nhds (mem_chart_source H' (g x₀)))] with x hx
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  exact congrArg _ (congrArg (ϕ x)
    ((trivializationAt E' (TangentSpace I') (g x₀)).symmL_continuousLinearMapAt (R := 𝕜) hx _).symm)

end Composition

section Pullback

open Bundle Set
open scoped ContDiff Manifold Topology


variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : ℕ∞ω}

omit [IsManifold I 1 M] in
/-- On the chart source, Mathlib's pullback representative of a vector field is the inverse of the
within-derivative of the inverse chart applied to the field, both read in the model space. -/
lemma mpullbackWithin_extChartAt_symm_eq_inverse_apply (X : Π y : M, TangentSpace I y)
    {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) :
    VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm X (range I)
        (extChartAt I x₀ y) =
      (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm (range I) (extChartAt I x₀ y) :
        E →L[𝕜] E).inverse (X y) :=
  congrArg (fun z ↦ (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm (range I)
    (extChartAt I x₀ y) : E →L[𝕜] E).inverse (X z)) ((extChartAt I x₀).left_inv hy)

end Pullback

open Bundle
open scoped Manifold

section ModelTangent

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **A vector field of constant coefficient on a model space is as smooth as its base point**:
`x ↦ (f x, u) ∈ T F` is `C^n` with `f`, since every tangent trivialization of `T F` is the
identity on the fibre (`TangentBundle.continuousLinearMapAt_model_space`). Mathlib's
`contMDiff_tangentBundleModelSpaceHomeomorph_symm` reads its source as the model `ModelProd F F`
on its self-chart, not as `F × F`. -/
lemma ContMDiff.tangentBundle_model_space_mk_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞} {f : M → F}
    (hf : ContMDiff I 𝓘(𝕜, F) n f) (u : F) :
    ContMDiff I 𝓘(𝕜, F).tangent n (fun x ↦ (⟨f x, u⟩ : TangentBundle 𝓘(𝕜, F) F)) := fun x ↦
  Bundle.contMDiffAt_totalSpace_iff.2 ⟨hf x, contMDiffAt_const.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ((trivializationAt F (TangentSpace 𝓘(𝕜, F))
      (f x)).continuousLinearMapAt_apply_of_mem (R := 𝕜) (Set.mem_univ (f y)) u).symm.trans
        (DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_model_space (f x) (f y)) u))⟩

end ModelTangent

open Set Filter Function
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **In a chart, a map with vanishing `mfderiv` has derivative `0` within `range I`** at every
point of the chart target. -/
lemma hasFDerivWithinAt_range_comp_extChartAt_symm {f : M → F} {x₀ : M} {y : E}
    (hf : MDifferentiableAt I 𝓘(𝕜, F) f ((extChartAt I x₀).symm y))
    (hf' : mfderiv I 𝓘(𝕜, F) f ((extChartAt I x₀).symm y) = 0)
    (hy : y ∈ (extChartAt I x₀).target) :
    HasFDerivWithinAt (f ∘ (extChartAt I x₀).symm) (0 : E →L[𝕜] F) (range I) y :=
  (hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp ((hf' ▸ hf.hasMFDerivAt).comp_hasMFDerivWithinAt y
    (mdifferentiableWithinAt_extChartAt_symm hy).hasMFDerivWithinAt)).congr_fderiv
      (ContinuousLinearMap.zero_comp _)
