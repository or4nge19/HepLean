/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.VerticalLift

/-!
# Derivative of a fibrewise linear map

## i. Overview

A map over the identity which acts by a fixed linear map in preferred coordinates
has a block diagonal tangent map.

## ii. Key results

* `Bundle.hasMFDerivAt_of_fiberwise`
* `Bundle.mfderiv_of_fiberwise`

## iii. Table of contents

- A. Derivative of a fibrewise linear map

## iv. References

* `Mathlib.Geometry.Manifold.MFDeriv.Basic`
* `Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable`
-/

/-!
## A. Derivative of a fibrewise linear map
-/

@[expose] public section

noncomputable section

open Bundle Set

open scoped Manifold Topology ContDiff

variable {𝕜 : Type*} {B : Type*} {F : Type*} {E : B → Type*}
variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [FiberBundle F E]

section Morphism

variable {F' : Type*} {E' : B → Type*}
variable [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [TopologicalSpace (TotalSpace F' E')] [∀ x, TopologicalSpace (E' x)]
  [FiberBundle F' E']

/--
**The tangent map of a bundle morphism over the identity.** If `f` covers the identity of the
base and is, near `p`, the fixed continuous linear map `L` on fibres read in the preferred
trivializations at `p.proj`, then in the preferred charts `f` is written
`(z₁, z₂) ↦ (z₁, L z₂)`, and so is its tangent map.

No smoothness of `f`, of the bundles or of the base is assumed: the identity is a chart
computation, and continuity of `f` at `p` is its only analytic input. The fibre hypothesis is
local because a trivialization is only defined over its base set.
-/
lemma Bundle.hasMFDerivAt_of_fiberwise {f : TotalSpace F E → TotalSpace F' E'}
    {p : TotalSpace F E} {L : F →L[𝕜] F'} (hf : ContinuousAt f p)
    (hproj : ∀ x, (f x).proj = x.proj)
    (hfib : ∀ᶠ x in 𝓝 p,
      (trivializationAt F' E' (f p).proj (f x)).2 = L (trivializationAt F E p.proj x).2) :
    HasMFDerivAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F')) f p
      ((ContinuousLinearMap.fst 𝕜 EB F).prod
        (L.comp (ContinuousLinearMap.snd 𝕜 EB F))) := by
  set Mk := IB.prod 𝓘(𝕜, F) with hMk
  set Mk' := IB.prod 𝓘(𝕜, F') with hMk'
  have hmem0 : p.proj ∈ (trivializationAt F' E' (f p).proj).baseSet := by
    rw [← hproj p]
    exact mem_baseSet_trivializationAt F' E' (f p).proj
  have hbase : ∀ᶠ x in 𝓝 p, (f x).proj ∈ (trivializationAt F' E' (f p).proj).baseSet := by
    have h0 := ((trivializationAt F' E' (f p).proj).open_baseSet).mem_nhds hmem0
    have h1 : ∀ᶠ x in 𝓝 p, x.proj ∈ (trivializationAt F' E' (f p).proj).baseSet :=
      (FiberBundle.continuous_proj F E).continuousAt h0
    exact h1.mono fun x hx => by rw [hproj x]; exact hx
  obtain ⟨S, hSnhds, hS⟩ := (hbase.and hfib).exists_mem
  set T : Set (EB × F) := (extChartAt Mk p).target ∩ (extChartAt Mk p).symm ⁻¹' S with hT
  have hTmem : T ∈ 𝓝[Set.range Mk] (extChartAt Mk p p) :=
    Filter.inter_mem (extChartAt_target_mem_nhdsWithin p)
      (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds hSnhds))
  have hTself : extChartAt Mk p p ∈ T := by
    refine ⟨(extChartAt Mk p).map_source (mem_extChartAt_source p), ?_⟩
    simp only [Set.mem_preimage]
    rw [(extChartAt Mk p).left_inv (mem_extChartAt_source p)]
    exact mem_of_mem_nhds hSnhds
  have hkey : ∀ z ∈ T, writtenInExtChartAt Mk Mk' p f z = (z.1, L z.2) := by
    rintro z ⟨hz, hzS⟩
    set x : TotalSpace F E := (extChartAt Mk p).symm z with hx
    have hxsrc : x ∈ (extChartAt Mk p).source := (extChartAt Mk p).map_target hz
    have hxb : x.proj ∈ (trivializationAt F E p.proj).baseSet := by
      rw [extChartAt_source, FiberBundle.chartedSpace_chartAt] at hxsrc
      exact (trivializationAt F E p.proj).mem_source.mp hxsrc.1
    have hzread : z = (extChartAt IB p.proj x.proj, (trivializationAt F E p.proj x).2) := by
      rw [← (extChartAt Mk p).right_inv hz]
      exact extChartAt_totalSpace_apply (IB := IB) (p := p) (x := x) hxb
    have hx' : (f x).proj ∈ (trivializationAt F' E' (f p).proj).baseSet := (hS x hzS).1
    have hwrite : writtenInExtChartAt Mk Mk' p f z =
        (extChartAt IB (f p).proj (f x).proj, (trivializationAt F' E' (f p).proj (f x)).2) :=
      extChartAt_totalSpace_apply (IB := IB) (p := f p) (x := f x) hx'
    rw [hwrite, (hS x hzS).2, hproj x, hproj p]
    exact Prod.ext (congrArg Prod.fst hzread).symm (congrArg (fun y => L y.2) hzread).symm
  refine ⟨hf, HasFDerivWithinAt.congr_of_eventuallyEq
    (ContinuousLinearMap.hasFDerivAt
      (f := (ContinuousLinearMap.fst 𝕜 EB F).prod
        (L.comp (ContinuousLinearMap.snd 𝕜 EB F)))).hasFDerivWithinAt
    (Filter.eventually_of_mem hTmem hkey) (hkey _ hTself)⟩

/-- The tangent map of a bundle morphism over the identity, as an equation for `mfderiv`. -/
lemma Bundle.mfderiv_of_fiberwise {f : TotalSpace F E → TotalSpace F' E'}
    {p : TotalSpace F E} {L : F →L[𝕜] F'} (hf : ContinuousAt f p)
    (hproj : ∀ x, (f x).proj = x.proj)
    (hfib : ∀ᶠ x in 𝓝 p,
      (trivializationAt F' E' (f p).proj (f x)).2 = L (trivializationAt F E p.proj x).2) :
    mfderiv (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F')) f p =
      (ContinuousLinearMap.fst 𝕜 EB F).prod
        (L.comp (ContinuousLinearMap.snd 𝕜 EB F)) :=
  HasMFDerivAt.mfderiv (Bundle.hasMFDerivAt_of_fiberwise (IB := IB) hf hproj hfib)

end Morphism
