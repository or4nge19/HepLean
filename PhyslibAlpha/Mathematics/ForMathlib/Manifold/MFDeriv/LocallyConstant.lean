/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Maps with vanishing manifold derivative are locally constant

Over `ℝ` or `ℂ`, a map `f : M → F` from a manifold to a normed space whose manifold derivative
vanishes near `x`, where it is differentiable, agrees with `f x` near `x`; so it is locally
constant if this holds everywhere, constant on every preconnected open set on which it holds, and
constant on a preconnected manifold. This is the manifold analogue of
`is_const_of_fderiv_eq_zero` and `IsOpen.is_const_of_fderiv_eq_zero`.

## i. Overview

The local statement transports the mean value theorem through the extended chart `φ` at `x`: the
representative `f ∘ φ.symm` has vanishing `fderivWithin` on `range I` near `φ x` (chain rule), and
`range I ∩ ball (φ x) ε` is convex, so `Convex.is_const_of_fderivWithin_eq_zero` applies. Charts
with corners are allowed, since `range I` is convex for every model with corners.

## ii. Key results

* `eventuallyEq_of_mfderiv_eq_zero`: vanishing derivative near `x` makes `f` constant near `x`.
* `isLocallyConstant_of_mfderiv_eq_zero`: vanishing derivative everywhere makes `f` locally
  constant.
* `IsOpen.exists_is_const_of_mfderiv_eq_zero`, `IsOpen.is_const_of_mfderiv_eq_zero`: constancy on
  a preconnected open set.
* `is_const_of_mfderiv_eq_zero`: constancy on a preconnected manifold.
* `mvfderiv_eq_zero_iff`: the vector-valued derivative `mvfderiv` vanishes iff `mfderiv` does, so
  each statement applies to `mvfderiv`.

## iii. Table of contents

- A. Maps with vanishing manifold derivative are locally constant

## iv. References

* `Mathlib.Geometry.Manifold.MFDeriv.Atlas`
* `Mathlib.Geometry.Manifold.MFDeriv.NormedSpace`
* `Mathlib.Analysis.Calculus.MeanValue`
-/

/-!
## A. Maps with vanishing manifold derivative are locally constant
-/

public section

open Set Filter Function
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The vector-valued derivative `mvfderiv I f x`, valued in `F` itself, vanishes exactly when the
manifold derivative does: they differ by the identification `TangentSpace 𝓘(𝕜, F) (f x) ≃ F`. -/
lemma mvfderiv_eq_zero_iff {f : M → F} {x : M} :
    mvfderiv I f x = 0 ↔ mfderiv I 𝓘(𝕜, F) f x = 0 := by
  constructor <;> intro h <;> ext v
  · exact congrArg (fun L : TangentSpace I x →L[𝕜] F ↦ L v) h
  · exact congrArg (fun L : TangentSpace I x →L[𝕜] TangentSpace 𝓘(𝕜, F) (f x) ↦
      NormedSpace.fromTangentSpace (f x) (L v)) h

variable [IsManifold I 1 M] [IsRCLikeNormedField 𝕜]

/-- A map with vanishing derivative near a point is constant near it: if `f` is differentiable
with `mfderiv f = 0` on a neighbourhood of `x`, then `f = f x` near `x`. In the extended chart at
`x` the representative has vanishing derivative on the convex set `range I ∩ ball (φ x) ε`. -/
lemma eventuallyEq_of_mfderiv_eq_zero {f : M → F} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(𝕜, F) f y)
    (hf' : ∀ᶠ y in 𝓝 x, mfderiv I 𝓘(𝕜, F) f y = 0) :
    f =ᶠ[𝓝 x] fun _ ↦ f x := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  set φ := extChartAt I x
  have hU : φ.symm ⁻¹' {y | MDifferentiableAt I 𝓘(𝕜, F) f y ∧ mfderiv I 𝓘(𝕜, F) f y = 0} ∩
      φ.target ∈ 𝓝[range I] (φ x) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds (hf.and hf')))
      (extChartAt_target_mem_nhdsWithin x)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hU
  set s : Set E := range I ∩ Metric.ball (φ x) ε with hs
  have hsconv : Convex ℝ s := I.convex_range.inter (convex_ball _ _)
  have hsx : φ x ∈ s := ⟨mem_range_self _, Metric.mem_ball_self hε⟩
  have hsub (w : E) (hw : w ∈ s) :
      (MDifferentiableAt I 𝓘(𝕜, F) f (φ.symm w) ∧ mfderiv I 𝓘(𝕜, F) f (φ.symm w) = 0) ∧
        w ∈ φ.target :=
    hball ⟨hw.2, hw.1⟩
  -- the chart representative is constant on `s`
  have hconst : ∀ z ∈ s, (f ∘ φ.symm) z = (f ∘ φ.symm) (φ x) := by
    refine fun z hz ↦ hsconv.is_const_of_fderivWithin_eq_zero (𝕜 := 𝕜) (fun w hw ↦ ?_)
      (fun w hw ↦ ?_) hz hsx
    · have hcomp : MDifferentiableWithinAt 𝓘(𝕜, E) 𝓘(𝕜, F) (f ∘ φ.symm) (range I) w :=
        (hsub w hw).1.1.comp_mdifferentiableWithinAt w
          (mdifferentiableWithinAt_extChartAt_symm (hsub w hw).2)
      exact mdifferentiableWithinAt_iff_differentiableWithinAt.1 (hcomp.mono inter_subset_left)
    · obtain ⟨⟨hdw, hdw'⟩, hwt⟩ := hsub w hw
      rw [hs, fderivWithin_inter (Metric.isOpen_ball.mem_nhds hw.2)]
      refine ContinuousLinearMap.ext fun v ↦ (DFunLike.congr_fun (mfderivWithin_eq_fderivWithin
        (f := f ∘ φ.symm) (s := range I) (x := w)) v).symm.trans ?_
      rw [mfderiv_comp_mfderivWithin_of_eq (I' := I) hdw
          (mdifferentiableWithinAt_extChartAt_symm hwt)
          (I.uniqueMDiffOn _ (extChartAt_target_subset_range x hwt)) rfl, hdw',
        ContinuousLinearMap.zero_comp]
      rfl
  -- push the constancy back to `M` through `φ`
  have hpre : φ ⁻¹' s ∈ 𝓝 x := by
    rw [hs, preimage_inter]
    exact Filter.inter_mem
      (mem_of_superset (extChartAt_source_mem_nhds x)
        (fun z hz ↦ extChartAt_target_subset_range x (φ.map_source hz)))
      ((continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
  filter_upwards [hpre, extChartAt_source_mem_nhds (I := I) x] with y hy hysrc
  have hy' : (f ∘ φ.symm) (φ y) = (f ∘ φ.symm) (φ x) := hconst (φ y) hy
  simpa only [comp_apply, φ.left_inv hysrc, φ.left_inv (mem_extChartAt_source x)] using hy'

/-- A map with vanishing manifold derivative is locally constant. -/
lemma isLocallyConstant_of_mfderiv_eq_zero {f : M → F} (hf : MDifferentiable I 𝓘(𝕜, F) f)
    (hf' : ∀ x, mfderiv I 𝓘(𝕜, F) f x = 0) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_eventually_eq f).2 fun _ ↦
    eventuallyEq_of_mfderiv_eq_zero (.of_forall hf) (.of_forall hf')

/-- A map with vanishing derivative on a preconnected open set is constant there: its restriction
to the set is locally constant, by `eventuallyEq_of_mfderiv_eq_zero`. -/
lemma IsOpen.exists_is_const_of_mfderiv_eq_zero {f : M → F} {s : Set M} (hs : IsOpen s)
    (hs' : IsPreconnected s) (hf : MDifferentiableOn I 𝓘(𝕜, F) f s)
    (hf' : ∀ x ∈ s, mfderiv I 𝓘(𝕜, F) f x = 0) : ∃ a, ∀ x ∈ s, f x = a := by
  obtain rfl | ⟨y, hy⟩ := s.eq_empty_or_nonempty
  · exact ⟨0, by simp⟩
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs'
  have hloc : IsLocallyConstant (fun z : s ↦ f z) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z ↦ ?_
    have hz : s ∈ 𝓝 (z : M) := hs.mem_nhds z.2
    have key := eventuallyEq_of_mfderiv_eq_zero
      (Filter.mem_of_superset hz fun w hw ↦ hf.mdifferentiableAt (hs.mem_nhds hw))
      (Filter.mem_of_superset hz fun w hw ↦ hf' w hw)
    exact continuous_subtype_val.continuousAt.tendsto.eventually key
  exact ⟨f y, fun x hx ↦ hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩⟩

/-- A map with vanishing derivative on a preconnected open set takes equal values there. -/
lemma IsOpen.is_const_of_mfderiv_eq_zero {f : M → F} {s : Set M} (hs : IsOpen s)
    (hs' : IsPreconnected s) (hf : MDifferentiableOn I 𝓘(𝕜, F) f s)
    (hf' : ∀ x ∈ s, mfderiv I 𝓘(𝕜, F) f x = 0) {x y : M} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  obtain ⟨a, ha⟩ := hs.exists_is_const_of_mfderiv_eq_zero hs' hf hf'
  rw [ha x hx, ha y hy]

/-- A map with vanishing manifold derivative on a preconnected manifold is constant. -/
lemma is_const_of_mfderiv_eq_zero [PreconnectedSpace M] {f : M → F}
    (hf : MDifferentiable I 𝓘(𝕜, F) f) (hf' : ∀ x, mfderiv I 𝓘(𝕜, F) f x = 0) (x y : M) :
    f x = f y :=
  (isLocallyConstant_of_mfderiv_eq_zero hf hf').apply_eq_of_preconnectedSpace x y
