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
# The tangent map of a fibre bundle projection

In the preferred charts a point of the total space of a fibre bundle is read as the pair of the
chart value of its base point and of its fibre coordinate, with no cross term
(`extChartAt_totalSpace_apply`).

## i. Overview

So the projection `π F E` is written as `Prod.fst`, its tangent
map is `ContinuousLinearMap.fst`, and the kernel of that tangent map is the vertical subspace. The
same computation gives the tangent map of a section and of any map into the total space.

**Implementation notes**

Except `Bundle.inTangentCoordinates_mfderiv_proj`, these formulas compute in the preferred chart at
the point, so they need only a fibre bundle over a charted base: no smooth atlas and no vector
space structure on the fibres.

## ii. Key results

* `Bundle.writtenInExtChartAt_proj`: the projection written in the preferred charts is `Prod.fst`.
* `Bundle.hasMFDerivAt_proj`, `Bundle.mfderiv_proj`: the tangent map of the projection is
  `ContinuousLinearMap.fst`.
* `Bundle.inTangentCoordinates_mfderiv_proj`: the same in tangent coordinates, at every point of a
  chart domain.
* `Bundle.hasMFDerivAt_section`, `Bundle.mfderiv_section_eq`: the tangent map of a section
  differentiable at a point, in the preferred charts.
* `Bundle.mfderiv_totalSpace`, `Bundle.mfderivWithin_totalSpace`: the tangent map, within a set or
  not, of a map into the total space is the pair of the tangent maps of its projection and of its
  preferred fibre coordinate.

## iii. Table of contents

- A. The tangent map of a fibre bundle projection

## iv. References

* `Mathlib.Geometry.Manifold.MFDeriv.Basic`
* `Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable`
-/

/-!
## A. The tangent map of a fibre bundle projection
-/

public noncomputable section

open Bundle Set

open scoped Manifold Topology ContDiff

variable {𝕜 : Type*} {B : Type*} {F : Type*} {E : B → Type*}
variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [FiberBundle F E]

/-- The projection written in the preferred charts is `Prod.fst`: a point of the total space is
read there as the pair of the chart value of its base point and of its fibre coordinate. -/
lemma Bundle.writtenInExtChartAt_proj {p : TotalSpace F E} {z : EB × F}
    (hz : z ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) p).target) :
    writtenInExtChartAt (IB.prod 𝓘(𝕜, F)) IB p (π F E) z = z.1 := by
  set Mk := IB.prod 𝓘(𝕜, F) with hMk
  set x : TotalSpace F E := (extChartAt Mk p).symm z with hx
  have hxsrc : x ∈ (extChartAt Mk p).source := (extChartAt Mk p).map_target hz
  have hxb : x.proj ∈ (trivializationAt F E p.proj).baseSet := by
    rw [extChartAt_source, FiberBundle.chartedSpace_chartAt] at hxsrc
    exact (trivializationAt F E p.proj).mem_source.mp hxsrc.1
  have hchart := extChartAt_totalSpace_apply (IB := IB) (p := p) (x := x) hxb
  rw [hx, (extChartAt Mk p).right_inv hz] at hchart
  exact (congrArg Prod.fst hchart).symm

/-- The tangent map of a fibre bundle projection is `ContinuousLinearMap.fst`: in the preferred
chart at `p` the projection is written as `Prod.fst`. -/
lemma Bundle.hasMFDerivAt_proj (p : TotalSpace F E) :
    HasMFDerivAt (IB.prod 𝓘(𝕜, F)) IB (π F E) p (ContinuousLinearMap.fst 𝕜 EB F) := by
  set Mk := IB.prod 𝓘(𝕜, F) with hMk
  have hwritten : ∀ z ∈ (extChartAt Mk p).target,
      writtenInExtChartAt Mk IB p (π F E) z = z.1 := fun _ hz ↦
    Bundle.writtenInExtChartAt_proj hz
  refine ⟨(FiberBundle.continuous_proj F E).continuousAt, ?_⟩
  have htarget : (extChartAt Mk p).target ∈ 𝓝[range Mk] (extChartAt Mk p p) :=
    extChartAt_target_mem_nhdsWithin p
  refine HasFDerivWithinAt.congr_of_eventuallyEq
    (hasFDerivAt_fst (𝕜 := 𝕜) (p := extChartAt Mk p p)).hasFDerivWithinAt
    (Filter.eventually_of_mem htarget hwritten) ?_
  exact hwritten _ ((extChartAt Mk p).map_source (mem_extChartAt_source p))

/-- The tangent map of a fibre bundle projection, as an equation for `mfderiv`. -/
lemma Bundle.mfderiv_proj (p : TotalSpace F E) :
    mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E) p = ContinuousLinearMap.fst 𝕜 EB F :=
  HasMFDerivAt.mfderiv (Bundle.hasMFDerivAt_proj (IB := IB) p)

/-- The tangent map at `x` of a section differentiable at `x`, in the preferred charts: it sends `u`
to `u` paired with the derivative at `x` of the fibre coordinate of the section in the
trivialization at `x`. -/
lemma Bundle.hasMFDerivAt_section {σ : Π x, E x} {x : B} (hσ : MDiffAt (T% σ) x) :
    HasMFDerivAt IB (IB.prod 𝓘(𝕜, F)) (fun y => TotalSpace.mk' F y (σ y)) x
      ((ContinuousLinearMap.id 𝕜 EB).prod
        (mfderiv IB 𝓘(𝕜, F) (fun y => (trivializationAt F E x ⟨y, σ y⟩).2) x)) := by
  have hS : writtenInExtChartAt IB (IB.prod 𝓘(𝕜, F)) x (fun y => TotalSpace.mk' F y (σ y))
      =ᶠ[𝓝[range IB] (extChartAt IB x x)] fun y' => (id y', writtenInExtChartAt IB 𝓘(𝕜, F) x
        (fun y => (trivializationAt F E x ⟨y, σ y⟩).2) y') :=
    Filter.eventually_of_mem (Filter.inter_mem (extChartAt_target_mem_nhdsWithin x)
      (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds
        ((trivializationAt F E x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x)))))
      fun y' hy' => (extChartAt_totalSpace_apply (IB := IB) (p := ⟨x, σ x⟩)
        (x := ⟨(extChartAt IB x).symm y', σ ((extChartAt IB x).symm y')⟩) hy'.2).trans
        (Prod.ext ((extChartAt IB x).right_inv hy'.1) rfl)
  exact ⟨hσ.continuousAt, ((hasFDerivWithinAt_id _ _).prodMk
    ((mdifferentiableAt_section IB σ).mp hσ).hasMFDerivAt.2).congr_of_eventuallyEq hS
      (hS.self_of_nhdsWithin (extChartAt_target_subset_range x
        ((extChartAt IB x).map_source (mem_extChartAt_source x))))⟩

/-- The tangent map of a section in the preferred charts, applied to a vector. -/
lemma Bundle.mfderiv_section_eq {σ : Π x, E x} {x : B} (hσ : MDiffAt (T% σ) x)
    (u : TangentSpace IB x) :
    mfderiv IB (IB.prod 𝓘(𝕜, F)) (fun y => TotalSpace.mk' F y (σ y)) x u =
      (u, mfderiv IB 𝓘(𝕜, F) (fun y => (trivializationAt F E x ⟨y, σ y⟩).2) x u) := by
  rw [(Bundle.hasMFDerivAt_section hσ).mfderiv]
  rfl

/-- The tangent map of a fibre bundle projection in tangent coordinates: at every point `z` of the
chart domain of `z₀`, not only at `z₀`, reading it through the preferred trivializations of the
tangent bundles at `z₀` and at its base point gives `ContinuousLinearMap.fst`. -/
lemma Bundle.inTangentCoordinates_mfderiv_proj [IsManifold IB 1 B]
    [IsManifold (IB.prod 𝓘(𝕜, F)) 1 (TotalSpace F E)] {z₀ z : TotalSpace F E}
    (hz : z ∈ (chartAt (ModelProd HB F) z₀).source) :
    inTangentCoordinates (IB.prod 𝓘(𝕜, F)) IB id (π F E)
        (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E)) z₀ z =
      ContinuousLinearMap.fst 𝕜 EB F := by
  set Mk := IB.prod 𝓘(𝕜, F) with hMk
  have hzs : z ∈ (extChartAt Mk z₀).source := by simpa [extChartAt_source] using hz
  have hfx : π F E z ∈ (chartAt HB (π F E z₀)).source := by
    have h := hz
    rw [FiberBundle.chartedSpace_chartAt] at h
    have hb : z.proj ∈ (trivializationAt F E z₀.proj).baseSet :=
      (trivializationAt F E z₀.proj).mem_source.mp h.1
    have h2 : ((trivializationAt F E z₀.proj) z).1 ∈ (chartAt HB z₀.proj).source := h.2.1
    rwa [Trivialization.coe_fst' _ hb] at h2
  have hzt := (extChartAt Mk z₀).map_source hzs
  rw [inTangentCoordinates_mfderiv_eq_fderivWithin hz hfx
    (Bundle.hasMFDerivAt_proj (IB := IB) z).mdifferentiableAt]
  have heq : writtenInExtChartAt Mk IB z₀ (π F E)
      =ᶠ[𝓝[Set.range Mk] (extChartAt Mk z₀ z)] Prod.fst :=
    Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin' hzs)
      fun _ hy ↦ Bundle.writtenInExtChartAt_proj hy
  rw [heq.fderivWithin_eq (Bundle.writtenInExtChartAt_proj hzt)]
  exact fderivWithin_fst (Mk.uniqueDiffOn _ (extChartAt_target_subset_range z₀ hzt))

/-- The tangent map of the preferred fibre coordinate is `ContinuousLinearMap.snd`. -/
lemma Bundle.hasMFDerivAt_trivializationAt_snd (p : TotalSpace F E) :
    HasMFDerivAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F)
      (fun v ↦ (trivializationAt F E p.proj v).2) p (ContinuousLinearMap.snd 𝕜 EB F) := by
  let J := IB.prod 𝓘(𝕜, F)
  have hw : ∀ z ∈ (extChartAt J p).target,
      writtenInExtChartAt J 𝓘(𝕜, F) p
        (fun v ↦ (trivializationAt F E p.proj v).2) z = z.2 := by
    intro z hz
    have h := extChartAt_totalSpace_apply_snd (IB := IB) p ((extChartAt J p).symm z)
    rw [(extChartAt J p).right_inv hz] at h
    exact h.symm
  refine ⟨((trivializationAt F E p.proj).continuousAt
    ((trivializationAt F E p.proj).mem_source.mpr
      (mem_baseSet_trivializationAt F E p.proj))).snd, ?_⟩
  exact (hasFDerivAt_snd (𝕜 := 𝕜) (p := extChartAt J p p)).hasFDerivWithinAt
    |>.congr_of_eventuallyEq (Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin p) hw)
      (hw _ ((extChartAt J p).map_source (mem_extChartAt_source p)))

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners 𝕜 EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- The tangent map of a map into the total space is the pair of the tangent maps of its projection
and of its fibre coordinate in the preferred trivialization. No smooth bundle atlas is needed. -/
lemma Bundle.mfderiv_totalSpace {f : N → TotalSpace F E} {x : N}
    (hf : MDifferentiableAt IN (IB.prod 𝓘(𝕜, F)) f x) (u : TangentSpace IN x) :
    mfderiv IN (IB.prod 𝓘(𝕜, F)) f x u =
      (mfderiv IN IB (fun y ↦ (f y).proj) x u,
        mfderiv IN 𝓘(𝕜, F) (fun y ↦ (trivializationAt F E (f x).proj (f y)).2) x u) := by
  apply Prod.ext
  · have h := mfderiv_comp x (hasMFDerivAt_proj (IB := IB) (f x)).mdifferentiableAt hf
    rw [mfderiv_proj] at h
    exact (congrArg (fun L ↦ L u) h).symm
  · have h := mfderiv_comp x
      (hasMFDerivAt_trivializationAt_snd (IB := IB) (f x)).mdifferentiableAt hf
    rw [(hasMFDerivAt_trivializationAt_snd (IB := IB) (f x)).mfderiv] at h
    exact (congrArg (fun L ↦ L u) h).symm

/-- The tangent map within `s` of a map into the total space is the pair of the tangent maps
within `s` of its projection and of its fibre coordinate in the preferred trivialization, at a
point where `s` has unique derivatives. -/
lemma Bundle.mfderivWithin_totalSpace {f : N → TotalSpace F E} {s : Set N} {x : N}
    (hs : UniqueMDiffWithinAt IN s x) (hf : MDifferentiableWithinAt IN (IB.prod 𝓘(𝕜, F)) f s x)
    (u : TangentSpace IN x) :
    mfderivWithin IN (IB.prod 𝓘(𝕜, F)) f s x u =
      (mfderivWithin IN IB (fun y ↦ (f y).proj) s x u,
        mfderivWithin IN 𝓘(𝕜, F) (fun y ↦ (trivializationAt F E (f x).proj (f y)).2) s x u) := by
  apply Prod.ext
  · have h := mfderiv_comp_mfderivWithin x (hasMFDerivAt_proj (IB := IB) (f x)).mdifferentiableAt
      hf hs
    rw [mfderiv_proj] at h
    exact (congrArg (fun L ↦ L u) h).symm
  · have h := mfderiv_comp_mfderivWithin x
      (hasMFDerivAt_trivializationAt_snd (IB := IB) (f x)).mdifferentiableAt hf hs
    rw [(hasMFDerivAt_trivializationAt_snd (IB := IB) (f x)).mfderiv] at h
    exact (congrArg (fun L ↦ L u) h).symm
