/-
Copyright (c) 2026 Matthew Spillman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Spillman, Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The inverse function theorem on manifolds

An invertible differential of a `C^n` map at an interior point gives a local `C^n`
diffeomorphism, for every `n ≠ 0`, analytic included.

## i. Overview

The source model is a real or complex
Banach space. Regularity is assumed on an open neighbourhood of the point; the target point is
proved to be interior.

* `extChartAtPartialDiffeomorph I n p`: the extended chart at `p`, restricted to the preimage of
  the interior of the model, as a partial diffeomorphism.

## ii. Key results

* `isLocalDiffeomorphAt_of_isInvertible_mfderiv'`: the **inverse function theorem**.

## iii. Table of contents

- A. The inverse function theorem on manifolds

## iv. References

* `Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff`
* `Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary`
-/

/-!
## A. The inverse function theorem on manifolds
-/

open Set Filter
open scoped Topology Manifold ContDiff

public section

section Charts

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω} [IsManifold I n M]

/-- The extended chart restricted to the interior of the model. -/
@[expose] def extChartAtPartialDiffeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    [IsManifold I n M] (p : M) : PartialDiffeomorph I 𝓘(𝕜, E) M E n where
  toPartialEquiv := (extChartAt I p).restr ((extChartAt I p) ⁻¹' interior (range I))
  open_source := by
    rw [PartialEquiv.restr_source, extChartAt_source]
    exact isOpen_extChartAt_preimage _ isOpen_interior
  open_target := by
    rw [PartialEquiv.restr_target, PartialEquiv.target_inter_inv_preimage_preimage,
      extChartAt_target, inter_assoc, inter_comm (range I) _, inter_eq_left.mpr interior_subset]
    exact ((chartAt H p).open_target.preimage I.continuous_invFun).inter isOpen_interior
  contMDiffOn_toFun := contMDiffOn_extChartAt.mono (by simp)
  contMDiffOn_invFun := (contMDiffOn_extChartAt_symm p).mono inter_subset_left

@[simp] lemma toFun_extChartAtPartialDiffeomorph (p : M) :
    ⇑(extChartAtPartialDiffeomorph I n p) = extChartAt I p := rfl

/-- Interior points belong to the restricted chart's source. -/
lemma mem_extChartAtPartialDiffeomorph_source {p : M} (hp : I.IsInteriorPoint p) :
    p ∈ (extChartAtPartialDiffeomorph I n p).source := ⟨mem_extChartAt_source p, hp⟩

end Charts

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

/-- **Inverse function theorem.** The inverse has the same regularity as the map on its
neighbourhood; invertibility is required only at the point. -/
lemma isLocalDiffeomorphAt_of_isInvertible_mfderiv' {x : M} (hxi : I.IsInteriorPoint x)
    {s : Set M} (hs : IsOpen s) (hx : x ∈ s) {f : M → N} (hf : ContMDiffOn I J n f s)
    (hd : (mfderiv I J f x).IsInvertible) (hn : n ≠ 0) : IsLocalDiffeomorphAt I J n f x := by
  have hfd := (hf.contMDiffAt (hs.mem_nhds hx)).mdifferentiableAt hn
  have hfi := hfd.isInteriorPoint_of_surjective_mfderiv hd.surjective hxi
  let A := extChartAtPartialDiffeomorph I n x
  let B := extChartAtPartialDiffeomorph J n (f x)
  let U := s ∩ A.source ∩ f ⁻¹' B.source
  have hU : IsOpen U :=
    (hf.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (hs.inter A.open_source) B.open_source
  have hxU : x ∈ U := ⟨⟨hx, mem_extChartAtPartialDiffeomorph_source (n := n) hxi⟩,
    mem_extChartAtPartialDiffeomorph_source (n := n) hfi⟩
  let V := A.target ∩ A.symm ⁻¹' U
  have hV : IsOpen V := A.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hU
  have hxA : x ∈ A.source := hxU.1.2
  have hxV : A x ∈ V := ⟨A.map_source hxA, (congrArg (· ∈ U) (A.left_inv hxA)).mpr hxU⟩
  let g : E → F := B ∘ f ∘ A.symm
  have hg : ContDiffOn 𝕜 n g V := by
    apply ContMDiffOn.contDiffOn
    exact B.contMDiffOn.comp
      (hf.comp (A.symm.contMDiffOn.mono inter_subset_left) fun z hz ↦ hz.2.1.1)
      fun z hz ↦ hz.2.2
  have hga : ContDiffAt 𝕜 n g (A x) := hg.contDiffAt (hV.mem_nhds hxV)
  have hd' : (show E →L[𝕜] F from mfderiv I J f x).IsInvertible := hd
  obtain ⟨L, hL⟩ := hd'
  have hgd : HasFDerivAt g (L : E →L[𝕜] F) (A x) := by
    have h := (hf.contMDiffAt (hs.mem_nhds hx)).mdifferentiableAt hn |>.hasMFDerivAt
    have hh : HasFDerivWithinAt g (show E →L[𝕜] F from mfderiv I J f x)
        (range I) (A x) := h.2
    rw [← hL] at hh
    exact hh.hasFDerivAt (range_mem_nhds_isInteriorPoint hxi)
  let e := hga.toOpenPartialHomeomorph g hgd hn
  have he : A x ∈ e.source := hga.mem_toOpenPartialHomeomorph_source hgd hn
  have hinv : ∀ᶠ z in 𝓝 (A x), (fderiv 𝕜 g z).IsInvertible := by
    have hc := (hg.continuousOn_fderiv_of_isOpen hV
      (ENat.one_le_iff_ne_zero_withTop.mpr hn)).continuousAt (hV.mem_nhds hxV)
    have h0 : (fderiv 𝕜 g (A x)).IsInvertible := by rw [hgd.fderiv]; exact ⟨L, rfl⟩
    exact hc.eventually h0.eventually_nhds
  obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.mp
    (inter_mem (hV.mem_nhds hxV) (inter_mem (e.open_source.mem_nhds he) hinv))
  let D : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, F) E F n := {
    toPartialEquiv := (e.restrOpen W hW).toPartialEquiv
    open_source := (e.restrOpen W hW).open_source
    open_target := (e.restrOpen W hW).open_target
    contMDiffOn_toFun := (hg.mono fun _ hz ↦ (hWsub (Set.mem_of_mem_inter_right hz)).1).contMDiffOn
    contMDiffOn_invFun := by
      intro y hy
      obtain ⟨K, hK⟩ := (hWsub hy.2).2.2
      have hz := hg.contDiffAt (hV.mem_nhds (hWsub hy.2).1)
      have hdz : HasFDerivAt e (K : E →L[𝕜] F) (e.symm y) := by
        rw [hK]
        exact (hz.differentiableAt hn).hasFDerivAt
      exact (e.contDiffAt_symm hy.1 hdz hz).contMDiffAt.contMDiffWithinAt }
  let C := (A.trans D).trans B.symm
  have hxC : x ∈ C.source := by
    refine ⟨⟨hxA, he, hxW⟩, ?_⟩
    change g (A x) ∈ B.target
    change B (f (A.symm (A x))) ∈ B.target
    exact (congrArg (fun z ↦ B (f z) ∈ B.target) (A.left_inv hxA)).mpr
      (B.map_source hxU.2)
  have hC : EqOn f C C.source := by
    intro y hy
    change f y = B.symm (g (A y))
    change f y = B.symm (B (f (A.symm (A y))))
    have hfy : f y ∈ B.source :=
      (congrArg (fun z ↦ f z ∈ B.source) (A.left_inv hy.1.1)).mp
        (hWsub hy.1.2.2).1.2.2
    exact ((congrArg (fun z ↦ B.symm (B (f z))) (A.left_inv hy.1.1)).trans
      (B.left_inv hfy)).symm
  let C' : PartialDiffeomorph I J M N n := {
    C with
    toFun := f
    map_source' := fun y hy ↦ (hC hy).symm ▸ C.map_source hy
    left_inv' := fun y hy ↦ (congrArg C.symm (hC hy)).trans (C.left_inv hy)
    right_inv' := fun y hy ↦ (hC (C.map_target hy)).trans (C.right_inv hy)
    contMDiffOn_toFun := C.contMDiffOn.congr hC }
  exact C'.isLocalDiffeomorphAt I J n hxC
