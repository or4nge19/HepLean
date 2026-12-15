/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackLocal
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LocalConnectionFormSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.TrivializationSmooth

/-!
# Regularity of pullback connections

If a connection on `V` is `C^n` on the base set of a trivialization `e` and `f` is `C^{n+1}`, the
pullback connection along `f` is `C^n` on every open subset of the preimage of that base set.

## i. Overview

This holds over any complete field, with only the model fibre finite-dimensional.
Over `ℝ`, with a finite-dimensional Hausdorff target, a `C^n` connection (`n + 1 ≤ ∞`) has a
`C^n` pullback on every open set. The source manifold is arbitrary.

## ii. Key results

* `CovariantDerivative.contMDiffCovariantDerivativeOn_pullback`: regularity on a trivialization
  domain.
* `CovariantDerivative.contMDiffCovariantDerivativeOn_pullback_of_isOpen`: regularity on
  arbitrary open sets of the source over `ℝ`.
* `CovariantDerivative.contMDiffCovariantDerivative_pullback`: global regularity over `ℝ`.

## iii. Table of contents

- A. Regularity of pullback connections

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Basic`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackLocal`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.TrivializationSmooth`
-/

/-!
## A. Regularity of pullback connections
-/

public noncomputable section

open Bundle FiberBundle Set ContinuousLinearMap
open scoped Manifold ContDiff Topology

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module 𝕜 (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul 𝕜 (V y)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I']

namespace CovariantDerivative

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  [IsManifold I 1 M] [IsManifold I' 1 M']
  {n : ℕ∞ω} [ContMDiffVectorBundle (n + 1) F V I']

/-- If the connection is `C^n` on `e.baseSet` and `f` is `C^{n+1}`, the pullback connection is
`C^n` on every open subset of `f ⁻¹' e.baseSet`. -/
lemma contMDiffCovariantDerivativeOn_pullback_of_subset (cov : CovariantDerivative I' F V)
    (f : C^1⟮I, M; I', M'⟯) (hf : ContMDiff I I' (n + 1) f)
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    [ContMDiffCovariantDerivativeOn F n cov e.baseSet]
    {s : Set M} (hopen : IsOpen s) (hs : s ⊆ f ⁻¹' e.baseSet) :
    ContMDiffCovariantDerivativeOn F n (cov.pullback f) s where
  contMDiff {σ} hσ := by
    have : ContMDiffVectorBundle (n + 1) F ((f : M → M') *ᵖ V) I :=
      ContMDiffVectorBundle.pullback_of_contMDiff hf
    have : ContMDiffVectorBundle n F V I' :=
      ContMDiffVectorBundle.of_le (n := n + 1) le_self_add
    have : ContMDiffVectorBundle n F ((f : M → M') *ᵖ V) I :=
      ContMDiffVectorBundle.of_le (n := n + 1) le_self_add
    have hflat := (e.pullback f).contMDiffCovariantDerivativeOn_flatCovariantDerivative_of_subset
      (I := I) (n := n) hopen hs
    have hflatσ := hflat.contMDiff hσ
    intro x hx
    have hσx := hσ.contMDiffAt (hopen.mem_nhds hx)
    have hσlift := (contMDiffAt_section_pullback_iff ((hf x).of_le le_self_add)).mp
      (hσx.of_le le_self_add)
    have hΓ := (contMDiffAt_localConnectionForm I' e cov.isCovariantDerivativeOn (hs hx)).comp x
      ((hf x).of_le (show n ≤ n + 1 from le_self_add))
    have hA := hΓ.clm_bundle_apply (F₂ := E' →L[𝕜] F)
      (E₂ := fun y ↦ TangentSpace I' y →L[𝕜] V y) hσlift
    rw [contMDiffAt_hom_bundle] at hA
    have hdf := (hf x).mfderiv_const (m := n) le_rfl
    let A (y : M) : TangentSpace I' (f y) →L[𝕜] V (f y) :=
      localConnectionForm I' e cov.isCovariantDerivativeOn (f y) (σ y)
    let C (y : M) : TangentSpace I y →L[𝕜] ((f : M → M') *ᵖ V) y :=
      (A y).comp (mfderiv I I' f y)
    have hC : ContMDiffAt I (I.prod 𝓘(𝕜, E →L[𝕜] F)) n
        (fun y ↦ TotalSpace.mk' (E →L[𝕜] F) y (C y)) x := by
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, (hA.2.clm_comp hdf).congr_of_eventuallyEq ?_⟩
      filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds
        ((trivializationAt E' (TangentSpace I') (f x)).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E' (TangentSpace I') (f x)))] with y hy
      change inCoordinates E (TangentSpace I) F V x y (f x) (f y)
        ((A y).comp (mfderiv I I' f y)) = _
      exact inCoordinates_comp x (f x) (f x) hy (mfderiv I I' f y) (A y)
    refine ((hflatσ.contMDiffAt (hopen.mem_nhds hx)).add_section hC).contMDiffWithinAt.congr
      (fun y hy ↦ ?_) ?_
    · exact congrArg (TotalSpace.mk' (E →L[𝕜] F) y)
        (cov.pullback_eq_flat_add_localConnectionForm f e (hs hy)
          ((hσ.contMDiffAt (hopen.mem_nhds hy)).mdifferentiableAt (by simp)))
    · exact congrArg (TotalSpace.mk' (E →L[𝕜] F) x)
        (cov.pullback_eq_flat_add_localConnectionForm f e (hs hx)
          (hσx.mdifferentiableAt (by simp)))

/-- If the connection is `C^n` on `e.baseSet` and `f` is `C^{n+1}`, the pullback connection is
`C^n` on `f ⁻¹' e.baseSet`. -/
lemma contMDiffCovariantDerivativeOn_pullback (cov : CovariantDerivative I' F V)
    (f : C^1⟮I, M; I', M'⟯) (hf : ContMDiff I I' (n + 1) f)
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    [ContMDiffCovariantDerivativeOn F n cov e.baseSet] :
    ContMDiffCovariantDerivativeOn F n (cov.pullback f) (f ⁻¹' e.baseSet) :=
  cov.contMDiffCovariantDerivativeOn_pullback_of_subset f hf e
    (e.open_baseSet.preimage f.contMDiff.continuous) subset_rfl

end CovariantDerivative

end General

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I'] [IsManifold I' 1 M']
  {n : ℕ∞ω} [ContMDiffVectorBundle (n + 1) F V I'] [IsManifold I' (n + 1) M']

namespace CovariantDerivative

/-- A pullback connection acts on local sections on any open set of the source. Only
the target needs bump functions to localize the original connection. -/
lemma contMDiffCovariantDerivativeOn_pullback_of_isOpen (cov : CovariantDerivative I' F V)
    [hreg : ContMDiffCovariantDerivative cov n] (f : C^1⟮I, M; I', M'⟯)
    (hf : ContMDiff I I' (n + 1) f) (hn : n + 1 ≤ ∞)
    {s : Set M} (hs : IsOpen s) :
    ContMDiffCovariantDerivativeOn F n (cov.pullback f) s where
  contMDiff {σ} hσ x hx := by
    let e := trivializationAt F V (f x)
    have : ContMDiffCovariantDerivativeOn F n cov e.baseSet :=
      cov.isCovariantDerivativeOnUniv.contMDiff_mono hreg.contMDiff (subset_univ _)
        e.open_baseSet hn
    have hu := e.open_baseSet.preimage f.contMDiff.continuous
    have hlocal := (cov.contMDiffCovariantDerivativeOn_pullback_of_subset f hf e
      (hs.inter hu) inter_subset_right).contMDiff (hσ.mono inter_subset_left)
    have hxe : x ∈ f ⁻¹' e.baseSet := mem_baseSet_trivializationAt F V (f x)
    exact (hlocal.contMDiffAt ((hs.inter hu).mem_nhds ⟨hx, hxe⟩)).contMDiffWithinAt

/-- The pullback of a `C^n` connection along a `C^{n+1}` map is `C^n`, for `n + 1 ≤ ∞`. -/
lemma contMDiffCovariantDerivative_pullback (cov : CovariantDerivative I' F V)
    [hreg : ContMDiffCovariantDerivative cov n] (f : C^1⟮I, M; I', M'⟯)
    (hf : ContMDiff I I' (n + 1) f) (hn : n + 1 ≤ ∞) :
    ContMDiffCovariantDerivative (cov.pullback f) n where
  contMDiff := cov.contMDiffCovariantDerivativeOn_pullback_of_isOpen f hf hn isOpen_univ

end CovariantDerivative

end Real
