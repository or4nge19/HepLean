/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Trace

/-!
# Regularity of the trace of a bundle endomorphism

In a trivialization, the trace of an endomorphism of a fibre is the trace of its coordinate
expression, by conjugation invariance.

## i. Overview

So, over a complete field and on a finite-rank bundle, the
trace of a `C^n`, or differentiable, section of the endomorphism bundle is `C^n`, or
differentiable. The fibres need not be normed, and the bundle need not be smooth.

## ii. Key results

* `ContinuousLinearMap.trace_inCoordinates`
* `MDifferentiableAt.trace_bundle`
* `MDifferentiableOn.trace_bundle`
* `MDifferentiable.trace_bundle`

## iii. Table of contents

- A. Regularity of the trace of a bundle endomorphism

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.Hom`
* `Mathlib.Analysis.Normed.Module.FiniteDimension`
* `Mathlib.LinearAlgebra.Trace`
-/

/-!
## A. Regularity of the trace of a bundle endomorphism
-/

public section

open Bundle Filter
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- Trace is independent of the bundle coordinates used to read an endomorphism. -/
lemma ContinuousLinearMap.trace_inCoordinates {x₀ x : M}
    (hx : x ∈ (trivializationAt F V x₀).baseSet) (A : V x →L[𝕜] V x) :
    LinearMap.trace 𝕜 F (ContinuousLinearMap.inCoordinates F V F V x₀ x x₀ x A).toLinearMap =
      LinearMap.trace 𝕜 (V x) A.toLinearMap := by
  let e := (trivializationAt F V x₀).continuousLinearEquivAt 𝕜 x hx
  have h : (ContinuousLinearMap.inCoordinates F V F V x₀ x x₀ x A).toLinearMap =
      e.toLinearEquiv.conj A.toLinearMap := by
    ext v
    change (trivializationAt F V x₀).continuousLinearMapAt 𝕜 x
      (A ((trivializationAt F V x₀).symmL 𝕜 x v)) = e (A (e.symm v))
    rw [← (trivializationAt F V x₀).coe_continuousLinearEquivAt_eq (R := 𝕜) hx,
      ← (trivializationAt F V x₀).symm_continuousLinearEquivAt_eq (R := 𝕜) hx]
  rw [h, LinearMap.trace_conj']

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  {A : Π x : M, V x →L[𝕜] V x} {x : M} {n : ℕ∞ω} {s : Set M}

local notation "TE% " A => fun y ↦ TotalSpace.mk' (F →L[𝕜] F)
  (E := fun y ↦ V y →L[𝕜] V y) y (A y)

/-- Trace preserves regularity of an endomorphism section within any set. -/
lemma ContMDiffWithinAt.trace_bundle (hA : CMDiffAt[s] n (TE% A) x) :
    ContMDiffWithinAt I 𝓘(𝕜) n
      (fun y ↦ LinearMap.trace 𝕜 (V y) (A y).toLinearMap) s x := by
  have hcoord := (contMDiffWithinAt_hom_bundle _).mp hA |>.2
  let L : (F →L[𝕜] F) →L[𝕜] 𝕜 :=
    ((LinearMap.trace 𝕜 F).comp (ContinuousLinearMap.coeLM 𝕜)).toContinuousLinearMap
  have h := L.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hcoord
  refine h.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((trivializationAt F V x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt F V x))] with y hy
    exact (ContinuousLinearMap.trace_inCoordinates hy (A y)).symm
  · exact (ContinuousLinearMap.trace_inCoordinates
      (FiberBundle.mem_baseSet_trivializationAt F V x) (A x)).symm

/-- The trace of a `C^n` endomorphism section is `C^n` at a point. -/
lemma ContMDiffAt.trace_bundle (hA : CMDiffAt n (TE% A) x) :
    ContMDiffAt I 𝓘(𝕜) n (fun y ↦ LinearMap.trace 𝕜 (V y) (A y).toLinearMap) x :=
  ContMDiffWithinAt.trace_bundle hA

/-- The trace of a `C^n` endomorphism section is `C^n` on any set. -/
lemma ContMDiffOn.trace_bundle (hA : CMDiff[s] n (TE% A)) :
    ContMDiffOn I 𝓘(𝕜) n (fun y ↦ LinearMap.trace 𝕜 (V y) (A y).toLinearMap) s :=
  fun _ hx ↦ (hA _ hx).trace_bundle

/-- The trace of a `C^n` endomorphism section is `C^n`. -/
lemma ContMDiff.trace_bundle (hA : CMDiff n (TE% A)) :
    ContMDiff I 𝓘(𝕜) n (fun y ↦ LinearMap.trace 𝕜 (V y) (A y).toLinearMap) :=
  fun x ↦ (hA x).trace_bundle

/-- Trace preserves differentiability within any set of an endomorphism section. -/
lemma MDifferentiableWithinAt.trace_bundle (hA : MDiffAt[s] (TE% A) x) :
    MDifferentiableWithinAt I 𝓘(𝕜)
      (fun y ↦ LinearMap.trace 𝕜 (V y) (A y).toLinearMap) s x := by
  have hcoord := (mdifferentiableWithinAt_hom_bundle _).mp hA |>.2
  let L : (F →L[𝕜] F) →L[𝕜] 𝕜 :=
    ((LinearMap.trace 𝕜 F).comp (ContinuousLinearMap.coeLM 𝕜)).toContinuousLinearMap
  have h := L.mdifferentiableAt.comp_mdifferentiableWithinAt x hcoord
  refine h.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((trivializationAt F V x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt F V x))] with y hy
    exact (ContinuousLinearMap.trace_inCoordinates hy (A y)).symm
  · exact (ContinuousLinearMap.trace_inCoordinates
      (FiberBundle.mem_baseSet_trivializationAt F V x) (A x)).symm

/-- Trace preserves differentiability of an endomorphism section. -/
lemma MDifferentiableAt.trace_bundle (hA : MDiffAt (TE% A) x) :
    MDifferentiableAt I 𝓘(𝕜) (fun y ↦ LinearMap.trace 𝕜 (V y) (A y).toLinearMap) x :=
  MDifferentiableWithinAt.trace_bundle hA

/-- Trace preserves differentiability on any set of an endomorphism section. -/
lemma MDifferentiableOn.trace_bundle (hA : MDiff[s] (TE% A)) :
    MDifferentiableOn I 𝓘(𝕜) (fun y ↦ LinearMap.trace 𝕜 (V y) (A y).toLinearMap) s :=
  fun _ hx ↦ (hA _ hx).trace_bundle

/-- Trace preserves differentiability of an endomorphism section globally. -/
lemma MDifferentiable.trace_bundle (hA : MDiff (TE% A)) :
    MDifferentiable I 𝓘(𝕜) (fun y ↦ LinearMap.trace 𝕜 (V y) (A y).toLinearMap) :=
  fun x ↦ (hA x).trace_bundle
