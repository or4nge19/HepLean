/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Invertibility of a continuous family of fibrewise linear maps is an open condition

A family `φ x : E₁ (b x) →L E₂ (b x)` that is continuous as a map into the hom bundle and invertible
at `x₀` is invertible for `x` near `x₀`.

## i. Overview

In the trivializations at `b x₀` it reads as a map into
`F₁ →L F₂`, continuous at `x₀` and invertible there, and the invertible maps out of a Banach space
form an open set (`ContinuousLinearMap.IsInvertible.eventually_nhds`). The fibres carry no norm.

## ii. Key results

* `ContinuousAt.eventually_isInvertible_clm_bundle`: a family of fibrewise linear maps that is
  continuous into the hom bundle and invertible at `x₀` is invertible near `x₀`, when the source
  model fibre is complete.

## iii. Table of contents

- A. Invertibility of a continuous family of fibrewise linear maps is an open condition

## iv. References

* `Mathlib.Topology.VectorBundle.Hom`
* `Mathlib.Analysis.Normed.Operator.BoundedLinearMaps`
-/

/-!
## A. Invertibility of a continuous family of fibrewise linear maps is an open condition
-/

public section

open Bundle Filter Topology ContinuousLinearMap

variable {𝕜 B F₁ F₂ M : Type*} [NontriviallyNormedField 𝕜]
  {E₁ : B → Type*} {E₂ : B → Type*} [TopologicalSpace B] [TopologicalSpace M]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)] [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module 𝕜 (E₂ x)] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

/-- Invertibility of a continuous family of fibrewise linear maps propagates from a point to a
neighbourhood. -/
lemma ContinuousAt.eventually_isInvertible_clm_bundle [CompleteSpace F₁] {b : M → B}
    {φ : ∀ x, E₁ (b x) →L[𝕜] E₂ (b x)} {x₀ : M}
    (hφ : ContinuousAt (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y)
      (b x) (φ x)) x₀) (hinv : (φ x₀).IsInvertible) :
    ∀ᶠ x in 𝓝 x₀, (φ x).IsInvertible := by
  obtain ⟨hb, hrep⟩ := (continuousAt_hom_bundle _ _).mp hφ
  have h₁ := FiberBundle.mem_baseSet_trivializationAt' (F := F₁) (E := E₁) (b x₀)
  have h₂ := FiberBundle.mem_baseSet_trivializationAt' (F := F₂) (E := E₂) (b x₀)
  have hrep₀ := (isInvertible_inCoordinates_iff h₁ h₂).2 hinv
  filter_upwards [hrep.eventually hrep₀.eventually_nhds, hb.eventually
    (((trivializationAt F₁ E₁ (b x₀)).open_baseSet.inter
      (trivializationAt F₂ E₂ (b x₀)).open_baseSet).eventually_mem ⟨h₁, h₂⟩)] with x hx hbx
  exact (isInvertible_inCoordinates_iff hbx.1 hbx.2).1 hx
