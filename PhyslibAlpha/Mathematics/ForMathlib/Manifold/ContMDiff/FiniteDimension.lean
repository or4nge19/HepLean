/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth families of linear maps from finite-dimensional spaces

## i. Overview

Over a complete field, a family `Φ : M → F₁ →L[𝕜] F₂` of continuous linear maps out of a
finite-dimensional space is `C^n` exactly when each evaluation `y ↦ Φ y w` is, for every
`n : ℕ∞ω`, analytic included: `contMDiffWithinAt_clm_apply`, with its `ContMDiffAt`,
`ContMDiffOn` and global forms `contMDiffAt_clm_apply`, `contMDiffOn_clm_apply` and
`contMDiff_clm_apply_iff`.

## ii. Key results

* `contMDiffWithinAt_clm_apply`
* `contMDiffAt_clm_apply`
* `contMDiffOn_clm_apply`
* `contMDiff_clm_apply_iff`

## iii. Table of contents

- A. Smooth families of linear maps from finite-dimensional spaces

## iv. References

* `Mathlib.Geometry.Manifold.ContMDiff.NormedSpace`
* `Mathlib.Analysis.Calculus.ContDiff.FiniteDimension`
-/

/-!
## A. Smooth families of linear maps from finite-dimensional spaces
-/

public section
open Bundle Function Set NormedSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology

section CLMApply

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {n : ℕ∞ω} [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] {Φ : M → F₁ →L[𝕜] F₂} {s : Set M} {x : M}

/-- A family of continuous linear maps out of a finite-dimensional space is `C^n` iff all its
evaluations are. In a chart this is `contDiffWithinAt_clm_apply`; continuity is detected by
the same finite-dimensional evaluation criterion. -/
lemma contMDiffWithinAt_clm_apply :
    ContMDiffWithinAt I 𝓘(𝕜, F₁ →L[𝕜] F₂) n Φ s x ↔
      ∀ w, ContMDiffWithinAt I 𝓘(𝕜, F₂) n (fun y ↦ Φ y w) s x := by
  refine ⟨fun h w ↦ h.clm_apply contMDiffWithinAt_const, fun h ↦ ?_⟩
  exact contMDiffWithinAt_iff.mpr
    ⟨continuousWithinAt_clm_apply.2 (fun w ↦ (h w).continuousWithinAt),
      contDiffWithinAt_clm_apply.2 (fun w ↦ (contMDiffWithinAt_iff.mp (h w)).2)⟩

/-- The `ContMDiffAt` form of `contMDiffWithinAt_clm_apply`. -/
lemma contMDiffAt_clm_apply :
    ContMDiffAt I 𝓘(𝕜, F₁ →L[𝕜] F₂) n Φ x ↔
      ∀ w, ContMDiffAt I 𝓘(𝕜, F₂) n (fun y ↦ Φ y w) x :=
  contMDiffWithinAt_clm_apply

/-- The `ContMDiffOn` form of `contMDiffWithinAt_clm_apply`, in the shape of
`contDiffOn_clm_apply`. -/
lemma contMDiffOn_clm_apply :
    ContMDiffOn I 𝓘(𝕜, F₁ →L[𝕜] F₂) n Φ s ↔
      ∀ w, ContMDiffOn I 𝓘(𝕜, F₂) n (fun y ↦ Φ y w) s :=
  ⟨fun h w y hy ↦ contMDiffWithinAt_clm_apply.1 (h y hy) w,
    fun h y hy ↦ contMDiffWithinAt_clm_apply.2 fun w ↦ h w y hy⟩

/-- The global finite-dimensional evaluation criterion. -/
lemma contMDiff_clm_apply_iff :
    ContMDiff I 𝓘(𝕜, F₁ →L[𝕜] F₂) n Φ ↔
      ∀ w, ContMDiff I 𝓘(𝕜, F₂) n (fun y ↦ Φ y w) := by
  simp_rw [← contMDiffOn_univ, contMDiffOn_clm_apply]

end CLMApply
