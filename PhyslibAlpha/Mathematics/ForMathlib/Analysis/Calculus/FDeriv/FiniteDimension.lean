/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Differentiability of families of continuous linear maps on a finite-dimensional space

A family of continuous linear maps on a finite-dimensional space is differentiable at a point
exactly when all its applications are: continuous linear maps `E →L[𝕜] F` are coordinates in
`F^d` through a basis of `E`.

## i. Overview

This is the pointwise companion of Mathlib's
`contDiffWithinAt_clm_apply`.

## ii. Key results

* `differentiableAt_clm_apply_iff`: `f` is differentiable at `x` iff every `y ↦ f · y` is.

## iii. Table of contents

- A. Differentiability of families of continuous linear maps on a finite-dimensional space

## iv. References

* `Mathlib.Analysis.Calculus.FDeriv.Equiv`
* `Mathlib.Analysis.Calculus.FDeriv.CompCLM`
* `Mathlib.Analysis.Calculus.FDeriv.Const`
-/

/-!
## A. Differentiability of families of continuous linear maps on a finite-dimensional space
-/

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

open Module

/-- A family of continuous linear maps on a finite-dimensional space is differentiable at `x`
if and only if all its applications are. -/
lemma differentiableAt_clm_apply_iff {f : D → E →L[𝕜] F} {x : D} :
    DifferentiableAt 𝕜 f x ↔ ∀ y, DifferentiableAt 𝕜 (fun x ↦ f x y) x := by
  refine ⟨fun h y ↦ h.clm_apply (differentiableAt_const y), fun h ↦ ?_⟩
  let d := finrank 𝕜 E
  have hd : d = finrank 𝕜 (Fin d → 𝕜) := (finrank_fin_fun 𝕜).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[𝕜] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.differentiable.differentiableAt.comp x (differentiableAt_pi.mpr fun i ↦ h _)
