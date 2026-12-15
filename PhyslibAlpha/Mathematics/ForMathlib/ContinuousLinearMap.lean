/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Nondegenerate continuous bilinear forms

A criterion for a bilinear form to identify a vector space with its continuous dual.

## i. Overview

Over a complete field, a finite-dimensional normed space and its continuous dual have the
same dimension. A bilinear form therefore gives an isomorphism as soon as its left kernel
vanishes, with no symmetry assumption.

## ii. Key results

- `ContinuousLinearMap.isInvertible_iff_nondegenerate` tests invertibility on vectors.

## iii. Table of contents

- A. The left kernel of a bilinear form

## iv. References

- Mathlib, `Subspace.dual_finrank_eq` and `LinearEquiv.ofInjectiveOfFinrankEq`.

-/

public section

/-!

## A. The left kernel of a bilinear form

-/

namespace ContinuousLinearMap

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- A continuous bilinear form in finite dimension is invertible exactly when its left
kernel is trivial. -/
lemma isInvertible_iff_nondegenerate (B : V →L[𝕜] V →L[𝕜] 𝕜) :
    B.IsInvertible ↔ ∀ v, (∀ w, B v w = 0) → v = 0 := by
  constructor
  · intro h v hv
    apply h.injective
    rw [map_zero]
    exact ContinuousLinearMap.ext hv
  · intro h
    have hinj : Function.Injective B := by
      intro v w hB
      refine sub_eq_zero.mp (h _ fun u ↦ ?_)
      rw [map_sub, hB, sub_self]
      rfl
    have hrank : Module.finrank 𝕜 V = Module.finrank 𝕜 (V →L[𝕜] 𝕜) := by
      rw [← (LinearMap.toContinuousLinearMap : (V →ₗ[𝕜] 𝕜) ≃ₗ[𝕜] (V →L[𝕜] 𝕜)).finrank_eq]
      exact Subspace.dual_finrank_eq.symm
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq B.toLinearMap hinj hrank).toContinuousLinearEquiv,
      rfl⟩

end ContinuousLinearMap
