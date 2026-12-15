/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Continuous linear maps in finite dimension

Nondegeneracy, contraction and regularity of families of operators.

## i. Overview

Over a complete field, a finite-dimensional normed space and its continuous dual have the
same dimension. A bilinear form therefore gives an isomorphism as soon as its left kernel
vanishes, with no symmetry assumption.

Tracing the first argument of a trilinear map against its output leaves a continuous
bilinear form. This is the contraction that takes curvature to Ricci curvature.

The dual basis reconstructs each map from its values on the source basis. It suffices to
test regularity on these values even for an infinite-dimensional target.

## ii. Key results

- `ContinuousLinearMap.isInvertible_iff_nondegenerate` tests invertibility on vectors.
- `ContinuousLinearMap.ricciContraction` traces the first input against the output.
- `Module.Basis.differentiableAt_clm_iff` and `Module.Basis.contDiffAt_clm_iff` test regularity
  by evaluation.

## iii. Table of contents

- A. The left kernel of a bilinear form
- B. Ricci contraction
- C. Regularity in a finite basis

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

/-!

## B. Ricci contraction

-/

variable {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Contract the first and output slots of a trilinear map. Applied to curvature this gives
`Ric(v, w) = tr (u ↦ R(u, v)w)`. Only the contracted space must be finite-dimensional. -/
@[expose] noncomputable def ricciContraction (R : V →L[𝕜] F →L[𝕜] G →L[𝕜] V) : F →L[𝕜] G →L[𝕜] 𝕜 :=
  let tr := (LinearMap.trace 𝕜 V ∘ₗ coeLM 𝕜).toContinuousLinearMap
  let swap := (flipₗᵢ 𝕜 V G V).toContinuousLinearEquiv.toContinuousLinearMap
  compL 𝕜 G (V →L[𝕜] V) 𝕜 tr ∘L swap ∘L R.flip

/-- The remaining arguments keep their original order. -/
lemma ricciContraction_apply (R : V →L[𝕜] F →L[𝕜] G →L[𝕜] V) (v : F) (w : G) :
    R.ricciContraction v w = LinearMap.trace 𝕜 V ((R.flip v).flip w).toLinearMap := rfl

end ContinuousLinearMap

/-!

## C. Regularity in a finite basis

-/

open scoped ContDiff

namespace Module.Basis

open ContinuousLinearMap

variable {𝕜 V W X ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Fintype ι] (b : Basis ι 𝕜 V)

/-- Expand a continuous linear map in the source basis as a sum of maps of rank at most one. -/
lemma sum_smulRightL (T : V →L[𝕜] W) :
    ∑ i, smulRightL 𝕜 V W ((proj i).comp b.equivFunL.toContinuousLinearMap) (T (b i)) = T := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h := congrArg T (b.sum_repr v)
  rw [map_sum] at h
  simpa [sum_apply] using h

variable {f : X → V →L[𝕜] W} {x : X}

/-- A family of continuous linear maps is differentiable iff it is so on a source basis.
The codomain need not be finite-dimensional. -/
lemma differentiableAt_clm_iff :
    DifferentiableAt 𝕜 f x ↔ ∀ i, DifferentiableAt 𝕜 (fun y ↦ f y (b i)) x := by
  refine ⟨fun h i ↦ h.clm_apply (differentiableAt_const _), fun h ↦ ?_⟩
  rw [← funext (fun y ↦ b.sum_smulRightL (f y))]
  exact DifferentiableAt.fun_sum fun i _ ↦
    (smulRightL 𝕜 V W _).differentiableAt.comp x (h i)

/-- Regularity of any order can be tested on a single source basis. -/
lemma contDiffAt_clm_iff {n : WithTop ℕ∞} :
    ContDiffAt 𝕜 n f x ↔ ∀ i, ContDiffAt 𝕜 n (fun y ↦ f y (b i)) x := by
  refine ⟨fun h i ↦ h.clm_apply contDiffAt_const, fun h ↦ ?_⟩
  rw [← funext (fun y ↦ b.sum_smulRightL (f y))]
  exact ContDiffAt.sum fun i _ ↦
    (smulRightL 𝕜 V W _).contDiff.contDiffAt.comp x (h i)

end Module.Basis
