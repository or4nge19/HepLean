/-
Copyright (c) 2026 Michał Pacholski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michał Pacholski, Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Covariant Hessians

Given connections on `TM` and on a vector bundle `V`, the covariant Hessian of a section `v` of
`V` is the covariant derivative of `∇v`, a section of `Hom(TM, V)`, for the induced connection on
`Hom(TM, V)`: `(∇²v)(X, Y) = ∇_X ∇_Y v - ∇_{∇_X Y} v`.

## i. Overview

Its antisymmetric part is the curvature
minus the covariant derivative along the torsion. No metric is used.

* `CovariantDerivative.hessian`: the covariant Hessian of a section.

## ii. Key results

* `CovariantDerivative.hessian_apply`: the evaluation formula.
* `CovariantDerivative.eq_hessian_of_apply`: the evaluation formula characterizes the Hessian.
* `CovariantDerivative.hessian_sub_hessian_eq_curvature_sub_torsion`:
  `∇²v(X, Y) - ∇²v(Y, X) = R(X, Y) v - ∇_{T(X, Y)} v`.

## iii. Table of contents

- A. Covariant Hessians

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion`
-/

/-!
## A. Covariant Hessians
-/

open Bundle
open scoped Manifold ContDiff Topology

public noncomputable section

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

-- Base manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → _) I]

-- Fiber bundle
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

-- Covariant derivatives and the tangent bundle and on the fiber bundle V
variable (covTM : CovariantDerivative I E (TangentSpace I : M → _))
  (cov : CovariantDerivative I F V)

-- Section of the bundle V
variable (v : (x : M) → V x)

local notation "TD% " A => fun y ↦ TotalSpace.mk' (E →L[𝕜] F)
  (E := fun y ↦ TangentSpace I y →L[𝕜] V y) y (A y)

namespace CovariantDerivative

/-- The *covariant Hessian* of a section `v` of `V`: the covariant derivative of `∇v` for the
connection induced on `Hom(TM, V)`. -/
@[expose] def hessian (x : M) : TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] V x :=
  (covTM.homBundle cov) (cov v) x

lemma hessian_apply_eq_extend {x : M} (hv : MDiffAt (TD% (cov v)) x)
    (X Y : TangentSpace I x) : hessian covTM cov v x X Y =
  (cov (fun y ↦ (cov v y) (FiberBundle.extend E Y y)) x) X
    - (cov v x) ((covTM (FiberBundle.extend E Y) x) X) := by
  exact covTM.homBundle_apply_eq_extend cov hv X

/-- On a vector field `Y` differentiable at `x`, the Hessian is
`∇_X ∇_Y v - ∇_{∇_X Y} v`. -/
lemma hessian_apply {x : M} (hv : MDiffAt (TD% (cov v)) x)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x)
    (X : TangentSpace I x) :
    covTM.hessian cov v x X (Y x) =
      cov (fun y ↦ cov v y (Y y)) x X - cov v x (covTM Y x X) :=
  covTM.homBundle_apply cov hv hY X

/-- The evaluation formula of `hessian_apply` characterizes the Hessian. -/
lemma eq_hessian_of_apply {x : M} (hv : MDiffAt (TD% (cov v)) x)
    {L : TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] V x}
    (hL : ∀ (X : TangentSpace I x) (Y : Π y : M, TangentSpace I y),
      MDiffAt (T% Y) x →
      L X (Y x) = cov (fun y ↦ cov v y (Y y)) x X - cov v x (covTM Y x X)) :
    L = covTM.hessian cov v x :=
  covTM.eq_homBundle_of_leibniz cov hv hL

/-- The antisymmetric part of the covariant Hessian is the curvature minus the covariant
derivative along the torsion. -/
lemma hessian_sub_hessian_eq_curvature_sub_torsion [CompleteSpace E] [IsManifold I 2 M]
    {x : M} (hv : MDiffAt (TD% (cov v)) x)
    {X Y : Π y : M, TangentSpace I y}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    covTM.hessian cov v x (X x) (Y x) - covTM.hessian cov v x (Y x) (X x) =
      cov.curvature X Y v x - cov v x (covTM.torsion x (X x) (Y x)) := by
  rw [hessian_apply covTM cov v hv hY, hessian_apply covTM cov v hv hX,
    curvature_apply, covTM.torsion_apply hX hY, map_sub, map_sub]
  abel

end CovariantDerivative

end General
