/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Tensor
public import Mathlib.LinearAlgebra.Trace
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Defs

/-!
# Ricci curvature of an affine connection

Ricci curvature `Ric(u, v) = tr (w ↦ R(w, u)v)` contracts the first input of the curvature tensor
with its output.

## i. Overview

It needs neither a metric nor a torsion-free connection. For a torsion-free
metric connection it is symmetric (`CovariantDerivative.IsPseudoMetricCompatible.ricci_symm`).

**Conventions**

With `R = -R^{O'Neill}` (see `CovariantDerivative.curvature`), `tr (w ↦ R(w, u)v)` is O'Neill's
`tr (w ↦ R^{O'Neill}_{u w} v)`: Ricci curvature is O'Neill's, with his sign (Definition 3.51,
Lemma 3.52, Remark 3.55).

## ii. Key results

* `CovariantDerivative.ricci_apply`: the defining trace.
* `CovariantDerivative.ricci_eq_zero_of_curvatureTensor_eq_zero`: flat connections are Ricci flat.
* `CovariantDerivative.ricci_congr`: Ricci depends on the connection only through its curvature.

## iii. Table of contents

- A. Ricci curvature of an affine connection

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Definition 3.51).
-/

/-!
## A. Ricci curvature of an affine connection
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]


/-- Ricci traces the endomorphism `w ↦ R(w, u)v`, fixing the curvature sign convention. -/
lemma ricci_apply (x : M) (u v : TangentSpace I x) :
    cov.ricci x u v = LinearMap.trace ℝ (TangentSpace I x)
      { toFun := fun w ↦ cov.curvatureTensor x w u v
        map_add' := fun a b ↦ by simp
        map_smul' := fun a b ↦ by simp } := rfl

/-- Flat curvature has zero Ricci contraction. -/
lemma ricci_eq_zero_of_curvatureTensor_eq_zero {x : M} (hR : cov.curvatureTensor x = 0) :
    cov.ricci x = 0 := by
  ext u v
  rw [ricci_apply]
  have hzero : (show TangentSpace I x →ₗ[ℝ] TangentSpace I x from
      { toFun := fun w ↦ cov.curvatureTensor x w u v
        map_add' := fun a b ↦ by simp
        map_smul' := fun a b ↦ by simp }) = 0 := by
    ext w
    simp [hR]
  simpa using! congrArg (LinearMap.trace ℝ (TangentSpace I x)) hzero

variable {cov} in
/-- Ricci curvature depends on the connection only through its curvature tensor. -/
lemma ricci_congr {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' 1] (hR : cov.curvatureTensor = cov'.curvatureTensor) :
    cov.ricci = cov'.ricci := by
  funext x
  ext u v
  rw [ricci_apply, ricci_apply]
  exact congrArg (LinearMap.trace ℝ (TangentSpace I x))
    (LinearMap.ext fun w ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, hR])

end CovariantDerivative
