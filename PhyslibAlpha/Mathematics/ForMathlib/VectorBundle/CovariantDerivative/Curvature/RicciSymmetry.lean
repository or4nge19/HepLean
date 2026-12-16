/-
Copyright (c) 2026 Myeongjin Kang. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
The PhyslibAlpha port is released under Apache 2.0 as described in LICENSE.
The original MIT notice and permission terms follow.
Authors: Myeongjin Kang, Matteo Cipollina

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Bianchi
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Metric
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Ricci
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.Trace
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tangent

/-!
# Symmetry of the Ricci tensor

The first Bianchi identity identifies the antisymmetric part of Ricci with the negative trace
of the curvature endomorphism.

## i. Overview

For metric connections this endomorphism is skew for the
nondegenerate metric, hence traceless. Thus torsion-free metric connections have symmetric Ricci
in every signature.

## ii. Key results

* `CovariantDerivative.IsPseudoMetricCompatible.trace_curvatureTensor`: curvature endomorphisms of a
  metric connection are traceless.
* `CovariantDerivative.ricci_sub_swap`: for a torsion-free connection, the antisymmetric part of
  Ricci is a trace of curvature.
* `CovariantDerivative.IsPseudoMetricCompatible.ricci_symm`: Ricci curvature of a torsion-free
  metric connection is symmetric.

## iii. Table of contents

- A. Symmetry of the Ricci tensor

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Lemma 3.52).
-/

/-!
## A. Symmetry of the Ricci tensor
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

section MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, PseudoInnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
  [IsContMDiffPseudoRiemannianBundle I 2 F V]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov 1]

/-- Curvature endomorphisms of metric connections are traceless in every signature. -/
lemma IsPseudoMetricCompatible.trace_curvatureTensor (hcov : cov.IsPseudoMetricCompatible)
    (x : M) (u v : TangentSpace I x) :
    LinearMap.trace ℝ (V x) (cov.curvatureTensor x u v).toLinearMap = 0 := by
  have : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  have hskew : (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V x)).toBilinForm.IsSkewAdjoint
      (cov.curvatureTensor x u v).toLinearMap := by
    intro w z
    change PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (cov.curvatureTensor x u v w) z =
      PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) w (-cov.curvatureTensor x u v z)
    rw [map_neg, PseudoInnerProductSpace.pseudoInnerSL_apply,
      PseudoInnerProductSpace.pseudoInnerSL_apply]
    exact hcov.inner_curvatureTensor x u v w z
  exact hskew.trace_eq_zero PseudoInnerProductSpace.toBilinForm_nondegenerate (by norm_num)

end MetricBundle

section TangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

/-- Bianchi identifies the antisymmetric part of Ricci with a curvature-endomorphism trace. -/
lemma ricci_sub_swap (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    cov.ricci x u v - cov.ricci x v u =
      -LinearMap.trace ℝ (TangentSpace I x) (cov.curvatureTensor x u v).toLinearMap := by
  let A (a b : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun w ↦ cov.curvatureTensor x w a b
      map_add' := fun w w' ↦ by simp
      map_smul' := fun c w ↦ by simp }
  have heq : A u v + (cov.curvatureTensor x u v).toLinearMap - A v u = 0 := by
    ext w
    change cov.curvatureTensor x w u v + cov.curvatureTensor x u v w -
      cov.curvatureTensor x w v u = 0
    have hb := cov.curvatureTensor_firstBianchi ht x w u v
    have hs : cov.curvatureTensor x v w u = -cov.curvatureTensor x w v u :=
      congrArg (fun A ↦ A u) (cov.curvatureTensor_swap x v w)
    rw [hs] at hb
    simpa only [sub_eq_add_neg] using hb
  have htr := congrArg (LinearMap.trace ℝ (TangentSpace I x)) heq
  simp only [map_add, map_sub, map_zero] at htr
  rw [ricci_apply, ricci_apply]
  change LinearMap.trace ℝ (TangentSpace I x) (A u v) -
    LinearMap.trace ℝ (TangentSpace I x) (A v u) = _
  linarith

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

variable {cov} in
/-- Ricci is symmetric for torsion-free metric connections, without a positivity assumption. -/
lemma IsPseudoMetricCompatible.ricci_symm (hcov : cov.IsPseudoMetricCompatible)
    (ht : cov.torsion = 0)
    (x : M) (u v : TangentSpace I x) : cov.ricci x u v = cov.ricci x v u := by
  apply sub_eq_zero.mp
  rw [cov.ricci_sub_swap ht, hcov.trace_curvatureTensor, neg_zero]

end TangentBundle

end CovariantDerivative
