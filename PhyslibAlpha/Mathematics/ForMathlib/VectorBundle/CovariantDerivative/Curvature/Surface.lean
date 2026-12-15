/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Metric
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Scalar
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.Curvature

/-!
# Curvature in dimension two

For a metric-compatible connection on a surface, scalar curvature determines the entire
curvature tensor and Ricci is half the scalar curvature times the metric.

## i. Overview

The fibre metric
may have any signature. These identities require no torsion condition: alternation of the
direction slots and metric skew-adjointness already determine the two-dimensional tensor.
The coefficient varies with the point; constant scalar curvature is not assumed. In the
language of `CovariantDerivative.HasConstantCurvatureAt`, a surface has constant curvature
`scal / 2` at every point, which is its Gaussian curvature: O'Neill's sectional curvature of the
one tangent plane, with `S = 2K` by the frame formula after his Definition 3.53.

## ii. Key results

For a metric connection on a surface:
* `CovariantDerivative.IsPseudoMetricCompatible.curvatureTensor_eq_of_finrank_eq_two`:
  `R(u, v)w = (scal / 2)(⟪v, w⟫ u - ⟪u, w⟫ v)`, so constant curvature `scal / 2` at each point
  (`CovariantDerivative.IsPseudoMetricCompatible.hasConstantCurvatureAt_of_finrank_eq_two`).
* `CovariantDerivative.IsPseudoMetricCompatible.ricci_eq_smul_of_finrank_eq_two`:
  `Ric = (scal / 2) g`.
* `CovariantDerivative.IsPseudoMetricCompatible.scalarCurvature_eq_zero_iff_of_finrank_eq_two`: flat
  exactly when `scal = 0`.

## iii. Table of contents

- A. Curvature in dimension two

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Definition 3.53; Gaussian curvature).
-/

/-!
## A. Curvature in dimension two
-/

public section

open Bundle PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace CovariantDerivative.IsPseudoMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoMetricCompatible)

include hcov

/-- On a surface the scalar curvature determines the entire curvature tensor, in every signature:
`R(u, v)w = (scal / 2)(⟪v, w⟫ u - ⟪u, w⟫ v)`. -/
lemma curvatureTensor_eq_of_finrank_eq_two (hdim : Module.finrank ℝ E = 2)
    (x : M) (u v w : TangentSpace I x) :
    cov.curvatureTensor x u v w = (cov.scalarCurvature x / 2) •
      (pseudoInner ℝ v w • u - pseudoInner ℝ u w • v) := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let R₂ := ContinuousLinearMap.coeLM ℝ ∘ₗ (cov.curvatureTensor x).toLinearMap
  let R := R₂.compr₂ (ContinuousLinearMap.coeLM ℝ)
  obtain ⟨K, hK⟩ := LinearMap.BilinForm.exists_eq_constant_curvature_of_finrank_eq_two
    (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I x)).toBilinForm
    toBilinForm_isSymm toBilinForm_nondegenerate hdim R
    (fun u ↦ by ext w; exact congrArg (fun A ↦ A w) (cov.curvatureTensor_self x u))
    (fun u v w z ↦ by
      simpa [R, R₂, PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ)] using
        hcov.inner_curvatureTensor x u v w z)
  have hR : ∀ u v w : TangentSpace I x,
      cov.curvatureTensor x u v w = K • (pseudoInner ℝ v w • u - pseudoInner ℝ u w • v) := by
    simpa [R, R₂, PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ)] using hK
  have hsc : cov.scalarCurvature x = K * 2 := by
    have h := scalarCurvature_eq_of_curvatureTensor_eq hR
    norm_num [hdim] at h
    exact h
  rw [hsc, mul_div_cancel_right₀ K (by norm_num : (2 : ℝ) ≠ 0)]
  exact hR u v w

/-- On a surface the scalar curvature determines the entire curvature tensor, in every
signature: the connection has constant curvature `scal / 2` at `x`. -/
lemma hasConstantCurvatureAt_of_finrank_eq_two (hdim : Module.finrank ℝ E = 2) (x : M) :
    cov.HasConstantCurvatureAt (cov.scalarCurvature x / 2) x :=
  hasConstantCurvatureAt_of_curvatureTensor_eq (hcov.curvatureTensor_eq_of_finrank_eq_two hdim x)

/-- On a surface `Ric = (scal / 2) g`, without a positivity or torsion assumption. -/
lemma ricci_eq_smul_of_finrank_eq_two (hdim : Module.finrank ℝ E = 2) (x : M) :
    cov.ricci x = (cov.scalarCurvature x / 2) • PseudoInnerProductSpace.pseudoInnerSL := by
  have h := ricci_eq_of_curvatureTensor_eq (hcov.curvatureTensor_eq_of_finrank_eq_two hdim x)
  norm_num [hdim] at h
  exact h

/-- A metric connection on a surface is flat at a point exactly when
its scalar curvature vanishes. -/
lemma scalarCurvature_eq_zero_iff_of_finrank_eq_two (hdim : Module.finrank ℝ E = 2)
    (x : M) : cov.scalarCurvature x = 0 ↔ cov.curvatureTensor x = 0 := by
  constructor
  · intro h
    ext u v w
    simp [hcov.curvatureTensor_eq_of_finrank_eq_two hdim x, h]
  · exact cov.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero

end CovariantDerivative.IsPseudoMetricCompatible
