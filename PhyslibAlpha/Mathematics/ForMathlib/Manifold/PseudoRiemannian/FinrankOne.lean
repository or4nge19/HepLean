/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoFinrankOne
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hessian
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Scalar
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricDivergence

/-!
# One-dimensional pseudo-Riemannian manifolds

Over a one-dimensional base every connection, on any vector bundle, is flat: curvature is
alternating in two base directions, and on a line any two directions are proportional.

## i. Overview

Ricci and
scalar curvature of a connection on the tangent bundle vanish.

With a metric, the scalar Hessian of a function is a multiple of the metric,
`H^f = (H^f(t, t) / ⟪t, t⟫) g` for any nonzero `t`, so the Laplacian of a metric-compatible
connection is `Δf = H^f(t, t) / ⟪t, t⟫` and the gradient has square
`⟪grad f, grad f⟫ = (df t)² / ⟪t, t⟫`. On a time axis with `⟪t, t⟫ = -1` these read
`H^f = -f̈ g`, `Δf = -f̈` and `⟪grad f, grad f⟫ = -ḟ²`, with `ḟ = df t` and `f̈ = H^f(t, t)`: the
base data of a Robertson–Walker spacetime. Nothing depends on the sign of the metric.

## ii. Key results

* `CovariantDerivative.curvatureTensor_eq_zero_of_finrank_eq_one`: a connection over a
  one-dimensional base is flat; `ricci_eq_zero_of_finrank_eq_one`,
  `scalarCurvature_eq_zero_of_finrank_eq_one`.
* `CovariantDerivative.hessian_trivial_eq_smul_pseudoInnerSL_of_finrank_eq_one`:
  `H^f = (H^f(t, t) / ⟪t, t⟫) g`.
* `CovariantDerivative.IsPseudoMetricCompatible.divergence_gradient_eq_of_finrank_eq_one`:
  `Δf = H^f(t, t) / ⟪t, t⟫`.
* `PseudoRiemannian.inner_gradient_self_of_finrank_eq_one`: `⟪grad f, grad f⟫ = (df t)² / ⟪t, t⟫`.

## iii. Table of contents

- A. One-dimensional pseudo-Riemannian manifolds

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoFinrankOne`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hessian`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Scalar`
-/

/-!
## A. One-dimensional pseudo-Riemannian manifolds
-/

public section

open Bundle Module PseudoRiemannian
open scoped Manifold ContDiff

namespace CovariantDerivative

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov 1]

/-- A connection over a one-dimensional base is flat, on any vector bundle: the curvature
`R(u, v)` is alternating in `u, v`, and on a line `v` is a multiple of `u`. -/
lemma curvatureTensor_eq_zero_of_finrank_eq_one (hE : finrank ℝ E = 1) (x : M) :
    cov.curvatureTensor x = 0 := by
  have hx : finrank ℝ (TangentSpace I x) = 1 := hE
  ext u v w
  by_cases hu : u = 0
  · simp [hu]
  · obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' u hu).mp hx v
    simp [cov.curvatureTensor_self]

end Curvature

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- Ricci curvature vanishes in dimension one. -/
lemma ricci_eq_zero_of_finrank_eq_one (hE : finrank ℝ E = 1) (x : M) : cov.ricci x = 0 :=
  cov.ricci_eq_zero_of_curvatureTensor_eq_zero (curvatureTensor_eq_zero_of_finrank_eq_one hE x)

/-- Scalar curvature vanishes in dimension one. -/
lemma scalarCurvature_eq_zero_of_finrank_eq_one
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] (hE : finrank ℝ E = 1) (x : M) :
    cov.scalarCurvature x = 0 :=
  cov.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero
    (curvatureTensor_eq_zero_of_finrank_eq_one hE x)

end Tangent

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {f : M → ℝ} {x : M}

/-- The Hessian on a line is a multiple of the metric: `H^f = (H^f(t, t) / ⟪t, t⟫) g` for any
nonzero `t`, whatever the connection. -/
lemma hessian_trivial_eq_smul_pseudoInnerSL_of_finrank_eq_one (hE : finrank ℝ E = 1)
    {t : TangentSpace I x} (ht : t ≠ 0) :
    (cov.hessian (trivial I M ℝ) f x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
      ((cov.hessian (trivial I M ℝ) f x t t : ℝ) / pseudoInner ℝ t t) •
        (PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  PseudoInnerProductSpace.eq_smul_pseudoInnerSL_of_finrank_eq_one
    (show finrank ℝ (TangentSpace I x) = 1 from hE) ht _

/-- The Laplacian on a line: `Δf = H^f(t, t) / ⟪t, t⟫` for a metric-compatible connection
and any nonzero `t`; on a time axis with `⟪t, t⟫ = -1`, `Δf = -f̈`. -/
lemma IsPseudoMetricCompatible.divergence_gradient_eq_of_finrank_eq_one
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hcov : cov.IsPseudoMetricCompatible) (hE : finrank ℝ E = 1) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    {t : TangentSpace I x} (ht : t ≠ 0) :
    cov.divergence (gradient I f) x
      = (cov.hessian (trivial I M ℝ) f x t t : ℝ) / pseudoInner ℝ t t := by
  have hx : finrank ℝ (TangentSpace I x) = 1 := hE
  rw [hcov.divergence_gradient_eq_trace_hessian hf]
  change PseudoInnerProductSpace.metricTrace
    (cov.hessian (trivial I M ℝ) f x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = _
  conv_lhs => rw [hessian_trivial_eq_smul_pseudoInnerSL_of_finrank_eq_one hE ht]
  rw [PseudoInnerProductSpace.metricTrace_smul, PseudoInnerProductSpace.metricTrace_pseudoInnerSL,
    hx]
  simp

end Hessian

end CovariantDerivative

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- The square of a gradient on a line: `⟪grad f, grad f⟫ = (df t)² / ⟪t, t⟫` for any nonzero
`t`; on a time axis with `⟪t, t⟫ = -1`, `⟪grad f, grad f⟫ = -ḟ²`. -/
lemma inner_gradient_self_of_finrank_eq_one (hE : finrank ℝ E = 1) (f : M → ℝ) {x : M}
    {t : TangentSpace I x} (ht : t ≠ 0) :
    pseudoInner ℝ (gradient I f x) (gradient I f x) = mvfderiv I f x t ^ 2 / pseudoInner ℝ t t :=
  PseudoInnerProductSpace.inner_sharpL_self_of_finrank_eq_one
    (show finrank ℝ (TangentSpace I x) = 1 from hE) ht _

end PseudoRiemannian
