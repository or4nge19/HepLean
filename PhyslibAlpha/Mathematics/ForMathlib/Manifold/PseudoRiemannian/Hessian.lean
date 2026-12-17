/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Laplacian
import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricTrace
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian

/-!
# The Laplacian is the trace of the Hessian

For a metric-compatible connection `∇` and a `C²` function `f`, the covariant derivative of the
gradient is the Hessian `H^f = ∇ df` with one index raised, `∇ grad f = (H^f)♯`, and pairing
lowers that index again: `H^f(u, v) = ⟪∇_u grad f, v⟫` (O'Neill, Lemma 3.49).

## i. Overview

For every metric connection the trace gives the divergence of the gradient. For
the Levi-Civita connection this is the metric Laplacian (O'Neill, after Definition
3.50). The identities hold in every signature.

## ii. Key results

* `CovariantDerivative.IsPseudoMetricCompatible.cov_gradient`: `∇ grad f = (H^f)♯`.
* `CovariantDerivative.IsPseudoMetricCompatible.hessian_eq_inner_cov_gradient`:
  `H^f(u, v) = ⟪∇_u grad f, v⟫`.
* `CovariantDerivative.IsPseudoMetricCompatible.mvfderiv_gradient_sq` differentiates the squared
  length of a gradient without a causality assumption.
* `CovariantDerivative.IsPseudoMetricCompatible.divergence_gradient_eq_trace_hessian`:
  `div_∇ grad f = tr (H^f)♯`.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.laplacian_eq_of_hessian_eq_smul`
  gives `Δf = dim M · t` whenever `H^f = t g`.

## iii. Table of contents

- A. The Laplacian is the trace of the Hessian

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definition 3.48, Lemma 3.49 and Definition 3.50.
-/

/-!
## A. The Laplacian is the trace of the Hessian
-/

public section

open Bundle Module NormedSpace PseudoRiemannian
open scoped Manifold ContDiff

namespace CovariantDerivative.IsPseudoMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  (hcov : cov.IsPseudoMetricCompatible) {f : M → ℝ} {x : M}

include hcov

/-- Metric compatibility raises one index of the covariant Hessian when differentiating
the gradient. -/
lemma cov_gradient (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    cov (gradient I f) x = (PseudoInnerProductSpace.sharpL (TangentSpace I x)).comp
      (cov.hessian (trivial I M ℝ) f x) :=
  hcov.cov_sharpL ((contMDiffAt_trivial (n := 1) hf).mdifferentiableAt one_ne_zero)

/-- Pairing the covariant derivative of the gradient recovers the scalar Hessian. -/
lemma hessian_eq_inner_cov_gradient (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (u v : TangentSpace I x) :
    cov.hessian (trivial I M ℝ) f x u v = pseudoInner ℝ (cov (gradient I f) x u) v := by
  simp only [hcov.cov_gradient hf, ContinuousLinearMap.comp_apply,
    PseudoInnerProductSpace.pseudoInner_sharpL_left]

/-- The squared length of the gradient differentiates to twice the Hessian paired with
the gradient, including for null and zero gradients. -/
lemma mvfderiv_gradient_sq (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)) x v =
      2 * cov.hessian (trivial I M ℝ) f x v (gradient I f x) := by
  have hd := hf.mdifferentiableAt_gradient
  have he := hcov.mvfderiv_inner_eq (fun _ ↦ v) hd hd
  beta_reduce at he
  rw [he, hcov.hessian_eq_inner_cov_gradient hf, two_mul,
    real_pseudoInner_comm (cov (gradient I f) x v) (gradient I f x)]

/-- A scalar Hessian makes the differential of the squared gradient proportional to
the differential of the function, in any signature. -/
lemma mvfderiv_gradient_sq_of_hessian (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) {t : ℝ}
    (hh : (cov.hessian (trivial I M ℝ) f x :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = t • PseudoInnerProductSpace.pseudoInnerSL)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)) x u =
      2 * t * mvfderiv I f x u := by
  rw [hcov.mvfderiv_gradient_sq hf, hh, ← inner_gradient_right, mul_assoc]
  rfl

/-- The connection divergence of the gradient is the metric trace of the Hessian. -/
lemma divergence_gradient_eq_trace_hessian (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    cov.divergence (gradient I f) x = LinearMap.trace ℝ (TangentSpace I x)
      ((PseudoInnerProductSpace.sharpL (TangentSpace I x)).comp
        (cov.hessian (trivial I M ℝ) f x)).toLinearMap := by
  rw [divergence_apply, hcov.cov_gradient hf]

omit hcov in
/-- The trace of a scalar Hessian gives the Laplacian in every dimension. -/
lemma _root_.CovariantDerivative.IsPseudoLeviCivitaConnection.laplacian_eq_of_hessian_eq_smul
    [IsManifold I 2 M] (hc : cov.IsPseudoLeviCivitaConnection) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    {t : ℝ} (hh : (cov.hessian (trivial I M ℝ) f x :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
        t • PseudoInnerProductSpace.pseudoInnerSL) :
    laplacian I f x = finrank ℝ E * t := by
  rw [← hc.divergence_gradient_eq_laplacian hf.mdifferentiableAt_gradient,
    hc.isPseudoMetricCompatible.divergence_gradient_eq_trace_hessian hf]
  show PseudoInnerProductSpace.metricTrace (cov.hessian (trivial I M ℝ) f x :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = _
  rw [hh, PseudoInnerProductSpace.metricTrace_smul,
    PseudoInnerProductSpace.metricTrace_pseudoInnerSL, mul_comm]
  rfl

end CovariantDerivative.IsPseudoMetricCompatible
