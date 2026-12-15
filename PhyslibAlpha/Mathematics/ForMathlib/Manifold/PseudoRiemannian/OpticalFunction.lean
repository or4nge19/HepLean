/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullCongruence
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hessian
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian.Function

/-!
# Optical functions

For a metric connection whose torsion vanishes at `x`, the covariant derivative of the gradient
of a `C²` function is symmetric at `x`, as its Hessian is: a gradient congruence is twist-free.

## i. Overview

If
moreover `grad f` is null near `x` (the eikonal equation `⟪grad f, grad f⟫ = 0`, which makes `f` an
optical function), differentiating the eikonal equation gives `∇_{grad f} grad f = 0` at `x`: the
integral curves of `grad f` are affinely parametrized null geodesics. Both are pointwise
identities, in every signature.

## ii. Key results

* `CovariantDerivative.IsPseudoMetricCompatible.cov_gradient_symmetric`:
  `⟪∇_v grad f, w⟫ = ⟪∇_w grad f, v⟫`.
* `CovariantDerivative.IsPseudoMetricCompatible.cov_gradient_self_eq_zero_of_eikonal`: a null
  gradient field is affinely geodesic.

## iii. Table of contents

- A. Optical functions

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullCongruence`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hessian`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian.Function`
-/

/-!
## A. Optical functions
-/

public section

open Bundle PseudoRiemannian PseudoInnerProductSpace Filter
open scoped Manifold ContDiff Topology

namespace CovariantDerivative.IsPseudoMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {f : M → ℝ} {x : M}

/-- The covariant derivative of a gradient is symmetric: a gradient congruence has no twist. The
signature of the metric does not enter. -/
lemma cov_gradient_symmetric (hm : cov.IsPseudoMetricCompatible) (ht : cov.torsion x = 0)
    (hf : CMDiffAt 2 f x) (v w : TangentSpace I x) :
    pseudoInner ℝ (cov (gradient I f) x v) w = pseudoInner ℝ (cov (gradient I f) x w) v := by
  rw [← hm.hessian_eq_inner_cov_gradient hf, ← hm.hessian_eq_inner_cov_gradient hf]
  have h := cov.hessian_trivial_sub_hessian_trivial hf v w
  simpa [ht, sub_eq_zero] using h

/-- A null gradient field is affinely geodesic. Only the eikonal equation near the point is
used. -/
lemma cov_gradient_self_eq_zero_of_eikonal (hm : cov.IsPseudoMetricCompatible)
    (ht : cov.torsion x = 0)
    (hf : CMDiffAt 2 f x)
    (hnull : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (gradient I f y) (gradient I f y) = 0) :
    cov (gradient I f) x (gradient I f x) = 0 := by
  refine eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_
  rw [hm.cov_gradient_symmetric ht hf, real_pseudoInner_comm]
  exact hm.inner_cov_eq_zero_of_null hf.mdifferentiableAt_gradient hnull w

end CovariantDerivative.IsPseudoMetricCompatible
