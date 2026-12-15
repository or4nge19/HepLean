/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.OpticalFunction
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricTrace

/-!
# Scalar Bochner identity in arbitrary signature

For a gradient field the acceleration is half the gradient of its metric square and the
derivative is self-adjoint.

## i. Overview

Substitution in the Raychaudhuri identity gives Bochner's formula
with the convention `Δ = div grad`. The square of the Hessian is the twice contracted tensor
product, including the signs of both inverse metrics.

## ii. Key results

* `CovariantDerivative.IsPseudoMetricCompatible.bochner` works with a connection whose torsion
  vanishes near the point.
* `PseudoRiemannian.bochner` is the formula for the metric Laplacian.
* `PseudoRiemannian.bochner_le` and `PseudoRiemannian.bochner_eq_iff` separate the definite
  inequalities and their equality case from the identity.

## iii. Table of contents

- A. Scalar Bochner identity in arbitrary signature

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.OpticalFunction`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth`
* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricTrace`
-/

/-!
## A. Scalar Bochner identity in arbitrary signature
-/

open Bundle Filter PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold ContDiff Topology

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace CovariantDerivative.IsPseudoMetricCompatible

variable [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {f : M → ℝ} {x : M}

/-- The acceleration of a gradient field is half the gradient of its metric square.
Only the torsion at the point enters. -/
lemma cov_gradient_self (hm : cov.IsPseudoMetricCompatible) (ht : cov.torsion x = 0)
    (hf : CMDiffAt 2 f x) :
    cov (gradient I f) x (gradient I f x) =
      (2 : ℝ)⁻¹ • gradient I (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)) x := by
  refine ext_pseudoInner_right (𝕜 := ℝ) fun v ↦ ?_
  have h := hm.mvfderiv_inner_eq (FiberBundle.extend E v) hf.mdifferentiableAt_gradient
    hf.mdifferentiableAt_gradient
  simp only [FiberBundle.extend_apply_self] at h
  rw [real_pseudoInner_smul_left, inner_gradient_left, h,
    real_pseudoInner_comm _ (gradient I f x), hm.cov_gradient_symmetric ht hf v]
  ring

/-- For a gradient the quadratic term in Raychaudhuri is the metric square of the Hessian. -/
lemma trace_cov_gradient_sq (hm : cov.IsPseudoMetricCompatible) (ht : cov.torsion x = 0)
    (hf : CMDiffAt 2 f x) :
    LinearMap.trace ℝ _ ((cov (gradient I f) x).toLinearMap ^ 2) =
      metricNormSq (cov.hessian (trivial I M ℝ) f x) := by
  have hsymm : ∀ a b, cov.hessian (trivial I M ℝ) f x a b =
      cov.hessian (trivial I M ℝ) f x b a := by
    intro a b
    rw [hm.hessian_eq_inner_cov_gradient hf, hm.hessian_eq_inner_cov_gradient hf,
      hm.cov_gradient_symmetric ht hf]
  rw [metricNormSq, metricInner_eq_trace_sharpL_of_transpose _ hsymm, hm.cov_gradient hf]
  rfl

variable [T2Space M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative cov 1]

/-- Bochner's formula for any metric connection torsion-free near the evaluation point. -/
lemma bochner (hm : cov.IsPseudoMetricCompatible) (ht : ∀ᶠ y in 𝓝 x, cov.torsion y = 0)
    (hf : CMDiffAt 3 f x) :
    2⁻¹ * cov.divergence (gradient I
      (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y))) x =
      metricNormSq (cov.hessian (trivial I M ℝ) f x) +
        pseudoInner ℝ (gradient I f x) (gradient I (cov.divergence (gradient I f)) x) +
        cov.ricci x (gradient I f x) (gradient I f x) := by
  have h2 := hf.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hg : CMDiffAt 2 (T% (gradient I f)) x := hf.gradient (n := 2)
  have ha := (hg.inner_tangentSpace hg).mdifferentiableAt_gradient
  have hd := cov.mdifferentiableAt_apply hg (h2.mdifferentiableAt_gradient)
  have he := cov.divergence_congr_of_eventuallyEq hd
    (Y := (2 : ℝ)⁻¹ • gradient I (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)))
    (mdifferentiableAt_const.smul_section ha) (by
      filter_upwards [ht, (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp h2] with y hy hfy
      exact hm.cov_gradient_self hy hfy)
  have hr := cov.mvfderiv_divergence_self ht.self_of_nhds hg
  rw [he, cov.divergence_const_smul _ ha, smul_eq_mul, hm.trace_cov_gradient_sq ht.self_of_nhds h2]
    at hr
  rw [inner_gradient_right]
  linarith

end CovariantDerivative.IsPseudoMetricCompatible

namespace PseudoRiemannian

variable [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [T2Space M] {f : M → ℝ} {x : M}

/-- Bochner's identity for a scalar function, valid for every signature. -/
lemma bochner (hf : CMDiffAt 3 f x) :
    2⁻¹ * laplacian I (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)) x =
      metricNormSq ((pseudoLeviCivitaConnection I M).hessian (trivial I M ℝ) f x) +
        pseudoInner ℝ (gradient I f x) (gradient I (laplacian I f) x) +
        (pseudoLeviCivitaConnection I M).ricci x (gradient I f x) (gradient I f x) :=
  (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).bochner
    (.of_forall fun y ↦ congrFun (torsion_pseudoLeviCivitaConnection_eq_zero I) y) hf

/-- Dropping the Hessian square is valid for both positive and negative definite metrics. -/
lemma bochner_le (hf : CMDiffAt 3 f x)
    (hd : PseudoInnerProductSpace.index (TangentSpace I x) = 0 ∨
      PseudoInnerProductSpace.coindex (TangentSpace I x) = 0) :
    pseudoInner ℝ (gradient I f x) (gradient I (laplacian I f) x) +
      (pseudoLeviCivitaConnection I M).ricci x (gradient I f x) (gradient I f x) ≤
        2⁻¹ * laplacian I (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)) x := by
  rw [bochner hf, add_assoc]
  exact le_add_of_nonneg_left (metricNormSq_nonneg_of_index_eq_zero_or_coindex_eq_zero hd _)

/-- For either definite signature equality in Bochner's estimate detects zero Hessian. -/
lemma bochner_eq_iff_of_definite (hf : CMDiffAt 3 f x)
    (hd : PseudoInnerProductSpace.index (TangentSpace I x) = 0 ∨
      PseudoInnerProductSpace.coindex (TangentSpace I x) = 0) :
    2⁻¹ * laplacian I (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)) x =
      pseudoInner ℝ (gradient I f x) (gradient I (laplacian I f) x) +
        (pseudoLeviCivitaConnection I M).ricci x (gradient I f x) (gradient I f x) ↔
      (pseudoLeviCivitaConnection I M).hessian (trivial I M ℝ) f x = 0 := by
  rw [bochner hf, add_assoc, add_eq_right, metricNormSq_eq_zero_iff_of_definite hd]

/-- For a positive definite metric equality in the Bochner estimate detects zero Hessian. -/
lemma bochner_eq_iff (hf : CMDiffAt 3 f x)
    (hp : ∀ v : TangentSpace I x, v ≠ 0 → 0 < pseudoInner ℝ v v) :
    2⁻¹ * laplacian I (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)) x =
      pseudoInner ℝ (gradient I f x) (gradient I (laplacian I f) x) +
        (pseudoLeviCivitaConnection I M).ricci x (gradient I f x) (gradient I f x) ↔
      (pseudoLeviCivitaConnection I M).hessian (trivial I M ℝ) f x = 0 :=
  bochner_eq_iff_of_definite hf
    (.inl (index_eq_zero_of_posDef fun v hv ↦ by simpa using hp v hv))

end PseudoRiemannian
