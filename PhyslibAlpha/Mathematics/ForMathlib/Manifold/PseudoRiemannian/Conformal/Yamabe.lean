/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.Transformation

/-!
# The conformal Laplacian in arbitrary signature

On functions of weight `(2-n)/2`, the first-order terms in the Laplacian and the
zeroth-order terms from scalar curvature cancel.

## i. Overview

With `Δ = div grad` the operator
is `Δ - (n-2) scal / (4(n-1))`. The two-dimensional specialization is the usual
conformal transformation of the Laplacian.

## ii. Key results

* `hessian_trivial_eq_sub_difference`
* `divergence_gradient_exp`
* `yamabeOperator`
* `IsPseudoLeviCivitaConnection.yamabeOperator_exp_two_mul`

## iii. Table of contents

- A. The conformal Laplacian in arbitrary signature

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.Transformation`
-/

/-!
## A. The conformal Laplacian in arbitrary signature
-/

public section

open Bundle Module PseudoInnerProductSpace PseudoRiemannian
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {φ ψ : M → ℝ} {x : M}

section Laplacian

variable [IsManifold I 2 M]
  {cov D : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- Change in the Hessian on changing the tangent connection. -/
lemma hessian_trivial_eq_sub_difference
    (cov D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hψ : ContMDiffAt I 𝓘(ℝ) 2 ψ x) (u v : TangentSpace I x) :
    D.hessian (trivial I M ℝ) ψ x u v =
      cov.hessian (trivial I M ℝ) ψ x u v - mvfderiv I ψ x (D.difference cov x v u) := by
  have hv := FiberBundle.mdifferentiableAt_extend I E v
  have h := D.hessian_trivial_apply hψ hv u
  have k := cov.hessian_trivial_apply hψ hv u
  simp only [FiberBundle.extend_apply_self] at h k
  rw [h, k, difference_apply_eq_extend, sub_apply, map_sub]
  ring

/-- Laplacian of a function after conformal change. One derivative of the factor
provides the connection difference and two derivatives of the test function give its Hessian. -/
lemma IsPseudoLeviCivitaConnection.divergence_gradient_exp_two_mul
    (hc : cov.IsPseudoLeviCivitaConnection)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    (hD : let _h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _)
            (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul hφ)
          letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
            (fun _ ↦ (Real.exp_pos _).ne')
          D.IsPseudoLeviCivitaConnection) (hψ : ContMDiffAt I 𝓘(ℝ) 2 ψ x) :
    (letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
       (fun _ ↦ (Real.exp_pos _).ne')
     D.divergence (gradient I ψ) x) = (Real.exp (2 * φ x))⁻¹ *
      (laplacian I ψ x + ((finrank ℝ E : ℝ) - 2) *
        pseudoInner ℝ (gradient I φ x) (gradient I ψ x)) := by
  have he := hc.difference_exp_two_mul hφ hD
  let a := mvfderiv I φ x
  let b := mvfderiv I ψ x
  have hh : D.hessian (trivial I M ℝ) ψ x =
      cov.hessian (trivial I M ℝ) ψ x - a.smulRight b - b.smulRight a +
        b (sharpL _ a) • pseudoInnerSL := by
    ext u v
    rw [cov.hessian_trivial_eq_sub_difference D hψ u v, he, weylTerm_apply]
    have hg : pseudoInnerSL (𝕜 := ℝ) u v = pseudoInner ℝ u v := rfl
    simp only [map_sub, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, sub_apply,
      ContinuousLinearMap.smulRight_apply, hg, a, b]
    rw [real_pseudoInner_comm u v]
    ring
  have ht : metricTrace (cov.hessian (trivial I M ℝ) ψ x) = laplacian I ψ x :=
    (hc.isPseudoMetricCompatible.divergence_gradient_eq_trace_hessian hψ).symm.trans
      (hc.divergence_gradient_eq_laplacian hψ.mdifferentiableAt_gradient)
  have hn : finrank ℝ (TangentSpace I x) = finrank ℝ E := rfl
  have hg : a (sharpL _ b) = pseudoInner ℝ (gradient I φ x) (gradient I ψ x) :=
    (inner_gradient_left φ x _).symm
  have hg' : b (sharpL _ a) = pseudoInner ℝ (gradient I φ x) (gradient I ψ x) :=
    (inner_gradient_right ψ x _).symm
  let : NeZero (Real.exp (2 * φ x)) := ⟨(Real.exp_pos _).ne'⟩
  have hs := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _)
    (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul hφ)
  have hl := (letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
                (fun _ ↦ (Real.exp_pos _).ne')
              hD.isPseudoMetricCompatible.divergence_gradient_eq_trace_hessian hψ)
  refine hl.trans ((metricTrace_rescale (Real.exp (2 * φ x))
    (D.hessian (trivial I M ℝ) ψ x)).trans ?_)
  rw [hh, metricTrace_add, metricTrace_sub, metricTrace_sub, metricTrace_smul_pseudoInnerSL,
    metricTrace_smulRight, metricTrace_smulRight, hn, ht, hg, hg']
  ring

/-- The Laplacian chain rule for an exponential weight, without metric compatibility. -/
lemma divergence_gradient_exp
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) :
    cov.divergence (gradient I (Real.exp ∘ φ)) x =
      Real.exp (φ x) * (cov.divergence (gradient I φ) x +
        pseudoInner ℝ (gradient I φ x) (gradient I φ x)) := by
  simpa only [Real.deriv_exp, mul_add] using
    cov.divergence_gradient_comp Real.contDiff_exp.contDiffAt hφ

end Laplacian

variable [T2Space M] [IsManifold I 2 M]
  {cov D : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative D 1]

variable (cov) in
/-- The Yamabe operator with the `div grad` sign convention, evaluated with the given
connection. For Levi-Civita the second order term agrees with the metric Laplacian on
twice differentiable germs. -/
@[expose] noncomputable def yamabeOperator (ψ : M → ℝ) (x : M) : ℝ :=
  cov.divergence (gradient I ψ) x -
    ((finrank ℝ E : ℝ) - 2) / (4 * ((finrank ℝ E : ℝ) - 1)) * cov.scalarCurvature x * ψ x

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- Conformal covariance of the Yamabe operator. The input and output weights differ
by two, including for indefinite metrics. -/
lemma IsPseudoLeviCivitaConnection.yamabeOperator_exp_two_mul
    (hc : cov.IsPseudoLeviCivitaConnection)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hD : let _h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _)
            (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul (hφ.of_le one_le_two))
          letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
            (fun _ ↦ (Real.exp_pos _).ne')
          D.IsPseudoLeviCivitaConnection) (hψ : ContMDiffAt I 𝓘(ℝ) 2 ψ x)
    (hn : finrank ℝ E ≠ 1) :
    (letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
       (fun _ ↦ (Real.exp_pos _).ne')
     D.yamabeOperator ψ x) =
      (Real.exp (2 * φ x))⁻¹ * (Real.exp ((((finrank ℝ E : ℝ) - 2) / 2) * φ x))⁻¹ *
        cov.yamabeOperator ((Real.exp ∘ ((((finrank ℝ E : ℝ) - 2) / 2) • φ)) * ψ) x := by
  let p := ((finrank ℝ E : ℝ) - 2) / 2
  have hp₀ : ContMDiff I 𝓘(ℝ) 2 (fun _ : M ↦ p) := contMDiff_const
  have hp : ContMDiff I 𝓘(ℝ) 2 (p • φ) := hp₀.smul hφ
  have hw := Real.contDiff_exp.comp_contMDiff hp
  have hg := gradient_comp (I := I) (Real.hasDerivAt_exp _) ((hp x).mdifferentiableAt two_ne_zero)
  have hl := hc.divergence_gradient_exp_two_mul (hφ.of_le one_le_two) hD hψ
  have hs := hc.scalarCurvature_exp_two_mul hφ hD x
  have hn' : (finrank ℝ E : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  unfold yamabeOperator
  rw [hl, hs, cov.divergence_gradient_mul (hw x) hψ, cov.divergence_gradient_exp (hp x), hg,
    cov.divergence_gradient_const_smul p (hφ x),
    hc.divergence_gradient_eq_laplacian hψ.mdifferentiableAt_gradient,
    hc.divergence_gradient_eq_laplacian (hφ x).mdifferentiableAt_gradient]
  simp only [p, gradient_smul, real_pseudoInner_smul_left, pseudoInner_smul_right,
    Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Function.comp_apply]
  field_simp
  ring

end CovariantDerivative
