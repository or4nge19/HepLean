/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Metric
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Pullback

/-!
# Pullback of metric-compatible connections

Along a `C¹` map `f`, the covariant derivative of the metric for the pullback connection on
`f *ᵖ V` is that of the original connection composed with the derivative of `f`.

## i. Overview

Hence a metric
connection pulls back to a metric connection for the pullback metric, and along a curve the
derivative of `⟪σ, τ⟫` is `⟪∇σ, τ⟫ + ⟪σ, ∇τ⟫` for the covariant derivative along the curve.

## ii. Key results

* `CovariantDerivative.derivPseudoMetricTensor_pullback`: the derivative of the metric pulls back.
* `CovariantDerivative.IsPseudoMetricCompatible.pullback`: metric connections pull back.
* `CovariantDerivative.IsPseudoMetricCompatible.deriv_inner_covDerivAlong`: the product rule along a
  curve.

## iii. Table of contents

- A. Pullback of metric-compatible connections

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Metric`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Pullback`
-/

/-!
## A. Pullback of metric-compatible connections
-/

public section

open Bundle FiberBundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [∀ y, PseudoInnerProductSpace ℝ (V y)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I'] [IsContMDiffPseudoRiemannianBundle I' 1 F V]

/-- The covariant derivative of the metric for the pullback connection along `f` is that of the
original connection in the direction of the derivative of `f`. -/
lemma derivPseudoMetricTensor_pullback (cov : CovariantDerivative I' F V)
    (f : C^1⟮I, M; I', M'⟯) (x : M) (v w : ((f : M → M') *ᵖ V) x)
    (u : TangentSpace I x) :
    (cov.pullback f).derivPseudoMetricTensor x v w u =
      cov.derivPseudoMetricTensor (f x) v w (mfderiv I I' f x u) := by
  change V (f x) at v w
  let σ := extend F (show V (f x) from v)
  let τ := extend F (show V (f x) from w)
  have hσ : MDiffAt (T% σ) (f x) := mdifferentiableAt_extend I' F _
  have hτ : MDiffAt (T% τ) (f x) := mdifferentiableAt_extend I' F _
  have hf := f.contMDiff.mdifferentiable (by simp) x
  have hl := (cov.pullback f).derivPseudoMetricTensor_apply (X := fun _ ↦ u) x
    (hσ.pullback_section hf) (hτ.pullback_section hf)
  have hr := cov.derivPseudoMetricTensor_apply (X := fun _ ↦ mfderiv I I' f x u) (f x) hσ hτ
  have hd := mvfderiv_comp x (hσ.pseudoInner_bundle hτ) hf
  have hσc := cov.pullback_apply_section f hσ
  have hτc := cov.pullback_apply_section f hτ
  simp only [σ, τ, extend_apply_self] at hl hr
  rw [hl, hr]
  rw [hσc, hτc]
  change (mvfderiv I ((fun y ↦ pseudoInner ℝ (σ y) (τ y)) ∘ f) x) u - _ - _ = _
  rw [hd]
  rfl

/-- A metric-compatible connection pulls back to a metric-compatible connection. -/
lemma IsPseudoMetricCompatible.pullback {cov : CovariantDerivative I' F V}
    (hcov : cov.IsPseudoMetricCompatible) (f : C^1⟮I, M; I', M'⟯) :
    (cov.pullback f).IsPseudoMetricCompatible := by
  rw [isPseudoMetricCompatible_iff_derivPseudoMetricTensor_eq_zero] at hcov ⊢
  funext x
  ext v w u
  rw [derivPseudoMetricTensor_pullback]
  change cov.derivPseudoMetricTensor (f x) v w (mfderiv I I' f x u) = 0
  rw [hcov]
  rfl

/-- The product rule for the metric pairing of two sections along a curve. -/
lemma IsPseudoMetricCompatible.deriv_inner_covDerivAlong {cov : CovariantDerivative I' F V}
    (hcov : cov.IsPseudoMetricCompatible) (γ : C^1⟮𝓘(ℝ), ℝ; I', M'⟯)
    {σ τ : Π t, ((γ : ℝ → M') *ᵖ V) t} {t : ℝ}
    (hσ : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, F))
      (fun t ↦ (⟨t, σ t⟩ : TotalSpace F ((γ : ℝ → M') *ᵖ V))) t)
    (hτ : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, F))
      (fun t ↦ (⟨t, τ t⟩ : TotalSpace F ((γ : ℝ → M') *ᵖ V))) t) :
    deriv (fun t ↦ pseudoInner ℝ (σ t) (τ t)) t =
      pseudoInner ℝ (cov.covDerivAlong γ σ t) (τ t) +
        pseudoInner ℝ (σ t) (cov.covDerivAlong γ τ t) := by
  simp only [covDerivAlong_eq_pullback]
  have h := (hcov.pullback γ).mvfderiv_inner_eq
    (fun t ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) hσ hτ
  have hd : mvfderiv 𝓘(ℝ) (fun t ↦ pseudoInner ℝ (σ t) (τ t)) t
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) =
      deriv (fun t ↦ pseudoInner ℝ (σ t) (τ t)) t := by
    rw [mvfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ)
  rw [hd] at h
  exact h

end CovariantDerivative
