/-
Copyright (c) 2025 Michael Rothgang. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Heather Macbeth, Patrick Massot, Michael Rothgang
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian

/-!
# Covariant derivatives of pseudo-Riemannian metrics

The covariant derivative of a nondegenerate symmetric form on a real vector bundle.

## i. Overview

Differentiating a fibrewise pairing produces two terms from the sections and one from the
metric. Subtracting the section terms gives a tensor even for indefinite metrics. In the
positive definite case this recovers Mathlib's compatibility predicate.

## ii. Key results

- `CovariantDerivative.derivPseudoMetricTensor_apply` evaluates the tensor on sections.
- `CovariantDerivative.isPseudoMetricCompatible_iff` characterizes metric connections by the
  Leibniz rule.
- `CovariantDerivative.isPseudoMetricCompatible_iff_isMetricCompatible` identifies the two
  notions on Riemannian bundles.

## iii. Table of contents

- A. The covariant derivative of the metric
- B. Compatibility and the positive definite case

## iv. References

- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Chapter 3.
  [ref: oneill_1983_semi_riemannian]
- Mathlib, `Geometry.Manifold.VectorBundle.CovariantDerivative.Metric`.

-/

@[expose] public section

open Bundle NormedSpace PseudoInnerProductSpace FiberBundle
open scoped Manifold ContDiff

/-!

## A. The covariant derivative of the metric

-/

section Metric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, PseudoInnerProductSpace ℝ (V x)] [FiberBundle F V]

local notation "⟪" σ ", " τ "⟫" => fun x ↦ pseudoInner ℝ (σ x) (τ x)

namespace CovariantDerivative

variable (cov : CovariantDerivative I F V)

/-- The Leibniz defect for two sections, before passing to the fibre. -/
noncomputable def derivPseudoMetricTensorAux (σ τ : Π x : M, V x) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  d% ⟪σ, τ⟫ x - pseudoInnerSL (E := (V x)) (τ x) ∘L cov σ x - pseudoInnerSL (E := (V x)) (σ x) ∘L
    cov τ x

/-- `derivPseudoMetricTensorAux` evaluated on a tangent vector. -/
@[simp]
lemma derivPseudoMetricTensorAux_apply (σ τ : Π x : M, V x) {x : M} (X₀ : TangentSpace I x) :
    derivPseudoMetricTensorAux I cov σ τ x X₀ =
      d% ⟪σ, τ⟫ x X₀ - pseudoInner ℝ (cov σ x X₀) (τ x) - pseudoInner ℝ (σ x) (cov τ x X₀) := by
  rw [real_pseudoInner_comm (τ x) (cov σ x X₀)]
  simp [derivPseudoMetricTensorAux, ← PseudoInnerProductSpace.pseudoInnerSL_apply]

variable [VectorBundle ℝ F V] [IsContMDiffPseudoRiemannianBundle I 1 F V] {x : M}

/-- `derivPseudoMetricTensorAux` is tensorial in the first section. -/
lemma tensorial_derivPseudoMetricTensorAux₁ (τ : Π x, V x) (hτ : MDiffAt (T% τ) x) :
    TensorialAt I F (derivPseudoMetricTensorAux I cov · τ x) x where
  smul hf hσ := by
    ext X₀
    simp [mvfderiv_fun_mul hf (hσ.pseudoInner_bundle hτ),
      cov.isCovariantDerivativeOnUniv.leibniz hσ hf, pseudoInner_add_left,
      real_pseudoInner_smul_left]
    ring
  add hσ hσ' := by
    ext X₀
    simp [mvfderiv_fun_add (hσ.pseudoInner_bundle hτ) (hσ'.pseudoInner_bundle hτ),
      cov.isCovariantDerivativeOnUniv.add hσ hσ', pseudoInner_add_left]
    ring

/-- `derivPseudoMetricTensorAux` is tensorial in the second section. -/
lemma tensorial_derivPseudoMetricTensorAux₂ (σ : Π x, V x) (hσ : MDiffAt (T% σ) x) :
    TensorialAt I F (derivPseudoMetricTensorAux I cov σ · x) x where
  smul hf hτ := by
    ext X₀
    simp [mvfderiv_fun_mul hf (hσ.pseudoInner_bundle hτ),
      cov.isCovariantDerivativeOnUniv.leibniz hτ hf, pseudoInner_add_right,
      pseudoInner_smul_right]
    ring
  add hτ hτ' := by
    ext X₀
    simp [mvfderiv_fun_add (hσ.pseudoInner_bundle hτ) (hσ.pseudoInner_bundle hτ'),
      cov.isCovariantDerivativeOnUniv.add hτ hτ', pseudoInner_add_right]
    ring

variable {I} [ContMDiffVectorBundle 1 F V I] in
/-- The tensor `(σ, τ, X) ↦ X g(σ, τ) - g(∇_X σ, τ) - g(σ, ∇_X τ)` defining when a connection
`∇` on a pseudo-Riemannian bundle `(M, V)` is compatible with the metric `g`. -/
noncomputable def derivPseudoMetricTensor [FiniteDimensional ℝ F] (x : M) :
    V x →L[ℝ] V x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  TensorialAt.mkHom₂ (derivPseudoMetricTensorAux I cov · · x) _
    (tensorial_derivPseudoMetricTensorAux₁ I cov) (tensorial_derivPseudoMetricTensorAux₂ I cov)

variable {I} [ContMDiffVectorBundle 1 F V I] in
/-- Predicate saying that a connection `∇` on a pseudo-Riemannian bundle `(V, g)` is compatible
with the ambient metric, i.e. for all differentiable vector fields `X` on `M` and sections `σ` and
`τ` of `V`, we have `X ⟨σ, τ⟩ = ⟨∇_X σ, τ⟩ + ⟨σ, ∇_X τ⟩`. -/
def IsPseudoMetricCompatible [FiniteDimensional ℝ F] : Prop :=
  derivPseudoMetricTensor cov = fun _ ↦ 0

variable {I} [ContMDiffVectorBundle 1 F V I] [FiniteDimensional ℝ F]

/-- Evaluation on differentiable sections is independent of the chosen extensions. -/
lemma derivPseudoMetricTensor_apply {x : M} {σ τ : Π y, V y}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) (u : TangentSpace I x) :
    cov.derivPseudoMetricTensor x (σ x) (τ x) u =
      d% ⟪σ, τ⟫ x u - pseudoInner ℝ (cov σ x u) (τ x) - pseudoInner ℝ (σ x) (cov τ x u) := by
  unfold derivPseudoMetricTensor
  rw [TensorialAt.mkHom₂_apply _ _ hσ hτ, derivPseudoMetricTensorAux_apply]

/-!

## B. Compatibility and the positive definite case

-/

/-- A connection preserves the metric exactly when it differentiates pairings by the Leibniz
rule. The direction is an arbitrary tangent vector at the point. -/
lemma isPseudoMetricCompatible_iff :
    cov.IsPseudoMetricCompatible ↔ ∀ {x : M} {σ τ : Π y, V y},
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → ∀ u : TangentSpace I x,
        d% ⟪σ, τ⟫ x u = pseudoInner ℝ (cov σ x u) (τ x) + pseudoInner ℝ (σ x) (cov τ x u) := by
  constructor
  · intro hm x σ τ hσ hτ u
    have e := cov.derivPseudoMetricTensor_apply hσ hτ u
    unfold IsPseudoMetricCompatible at hm
    rw [hm] at e
    rw [← sub_eq_zero, ← sub_sub]
    exact e.symm
  · intro h
    unfold IsPseudoMetricCompatible
    funext x
    ext v w u
    have hv := mdifferentiableAt_extend I F v
    have hw := mdifferentiableAt_extend I F w
    have e := cov.derivPseudoMetricTensor_apply hv hw u
    rw [h hv hw] at e
    simpa [add_sub_cancel_left] using e

end CovariantDerivative

end Metric

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

/-- The derivative of the induced pseudo-metric is Mathlib's covariant metric derivative. -/
lemma derivPseudoMetricTensor_eq_derivMetricTensor (cov : CovariantDerivative I F V) :
    cov.derivPseudoMetricTensor = cov.derivMetricTensor := by
  funext x
  ext v w u
  rw [cov.derivMetricTensor_apply_eq_extend]
  simp [derivPseudoMetricTensor, TensorialAt.mkHom₂_apply_eq_extend]

/-- For the pseudo-inner product induced by a Riemannian metric the compatibility conditions
agree. -/
lemma isPseudoMetricCompatible_iff_isMetricCompatible [IsManifold I 1 M]
    (cov : CovariantDerivative I F V) :
    cov.IsPseudoMetricCompatible ↔ cov.IsMetricCompatible := by
  rw [cov.isPseudoMetricCompatible_iff, cov.isMetricCompatible_iff]
  constructor
  · intro h x X σ τ _ hσ hτ
    exact h hσ hτ _
  · intro h x σ τ hσ hτ u
    simpa only [extend_apply_self, pseudoInner_eq_inner] using
      h (mdifferentiableAt_extend I E u) hσ hτ

end CovariantDerivative
