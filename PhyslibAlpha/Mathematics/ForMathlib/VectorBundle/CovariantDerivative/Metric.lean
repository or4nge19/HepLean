/-
Copyright (c) 2025 Michael Rothgang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Michael Rothgang, Heather Macbeth, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Defs
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Sharp
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.NormedSpace

/-!
# Metric connections

This file studies the connections on a pseudo-Riemannian vector bundle which are compatible with
the ambient metric.

## i. Overview

A bundled connection `∇` on a pseudo-Riemannian vector bundle `(V, g)` is
compatible with the metric `g` if and only if the differentiated metric tensor `∇ g` (defined by
`(X, σ, τ) ↦ 𝓛_X g(σ, τ) - g(∇_X σ, τ) - g(σ, ∇_X τ)`) vanishes on all differentiable vector fields
`X` and differentiable sections `σ`, `τ`.

Positivity of `g` is used nowhere: the compatibility tensor needs only bilinearity, symmetry and
smoothness of the pairing. The statements therefore take `PseudoInnerProductSpace` fibres, which
is the generality they actually have. Riemannian bundles are included with no adapter, via
`InnerProductSpace.toPseudoInnerProductSpace`.

## ii. Key results

The compatibility tensor is `CovariantDerivative.derivPseudoMetricTensor`, and a connection is
compatible, `CovariantDerivative.IsPseudoMetricCompatible`, when it vanishes.

* `CovariantDerivative.derivPseudoMetricTensor_apply` and
  `CovariantDerivative.derivPseudoMetricTensor_apply_eq_extend` give formulas for applying
  the compatibility tensor at `x` to vector fields and sections which are differentiable at `x`,
  resp. to extensions of tangent vectors and sections at `x` to differentiable vector fields and
  sections near `x`.
* `CovariantDerivative.isPseudoMetricCompatible_iff`: a connection is compatible exactly when
  `X ⟨σ, τ⟩ = ⟨∇_X σ, τ⟩ + ⟨σ, ∇_X τ⟩` for differentiable fields and sections.

## iii. Table of contents

- A. Compatible connections

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic`
-/
open Bundle NormedSpace PseudoInnerProductSpace
open scoped Manifold ContDiff

variable
  -- Let `M` be a real manifold modeled on `(E, H)`
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  -- Let `V` be a bundle over `M` with standard fiber `F`.
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, PseudoInnerProductSpace ℝ (V x)] [FiberBundle F V]

/-!
## A. Compatible connections

A connection on `V` is compatible with the metric on `V` iff `𝓛_X ⟨σ, τ⟩ = ⟨∇_X σ, τ⟩ + ⟨σ, ∇_X τ⟩`
holds for all sufficiently nice vector fields `X` on `M` and sections `σ`, `τ` of `V`.
The left hand side is the Lie derivative of the function `⟨σ, τ⟩` w.r.t. the vector field `X`:
its value at `x` is `df(X x)`, where `f := ⟨σ, τ⟩` (ie. `X` is seen a derivation on the algebra
of functions on the base manifold acting on the function `⟨σ, τ⟩`).
In our definition, we ask for this identity to hold at each `x : M`, whenever `X`, `σ` and `τ` are
differentiable at `x`.
-/

variable {σ σ' τ : Π x : M, V x}

local notation "⟪" σ ", " τ "⟫" => fun x ↦ pseudoInner ℝ (σ x) (τ x)

namespace CovariantDerivative

-- Let `cov` be a covariant derivative on `V`.
variable (cov : CovariantDerivative I F V)

/-- Local notation for a covariant derivative on a vector bundle acting on a vector field and a
section. -/
local syntax "∇" term:arg term : term
local macro_rules | `(∇ $X $σ) => `(fun (x : M) ↦ cov $σ x ($X x))

-- From now on, assume `V` is a vector bundle endowed with a `C¹` pseudo-Riemannian metric.
variable [VectorBundle ℝ F V] [IsContMDiffPseudoRiemannianBundle I 1 F V] {x : M}

variable {X : Π x : M, TangentSpace I x}

variable {I} [ContMDiffVectorBundle 1 F V I] in
public lemma derivPseudoMetricTensor_apply [FiniteDimensional ℝ F] (x : M)
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    cov.derivPseudoMetricTensor x (σ x) (τ x) (X x) =
    d% ⟪σ, τ⟫ x (X x) - ⟪∇ X σ, τ⟫ x - ⟪σ, ∇ X τ⟫ x := by
  unfold derivPseudoMetricTensor
  rw [TensorialAt.mkHom₂_apply _ _ hσ hτ, derivPseudoMetricTensorAux_apply]

variable {I} [ContMDiffVectorBundle 1 F V I] in
public lemma derivPseudoMetricTensor_apply_eq_extend [FiniteDimensional ℝ F]
    (X₀ : TangentSpace I x) (σ₀ τ₀ : V x) :
    cov.derivPseudoMetricTensor x σ₀ τ₀ X₀ =
      d% ⟪(FiberBundle.extend F σ₀), (FiberBundle.extend F τ₀)⟫ x X₀
        - pseudoInner ℝ (cov (FiberBundle.extend F σ₀) x X₀) τ₀
        - pseudoInner ℝ σ₀ (cov (FiberBundle.extend F τ₀) x X₀) := by
  simp [derivPseudoMetricTensor, TensorialAt.mkHom₂_apply_eq_extend]

variable {I} [ContMDiffVectorBundle 1 F V I]

/-- Metric compatibility is precisely the vanishing of the native covariant metric tensor.
This interface needs no regularity assumption on the base manifold. -/
public lemma isPseudoMetricCompatible_iff_derivPseudoMetricTensor_eq_zero
    [FiniteDimensional ℝ F] :
    cov.IsPseudoMetricCompatible ↔ cov.derivPseudoMetricTensor = fun _ ↦ 0 := Iff.rfl

variable {cov} in
public lemma IsPseudoMetricCompatible.mvfderiv_inner_eq [FiniteDimensional ℝ F]
    (hcov : cov.IsPseudoMetricCompatible) {x : M} (X : Π x, TangentSpace I x) {σ τ : (x : M) → V x}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    d% ⟪σ, τ⟫ x (X x) = ⟪∇ X σ, τ⟫ x + ⟪σ, ∇ X τ⟫ x := by
  have H := congr($hcov x (σ x) (τ x) (X x))
  simp [derivPseudoMetricTensor_apply _ _ hσ hτ] at H
  linear_combination H

variable [IsManifold I 1 M]

public lemma isPseudoMetricCompatible_iff [FiniteDimensional ℝ F] :
    cov.IsPseudoMetricCompatible ↔ ∀ {x : M} {X : Π x, TangentSpace I x} {σ τ : (x : M) → V x},
      MDiffAt (T% X) x → MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      d% ⟪σ, τ⟫ x (X x) = ⟪∇ X σ, τ⟫ x + ⟪σ, ∇ X τ⟫ x := by
  refine ⟨fun hcov x X σ τ hX ↦ hcov.mvfderiv_inner_eq X, fun h ↦ ?_⟩
  funext x
  refine VectorBundle.injective_eval_mdifferentiableAt_sec I F V
    (V x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x ?_
  ext1 σ; ext1 hσ
  apply VectorBundle.injective_eval_mdifferentiableAt_sec I F; ext1 τ; ext1 hτ
  apply VectorBundle.injective_eval_mdifferentiableAt_sec I E (TangentSpace I); ext X hX
  simp (disch := assumption) [derivPseudoMetricTensor_apply]
  linear_combination h hX hσ hτ

end CovariantDerivative
