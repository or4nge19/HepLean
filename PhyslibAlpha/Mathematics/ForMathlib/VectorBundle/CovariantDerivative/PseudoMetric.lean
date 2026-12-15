/-
Copyright (c) 2025 Michael Rothgang. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Heather Macbeth, Patrick Massot, Michael Rothgang
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian
import Mathlib.Tactic.Ring

/-!
# Covariant derivatives of pseudo-Riemannian metrics

The covariant derivative of a nondegenerate symmetric form on a real vector bundle.

## i. Overview

Differentiating a fibrewise pairing produces two terms from the sections and one from the
metric. Compatibility means that the pairing of differentiable sections is differentiable
and satisfies the Leibniz rule. This makes sense in arbitrary fibre dimension. In finite
dimension the defect defines a tensor. For a Riemannian bundle its vanishing recovers
Mathlib's compatibility predicate.

On the tangent bundle, prescribing the covariant metric derivative and torsion determines
the connection on differentiable fields. The Koszul formula recovers the pairing of the
covariant derivative with each test field. Nondegeneracy then determines the derivative.

## ii. Key results

- `CovariantDerivative.derivPseudoMetricTensor_apply` evaluates the tensor on sections.
- `CovariantDerivative.isPseudoMetricCompatible_iff` characterizes metric connections by the
  Leibniz rule on a C¹ pseudo-Riemannian bundle.
- `CovariantDerivative.isPseudoMetricCompatible_neg_iff` allows either metric sign.
- `CovariantDerivative.isPseudoMetricCompatible_iff_derivPseudoMetricTensor_eq_zero` tests
  compatibility by a tensor in finite dimension.
- `CovariantDerivative.isPseudoMetricCompatible_iff_isMetricCompatible` identifies the two
  notions on Riemannian bundles.
- `CovariantDerivative.two_mul_pseudoInner_apply` gives the Koszul formula with torsion.
- `CovariantDerivative.eq_of_torsion_eq_of_derivPseudoMetricTensor_eq` gives pointwise
  uniqueness, including the Levi-Civita case.

## iii. Table of contents

- A. The covariant derivative of the metric
- B. Compatibility and the positive definite case
- C. The Koszul formula for tangent connections

## iv. References

- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Chapter 3.
  [ref: oneill_1983_semi_riemannian]
- Mathlib, `Geometry.Manifold.VectorBundle.CovariantDerivative.Metric` and
  `Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita`.

-/

@[expose] public section

open Bundle NormedSpace PseudoInnerProductSpace FiberBundle
open scoped Manifold ContDiff

/-!

## A. The covariant derivative of the metric

-/

namespace CovariantDerivative

local notation "⟪" σ ", " τ "⟫" => fun x ↦ pseudoInner ℝ (σ x) (τ x)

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

variable {I} in
/-- A connection preserves the metric if pairings of sections differentiable at a point
are differentiable there and obey the Leibniz rule. Requiring differentiability rules out
a spurious zero derivative for a nonsmooth pairing. -/
def IsPseudoMetricCompatible : Prop :=
  ∀ {x : M} {σ τ : Π y, V y}, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
    MDiffAt ⟪σ, τ⟫ x ∧ derivPseudoMetricTensorAux I cov σ τ x = 0

section Tensor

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

variable {I} [ContMDiffVectorBundle 1 F V I] [FiniteDimensional ℝ F]

/-- Evaluation on differentiable sections is independent of the chosen extensions. -/
lemma derivPseudoMetricTensor_apply {x : M} {σ τ : Π y, V y}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) (u : TangentSpace I x) :
    cov.derivPseudoMetricTensor x (σ x) (τ x) u =
      d% ⟪σ, τ⟫ x u - pseudoInner ℝ (cov σ x u) (τ x) - pseudoInner ℝ (σ x) (cov τ x u) := by
  unfold derivPseudoMetricTensor
  rw [TensorialAt.mkHom₂_apply _ _ hσ hτ, derivPseudoMetricTensorAux_apply]

end Tensor

/-!

## B. Compatibility and the positive definite case

-/

variable {I}

/-- Reversing the sign of the fibre metric preserves exactly the same connections. -/
lemma isPseudoMetricCompatible_neg_iff :
    (letI := fun x ↦ PseudoInnerProductSpace.neg ℝ (V x)
     cov.IsPseudoMetricCompatible) ↔ cov.IsPseudoMetricCompatible := by
  unfold IsPseudoMetricCompatible
  refine forall_congr' fun x ↦ forall_congr' fun σ ↦ forall_congr' fun τ ↦ ?_
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ and_congr ?_ ?_
  · exact mdifferentiableAt_neg (f := ⟪σ, τ⟫)
  · simp only [ContinuousLinearMap.ext_iff, derivPseudoMetricTensorAux_apply, pseudoInner_neg,
      mvfderiv_fun_neg, neg_apply, zero_apply, sub_eq_add_neg, ← neg_add, neg_eq_zero]

variable [VectorBundle ℝ F V] [IsContMDiffPseudoRiemannianBundle I 1 F V]

/-- For a C¹ fibre metric it suffices to check the Leibniz rule. The direction is an
arbitrary tangent vector at the point. -/
lemma isPseudoMetricCompatible_iff :
    cov.IsPseudoMetricCompatible ↔ ∀ {x : M} {σ τ : Π y, V y},
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → ∀ u : TangentSpace I x,
        d% ⟪σ, τ⟫ x u = pseudoInner ℝ (cov σ x u) (τ x) + pseudoInner ℝ (σ x) (cov τ x u) := by
  constructor
  · intro hm x σ τ hσ hτ u
    rw [← sub_eq_zero, ← sub_sub, ← derivPseudoMetricTensorAux_apply]
    exact DFunLike.congr_fun (hm hσ hτ).2 u
  · intro h x σ τ hσ hτ
    refine ⟨hσ.pseudoInner_bundle hτ, ContinuousLinearMap.ext fun u ↦ ?_⟩
    simp only [derivPseudoMetricTensorAux_apply, h hσ hτ, add_sub_cancel_left, sub_self,
      zero_apply]

variable [ContMDiffVectorBundle 1 F V I] [FiniteDimensional ℝ F]

/-- In finite fibre dimension compatibility is equivalent to vanishing of the covariant
derivative of the metric. -/
lemma isPseudoMetricCompatible_iff_derivPseudoMetricTensor_eq_zero :
    cov.IsPseudoMetricCompatible ↔ cov.derivPseudoMetricTensor = fun _ ↦ 0 := by
  rw [cov.isPseudoMetricCompatible_iff]
  constructor
  · intro h
    funext x
    ext v w u
    have hv := mdifferentiableAt_extend I F v
    have hw := mdifferentiableAt_extend I F w
    have e := cov.derivPseudoMetricTensor_apply hv hw u
    rw [h hv hw] at e
    simpa [add_sub_cancel_left] using e
  · intro hm x σ τ hσ hτ u
    have e := cov.derivPseudoMetricTensor_apply hσ hτ u
    rw [hm] at e
    rw [← sub_eq_zero, ← sub_sub]
    exact e.symm

end Metric

section Riemannian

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

end Riemannian

/-!

## C. The Koszul formula for tangent connections

-/

section Koszul

open VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {x : M} {X Y Z : ∀ y : M, TangentSpace I y}

/-- The Koszul formula with torsion and the covariant derivative of the metric retained.
It determines the connection from these two tensors in every signature. -/
lemma two_mul_pseudoInner_apply (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    2 * pseudoInner ℝ (cov Y x (X x)) (Z x) =
      d% ⟪Y, Z⟫ x (X x) + d% ⟪X, Z⟫ x (Y x) - d% ⟪X, Y⟫ x (Z x)
        - cov.derivPseudoMetricTensor x (Y x) (Z x) (X x)
        - cov.derivPseudoMetricTensor x (X x) (Z x) (Y x)
        + cov.derivPseudoMetricTensor x (X x) (Y x) (Z x)
        + pseudoInner ℝ (cov.torsion x (X x) (Y x) + mlieBracket I X Y x) (Z x)
        - pseudoInner ℝ (cov.torsion x (Y x) (Z x) + mlieBracket I Y Z x) (X x)
        + pseudoInner ℝ (cov.torsion x (Z x) (X x) + mlieBracket I Z X x) (Y x) := by
  rw [cov.derivPseudoMetricTensor_apply hY hZ, cov.derivPseudoMetricTensor_apply hX hZ,
    cov.derivPseudoMetricTensor_apply hX hY, cov.torsion_apply hX hY,
    cov.torsion_apply hY hZ, cov.torsion_apply hZ hX]
  simp only [sub_add_cancel, pseudoInner_sub_left, real_pseudoInner_comm]
  ring

/-- Two tangent connections with the same torsion and covariant metric derivative at a
point agree there on every differentiable field. Taking both tensors zero gives uniqueness
of the Levi-Civita connection. -/
lemma eq_of_torsion_eq_of_derivPseudoMetricTensor_eq
    {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (ht : cov.torsion x = cov'.torsion x)
    (hg : cov.derivPseudoMetricTensor x = cov'.derivPseudoMetricTensor x)
    (hY : MDiffAt (T% Y) x) : cov Y x = cov' Y x := by
  refine ContinuousLinearMap.ext fun u ↦ ext_pseudoInner_right (𝕜 := ℝ) fun w ↦ ?_
  have hu := mdifferentiableAt_extend I E u
  have hw := mdifferentiableAt_extend I E w
  have h := cov.two_mul_pseudoInner_apply hu hY hw
  rw [ht, hg, ← cov'.two_mul_pseudoInner_apply hu hY hw] at h
  simp only [extend_apply_self] at h
  exact mul_left_cancel₀ two_ne_zero h

end Koszul

end CovariantDerivative
