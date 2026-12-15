/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackComposition

/-!
# Reparametrization of covariant derivatives along curves

For a `C¹` change of parameter `φ : 𝕜 → 𝕜`, the covariant derivative of `σ ∘ φ` along `γ ∘ φ` is
`φ'` times the covariant derivative of `σ` along `γ`
(`CovariantDerivative.covDerivAlong_comp`).

## i. Overview

The section `σ` along `γ` is any section
differentiable at the point, not necessarily the restriction of a section of `V`, and `φ` need
not be invertible: `φ'` may vanish.

## ii. Key results

* `covDerivAlong_comp`

## iii. Table of contents

- A. Reparametrization of covariant derivatives along curves

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackComposition`
-/

/-!
## A. Reparametrization of covariant derivatives along curves
-/

public section

open Bundle NormedSpace
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I]

/-- Chain rule for reparametrization: the derivative of `φ` multiplies the covariant derivative
along the original curve. -/
lemma covDerivAlong_comp (cov : CovariantDerivative I F V)
    (γ : C^1⟮𝓘(𝕜), 𝕜; I, M⟯) (φ : C^1⟮𝓘(𝕜), 𝕜; 𝓘(𝕜), 𝕜⟯)
    {σ : Π t : 𝕜, ((γ : 𝕜 → M) *ᵖ V) t} {t : 𝕜}
    (hσ : MDifferentiableAt 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜, F))
      (fun u ↦ (⟨u, σ u⟩ : TotalSpace F ((γ : 𝕜 → M) *ᵖ V))) (φ t)) :
    cov.covDerivAlong (γ.comp φ) (fun u ↦ σ (φ u)) t =
      deriv φ t • cov.covDerivAlong γ σ (φ t) := by
  simp only [covDerivAlong_eq_pullback]
  rw [cov.pullback_comp_apply_section γ φ hσ]
  have hspeed : mfderiv 𝓘(𝕜) 𝓘(𝕜) φ t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1) =
      deriv φ t • (fromTangentSpace (𝕜 := 𝕜) (φ t)).symm 1 := by
    rw [mfderiv_eq_fderiv]
    change fderiv 𝕜 φ t 1 = deriv φ t * 1
    rw [mul_one]
    rfl
  change (cov.pullback γ) σ (φ t)
      (mfderiv 𝓘(𝕜) 𝓘(𝕜) φ t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)) = _
  rw [hspeed, map_smul]

end CovariantDerivative
