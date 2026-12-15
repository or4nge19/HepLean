/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Basic

/-!
# The chain rule along a curve

The derivative of a vector-valued function `f` along a curve `γ` is the differential of `f`
applied to the velocity of `γ`: `(f ∘ γ)'(t) = df (γ'(t))`.

## i. Overview

This is how time functions, pairings
with fixed vectors and other scalar quantities are differentiated along curves.

## ii. Key results

* `hasDerivAt_comp_velocity`: `(f ∘ γ)'(t) = df (γ'(t))`, with `mvfderiv`.

## iii. Table of contents

- A. The chain rule along a curve

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Basic`
-/

/-!
## A. The chain rule along a curve
-/

@[expose] public section

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The chain rule along a curve: `(f ∘ γ)'(t) = df (γ'(t))` for a vector-valued `f`. -/
lemma hasDerivAt_comp_velocity {f : M → F} {γ : ℝ → M} {t : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) :
    HasDerivAt (f ∘ γ) (mvfderiv I f (γ t) (velocity I γ t).2) t := by
  have hd : DifferentiableAt ℝ (f ∘ γ) t :=
    mdifferentiableAt_iff_differentiableAt.mp (hf.comp t hγ)
  have h := mvfderiv_comp_apply t hf hγ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)
  rw [mvfderiv_eq_fderiv] at h
  have e : deriv (f ∘ γ) t = mvfderiv I f (γ t) (velocity I γ t).2 := h
  exact e ▸ hd.hasDerivAt
