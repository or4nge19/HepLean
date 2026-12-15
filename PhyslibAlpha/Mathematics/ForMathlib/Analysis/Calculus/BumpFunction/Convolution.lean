/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Convex.Integral

/-!
# Normed bump convolutions stay in closed convex sets

`(φ.normed μ ⋆ g) x₀` is an average of the values of `g` on `ball x₀ φ.rOut`, so it lies in any
closed convex set containing them (`ContDiffBump.normed_convolution_mem`, through
`Convex.integral_smul_mem`).

## i. Overview

This is the membership companion of
`ContDiffBump.dist_normed_convolution_le`.

The measure need only be locally finite and positive on opens, which is what
`ContDiffBump.integral_normed` uses: no invariance, since existence of the convolution at `x₀` is
a hypothesis. Under a Haar measure it follows from local integrability
(`HasCompactSupport.convolutionExists_left`).

## ii. Key results

* `ContDiffBump.normed_convolution_mem`

## iii. Table of contents

- A. Normed bump convolutions stay in closed convex sets

## iv. References

* `Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension`
* `Mathlib.Analysis.Calculus.BumpFunction.Normed`
* `Mathlib.Analysis.Convolution`
-/

/-!
## A. Normed bump convolutions stay in closed convex sets
-/

@[expose] public section

open Set Function Metric MeasureTheory ContinuousLinearMap
open scoped Convolution

/-- A normed bump convolution is an average: it lies in every closed convex set containing
the values of `g` on the ball of radius `φ.rOut`. -/
lemma ContDiffBump.normed_convolution_mem {G E' : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [CompleteSpace E'] {φ : ContDiffBump (0 : G)} {g : G → E'} {s : Set E'}
    {x₀ : G} (hs : Convex ℝ s) (hsc : IsClosed s)
    (hg : ConvolutionExistsAt (φ.normed μ) g x₀ (lsmul ℝ ℝ) μ)
    (hgs : ∀ x ∈ ball x₀ φ.rOut, g x ∈ s) : (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x₀ ∈ s := by
  rw [convolution_def]
  simp only [lsmul_apply]
  refine hs.integral_smul_mem hsc (Filter.Eventually.of_forall φ.nonneg_normed) φ.integral_normed
    (Filter.Eventually.of_forall fun t ht ↦ hgs _ ?_) hg
  simpa [dist_eq_norm] using (φ.support_normed_eq (μ := μ)).subset (mem_support.2 ht)
