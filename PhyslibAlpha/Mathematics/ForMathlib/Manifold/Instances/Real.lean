/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.Whitney

/-!
# `C^n` extension from the range of a real model with corners

The range of a real model with corners on a finite-dimensional space is closed and convex
(`ModelWithCorners.isClosed_range`, `ModelWithCorners.convex_range`).

## i. Overview

So a map `C^n` (`n ≤ ∞`)
within the range at a point agrees near that point, on the range, with a map `C^n` at the point,
and conversely (`Convex.contDiffWithinAt_iff_exists_contDiffAt`, from Whitney's extension
theorem). Read in charts, this is what lets a statement about maps on open sets apply to maps `C^n`
within the range of a model with boundary or corners. The derivatives of such an extension on the
range are those of the map within the range (`Set.EqOn.iteratedFDerivWithin_eq_iteratedFDeriv`
with `ModelWithCorners.uniqueDiffOn`).

## ii. Key results

* `ModelWithCorners.contDiffWithinAt_range_iff_exists_contDiffAt`: every real model with corners
  on a finite-dimensional space.
* `contDiffWithinAt_range_modelWithCornersEuclideanHalfSpace_iff`,
  `contDiffWithinAt_range_modelWithCornersEuclideanQuadrant_iff`: the half-space and quadrant
  models.

The model-with-corners statement covers every real model in finite dimension, whose range need not
be a polyhedral cone; `contDiffWithinAt_polyhedralCone_iff_exists_contDiffAt` remains the statement
for polyhedral ranges in infinite dimension, and `contDiffWithinAt_omega_iff_exists_contDiffAt` the
analytic one.

## iii. Table of contents

- A. `C^n` extension from the range of a real model with corners

## iv. References

* `Mathlib.Geometry.Manifold.Instances.Real`
-/

/-!
## A. `C^n` extension from the range of a real model with corners
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold

section General

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {n : ℕ∞} {f : E → F} {x : E}

/-- **`C^n` within the range of a real model with corners is the restriction of a `C^n` map**,
for every `n ≤ ∞` and every model on a finite-dimensional space: the range is closed and
convex. -/
lemma ModelWithCorners.contDiffWithinAt_range_iff_exists_contDiffAt
    (I : ModelWithCorners ℝ E H) :
    ContDiffWithinAt ℝ n f (range I) x ↔
      ∃ g, f =ᶠ[𝓝[insert x (range I)] x] g ∧ ContDiffAt ℝ n g x :=
  I.convex_range.contDiffWithinAt_iff_exists_contDiffAt I.isClosed_range

end General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ} {n : ℕ∞}
  {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}

/-- A map is `C^n` (`n ≤ ∞`) within the range of the half-space model `𝓡∂ d` at `x` iff it agrees
near `x` on that range with a map `C^n` at `x`. -/
lemma contDiffWithinAt_range_modelWithCornersEuclideanHalfSpace_iff [NeZero d] :
    ContDiffWithinAt ℝ n f (range (𝓡∂ d)) x ↔
      ∃ g, f =ᶠ[𝓝[insert x (range (𝓡∂ d))] x] g ∧ ContDiffAt ℝ n g x :=
  (𝓡∂ d).contDiffWithinAt_range_iff_exists_contDiffAt

/-- A map is `C^n` (`n ≤ ∞`) within the range of the quadrant model at `x` iff it agrees near `x`
on that range with a map `C^n` at `x`. -/
lemma contDiffWithinAt_range_modelWithCornersEuclideanQuadrant_iff :
    ContDiffWithinAt ℝ n f (range (modelWithCornersEuclideanQuadrant d)) x ↔
      ∃ g, f =ᶠ[𝓝[insert x (range (modelWithCornersEuclideanQuadrant d))] x] g ∧
        ContDiffAt ℝ n g x :=
  (modelWithCornersEuclideanQuadrant d).contDiffWithinAt_range_iff_exists_contDiffAt
