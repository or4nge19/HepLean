/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# The derivative of a quadratic form

`ContinuousLinearMap.hasFDerivAt_apply_self`: for a continuous bilinear `b`, the derivative of
`y ↦ b y y` at `x` is `b x + b.flip x`.

## i. Overview

Mathlib differentiates the uncurried map
(`IsBoundedBilinearMap.hasFDerivAt`); this is its restriction to the diagonal.

## ii. Key results

* `ContinuousLinearMap.hasFDerivAt_apply_self`

## iii. Table of contents

- A. The derivative of a quadratic form

## iv. References

* `Mathlib.Analysis.Calculus.FDeriv.Bilinear`
* `Mathlib.Analysis.Normed.Operator.Bilinear`
* `Mathlib.Analysis.Calculus.FDeriv.Congr`
-/

/-!
## A. The derivative of a quadratic form
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The derivative of the quadratic form `y ↦ b y y` of a continuous bilinear `b` at `x` is
`b x + b.flip x`. -/
lemma ContinuousLinearMap.hasFDerivAt_apply_self (b : E →L[𝕜] E →L[𝕜] G) (x : E) :
    HasFDerivAt (fun y : E ↦ b y y) (b x + b.flip x) x := by
  have h := HasFDerivAt.comp (g := fun q : E × E ↦ b q.1 q.2) (f := fun y : E ↦ (y, y)) x
    (b.isBoundedBilinearMap.hasFDerivAt (x, x)) ((hasFDerivAt_id x).prodMk (hasFDerivAt_id x))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  simp [IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.flip_apply]
