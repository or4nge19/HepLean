/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# The partial derivative in the second factor of a product

On a set of the form `s ×ˢ univ`, the derivative of a map within the set in a direction `(0, v)`
is the derivative of its slice `b ↦ f (a, b)`, which is unrestricted: the slice maps `univ` into
`s ×ˢ univ`.

## i. Overview

This is the partial derivative in the fibre variable of a map read in a product chart
of a bundle, whose base variable ranges over a model with corners while the fibre variable is
free (`DifferentiableWithinAt.hasFDerivAt_curry_prod_univ`, `fderivWithin_prod_univ_apply_inr`).

## ii. Key results

* `DifferentiableWithinAt.hasFDerivAt_curry_prod_univ`
* `fderivWithin_prod_univ_apply_inr`

## iii. Table of contents

- A. The partial derivative in the second factor of a product

## iv. References

* `Mathlib.Analysis.Calculus.FDeriv.Prod`
* `Mathlib.Analysis.Calculus.FDeriv.Const`
-/

/-!
## A. The partial derivative in the second factor of a product
-/

@[expose] public section

open Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The slice `b ↦ f (a, b)` of a map differentiable within `s ×ˢ univ` at `(a, b)`, `a ∈ s`, is
differentiable at `b`, with derivative the restriction of the derivative within `s ×ˢ univ` to the
second factor. -/
lemma DifferentiableWithinAt.hasFDerivAt_curry_prod_univ {f : E × F → G} {s : Set E} {a : E}
    {b : F} (hf : DifferentiableWithinAt 𝕜 f (s ×ˢ univ) (a, b)) (ha : a ∈ s) :
    HasFDerivAt (fun b' => f (a, b'))
      ((fderivWithin 𝕜 f (s ×ˢ univ) (a, b)).comp (ContinuousLinearMap.inr 𝕜 E F)) b := by
  have hslice : HasFDerivAt (fun b' : F => (a, b')) (ContinuousLinearMap.inr 𝕜 E F) b :=
    (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
  have hmaps : MapsTo (fun b' : F => (a, b')) univ (s ×ˢ univ) := fun _ _ => ⟨ha, mem_univ _⟩
  exact hasFDerivWithinAt_univ.1
    (hf.hasFDerivWithinAt.comp b hslice.hasFDerivWithinAt hmaps)

/-- The derivative within `s ×ˢ univ` in a direction `(0, v)` is the derivative of the slice
`b ↦ f (a, b)` at `b` in the direction `v`. -/
lemma fderivWithin_prod_univ_apply_inr {f : E × F → G} {s : Set E} {a : E} {b : F}
    (hf : DifferentiableWithinAt 𝕜 f (s ×ˢ univ) (a, b)) (ha : a ∈ s) (v : F) :
    fderivWithin 𝕜 f (s ×ˢ univ) (a, b) (0, v) = fderiv 𝕜 (fun b' => f (a, b')) b v := by
  rw [(hf.hasFDerivAt_curry_prod_univ ha).fderiv]
  rfl
