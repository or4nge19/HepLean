/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Functions of one coordinate are Fréchet differentiable

A function `f` on `ι → 𝕜` that near `x` depends on the `i`-th coordinate only,
`f y = f (x + (y i - x i) eᵢ)`, and is differentiable along `eᵢ` at `x` is Fréchet
differentiable at `x`, with derivative `v ↦ v i • f'`
(`hasFDerivAt_of_eventually_eq_add_smul_single`).

## i. Overview

This is a converse to the restriction of a
Fréchet derivative to a line.

**Implementation notes**

The local dependence on one coordinate is needed: `f y = |y₁|` on `𝕜²` has derivative `0` along
`e₀` at `0` but is not differentiable there.

## ii. Key results

* `hasFDerivAt_of_eventually_eq_add_smul_single`

## iii. Table of contents

- A. Functions of one coordinate are Fréchet differentiable

## iv. References

* `Mathlib.Analysis.Calculus.FDeriv.Add`
* `Mathlib.Analysis.Calculus.FDeriv.Pi`
* `Mathlib.Analysis.Calculus.Deriv.Comp`
-/

/-!
## A. Functions of one coordinate are Fréchet differentiable
-/

open Filter
open scoped Topology

public section

variable {𝕜 ι F : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A function of one coordinate is Fréchet differentiable: if near `x` the function `f` on
`ι → 𝕜` depends on the `i`-th coordinate only, `f y = f (x + (y i - x i) eᵢ)`, and
`t ↦ f (x + t eᵢ)` has derivative `f'` at `0`, then `f` has Fréchet derivative `v ↦ v i • f'`. -/
lemma hasFDerivAt_of_eventually_eq_add_smul_single {f : (ι → 𝕜) → F} {x : ι → 𝕜} {i : ι}
    {f' : F} (hf : ∀ᶠ y in 𝓝 x, f y = f (x + (y i - x i) • Pi.single i 1))
    (hd : HasDerivAt (fun t : 𝕜 ↦ f (x + t • Pi.single i 1)) f' 0) :
    HasFDerivAt f ((ContinuousLinearMap.proj i : (ι → 𝕜) →L[𝕜] 𝕜).smulRight f') x := by
  have hg : HasFDerivAt (fun y : ι → 𝕜 ↦ y i - x i)
      (ContinuousLinearMap.proj i : (ι → 𝕜) →L[𝕜] 𝕜) x :=
    (hasFDerivAt_apply i x).sub_const (x i)
  have hd' : HasDerivAt (fun t : 𝕜 ↦ f (x + t • Pi.single i 1)) f' (x i - x i) := by
    rwa [sub_self]
  have h := hd'.hasFDerivAt.comp x hg
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq hf
  ext v
  simp
