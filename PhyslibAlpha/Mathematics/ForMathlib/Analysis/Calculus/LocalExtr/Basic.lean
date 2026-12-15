/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Descent directions

`HasFDerivWithinAt.eventually_add_smul_lt`: a real function with derivative `f'` within `s` at `x`
decreases strictly along every direction `v` with `f' v < 0` whose small forward ray stays in `s`.

## i. Overview

This is the strict converse half of Fermat's `IsLocalMaxOn.hasFDerivWithinAt_nonpos`.

## ii. Key results

* `HasFDerivWithinAt.eventually_add_smul_lt`

## iii. Table of contents

- A. Descent directions

## iv. References

* `Mathlib.Analysis.Calculus.Deriv.Comp`
* `Mathlib.Analysis.Calculus.Deriv.Mul`
* `Mathlib.Analysis.Calculus.Deriv.Slope`
-/

/-!
## A. Descent directions
-/

@[expose] public section

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A direction of negative derivative is a strict descent direction: if `f` has derivative
`f'` within `s` at `x`, `f' v < 0`, and `x + t • v ∈ s` for small `t > 0`, then
`f (x + t • v) < f x` for small `t > 0`. -/
lemma HasFDerivWithinAt.eventually_add_smul_lt {f : E → ℝ} {f' : E →L[ℝ] ℝ} {s : Set E}
    {x v : E} (hf : HasFDerivWithinAt f f' s x) (hv : f' v < 0)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∈ s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f (x + t • v) < f x := by
  have hL : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  filter_upwards [((hf.comp_hasDerivWithinAt_of_eq 0 hL.hasDerivWithinAt (mapsTo_preimage _ s)
    (by simp)).mono_of_mem_nhdsWithin hs).limsup_slope_le' (lt_irrefl (0 : ℝ)) hv,
    self_mem_nhdsWithin] with t ht htpos
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, zero_smul, add_zero,
    sub_zero, div_lt_iff₀ htpos, zero_mul, sub_neg] at ht
  exact ht
