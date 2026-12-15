/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The second derivative of `arccos`

`Real.deriv_arccos` is `t ↦ -(1 / √(1 - t²))`; on `(-1, 1)` its derivative is
`-t / ((1 - t²) √(1 - t²))` (`Real.hasDerivAt_neg_one_div_sqrt_one_sub_sq`).

## i. Overview

It is the
coefficient of the Hessian of the polar angle `arccos ⟪e, ·⟫` of a round sphere. For `t² > 1`
both sides are junk zeros (`√` of a negative number is `0`, and `x / 0 = 0`), and the identity
holds there too.

**Implementation notes**

The hypothesis `t² ≠ 1` is needed: `-(1 / √(1 - t²))` is the junk `0` at `t = ±1` and tends to
`-∞` from inside, so it is not differentiable there.

## ii. Key results

* `hasDerivAt_neg_one_div_sqrt_one_sub_sq`

## iii. Table of contents

- A. The second derivative of `arccos`

## iv. References

* `Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv`
* `Mathlib.Analysis.SpecialFunctions.Sqrt`
-/

/-!
## A. The second derivative of `arccos`
-/

open Filter
open scoped Topology

public section

namespace Real

/-- The derivative of `t ↦ -(1 / √(1 - t²))`, the derivative of `arccos`, off `±1`. On `(-1, 1)` it
is the second derivative of `arccos`; for `t² > 1` both sides are the junk value `0`. -/
lemma hasDerivAt_neg_one_div_sqrt_one_sub_sq {t : ℝ} (ht : t ^ 2 ≠ 1) :
    HasDerivAt (fun t : ℝ ↦ -(1 / √(1 - t ^ 2))) (-t / ((1 - t ^ 2) * √(1 - t ^ 2))) t := by
  rcases ht.lt_or_gt with ht | ht
  swap
  · have h0 : -t / ((1 - t ^ 2) * √(1 - t ^ 2)) = 0 := by
      rw [Real.sqrt_eq_zero'.mpr (by linarith), mul_zero, div_zero]
    rw [h0]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_pow 2).continuousAt.eventually (lt_mem_nhds ht)] with s hs
    rw [Real.sqrt_eq_zero'.mpr (by linarith), div_zero, neg_zero]
  have hpos : 0 < 1 - t ^ 2 := by linarith
  have hs : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2)) (-(2 * t) / (2 * √(1 - t ^ 2))) t := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub 1
    exact h₁.sqrt hpos.ne'
  have hsq := Real.sqrt_pos.mpr hpos
  have hfun : (fun t : ℝ ↦ -(1 / √(1 - t ^ 2))) = -(fun t : ℝ ↦ √(1 - t ^ 2))⁻¹ := by
    funext t
    simp [one_div]
  rw [hfun]
  convert (hs.inv hsq.ne').neg using 1
  rw [Real.sq_sqrt hpos.le]
  field_simp

end Real
