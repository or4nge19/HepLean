/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Addition formulas for `tanh`

The hyperbolic addition formula `tanh (x + y) = (tanh x + tanh y) / (1 + tanh x tanh y)`, from the
addition formulas for `sinh` and `cosh` divided by `cosh x cosh y > 0`, its subtraction form, and
the logarithmic value `tanh (log x) = (x² - 1)/(x² + 1)`.

## i. Overview

Mathlib has `Real.sinh_add`,
`Real.cosh_add`, `Real.sinh_log` and `Real.cosh_log`, but not these.

## ii. Key results

* `Real.tanh_add`, `Real.tanh_sub`: the addition formulas.
* `Real.tanh_log`: `tanh (log x) = (x² - 1)/(x² + 1)` for `x ≠ 0`.

## iii. Table of contents

- A. Addition formulas for `tanh`

## iv. References

* `Mathlib.Analysis.SpecialFunctions.Log.Basic`
-/

/-!
## A. Addition formulas for `tanh`
-/

namespace Real

public section

/-- The addition formula for `tanh`. -/
lemma tanh_add (x y : ℝ) : tanh (x + y) = (tanh x + tanh y) / (1 + tanh x * tanh y) := by
  have hx := cosh_pos x
  have hy := cosh_pos y
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_add, cosh_add]
  field_simp

/-- The subtraction formula for `tanh`. -/
lemma tanh_sub (x y : ℝ) : tanh (x - y) = (tanh x - tanh y) / (1 - tanh x * tanh y) := by
  rw [sub_eq_add_neg, tanh_add, tanh_neg]
  ring_nf

/-- `tanh (log x) = (x² - 1)/(x² + 1)` for `x ≠ 0`, both sides even in `x` (`Real.log_abs`). At
`x = 0` the left side is `tanh 0 = 0` and the right side `-1`. -/
lemma tanh_log {x : ℝ} (hx : x ≠ 0) : tanh (log x) = (x ^ 2 - 1) / (x ^ 2 + 1) := by
  have h := abs_pos.2 hx
  rw [← log_abs, tanh_eq_sinh_div_cosh, sinh_log h, cosh_log h, ← sq_abs x]
  field_simp

end

end Real
