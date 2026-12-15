/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The factorial is nonzero, as an instance

## i. Overview

With `NeZero.charZero`, it makes `NeZero ((n !) : R)` automatic in characteristic zero.

## ii. Key results

`Nat.instNeZeroFactorial` supplies `NeZero n !` from `Nat.factorial_ne_zero`.

## iii. Table of contents

- A. The factorial is nonzero, as an instance

## iv. References

* `Mathlib.Data.Nat.Factorial.Basic`
-/

/-!
## A. The factorial is nonzero, as an instance
-/

@[expose] public section

open scoped Nat

/-- The factorial of a natural number is nonzero. -/
instance Nat.instNeZeroFactorial (n : ℕ) : NeZero n ! := ⟨n.factorial_ne_zero⟩
