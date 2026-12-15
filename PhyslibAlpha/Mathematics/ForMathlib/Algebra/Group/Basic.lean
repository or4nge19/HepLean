/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.NeZero

/-!
# Negation preserves `NeZero`

Mathlib has `neg_ne_zero` but no `NeZero (-a)` instance, so a statement taking `[NeZero c]` could
not be specialized to `c = -1`.

## i. Overview

The instance makes `NeZero (-1 : ℝ)` and `NeZero (-c)` found by
instance search.

## ii. Key results

* `NeZero.neg`: `NeZero (-a)` from `NeZero a`, in any subtraction monoid.

## iii. Table of contents

- A. Negation preserves `NeZero`

## iv. References

* `Mathlib.Algebra.Group.Basic`
* `Mathlib.Algebra.NeZero`
-/

/-!
## A. Negation preserves `NeZero`
-/

public section

/-- The negation of a nonzero element is nonzero, as an instance. -/
instance NeZero.neg {α : Type*} [SubtractionMonoid α] {a : α} [NeZero a] : NeZero (-a) :=
  ⟨neg_ne_zero.mpr (NeZero.ne a)⟩
