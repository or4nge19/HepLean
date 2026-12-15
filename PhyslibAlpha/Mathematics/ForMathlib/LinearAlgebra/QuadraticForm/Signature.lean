/-
Copyright (c) 2026 David Loeffler. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler, Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The negative index is at most the dimension

The negative index `sigNeg Q` of a quadratic form `Q` on a module `M` over a linearly ordered
commutative ring `R` is at most `Module.finrank R M` (`sigNeg_le_finrank`).

## i. Overview

It is the companion of
`sigPos_le_finrank`, obtained from it through `sigPos_neg`.

## ii. Key results

* `sigNeg_le_finrank`

## iii. Table of contents

- A. The negative index is at most the dimension

## iv. References

* `Mathlib.LinearAlgebra.QuadraticForm.Signature`
-/

/-!
## A. The negative index is at most the dimension
-/

public noncomputable section

variable {R M : Type*} [AddCommGroup M] [CommRing R] [LinearOrder R] [Module R M]
  (Q : QuadraticForm R M)

/-- The negative index of a quadratic form is at most the dimension. -/
lemma sigNeg_le_finrank : sigNeg Q ≤ Module.finrank R M := by
  rw [← sigPos_neg]; exact sigPos_le_finrank _
