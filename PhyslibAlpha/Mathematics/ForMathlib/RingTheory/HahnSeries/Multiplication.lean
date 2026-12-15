/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# The characteristic of a ring of Hahn series

`HahnSeries.C` is an injective ring homomorphism, so `R⟦Γ⟧` has the characteristic of `R`.

## i. Overview

With
`Γ = ℤ` these are the Laurent series `R⸨X⸩`, and with `R = ZMod p` a field of characteristic `p`
that is complete for its `X`-adic valuation (`HahnSeries.charP`, `HahnSeries.charZero`).

## ii. Key results

The coefficient ring determines the `CharP` and `CharZero` instances on Hahn series.

## iii. Table of contents

- A. The characteristic of a ring of Hahn series

## iv. References

* `Mathlib.Algebra.CharP.Algebra`
* `Mathlib.RingTheory.HahnSeries.Multiplication`
-/

/-!
## A. The characteristic of a ring of Hahn series
-/

@[expose] public section

namespace HahnSeries

variable {Γ R : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [NonAssocSemiring R]

/-- If `R` has characteristic `p`, then so does `R⟦Γ⟧`. -/
instance charP (p : ℕ) [CharP R p] : CharP R⟦Γ⟧ p :=
  charP_of_injective_ringHom C_injective p

/-- If `R` has characteristic zero, then so does `R⟦Γ⟧`. -/
instance charZero [CharZero R] : CharZero R⟦Γ⟧ :=
  charZero_of_injective_ringHom C_injective

end HahnSeries
