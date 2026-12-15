/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.RankOne

/-!
# The rank one embedding of a surjective discrete valuation

`Valuation.IsRankOneDiscrete.rankOne he` embeds the value group of a discrete valuation in `ℝ≥0`
through an abstract isomorphism with `ℤᵐ⁰`.

## i. Overview

For a surjective `ℤᵐ⁰`-valued valuation that
isomorphism is the identity (`valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective`), so
the embedding is `WithZeroMulInt.toNNReal` in base `e` applied to the valuation. This is the
formula that computes the norm of `Valued.toNormedField` for such a valuation
(`Valuation.IsRankOneDiscrete.rankOne_hom_restrict`).

## ii. Key results

* `rankOne_hom_restrict`

## iii. Table of contents

- A. The rank one embedding of a surjective discrete valuation

## iv. References

* `Mathlib.RingTheory.Valuation.Discrete.RankOne`
-/

/-!
## A. The rank one embedding of a surjective discrete valuation
-/

@[expose] public section

open scoped WithZero NNReal

namespace Valuation.IsRankOneDiscrete

variable {R : Type*} [Ring R] {v : Valuation R ℤᵐ⁰} [v.IsRankOneDiscrete]

/-- For a surjective valuation into `ℤᵐ⁰`, the rank one embedding in base `e` sends the class of
`x` to `e ^ log (v x)`, and `0` to `0`. -/
lemma rankOne_hom_restrict (hsurj : Function.Surjective v) {e : ℝ≥0} (he : 1 < e) (x : R) :
    (rankOne v he).hom v (v.restrict x) =
      WithZeroMulInt.toNNReal (zero_lt_one.trans he).ne' (v x) := by
  rw [← valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective hsurj x]
  rfl

end Valuation.IsRankOneDiscrete
