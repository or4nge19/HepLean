/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Counting shuffles of two finite index types

## i. Overview

The permutations of `α ⊕ β` modulo those preserving both blocks are the shuffles, and
`Equiv.Perm.sumCongrHom.card_quotient` counts them by the binomial coefficient
`(|α| + |β|).choose |α|`.

## ii. Key results

* `sumCongrHom.card_quotient`

## iii. Table of contents

- A. Counting shuffles of two finite index types

## iv. References

* `Mathlib.GroupTheory.Perm.Subgroup`
* `Mathlib.GroupTheory.Coset.Card`
* `Mathlib.Data.Nat.Choose.Basic`
-/

/-!
## A. Counting shuffles of two finite index types
-/

@[expose] public section

namespace Equiv.Perm

/-- Permutations modulo permutations inside the two blocks are counted by a binomial coefficient. -/
lemma sumCongrHom.card_quotient (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] :
    Fintype.card (Perm (α ⊕ β) ⧸ (sumCongrHom α β).range) =
      (Fintype.card α + Fintype.card β).choose (Fintype.card α) := by
  classical
  have h := (sumCongrHom α β).range.card_eq_card_quotient_mul_card_subgroup
  simp only [Nat.card_eq_fintype_card, sumCongrHom.card_range, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_sum] at h
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos (Fintype.card α)) (Nat.factorial_pos (Fintype.card β)))
  exact h.symm.trans (by
    rw [← Nat.add_choose_mul_factorial_mul_factorial (Fintype.card α) (Fintype.card β)]
    rw [← Nat.choose_symm_add, Nat.mul_assoc])

end Equiv.Perm
