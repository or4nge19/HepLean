/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Products over the subsets of `Fin (n + 1)` of a given size

The `(k + 1)`-subsets of `Fin (n + 1)` split at a pivot `i` into those avoiding `i`, the images of
the `(k + 1)`-subsets of `Fin n` under `i.succAbove`, and those containing it, `insert i` of the
images of the `k`-subsets.

## i. Overview

This is `Fin.prod_univ_succAbove` one level up, on the powerset.

## ii. Key results

* `Fin.prod_powersetCard_succ_univ_succAbove`: a product over the `(k + 1)`-subsets of
  `Fin (n + 1)`, split by whether they contain `i`.
* `Fin.prod_mul_prod_succ_eq_one`: two products over `Fin (n + 1)` and `Fin (n + 2)` whose factors
  cancel pairwise, after an unpaired first factor `1`, multiply to `1`.

## iii. Table of contents

- A. Products over the subsets of `Fin (n + 1)` of a given size

## iv. References

* `Mathlib.Algebra.BigOperators.Fin`
-/

/-!
## A. Products over the subsets of `Fin (n + 1)` of a given size
-/

@[expose] public section

open Finset

namespace Fin

variable {M : Type*} [CommMonoid M] {n : ℕ}

/-- A product over the `(k + 1)`-subsets of `Fin (n + 1)`, split by whether they contain `i`. -/
@[to_additive /-- A sum over the `(k + 1)`-subsets of `Fin (n + 1)`, split by whether they
contain `i`. -/]
lemma prod_powersetCard_succ_univ_succAbove (i : Fin (n + 1)) (k : ℕ)
    (f : Finset (Fin (n + 1)) → M) :
    ∏ S ∈ univ.powersetCard (k + 1), f S =
      (∏ S ∈ univ.powersetCard (k + 1), f (S.map i.succAboveEmb)) *
        ∏ S ∈ univ.powersetCard k, f (insert i (S.map i.succAboveEmb)) := by
  have hi : i ∉ univ.map i.succAboveEmb := by simp
  rw [univ_succAbove n i, cons_eq_insert, powersetCard_succ_insert hi, prod_union, prod_image,
    powersetCard_map, powersetCard_map, prod_map, prod_map]
  · rfl
  · exact insert_erase_invOn.2.injOn.mono fun S hS => notMem_mono (mem_powersetCard.1 hS).1 hi
  · aesop (add simp [disjoint_left, insert_subset_iff])

/-- Two products over `Fin (n + 1)` and `Fin (n + 2)` cancel pairwise, `g j * h j.succ = 1`, once
the unpaired first factor `h 0` is `1`. -/
@[to_additive /-- Two sums over `Fin (n + 1)` and `Fin (n + 2)` cancel pairwise,
`g j + h j.succ = 0`, once the unpaired first term `h 0` is `0`. -/]
lemma prod_mul_prod_succ_eq_one {g : Fin (n + 1) → M} {h : Fin (n + 1 + 1) → M} (h0 : h 0 = 1)
    (hsucc : ∀ j, g j * h j.succ = 1) : (∏ j, g j) * ∏ j, h j = 1 := by
  rw [prod_univ_succ h, h0, one_mul, ← prod_mul_distrib]
  exact prod_eq_one fun j _ => hsucc j

end Fin
