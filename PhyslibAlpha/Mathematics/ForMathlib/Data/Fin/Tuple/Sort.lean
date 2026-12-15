/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort

/-!
# Sorting a tuple indexed by a finite linear order

Mathlib sorts `Fin n`-tuples (`Tuple.sort`).

## i. Overview

A tuple indexed by an arbitrary finite linear order
sorts just as well: an injective family becomes strictly monotone after a unique permutation of
the index.

## ii. Key results

* `Tuple.exists_perm_strictMono_comp`: an injective `f : ι → α` becomes strictly monotone after
  a permutation of `ι`, obtained from `Tuple.sort` along the monotone enumeration
  `Fintype.orderIsoFinOfCardEq`.
* `Tuple.eq_of_strictMono_comp`: that permutation is unique, for a target `Preorder`, since
  strictly monotone maps out of a well-founded order are determined by their range.

## iii. Table of contents

- A. Sorting a tuple indexed by a finite linear order

## iv. References

* `Mathlib.Data.Fin.Tuple.Sort`
* `Mathlib.Data.Finset.Sort`
-/

/-!
## A. Sorting a tuple indexed by a finite linear order
-/

@[expose] public section

namespace Tuple

variable {ι α : Type*} [Finite ι] [LinearOrder ι] {f : ι → α}

/-- An injective family indexed by a finite linear order is strictly monotone after a suitable
permutation of the index. -/
lemma exists_perm_strictMono_comp [LinearOrder α] (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm ι, StrictMono (f ∘ σ) := by
  cases nonempty_fintype ι
  set e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl with he
  refine ⟨(e.symm.toEquiv.trans (sort (f ∘ e))).trans e.toEquiv, ?_⟩
  have hs : StrictMono ((f ∘ e) ∘ sort (f ∘ e)) :=
    (monotone_sort (f ∘ e)).strictMono_of_injective
      ((hf.comp e.injective).comp (sort (f ∘ e)).injective)
  exact hs.comp e.symm.strictMono

/-- The permutation sorting an injective family is unique: two strictly monotone reorderings of
the same injective family have the same range, hence are equal. -/
lemma eq_of_strictMono_comp [Preorder α] (hf : Function.Injective f) {σ τ : Equiv.Perm ι}
    (hσ : StrictMono (f ∘ σ)) (hτ : StrictMono (f ∘ τ)) : σ = τ := by
  have h : f ∘ σ = f ∘ τ :=
    (hσ.range_inj_of_wellFoundedLT hτ).1 (by rw [σ.surjective.range_comp, τ.surjective.range_comp])
  exact Equiv.ext fun k ↦ hf (congrFun h k)

end Tuple
