/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Transpositions acting on tuples indexed by `Fin (n + 1)`

A transposition of two indices other than the last acts on a tuple by transposing its `Fin.init`
and fixing its last entry; the transposition of the last two indices fixes
`Fin.init (Fin.init v)`.

## i. Overview

With the transpositions avoiding the last index, it generates every
transposition (`Fin.apply_comp_swap_of_invariant`): a function of tuples invariant under both kinds
is invariant under all transpositions, hence under all permutations.

## ii. Key results

* `init_comp_swap_castSucc`
* `init_comp_swap_castSucc_last_apply_last`
* `apply_comp_swap_last_of_invariant`
* `apply_comp_swap_of_invariant`

## iii. Table of contents

- A. Transpositions acting on tuples indexed by `Fin (n + 1)`

## iv. References

* `Mathlib.Data.Fin.Tuple.Basic`
* `Mathlib.Logic.Equiv.Fin.Basic`
-/

/-!
## A. Transpositions acting on tuples indexed by `Fin (n + 1)`
-/

public section

namespace Fin

variable {n : ℕ} {α : Sort*}

lemma init_comp_swap_castSucc (v : Fin (n + 1) → α) (a b : Fin n) :
    init (v ∘ Equiv.swap a.castSucc b.castSucc) = init v ∘ Equiv.swap a b :=
  congrArg (v ∘ ·) ((castSucc_injective n).swap_comp a b)

lemma comp_swap_castSucc_apply_last (v : Fin (n + 1) → α) (a b : Fin n) :
    (v ∘ Equiv.swap a.castSucc b.castSucc) (last n) = v (last n) :=
  congrArg v <| Equiv.swap_apply_of_ne_of_ne (castSucc_lt_last a).ne' (castSucc_lt_last b).ne'

lemma init_init_comp_swap_castSucc_last (v : Fin (n + 2) → α) :
    init (init (v ∘ Equiv.swap (last n).castSucc (last (n + 1)))) = init (init v) :=
  funext fun i ↦ congrArg v <| Equiv.swap_apply_of_ne_of_ne
    ((castSucc_injective _).ne (castSucc_lt_last i).ne) (castSucc_lt_last i.castSucc).ne

lemma init_comp_swap_castSucc_last_apply_last (v : Fin (n + 2) → α) :
    init (v ∘ Equiv.swap (last n).castSucc (last (n + 1))) (last n) = v (last (n + 1)) :=
  congrArg v (Equiv.swap_apply_left _ _)

variable {β : Sort*} {g : (Fin (n + 2) → α) → β}

/-- A transposition through the last index is the conjugate of the last-two transposition by a
transposition avoiding the last index. -/
lemma apply_comp_swap_last_of_invariant
    (hA : ∀ a b, a ≠ last (n + 1) → b ≠ last (n + 1) → ∀ w, g (w ∘ Equiv.swap a b) = g w)
    (hB : ∀ w, g (w ∘ Equiv.swap (last n).castSucc (last (n + 1))) = g w)
    {c : Fin (n + 2)} (hc : c ≠ last (n + 1)) (w : Fin (n + 2) → α) :
    g (w ∘ Equiv.swap c (last (n + 1))) = g w := by
  obtain rfl | hc' := eq_or_ne c (last n).castSucc
  · exact hB w
  have hd : (last n).castSucc ≠ last (n + 1) := (castSucc_lt_last _).ne
  have key : w ∘ Equiv.swap c (last (n + 1)) =
      ((w ∘ Equiv.swap (last n).castSucc c) ∘ Equiv.swap (last n).castSucc (last (n + 1))) ∘
        Equiv.swap (last n).castSucc c :=
    funext fun i ↦ congrArg w <| by
      simpa [Equiv.swap_apply_of_ne_of_ne hd.symm hc.symm] using
        (Equiv.swap (last n).castSucc c).injective.swap_apply (last n).castSucc (last (n + 1))
          (Equiv.swap (last n).castSucc c i)
  rw [key, hA _ _ hd hc, hB, hA _ _ hd hc]

/-- A function of tuples invariant under the transpositions avoiding the last index and under the
transposition of the last two indices is invariant under every transposition. -/
lemma apply_comp_swap_of_invariant
    (hA : ∀ a b, a ≠ last (n + 1) → b ≠ last (n + 1) → ∀ w, g (w ∘ Equiv.swap a b) = g w)
    (hB : ∀ w, g (w ∘ Equiv.swap (last n).castSucc (last (n + 1))) = g w)
    (a b : Fin (n + 2)) (w : Fin (n + 2) → α) : g (w ∘ Equiv.swap a b) = g w := by
  obtain rfl | hab := eq_or_ne a b
  · simp
  obtain rfl | ha := eq_or_ne a (last (n + 1))
  · rw [Equiv.swap_comm]
    exact apply_comp_swap_last_of_invariant hA hB (Ne.symm hab) w
  obtain rfl | hb := eq_or_ne b (last (n + 1))
  · exact apply_comp_swap_last_of_invariant hA hB ha w
  exact hA a b ha hb w

end Fin
