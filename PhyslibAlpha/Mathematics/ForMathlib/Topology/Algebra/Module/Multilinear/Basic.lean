/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.Module.Multilinear.Basic

/-!
# Continuous multilinear maps are determined on tuples from dense spans

Two continuous multilinear maps into a Hausdorff space that agree on every tuple whose `i`-th
entry lies in a set `s i` with dense span are equal.

## i. Overview

This is `ContinuousLinearMap.ext_on` applied
one slot at a time over a finite index type; no topological compatibility between the ring and
the modules is used.

## ii. Key results

* `ContinuousMultilinearMap.ext_on`: continuous multilinear maps agreeing on tuples drawn from
  sets with dense spans are equal.
* `ContinuousMultilinearMap.prod_eq_inl_compContinuousMultilinearMap_add_inr`: `f.prod g` is `f`
  and `g` pushed into the two factors of the product and added.

## iii. Table of contents

- A. Continuous multilinear maps are determined on tuples from dense spans

## iv. References

* `Mathlib.Topology.Algebra.Module.Multilinear.Basic`
-/

/-!
## A. Continuous multilinear maps are determined on tuples from dense spans
-/

@[expose] public section

namespace ContinuousMultilinearMap

variable {R ι M₂ : Type*} {M₁ : ι → Type*} [Semiring R] [∀ i, AddCommMonoid (M₁ i)]
  [AddCommMonoid M₂] [∀ i, Module R (M₁ i)] [Module R M₂] [∀ i, TopologicalSpace (M₁ i)]
  [TopologicalSpace M₂]

/-- Continuous multilinear maps that agree on the tuples drawn from sets with dense span are
equal. The multilinear form of `ContinuousLinearMap.ext_on`. -/
lemma ext_on [Finite ι] [T2Space M₂] {s : ∀ i, Set (M₁ i)}
    (hs : ∀ i, Dense (Submodule.span R (s i) : Set (M₁ i)))
    {f g : ContinuousMultilinearMap R M₁ M₂} (h : Set.EqOn f g (Set.univ.pi s)) : f = g := by
  classical
  have key (t : Finset ι) : ∀ v : ∀ i, M₁ i, (∀ i ∉ t, v i ∈ s i) → f v = g v := by
    induction t using Finset.induction_on with
    | empty => exact fun v hv ↦ h fun i _ ↦ hv i (Finset.notMem_empty i)
    | insert a t _ ih =>
      intro v hv
      have hL : f.toContinuousLinearMap v a = g.toContinuousLinearMap v a :=
        ContinuousLinearMap.ext_on (hs a) fun x hx ↦ ih _ fun i hi ↦ by
          obtain rfl | hia := eq_or_ne i a
          · simpa using hx
          · rw [Function.update_of_ne hia]
            exact hv i (by simp [hia, hi])
      simpa using congr($hL (v a))
  cases nonempty_fintype ι
  exact ext fun v ↦ key Finset.univ v fun i hi ↦ absurd (Finset.mem_univ i) hi

section Prod

variable {M₃ : Type*} [AddCommMonoid M₃] [Module R M₃] [TopologicalSpace M₃] [ContinuousAdd M₂]
  [ContinuousAdd M₃]

/-- `f.prod g` is `f` and `g` pushed into the two factors of the product and added. -/
lemma prod_eq_inl_compContinuousMultilinearMap_add_inr (f : ContinuousMultilinearMap R M₁ M₂)
    (g : ContinuousMultilinearMap R M₁ M₃) :
    f.prod g = (ContinuousLinearMap.inl R M₂ M₃).compContinuousMultilinearMap f +
      (ContinuousLinearMap.inr R M₂ M₃).compContinuousMultilinearMap g :=
  ext fun v => by simp

end Prod

end ContinuousMultilinearMap
