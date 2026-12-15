/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.VectorBundle.Basic

/-!
# Zero sets of continuous sections of a vector bundle

A section `s` of a topological vector bundle that is continuous at `b`, as a map into the total
space, vanishes at `b` as soon as it vanishes frequently near `b`; so a continuous section vanishes
on a closed subset of the base.

## i. Overview

On the base set of a linear trivialization `s` vanishes exactly
where its fibre coordinate does, and that coordinate is continuous. No separation axiom on the base
is needed.

## ii. Key results

* `VectorBundle.eq_zero_of_frequently`: a section continuous at `b` that vanishes frequently near
  `b` vanishes at `b`.
* `VectorBundle.isClosed_setOf_eq_zero`: the zero set of a continuous section is closed.

## iii. Table of contents

- A. Zero sets of continuous sections of a vector bundle

## iv. References

* `Mathlib.Topology.VectorBundle.Basic`
-/

/-!
## A. Zero sets of continuous sections of a vector bundle
-/

@[expose] public section

open Bundle Filter
open scoped Topology

namespace VectorBundle

variable {R : Type*} [NontriviallyNormedField R]
variable {B : Type*} [TopologicalSpace B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace R F]
variable {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)]
variable [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]

variable (R) in
/-- A section continuous at a point is zero there if it vanishes frequently nearby.
No separation hypothesis on the base is needed. -/
lemma eq_zero_of_frequently [VectorBundle R F E] {s : ∀ b, E b} {b : B}
    (hs : ContinuousAt (fun p ↦ TotalSpace.mk' F p (s p)) b)
    (h0 : ∃ᶠ p in 𝓝 b, s p = 0) : s b = 0 := by
  by_contra hb
  apply h0
  exact (((trivializationAt F E b).open_baseSet.eventually_mem
    (mem_baseSet_trivializationAt F E b)).and
    ((((trivializationAt F E b).continuousOn.continuousAt
      ((trivializationAt F E b).open_source.mem_nhds ((trivializationAt F E b).mem_source.mpr
        (mem_baseSet_trivializationAt F E b)))).comp hs).snd.eventually_ne
      (((trivializationAt F E b).continuousLinearEquivAt R b
        (mem_baseSet_trivializationAt F E b)).map_ne_zero_iff.mpr hb))).mono
    fun p hp hz ↦
      hp.2 (((trivializationAt F E b).continuousLinearEquivAt R p hp.1).map_eq_zero_iff.mpr hz)

variable (R) in
/-- The zero set of a continuous section of a vector bundle is closed: near a point where the
section is not `0`, its fibre coordinate in the trivialization there is continuous and not `0`,
and on the base set that coordinate vanishes exactly where the section does. -/
lemma isClosed_setOf_eq_zero [VectorBundle R F E] {s : ∀ b, E b}
    (hs : Continuous fun b => TotalSpace.mk' F b (s b)) : IsClosed {b | s b = 0} :=
  isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun b hb =>
    (((trivializationAt F E b).open_baseSet.eventually_mem
      (mem_baseSet_trivializationAt F E b)).and
      ((((trivializationAt F E b).continuousOn.continuousAt
        ((trivializationAt F E b).open_source.mem_nhds ((trivializationAt F E b).mem_source.mpr
          (mem_baseSet_trivializationAt F E b)))).comp hs.continuousAt).snd.eventually_ne
        (((trivializationAt F E b).continuousLinearEquivAt R b
          (mem_baseSet_trivializationAt F E b)).map_ne_zero_iff.mpr hb))).mono
      fun p hp hz =>
        hp.2 (((trivializationAt F E b).continuousLinearEquivAt R p hp.1).map_eq_zero_iff.mpr hz)

end VectorBundle
