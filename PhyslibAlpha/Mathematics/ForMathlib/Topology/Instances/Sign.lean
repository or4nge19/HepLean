/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Instances.Sign
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The sign is locally constant off zero

`Mathlib.Topology.Instances.Sign` gives `SignType` the discrete topology and proves
`continuousAt_sign_of_ne_zero` in an order topology.

## i. Overview

This file draws two consequences.

## ii. Key results

* `continuousAt_sign_cast_of_ne_zero`: the sign, cast to any type carrying `0`, `1` and `-1`, is
  continuous away from `0`.
* `IsPreconnected.sign_eq_of_continuousOn_of_orderClosedTopology`: a continuous function without
  zeros on a preconnected set has constant sign, in an order-closed topology (the intermediate
  value theorem). Mathlib's `IsPreconnected.sign_eq_of_continuousOn` asks for an order topology.

## iii. Table of contents

- A. The sign is locally constant off zero

## iv. References

* `Mathlib.Topology.Instances.Sign`
* `Mathlib.Topology.Order.IntermediateValue`
-/

/-!
## A. The sign is locally constant off zero
-/

@[expose] public section

open Set

variable {α : Type*} [LinearOrder α] [Zero α] [TopologicalSpace α]

/-- The sign read in any space is continuous away from `0`: `SignType` is discrete. -/
lemma continuousAt_sign_cast_of_ne_zero [OrderTopology α] {β : Type*} [Zero β] [One β] [Neg β]
    [TopologicalSpace β] {a : α} (h : a ≠ 0) :
    ContinuousAt (fun s : α ↦ (SignType.sign s : β)) a :=
  ContinuousAt.comp (g := fun s : SignType ↦ (s : β)) continuous_of_discreteTopology.continuousAt
    (continuousAt_sign_of_ne_zero h)

/-- A continuous function without zeros on a preconnected set has constant sign (the
intermediate value theorem), in an order-closed topology: Mathlib's
`IsPreconnected.sign_eq_of_continuousOn` asks for an order topology. -/
lemma IsPreconnected.sign_eq_of_continuousOn_of_orderClosedTopology [OrderClosedTopology α]
    {X : Type*} [TopologicalSpace X] {s : Set X} {g : X → α} (hs : IsPreconnected s)
    (hg : ContinuousOn g s) (h0 : ∀ x ∈ s, g x ≠ 0) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    SignType.sign (g x) = SignType.sign (g y) := by
  rcases (h0 x hx).lt_or_gt with hxn | hxp <;> rcases (h0 y hy).lt_or_gt with hyn | hyp
  · rw [sign_neg hxn, sign_neg hyn]
  · obtain ⟨z, hz, hz0⟩ := hs.intermediate_value hx hy hg ⟨hxn.le, hyp.le⟩
    exact absurd hz0 (h0 z hz)
  · obtain ⟨z, hz, hz0⟩ := hs.intermediate_value hy hx hg ⟨hyn.le, hxp.le⟩
    exact absurd hz0 (h0 z hz)
  · rw [sign_pos hxp, sign_pos hyp]
