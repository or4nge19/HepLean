/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Order-connected sets under affine maps

Affine changes of parameter preserve order-connectedness of preimages.

## i. Overview

The preimage of an order-connected set under an affine map `t ↦ a * t + b` of a linearly ordered
ring is order-connected, for every `a`: the map is monotone for `0 ≤ a` and antitone for `a ≤ 0`.
On `ℝ` these are the intervals, and the affine maps are the changes of parameter of curves.

## ii. Key results

* `Set.OrdConnected.preimage_mul_add`: affine preimages of order-connected sets.
* `Set.OrdConnected.union`: two order-connected sets that meet have an order-connected union.

## iii. Table of contents

- A. Order-connected sets under affine maps

## iv. References

* `Mathlib.Algebra.Order.Ring.Defs`
* `Mathlib.Algebra.Order.Ring.Unbundled.Basic`
* `Mathlib.Order.Interval.Set.OrdConnected`
-/

/-!
## A. Order-connected sets under affine maps
-/

@[expose] public section

/-- The preimage of an order-connected set under an affine map is order-connected. -/
lemma Set.OrdConnected.preimage_mul_add {𝕜 : Type*} [Ring 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜]
    {s : Set 𝕜} (hs : s.OrdConnected) (a b : 𝕜) : ((fun t ↦ a * t + b) ⁻¹' s).OrdConnected := by
  rcases le_total 0 a with ha | ha
  · exact hs.preimage_mono fun _ _ h ↦ by gcongr
  · exact hs.preimage_anti fun _ _ h ↦ add_le_add_left (mul_le_mul_of_nonpos_left h ha) b


/-- Two order-connected subsets of a linear order that meet have an order-connected union. -/
lemma Set.OrdConnected.union {α : Type*} [LinearOrder α] {s t : Set α} (hs : s.OrdConnected)
    (ht : t.OrdConnected) (hst : (s ∩ t).Nonempty) : (s ∪ t).OrdConnected := by
  obtain ⟨z, hzs, hzt⟩ := hst
  refine ⟨fun x hx y hy w hw ↦ ?_⟩
  rcases le_total w z with hwz | hzw
  · exact hx.elim (fun hx ↦ Or.inl (hs.out hx hzs ⟨hw.1, hwz⟩))
      fun hx ↦ Or.inr (ht.out hx hzt ⟨hw.1, hwz⟩)
  · exact hy.elim (fun hy ↦ Or.inl (hs.out hzs hy ⟨hzw, hw.2⟩))
      fun hy ↦ Or.inr (ht.out hzt hy ⟨hzw, hw.2⟩)

end
