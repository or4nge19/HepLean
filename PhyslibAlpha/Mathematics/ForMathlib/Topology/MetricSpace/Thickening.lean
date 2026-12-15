/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Lipschitz maps on closed thickenings

## i. Overview

A `K`-Lipschitz map constant equal to `c` on `s` stays within `K * max 0 δ` of `c` on the closed
`δ`-thickening of `s`; for `δ ≤ 0` the thickening is `closure s` and the bound is `f = c`.

## ii. Key results

* `LipschitzWith.dist_le_mul_of_mem_cthickening`

## iii. Table of contents

- A. Lipschitz maps on closed thickenings

## iv. References

* `Mathlib.Topology.MetricSpace.Thickening`
-/

/-!
## A. Lipschitz maps on closed thickenings
-/

@[expose] public section

open Set Filter Metric NNReal

/-- A `K`-Lipschitz map equal to `c` on `s` is within `K * max 0 δ` of `c` on `cthickening δ s`. -/
lemma LipschitzWith.dist_le_mul_of_mem_cthickening {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {K : ℝ≥0} {f : α → β} (hf : LipschitzWith K f) {s : Set α} {c : β}
    (hs : ∀ y ∈ s, f y = c) {δ : ℝ} {x : α} (hx : x ∈ cthickening δ s) :
    dist (f x) c ≤ K * max 0 δ := by
  rw [cthickening_eq_iInter_thickening''] at hx
  refine ge_of_tendsto (((continuous_const.mul continuous_id).tendsto _).mono_left
    nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall (s := Ioi (max 0 δ)) fun ε hε ↦ ?_)
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 (mem_iInter₂.1 hx ε hε)
  calc dist (f x) c = dist (f x) (f y) := by rw [hs y hy]
    _ ≤ K * dist x y := hf.dist_le_mul x y
    _ ≤ K * ε := by gcongr
