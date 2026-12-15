/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Distance estimates near a compact level set

If `f` is locally Lipschitz within `s` at every point of a compact set `F ⊆ s` on which it equals
`b`, then `dist (f x) b ≤ C * infDist x F` for every `x ∈ s` in some thickening of `F`
(`IsCompact.exists_dist_le_mul_infDist`).

## i. Overview

The space need not be proper or locally compact. The
global form, for a Lipschitz map on a closed thickening, is
`LipschitzWith.dist_le_mul_of_mem_cthickening`.

## ii. Key results

* `IsCompact.exists_dist_le_mul_infDist`

## iii. Table of contents

- A. Distance estimates near a compact level set

## iv. References

* `Mathlib.Topology.MetricSpace.Lipschitz`
* `Mathlib.Topology.MetricSpace.Thickening`
-/

/-!
## A. Distance estimates near a compact level set
-/

@[expose] public section

open Set Filter Metric
open scoped Topology NNReal

/-- Near a compact set where a function is constant, local Lipschitz bounds give one bound by
distance to that set. The thickening makes the statement valid for the empty set as well. -/
lemma IsCompact.exists_dist_le_mul_infDist
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F s : Set X} (hF : IsCompact F) (hFs : F ⊆ s) {f : X → Y} {b : Y}
    (hf : ∀ x ∈ F, ∃ C : ℝ≥0, ∃ t ∈ 𝓝[s] x, LipschitzOnWith C f t)
    (h0 : ∀ x ∈ F, f x = b) :
    ∃ δ > 0, ∃ C : ℝ≥0, ∀ x ∈ s ∩ thickening δ F, dist (f x) b ≤ C * infDist x F := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, 0, by simp⟩
  have hloc : ∀ x ∈ F, ∃ ε > 0, ∃ C : ℝ≥0, LipschitzOnWith C f (ball x ε ∩ s) := by
    intro x hx
    rcases hf x hx with ⟨C, t, ht, hCt⟩
    rcases Metric.mem_nhdsWithin_iff.1 ht with ⟨ε, hε, hεt⟩
    exact ⟨ε, hε, C, hCt.mono hεt⟩
  choose ε hε C hC using hloc
  rcases hF.elim_nhds_subcover' (fun x hx ↦ ball x (ε x hx / 2))
    (fun x hx ↦ ball_mem_nhds x (half_pos (hε x hx))) with ⟨t, ht⟩
  have htne : t.Nonempty := by
    rcases hne with ⟨y, hy⟩
    rcases mem_iUnion₂.1 (ht hy) with ⟨z, hz, _⟩
    exact ⟨z, hz⟩
  refine ⟨t.inf' htne (fun z ↦ ε z z.2 / 2),
    (Finset.lt_inf'_iff _).2 (fun z _ ↦ half_pos (hε z z.2)),
    t.sup (fun z ↦ C z z.2), ?_⟩
  intro x hx
  rcases hF.exists_infDist_eq_dist hne x with ⟨y, hy, hxy⟩
  rcases mem_iUnion₂.1 (ht hy) with ⟨z, hz, hyz⟩
  have hxy' : dist x y < ε z z.2 / 2 :=
    (hxy ▸ (mem_thickening_iff_infDist_lt hne).1 hx.2).trans_le
      (Finset.inf'_le _ hz)
  have hxz : x ∈ ball (z : X) (ε z z.2) := by
    calc dist x (z : X) ≤ dist x y + dist y (z : X) := dist_triangle _ _ _
         _ < ε z z.2 / 2 + ε z z.2 / 2 := add_lt_add hxy' hyz
         _ = ε z z.2 := add_halves _
  calc dist (f x) b = dist (f x) (f y) := by rw [h0 y hy]
       _ ≤ C z z.2 * dist x y := (hC z z.2).dist_le_mul x ⟨hxz, hx.1⟩ y
         ⟨hyz.trans (half_lt_self (hε z z.2)), hFs hy⟩
       _ ≤ (t.sup (fun z ↦ C z z.2) : ℝ≥0) * infDist x F := by
         rw [hxy]
         exact mul_le_mul_of_nonneg_right
           (by exact_mod_cast (Finset.le_sup (f := fun z : F ↦ C z z.2) hz)) dist_nonneg
