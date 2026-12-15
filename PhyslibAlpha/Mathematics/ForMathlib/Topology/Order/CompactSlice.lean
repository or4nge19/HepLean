/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Order.Zorn
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Compactness.Compact

/-!
# Maximal chains through a compact slice

Let `r` be a reflexive transitive relation on `P`, `τ : P → T` a map into a linear order that is
strictly increasing along `r`, and `slice : X → P` a map from a nonempty compact space such that
comparability with any fixed element is a closed condition on `X`.

## i. Overview

If every element at level
`≤ t` lies below a point of the slice, every element at level `≥ t` lies above one, and every pair
`r p q` straddling the level `t` is interpolated by a point of the slice, then every maximal chain
meets the slice (`IsMaxChain.exists_mem_compact_slice`). Compactness reduces the simultaneous
interpolation of a whole chain to interpolation between two of its elements.

## ii. Key results

* `IsMaxChain.exists_mem_compact_slice`

## iii. Table of contents

- A. Maximal chains through a compact slice

## iv. References

* `Mathlib.Order.Zorn`
* `Mathlib.Data.Finset.Max`
* `Mathlib.Topology.Compactness.Compact`
-/

/-!
## A. Maximal chains through a compact slice
-/

public section

open Set

/-- A maximal chain meets a compact slice provided pairs straddling it interpolate
and each single element can be continued to the slice. Comparability with each fixed
element must cut out a closed set on the slice. -/
lemma IsMaxChain.exists_mem_compact_slice {P T X : Type*} [LinearOrder T]
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {r : P → P → Prop} (hrefl : ∀ p, r p p) (htrans : ∀ ⦃p q z⦄, r p q → r q z → r p z)
    (τ : P → T) (hτ : ∀ ⦃p q⦄, r p q → p ≠ q → τ p < τ q) (t : T) (slice : X → P)
    (hclosed : ∀ p, IsClosed {x | r p (slice x) ∨ r (slice x) p})
    (hleft : ∀ p, τ p ≤ t → ∃ x, r p (slice x)) (hright : ∀ q, t ≤ τ q → ∃ x, r (slice x) q)
    (hbetween : ∀ ⦃p q⦄, r p q → τ p ≤ t → t ≤ τ q → ∃ x, r p (slice x) ∧ r (slice x) q)
    {c : Set P} (hc : IsMaxChain r c) : ∃ x, slice x ∈ c := by
  classical
  let A (p : c) := {x | r p.val (slice x) ∨ r (slice x) p.val}
  have ordered (p q : c) (h : τ p ≤ τ q) : r p.val q.val := by
    by_cases he : p.val = q.val
    · rw [he]; exact hrefl _
    · exact (hc.1 p.2 q.2 he).resolve_right fun hqp ↦ (hτ hqp (Ne.symm he)).not_ge h
  have hfinite (F : Finset c) : (⋂ p ∈ F, A p).Nonempty := by
    let L := F.filter fun p : c ↦ τ p.val ≤ t
    let R := F.filter fun p : c ↦ t ≤ τ p.val
    have meet (x : X) (hl : ∀ p ∈ L, r p.val (slice x)) (hr : ∀ p ∈ R, r (slice x) p.val) :
        (⋂ p ∈ F, A p).Nonempty := by
      refine ⟨x, mem_iInter₂.mpr fun p hp ↦ ?_⟩
      exact (le_total (τ p) t).elim (fun h ↦ Or.inl (hl p (Finset.mem_filter.mpr ⟨hp,h⟩)))
        (fun h ↦ Or.inr (hr p (Finset.mem_filter.mpr ⟨hp,h⟩)))
    by_cases hl : L.Nonempty
    · obtain ⟨p,hp,hpmax⟩ := L.exists_max_image (fun i ↦ τ i.val) hl
      have hpt : τ p ≤ t := (Finset.mem_filter.mp hp).2
      by_cases hr : R.Nonempty
      · obtain ⟨q,hq,hqmin⟩ := R.exists_min_image (fun i ↦ τ i.val) hr
        have htq : t ≤ τ q := (Finset.mem_filter.mp hq).2
        obtain ⟨x,hpx,hxq⟩ := hbetween (ordered p q (hpt.trans htq)) hpt htq
        exact meet x (fun z hz ↦ htrans (ordered z p (hpmax z hz)) hpx)
          (fun z hz ↦ htrans hxq (ordered q z (hqmin z hz)))
      · obtain ⟨x,hpx⟩ := hleft p hpt
        exact meet x (fun z hz ↦ htrans (ordered z p (hpmax z hz)) hpx)
            (fun z hz ↦ (hr ⟨z,hz⟩).elim)
    · by_cases hr : R.Nonempty
      · obtain ⟨q,hq,hqmin⟩ := R.exists_min_image (fun i ↦ τ i.val) hr
        obtain ⟨x,hxq⟩ := hright q (Finset.mem_filter.mp hq).2
        exact meet x (fun z hz ↦ (hl ⟨z,hz⟩).elim)
            (fun z hz ↦ htrans hxq (ordered q z (hqmin z hz)))
      · exact meet (Classical.arbitrary X) (fun z hz ↦ (hl ⟨z,hz⟩).elim)
          (fun z hz ↦ (hr ⟨z,hz⟩).elim)
  obtain ⟨x,hx⟩ := CompactSpace.iInter_nonempty (t := A) (fun p ↦ hclosed p.val) hfinite
  have he := hc.2 (hc.1.insert (a := slice x) fun p hp _ ↦ (mem_iInter.mp hx ⟨p,hp⟩).symm)
    (subset_insert _ _)
  exact ⟨x, he.symm ▸ mem_insert _ _⟩
