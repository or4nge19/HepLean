/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ShrinkingLemma

/-!
# Locally finite covers by prescribed neighbourhoods

## i. Overview

The pointwise basis refinement for locally compact paracompact spaces allows
basic neighbourhoods of a prescribed shape, including supports of chart bumps.

## ii. Key results

* `refinement_of_locallyCompact_paracompact_of_nhds_basis_set`

## iii. Table of contents

- A. Locally finite covers by prescribed neighbourhoods

## iv. References

* `Mathlib.Topology.Compactness.Paracompact`
* `Mathlib.Topology.ShrinkingLemma`
-/

/-!
## A. Locally finite covers by prescribed neighbourhoods
-/

public section

open Set Filter Topology

universe u v

/-- A closed subset of a locally compact paracompact Hausdorff space admits a
locally finite cover by prescribed basic neighbourhoods centered in the subset.
Shrink a locally finite relatively compact cover, then cover each compact piece
by finitely many basic sets inside the original open member. -/
lemma refinement_of_locallyCompact_paracompact_of_nhds_basis_set
    {X : Type v} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    [ParacompactSpace X] [T2Space X] {ι : X → Type u} {p : ∀ x, ι x → Prop}
    {B : ∀ x, ι x → Set X} {s : Set X} (hs : IsClosed s)
    (hB : ∀ x ∈ s, (𝓝 x).HasBasis (p x) (B x)) :
    ∃ (α : Type v) (c : α → X) (r : ∀ a, ι (c a)),
      (∀ a, c a ∈ s ∧ p (c a) (r a)) ∧ s ⊆ ⋃ a, B (c a) (r a) ∧
        LocallyFinite fun a ↦ B (c a) (r a) := by
  choose L hL hx using fun x : X ↦ exists_compact_mem_nhds x
  obtain ⟨U, ho, hc, hf, hu⟩ := precise_refinement (fun x ↦ interior (L x))
    (fun _ ↦ isOpen_interior) (iUnion_eq_univ_iff.2 fun x ↦ ⟨x, mem_interior_iff_mem_nhds.2 (hx x)⟩)
  obtain ⟨V, hcov, hv, hsub⟩ := exists_subset_iUnion_closed_subset hs ho
    (fun x _ ↦ hf.point_finite x) (hc.symm ▸ subset_univ s)
  have hk (i : X) : IsCompact (V i ∩ s) :=
    ((hL i).of_isClosed_subset (hv i)
      ((hsub i).trans ((hu i).trans interior_subset))).inter_right hs
  choose! r hp hr using fun i (x : ↑(V i ∩ s)) ↦
    (hB x x.2.2).mem_iff.1 ((ho i).mem_nhds (hsub i x.2.1))
  have hm (i x : X) (h : x ∈ V i ∩ s) : B x (r i ⟨x, h⟩) ∈ 𝓝 x :=
    (hB x h.2).mem_of_mem (hp _ ⟨x, h⟩)
  choose T hT using fun i ↦ (hk i).elim_nhds_subcover' _ (hm i)
  let A (i : X) : Set ↑(V i ∩ s) := T i
  refine ⟨Σ i, A i, fun a ↦ a.2, fun a ↦ r a.1 a.2, ?_, ?_, ?_⟩
  · exact fun a ↦ ⟨a.2.1.2.2, hp _ _⟩
  · intro x h
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov h)
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hT i ⟨hi, h⟩)
    exact mem_iUnion.2 ⟨⟨i, y, hy⟩, hxy⟩
  · intro x
    obtain ⟨W, hw, hfin⟩ := hf x
    refine ⟨W, hw, ?_⟩
    have h : (⋃ i ∈ {i | (U i ∩ W).Nonempty}, range (Sigma.mk i) : Set (Σ i, A i)).Finite :=
      hfin.biUnion fun i _ ↦ finite_range _
    apply h.subset
    rintro ⟨i, a⟩ ⟨y, hy, hy'⟩
    exact mem_iUnion₂.mpr ⟨i, ⟨y, hr i a hy, hy'⟩, a, rfl⟩
