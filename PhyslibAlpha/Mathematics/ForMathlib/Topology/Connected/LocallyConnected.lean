/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Second countability through a continuous injection (Poincaré–Volterra)

A weakly locally compact, locally connected space satisfying the countable chain condition is
second countable if it injects continuously into a second countable Hausdorff space.

## i. Overview

The
countable chain condition holds when the images of nonempty open sets have nonempty interior.

**Implementation notes**

Components of preimages of basic sets give a countable open cover subordinate to compact
neighbourhoods. Each compact neighbourhood embeds in the target, so its second countability is a
conclusion, not a hypothesis. Mathlib's `Topology.IsInducing.secondCountableTopology` and
`Topology.IsEmbedding.secondCountableTopology` transfer second countability along inducing maps
only.

Bourbaki's Theorem 1 asks a connected regular domain and a map with discrete fibres; here the
domain need not be regular, the countable chain condition replaces connectedness, and the map is
injective into a Hausdorff space.

## ii. Key results

* `TopologicalSpace.secondCountableTopology_of_continuous_injective`: the injective
  Poincaré–Volterra theorem.
* `TopologicalSpace.secondCountableTopology_of_continuous_injective_of_interior_image`: the same,
  with the countable chain condition derived from images with nonempty interior.

## iii. Table of contents

- A. Second countability through a continuous injection (Poincaré–Volterra)

## iv. References

* N. Bourbaki, *General Topology*, Chapter I, §11.7, Theorem 1 and Corollary 3 (the
  Poincaré–Volterra theorem).
-/

/-!
## A. Second countability through a continuous injection (Poincaré–Volterra)
-/

@[expose] public section

open Set Function Topology

namespace TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A component of the preimage of a basic set inside a compact neighbourhood: for `f`
continuous and injective into a Hausdorff space and `C` a compact neighbourhood of `x`, some basic
set around `f x` has preimage whose component at `x` lies in `interior C` (it avoids the closed
image of `frontier C`). -/
lemma IsTopologicalBasis.exists_connectedComponentIn_preimage_subset_interior [T2Space Y]
    {B : Set (Set Y)} (hB : IsTopologicalBasis B) {f : X → Y} (hf : Continuous f)
    (hinj : Injective f) {C : Set X} (hC : IsCompact C) {x : X} (hx : C ∈ 𝓝 x) :
    ∃ R ∈ B, f x ∈ R ∧ connectedComponentIn (f ⁻¹' R) x ⊆ interior C := by
  have : T2Space X := T2Space.of_injective_continuous hinj hf
  obtain ⟨R, hRB, hxR, hRF⟩ := hB.exists_subset_of_mem_open (a := f x) (u := (f '' frontier C)ᶜ)
    (by
      rintro ⟨y, hy, hxy⟩
      rw [hinj hxy] at hy
      exact hy.2 (mem_interior_iff_mem_nhds.2 hx))
    ((hC.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans hC.isClosed.closure_subset)).image hf).isClosed.isOpen_compl
  refine ⟨R, hRB, hxR, isPreconnected_connectedComponentIn.subset_left_of_subset_union
    isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_right (compl_subset_compl.2 interior_subset_closure))
    (fun w hw ↦ ?_) ⟨x, mem_connectedComponentIn hxR, mem_interior_iff_mem_nhds.2 hx⟩⟩
  by_contra h
  simp only [mem_union, mem_compl_iff, not_or, not_not] at h
  exact hRF (connectedComponentIn_subset (f ⁻¹' R) x hw) ⟨w, ⟨h.2, h.1⟩, rfl⟩

/-- The injective Poincaré–Volterra theorem: a weakly locally compact, locally connected domain
with the countable chain condition inherits second countability through a continuous injection. -/
lemma secondCountableTopology_of_continuous_injective [T2Space Y] [SecondCountableTopology Y]
    [LocallyConnectedSpace X] [WeaklyLocallyCompactSpace X] {f : X → Y}
    (hf : Continuous f) (hinj : Injective f)
    (hccc : ∀ a : Set (Set X), a.PairwiseDisjoint id → (∀ u ∈ a, IsOpen u) →
      (∀ u ∈ a, u.Nonempty) → a.Countable) :
    SecondCountableTopology X := by
  have hcount : ∀ R ∈ countableBasis Y,
      (range fun x : f ⁻¹' R ↦ connectedComponentIn (f ⁻¹' R) x).Countable := fun R hR ↦
    hccc _
      (by
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
        refine Set.disjoint_left.2 fun z hzx hzy ↦ hxy ?_
        simp only [id] at hzx hzy ⊢
        exact (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)
      (by
        rintro _ ⟨x, rfl⟩
        exact ((isOpen_of_mem_countableBasis hR).preimage hf).connectedComponentIn)
      (by
        rintro _ ⟨x, rfl⟩
        exact ⟨x, mem_connectedComponentIn x.2⟩)
  let W : Set (Set X) := {Ω | ∃ R ∈ countableBasis Y, ∃ x : f ⁻¹' R,
    Ω = connectedComponentIn (f ⁻¹' R) x ∧
      ∃ C : Set X, Ω ⊆ C ∧ SecondCountableTopology C}
  have hW : W.Countable := ((countable_countableBasis Y).biUnion hcount).mono fun Ω hΩ ↦ by
    obtain ⟨R, hR, x, hΩ, -⟩ := hΩ
    exact mem_biUnion hR ⟨x, hΩ.symm⟩
  have : Countable W := hW.to_subtype
  have hWs : ∀ Ω : W, SecondCountableTopology (Ω : Set X) := fun Ω ↦ by
    obtain ⟨R, -, x, -, C, hΩC, hCs⟩ := Ω.2
    exact (Topology.IsEmbedding.inclusion hΩC).secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U := fun Ω : W ↦ (Ω : Set X))
    (fun Ω ↦ ?_) (eq_univ_of_forall fun x ↦ ?_)
  · obtain ⟨R, hR, x, hΩ, -⟩ := Ω.2
    rw [hΩ]
    exact ((isOpen_of_mem_countableBasis hR).preimage hf).connectedComponentIn
  obtain ⟨C, hCc, hCx⟩ := exists_compact_mem_nhds x
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
  have hCs : SecondCountableTopology C :=
    ((hf.comp continuous_subtype_val).isClosedEmbedding
      (hinj.comp Subtype.val_injective)).isEmbedding.secondCountableTopology
  obtain ⟨R, hR, hxR, hRC⟩ :=
    (isBasis_countableBasis Y).exists_connectedComponentIn_preimage_subset_interior hf hinj hCc
      hCx
  exact mem_iUnion.2 ⟨⟨_, R, hR, ⟨x, hxR⟩, rfl, C, hRC.trans interior_subset, hCs⟩,
    mem_connectedComponentIn hxR⟩

/-- **Poincaré–Volterra, injective form, with the chain condition from images**: as
`secondCountableTopology_of_continuous_injective`, the countable chain condition replaced by
images of nonempty open sets having nonempty interior. -/
lemma secondCountableTopology_of_continuous_injective_of_interior_image [T2Space Y]
    [SecondCountableTopology Y] [LocallyConnectedSpace X] [WeaklyLocallyCompactSpace X]
    {f : X → Y} (hf : Continuous f)
    (hinj : Injective f)
    (hopen : ∀ u : Set X, IsOpen u → u.Nonempty → (interior (f '' u)).Nonempty) :
    SecondCountableTopology X :=
  secondCountableTopology_of_continuous_injective hf hinj (fun _ hd ho hne ↦
    Set.PairwiseDisjoint.countable_of_nonempty_interior (s := (f '' ·))
      (fun _ hu _ hv huv ↦ (disjoint_image_iff hinj).2 (hd hu hv huv))
      fun u hu ↦ hopen u (ho u hu) (hne u hu))

end TopologicalSpace
