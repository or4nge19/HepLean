/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Charted spaces: product models, Lindelöf sets and Hausdorff neighbourhoods

`ModelProd H H'` is a definition for `H × H'`, so instance search does not see the product instances
through it; `ModelProd.secondCountableTopology` and `ModelProd.locallyCompactSpace` restate them.

## i. Overview

Over a second countable model, every subset of a Lindelöf set (a compact set, say) is second
countable. Weights with closed supports in the domains of partial homeomorphisms into a Hausdorff
space, locally finite and summing to `1` near the points of a set `S`, make an open neighbourhood
of `S` Hausdorff: two points that cannot be separated share a support, which lies in one chart
domain.

**Implementation notes**

The weights of `exists_isOpen_t2Space_of_sum_eq_one` take values in any additive commutative
monoid with a `1 ≠ 0` and need no continuity. Local finiteness cannot be dropped: on the line with
two origins `0, 0'`, the indicators of `{0}`, `{0'}`, `[1, ∞)`, `(-∞, -1]`, `[1/(n+1), 1/n)` and
`(-1/n, -1/(n+1)]` have closed supports in one of the two standard charts and sum to `1`, while
no Hausdorff open set contains both origins.

## ii. Key results

* `ChartedSpace.secondCountable_of_subset_isLindelof`: a subset of a Lindelöf set of a charted
  space over a second countable model is second countable; the set form of
  `ChartedSpace.secondCountable_of_countable_cover`.
* `exists_isOpen_t2Space_of_sum_eq_one`: weights subordinate to Hausdorff chart domains give a
  Hausdorff open neighbourhood.

## iii. Table of contents

- A. Charted spaces

## iv. References

* `Mathlib.Geometry.Manifold.ChartedSpace`
* `Mathlib.Topology.Compactness.Lindelof`
* `Mathlib.Topology.Compactness.LocallyCompact`
-/

/-!
## A. Charted spaces
-/

@[expose] public section

instance ModelProd.secondCountableTopology {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] [SecondCountableTopology H] [SecondCountableTopology H'] :
    SecondCountableTopology (ModelProd H H') :=
  inferInstanceAs (SecondCountableTopology (H × H'))

instance ModelProd.locallyCompactSpace {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    [LocallyCompactSpace H] [LocallyCompactSpace H'] : LocallyCompactSpace (ModelProd H H') :=
  inferInstanceAs (LocallyCompactSpace (H × H'))

/-- A subset of a Lindelöf set of a charted space over a second countable model is second
countable: countably many chart domains cover the Lindelöf set, each homeomorphic to a subset of
the model. -/
lemma ChartedSpace.secondCountable_of_subset_isLindelof (H : Type*) [TopologicalSpace H]
    [SecondCountableTopology H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S T : Set M}
    (hS : IsLindelof S) (hT : T ⊆ S) : SecondCountableTopology T := by
  obtain ⟨t, ht, -, hSt⟩ := hS.elim_nhds_subcover (fun x ↦ (chartAt H x).source)
    fun x _ ↦ chart_source_mem_nhds H x
  have : Countable t := ht.to_subtype
  have : ∀ x : M, SecondCountableTopology (chartAt H x).source :=
    fun x ↦ (chartAt H x).secondCountableTopology_source
  have : ∀ i : t, SecondCountableTopology (((↑) : T → M) ⁻¹' (chartAt H (i : M)).source) :=
    fun i ↦ ((Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).codRestrict
      (chartAt H (i : M)).source fun z ↦ z.2).secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun i : t ↦ ((↑) : T → M) ⁻¹' (chartAt H (i : M)).source)
    (fun i ↦ (chartAt H (i : M)).open_source.preimage continuous_subtype_val)
    (Set.eq_univ_of_forall fun z ↦ by
      obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.1 (hSt (hT z.2))
      exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hz⟩)

open Filter Topology in
/-- Weights supported in Hausdorff chart domains make a Hausdorff neighbourhood: weights
`ρ i` with closed supports in the domains of partial homeomorphisms into a Hausdorff space,
locally finite at the points of `S` and summing to `1` near each of them, make an open set
`U ⊇ S` Hausdorff; `hlf` is `fun x _ ↦ h x` for `h : LocallyFinite fun i ↦ tsupport (ρ i)`. Two
non-separated points of `U` lie in one support, hence in one chart. -/
lemma exists_isOpen_t2Space_of_sum_eq_one {H M : Type*} [TopologicalSpace H] [T2Space H]
    [TopologicalSpace M] {ι R : Type*} [AddCommMonoid R] [One R] [NeZero (1 : R)]
    {c : ι → OpenPartialHomeomorph M H} {ρ : ι → M → R}
    (hρ : ∀ i, tsupport (ρ i) ⊆ (c i).source) {S : Set M}
    (hlf : ∀ x ∈ S, ∃ t ∈ 𝓝 x, {i | (tsupport (ρ i) ∩ t).Nonempty}.Finite)
    (h1 : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ∑ᶠ i, ρ i y = 1) :
    ∃ U : Set M, IsOpen U ∧ S ⊆ U ∧ T2Space U := by
  refine ⟨{x | ∀ᶠ y in 𝓝 x, ∑ᶠ i, ρ i y = 1 ∧
      ∃ t ∈ 𝓝 y, {i | (tsupport (ρ i) ∩ t).Nonempty}.Finite}, isOpen_setOfPred_eventually_nhds,
    fun x hx ↦ (h1 x hx).and (by
      obtain ⟨t, ht, hfin⟩ := hlf x hx
      exact (eventually_eventually_nhds.2 ht).mono fun y hy ↦ ⟨t, hy, hfin⟩),
    t2Space_iff_disjoint_nhds.2 fun a b hab ↦ ?_⟩
  beta_reduce
  rw [nhds_subtype, nhds_subtype]
  refine Filter.disjoint_comap ?_
  by_contra hnd
  apply hab
  obtain ⟨t, ht, hfin⟩ := a.2.self_of_nhds.2
  obtain ⟨i, hai, hbi⟩ : ∃ i, (a : M) ∈ tsupport (ρ i) ∧ (b : M) ∈ tsupport (ρ i) := by
    by_contra hno
    obtain ⟨y, hy1, hyt, hy0⟩ := NeBot.nonempty_of_mem ⟨fun h ↦ hnd (disjoint_iff.2 h)⟩
      ((Filter.Eventually.filter_mono inf_le_left (a.2.mono fun _ h ↦ h.1)).and
        ((Filter.Eventually.filter_mono inf_le_left ht).and
          (hfin.eventually_all.2 fun i _ ↦ (em ((a : M) ∈ tsupport (ρ i))).elim
            (fun hai ↦ Filter.Eventually.filter_mono inf_le_right
              (notMem_tsupport_iff_eventuallyEq.1 fun hbi ↦ hno ⟨i, hai, hbi⟩))
            fun hai ↦ Filter.Eventually.filter_mono inf_le_left
              (notMem_tsupport_iff_eventuallyEq.1 hai))))
    refine zero_ne_one ((finsum_congr fun i ↦ ?_).trans finsum_zero |>.symm.trans hy1)
    by_cases hi : (tsupport (ρ i) ∩ t).Nonempty
    · exact hy0 i hi
    · exact image_eq_zero_of_notMem_tsupport fun hyi ↦ hi ⟨y, hyi, hyt⟩
  refine Subtype.ext ((c i).injOn (hρ i hai) (hρ i hbi) ?_)
  by_contra hne
  exact hnd (((c i).continuousAt (hρ i hai)).tendsto.disjoint (disjoint_nhds_nhds.2 hne)
    ((c i).continuousAt (hρ i hbi)).tendsto)
