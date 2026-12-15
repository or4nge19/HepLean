/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Germs within a set carried by a map

This file compares two readings of "`φ` carries the germ of `A` at `x` onto the germ of `P` at
`φ x`": the germ reading `map φ (𝓝[A] x) = 𝓝[P] (φ x)` and the preimage reading
`A =ᶠ[𝓝 x] φ ⁻¹' P`.

## i. Overview

Mathlib has the special cases of embeddings and open embeddings
(`Topology.IsInducing.map_nhdsWithin_eq`, `Topology.IsOpenEmbedding.map_nhdsWithin_preimage_eq`).

## ii. Key results

* `Set.InjOn.eventuallyEq_preimage_of_map_nhdsWithin_eq`: for `φ` injective on a neighbourhood of
  `x` and continuous at `x`, the germ reading gives the preimage reading.
* `Filter.map_nhdsWithin_eq_of_map_nhds_eq`: for `φ` carrying `𝓝 x` onto `𝓝 (φ x)`, the preimage
  reading gives the germ reading.
* `Set.InjOn.eventually_map_nhdsWithin_eq`: for `φ` injective and continuous on a neighbourhood of
  `x` in a locally compact space, into a Hausdorff space, the germ reading at `x` holds at every
  point near `x`, since `φ` is a closed embedding on a compact neighbourhood.

## iii. Table of contents

- A. Germs within a set carried by a map

## iv. References

* `Mathlib.Topology.Compactness.LocallyCompact`
* `Mathlib.Topology.ContinuousOn`
* `Mathlib.Topology.Separation.Hausdorff`
-/

/-!
## A. Germs within a set carried by a map
-/

@[expose] public section

open Set Filter
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {φ : X → Y} {U A : Set X}
  {P : Set Y} {x : X}

/-- A germ carried onto a germ is a preimage germ: a map injective on a neighbourhood `U` of
`x` and continuous at `x`, carrying the germ of `A` at `x` onto the germ of `P` at `φ x`, reads `A`
near `x` as `φ ⁻¹' P`. -/
lemma Set.InjOn.eventuallyEq_preimage_of_map_nhdsWithin_eq (hi : InjOn φ U) (hU : U ∈ 𝓝 x)
    (hc : ContinuousAt φ x) (h : map φ (𝓝[A] x) = 𝓝[P] (φ x)) : A =ᶠ[𝓝 x] φ ⁻¹' P := by
  filter_upwards [hU, mem_nhdsWithin_iff_eventually.1 (mem_map.1 (h.le self_mem_nhdsWithin)),
    hc.preimage_mem_nhds (mem_nhdsWithin_iff_eventually.1
      (h.ge (image_mem_map (inter_mem_nhdsWithin A hU))))] with p hpU hpA hpP
  exact ⟨hpA, fun hp ↦ let ⟨_, ⟨hqA, hqU⟩, hqp⟩ := hpP hp; hi hqU hpU hqp ▸ hqA⟩

/-- A map onto neighbourhoods carries preimage germs onto germs: if `φ` maps `𝓝 x` onto
`𝓝 (φ x)`, a set that is `φ ⁻¹' P` near `x` has its germ at `x` carried onto the germ of `P` at
`φ x`. -/
lemma Filter.map_nhdsWithin_eq_of_map_nhds_eq (hφ : map φ (𝓝 x) = 𝓝 (φ x))
    (h : A =ᶠ[𝓝 x] φ ⁻¹' P) : map φ (𝓝[A] x) = 𝓝[P] (φ x) := by
  rw [nhdsWithin_eq_iff_eventuallyEqSet.2 h]
  simp only [nhdsWithin, map_inf_principal_preimage, hφ]

/-- A germ carried onto a germ by a map injective near the point is carried at nearby points:
on a compact neighbourhood the map is a closed embedding, so the germ equality at `x` propagates
to every point near `x`. -/
lemma Set.InjOn.eventually_map_nhdsWithin_eq [LocallyCompactSpace X] [T2Space Y]
    (hi : InjOn φ U) (hU : U ∈ 𝓝 x) (hc : ContinuousOn φ U)
    (h : map φ (𝓝[A] x) = 𝓝[P] (φ x)) : ∀ᶠ p in 𝓝 x, map φ (𝓝[A] p) = 𝓝[P] (φ p) := by
  have hpre := (hi.eventuallyEq_preimage_of_map_nhdsWithin_eq hU (hc.continuousAt hU) h).mem_iff
  obtain ⟨C, ⟨hCn, hCc⟩, hCs⟩ := (compact_basis_nhds x).mem_iff.1 (inter_mem hU hpre)
  obtain ⟨B, hBo, hxB, hB⟩ := mem_nhdsWithin.1 (h ▸ image_mem_map
    (inter_mem_nhdsWithin A (interior_mem_nhds.2 hCn)) : φ '' (A ∩ interior C) ∈ 𝓝[P] (φ x))
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
  have hemb : Topology.IsClosedEmbedding (C.domRestrict φ) :=
    (hc.mono fun _ hy ↦ (hCs hy).1).domRestrict.isClosedEmbedding
      (hi.mono fun _ hy ↦ (hCs hy).1).injective
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hCn),
    (hc.continuousAt hU).preimage_mem_nhds (hBo.mem_nhds hxB)] with p hpC hpB
  have hpU : U ∈ 𝓝 p := mem_of_superset (mem_interior_iff_mem_nhds.1 hpC) fun _ hy ↦ (hCs hy).1
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨(hc.continuousAt hpU).mono_left
    nhdsWithin_le_nhds, ?_⟩) fun s hs ↦ ?_
  · filter_upwards [inter_mem_nhdsWithin A (mem_interior_iff_mem_nhds.1 hpC)] with y hy
    exact (hCs hy.2).2.1 hy.1
  obtain ⟨V, hVo, hpV, hVs⟩ := mem_nhdsWithin.1 (mem_map.1 hs)
  obtain ⟨O, hOo, hO⟩ := hemb.isInducing.isOpen_iff.1
    ((hVo.inter isOpen_interior).preimage continuous_subtype_val)
  refine mem_nhdsWithin.2 ⟨B ∩ O, hBo.inter hOo,
    ⟨hpB, (Set.ext_iff.1 hO ⟨p, interior_subset hpC⟩).2 ⟨hpV, hpC⟩⟩,
    fun z ⟨⟨hzB, hzO⟩, hzP⟩ ↦ ?_⟩
  obtain ⟨a, ⟨haA, haC⟩, rfl⟩ := hB ⟨hzB, hzP⟩
  exact hVs ⟨((Set.ext_iff.1 hO ⟨a, interior_subset haC⟩).1 hzO).1, haA⟩
