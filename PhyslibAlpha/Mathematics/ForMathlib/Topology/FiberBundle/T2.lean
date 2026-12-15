/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Hausdorff total spaces of fibre bundles

The total space of a fibre bundle is Hausdorff when the base and the fibre are
(`FiberBundle.t2Space_totalSpace`).

## i. Overview

Two points in different fibres are separated through the
continuous projection; two points in the same fibre lie in the source of a trivialization, which
is an open embedding into the Hausdorff space `B × F`. Mathlib has the fibrewise statement
`FiberBundle.t2Space`.

## ii. Key results

* `t2Space_totalSpace`

## iii. Table of contents

- A. Hausdorff total spaces of fibre bundles

## iv. References

* `Mathlib.Topology.FiberBundle.Basic`
* `Mathlib.Topology.Separation.Hausdorff`
-/

/-!
## A. Hausdorff total spaces of fibre bundles
-/

public section

open Bundle Topology Set

namespace FiberBundle

variable {B F : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- The total space of a fibre bundle is Hausdorff when the base and the fibre are. -/
lemma t2Space_totalSpace [T2Space B] [T2Space F] : T2Space (TotalSpace F E) := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hb : x.proj = y.proj
  · -- same fibre: separate inside a trivialization
    set e := trivializationAt F E x.proj
    have hx : x ∈ e.source := e.mem_source.mpr (mem_baseSet_trivializationAt F E x.proj)
    have hy : y ∈ e.source := e.mem_source.mpr (hb ▸ mem_baseSet_trivializationAt F E x.proj)
    have hemb := e.toOpenPartialHomeomorph.isOpenEmbedding_restrict
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ :=
      @t2_separation _ _ hemb.t2Space (⟨x, hx⟩ : e.source) ⟨y, hy⟩ (fun h => hxy (by simpa using h))
    refine ⟨Subtype.val '' u, Subtype.val '' v, e.open_source.isOpenMap_subtype_val u hu,
      e.open_source.isOpenMap_subtype_val v hv, ⟨⟨x, hx⟩, hxu, rfl⟩, ⟨⟨y, hy⟩, hyv, rfl⟩, ?_⟩
    exact huv.image Subtype.val_injective.injOn (subset_univ _) (subset_univ _)
  · -- different fibres: separate through the projection
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hb
    exact ⟨TotalSpace.proj ⁻¹' u, TotalSpace.proj ⁻¹' v, hu.preimage (continuous_proj F E),
      hv.preimage (continuous_proj F E), hxu, hyv, huv.preimage _⟩

end FiberBundle
