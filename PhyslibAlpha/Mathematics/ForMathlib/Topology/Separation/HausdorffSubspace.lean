/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Compact sets in a Hausdorff subspace

A compact subset of a Hausdorff space is closed.

## i. Overview

This file records the relative statement for a
Hausdorff subspace of an arbitrary topological space.

**Implementation notes**

`K` need not be closed in the ambient space: in the line with two origins, a compact interval
around one origin lies in a Hausdorff copy of `ℝ`, and its closure contains the other origin.

## ii. Key results

* `IsCompact.inter_closure_eq`: a compact `K` contained in a Hausdorff subspace `U` is closed in
  `U`, that is `U ∩ closure K = K`.

## iii. Table of contents

- A. Compact sets in a Hausdorff subspace

## iv. References

* `Mathlib.Topology.Separation.Hausdorff`
-/

/-!
## A. Compact sets in a Hausdorff subspace
-/

@[expose] public section

open Set Topology

/-- **A compact set is closed in a Hausdorff subspace containing it**: the subspace meets its
closure in the set itself. -/
lemma IsCompact.inter_closure_eq {X : Type*} [TopologicalSpace X] {K U : Set X}
    (hK : IsCompact K) (hKU : K ⊆ U) [T2Space U] : U ∩ closure K = K :=
  subset_antisymm (fun x hx ↦ ((IsInducing.subtypeVal.isCompact_preimage_iff
      (by rwa [Subtype.range_coe])).2 hK).isClosed.closure_subset (a := ⟨x, hx.1⟩)
        (closure_subtype.2 (by
          simpa only [Subtype.image_preimage_coe, inter_eq_right.2 hKU] using hx.2)))
    fun _ hx ↦ ⟨hKU hx, subset_closure hx⟩
