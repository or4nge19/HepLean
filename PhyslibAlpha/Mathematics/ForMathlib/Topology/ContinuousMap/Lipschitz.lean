/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Compactness of uniformly Lipschitz families

The Arzelà–Ascoli theorem for uniformly Lipschitz maps: the continuous maps `X → F` that are
`K`-Lipschitz and send each `x` into a fixed compact set `Q x` form a compact subset of `C(X, F)`
with the compact-open topology.

## i. Overview

The domain need not be compact, so the statement serves both
curves on `[0, 1]` and rays on `[0, ∞)`.

## ii. Key results

* `ContinuousMap.isCompact_setOf_lipschitzWith`

## iii. Table of contents

- A. Compactness of uniformly Lipschitz families

## iv. References

* `Mathlib.Topology.EMetricSpace.Lipschitz`
* `Mathlib.Topology.Instances.ENNReal.Lemmas`
* `Mathlib.Topology.MetricSpace.UniformConvergence`
-/

/-!
## A. Compactness of uniformly Lipschitz families
-/

public section

open Set
open scoped NNReal

namespace ContinuousMap

variable {X F : Type*} [PseudoMetricSpace X] [MetricSpace F]

/-- **Arzelà–Ascoli for uniformly Lipschitz maps.** The `K`-Lipschitz continuous maps that send
each `x` into a compact set `Q x` form a compact subset of `C(X, F)`. -/
lemma isCompact_setOf_lipschitzWith (K : ℝ≥0) {Q : X → Set F} (hQ : ∀ x, IsCompact (Q x)) :
    IsCompact {g : C(X, F) | LipschitzWith K g ∧ ∀ x, g x ∈ Q x} := by
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_
  · have h : ContinuousMap.toFun '' {g : C(X, F) | LipschitzWith K g ∧ ∀ x, g x ∈ Q x} =
        {f : X → F | LipschitzWith K f ∧ ∀ x, f x ∈ Q x} := by
      ext f
      refine ⟨fun ⟨g, hg, hgf⟩ ↦ hgf ▸ hg, fun hf ↦ ⟨⟨f, hf.1.continuous⟩, hf, rfl⟩⟩
    rw [h]
    refine (isCompact_univ_pi hQ).of_isClosed_subset ?_ fun f hf x _ ↦ hf.2 x
    have hset : {f : X → F | LipschitzWith K f ∧ ∀ x, f x ∈ Q x} =
        {f | LipschitzWith K f} ∩ ⋂ x, (fun f : X → F ↦ f x) ⁻¹' Q x := by
      ext f
      simp
    rw [hset]
    exact (isClosed_setOfPred_lipschitzWith K).inter
      (isClosed_iInter fun x ↦ (hQ x).isClosed.preimage (continuous_apply x))
  · exact (LipschitzWith.uniformEquicontinuous _ K fun g ↦ g.2.1).equicontinuous

end ContinuousMap
