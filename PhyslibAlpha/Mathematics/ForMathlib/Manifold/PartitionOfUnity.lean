/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Smooth bumps on segments

## i. Overview

A smooth bump function equal to one on `[u, v]` and supported in an open convex `J ⊆ ℝ` turns
the identity of `[u, v]` into a global smooth path with values in `J`
(`TopologicalSpace.Opens.exists_contDiff_eqOn_Icc`).

## ii. Key results

* `exists_contDiff_eqOn_Icc`

## iii. Table of contents

- A. Smooth bumps on segments

## iv. References

* `Mathlib.Geometry.Manifold.PartitionOfUnity`
* `Mathlib.Geometry.Manifold.Algebra.Structures`
-/

/-!
## A. Smooth bumps on segments
-/

public section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace TopologicalSpace.Opens

/-- On an open convex time axis, the identity on a nondegenerate compact segment extends
to a global smooth path with values in the axis and unit velocity on the closed segment. -/
lemma exists_contDiff_eqOn_Icc {J : Opens ℝ} (hJ : Convex ℝ (J : Set ℝ))
    {u v : J} (huv : (u : ℝ) < v) :
    ∃ b : ℝ → J, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ) ∞ b ∧
      EqOn (fun t ↦ (b t : ℝ)) id (Icc (u : ℝ) v) ∧
      ∀ t ∈ Icc (u : ℝ) v, HasDerivAt (fun t ↦ (b t : ℝ)) 1 t := by
  obtain ⟨c, hc, hcr, hcs, hc1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    J.isOpen isClosed_Icc (hJ.ordConnected.out u.2 v.2)
  let b (t : ℝ) := c t * t + (1 - c t) * (u : ℝ)
  have hmem (t) : b t ∈ J := by
    by_cases ht : t ∈ J
    · have hct := hcr (Set.mem_range_self t)
      exact hJ ht u.2 hct.1 (sub_nonneg.mpr hct.2) (by ring)
    · have hz : c t = 0 := Function.notMem_support.mp (hcs ▸ ht)
      simp [b, hz, u.2]
  have hb : ContDiff ℝ ∞ b := (hc.mul contDiff_id).add ((contDiff_const.sub hc).mul contDiff_const)
  have heq : EqOn b id (Icc (u : ℝ) v) := fun t ht ↦ by simp [b, (hc1 t).mp ht]
  refine ⟨fun t ↦ ⟨b t, hmem t⟩, (ContMDiff.subtypeVal_comp_iff _ _).mp hb.contMDiff, heq, ?_⟩
  intro t ht
  have h₁ := (hb.differentiable (by simp) t).hasDerivAt
  have h₂ := (hasDerivAt_id t).hasDerivWithinAt.congr_of_mem heq ht
  have hud := uniqueDiffOn_Icc huv t ht
  exact (h₁.hasDerivWithinAt.derivWithin hud).symm.trans (h₂.derivWithin hud) ▸ h₁

end TopologicalSpace.Opens
