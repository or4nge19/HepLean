/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# Tangent cones of closed submodules and of convex sets

`Submodule.tangentConeAt_subset`: a closed submodule contains its own tangent cone.

## i. Overview

`smul_mem_tangentConeAt`: the tangent cone is stable under the scalars.
`Convex.add_mem_posTangentConeAt`: the positive tangent cone of a convex set is stable under
addition, so it is a convex cone.

## ii. Key results

* `smul_mem_tangentConeAt`
* `Convex.add_mem_posTangentConeAt`
* `Submodule.tangentConeAt_subset`

## iii. Table of contents

- A. Tangent cones of closed submodules and of convex sets

## iv. References

* `Mathlib.Analysis.Calculus.TangentCone.Basic`
* `Mathlib.Analysis.Convex.Topology`
* `Mathlib.Analysis.Normed.Module.Basic`
-/

/-!
## A. Tangent cones of closed submodules and of convex sets
-/

@[expose] public section

section Cone

variable {R E : Type*} [Monoid R] [AddCommGroup E] [MulAction R E] [TopologicalSpace E]
  [ContinuousConstSMul R E]

/-- The tangent cone is a cone: it is stable under multiplication by every scalar. For the
nonnegative reals it is the positive tangent cone. -/
lemma smul_mem_tangentConeAt {s : Set E} {x y : E} (hy : y ∈ tangentConeAt R s x) (a : R) :
    a • y ∈ tangentConeAt R s x := by
  obtain ⟨ι, l, hl, c, d, hd, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
  exact mem_tangentConeAt_of_seq l (fun n ↦ a * c n) d hd hds
    ((hcd.const_smul a).congr fun n ↦ (mul_smul a (c n) (d n)).symm)

end Cone

section Convex

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The positive tangent cone of a convex set is stable under addition: the convex combinations of
the approximating points stay in the closure of the set. No hypothesis on the point is needed: off
the closure the cone is empty. -/
lemma Convex.add_mem_posTangentConeAt {s : Set E} (hs : Convex ℝ s) {x y z : E}
    (hy : y ∈ posTangentConeAt s x) (hz : z ∈ posTangentConeAt s x) :
    y + z ∈ posTangentConeAt s x := by
  have hx : x ∈ closure s := mem_closure_of_nonempty_tangentConeAt ⟨y, hy⟩
  rw [posTangentConeAt, ← tangentConeAt_closure] at hy hz ⊢
  obtain ⟨α, l, hl, a, d, hd, hds, had⟩ := exists_fun_of_mem_tangentConeAt hy
  obtain ⟨β, l', hl', b, d', hd', hds', hbd'⟩ := exists_fun_of_mem_tangentConeAt hz
  set C : α × β → NNReal := fun p ↦ a p.1 + b p.2 with hC
  set D : α × β → E := fun p ↦ ((C p : ℝ))⁻¹ • ((a p.1 : ℝ) • d p.1 + (b p.2 : ℝ) • d' p.2)
    with hD
  have hcd (p : α × β) : C p • D p = a p.1 • d p.1 + b p.2 • d' p.2 := by
    rcases eq_or_ne (C p) 0 with h0 | h0
    · obtain ⟨ha, hb⟩ := add_eq_zero.1 h0
      rw [h0, zero_smul, ha, hb, zero_smul, zero_smul, add_zero]
    · simp only [hD]
      rw [NNReal.smul_def, smul_inv_smul₀ (NNReal.coe_ne_zero.2 h0), NNReal.smul_def,
        NNReal.smul_def]
  have hbound (p : α × β) : ‖D p‖ ≤ ‖d p.1‖ + ‖d' p.2‖ := by
    have ha : (0 : ℝ) ≤ a p.1 := NNReal.coe_nonneg _
    have hb : (0 : ℝ) ≤ b p.2 := NNReal.coe_nonneg _
    have hCp : (C p : ℝ) = a p.1 + b p.2 := NNReal.coe_add _ _
    rcases eq_or_lt_of_le (NNReal.coe_nonneg (C p)) with h0 | hpos
    · simp only [hD]
      rw [← h0, inv_zero, zero_smul, norm_zero]
      positivity
    · simp only [hD]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos]
      calc ‖(a p.1 : ℝ) • d p.1 + (b p.2 : ℝ) • d' p.2‖
          ≤ (a p.1 : ℝ) * ‖d p.1‖ + (b p.2 : ℝ) * ‖d' p.2‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ (C p : ℝ) * (‖d p.1‖ + ‖d' p.2‖) := by
            rw [hCp]
            nlinarith [norm_nonneg (d p.1), norm_nonneg (d' p.2)]
  refine mem_tangentConeAt_of_seq (l ×ˢ l') C D ?_ ?_ ?_
  · refine squeeze_zero_norm hbound ?_
    simpa using ((hd.comp tendsto_fst).norm).add ((hd'.comp tendsto_snd).norm)
  · filter_upwards [hds.prod_inl l', hds'.prod_inr l] with p hp hp'
    rcases eq_or_ne (C p) 0 with h0 | h0
    · simp only [hD]
      rw [h0, NNReal.coe_zero, inv_zero, zero_smul, add_zero]
      exact hx
    · have hpos : (0 : ℝ) < C p := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)
      have hsum : (a p.1 : ℝ) / C p + (b p.2 : ℝ) / C p = 1 := by
        rw [← add_div, ← NNReal.coe_add, div_self hpos.ne']
      have hmem := hs.closure hp hp' (div_nonneg (NNReal.coe_nonneg _) hpos.le)
        (div_nonneg (NNReal.coe_nonneg _) hpos.le) hsum
      have heq : ((a p.1 : ℝ) / C p) • (x + d p.1) + ((b p.2 : ℝ) / C p) • (x + d' p.2) =
          x + D p := by
        simp only [hD]
        linear_combination (norm := module) hsum • x
      rwa [heq] at hmem
  · exact ((had.comp tendsto_fst).add (hbd'.comp tendsto_snd)).congr fun p ↦ (hcd p).symm

end Convex

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]

/-- A closed submodule contains its own tangent cone. -/
lemma Submodule.tangentConeAt_subset (S : Submodule R E) (hS : IsClosed (S : Set E)) {x : E}
    (hx : x ∈ S) : tangentConeAt R (S : Set E) x ⊆ S := fun y hy ↦ by
  obtain ⟨ι, l, hl, c, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
  exact hS.mem_of_tendsto hcd
    (hds.mono fun m hm ↦ S.smul_mem (c m) (by simpa using S.sub_mem hm hx))
