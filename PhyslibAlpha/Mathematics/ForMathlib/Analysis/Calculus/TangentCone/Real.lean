/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Positive tangent cones of half-spaces and polyhedra

* `posTangentConeAt_setOf_le`: the positive tangent cone of a closed half-space `{ℓ ≤ ℓ p}` at a
  point `p` of its bounding hyperplane is the half-space `{ℓ ≤ 0}` through `0`;
* `eventuallyEq_setOf_sub_mem_posTangentConeAt`: a polyhedron (a finite union of finite
  intersections of closed half-spaces) is conic at each of its points: near `p` it is `p` plus its
  positive tangent cone at `p`.

## i. Overview

Mathlib computes the positive tangent cone of `univ` (`posTangentConeAt_univ`) but not of a
half-space.

## ii. Key results

* `posTangentConeAt_setOf_le`
* `eventuallyEq_setOf_sub_mem_posTangentConeAt`

## iii. Table of contents

- A. Positive tangent cones of half-spaces and polyhedra

## iv. References

* `Mathlib.Analysis.Calculus.LocalExtr.Basic`
-/

/-!
## A. Positive tangent cones of half-spaces and polyhedra
-/

@[expose] public section

open Set Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The positive tangent cone of a closed half-space at a point of its bounding hyperplane is
the half-space through `0`. -/
lemma posTangentConeAt_setOf_le (ℓ : E →L[ℝ] ℝ) (p : E) :
    posTangentConeAt {y | ℓ y ≤ ℓ p} p = {v | ℓ v ≤ 0} := by
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ mem_posTangentConeAt_of_segment_subset
    ((convex_halfSpace_le ℓ.toLinearMap.isLinear (ℓ p)).segment_subset (le_refl (ℓ p))
      (by simpa using hv))⟩
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨ι, l, hl, c, d, -, hds, hcd⟩
  refine le_of_tendsto ((ℓ.continuous.tendsto v).comp hcd) (hds.mono fun n hn ↦ ?_)
  simpa [NNReal.smul_def] using
    mul_nonpos_of_nonneg_of_nonpos (c n).coe_nonneg (by simpa using hn : ℓ (d n) ≤ 0)

/-- A polyhedron is conic at each point: near `p`, a finite union of finite intersections of
closed half-spaces is `p` plus its positive tangent cone at `p` (only the pieces through `p`, and
in them the half-spaces whose bounding hyperplane passes through `p`, matter). -/
lemma eventuallyEq_setOf_sub_mem_posTangentConeAt {a b : ℕ} (ℓ : Fin a → Fin b → E →L[ℝ] ℝ)
    (c : Fin a → Fin b → ℝ) (p : E) :
    (⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) =ᶠ[𝓝 p]
      {y | y - p ∈ posTangentConeAt (⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) p} := by
  set P := ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j} with hP
  set Q := ⋃ i ∈ {i | ∀ j, ℓ i j p ≤ c i j}, ⋂ j ∈ {j | ℓ i j p = c i j},
    {y | ℓ i j y ≤ ℓ i j p} with hQ
  have hmemQ : ∀ y, y ∈ Q ↔ ∃ i, (∀ j, ℓ i j p ≤ c i j) ∧
      ∀ j, ℓ i j p = c i j → ℓ i j y ≤ ℓ i j p := fun y ↦ by
    simp only [hQ, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
  have hev : ∀ᶠ y in 𝓝 p, ∀ i j, (ℓ i j p < c i j → ℓ i j y < c i j) ∧
      (c i j < ℓ i j p → c i j < ℓ i j y) :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
      (eventually_imp_distrib_left.2 fun h ↦
        (ℓ i j).continuous.continuousAt.eventually_lt continuousAt_const h).and
      (eventually_imp_distrib_left.2 fun h ↦
        continuousAt_const.eventually_lt (ℓ i j).continuous.continuousAt h)
  have hPQ : P =ᶠ[𝓝 p] Q := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hev] with y hy
    rw [hmemQ, hP, mem_iUnion]
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, fun j ↦ le_of_not_gt fun h ↦ absurd (hi j) (not_le.2 ((hy i j).2 h)),
      fun j hj ↦ (hi j).trans_eq hj.symm⟩, fun ⟨i, hi, hj⟩ ↦ ⟨i, fun j ↦
        (hi j).lt_or_eq.elim (fun h ↦ ((hy i j).1 h).le) fun h ↦ (hj j h).trans_eq h⟩⟩
  have hcone : ∀ v, p + v ∈ Q → ∀ s : ℝ, 0 ≤ s → p + s • v ∈ Q := fun v hv s hs ↦ by
    rw [hmemQ] at hv ⊢
    obtain ⟨i, hi, hj⟩ := hv
    exact ⟨i, hi, fun j h ↦ by
      simpa using mul_nonpos_of_nonneg_of_nonpos hs (by simpa using hj j h : ℓ i j v ≤ 0)⟩
  have hQc : IsClosed Q := (Set.toFinite _).isClosed_biUnion fun i _ ↦
    isClosed_biInter fun j _ ↦ isClosed_le (ℓ i j).continuous continuous_const
  have hC : posTangentConeAt Q p = {v | p + v ∈ Q} := by
    ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ mem_posTangentConeAt_of_segment_subset ?_⟩
    · rcases exists_fun_of_mem_tangentConeAt hv with ⟨ι, l, hl, t, d, -, hds, htd⟩
      exact (hQc.preimage (continuous_const.add continuous_id)).mem_of_tendsto htd
        (hds.mono fun n hn ↦ hcone (d n) hn (t n) (t n).coe_nonneg)
    · rw [segment_eq_image']
      rintro _ ⟨θ, hθ, rfl⟩
      simpa using hcone v hv θ hθ.1
  have hPC : posTangentConeAt P p = {v | p + v ∈ Q} :=
    (tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEqSet.2 hPQ)).trans hC
  refine hPQ.trans (Filter.EventuallyEqSet.of_eq (Set.ext fun y ↦ ?_))
  rw [hPC]
  simp
