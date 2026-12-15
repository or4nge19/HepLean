/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Tangent cones at Lebesgue density points

Let `μ` be an additive Haar measure on a finite-dimensional real vector space.

## i. Overview

At a Lebesgue
density point of a set `s` every direction is approached inside `s`, so the tangent cone of `s`
there is the whole space. By Besicovitch's density theorem this holds at almost every point of
`s`, for any set `s`.

## ii. Key results

* `MeasureTheory.Measure.tangentConeAt_eq_univ_of_density_one`: the tangent cone of `s` at a point
  of density one is the whole space.
* `MeasureTheory.Measure.ae_tangentConeAt_eq_univ`,
  `MeasureTheory.Measure.measure_setOf_tangentConeAt_ne_univ_inter`: this holds at almost every
  point of `s`, with no measurability asked of `s`.

A function vanishing on `s` therefore has derivative `0` within any superset of `s` at almost
every point of `s` where it is differentiable (`HasFDerivWithinAt.unique_on`).

## iii. Table of contents

- A. Tangent cones at Lebesgue density points

## iv. References

* `Mathlib.Analysis.Calculus.TangentCone.Defs`
* `Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace`
* `Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar`
-/

/-!
## A. Tangent cones at Lebesgue density points
-/

@[expose] public section

open Set Filter Metric
open scoped Topology

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- At a Lebesgue density point `x` of `s`, every direction `v` is approached inside `s` at every
small scale: `x + r • w ∈ s` for some `0 < r < ε` and `w ∈ B(v, ε)`. -/
lemma exists_add_smul_mem_of_density_one {s : Set E} {x : E}
    (h : Tendsto (fun r ↦ μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1))
    (v : E) {ε : ℝ} (hε : 0 < ε) : ∃ r ∈ Ioo (0 : ℝ) ε, ∃ w ∈ ball v ε, x + r • w ∈ s := by
  obtain ⟨r, ⟨y, hys, hy⟩, hr⟩ := ((eventually_nonempty_inter_smul_of_density_one μ s x h
    (ball v ε) measurableSet_ball (measure_ball_pos μ v hε).ne').and (Ioo_mem_nhdsGT hε)).exists
  rw [singleton_add, mem_image] at hy
  obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨w, hw, rfl⟩ := mem_smul_set.1 hb
  exact ⟨r, hr, w, hw, hys⟩

/-- **At a Lebesgue density point the tangent cone is the whole space.** -/
lemma tangentConeAt_eq_univ_of_density_one {s : Set E} {x : E}
    (h : Tendsto (fun r ↦ μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1)) :
    tangentConeAt ℝ s x = univ := by
  refine eq_univ_of_forall fun v ↦ ?_
  choose r hr w hw hws using fun n : ℕ ↦
    exists_add_smul_mem_of_density_one μ h v (Nat.one_div_pos_of_nat (n := n))
  have hw' : Tendsto w atTop (𝓝 v) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hw n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine mem_tangentConeAt_of_seq atTop (fun n ↦ (r n)⁻¹) (fun n ↦ r n • w n) ?_
    (Eventually.of_forall hws) ?_
  · simpa using (squeeze_zero (fun n ↦ (hr n).1.le) (fun n ↦ (hr n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat).smul hw'
  · exact hw'.congr fun n ↦ (inv_smul_smul₀ (hr n).1.ne' (w n)).symm

/-- **The tangent cone of any set is the whole space at almost every one of its points.** -/
lemma ae_tangentConeAt_eq_univ (s : Set E) : ∀ᵐ x ∂μ.restrict s, tangentConeAt ℝ s x = univ :=
  (Besicovitch.ae_tendsto_measure_inter_div μ s).mono fun _ ↦
    tangentConeAt_eq_univ_of_density_one μ

/-- The points of a set at which its tangent cone is not the whole space form a null set. -/
lemma measure_setOf_tangentConeAt_ne_univ_inter (s : Set E) :
    μ ({x | tangentConeAt ℝ s x ≠ univ} ∩ s) = 0 :=
  nonpos_iff_eq_zero.1
    ((le_restrict_apply s _).trans_eq (ae_iff.1 (ae_tangentConeAt_eq_univ μ s)))

end MeasureTheory.Measure
