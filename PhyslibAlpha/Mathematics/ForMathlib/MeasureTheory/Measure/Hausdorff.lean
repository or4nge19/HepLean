/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.HalfSpace

/-!
# Finite ball covers of Hausdorff-null compact sets

A compact set with `μH[s] Z = 0` is covered by finitely many open balls centred in `Z`, of radii
below any `δ > 0`, with `∑ rᵢ ^ s` below any `η > 0`, for every real `s`.

## i. Overview

In a real normed space
of dimension `k + 1`, two distinct hyperplanes meet in an `H^k`-null set, so the skeleton of a
polyhedron is `H^k`-null; and below the dimension, Hausdorff-null sets are null for every additive
Haar measure.

**Implementation notes**

The cover takes a countable cover of small `s`-content
(`MeasureTheory.Measure.hausdorffMeasure_apply`), swells each piece to an open ball at an `ε 2⁻ⁿ`
price, and extracts a finite subcover.
Compactness is needed: `ℚ ∩ [0, 1]` is `H^(1/2)`-null, but open balls of radii at most `1`
covering it cover `[0, 1]` up to finitely many points, so `∑ rᵢ ^ (1/2) ≥ 1/2`.

## ii. Key results

* `IsCompact.exists_finset_ball_sum_rpow_lt_of_hausdorffMeasure_eq_zero`: finite ball covers of
  an `s`-null compact set.
* `MeasureTheory.Measure.hausdorffMeasure_setOf_eq_inter_eq_zero`: two distinct hyperplanes meet
  in an `H^k`-null set.
* `MeasureTheory.Measure.hausdorffMeasure_polyhedron_skeleton_eq_zero`: the points on two
  distinct nonzero hyperplanes of a description `⋃ i, ⋂ j, {ℓ i j ≤ c i j}` form an `H^k`-null set.
* `MeasureTheory.Measure.addHaar_eq_zero_of_hausdorffMeasure_eq_zero`: below the dimension,
  `H^d`-null sets are null for every additive Haar measure.

## iii. Table of contents

- A. Finite ball covers of Hausdorff-null compact sets

## iv. References

* `Mathlib.MeasureTheory.Measure.Haar.Unique`
* `Mathlib.MeasureTheory.Measure.Hausdorff`
* `Mathlib.Topology.MetricSpace.HausdorffDimension`
-/

/-!
## A. Finite ball covers of Hausdorff-null compact sets
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology
open Module

/-- Finite ball covers of an `s`-null compact set: centres in `Z`, radii in `(0, δ)`, and
`∑ rᵢ ^ s < η`. -/
lemma IsCompact.exists_finset_ball_sum_rpow_lt_of_hausdorffMeasure_eq_zero {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {Z : Set X} (hZ : IsCompact Z) {s : ℝ}
    (hZ0 : μH[s] Z = 0) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ c : Finset (X × ℝ), (∀ p ∈ c, p.1 ∈ Z ∧ 0 < p.2 ∧ p.2 < δ) ∧
      Z ⊆ ⋃ p ∈ c, ball p.1 p.2 ∧ ∑ p ∈ c, p.2 ^ s < η := by
  classical
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, -⟩
  · exact ⟨∅, by simp, by simp, by simpa using hη⟩
  have : Nonempty X := ⟨z₀⟩
  obtain ⟨ε', hε'0, hε'⟩ :=
    ENNReal.exists_pos_sum_of_countable' (ENNReal.ofReal_pos.2 (half_pos hη)).ne' ℕ
  have hinf : (⨅ (t : ℕ → Set X) (_ : Z ⊆ ⋃ n, t n)
      (_ : ∀ n, ediam (t n) ≤ ENNReal.ofReal (δ / 2)),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s) ≤ 0 := by
    rw [← hZ0, hausdorffMeasure_apply]
    exact le_iSup₂_of_le (ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.2 (half_pos hδ)) le_rfl
  obtain ⟨t, hZt, htδ, hts⟩ : ∃ t : ℕ → Set X, Z ⊆ ⋃ n, t n ∧
      (∀ n, ediam (t n) ≤ ENNReal.ofReal (δ / 2)) ∧
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s < ENNReal.ofReal (η / 2) := by
    simpa only [iInf_lt_iff, exists_prop] using
      hinf.trans_lt (ENNReal.ofReal_pos.2 (half_pos hη))
  have hD : ∀ n, ediam (t n) ≠ ⊤ := fun n ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htδ n)
  have hDs : ∀ n, (Z ∩ t n).Nonempty → ediam (t n) ^ s < ediam (t n) ^ s + ε' n := fun n hn ↦
    ENNReal.lt_add_right (ne_top_of_lt ((le_iSup_of_le (hn.mono inter_subset_right)
      le_rfl).trans_lt ((le_tsum _ n).trans_lt hts))) (hε'0 n).ne'
  have hr : ∀ n, (Z ∩ t n).Nonempty → ∃ r : ℝ, ediam (t n) < ENNReal.ofReal r ∧ r < δ ∧
      ENNReal.ofReal r ^ s < ediam (t n) ^ s + ε' n := by
    intro n hn
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ := ((((ENNReal.continuous_rpow_const.comp
      ENNReal.continuous_ofReal).continuousAt.eventually_lt continuousAt_const
        (by simpa [ENNReal.ofReal_toReal (hD n)] using hDs n hn)).and (eventually_lt_nhds
          ((ENNReal.toReal_le_of_le_ofReal (half_pos hδ).le (htδ n)).trans_lt
            (half_lt_self hδ)))).filter_mono nhdsWithin_le_nhds |>.and
              self_mem_nhdsWithin).exists (f := 𝓝[>] (ediam (t n)).toReal)
    exact ⟨r, (ENNReal.lt_ofReal_iff_toReal_lt (hD n)).2 h3, h2, h1⟩
  choose! r hrD hrδ hrs using hr
  choose! x hx using fun n (h : (Z ∩ t n).Nonempty) ↦ h
  have hrpos : ∀ n, (Z ∩ t n).Nonempty → 0 < r n := fun n hn ↦
    ENNReal.ofReal_pos.1 (zero_le.trans_lt (hrD n hn))
  obtain ⟨b, hb, hbf, hZb⟩ := hZ.elim_finite_subcover_image (b := {n | (Z ∩ t n).Nonempty})
    (c := fun n ↦ ball (x n) (r n)) (fun _ _ ↦ isOpen_ball) fun z hz ↦ by
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hZt hz)
      exact mem_biUnion (x := n) ⟨z, hz, hn⟩ (edist_lt_ofReal.1
        ((edist_le_ediam_of_mem hn (hx n ⟨z, hz, hn⟩).2).trans_lt (hrD n ⟨z, hz, hn⟩)))
  refine ⟨hbf.toFinset.image fun n ↦ (x n, r n), ?_, fun z hz ↦ ?_, ?_⟩
  · simp only [Finset.mem_image, Finite.mem_toFinset]
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨(hx n (hb hn)).1, hrpos n (hb hn), hrδ n (hb hn)⟩
  · obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.1 (hZb hz)
    exact mem_biUnion (Finset.mem_image_of_mem _ (hbf.mem_toFinset.2 hn)) hzn
  calc ∑ p ∈ hbf.toFinset.image (fun n ↦ (x n, r n)), p.2 ^ s
      ≤ ∑ n ∈ hbf.toFinset, r n ^ s :=
        Finset.sum_image_le_of_nonneg fun p hp ↦ by
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hp
          exact Real.rpow_nonneg (hrpos n (hb (hbf.mem_toFinset.1 hn))).le s
    _ < η := by
      rw [← ENNReal.ofReal_lt_ofReal_iff hη,
        ENNReal.ofReal_sum_of_nonneg (f := fun n ↦ r n ^ s) fun n hn ↦
          Real.rpow_nonneg (hrpos n (hb (hbf.mem_toFinset.1 hn))).le s]
      calc ∑ n ∈ hbf.toFinset, ENNReal.ofReal (r n ^ s)
          = ∑ n ∈ hbf.toFinset, ENNReal.ofReal (r n) ^ s :=
            Finset.sum_congr rfl fun n hn ↦
              (ENNReal.ofReal_rpow_of_pos (hrpos n (hb (hbf.mem_toFinset.1 hn)))).symm
        _ ≤ ∑ n ∈ hbf.toFinset, ((⨆ _ : (t n).Nonempty, ediam (t n) ^ s) + ε' n) :=
            Finset.sum_le_sum fun n hn ↦ (hrs n (hb (hbf.mem_toFinset.1 hn))).le.trans
              (add_le_add (le_iSup_of_le ((hb (hbf.mem_toFinset.1 hn)).mono
                inter_subset_right) le_rfl) le_rfl)
        _ ≤ (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s) + ∑' n, ε' n := by
            rw [Finset.sum_add_distrib]
            exact add_le_add (sum_le_tsum _) (sum_le_tsum _)
        _ < ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := ENNReal.add_lt_add hts hε'
        _ = ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]

/-- Two distinct hyperplanes meet in an `H^k`-null set, `k + 1` the dimension: they are
empty or an affine subspace of dimension `k - 1`. -/
lemma MeasureTheory.Measure.hausdorffMeasure_setOf_eq_inter_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : finrank ℝ E = k + 1) {ℓ ℓ' : E →L[ℝ] ℝ} {c c' : ℝ} (hℓ : ℓ ≠ 0)
    (hℓ' : ℓ' ≠ 0) (hne : {y | ℓ y = c} ≠ {y | ℓ' y = c'}) :
    Measure.hausdorffMeasure (k : ℝ) ({y | ℓ y = c} ∩ {y | ℓ' y = c'}) = 0 := by
  rcases ({y | ℓ y = c} ∩ {y | ℓ' y = c'}).eq_empty_or_nonempty with he | ⟨x₀, h₀, h₀'⟩
  · rw [he, measure_empty]
  have hli := ContinuousLinearMap.linearIndependent_of_setOf_eq_ne h₀ h₀' hℓ hℓ' hne
  set φ := LinearMap.pi ![(ℓ : E →ₗ[ℝ] ℝ), (ℓ' : E →ₗ[ℝ] ℝ)]
  have hker : finrank ℝ (LinearMap.ker φ) + 2 = k + 1 := by
    rw [← hk, ← LinearMap.finrank_range_add_finrank_ker φ,
      LinearMap.range_pi_eq_top_iff_linearIndependent.2 hli, finrank_top, Module.finrank_fin_fun,
      add_comm]
  have hspan : vectorSpan ℝ ({y | ℓ y = c} ∩ {y | ℓ' y = c'}) ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨y, ⟨hy, hy'⟩, z, ⟨hz, hz'⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, φ]
    funext i
    fin_cases i <;> simp_all [mem_ofPred_eq]
  have hconv : Convex ℝ ({y | ℓ y = c} ∩ {y | ℓ' y = c'}) :=
    (convex_hyperplane ℓ.isLinear c).inter (convex_hyperplane ℓ'.isLinear c')
  have hdim : dimH ({y | ℓ y = c} ∩ {y | ℓ' y = c'}) < ((k : ℝ≥0) : ℝ≥0∞) := by
    rw [Real.Convex.dimH_eq_finrank_vectorSpan hconv ⟨x₀, h₀, h₀'⟩]
    exact_mod_cast (Submodule.finrank_mono hspan).trans_lt
      (by omega : finrank ℝ (LinearMap.ker φ) < k)
  simpa using hausdorffMeasure_of_dimH_lt hdim

/-- The skeleton of a polyhedron description is `H^k`-null, `k + 1` the dimension: it lies
in finitely many intersections of two distinct hyperplanes. -/
lemma MeasureTheory.Measure.hausdorffMeasure_polyhedron_skeleton_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : finrank ℝ E = k + 1) {a b : ℕ}
    (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ) :
    Measure.hausdorffMeasure (k : ℝ) {w : E | ∃ i j i' j', ℓ i j ≠ 0 ∧ ℓ i' j' ≠ 0 ∧
      {y | ℓ i j y = c i j} ≠ {y | ℓ i' j' y = c i' j'} ∧ ℓ i j w = c i j ∧
        ℓ i' j' w = c i' j'} = 0 := by
  refine measure_mono_null (t := ⋃ (i : Fin a) (j : Fin b) (i' : Fin a) (j' : Fin b),
    {w | ℓ i j ≠ 0 ∧ ℓ i' j' ≠ 0 ∧ {y | ℓ i j y = c i j} ≠ {y | ℓ i' j' y = c i' j'} ∧
      ℓ i j w = c i j ∧ ℓ i' j' w = c i' j'}) (fun w ⟨i, j, i', j', h⟩ ↦ mem_iUnion.2
        ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i', mem_iUnion.2 ⟨j', h⟩⟩⟩⟩) ?_
  refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun i' ↦
    measure_iUnion_null fun j' ↦ ?_
  by_cases hc : ℓ i j ≠ 0 ∧ ℓ i' j' ≠ 0 ∧ {y | ℓ i j y = c i j} ≠ {y | ℓ i' j' y = c i' j'}
  · exact measure_mono_null (t := {y | ℓ i j y = c i j} ∩ {y | ℓ i' j' y = c i' j'})
      (fun w hw ↦ ⟨hw.2.2.2.1, hw.2.2.2.2⟩)
      (Measure.hausdorffMeasure_setOf_eq_inter_eq_zero hk hc.1 hc.2.1 hc.2.2)
  · exact measure_mono_null (fun w hw ↦ (hc ⟨hw.1, hw.2.1, hw.2.2.1⟩).elim) measure_empty

/-- `H^d`-null sets are Haar-null below the dimension: for `d < finrank ℝ E`, `μH[d] s = 0`
forces `μH[finrank ℝ E] s = 0` (`MeasureTheory.Measure.hausdorffMeasure_zero_or_top`), and
`μH[finrank ℝ E]` is an additive Haar measure, absolutely continuous with respect to every other.
-/
lemma MeasureTheory.Measure.addHaar_eq_zero_of_hausdorffMeasure_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {d : ℝ} (hd : d < finrank ℝ E)
    {s : Set E} (hs : μH[d] s = 0) : μ s = 0 :=
  Measure.absolutelyContinuous_isAddHaarMeasure μ μH[finrank ℝ E]
    ((hausdorffMeasure_zero_or_top hd s).resolve_right (by rw [hs]; exact ENNReal.zero_ne_top))
