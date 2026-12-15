/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.BumpFunction.Convolution
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Measure.Hausdorff

/-!
# Smooth cutoffs with derivative bounds

Let `μ` be a translation-invariant measure, finite on compacts, on a real normed space of
dimension `d`.

## i. Overview

A compact set `Z` with `μH[d - 1] Z = 0` has `C^∞` cutoffs `χ` with values in
`[0, 1]`, zero near `Z` and one off any given neighbourhood of `Z`, with `Dχ` compactly supported
and `∫ ‖Dχ‖ dμ` arbitrarily small. Such a `χ` is a product of complements of rescaled
`ContDiffBump`s over a finite cover of `Z` by balls with `∑ rᵢ ^ (d - 1)` small
(`IsCompact.exists_finset_ball_sum_rpow_lt_of_hausdorffMeasure_eq_zero`). Separately, every set has
`C^∞` distance cutoffs whose derivative is bounded by the inverse of the transition width.

**Implementation notes**

`Dχ` is compactly supported so that its Bochner integral is not the junk value `0`. No Minkowski
content enters, and the null-set statement assumes no finite dimension, since otherwise
`finrank = 0` and `μH[-1] Z = 0` force `Z = ∅`. Nullity and compactness of `Z` are needed: a
segment in `ℝ²`, and the `μH[1]`-null set `ℚ² ∩ [0, 1]²`, admit no such cutoffs.

## ii. Key results

* `MeasureTheory.exists_contDiff_ball_cutoff`: a cutoff zero on finitely many balls `ball cᵢ rᵢ`
  and one off the doubled balls, with `∫ ‖Dχ‖ ≤ C ∑ rᵢ ^ (d - 1)` for a constant `C`.
* `MeasureTheory.exists_contDiff_cutoff_of_hausdorffMeasure_eq_zero`: cutoffs at a compact
  `μH[d - 1]`-null set with `∫ ‖Dχ‖` arbitrarily small.
* `exists_contDiff_infDist_cutoff`: a cutoff zero within distance `r` of a set and one beyond
  `3 * r`, with `‖Dχ‖ ≤ 1 / r`; the set may be empty, unbounded or not closed.

## iii. Table of contents

- A. Smooth cutoffs with derivative bounds

## iv. References

* `Mathlib.Analysis.Calculus.BumpFunction.Convolution`
* `Mathlib.Analysis.Calculus.ContDiff.Convolution`
* `Mathlib.Analysis.Calculus.FDeriv.Mul`
-/

/-!
## A. Smooth cutoffs with derivative bounds
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure Module
open scoped ENNReal Topology ContDiff Convolution NNReal

/-- Capacity cutoff for finitely many balls: one constant `C` such that every finite family
of balls `ball cᵢ rᵢ` has a smooth `χ ∈ [0, 1]`, zero on the balls, one off the doubled balls,
with `Dχ` compactly supported and `∫ ‖Dχ‖ ≤ C ∑ rᵢ ^ (d - 1)`. -/
lemma MeasureTheory.exists_contDiff_ball_cutoff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddLeftInvariant] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : Finset (E × ℝ), (∀ p ∈ c, 0 < p.2) → ∃ χ : E → ℝ,
      ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ p ∈ c, ∀ x ∈ ball p.1 p.2, χ x = 0) ∧
      (∀ x, (∀ p ∈ c, 2 * p.2 ≤ dist x p.1) → χ x = 1) ∧ HasCompactSupport (fderiv ℝ χ) ∧
      ∫ x, ‖fderiv ℝ χ x‖ ∂μ ≤ C * ∑ p ∈ c, p.2 ^ ((finrank ℝ E : ℝ) - 1) := by
  classical
  let ψ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨∫ x, ‖fderiv ℝ ψ x‖ ∂μ, integral_nonneg fun _ ↦ norm_nonneg _, fun c hc ↦ ?_⟩
  have hφ : ∀ p : E × ℝ, ContDiff ℝ ∞ fun x ↦ ψ (p.2⁻¹ • (x - p.1)) := fun p ↦
    ψ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have hn : ∀ p ∈ c, ∀ x, ‖p.2⁻¹ • (x - p.1)‖ = dist x p.1 / p.2 := fun p hp x ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hc p hp).le), dist_eq_norm, inv_mul_eq_div]
  have hz : ∀ p ∈ c, ∀ x, 2 * p.2 ≤ dist x p.1 → ψ (p.2⁻¹ • (x - p.1)) = 0 := fun p hp x h ↦
    ψ.zero_of_le_dist (by rw [dist_zero_right, hn p hp]; exact (le_div_iff₀ (hc p hp)).2 h)
  have hd : ∀ x, HasFDerivAt (fun x ↦ ∏ p ∈ c, (1 - ψ (p.2⁻¹ • (x - p.1))))
      (∑ p ∈ c, (∏ q ∈ c.erase p, (1 - ψ (q.2⁻¹ • (x - q.1)))) •
        -fderiv ℝ (fun y ↦ ψ (p.2⁻¹ • (y - p.1))) x) x := fun x ↦
    HasFDerivAt.finsetProd fun p _ ↦
      (((hφ p).differentiable (by simp)) x).hasFDerivAt.const_sub 1
  have hfd : ∀ p ∈ c, ∀ x, x ∉ closedBall p.1 (2 * p.2) →
      fderiv ℝ (fun y ↦ ψ (p.2⁻¹ • (y - p.1))) x = 0 := fun p hp x hx ↦
    Function.notMem_support.1 fun h ↦ hx (closure_minimal
      (s := Function.support fun y ↦ ψ (p.2⁻¹ • (y - p.1))) (fun y hy ↦ mem_closedBall.2
        (not_lt.1 fun h' ↦ Function.mem_support.1 hy (hz p hp y h'.le))) isClosed_closedBall
          (support_fderiv_subset ℝ h))
  have hint : ∀ p ∈ c, Integrable (fun x ↦ ‖fderiv ℝ (fun y ↦ ψ (p.2⁻¹ • (y - p.1))) x‖) μ :=
    fun p hp ↦ ((hφ p).continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.fderiv (𝕜 := ℝ) (HasCompactSupport.intro
        (isCompact_closedBall p.1 (2 * p.2)) fun x hx ↦
          hz p hp x (not_le.1 (mt mem_closedBall.2 hx)).le)).norm
  have h01 : ∀ y, 1 - ψ y ∈ Icc (0 : ℝ) 1 := fun y ↦ ⟨sub_nonneg.2 ψ.le_one, sub_le_self _ ψ.nonneg⟩
  refine ⟨fun x ↦ ∏ p ∈ c, (1 - ψ (p.2⁻¹ • (x - p.1))),
    contDiff_prod fun p _ ↦ contDiff_const.sub (hφ p),
    fun x ↦ ⟨Finset.prod_nonneg fun p _ ↦ (h01 _).1,
      Finset.prod_le_one₀ (fun p _ ↦ (h01 _).1) fun p _ ↦ (h01 _).2⟩,
    fun p hp x hx ↦ Finset.prod_eq_zero hp ?_,
    fun x h ↦ Finset.prod_eq_one fun p hp ↦ by rw [hz p hp x (h p hp), sub_zero], ?_, ?_⟩
  · rw [ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_), sub_self]
    rw [hn p hp]
    exact (div_le_one (hc p hp)).2 (mem_ball.1 hx).le
  · rw [funext fun x ↦ (hd x).fderiv]
    exact HasCompactSupport.intro (c.isCompact_biUnion fun p _ ↦ isCompact_closedBall p.1 (2 * p.2))
      fun x hx ↦ Finset.sum_eq_zero fun p hp ↦ by
        rw [hfd p hp x fun h ↦ hx (mem_biUnion hp h), neg_zero, smul_zero]
  · calc ∫ x, ‖fderiv ℝ (fun x ↦ ∏ p ∈ c, (1 - ψ (p.2⁻¹ • (x - p.1)))) x‖ ∂μ
        ≤ ∫ x, ∑ p ∈ c, ‖fderiv ℝ (fun y ↦ ψ (p.2⁻¹ • (y - p.1))) x‖ ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_finsetSum _ hint) (Eventually.of_forall fun x ↦ by
              dsimp only
              rw [(hd x).fderiv]
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by
                rw [norm_smul, norm_neg]
                exact mul_le_of_le_one_left (norm_nonneg _) (by
                  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun q _ ↦ (h01 _).1)]
                  exact Finset.prod_le_one₀ (fun q _ ↦ (h01 _).1) fun q _ ↦ (h01 _).2)))
      _ = (∫ x, ‖fderiv ℝ ψ x‖ ∂μ) * ∑ p ∈ c, p.2 ^ ((finrank ℝ E : ℝ) - 1) := by
          rw [integral_finsetSum _ hint, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p hp ↦ by
            rw [integral_norm_fderiv_comp_inv_smul_sub μ ψ p.1 (hc p hp), mul_comm]

/-- Cutoffs at a null compact set: a compact `Z` with `μH[d - 1] Z = 0` has `C^∞` cutoffs
`χ ∈ [0, 1]`, zero near `Z` and one off a given neighbourhood of `Z`, with `Dχ` compactly supported
and `∫ ‖Dχ‖ dμ < ε`. -/
lemma MeasureTheory.exists_contDiff_cutoff_of_hausdorffMeasure_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddLeftInvariant] {Z V : Set E}
    (hZ : IsCompact Z) (hZ0 : Measure.hausdorffMeasure ((finrank ℝ E : ℝ) - 1) Z = 0)
    (hV : V ∈ 𝓝ˢ Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝ˢ Z, χ x = 0) ∧
      (∀ x ∉ V, χ x = 1) ∧ HasCompactSupport (fderiv ℝ χ) ∧ ∫ x, ‖fderiv ℝ χ x‖ ∂μ < ε := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨fun _ ↦ 1, contDiff_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩, by simp, fun _ _ ↦ rfl,
      by simp [HasCompactSupport.zero], by simpa using hε⟩
  have : FiniteDimensional ℝ E := by
    by_contra h
    rw [finrank_of_not_finite h, Nat.cast_zero, zero_sub] at hZ0
    exact (zero_lt_one.trans_le ((one_le_hausdorffMeasure_zero_of_nonempty ⟨z₀, hz₀⟩).trans
      (hausdorffMeasure_mono (by norm_num) Z))).ne' hZ0
  obtain ⟨U, hUo, hZU, hUV⟩ := mem_nhdsSet_iff_exists.1 hV
  obtain ⟨δ, hδ, hδU⟩ := hZ.exists_thickening_subset_open hUo hZU
  obtain ⟨C, hC, hχ⟩ := exists_contDiff_ball_cutoff μ
  obtain ⟨c, hcZ, hZc, hcs⟩ := hZ.exists_finset_ball_sum_rpow_lt_of_hausdorffMeasure_eq_zero hZ0
    (half_pos hδ) (div_pos hε (by linarith : 0 < C + 1))
  obtain ⟨χ, hχs, hχ01, hχ0, hχ1, hχc, hχi⟩ := hχ c fun p hp ↦ (hcZ p hp).2.1
  refine ⟨χ, hχs, hχ01, mem_of_superset ((isOpen_biUnion fun p _ ↦ isOpen_ball).mem_nhdsSet.2 hZc)
    fun x hx ↦ ?_, fun x hx ↦ hχ1 x fun p hp ↦ le_of_not_gt fun h ↦ hx (hUV (hδU
      (mem_thickening_iff.2 ⟨p.1, (hcZ p hp).1, h.trans (by linarith [(hcZ p hp).2.2])⟩))),
    hχc, ?_⟩
  · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    exact hχ0 p hp x hxp
  calc ∫ x, ‖fderiv ℝ χ x‖ ∂μ ≤ C * ∑ p ∈ c, p.2 ^ ((finrank ℝ E : ℝ) - 1) := hχi
    _ ≤ (C + 1) * ∑ p ∈ c, p.2 ^ ((finrank ℝ E : ℝ) - 1) := mul_le_mul_of_nonneg_right
        (by linarith) (Finset.sum_nonneg fun p hp ↦ Real.rpow_nonneg (hcZ p hp).2.1.le _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hcs (by linarith)
    _ = ε := mul_div_cancel₀ _ (by linarith)

open ContinuousLinearMap

/-- A smooth distance cutoff with transition width `2 * r` and derivative norm at most `1 / r`,
obtained by convolving a clipped distance function with a normed bump of radius `r / 2`. -/
lemma exists_contDiff_infDist_cutoff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (s : Set V) {r : ℝ} (hr : 0 < r) :
    ∃ c : V → ℝ, ContDiff ℝ ∞ c ∧ (∀ x, c x ∈ Icc 0 1) ∧
      (∀ x, infDist x s ≤ r → c x = 0) ∧
      (∀ x, 3 * r ≤ infDist x s → c x = 1) ∧
      ∀ x, ‖fderiv ℝ c x‖ ≤ 1 / r := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let K : ℝ≥0 := ⟨1 / r, (one_div_pos.2 hr).le⟩
  let g : V → ℝ := fun x ↦ max 0 (min 1 ((infDist x s - 3 * r / 2) / r))
  let φ : ContDiffBump (0 : V) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hraw : LipschitzWith K (fun x ↦ (infDist x s - 3 * r / 2) / r) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    calc
      dist ((infDist x s - 3 * r / 2) / r) ((infDist y s - 3 * r / 2) / r)
          = dist (infDist x s) (infDist y s) / r := by
        rw [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hr,
          Real.dist_eq]
      _ ≤ dist x y / r := div_le_div_of_nonneg_right (by
        simpa using (lipschitz_infDist_pt s).dist_le_mul x y) hr.le
      _ = (K : ℝ) * dist x y := (one_div_mul_eq_div _ _).symm
  have hg : LipschitzWith K g := (hraw.const_min 1).const_max 0
  have hg01 : ∀ x, g x ∈ Icc 0 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg0 : ∀ x, infDist x s ≤ 3 * r / 2 → g x = 0 := fun x hx ↦
    max_eq_left (le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 hx) hr.le))
  have hg1 : ∀ x, 5 * r / 2 ≤ infDist x s → g x = 1 := fun x hx ↦ by
    dsimp [g]
    rw [min_eq_left ((le_div_iff₀ hr).2 (by linarith)), max_eq_right zero_le_one]
  have hfg : ConvolutionExists (φ.normed Measure.addHaar) g (lsmul ℝ ℝ) Measure.addHaar :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
      φ.integrable_normed.locallyIntegrable hg.continuous
  have hmass : ∫ t, ‖φ.normed Measure.addHaar t‖ ∂Measure.addHaar = 1 := by
    simp_rw [Real.norm_of_nonneg (φ.nonneg_normed _)]
    exact φ.integral_normed
  have hc : LipschitzWith K (φ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] g) := by
    simpa only [opNNNorm_lsmul, hmass, Real.toNNReal_one, one_mul, mul_one] using
      hg.convolution_right (lsmul ℝ ℝ) φ.integrable_normed hfg
  refine ⟨φ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] g,
    φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed
      hg.continuous.locallyIntegrable, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x ↦ norm_fderiv_le_of_lipschitz ℝ hc⟩
  · exact ContDiffBump.normed_convolution_mem (convex_Icc 0 1) isClosed_Icc (hfg x)
      fun y _ ↦ hg01 y
  · rw [φ.normed_convolution_eq_right (fun y hy ↦ ?_), hg0 x (by linarith)]
    rw [hg0 x (by linarith)]
    exact hg0 y (by
      simp only [φ, mem_ball] at hy
      linarith [infDist_le_infDist_add_dist (x := y) (y := x) (s := s)])
  · rw [φ.normed_convolution_eq_right (fun y hy ↦ ?_), hg1 x (by linarith)]
    rw [hg1 x (by linarith)]
    exact hg1 y (by
      simp only [φ, mem_ball'] at hy
      linarith [infDist_le_infDist_add_dist (x := x) (y := y) (s := s)])
