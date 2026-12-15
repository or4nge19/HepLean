/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.BumpFunction.Whitney
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Taylor

/-!
# Gluing maps `C^m` at a point, for every `m`, into one map `C^∞` at the point

Suppose `x ∈ t ⊆ s` in a finite-dimensional real normed space, with unique derivatives on `t`.

## i. Overview

If for every natural number `m` a map `f` agrees near `x` on `s` with a map `C^m` at `x`, then one
map `C^∞` at `x` suffices. The convex extension theorem applies this to the finite-order
extensions at a point.

**Implementation notes**

Write `g m` for the maps `C^m` at `x`. Uniqueness of derivatives within `t` makes the difference
`g (m + 1) - g m`, which vanishes on `s` near `x`, flat to order `m` at `x`. Cut off at a radius
`t m` small enough, its derivatives of order at most `m` are at most `2⁻ᵐ`. The glued map is
`g 0 + ∑ m, χ m • (g (m + 1) - g m)`; near `x` it is `g M` plus a tail that is `C^M` by
`contDiff_tsum_of_flat`, and on `s` near `x` it is `g 0`. The tail converges in `C^M` because the
partial sums of its derivatives converge uniformly (`hasFDerivAt_of_tendstoUniformly`); at each
point only finitely many terms are nonzero, so `F` need not be complete. Finite dimension provides
bump functions with bounded derivatives.

## ii. Key results

* `contDiff_tsum_of_flat`: a series of maps flat to order `N` at `x`, supported in balls around `x`
  whose radii tend to `0`, with summable bounds on their derivatives of order at most `N`, is
  `C^N`, with no completeness of the target.
* `exists_contDiff_smul_flat`: a map `C^m` near `x` and flat to order `m` at `x`, cut off by a bump
  function of small enough radius, is a `C^m` map with derivatives as small as wanted.
* `UniqueDiffOn.exists_eventuallyEq_contDiffAt_top_of_subset` gives the gluing theorem.
* `hasFTaylorSeriesUpTo_tsum_of_summable` gives the Taylor series term by term. Mathlib's
  `contDiff_tsum` uses completeness to obtain pointwise summability from the bounds. Here
  pointwise summability is explicit, and follows from eventual vanishing in the flat case.

## iii. Table of contents

- A. Gluing maps `C^m` at a point, for every `m`, into one map `C^∞` at the point

## iv. References

* `Mathlib.Analysis.Calculus.UniformLimitsDeriv`
* `Mathlib.Analysis.SpecificLimits.Basic`
-/

/-!
## A. Gluing maps `C^m` at a point, for every `m`, into one map `C^∞` at the point
-/

public section

open Set Filter Topology Metric
open scoped Nat ContDiff

section Series

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A series of `C^N` maps with summable uniform bounds on each derivative through `N` has the
termwise Taylor series if these series converge pointwise. This includes order zero, arbitrary
index sets and incomplete targets. -/
lemma hasFTaylorSeriesUpTo_tsum_of_summable {ι : Type*} {u : ι → E → F} {v : ℕ → ι → ℝ}
    {N : ℕ∞} (hu : ∀ i, ContDiff 𝕜 N (u i)) (hv : ∀ k : ℕ, k ≤ N → Summable (v k))
    (hbound : ∀ (k : ℕ) i z, k ≤ N → ‖iteratedFDeriv 𝕜 k (u i) z‖ ≤ v k i)
    (hsum : ∀ z, ∀ k : ℕ, k ≤ N → Summable fun i ↦ iteratedFDeriv 𝕜 k (u i) z) :
    HasFTaylorSeriesUpTo N (fun z ↦ ∑' i, u i z)
      (fun z k ↦ ∑' i, iteratedFDeriv 𝕜 k (u i) z) := by
  have hunif : ∀ k : ℕ, k ≤ N → TendstoUniformly
      (fun s : Finset ι ↦ fun z ↦ ∑ i ∈ s, iteratedFDeriv 𝕜 k (u i) z)
      (fun z ↦ ∑' i, iteratedFDeriv 𝕜 k (u i) z) atTop := by
    intro k hk
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    filter_upwards [(tendsto_tsum_compl_atTop_zero (v k)).eventually (gt_mem_nhds hε)]
      with s hs z
    rw [dist_eq_norm]
    have htail := s.hasSum_iff_compl.mp (hsum z k hk).hasSum
    exact (htail.norm_le_of_bounded ((hv k hk).subtype (· ∉ s)).hasSum
      fun i ↦ hbound k i z hk).trans_lt hs
  refine ⟨fun z ↦ ?_, fun k hk z ↦ ?_, fun k hk ↦ ?_⟩
  · rw [ContinuousMultilinearMap.curry0_apply,
      ContinuousMultilinearMap.tsum_eval (hsum z 0 (by simp))]
    simp only [iteratedFDeriv_zero_apply]
  · have hk' : (k : ℕ∞) < N := by exact_mod_cast hk
    have hk₁ : ((k + 1 : ℕ) : ℕ∞) ≤ N := by
      simpa only [ENat.natCast_add, ENat.natCast_one] using Order.add_one_le_of_lt hk'
    let e := continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (k + 1) ↦ E) F
    refine hasFDerivAt_of_tendstoUniformly (f := fun s : Finset ι ↦ fun z ↦
        ∑ i ∈ s, iteratedFDeriv 𝕜 k (u i) z)
      (f' := fun s : Finset ι ↦ fun z ↦ e (∑ i ∈ s, iteratedFDeriv 𝕜 (k + 1) (u i) z))
      (e.isometry.uniformContinuous.comp_tendstoUniformly (hunif (k + 1) hk₁))
      (fun s y ↦ ?_) (fun y ↦ (hsum y k hk'.le).hasSum) z
    refine (HasFDerivAt.fun_sum fun i _ ↦
      (hu i).contDiffAt.hasFDerivAt_iteratedFDeriv hk).congr_fderiv ?_
    ext a w
    simp [e]
  · exact (hunif k (by exact_mod_cast hk)).continuous (Frequently.of_forall fun s ↦
      continuous_finsetSum _ fun i _ ↦ (hu i).continuous_iteratedFDeriv hk)

/-- A series of maps flat to order `N` at `x`, supported in balls around `x` whose radii tend to
`0`, with summable bounds on the derivatives of order at most `N`, is `C^N`. No completeness is
needed: at each point only finitely many terms and derivatives are nonzero. -/
lemma contDiff_tsum_of_flat {u : ℕ → E → F} {x : E} {t v : ℕ → ℝ} {N : ℕ}
    (hu : ∀ i, ContDiff 𝕜 N (u i)) (ht : Tendsto t atTop (𝓝 0))
    (hsupp : ∀ i z, t i < ‖z - x‖ → u i z = 0) (hv : Summable v)
    (hbound : ∀ i k z, k ≤ N → ‖iteratedFDeriv 𝕜 k (u i) z‖ ≤ v i)
    (hflat : ∀ i k, k ≤ N → iteratedFDeriv 𝕜 k (u i) x = 0) :
    ContDiff 𝕜 N fun z ↦ ∑' i, u i z := by
  -- At each point, the derivatives of order at most `N` vanish from some index on.
  have hfin : ∀ z, ∃ i₀, ∀ i, i₀ ≤ i → ∀ k ≤ N, iteratedFDeriv 𝕜 k (u i) z = 0 := by
    intro z
    rcases eq_or_ne z x with rfl | hz
    · exact ⟨0, fun i _ k hk ↦ hflat i k hk⟩
    obtain ⟨i₀, hi₀⟩ := eventually_atTop.1
      (ht.eventually (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 hz))))
    refine ⟨i₀, fun i hi k _ ↦ ?_⟩
    have hev : u i =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        ).mem_nhds (hi₀ i hi)] with w hw
      exact hsupp i w hw
    rw [(hev.iteratedFDeriv (𝕜 := 𝕜) k).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply]
  refine (hasFTaylorSeriesUpTo_tsum_of_summable (N := N) (v := fun _ ↦ v) hu
    (fun _ _ ↦ hv) (fun k i z hk ↦ hbound i k z (by exact_mod_cast hk)) ?_).contDiff
  intro z k hk
  obtain ⟨i₀, hi₀⟩ := hfin z
  exact summable_of_ne_finset_zero (s := Finset.range i₀) fun i hi ↦
    hi₀ i (by simpa using hi) k (by exact_mod_cast hk)

end Series


section Cutoff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `C^m` on a ball around `x` and flat to order `m` at `x`, multiplied by a bump function
of small enough radius `t` around `x`, is a `C^m` map flat to order `m` at `x`, with derivatives
of order at most `m` bounded by any given `ε > 0`. -/
lemma exists_contDiff_smul_flat {h : E → F} {x : E} {m : ℕ} {d ε : ℝ} (hd : 0 < d)
    (hh : ContDiffOn ℝ m h (ball x d)) (hx : ∀ k ≤ m, iteratedFDeriv ℝ k h x = 0)
    (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < d ∧ ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z ∈ ball x (t / 2), χ z = 1) ∧
      (∀ z, t < ‖z - x‖ → χ z = 0) ∧ ContDiff ℝ m (fun z ↦ χ z • h z) ∧
      (∀ k ≤ m, ∀ z, ‖iteratedFDeriv ℝ k (fun z ↦ χ z • h z) z‖ ≤ ε) ∧
      ∀ k ≤ m, iteratedFDeriv ℝ k (fun z ↦ χ z • h z) x = 0 := by
  let β : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  have hB : ∀ i : ℕ, ∃ B, ∀ y, ‖iteratedFDeriv ℝ i β y‖ ≤ B := fun i ↦
    (hβ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (β.hasCompactSupport.iteratedFDeriv i)
  choose B hB using hB
  have hB0 : ∀ i, 0 ≤ B i := fun i ↦ (norm_nonneg _).trans (hB i 0)
  set A : ℝ := ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i
    with hA
  have hAk : ∀ k ≤ m, ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i ≤ A := fun k hk ↦
    Finset.single_le_sum (f := fun k ↦ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i)
      (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB0 i))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hA0 : 0 ≤ A := (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB0 i)).trans
    (hAk 0 (Nat.zero_le m))
  set ε' := ε / (A + 1) with hε'
  have hε'0 : 0 < ε' := div_pos hε (by linarith)
  have hε'A : ε' * A ≤ ε := by
    rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hcont : ContinuousAt (iteratedFDeriv ℝ m h) x :=
    ((hh.continuousOn_iteratedFDerivWithin le_rfl isOpen_ball.uniqueDiffOn).congr
      fun y hy ↦ (iteratedFDerivWithin_of_isOpen m isOpen_ball hy).symm).continuousAt
      (ball_mem_nhds x hd)
  obtain ⟨η, hη, hηε⟩ := Metric.continuousAt_iff.1 hcont ε' hε'0
  set t := min (min (η / 2) (d / 2)) 1 with ht
  have ht0 : 0 < t := lt_min (lt_min (half_pos hη) (half_pos hd)) one_pos
  have htd : t < d := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hd))
  have htη : t < η := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη))
  have ht1 : t ≤ 1 := min_le_right _ _
  set χ : E → ℝ := fun z ↦ β (t⁻¹ • z - t⁻¹ • x) with hφ
  have hφs : ContDiff ℝ ∞ χ := hβ.comp ((contDiff_const.smul contDiff_id).sub contDiff_const)
  have hnorm : ∀ z, ‖t⁻¹ • z - t⁻¹ • x‖ = t⁻¹ * ‖z - x‖ := fun z ↦ by
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le]
  have hφ1 : ∀ z ∈ ball x (t / 2), χ z = 1 := fun z hz ↦ by
    refine β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    rw [hnorm]
    rw [mem_ball, dist_eq_norm] at hz
    calc t⁻¹ * ‖z - x‖ ≤ t⁻¹ * (t / 2) := by gcongr
      _ = 1 / 2 := by field_simp
  have hφ0 : ∀ z, t < ‖z - x‖ → χ z = 0 := fun z hz ↦ by
    refine β.zero_of_le_dist ?_
    rw [dist_zero_right, hnorm]
    calc (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ ht0.ne').symm
      _ ≤ t⁻¹ * ‖z - x‖ := by gcongr
  have hdφ : ∀ i z, ‖iteratedFDeriv ℝ i χ z‖ ≤ B i * t⁻¹ ^ i := fun i z ↦
    (norm_iteratedFDeriv_comp_smul_sub_le hβ t⁻¹ (t⁻¹ • x) i z).trans (by
      rw [abs_of_pos (inv_pos.2 ht0)]
      gcongr
      exact hB i _)
  have hzero : ∀ z, t < ‖z - x‖ → (fun z ↦ χ z • h z) =ᶠ[𝓝 z] fun _ ↦ 0 := fun z hz ↦ by
    filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      ).mem_nhds hz] with w hw
    rw [hφ0 w hw, zero_smul]
  have hcd : ContDiff ℝ m (fun z ↦ χ z • h z) := contDiff_iff_contDiffAt.2 fun z ↦ by
    by_cases hz : ‖z - x‖ < d
    · have hzb : z ∈ ball x d := by rwa [mem_ball, dist_eq_norm]
      exact (hφs.contDiffAt.of_le (by exact_mod_cast le_top)).smul
        (hh.contDiffAt (isOpen_ball.mem_nhds hzb))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero z (by linarith))
  have hleib : ∀ k ≤ m, ∀ z ∈ ball x d, ‖iteratedFDeriv ℝ k (fun z ↦ χ z • h z) z‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ z‖ *
        ‖iteratedFDeriv ℝ (k - i) h z‖ := fun k hk z hz ↦ by
    have := norm_iteratedFDerivWithin_smul_le (hφs.contDiffOn.of_le (by exact_mod_cast le_top))
      hh isOpen_ball.uniqueDiffOn hz (n := k) (by exact_mod_cast hk)
    simpa only [iteratedFDerivWithin_of_isOpen _ isOpen_ball hz] using this
  have hflatb : ∀ l ≤ m, ∀ z, ‖z - x‖ ≤ t → ‖iteratedFDeriv ℝ l h z‖ ≤ ε' * ‖z - x‖ ^ (m - l) :=
    fun l hl z hzt ↦ by
    have hzη : z ∈ ball x η := by rw [mem_ball, dist_eq_norm]; linarith
    refine hh.norm_iteratedFDeriv_le_of_flat (convex_ball x d) isOpen_ball (mem_ball_self hd)
      (by rw [mem_ball, dist_eq_norm]; linarith) hx (fun w hw ↦ ?_) hl
    have hwη := (convex_ball x η).segment_subset (mem_ball_self hη) hzη hw
    have := hηε hwη
    rw [hx m le_rfl, dist_zero_right] at this
    exact this.le
  refine ⟨t, ht0, htd, χ, hφs, hφ1, hφ0, hcd, fun k hk z ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases hz : t < ‖z - x‖
    · rw [((hzero z hz).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, iteratedFDeriv_fun_zero,
        Pi.zero_apply, norm_zero]
      exact hε.le
    rw [not_lt] at hz
    have hzb : z ∈ ball x d := by rw [mem_ball, dist_eq_norm]; linarith
    have hterm : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ z‖ *
        ‖iteratedFDeriv ℝ (k - i) h z‖ ≤ (k.choose i : ℝ) * B i * ε' := fun i hi ↦ by
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have h3 : t⁻¹ ^ i * ‖z - x‖ ^ (m - (k - i)) ≤ 1 :=
        calc t⁻¹ ^ i * ‖z - x‖ ^ (m - (k - i)) ≤ t⁻¹ ^ i * t ^ (m - (k - i)) := by gcongr
          _ ≤ t⁻¹ ^ i * t ^ i := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one ht0.le ht1 (by omega)) (by positivity)
          _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow]
      calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ z‖ * ‖iteratedFDeriv ℝ (k - i) h z‖ ≤
            (k.choose i : ℝ) * (B i * t⁻¹ ^ i) * (ε' * ‖z - x‖ ^ (m - (k - i))) := by
            have h1 := hdφ i z
            have h2 := hflatb (k - i) (by omega) z hz
            gcongr
            exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB0 i) (by positivity))
        _ = (k.choose i : ℝ) * B i * ε' * (t⁻¹ ^ i * ‖z - x‖ ^ (m - (k - i))) := by ring
        _ ≤ (k.choose i : ℝ) * B i * ε' * 1 := by
            gcongr
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 i)) hε'0.le
        _ = (k.choose i : ℝ) * B i * ε' := mul_one _
    calc ‖iteratedFDeriv ℝ k (fun z ↦ χ z • h z) z‖ ≤ _ := hleib k hk z hzb
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * ε' := Finset.sum_le_sum hterm
      _ = ε' * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ε' * A := by gcongr; exact hAk k hk
      _ ≤ ε := hε'A
  · refine norm_le_zero_iff.1 ((hleib k hk x (mem_ball_self hd)).trans_eq ?_)
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hx (k - i) (by omega), norm_zero, mul_zero]

/-- **Borel gluing.** To identify the jets at `x` it suffices to have a subset `t` of `s`
containing `x` on which derivatives are unique. In particular one may take `t = s ∩ U` for
a neighbourhood `U` of `x`. Agreement of the glued map is on the original germ in `s`. -/
lemma UniqueDiffOn.exists_eventuallyEq_contDiffAt_top_of_subset {s t : Set E} {f : E → F}
    {x : E} (ht : UniqueDiffOn ℝ t) (hts : t ⊆ s) (hxt : x ∈ t)
    (h : ∀ m : ℕ, ∃ g, f =ᶠ[𝓝[s] x] g ∧ ContDiffAt ℝ m g x) :
    ∃ g, f =ᶠ[𝓝[s] x] g ∧ ContDiffAt ℝ ∞ g x := by
  have hx := hts hxt
  have hr : ∀ m : ℕ, ∃ g : E → F, ∃ δ > 0, ContDiffOn ℝ m g (ball x δ) ∧
      ∀ y ∈ s, dist y x < δ → f y = g y := by
    intro m
    obtain ⟨g, hfg, hg⟩ := h m
    obtain ⟨U, hU, hgU⟩ := hg.contDiffOn le_rfl (by simp)
    obtain ⟨δ₁, hδ₁, hδ₁s⟩ := Metric.mem_nhdsWithin_iff.1 hfg
    obtain ⟨δ₂, hδ₂, hδ₂U⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨g, min δ₁ δ₂, lt_min hδ₁ hδ₂,
      hgU.mono ((ball_subset_ball (min_le_right _ _)).trans hδ₂U),
      fun y hy hyx ↦ hδ₁s ⟨mem_ball.2 (hyx.trans_le (min_le_left _ _)), hy⟩⟩
  choose g δ hδ hgδ hfg using hr
  set d : ℕ → ℝ := fun m ↦ min (min (δ m) (δ (m + 1))) ((1 / 2) ^ m) with hd_def
  have hd : ∀ m, 0 < d m := fun m ↦ lt_min (lt_min (hδ m) (hδ (m + 1))) (by positivity)
  have hdm : ∀ m, d m ≤ δ m := fun m ↦ (min_le_left _ _).trans (min_le_left _ _)
  have hdm1 : ∀ m, d m ≤ δ (m + 1) := fun m ↦ (min_le_left _ _).trans (min_le_right _ _)
  set w : ℕ → E → F := fun m z ↦ g (m + 1) z - g m z with hw
  have hwC : ∀ m : ℕ, ContDiffOn ℝ m (w m) (ball x (d m)) := fun m ↦
    (((hgδ (m + 1)).of_le (by exact_mod_cast Nat.le_succ m)).mono
      (ball_subset_ball (hdm1 m))).sub ((hgδ m).mono (ball_subset_ball (hdm m)))
  have hw0 : ∀ m, ∀ y ∈ s, dist y x < d m → w m y = 0 := fun m y hy hyd ↦ by
    simp only [hw]
    rw [← hfg (m + 1) y hy (hyd.trans_le (hdm1 m)), ← hfg m y hy (hyd.trans_le (hdm m)),
      sub_self]
  have hwflat : ∀ m, ∀ k ≤ m, iteratedFDeriv ℝ k (w m) x = 0 := fun m k hk ↦ by
    have hSu : UniqueDiffOn ℝ (t ∩ ball x (d m)) := ht.inter isOpen_ball
    have hxS : x ∈ t ∩ ball x (d m) := ⟨hxt, mem_ball_self (hd m)⟩
    have hca : ContDiffAt ℝ k (w m) x :=
      ((hwC m).contDiffAt (ball_mem_nhds x (hd m))).of_le (by exact_mod_cast hk)
    have hEq : EqOn (w m) (fun _ ↦ (0 : F)) (t ∩ ball x (d m)) := fun y hy ↦
      hw0 m y (hts hy.1) hy.2
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hSu hca hxS, iteratedFDerivWithin_congr hEq hxS,
      iteratedFDerivWithin_fun_zero, Pi.zero_apply]
  choose t ht0 htd χ _hχs hφ1 hφ0 hu hub hux using fun m ↦
    exists_contDiff_smul_flat (hd m) (hwC m) (hwflat m) (by positivity : (0 : ℝ) < (1 / 2) ^ m)
  set u : ℕ → E → F := fun m z ↦ χ m z • w m z with hu_def
  have ht : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ (ht0 m).le) (fun m ↦ (htd m).le.trans (min_le_right _ _))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hsupp : ∀ m z, t m < ‖z - x‖ → u m z = 0 := fun m z hz ↦ by
    simp only [hu_def, hφ0 m z hz, zero_smul]
  have hux0 : ∀ m, u m x = 0 := fun m ↦ by
    simp only [hu_def, hw0 m x hx (by rw [dist_self]; exact hd m), smul_zero]
  have hsumm : ∀ z, Summable fun m ↦ u m z := fun z ↦ by
    rcases eq_or_ne z x with rfl | hz
    · simp only [hux0, summable_zero]
    obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (norm_pos_iff.2
      (sub_ne_zero.2 hz))))
    exact summable_of_ne_finset_zero (s := Finset.range i₀) fun i hi ↦
      hsupp i z (hi₀ i (by simpa using hi))
  refine ⟨fun z ↦ g 0 z + ∑' m, u m z, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hδ 0))]
      with y hys hyb
    have hy0 : ∀ m, u m y = 0 := fun m ↦ by
      by_cases hyd : dist y x < d m
      · simp only [hu_def, hw0 m y hys hyd, smul_zero]
      · exact hsupp m y (by rw [← dist_eq_norm]; linarith [htd m])
    simp only [hy0, tsum_zero, add_zero]
    exact hfg 0 y hys hyb
  · rw [contDiffAt_infty]
    intro M
    have hT : ContDiff ℝ M fun z ↦ ∑' i, u (i + M) z :=
      contDiff_tsum_of_flat (t := fun i ↦ t (i + M)) (v := fun i ↦ (1 / 2) ^ (i + M))
        (fun i ↦ (hu (i + M)).of_le (by exact_mod_cast Nat.le_add_left M i))
        (ht.comp (tendsto_add_atTop_nat M)) (fun i z hz ↦ hsupp (i + M) z hz)
        (summable_geometric_two.comp_injective (add_left_injective M))
        (fun i k z hk ↦ hub (i + M) k (by omega) z) (fun i k hk ↦ hux (i + M) k (by omega))
    have hev : ∀ᶠ z in 𝓝 x, ∀ i ∈ Finset.range M, χ i z = 1 :=
      (eventually_all_finset _).2 fun i _ ↦
        Filter.mem_of_superset (ball_mem_nhds x (half_pos (ht0 i))) (hφ1 i)
    refine (((hgδ M).contDiffAt (ball_mem_nhds x (hδ M))).add hT.contDiffAt).congr_of_eventuallyEq
      ?_
    filter_upwards [hev] with z hz
    have hsM : ∑ i ∈ Finset.range M, u i z = g M z - g 0 z := by
      rw [← Finset.sum_range_sub (fun i ↦ g i z)]
      exact Finset.sum_congr rfl fun i hi ↦ by simp only [hu_def, hw, hz i hi, one_smul]
    rw [← (hsumm z).sum_add_tsum_nat_add M, hsM]
    abel

/-- **Borel gluing.** On a set of unique differentiability, if `f` agrees near `x` on `s` with a
map `C^m` at `x` for every `m`, it agrees near `x` on `s` with a single map `C^∞` at `x`. -/
lemma UniqueDiffOn.exists_eventuallyEq_contDiffAt_top {s : Set E} {f : E → F} {x : E}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (h : ∀ m : ℕ, ∃ g, f =ᶠ[𝓝[s] x] g ∧ ContDiffAt ℝ m g x) :
    ∃ g, f =ᶠ[𝓝[s] x] g ∧ ContDiffAt ℝ ∞ g x :=
  hs.exists_eventuallyEq_contDiffAt_top_of_subset Subset.rfl hx h

end Cutoff
