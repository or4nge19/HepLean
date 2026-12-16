/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.Analytic.Within
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Weights for extension by reflection

Matching the normal derivatives at a face amounts to solving moment equations.

## i. Overview

A Vandermonde system gives finitely many weights for finite order. For all orders at once,
Seeley’s sequence has summable absolute moments of every order.

## ii. Key results

* `Matrix.exists_sum_mul_pow_eq_of_injective` solves the finite moment equations.
* `Real.exists_summable_hasSum_mul_neg_two_pow_pow` gives the infinite sequence.

## iii. Table of contents

- A. Moment identities for the reflection coefficients

## iv. References

* M. R. Hestenes, *Extension of the range of a differentiable function*, Duke Math. J. 8 (1941),
  183–192.
* R. T. Seeley, *Extension of `C^∞` functions defined in a half space*, Proc. Amer. Math. Soc. 15
  (1964), 625–626.
-/

/-!
## A. Moment identities for the reflection coefficients
-/

@[expose] public section

open Set Set.Notation Filter Topology
open scoped ContDiff

open Matrix in
/-- A Vandermonde system with distinct nodes is solvable: every right-hand side `b` is a family of
power sums `∑ aᵢ cᵢ ^ k`. -/
lemma Matrix.exists_sum_mul_pow_eq_of_injective {K : Type*} [Field K] {n : ℕ} {c : Fin n → K}
    (hc : Function.Injective c) (b : Fin n → K) :
    ∃ a : Fin n → K, ∀ k : Fin n, ∑ i, a i * c i ^ (k : ℕ) = b k :=
  ⟨b ᵥ* (vandermonde c)⁻¹, fun k ↦ by
    simpa [Matrix.vecMul, dotProduct] using congrFun (by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.2 (det_vandermonde_ne_zero_iff.2 hc)), Matrix.vecMul_one] :
      b ᵥ* (vandermonde c)⁻¹ ᵥ* vandermonde c = b) k⟩

section Weights

open Finset Polynomial

/-- Lagrange interpolation of `X ^ m` at `z`: with distinct nodes `v i`, `i ∈ s`, and `m < #s`,
`∑ i ∈ s, (∏ j ∈ s.erase i, (z - v j) / (v i - v j)) * v i ^ m = z ^ m`. -/
lemma Lagrange.sum_prod_sub_div_mul_pow {F ι : Type*} [Field F] [DecidableEq ι]
    {s : Finset ι} {v : ι → F} (hvs : Set.InjOn v s) {m : ℕ} (hm : m < #s) (z : F) :
    ∑ i ∈ s, (∏ j ∈ s.erase i, (z - v j) / (v i - v j)) * v i ^ m = z ^ m := by
  have h := congrArg (eval z) (eq_interpolate (f := X ^ m) hvs (by
    rw [degree_X_pow]; exact_mod_cast hm))
  rw [eval_pow, eval_X] at h
  rw [h, interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [Lagrange.basis, basisDivisor, eval_prod, div_eq_inv_mul, mul_comm]

/-- The Lagrange weights at `1` for the nodes `-2 ^ j`, `j ≤ N`, reproduce every power of degree
at most `N`. -/
lemma sum_prod_div_mul_neg_two_pow_pow {N m : ℕ} (hm : m ≤ N) :
    ∑ k ∈ range (N + 1), (∏ j ∈ (range (N + 1)).erase k, (1 + (2 : ℝ) ^ j) / (2 ^ j - 2 ^ k)) *
      (-(2 : ℝ) ^ k) ^ m = 1 := by
  refine Eq.trans ?_ ((Lagrange.sum_prod_sub_div_mul_pow (s := range (N + 1))
    (v := fun k ↦ -(2 : ℝ) ^ k) (fun i _ j _ h ↦ by simpa using h) (m := m)
    (by simpa using Nat.lt_succ_of_le hm) 1).trans (one_pow m))
  refine sum_congr rfl fun k _ ↦ congrArg (· * _) (prod_congr rfl fun j _ ↦ ?_)
  ring

/-- **Seeley's weights.** There are reals `a k` with `∑ₖ a k (-2 ^ k) ^ m = 1` for every `m`, and
`∑ₖ |a k| (2 ^ k) ^ m < ∞` for every `m`: the limits of the Lagrange weights of
`sum_prod_div_mul_neg_two_pow_pow`, by Tannery's theorem. -/
lemma Real.exists_summable_hasSum_mul_neg_two_pow_pow :
    ∃ a : ℕ → ℝ, (∀ m : ℕ, Summable fun k ↦ |a k| * ((2 : ℝ) ^ k) ^ m) ∧
      ∀ m : ℕ, HasSum (fun k ↦ a k * (-(2 : ℝ) ^ k) ^ m) 1 := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, ∀ k, P k = ∏ j ∈ range k, (1 + (2 : ℝ) ^ j) / (2 ^ j - 2 ^ k) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ → ℝ,
      ∀ N k, Q N k = ∏ j ∈ Ioc k N, (1 + (2 : ℝ) ^ j) / (2 ^ j - 2 ^ k) := ⟨_, fun _ _ ↦ rfl⟩
  have hfac {j k : ℕ} (hkj : k < j) :
      1 ≤ (1 + (2 : ℝ) ^ j) / (2 ^ j - 2 ^ k) ∧
        (1 + (2 : ℝ) ^ j) / (2 ^ j - 2 ^ k) ≤ Real.exp (4 * 2 ^ k * (1 / 2) ^ j) := by
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h2 : 2 * (2 : ℝ) ^ k ≤ 2 ^ j := by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hkj
    have hz : (2 : ℝ) ^ j * ((2 : ℝ) ^ j)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have hz0 : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
    have hxz : 2 * (2 : ℝ) ^ k * ((2 : ℝ) ^ j)⁻¹ ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right h2 hz0.le]
    refine ⟨(one_le_div (by linarith)).2 (by linarith), le_trans ?_ (Real.add_one_le_exp _)⟩
    rw [div_le_iff₀ (by linarith), one_div, inv_pow]
    nlinarith [mul_le_mul_of_nonneg_left hxz (by positivity : (0 : ℝ) ≤ 2 * 2 ^ k)]
  have hQ1 (N k : ℕ) : 1 ≤ Q N k := by
    rw [hQ]
    exact le_of_eq_of_le prod_const_one.symm
      (prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j hj ↦ (hfac (mem_Ioc.1 hj).1).1)
  have hQe (N k : ℕ) : Q N k ≤ Real.exp 4 := by
    rw [hQ]
    refine (prod_le_prod₀ (fun j hj ↦ zero_le_one.trans (hfac (mem_Ioc.1 hj).1).1)
      fun j hj ↦ (hfac (mem_Ioc.1 hj).1).2).trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp, ← mul_sum, ← Ico_add_one_add_one_eq_Ioc]
    calc 4 * 2 ^ k * ∑ i ∈ Ico (k + 1) (N + 1), (1 / 2 : ℝ) ^ i
        ≤ 4 * 2 ^ k * ((1 / 2) ^ (k + 1) / (1 - 1 / 2)) := by
          gcongr
          exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
      _ = 4 * (2 ^ k * (1 / 2) ^ k) := by ring
      _ = 4 := by rw [← mul_pow]; norm_num
  have hQm (k : ℕ) : Monotone fun N ↦ Q N k := by
    refine monotone_nat_of_le_succ fun N ↦ ?_
    rcases le_or_gt k N with h | h
    · rw [hQ, hQ, prod_Ioc_succ_top h, ← hQ]
      exact le_mul_of_one_le_right (zero_le_one.trans (hQ1 N k)) (hfac (Nat.lt_succ_of_le h)).1
    · rw [hQ, hQ, Finset.Ioc_eq_empty (by omega), Finset.Ioc_eq_empty (by omega)]
  have hPs (k : ℕ) : |P (k + 1)| ≤ 2 * (1 / 2) ^ k * |P k| := by
    have hlast : |(1 + (2 : ℝ) ^ k) / (2 ^ k - 2 ^ (k + 1))| ≤ 2 := by
      have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have h2 : (2 : ℝ) ^ k - 2 ^ (k + 1) = -2 ^ k := by ring
      rw [h2, abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity),
        div_le_iff₀ (by positivity)]
      linarith
    have hj (j : ℕ) (hj : j ∈ range k) : |(1 + (2 : ℝ) ^ j) / (2 ^ j - 2 ^ (k + 1))| ≤
        1 / 2 * |(1 + (2 : ℝ) ^ j) / (2 ^ j - 2 ^ k)| := by
      have h1 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ k :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt (mem_range.1 hj))
      have h2 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
      have h3 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      have h4 : (0 : ℝ) < 2 ^ j := by positivity
      rw [abs_div, abs_div, abs_of_pos (by positivity), abs_sub_comm, abs_of_pos (by linarith),
        abs_sub_comm, abs_of_pos (by linarith)]
      calc (1 + (2 : ℝ) ^ j) / (2 ^ (k + 1) - 2 ^ j)
          ≤ (1 + 2 ^ j) / (2 * (2 ^ k - 2 ^ j)) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
        _ = 1 / 2 * ((1 + 2 ^ j) / (2 ^ k - 2 ^ j)) := by field_simp
    rw [hP, hP, prod_range_succ, abs_mul, abs_prod, abs_prod]
    calc (∏ j ∈ range k, |(1 + (2 : ℝ) ^ j) / (2 ^ j - 2 ^ (k + 1))|) *
          |(1 + (2 : ℝ) ^ k) / (2 ^ k - 2 ^ (k + 1))|
        ≤ (∏ j ∈ range k, (1 / 2 * |(1 + (2 : ℝ) ^ j) / (2 ^ j - 2 ^ k)|)) * 2 :=
          mul_le_mul (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hj) hlast (abs_nonneg _)
            (prod_nonneg fun _ _ ↦ by positivity)
      _ = 2 * (1 / 2) ^ k * ∏ j ∈ range k, |(1 + (2 : ℝ) ^ j) / (2 ^ j - 2 ^ k)| := by
          rw [prod_mul_distrib, prod_const, card_range]; ring
  have hsumP (m : ℕ) : Summable fun k ↦ |P k| * ((2 : ℝ) ^ k) ^ m := by
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    filter_upwards [eventually_ge_atTop (m + 2)] with k hk
    rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ |P (k + 1)| * ((2 : ℝ) ^ (k + 1)) ^ m),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ |P k| * ((2 : ℝ) ^ k) ^ m)]
    have h1 : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ (m + 2) := pow_le_pow_of_le_one (by norm_num)
      (by norm_num) hk
    have h2 : (2 : ℝ) * 2 ^ m * (1 / 2) ^ (m + 2) = 1 / 2 := by
      rw [one_div_pow, pow_add]; field_simp
    calc |P (k + 1)| * ((2 : ℝ) ^ (k + 1)) ^ m
        ≤ 2 * (1 / 2) ^ k * |P k| * ((2 : ℝ) ^ (k + 1)) ^ m := by gcongr; exact hPs k
      _ = (2 * 2 ^ m * (1 / 2) ^ k) * (|P k| * ((2 : ℝ) ^ k) ^ m) := by
          rw [pow_succ, mul_pow]; ring
      _ ≤ (2 * 2 ^ m * (1 / 2) ^ (m + 2)) * (|P k| * ((2 : ℝ) ^ k) ^ m) := by gcongr
      _ = 1 / 2 * (|P k| * ((2 : ℝ) ^ k) ^ m) := by rw [h2]
  have hbdd (k : ℕ) : BddAbove (Set.range fun N ↦ Q N k) :=
    ⟨Real.exp 4, by rintro _ ⟨N, rfl⟩; exact hQe N k⟩
  have hsup1 (k : ℕ) : 1 ≤ ⨆ N, Q N k := (hQ1 0 k).trans (le_ciSup (hbdd k) 0)
  have hsupe (k : ℕ) : ⨆ N, Q N k ≤ Real.exp 4 := ciSup_le fun N ↦ hQe N k
  have habs (k m : ℕ) : |(-(2 : ℝ) ^ k) ^ m| = ((2 : ℝ) ^ k) ^ m := by
    rw [abs_pow, abs_neg, abs_of_pos (by positivity)]
  have hsum (m : ℕ) : Summable fun k ↦ Real.exp 4 * (|P k| * ((2 : ℝ) ^ k) ^ m) :=
    (hsumP m).mul_left _
  refine ⟨fun k ↦ P k * ⨆ N, Q N k, fun m ↦ ?_, fun m ↦ ?_⟩
  · refine (hsum m).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le one_pos (hsup1 k) : (0 : ℝ) < ⨆ N, Q N k)]
    calc |P k| * (⨆ N, Q N k) * ((2 : ℝ) ^ k) ^ m
        ≤ |P k| * Real.exp 4 * ((2 : ℝ) ^ k) ^ m := by gcongr; exact hsupe k
      _ = Real.exp 4 * (|P k| * ((2 : ℝ) ^ k) ^ m) := by ring
  have hw (N k : ℕ) (hk : k ≤ N) :
      ∏ j ∈ (range (N + 1)).erase k, (1 + (2 : ℝ) ^ j) / (2 ^ j - 2 ^ k) = P k * Q N k := by
    have hs : (range (N + 1)).erase k = range k ∪ Ioc k N := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
      omega
    rw [hs, prod_union (Finset.disjoint_left.2 fun j hj hj' ↦ by
      simp only [Finset.mem_range, Finset.mem_Ioc] at hj hj'; omega), hP, hQ]
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℝ,
      ∀ N k, F N k = if k ≤ N then P k * Q N k * (-(2 : ℝ) ^ k) ^ m else 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hF1 : ∀ᶠ N in atTop, ∑' k, F N k = 1 := by
    filter_upwards [eventually_ge_atTop m] with N hN
    rw [tsum_eq_sum (s := range (N + 1)) fun k hk ↦ by
      rw [hF, ite_eq_right (by simpa [Nat.lt_succ_iff] using hk)],
      ← sum_prod_div_mul_neg_two_pow_pow hN]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [hF, ite_eq_left hk', hw N k hk']
  have hT := tendsto_tsum_of_dominated_convergence (f := F)
    (g := fun k ↦ P k * (⨆ N, Q N k) * (-(2 : ℝ) ^ k) ^ m) (hsum m)
    (fun k ↦ (((tendsto_atTop_ciSup (hQm k) (hbdd k)).const_mul (P k)).mul_const _).congr'
      (eventually_atTop.2 ⟨k, fun N hN ↦ by simp only [hF, ite_eq_left hN]⟩))
    (Eventually.of_forall fun N k ↦ by
      rw [hF]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, habs,
          abs_of_pos (lt_of_lt_of_le one_pos (hQ1 N k) : (0 : ℝ) < Q N k)]
        calc |P k| * Q N k * ((2 : ℝ) ^ k) ^ m ≤ |P k| * Real.exp 4 * ((2 : ℝ) ^ k) ^ m := by
              gcongr; exact hQe N k
          _ = Real.exp 4 * (|P k| * ((2 : ℝ) ^ k) ^ m) := by ring
      · simp only [norm_zero]; positivity)
  have h1 : ∑' k, P k * (⨆ N, Q N k) * (-(2 : ℝ) ^ k) ^ m = 1 :=
    tendsto_nhds_unique hT (tendsto_const_nhds.congr' (hF1.mono fun N h ↦ h.symm))
  refine h1 ▸ (Summable.of_norm_bounded (hsum m) fun k ↦ ?_).hasSum
  rw [Real.norm_eq_abs, abs_mul, abs_mul, habs,
    abs_of_pos (lt_of_lt_of_le one_pos (hsup1 k) : (0 : ℝ) < ⨆ N, Q N k)]
  calc |P k| * (⨆ N, Q N k) * ((2 : ℝ) ^ k) ^ m
      ≤ |P k| * Real.exp 4 * ((2 : ℝ) ^ k) ^ m := by gcongr; exact hsupe k
    _ = Real.exp 4 * (|P k| * ((2 : ℝ) ^ k) ^ m) := by ring

end Weights
