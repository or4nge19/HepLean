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
# `C^r` extension across a polyhedral cone

Let `C = {y | ∀ j ∈ s, 0 ≤ ℓ j y}` be a polyhedral cone in a real normed space.

## i. Overview

A map
`C^r` within a relatively open part `C ∩ U`, `r : ℕ∞`, extends to a map `C^r` on an ambient open
neighbourhood of that part. The same extension serves every order and every relatively open
part. The construction applies Seeley reflections one facet at a time.
Below the facet `ℓ = 0` (`ℓ u = 1`) the extension is
`∑ₖ aₖ φ(4 ^ k (-ℓ y)) f(y - (1 + 2 ^ k) ℓ(y) u)`, a locally finite sum over the reflections that
scale `ℓ` by `-2 ^ k`, cut off by `φ`, equal to `1` on `(-∞, 1]` and to `0` on `[2, ∞)`. Seeley's
weights have `∑ₖ aₖ (-2 ^ k) ^ m = 1` and `∑ₖ |aₖ| (2 ^ k) ^ m < ∞` for every `m`: they are the
limits of the Lagrange weights of the finite problems, by Tannery's theorem. They match the Taylor
series of the two sides on the facet. The cutoff scale `4 ^ k` outgrows the reflections `2 ^ k`,
so a kept reflection moves `y` by `O(|ℓ y| ^ (1 / 2))`: the operator is local, which is what lets
one map serve every open set and every order. A cone with empty interior is first projected onto
the subspace cut out by its implicit equalities.

At finite order, the Hestenes construction uses finitely many reflections and requires only
forward stability of the side constraint. For the infinite sum, the proof uses uniqueness of
derivatives within that constraint on a strip below the facet.

Pointwise, a map is `C^r` within `C` at `x` iff it agrees near `x` on `insert x C` with a map
`C^r` at `x`, as an analytic map within any set agrees with an analytic map at the point
(`analyticWithinAt_iff_exists_analyticAt`). At `r = ∞` the neighbourhoods on which `f` is `C^m`
may shrink with `m`; the one extension serves them all. The ranges of
`modelWithCornersEuclideanHalfSpace`, `modelWithCornersEuclideanQuadrant` and of products of such
models are polyhedral cones.

**Implementation notes**

Neither completeness nor finite dimension is assumed: the sums over reflections are finite away
from the facet, and at the facet only their real coefficients are summed. Across a cone with
nonempty interior, an interior point makes derivatives within the cone unique. A cone with empty
interior lies in the closed subspace of its implicit equalities, which has finite codimension and
so a continuous projection `π` onto it in any normed space; `π ⁻¹' C` has nonempty interior.
The relative openness hypothesis cannot simply be omitted. For the empty family of constraints,
take `U = {y ≤ 0} ∪ {x⁴ ≤ y}` in the plane. The map `x³ • 1_{y > 0}` is `C¹` within this closed set
and agrees near the origin with no map `C¹` there
(`Counterexample.ContDiffExtension.not_exists_contDiffAt` in `tests/Counterexamples`). The decay
`∑ₖ |aₖ| (2 ^ k) ^ m < ∞` is what bounds the cutoff terms by `O(ℓ(y) ²)` at the facet.
In finite dimension, Whitney's `Convex.contDiffWithinAt_iff_exists_contDiffAt` covers every closed
convex set, these cones included; the polyhedral statements here hold in every real normed space.

## ii. Key results

* `exists_linearMap_extension_of_nonneg` gives a linear extension with estimates for each
  derivative on a fixed segment in the reflecting direction.
* `exists_forall_contDiffOn_extension_polyhedralCone_of_isOpen_preimage` gives one extension
  across a polyhedral cone for every order and every relatively open part.
* `ContDiffOn.exists_isOpen_contDiffOn_extension`: extension across a polyhedral cone.
* `ContDiffOn.exists_contDiffOn_extension`: its local form.
* `contDiffWithinAt_polyhedralCone_iff_exists_contDiffAt`: its pointwise form.
* `contDiffWithinAt_omega_iff_exists_contDiffAt`: the pointwise form at `ω`, for every set.
* `exists_forall_contDiffOn_extension_of_nonneg`: Seeley extension across one facet.
* `HasFTaylorSeriesUpToOn.exists_contDiffOn_extension_of_nonneg`: Hestenes extension across one
  facet, at finite order.
* `Real.exists_summable_hasSum_mul_neg_two_pow_pow`: Seeley's weights.
* `ContinuousMultilinearMap.hasSum_smul_compContinuousLinearMap_id_add_smulRight`: the weights
  match the Taylor series on the facet.
* `Set.EqOn.iteratedFDerivWithin_eq_iteratedFDeriv`: an extension has, on a set of unique
  differentiability, the derivatives of the map within it.
* `HasFTaylorSeriesUpToOn.union`: Taylor series glue across relatively closed pieces.

The finite reflection argument treats one facet and a fixed finite order. The Seeley sum
works simultaneously at all finite orders and at `∞`, for arbitrary real normed sources and
targets. Iteration handles corners and cones with empty interior. The polyhedral conclusion
gives regularity on open neighbourhoods. The separate half-space theorem
`exists_continuousLinearMap_extension_of_nonneg` in `ContDiff.Seeley` gives a continuous linear
operator into globally smooth functions.

## iii. Table of contents

- A. `C^r` extension across a polyhedral cone

## iv. References

* M. R. Hestenes, *Extension of the range of a differentiable function*, Duke Math. J. 8 (1941),
  183–192.
* R. T. Seeley, *Extension of `C^∞` functions defined in a half space*, Proc. Amer. Math. Soc. 15
  (1964), 625–626.
-/

/-!
## A. `C^r` extension across a polyhedral cone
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

open Finset in
/-- Hestenes–Seeley matching: if `∑ᵢ aᵢ cᵢ ^ k = 1` for `k ≤ m`, the multilinear maps of arity `m`
precomposed with `id + (cᵢ - 1) • (ℓ ⬝ v)` and weighted by `aᵢ` sum to the map itself (for
`ℓ v = 1` these are the oblique reflections scaling `ℓ` by `cᵢ`; the identity does not need it).
The family may be infinite: Seeley's reflections. -/
lemma ContinuousMultilinearMap.hasSum_smul_compContinuousLinearMap_id_add_smulRight
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {m : ℕ}
    (φ : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) (ℓ : E →L[𝕜] 𝕜) (v : E)
    {ι : Type*} {a c : ι → 𝕜} (hac : ∀ k ≤ m, HasSum (fun i ↦ a i * c i ^ k) 1) :
    HasSum (fun i ↦ a i • φ.compContinuousLinearMap
      (fun _ ↦ ContinuousLinearMap.id 𝕜 E + (c i - 1) • ℓ.smulRight v)) φ := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : Finset (Fin m) → ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F,
      ∀ t, X t = φ.compContinuousLinearMap
        (fun k ↦ if k ∈ t then ℓ.smulRight v else ContinuousLinearMap.id 𝕜 E - ℓ.smulRight v) :=
    ⟨_, fun _ ↦ rfl⟩
  have key (c : 𝕜) : φ.compContinuousLinearMap
      (fun _ ↦ ContinuousLinearMap.id 𝕜 E + (c - 1) • ℓ.smulRight v) =
      ∑ t : Finset (Fin m), c ^ t.card • X t := by
    ext h
    calc φ (fun k ↦ h k + (c - 1) • (ℓ (h k) • v))
        = φ ((fun k ↦ c • (ℓ (h k) • v)) + fun k ↦ h k - ℓ (h k) • v) := by
          congr 1
          ext k
          simp only [Pi.add_apply, sub_smul, one_smul]
          abel
      _ = ∑ t : Finset (Fin m), c ^ t.card •
            φ (t.piecewise (fun k ↦ ℓ (h k) • v) fun k ↦ h k - ℓ (h k) • v) := by
          rw [φ.map_add_univ]
          refine sum_congr rfl fun t _ ↦ ?_
          rw [← prod_const, ← φ.map_piecewise_smul]
          congr 1
          ext k
          by_cases hk : k ∈ t <;> simp [hk]
      _ = _ := by
          simp only [sum_apply, smul_apply, hX,
            ContinuousMultilinearMap.compContinuousLinearMap_apply]
          refine sum_congr rfl fun t _ ↦ congrArg _ (congrArg φ (funext fun k ↦ ?_))
          by_cases hk : k ∈ t <;> simp [hk]
  have hfun : (fun i ↦ a i • φ.compContinuousLinearMap
      (fun _ ↦ ContinuousLinearMap.id 𝕜 E + (c i - 1) • ℓ.smulRight v)) =
      fun i ↦ ∑ t : Finset (Fin m), (a i * c i ^ t.card) • X t := by
    funext i
    rw [key, smul_sum]
    simp_rw [smul_smul]
  have hval : ∑ t : Finset (Fin m), (1 : 𝕜) • X t = φ :=
    calc ∑ t : Finset (Fin m), (1 : 𝕜) • X t = ∑ t : Finset (Fin m), (1 : 𝕜) ^ t.card • X t := by
          simp
      _ = φ.compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.id 𝕜 E + ((1 : 𝕜) - 1) • ℓ.smulRight v) := (key 1).symm
      _ = φ := by ext h; simp
  rw [hfun, ← hval]
  exact hasSum_sum fun t _ ↦ (hac t.card (by simpa using t.card_le_univ)).smul_const (X t)

/-- Precomposition with a continuous linear map commutes with `curryLeft`. -/
lemma ContinuousMultilinearMap.curryLeft_compContinuousLinearMap {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {m : ℕ}
    (φ : ContinuousMultilinearMap 𝕜 (fun _ : Fin (m + 1) ↦ E) F) (L : E →L[𝕜] E) (h : E) :
    (φ.compContinuousLinearMap fun _ ↦ L).curryLeft h =
      (φ.curryLeft (L h)).compContinuousLinearMap fun _ ↦ L := by
  ext x
  simp only [ContinuousMultilinearMap.curryLeft_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

/-- Gluing Taylor series across relatively closed pieces: a series of `f` on `s` and on `t` is
one on `s ∪ t` when neither piece accumulates at a point of the other outside it. Without that
(`s = {0}`, `t = (0, 1]`, `f = 1` at `0` and `0` on `t`) continuity fails at the seam. -/
lemma HasFTaylorSeriesUpToOn.union {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} {f : E → F} {p : E → FormalMultilinearSeries 𝕜 E F} {s t : Set E}
    (hs : HasFTaylorSeriesUpToOn n f p s) (ht : HasFTaylorSeriesUpToOn n f p t)
    (hst : s ∩ closure t ⊆ t) (hts : t ∩ closure s ⊆ s) :
    HasFTaylorSeriesUpToOn n f p (s ∪ t) where
  zero_eq x hx := hx.elim (hs.zero_eq x) (ht.zero_eq x)
  fderivWithin m hm x hx := by
    by_cases hxs : x ∈ s
    · refine (hs.fderivWithin m hm x hxs).union ?_
      by_cases hxt : x ∈ t
      · exact ht.fderivWithin m hm x hxt
      · exact .of_notMem_closure fun hc ↦ hxt (hst ⟨hxs, hc⟩)
    · exact (HasFDerivWithinAt.of_notMem_closure fun hc ↦ hxs (hts ⟨hx.resolve_left hxs, hc⟩)).union
        (ht.fderivWithin m hm x (hx.resolve_left hxs))
  cont m hm x hx := by
    by_cases hxs : x ∈ s
    · refine (hs.cont m hm x hxs).union ?_
      by_cases hxt : x ∈ t
      · exact ht.cont m hm x hxt
      · exact continuousWithinAt_of_notMem_closure fun hc ↦ hxt (hst ⟨hxs, hc⟩)
    · exact (continuousWithinAt_of_notMem_closure fun hc ↦
        hxs (hts ⟨hx.resolve_left hxs, hc⟩)).union (ht.cont m hm x (hx.resolve_left hxs))

/-- A finite sum of maps with Taylor series has the sum of the series. -/
lemma HasFTaylorSeriesUpToOn.sum {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} {s : Set E} {ι : Type*} {u : Finset ι} {f : ι → E → F}
    {p : ι → E → FormalMultilinearSeries 𝕜 E F}
    (h : ∀ i ∈ u, HasFTaylorSeriesUpToOn n (f i) (p i) s) :
    HasFTaylorSeriesUpToOn n (fun x ↦ ∑ i ∈ u, f i x) (fun x m ↦ ∑ i ∈ u, p i x m) s := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨fun x _ ↦ by simp, fun m _ x _ ↦ ?_, fun m _ ↦ by simpa using continuousOn_const⟩
    simp only [Finset.sum_empty]
    convert hasFDerivWithinAt_const (0 : E [×m]→L[𝕜] F) x s
    ext
    simp
  | insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i u)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Hestenes extension across one facet: a map with a Taylor series up to order `r : ℕ` on
`A ∩ {0 ≤ ℓ} ∩ U`, `U` open, `A` any set stable under `y ↦ y + t • v` (`t ≥ 0`, `0 < ℓ v`), is the
restriction to `{0 ≤ ℓ} ∩ U` of a map `C^r` within `A ∩ W`, `W` an open set containing
`{0 ≤ ℓ} ∩ U`: on `{ℓ < 0}` it is `∑ aᵢ f (y + (cᵢ - 1) ℓ(y) (ℓ v)⁻¹ v)`, `cᵢ = -(i + 1)`, a finite
combination. `exists_forall_contDiffOn_extension_of_nonneg` reaches `r = ∞` with infinitely many
reflections, where derivatives below the facet are unique. -/
lemma HasFTaylorSeriesUpToOn.exists_contDiffOn_extension_of_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    {A U : Set E} {ℓ : E →L[ℝ] ℝ} {v : E} (hv : 0 < ℓ v)
    (hA : ∀ y ∈ A, ∀ t : ℝ, 0 ≤ t → y + t • v ∈ A) (hU : IsOpen U) {f : E → F}
    {p : E → FormalMultilinearSeries ℝ E F}
    (hf : HasFTaylorSeriesUpToOn r f p (A ∩ {y | 0 ≤ ℓ y} ∩ U)) :
    ∃ W, IsOpen W ∧ {y | 0 ≤ ℓ y} ∩ U ⊆ W ∧
      ∃ G : E → F, ContDiffOn ℝ r G (A ∩ W) ∧ EqOn G f {y | 0 ≤ ℓ y} := by
  classical
  obtain ⟨a, ha⟩ := Matrix.exists_sum_mul_pow_eq_of_injective (n := r + 1)
    (c := fun i ↦ -((i : ℕ) + 1 : ℝ)) (fun i j hij ↦ Fin.ext (by simpa using hij)) 1
  obtain ⟨L, hL⟩ : ∃ L : Fin (r + 1) → E →L[ℝ] E, L = fun i : Fin (r + 1) ↦
      .id ℝ E + (-((i : ℕ) + 1 : ℝ) - 1) • ℓ.smulRight ((ℓ v)⁻¹ • v) := ⟨_, rfl⟩
  have hLy (i : Fin (r + 1)) (y : E) :
      L i y = y + ((-((i : ℕ) + 1 : ℝ) - 1) * ℓ y * (ℓ v)⁻¹) • v := by
    simp [hL, smul_smul, mul_assoc]
  have hLℓ (i : Fin (r + 1)) (y : E) : ℓ (L i y) = -((i : ℕ) + 1 : ℝ) * ℓ y := by
    simp [hLy, hv.ne']
    ring
  have hLU (i : Fin (r + 1)) (y : E) (hy : ℓ y = 0) : L i y = y := by
    simp [hLy, hy]
  obtain ⟨V, hV⟩ : ∃ V : Set E, V = U ∩ ⋂ i, L i ⁻¹' U := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : E → FormalMultilinearSeries ℝ E F, P = fun y m ↦ if 0 ≤ ℓ y then p y m
      else ∑ i, (a i • ContinuousLinearMap.id ℝ F).compContinuousMultilinearMap
        ((p (L i y) m).compContinuousLinearMap fun _ ↦ L i) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : E → F, G = fun y ↦ if 0 ≤ ℓ y then f y else ∑ i, a i • f (L i y) :=
    ⟨_, rfl⟩
  have hpos : HasFTaylorSeriesUpToOn r G P (A ∩ V ∩ {y | 0 ≤ ℓ y}) :=
    ((hf.mono fun y (hy : y ∈ A ∩ V ∩ {y | 0 ≤ ℓ y}) ↦
      ⟨⟨hy.1.1, hy.2⟩, (hV ▸ hy.1.2).1⟩).congr_series fun m _ y hy ↦ by
      simp [hP, hy.2.out]).congr fun y hy ↦ by simp [hG, hy.2.out]
  have hneg : HasFTaylorSeriesUpToOn r (fun y ↦ ∑ i, a i • f (L i y)) P
      (A ∩ V ∩ {y | ℓ y ≤ 0}) :=
    (HasFTaylorSeriesUpToOn.sum fun i _ ↦ ((hf.compContinuousLinearMap (L i)).mono
      fun y (hy : y ∈ A ∩ V ∩ {y | ℓ y ≤ 0}) ↦ ⟨⟨hLy i y ▸ hA y hy.1.1 _ (mul_nonneg
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) hy.2.out) (inv_nonneg.2 hv.le)), by
        rw [Set.mem_ofPred_eq, hLℓ]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (by positivity)) hy.2.out⟩,
        mem_iInter.1 (hV ▸ hy.1.2).2 i⟩).continuousLinearMap_comp
      (a i • ContinuousLinearMap.id ℝ F)).congr_series fun m hm y hy ↦ by
      by_cases h0 : 0 ≤ ℓ y
      · simp only [hP, hLU _ y (le_antisymm hy.2 h0)]
        rw [ite_eq_left h0]
        have hmr : m ≤ r := by exact_mod_cast hm
        refine Eq.trans ?_ ((hasSum_fintype _).unique
          ((p y m).hasSum_smul_compContinuousLinearMap_id_add_smulRight ℓ ((ℓ v)⁻¹ • v)
            (c := fun i : Fin (r + 1) ↦ -((i : ℕ) + 1 : ℝ)) fun k hk ↦ by
              convert hasSum_fintype fun i : Fin (r + 1) ↦ a i * (-((i : ℕ) + 1 : ℝ)) ^ k
              simpa using (ha ⟨k, Nat.lt_succ_of_le (hk.trans hmr)⟩).symm))
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ext h
        simp [hL]
      · simp [hP, h0]
  have hVo : IsOpen V :=
    hV ▸ hU.inter (isOpen_iInter_of_finite fun i ↦ hU.preimage (L i).continuous)
  have hglue : ContDiffOn ℝ r G (A ∩ V) :=
    ((hpos.union (hneg.congr fun y hy ↦ by
        by_cases h0 : 0 ≤ ℓ y
        · exact (hpos.zero_eq y ⟨hy.1, h0⟩).symm.trans (hneg.zero_eq y hy)
        · simp [hG, h0])
      (fun y hy ↦ ⟨hy.1.1, closure_minimal inter_subset_right
        (isClosed_le ℓ.continuous continuous_const) hy.2⟩)
      (fun y hy ↦ ⟨hy.1.1, closure_minimal inter_subset_right
        (isClosed_le continuous_const ℓ.continuous) hy.2⟩)).contDiffOn).mono fun y hy ↦
      (le_total 0 (ℓ y)).elim (fun h ↦ Or.inl ⟨hy, h⟩) fun h ↦ Or.inr ⟨hy, h⟩
  refine ⟨V ∪ (U ∩ {y | 0 < ℓ y}), hVo.union (hU.inter (isOpen_lt continuous_const ℓ.continuous)),
    fun y hy ↦ ?_, G, fun y hy ↦ ?_, fun y hy ↦ by simp [hG, hy.out]⟩
  · rcases hy.1.out.eq_or_lt with h | h
    · refine Or.inl (hV ▸ ⟨hy.2, mem_iInter.2 fun i ↦ ?_⟩)
      rw [mem_preimage, hLU i y h.symm]
      exact hy.2
    · exact Or.inr ⟨hy.2, h⟩
  · rcases hy.2 with hyV | hyU
    · exact (contDiffWithinAt_inter (hVo.mem_nhds hyV)).1
        ((hglue y ⟨hy.1, hyV⟩).mono fun z hz ↦ by exact ⟨hz.1.1, hz.2⟩)
    · exact (contDiffWithinAt_inter ((hU.inter (isOpen_lt continuous_const ℓ.continuous)).mem_nhds
        hyU)).1 ((hf.contDiffOn y ⟨⟨hy.1, hyU.2.out.le⟩, hyU.1⟩).mono (fun z hz ↦ by
          exact ⟨⟨hz.1.1, hz.2.2.out.le⟩, hz.2.1⟩) |>.congr (fun z hz ↦ by simp [hG, hz.2.2.out.le])
          (by simp [hG, hyU.2.out.le]))

/-- Leibniz bound for a smooth function of a linear form times a map with a Taylor series. -/
lemma norm_iteratedFDerivWithin_comp_smul_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (g : E →L[ℝ] ℝ) {f : E → F} {q : E → FormalMultilinearSeries ℝ E F}
    {s : Set E} {n : ℕ∞} (hf : HasFTaylorSeriesUpToOn n f q s) (hs : UniqueDiffOn ℝ s) {y : E}
    (hy : y ∈ s) {j : ℕ} (hj : (j : ℕ∞ω) ≤ n) :
    ‖iteratedFDerivWithin ℝ j (fun z ↦ χ (g z) • f z) s y‖ ≤
      ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (‖iteratedFDeriv ℝ i χ (g y)‖ * ‖g‖ ^ i) * ‖q y (j - i)‖ := by
  have hcd : ContDiff ℝ ∞ (χ ∘ g) := hχ.comp g.contDiff
  refine (norm_iteratedFDerivWithin_smul_le (hcd.contDiffOn.of_le (by exact_mod_cast le_top))
    hf.contDiffOn hs hy hj).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hij : ((j - i : ℕ) : ℕ∞ω) ≤ j := by exact_mod_cast Nat.sub_le j i
  gcongr
  · rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hcd.contDiffAt.of_le
      (by exact_mod_cast le_top)) hy, g.iteratedFDeriv_comp_right hχ y (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [← hf.eq_iteratedFDerivWithin_of_uniqueDiffOn (hij.trans hj) hs hy]

/-- If `x = ∑ᵢ (if c i then A i + R i else 0)` and `y = ∑ᵢ B i`, then `‖x - y‖` is at most any sum
dominating `‖A i - B i‖ + ‖R i‖` where `c i` holds and `‖B i‖` where it does not. -/
lemma norm_sub_le_of_hasSum_ite {ι X : Type*} [SeminormedAddCommGroup X] {c : ι → Prop}
    [DecidablePred c] {A R B : ι → X} {g : ι → ℝ} {x y : X} {s : ℝ}
    (hx : HasSum (fun i ↦ if c i then A i + R i else 0) x) (hy : HasSum B y)
    (hg : HasSum g s) (h : ∀ i, (if c i then ‖A i - B i‖ + ‖R i‖ else ‖B i‖) ≤ g i) :
    ‖x - y‖ ≤ s := by
  refine (hx.sub hy).norm_le_of_bounded hg fun i ↦ le_trans ?_ (h i)
  split_ifs
  · rw [add_sub_right_comm]; exact norm_add_le _ _
  · rw [zero_sub, norm_neg]

/-- Seeley's reflections `y ↦ y - (1 + 2 ^ k) ℓ(y) u` have norm at most
`(1 + 2 ‖ℓ‖ ‖u‖) 2 ^ k`. -/
lemma norm_id_add_smul_smulRight_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) (u : E) (k : ℕ) :
    ‖ContinuousLinearMap.id ℝ E + (-(2 : ℝ) ^ k - 1) • ℓ.smulRight u‖ ≤
      (1 + 2 * ‖ℓ‖ * ‖u‖) * 2 ^ k := by
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  have h1 : |ℓ y| ≤ ‖ℓ‖ * ‖y‖ := ℓ.le_opNorm y
  have h2 : |-(2 : ℝ) ^ k - 1| = 2 ^ k + 1 := by rw [abs_of_neg (by linarith)]; ring
  have h3 : (ContinuousLinearMap.id ℝ E + (-(2 : ℝ) ^ k - 1) • ℓ.smulRight u) y =
      y + ((-(2 : ℝ) ^ k - 1) * ℓ y) • u := by simp [smul_smul]
  rw [h3]
  calc ‖y + ((-(2 : ℝ) ^ k - 1) * ℓ y) • u‖
      ≤ ‖y‖ + (2 ^ k + 1) * |ℓ y| * ‖u‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul, h2]
    _ ≤ 2 ^ k * ‖y‖ + (2 ^ k * 2) * (‖ℓ‖ * ‖y‖) * ‖u‖ := by
        gcongr
        · exact le_mul_of_one_le_left (norm_nonneg y) h2k
        · linarith
    _ = (1 + 2 * ‖ℓ‖ * ‖u‖) * 2 ^ k * ‖y‖ := by ring

/-- Locality of Seeley's reflections: near a point `y₀` of the hyperplane `ℓ = 0`, the
reflections `y - (1 + 2 ^ k) ℓ(y) u` of the points `y` below it with `4 ^ k (-ℓ y) ≤ 2` stay
within `η` of `y₀`. -/
lemma eventually_norm_id_add_smul_smulRight_sub_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℝ) (u : E) {y0 : E} (h0 : ℓ y0 = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 y0, ℓ y < 0 → ∀ k : ℕ, ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2 →
      ‖(ContinuousLinearMap.id ℝ E + (-(2 : ℝ) ^ k - 1) • ℓ.smulRight u) y - y0‖ < η := by
  have hc : 0 < η / (2 * (‖u‖ + 1)) := by positivity
  have ht : Tendsto (fun y ↦ 8 * -ℓ y) (𝓝 y0) (𝓝 0) := by
    simpa [h0] using (by fun_prop : Continuous fun y ↦ 8 * -ℓ y).tendsto y0
  filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < (η / (2 * (‖u‖ + 1))) ^ 2)),
    Metric.ball_mem_nhds y0 (half_pos hη)] with y h8 hyb hy k hk
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hs : 0 ≤ -ℓ y := by linarith
  have h1 : (1 + 2 ^ k) * -ℓ y ≤ η / (2 * (‖u‖ + 1)) := by
    have hsq : (2 * 2 ^ k * -ℓ y) ^ 2 ≤ (η / (2 * (‖u‖ + 1))) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hk hs]
    have := (pow_le_pow_iff_left₀ (by positivity) hc.le two_ne_zero).1 hsq
    nlinarith
  have h3 : (ContinuousLinearMap.id ℝ E + (-(2 : ℝ) ^ k - 1) • ℓ.smulRight u) y =
      y + ((-(2 : ℝ) ^ k - 1) * ℓ y) • u := by simp [smul_smul]
  have h2 : ‖(ContinuousLinearMap.id ℝ E + (-(2 : ℝ) ^ k - 1) • ℓ.smulRight u) y - y‖ ≤
      η / 2 := by
    rw [h3, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) hy.le)]
    calc (-(2 : ℝ) ^ k - 1) * ℓ y * ‖u‖ = (1 + 2 ^ k) * -ℓ y * ‖u‖ := by ring
      _ ≤ η / (2 * (‖u‖ + 1)) * (‖u‖ + 1) := mul_le_mul h1 (by linarith) (norm_nonneg u) hc.le
      _ = η / 2 := by field_simp
  calc _ ≤ ‖(ContinuousLinearMap.id ℝ E + (-(2 : ℝ) ^ k - 1) • ℓ.smulRight u) y - y‖ +
        ‖y - y0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < η / 2 + η / 2 := add_lt_add_of_le_of_lt h2 (by rwa [Metric.mem_ball, dist_eq_norm] at hyb)
    _ = η := add_halves η

/-- Continuity at the facet of a Seeley sum: if `Q y = ∑ₖ aₖ (q (Lₖ y)) ∘ Lₖ + Rₖ y` over the
reflections `Lₖ` that the cutoff keeps at `y` (below the hyperplane `ℓ = 0`), with Seeley's
weights `aₖ`, `q` continuous within `S` at `y₀` (`ℓ y₀ = 0`) and cutoff terms `Rₖ y = O(ℓ(y)²)`
with polynomial growth in `2 ^ k`, then `Q` tends to `q y₀` at `y₀`. -/
lemma tendsto_of_hasSum_seeley {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℕ → ℝ}
    (ha : ∀ m : ℕ, Summable fun k ↦ |a k| * ((2 : ℝ) ^ k) ^ m)
    (haS : ∀ m : ℕ, HasSum (fun k ↦ a k * (-(2 : ℝ) ^ k) ^ m) 1) {ℓ : E →L[ℝ] ℝ} {u : E}
    {L : ℕ → E →L[ℝ] E}
    (hL : ∀ k, L k = ContinuousLinearMap.id ℝ E + (-(2 : ℝ) ^ k - 1) • ℓ.smulRight u)
    {j : ℕ} {S V : Set E} {y0 : E} (h0 : ℓ y0 = 0)
    {q Q : E → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F}
    {R : ℕ → E → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F} {K : ℝ}
    (hV : ∀ y ∈ V, ℓ y < 0)
    (hVS : ∀ y ∈ V, ∀ k, ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2 → L k y ∈ S)
    (hQ : ∀ y ∈ V, HasSum (fun k ↦ if ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2 then
      a k • (q (L k y)).compContinuousLinearMap (fun _ ↦ L k) + R k y else 0) (Q y))
    (hR : ∀ᶠ y in 𝓝[V] y0, ∀ k, ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2 →
      ‖R k y‖ ≤ |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 4) * ℓ y ^ 2 * K)
    (hq : ContinuousWithinAt q S y0) : Tendsto Q (𝓝[V] y0) (𝓝 (q y0)) := by
  have h2k (k : ℕ) : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 1 + 2 * ‖ℓ‖ * ‖u‖ := ⟨_, rfl⟩
  have hc0 : 1 ≤ c₀ := by rw [hc₀]; exact le_add_of_nonneg_right (by positivity)
  have hLnj (k : ℕ) : ‖L k‖ ^ j ≤ c₀ ^ j * ((2 : ℝ) ^ k) ^ j := by
    rw [← mul_pow, hL, hc₀]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_id_add_smul_smulRight_le ℓ u k) j
  have hTd (k : ℕ) (ψ φ : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F) :
      ‖a k • ψ.compContinuousLinearMap (fun _ ↦ L k) -
        a k • φ.compContinuousLinearMap (fun _ ↦ L k)‖ ≤ |a k| * (‖ψ - φ‖ * ‖L k‖ ^ j) := by
    have hs : ψ.compContinuousLinearMap (fun _ ↦ L k) - φ.compContinuousLinearMap (fun _ ↦ L k) =
        (ψ - φ).compContinuousLinearMap (fun _ ↦ L k) := by ext; simp
    rw [← smul_sub, hs, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      _ _).trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])) (abs_nonneg _)
  have hm : HasSum (fun k ↦ a k • (q y0).compContinuousLinearMap fun _ ↦ L k) (q y0) := by
    simp only [hL]
    exact (q y0).hasSum_smul_compContinuousLinearMap_id_add_smulRight ℓ u
      (c := fun k ↦ -(2 : ℝ) ^ k) fun i _ ↦ haS i
  obtain ⟨Sa, hSa⟩ : ∃ Sa, HasSum (fun k ↦ |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 4)) Sa :=
    ⟨_, (ha _).hasSum⟩
  have hSa0 : 0 ≤ Sa := hSa.nonneg fun k ↦ by positivity
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = |K| + c₀ ^ j * ‖q y0‖ := ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := by rw [hK']; positivity
  have hdiv (Q' e : ℝ) (hQ' : 0 ≤ Q') (he : 0 ≤ e) : Q' * (e / (Q' + 1)) ≤ e := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε / 4 / (Sa * c₀ ^ j + 1) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  obtain ⟨δ, hδ, hqδ⟩ := Metric.continuousWithinAt_iff.1 hq ε' hε'0
  have hℓ : ∀ᶠ y in 𝓝 y0, ℓ y ^ 2 < ε / 4 / (Sa * K' + 1) := by
    have : Tendsto (fun y ↦ ℓ y ^ 2) (𝓝 y0) (𝓝 0) := by
      simpa [h0] using (by fun_prop : Continuous fun y ↦ ℓ y ^ 2).tendsto y0
    exact this.eventually (gt_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hR, eventually_nhdsWithin_of_eventually_nhds
    (eventually_norm_id_add_smul_smulRight_sub_lt ℓ u h0 hδ),
    eventually_nhdsWithin_of_eventually_nhds hℓ] with y hyV hyR hyL hyℓ
  rw [dist_eq_norm]
  have hy := hV y hyV
  have hpk (k : ℕ) : (if ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2 then
      ‖a k • (q (L k y)).compContinuousLinearMap (fun _ ↦ L k) -
        a k • (q y0).compContinuousLinearMap (fun _ ↦ L k)‖ + ‖R k y‖
      else ‖a k • (q y0).compContinuousLinearMap (fun _ ↦ L k)‖) ≤
      |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 4) * (c₀ ^ j * ε' + ℓ y ^ 2 * K') := by
    have hX : ((2 : ℝ) ^ k) ^ j ≤ ((2 : ℝ) ^ k) ^ (3 * j + 4) :=
      pow_le_pow_right₀ (h2k k) (by omega)
    split_ifs with hk
    · have e1 : ‖q (L k y) - q y0‖ < ε' := by
        have := hqδ (hVS y hyV k hk) (by rw [dist_eq_norm, hL]; exact hyL hy k hk)
        rwa [dist_eq_norm] at this
      have e2 : 0 ≤ |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 4) * ℓ y ^ 2 * (c₀ ^ j * ‖q y0‖) := by
        positivity
      calc _ ≤ |a k| * (ε' * (c₀ ^ j * ((2 : ℝ) ^ k) ^ (3 * j + 4))) +
            |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 4) * ℓ y ^ 2 * |K| := by
            refine add_le_add ((hTd k _ _).trans (mul_le_mul_of_nonneg_left
              (mul_le_mul e1.le ((hLnj k).trans (by gcongr)) (by positivity) hε'0.le)
              (abs_nonneg _))) ((hyR k hk).trans (by gcongr; exact le_abs_self K))
        _ ≤ _ := by rw [hK']; linarith
    · have hin : 1 ≤ ((2 : ℝ) ^ k) ^ 4 * ℓ y ^ 2 := by
        have : (((2 : ℝ) ^ k) ^ 2 * -ℓ y) ^ 2 = ((2 : ℝ) ^ k) ^ 4 * ℓ y ^ 2 := by ring
        nlinarith [not_le.1 hk]
      have e2 : ‖L k‖ ^ j ≤ c₀ ^ j * ((2 : ℝ) ^ k) ^ (3 * j + 4) * ℓ y ^ 2 :=
        calc ‖L k‖ ^ j ≤ c₀ ^ j * ((2 : ℝ) ^ k) ^ j * (((2 : ℝ) ^ k) ^ 4 * ℓ y ^ 2) :=
              (hLnj k).trans (le_mul_of_one_le_right (by positivity) hin)
          _ = c₀ ^ j * ((2 : ℝ) ^ k) ^ (j + 4) * ℓ y ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (h2k k) (by omega)) (by positivity)) (by positivity)
      have e3 : 0 ≤ |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 4) * (c₀ ^ j * ε' + ℓ y ^ 2 * |K|) := by
        positivity
      calc _ ≤ |a k| * (‖q y0‖ * ‖L k‖ ^ j) := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (((q y0).norm_compContinuousLinearMap_le _).trans_eq
              (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])) (abs_nonneg _)
        _ ≤ |a k| * (‖q y0‖ * (c₀ ^ j * ((2 : ℝ) ^ k) ^ (3 * j + 4) * ℓ y ^ 2)) := by gcongr
        _ ≤ _ := by rw [hK']; linarith
  refine lt_of_le_of_lt (norm_sub_le_of_hasSum_ite (hQ y hyV) hm (hSa.mul_right _) hpk) ?_
  have h1 : Sa * c₀ ^ j * ε' ≤ ε / 4 := by rw [hε']; exact hdiv _ _ (by positivity) (by positivity)
  have h2 : Sa * K' * ℓ y ^ 2 ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left hyℓ.le (by positivity)).trans (hdiv _ _ (by positivity)
      (by positivity))
  calc Sa * (c₀ ^ j * ε' + ℓ y ^ 2 * K') = Sa * c₀ ^ j * ε' + Sa * K' * ℓ y ^ 2 := by ring
    _ < ε := by linarith

/-- Differentiability at the facet of a Seeley sum: as `tendsto_of_hasSum_seeley`, with `q`
differentiable within `S` at `y₀` with derivative `D.curryLeft`; then `Q` (equal to `q` at `y₀`)
has derivative `D.curryLeft` within the region below the facet. -/
lemma hasFDerivWithinAt_of_hasSum_seeley {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℕ → ℝ}
    (ha : ∀ m : ℕ, Summable fun k ↦ |a k| * ((2 : ℝ) ^ k) ^ m)
    (haS : ∀ m : ℕ, HasSum (fun k ↦ a k * (-(2 : ℝ) ^ k) ^ m) 1) {ℓ : E →L[ℝ] ℝ} {u : E}
    {L : ℕ → E →L[ℝ] E}
    (hL : ∀ k, L k = ContinuousLinearMap.id ℝ E + (-(2 : ℝ) ^ k - 1) • ℓ.smulRight u)
    {j : ℕ} {S V : Set E} {y0 : E} (h0 : ℓ y0 = 0)
    {q Q : E → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F}
    {D : ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) F}
    {R : ℕ → E → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F} {K : ℝ}
    (hV : ∀ y ∈ V, ℓ y < 0)
    (hVS : ∀ y ∈ V, ∀ k, ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2 → L k y ∈ S)
    (hQ : ∀ y ∈ V, HasSum (fun k ↦ if ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2 then
      a k • (q (L k y)).compContinuousLinearMap (fun _ ↦ L k) + R k y else 0) (Q y))
    (hR : ∀ᶠ y in 𝓝[V] y0, ∀ k, ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2 →
      ‖R k y‖ ≤ |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 4) * ℓ y ^ 2 * K)
    (hQ0 : Q y0 = q y0) (hq : HasFDerivWithinAt q D.curryLeft S y0) :
    HasFDerivWithinAt Q D.curryLeft V y0 := by
  have h2k (k : ℕ) : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 1 + 2 * ‖ℓ‖ * ‖u‖ := ⟨_, rfl⟩
  have hc0 : 1 ≤ c₀ := by rw [hc₀]; exact le_add_of_nonneg_right (by positivity)
  have hLn (k : ℕ) : ‖L k‖ ≤ c₀ * 2 ^ k := by
    rw [hL, hc₀]; exact norm_id_add_smul_smulRight_le ℓ u k
  have hLnj (k : ℕ) : ‖L k‖ ^ j ≤ c₀ ^ j * ((2 : ℝ) ^ k) ^ j := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hLn k) j
  have hL0 (k : ℕ) : L k y0 = y0 := by simp [hL, h0]
  have hTn (k : ℕ) (ψ : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F) :
      ‖a k • ψ.compContinuousLinearMap (fun _ ↦ L k)‖ ≤ |a k| * (‖ψ‖ * ‖L k‖ ^ j) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      _ _).trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])) (abs_nonneg _)
  have hmatch (i : ℕ) (ψ : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) F) :
      HasSum (fun k ↦ a k • ψ.compContinuousLinearMap fun _ ↦ L k) ψ := by
    simp only [hL]
    exact ψ.hasSum_smul_compContinuousLinearMap_id_add_smulRight ℓ u
      (c := fun k ↦ -(2 : ℝ) ^ k) fun i _ ↦ haS i
  have hmD (h : E) : HasSum (fun k ↦ a k • (D.curryLeft (L k h)).compContinuousLinearMap
      fun _ ↦ L k) (D.curryLeft h) := by
    simp only [← ContinuousMultilinearMap.curryLeft_compContinuousLinearMap]
    have h1 := (hmatch (j + 1) D).mapL ((ContinuousLinearMap.apply ℝ _ h).comp
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
        ).toContinuousLinearEquiv.toContinuousLinearMap)
    simp only [map_smul] at h1
    exact h1
  obtain ⟨Sa, hSa⟩ : ∃ Sa, HasSum (fun k ↦ |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 5)) Sa :=
    ⟨_, (ha _).hasSum⟩
  have hSa0 : 0 ≤ Sa := hSa.nonneg fun k ↦ by positivity
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = |K| + c₀ ^ j * (‖q y0‖ + ‖D‖ * c₀) := ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := by rw [hK']; positivity
  have hdiv (Q' e : ℝ) (hQ' : 0 ≤ Q') (he : 0 ≤ e) : Q' * (e / (Q' + 1)) ≤ e := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hq ⊢
  intro ε hε
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε / 2 / (Sa * c₀ ^ (j + 1) + 1) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  obtain ⟨δ, hδ, hqδ⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hq hε'0))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ε / 2 / (Sa * K' * (‖ℓ‖ + 1) + 1) := ⟨_, rfl⟩
  have hc0' : 0 < c := by rw [hc]; positivity
  have hℓ : ∀ᶠ y in 𝓝 y0, |ℓ y| < c := by
    have : Tendsto (fun y ↦ |ℓ y|) (𝓝 y0) (𝓝 0) := by
      simpa [h0] using (by fun_prop : Continuous fun y ↦ |ℓ y|).tendsto y0
    exact this.eventually (gt_mem_nhds hc0')
  filter_upwards [self_mem_nhdsWithin, hR, eventually_nhdsWithin_of_eventually_nhds
    (eventually_norm_id_add_smul_smulRight_sub_lt ℓ u h0 hδ),
    eventually_nhdsWithin_of_eventually_nhds hℓ,
    eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds y0 one_pos)]
    with y hyV hyR hyL hyℓ hy1
  have hy1' : ‖y - y0‖ < 1 := by simpa [dist_eq_norm] using hy1
  have hy := hV y hyV
  rw [hQ0, sub_sub]
  have hLk0 (k : ℕ) : L k y - y0 = L k (y - y0) := by rw [map_sub, hL0 k]
  have hLk (k : ℕ) : ‖L k y - y0‖ ≤ c₀ * 2 ^ k * ‖y - y0‖ := by
    rw [hLk0 k]
    exact ((L k).le_opNorm (y - y0)).trans (mul_le_mul_of_nonneg_right (hLn k) (norm_nonneg _))
  have hΛ : HasSum (fun k ↦ a k • (q y0 + D.curryLeft (L k y - y0)).compContinuousLinearMap
      fun _ ↦ L k) (q y0 + D.curryLeft (y - y0)) := by
    have hfun : (fun k ↦ a k • (q y0 + D.curryLeft (L k y - y0)).compContinuousLinearMap
        fun _ ↦ L k) = fun k ↦ a k • (q y0).compContinuousLinearMap (fun _ ↦ L k) +
          a k • (D.curryLeft (L k (y - y0))).compContinuousLinearMap fun _ ↦ L k := by
      funext k
      rw [hLk0 k, ← smul_add]
      congr 1
    rw [hfun]
    exact (hmatch j _).add (hmD (y - y0))
  have hpk (k : ℕ) : (if ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2 then
      ‖a k • (q (L k y)).compContinuousLinearMap (fun _ ↦ L k) -
        a k • (q y0 + D.curryLeft (L k y - y0)).compContinuousLinearMap (fun _ ↦ L k)‖ +
          ‖R k y‖
      else ‖a k • (q y0 + D.curryLeft (L k y - y0)).compContinuousLinearMap (fun _ ↦ L k)‖) ≤
      |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 5) * (c₀ ^ (j + 1) * ε' * ‖y - y0‖ + ℓ y ^ 2 * K') := by
    split_ifs with hk
    · have hs : (q (L k y)).compContinuousLinearMap (fun _ ↦ L k) -
          (q y0 + D.curryLeft (L k y - y0)).compContinuousLinearMap (fun _ ↦ L k) =
          (q (L k y) - q y0 - D.curryLeft (L k y - y0)).compContinuousLinearMap
            (fun _ ↦ L k) := by ext; simp [sub_sub]
      have hLk' := hyL hy k hk
      rw [← hL] at hLk'
      have e1 : ‖q (L k y) - q y0 - D.curryLeft (L k y - y0)‖ ≤ ε' * (c₀ * 2 ^ k * ‖y - y0‖) :=
        (hqδ (by rw [dist_eq_norm]; exact hLk') (hVS y hyV k hk)).trans
          (mul_le_mul_of_nonneg_left (hLk k) hε'0.le)
      have e2 : 0 ≤ |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 5) * ℓ y ^ 2 *
          (c₀ ^ j * (‖q y0‖ + ‖D‖ * c₀)) := by positivity
      have e3 : (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ j ≤ ((2 : ℝ) ^ k) ^ (3 * j + 5) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ (h2k k) (by omega)
      have e4 : ((2 : ℝ) ^ k) ^ (3 * j + 4) ≤ ((2 : ℝ) ^ k) ^ (3 * j + 5) :=
        pow_le_pow_right₀ (h2k k) (by omega)
      rw [← smul_sub, hs, norm_smul, Real.norm_eq_abs]
      calc |a k| * ‖(q (L k y) - q y0 - D.curryLeft (L k y - y0)).compContinuousLinearMap
            (fun _ ↦ L k)‖ + ‖R k y‖
          ≤ |a k| * (ε' * (c₀ * 2 ^ k * ‖y - y0‖) * (c₀ ^ j * ((2 : ℝ) ^ k) ^ j)) +
            |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 4) * ℓ y ^ 2 * |K| := by
            refine add_le_add (mul_le_mul_of_nonneg_left
              (((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq (by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])).trans
                (mul_le_mul e1 (hLnj k) (by positivity) (by positivity))) (abs_nonneg _))
              ((hyR k hk).trans (by gcongr; exact le_abs_self K))
        _ = |a k| * (c₀ ^ (j + 1) * ε' * ‖y - y0‖) * ((2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ j) +
            ((2 : ℝ) ^ k) ^ (3 * j + 4) * (|a k| * ℓ y ^ 2 * |K|) := by ring
        _ ≤ |a k| * (c₀ ^ (j + 1) * ε' * ‖y - y0‖) * ((2 : ℝ) ^ k) ^ (3 * j + 5) +
            ((2 : ℝ) ^ k) ^ (3 * j + 5) * (|a k| * ℓ y ^ 2 * |K|) := by gcongr
        _ ≤ _ := by rw [hK']; linarith
    · have hin : 1 ≤ ((2 : ℝ) ^ k) ^ 4 * ℓ y ^ 2 := by
        have : (((2 : ℝ) ^ k) ^ 2 * -ℓ y) ^ 2 = ((2 : ℝ) ^ k) ^ 4 * ℓ y ^ 2 := by ring
        nlinarith [not_le.1 hk]
      have e1 : ‖q y0 + D.curryLeft (L k y - y0)‖ ≤ (‖q y0‖ + ‖D‖ * c₀) * 2 ^ k := by
        refine (norm_add_le _ _).trans ?_
        have h4 : ‖D.curryLeft (L k y - y0)‖ ≤ ‖D‖ * (c₀ * 2 ^ k * ‖y - y0‖) :=
          (D.curryLeft.le_opNorm _).trans (by
            rw [ContinuousMultilinearMap.curryLeft_norm]
            exact mul_le_mul_of_nonneg_left (hLk k) (norm_nonneg _))
        have h5 : ‖D‖ * (c₀ * 2 ^ k * ‖y - y0‖) ≤ ‖D‖ * c₀ * 2 ^ k := by
          have : 0 ≤ ‖D‖ * (c₀ * 2 ^ k) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hy1'.le this]
        nlinarith [norm_nonneg (q y0), h2k k]
      have e2 : ‖L k‖ ^ j ≤ c₀ ^ j * ((2 : ℝ) ^ k) ^ j * (((2 : ℝ) ^ k) ^ 4 * ℓ y ^ 2) :=
        (hLnj k).trans (le_mul_of_one_le_right (by positivity) hin)
      have e3 : (2 : ℝ) ^ k * (((2 : ℝ) ^ k) ^ j * ((2 : ℝ) ^ k) ^ 4) ≤
          ((2 : ℝ) ^ k) ^ (3 * j + 5) := by
        rw [← pow_add, ← pow_succ']; exact pow_le_pow_right₀ (h2k k) (by omega)
      have e4 : 0 ≤ |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 5) *
          (c₀ ^ (j + 1) * ε' * ‖y - y0‖ + ℓ y ^ 2 * |K|) := by positivity
      calc _ ≤ |a k| * (‖q y0 + D.curryLeft (L k y - y0)‖ * ‖L k‖ ^ j) := hTn k _
        _ ≤ |a k| * (((‖q y0‖ + ‖D‖ * c₀) * 2 ^ k) *
            (c₀ ^ j * ((2 : ℝ) ^ k) ^ j * (((2 : ℝ) ^ k) ^ 4 * ℓ y ^ 2))) := by gcongr
        _ = |a k| * ℓ y ^ 2 * (c₀ ^ j * (‖q y0‖ + ‖D‖ * c₀)) *
            ((2 : ℝ) ^ k * (((2 : ℝ) ^ k) ^ j * ((2 : ℝ) ^ k) ^ 4)) := by ring
        _ ≤ |a k| * ℓ y ^ 2 * (c₀ ^ j * (‖q y0‖ + ‖D‖ * c₀)) *
            ((2 : ℝ) ^ k) ^ (3 * j + 5) := by gcongr
        _ ≤ _ := by rw [hK']; linarith
  refine (norm_sub_le_of_hasSum_ite (hQ y hyV) hΛ (hSa.mul_right _) hpk).trans ?_
  have h1 : Sa * c₀ ^ (j + 1) * ε' ≤ ε / 2 := by
    rw [hε']; exact hdiv _ _ (by positivity) (by positivity)
  have hℓ2 : ℓ y ^ 2 ≤ c * (‖ℓ‖ + 1) * ‖y - y0‖ := by
    have h3 : |ℓ y| ≤ ‖ℓ‖ * ‖y - y0‖ := by
      have := ℓ.le_opNorm (y - y0)
      rwa [map_sub, h0, sub_zero, Real.norm_eq_abs] at this
    calc ℓ y ^ 2 = |ℓ y| * |ℓ y| := by rw [← sq_abs, sq]
      _ ≤ c * ((‖ℓ‖ + 1) * ‖y - y0‖) := mul_le_mul hyℓ.le (h3.trans (by gcongr; linarith))
          (abs_nonneg _) hc0'.le
      _ = _ := by ring
  have h2 : Sa * K' * c * (‖ℓ‖ + 1) ≤ ε / 2 := by
    rw [hc, mul_assoc (Sa * K'), mul_comm _ (‖ℓ‖ + 1), ← mul_assoc]
    exact hdiv _ _ (by positivity) (by positivity)
  calc Sa * (c₀ ^ (j + 1) * ε' * ‖y - y0‖ + ℓ y ^ 2 * K')
      ≤ Sa * c₀ ^ (j + 1) * ε' * ‖y - y0‖ + Sa * K' * (c * (‖ℓ‖ + 1) * ‖y - y0‖) := by
        have := mul_le_mul_of_nonneg_left hℓ2 (by positivity : (0 : ℝ) ≤ Sa * K')
        linarith
    _ ≤ ε / 2 * ‖y - y0‖ + ε / 2 * ‖y - y0‖ := by
        have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (y - y0))
        have := mul_le_mul_of_nonneg_right h2 (norm_nonneg (y - y0))
        linarith
    _ = ε * ‖y - y0‖ := by ring

/-- **Linear Seeley extension.** A single linear map extends across the facet for all orders
and open sets. It only uses values in the closed half-space. The output jet of order `j` at
`y` is bounded in terms of the input jet through order `j` on a fixed segment from `y`.
For global data one can take the entire region `V` of uniqueness below the facet. -/
lemma exists_linearMap_extension_of_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A V : Set E} {ℓ : E →L[ℝ] ℝ} {v : E} (hv : 0 < ℓ v)
    (hA : ∀ y ∈ A, ∀ t : ℝ, 0 ≤ t → y + t • v ∈ A)
    (hV : IsOpen V) (hHV : {y | 0 ≤ ℓ y} ⊆ V)
    (hAu : UniqueDiffOn ℝ (A ∩ {y | ℓ y < 0} ∩ V)) :
    ∃ (R : (E → F) →ₗ[ℝ] E → F) (c : ℕ → ℝ), (∀ j, 1 ≤ c j) ∧ ∀ f,
      EqOn (R f) f {y | 0 ≤ ℓ y} ∧ (∀ g, EqOn f g {y | 0 ≤ ℓ y} → R f = R g) ∧
      ∀ (n : ℕ∞) (U : Set E) (p : E → FormalMultilinearSeries ℝ E F), IsOpen U →
      HasFTaylorSeriesUpToOn n f p (A ∩ {y | 0 ≤ ℓ y} ∩ U) →
      ∃ W, IsOpen W ∧ {y | 0 ≤ ℓ y} ∩ U ⊆ W ∧ (U = univ → W = V) ∧
        ∃ q : E → FormalMultilinearSeries ℝ E F, HasFTaylorSeriesUpToOn n (R f) q (A ∩ W) ∧
          ∀ j : ℕ, (j : ℕ∞ω) ≤ n → ∀ y ∈ A ∩ W, ∀ B : ℝ, 0 ≤ B →
            (∀ t ∈ Icc (0 : ℝ) 4, y + t • ((ℓ v)⁻¹ • v) ∈ A ∩ {y | 0 ≤ ℓ y} ∩ U →
              ∑ i ∈ Finset.range (j + 1), ‖p (y + t • ((ℓ v)⁻¹ • v)) i‖ ≤ B) →
            ‖q y j‖ ≤ c j * B := by
  obtain ⟨a, ha, haS⟩ := Real.exists_summable_hasSum_mul_neg_two_pow_pow
  obtain ⟨u, hu⟩ : ∃ u : E, u = (ℓ v)⁻¹ • v := ⟨_, rfl⟩
  have hℓu : ℓ u = 1 := by rw [hu, map_smul, smul_eq_mul, inv_mul_cancel₀ hv.ne']
  have hAu' (y : E) (hy : y ∈ A) (t : ℝ) (ht : 0 ≤ t) : y + t • u ∈ A := by
    rw [hu, smul_smul]; exact hA y hy _ (mul_nonneg ht (inv_nonneg.2 hv.le))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun t ↦ Real.smoothTransition (2 - t) := ⟨_, rfl⟩
  have hφc (N : ℕ∞) : ContDiff ℝ N φ := by
    rw [hφ]; exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hφ1 (t : ℝ) (ht : t ≤ 1) : φ t = 1 := by
    rw [hφ]; exact Real.smoothTransition.one_of_one_le (by linarith)
  have hφ0 (t : ℝ) (ht : 2 ≤ t) : φ t = 0 := by
    rw [hφ]; exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2k (k : ℕ) : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨L, hL⟩ : ∃ L : ℕ → E →L[ℝ] E,
      ∀ k, L k = ContinuousLinearMap.id ℝ E + (-(2 : ℝ) ^ k - 1) • ℓ.smulRight u :=
    ⟨_, fun _ ↦ rfl⟩
  have hLy (k : ℕ) (y : E) : L k y = y + ((-(2 : ℝ) ^ k - 1) * ℓ y) • u := by
    simp [hL, smul_smul]
  have hLℓ (k : ℕ) (y : E) : ℓ (L k y) = -(2 : ℝ) ^ k * ℓ y := by
    rw [hLy, map_add, map_smul, hℓu, smul_eq_mul]; ring
  have hL0 (k : ℕ) (y : E) (h : ℓ y = 0) : L k y = y := by simp [hLy, h]
  have hLA (k : ℕ) (y : E) (hy : y ∈ A) (h : ℓ y ≤ 0) : L k y ∈ A :=
    hLy k y ▸ hAu' y hy _ (mul_nonneg_of_nonpos_of_nonpos (by linarith [h2k k]) h)
  have hLn (k : ℕ) : ‖L k‖ ≤ (1 + 2 * ‖ℓ‖ * ‖u‖) * 2 ^ k := by
    rw [hL]; exact norm_id_add_smul_smulRight_le ℓ u k
  have hmapsL (k : ℕ) (U : Set E) (z : E) (hzA : z ∈ A) (hzℓ : ℓ z ≤ 0) (hzU : L k z ∈ U) :
      L k z ∈ A ∩ {y | 0 ≤ ℓ y} ∩ U :=
    ⟨⟨hLA k z hzA hzℓ, by
      rw [Set.mem_ofPred_eq, hLℓ]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [h2k k]) hzℓ⟩, hzU⟩
  have hfin (y : E) (hy : ℓ y < 0) :
      ∃ K : ℕ, ∀ z, ℓ z < ℓ y / 2 → ∀ k, K ≤ k → 2 < ((2 : ℝ) ^ k) ^ 2 * -ℓ z := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (4 / -ℓ y) (by norm_num : (1 : ℝ) < 2)
    refine ⟨K, fun z hz k hk ↦ ?_⟩
    have h1 : (2 : ℝ) ^ K ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h2 : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ 2 := by nlinarith [h2k k]
    have h3 : 4 < 2 ^ K * -ℓ y := by rwa [div_lt_iff₀ (neg_pos.2 hy)] at hK
    calc (2 : ℝ) < 2 ^ K * (-ℓ y / 2) := by linarith
      _ ≤ 2 ^ K * -ℓ z := by gcongr; linarith
      _ ≤ ((2 : ℝ) ^ k) ^ 2 * -ℓ z := mul_le_mul_of_nonneg_right (h1.trans h2) (by linarith)
  let b (y : E) (k : ℕ) := a k * φ (((2 : ℝ) ^ k) ^ 2 * -ℓ y)
  let r (f : E → F) (y : E) := if 0 ≤ ℓ y then f y else ∑ᶠ k, b y k • f (L k y)
  have hr (y : E) (hy : ℓ y < 0) : ∃ K, ∀ f : E → F,
      r f y = ∑ k ∈ Finset.range K, b y k • f (L k y) := by
    obtain ⟨K, hK⟩ := hfin y hy
    refine ⟨K, fun f ↦ ?_⟩
    simp only [r, ite_eq_right (not_le.mpr hy)]
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    by_contra h
    apply hk
    have ht := hK y (by linarith) k (by simpa using h)
    simp only [b, hφ0 _ ht.le, mul_zero, zero_smul]
  let R : (E → F) →ₗ[ℝ] E → F :=
    { toFun := r
      map_add' := fun f g ↦ by
        funext y
        rw [Pi.add_apply]
        rcases le_or_gt 0 (ℓ y) with hy | hy
        · simp [r, hy]
        obtain ⟨K, hK⟩ := hr y hy
        simp only [hK, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun t f ↦ by
        funext y
        rw [Pi.smul_apply, RingHom.id_apply]
        rcases le_or_gt 0 (ℓ y) with hy | hy
        · simp [r, hy]
        obtain ⟨K, hK⟩ := hr y hy
        simp only [hK, Pi.smul_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _ }
  have hχ : ContDiff ℝ ∞ fun t ↦ φ t - 1 := (hφc ⊤).sub contDiff_const
  have hb₀ (j : ℕ) := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (f := fun t ↦ ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i (fun t ↦ φ t - 1) t‖)
    (continuous_finsetSum _ fun i _ ↦
      (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).continuousOn
  choose M₀ hM₀ using hb₀
  let D (j : ℕ) := 2 ^ j * |M₀ j| * (‖ℓ‖ + 1) ^ j * (1 + 2 * ‖ℓ‖ * ‖u‖) ^ j
  have hD (j : ℕ) : 0 ≤ D j := by unfold D; positivity
  let C₀ (j : ℕ) := (1 + 2 * ‖ℓ‖ * ‖u‖) ^ j + 4 * D j
  have hC₀ (j : ℕ) : 0 ≤ C₀ j := by unfold C₀; have := hD j; positivity
  let S (j : ℕ) := ∑' k, |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 4)
  let c (j : ℕ) := max 1 (S j * C₀ j)
  refine ⟨R, c, fun j ↦ le_max_left _ _, fun f ↦ ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → E → F,
      T = fun k z ↦ (a k * φ (((2 : ℝ) ^ k) ^ 2 * -ℓ z)) • f (L k z) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ → E → F,
      C = fun k z ↦ (a k * (φ (((2 : ℝ) ^ k) ^ 2 * -ℓ z) - 1)) • f (L k z) := ⟨_, rfl⟩
  have hTC (k : ℕ) : T k = a k • (f ∘ L k) + C k := by
    funext z
    simp only [hT, hC, Pi.add_apply, Pi.smul_apply, Function.comp_apply, ← add_smul]
    congr 1
    ring
  let G := R f
  have hG (y : E) : G y = if 0 ≤ ℓ y then f y else ∑ᶠ k, T k y := by rw [hT]; rfl
  have hGf (y : E) (h : 0 ≤ ℓ y) : G y = f y := by rw [hG, ite_eq_left h]
  have hGn (y : E) (h : ¬0 ≤ ℓ y) : G y = ∑ᶠ k, T k y := by rw [hG, ite_eq_right h]
  refine ⟨fun y hy ↦ hGf y hy, ?_, fun n U p hU hf ↦ ?_⟩
  · intro g hfg
    suffices r f = r g from this
    funext y
    rcases le_or_gt 0 (ℓ y) with hy | hy
    · simp only [r, ite_eq_left hy]
      exact hfg hy
    obtain ⟨K, hK⟩ := hr y hy
    rw [hK, hK]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (b y k • ·) (hfg ?_)
    rw [Set.mem_ofPred_eq, hLℓ]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [h2k k]) hy.le
  obtain ⟨W, hWo, hWU, hWL, hsub, hstrip, hall⟩ : ∃ W : Set E, IsOpen W ∧
      (∀ y ∈ W, 0 ≤ ℓ y → y ∈ U) ∧
      (∀ y ∈ W, ℓ y < 0 → ∀ k, ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2 → L k y ∈ U) ∧
      {y | 0 ≤ ℓ y} ∩ U ⊆ W ∧ W ⊆ V ∧ (U = univ → W = V) := by
    by_cases h : U = univ
    · subst U
      exact ⟨V, hV, fun _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial,
        inter_subset_left.trans hHV, Subset.rfl, fun _ ↦ rfl⟩
    refine ⟨interior {y | (0 ≤ ℓ y → y ∈ U) ∧
      (ℓ y < 0 → ∀ k, ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2 → L k y ∈ U)} ∩ V,
      isOpen_interior.inter hV,
      fun y hy ↦ (interior_subset hy.1).1, fun y hy ↦ (interior_subset hy.1).2,
      fun y0 hy0 ↦ ⟨?_, hHV hy0.1⟩, inter_subset_right, fun hu ↦ (h hu).elim⟩
    rw [mem_interior_iff_mem_nhds]
    have h00 : 0 ≤ ℓ y0 := hy0.1
    rcases h00.eq_or_lt with h | h
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU y0 hy0.2
      filter_upwards [eventually_norm_id_add_smul_smulRight_sub_lt ℓ u h.symm hδ,
        Metric.ball_mem_nhds y0 hδ] with z hzL hzb
      refine ⟨fun _ ↦ hball hzb, fun hzℓ k hk ↦ hball ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, hL k]
      exact hzL hzℓ k hk
    · filter_upwards [hU.mem_nhds hy0.2,
        (isOpen_lt (continuous_const (y := (0 : ℝ))) ℓ.continuous).mem_nhds h]
        with z hzU hzℓ
      exact ⟨fun _ ↦ hzU, fun h' ↦ absurd h' (not_lt.2 (le_of_lt hzℓ))⟩
  have hterm_zero (k : ℕ) (y : E) (h : 2 < ((2 : ℝ) ^ k) ^ 2 * -ℓ y) :
      T k =ᶠ[𝓝 y] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt (continuous_const (y := (2 : ℝ)))
      (by fun_prop : Continuous fun z ↦ ((2 : ℝ) ^ k) ^ 2 * -ℓ z)).mem_nhds h] with z hz
    simp only [hT]
    rw [hφ0 _ (le_of_lt hz), mul_zero, zero_smul]
  have hscal (k : ℕ) (N : ℕ∞) : ContDiff ℝ N fun z ↦ a k * φ (((2 : ℝ) ^ k) ^ 2 * -ℓ z) :=
    contDiff_const.mul ((hφc N).comp (contDiff_const.mul ℓ.contDiff.neg))
  have hfL (k : ℕ) := hf.compContinuousLinearMap (L k)
  have hterm_act (k : ℕ) (y : E) (hyA : y ∈ A) (hyℓ : ℓ y < 0) (hyU : L k y ∈ U) :
      ContDiffWithinAt ℝ n (T k) A y := by
    have h1 : ContDiffWithinAt ℝ n (f ∘ L k) (L k ⁻¹' (A ∩ {y | 0 ≤ ℓ y} ∩ U)) y :=
      (hfL k).contDiffOn y (hmapsL k U y hyA hyℓ.le hyU)
    have h2 : L k ⁻¹' (A ∩ {y | 0 ≤ ℓ y} ∩ U) ∈ 𝓝[A] y :=
      mem_nhdsWithin.2 ⟨{z | ℓ z < 0} ∩ L k ⁻¹' U,
        (isOpen_lt ℓ.continuous continuous_const).inter (hU.preimage (L k).continuous),
        ⟨hyℓ, hyU⟩, fun z hz ↦ hmapsL k U z hz.2 (hz.1.1 : ℓ z < 0).le hz.1.2⟩
    rw [hT]
    exact (hscal k n).contDiffWithinAt.smul (h1.mono_of_mem_nhdsWithin h2)
  have hGloc (y : E) (hy : ℓ y < 0) (K : ℕ)
      (hK : ∀ z, ℓ z < ℓ y / 2 → ∀ k, K ≤ k → 2 < ((2 : ℝ) ^ k) ^ 2 * -ℓ z) :
      G =ᶠ[𝓝 y] fun z ↦ ∑ k ∈ Finset.range K, T k z := by
    filter_upwards [(isOpen_lt ℓ.continuous continuous_const).mem_nhds
      (by linarith : ℓ y < ℓ y / 2)] with z hz
    have hz' : ℓ z < ℓ y / 2 := hz
    rw [hGn z (not_le.2 (by linarith))]
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    by_contra hkK
    exact hk (by
      rw [hT]
      beta_reduce
      rw [hφ0 _ (le_of_lt (hK z hz k (by simpa using hkK))), mul_zero, zero_smul])
  have hlow (y : E) (hyA : y ∈ A) (hyW : y ∈ W) (hyℓ : ℓ y < 0) :
      ContDiffWithinAt ℝ n G A y := by
    obtain ⟨K, hK⟩ := hfin y hyℓ
    have hK' := hGloc y hyℓ K hK
    have hsum : ContDiffWithinAt ℝ n (fun z ↦ ∑ k ∈ Finset.range K, T k z) A y :=
      ContDiffWithinAt.sum fun k _ ↦ by
        by_cases hk : ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2
        · exact hterm_act k y hyA hyℓ (hWL y hyW hyℓ k hk)
        · exact contDiffWithinAt_const.congr_of_eventuallyEq
            (eventually_nhdsWithin_of_eventually_nhds (hterm_zero k y (not_le.1 hk)))
            (hterm_zero k y (not_le.1 hk)).self_of_nhds
    exact hsum.congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds hK')
      hK'.self_of_nhds
  have hSu : UniqueDiffOn ℝ (A ∩ {y | ℓ y < 0} ∩ W) := by
    have hu := hAu.inter hWo
    rwa [inter_assoc, inter_eq_self_of_subset_right hstrip] at hu
  have hScd : ContDiffOn ℝ n G (A ∩ {y | ℓ y < 0} ∩ W) := fun y hy ↦
    (hlow y hy.1.1 hy.2 hy.1.2).mono fun z hz ↦ hz.1.1
  have hSser := hScd.ftaylorSeriesWithin hSu
  obtain ⟨P, hP⟩ : ∃ P : E → FormalMultilinearSeries ℝ E F, ∀ y j, P y j =
      if ℓ y < 0 then iteratedFDerivWithin ℝ j G (A ∩ {y | ℓ y < 0} ∩ W) y else p y j :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hPn (y : E) (h : ℓ y < 0) (j : ℕ) :
      P y j = iteratedFDerivWithin ℝ j G (A ∩ {y | ℓ y < 0} ∩ W) y := by rw [hP, ite_eq_left h]
  have hPp (y : E) (h : 0 ≤ ℓ y) (j : ℕ) : P y j = p y j := by
    rw [hP, ite_eq_right (not_lt.2 h)]
  have hpos : HasFTaylorSeriesUpToOn n G P (A ∩ W ∩ {y | 0 ≤ ℓ y}) :=
    ((hf.mono fun y (hy : y ∈ A ∩ W ∩ {y | 0 ≤ ℓ y}) ↦
      ⟨⟨hy.1.1, hy.2⟩, hWU y hy.1.2 hy.2⟩).congr_series fun j _ y hy ↦
        (hPp y hy.2 j).symm).congr fun y hy ↦ hGf y hy.2
  have hTn (j k : ℕ) (ψ : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F) :
      ‖ψ.compContinuousLinearMap fun _ ↦ L k‖ ≤ ‖ψ‖ * ‖L k‖ ^ j :=
    (ψ.norm_compContinuousLinearMap_le _).trans_eq (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have hserV (k : ℕ) : HasFTaylorSeriesUpToOn n (f ∘ L k)
      (fun z i ↦ (p (L k z) i).compContinuousLinearMap fun _ ↦ L k)
      (A ∩ {y | ℓ y < 0} ∩ W ∩ L k ⁻¹' U) :=
    (hfL k).mono fun z hz ↦ hmapsL k U z hz.1.1.1 (hz.1.1.2 : ℓ z < 0).le hz.2
  have hVu (k : ℕ) : UniqueDiffOn ℝ (A ∩ {y | ℓ y < 0} ∩ W ∩ L k ⁻¹' U) :=
    hSu.inter (hU.preimage (L k).continuous)
  have hexp (j : ℕ) (hj : (j : ℕ∞ω) ≤ n) (y : E) (hy : y ∈ A ∩ {y | ℓ y < 0} ∩ W) :
      HasSum (fun k ↦ if ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2 then
        a k • (p (L k y) j).compContinuousLinearMap (fun _ ↦ L k) +
          iteratedFDerivWithin ℝ j (C k) (A ∩ {y | ℓ y < 0} ∩ W ∩ L k ⁻¹' U) y else 0)
        (iteratedFDerivWithin ℝ j G (A ∩ {y | ℓ y < 0} ∩ W) y) := by
    obtain ⟨K, hK⟩ := hfin y hy.1.2
    have hK' := hGloc y hy.1.2 K hK
    have hcd (k : ℕ) : ContDiffWithinAt ℝ j (T k) (A ∩ {y | ℓ y < 0} ∩ W) y := by
      by_cases hk : ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2
      · exact ((hterm_act k y hy.1.1 hy.1.2 (hWL y hy.2 hy.1.2 k hk)).mono
          fun z (hz : z ∈ A ∩ {y | ℓ y < 0} ∩ W) ↦ hz.1.1).of_le hj
      · exact contDiffWithinAt_const.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_eventually_nhds (hterm_zero k y (not_le.1 hk)))
          (hterm_zero k y (not_le.1 hk)).self_of_nhds
    have hterm (k : ℕ) : iteratedFDerivWithin ℝ j (T k) (A ∩ {y | ℓ y < 0} ∩ W) y =
        if ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2 then
          a k • (p (L k y) j).compContinuousLinearMap (fun _ ↦ L k) +
            iteratedFDerivWithin ℝ j (C k) (A ∩ {y | ℓ y < 0} ∩ W ∩ L k ⁻¹' U) y else 0 := by
      split_ifs with hk
      · have hyU := hWL y hy.2 hy.1.2 k hk
        have hyV : y ∈ A ∩ {y | ℓ y < 0} ∩ W ∩ L k ⁻¹' U := ⟨hy, hyU⟩
        have h1 : ContDiffWithinAt ℝ j (f ∘ L k) (A ∩ {y | ℓ y < 0} ∩ W ∩ L k ⁻¹' U) y :=
          ((hserV k).contDiffOn.of_le hj) y hyV
        have h2 : ContDiffWithinAt ℝ j (C k) (A ∩ {y | ℓ y < 0} ∩ W ∩ L k ⁻¹' U) y := by
          rw [hC]
          exact ((contDiff_const.mul (((hφc n).comp (contDiff_const.mul ℓ.contDiff.neg)).sub
            contDiff_const)).of_le hj).contDiffWithinAt.smul h1
        have h1' : ContDiffWithinAt ℝ j (a k • (f ∘ L k))
            (A ∩ {y | ℓ y < 0} ∩ W ∩ L k ⁻¹' U) y := h1.const_smul (a k)
        rw [← iteratedFDerivWithin_inter_open (hU.preimage (L k).continuous) hyU, hTC k,
          iteratedFDerivWithin_add_apply h1' h2 (hVu k) hyV,
          iteratedFDerivWithin_const_smul_apply h1 (hVu k) hyV,
          ← (hserV k).eq_iteratedFDerivWithin_of_uniqueDiffOn hj (hVu k) hyV]
      · rw [((hterm_zero k y (not_le.1 hk)).filter_mono nhdsWithin_le_nhds
          ).iteratedFDerivWithin_eq (hterm_zero k y (not_le.1 hk)).self_of_nhds,
          iteratedFDerivWithin_fun_zero]
        rfl
    have hfs : (fun z ↦ ∑ k ∈ Finset.range K, T k z) = ∑ k ∈ Finset.range K, T k := by
      funext z; simp
    rw [(hK'.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq
      hK'.self_of_nhds, hfs, iteratedFDerivWithin_sum_apply hSu hy fun k _ ↦ hcd k,
      Finset.sum_congr rfl fun k _ ↦ hterm k]
    have hy2 : ℓ y < 0 := hy.1.2
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right (not_le.2
      (hK y (by linarith) k (by simpa using hk)))
  have hc0 : (1 : ℝ) ≤ 1 + 2 * ‖ℓ‖ * ‖u‖ := le_add_of_nonneg_right (by positivity)
  have hcut (j : ℕ) (hj : (j : ℕ∞ω) ≤ n) : ∀ k : ℕ,
      ∀ y ∈ A ∩ {y | ℓ y < 0} ∩ W, ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2 →
      ‖iteratedFDerivWithin ℝ j (C k) (A ∩ {y | ℓ y < 0} ∩ W ∩ L k ⁻¹' U) y‖ ≤
        |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 4) * ℓ y ^ 2 *
          (D j * ∑ i ∈ Finset.range (j + 1), ‖p (L k y) i‖) := by
    intro k y hy hk
    unfold D
    have hyV : y ∈ A ∩ {y | ℓ y < 0} ∩ W ∩ L k ⁻¹' U := ⟨hy, hWL y hy.2 hy.1.2 k hk⟩
    have hRnn : 0 ≤ |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 4) * ℓ y ^ 2 *
        (2 ^ j * |M₀ j| * (‖ℓ‖ + 1) ^ j * (1 + 2 * ‖ℓ‖ * ‖u‖) ^ j *
          ∑ i ∈ Finset.range (j + 1), ‖p (L k y) i‖) := by positivity
    rcases lt_or_ge (((2 : ℝ) ^ k) ^ 2 * -ℓ y) 1 with ht | ht
    · have hz : C k =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt (by fun_prop : Continuous fun z ↦ ((2 : ℝ) ^ k) ^ 2 * -ℓ z)
          (continuous_const (y := (1 : ℝ)))).mem_nhds ht] with z hz
        simp only [hC]
        rw [hφ1 _ (le_of_lt hz), sub_self, mul_zero, zero_smul]
      rw [(hz.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hz.self_of_nhds,
        iteratedFDerivWithin_fun_zero]
      simpa using hRnn
    obtain ⟨g, hg⟩ : ∃ g : E →L[ℝ] ℝ, g = ((2 : ℝ) ^ k) ^ 2 • -ℓ := ⟨_, rfl⟩
    have hgy (z : E) : g z = ((2 : ℝ) ^ k) ^ 2 * -ℓ z := by simp [hg]
    have hgn : ‖g‖ ≤ ((2 : ℝ) ^ k) ^ 2 * (‖ℓ‖ + 1) := by
      rw [hg, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
      gcongr
      linarith
    have hCg : C k = fun z ↦ (fun t ↦ a k * (φ t - 1)) (g z) • (f ∘ L k) z := by
      funext z
      simp [hC, hgy]
    have hb := norm_iteratedFDerivWithin_comp_smul_le (χ := fun t ↦ a k * (φ t - 1))
      (contDiff_const.mul hχ) g (hserV k)
      (hVu k) hyV hj
    rw [hCg]
    refine hb.trans ?_
    have hM (i : ℕ) (hi : i ≤ j) :
        ‖iteratedFDeriv ℝ i (fun t ↦ a k * (φ t - 1)) (g y)‖ ≤ |a k| * |M₀ j| := by
      have hfun : (fun t ↦ a k * (φ t - 1)) = a k • fun t ↦ φ t - 1 := by
        funext t; simp
      rw [hfun, iteratedFDeriv_const_smul_apply (hχ.contDiffAt.of_le
        (by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 := hM₀ j (g y) ⟨by rw [hgy]; exact ht, by rw [hgy]; exact hk⟩
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h1
      exact (Finset.single_le_sum (f := fun i ↦ ‖iteratedFDeriv ℝ i (fun t ↦ φ t - 1) (g y)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans
        (h1.trans (le_abs_self _))
    have hgi (i : ℕ) (hi : i ≤ j) : ‖g‖ ^ i ≤ (((2 : ℝ) ^ k) ^ 2) ^ j * (‖ℓ‖ + 1) ^ j := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hgn i).trans (pow_le_pow_right₀
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (h2k k)) (by linarith [norm_nonneg ℓ])) hi)
    have hpi (i : ℕ) (hi : i ≤ j) :
        ‖(p (L k y) (j - i)).compContinuousLinearMap fun _ ↦ L k‖ ≤
          (∑ i ∈ Finset.range (j + 1), ‖p (L k y) i‖) *
            ((1 + 2 * ‖ℓ‖ * ‖u‖) ^ j * ((2 : ℝ) ^ k) ^ j) := by
      refine (hTn _ _ _).trans (mul_le_mul (Finset.single_le_sum
        (f := fun i ↦ ‖p (L k y) i‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.2 (by omega))) ?_ (by positivity) (by positivity))
      calc ‖L k‖ ^ (j - i) ≤ ((1 + 2 * ‖ℓ‖ * ‖u‖) * 2 ^ k) ^ (j - i) :=
            pow_le_pow_left₀ (norm_nonneg _) (hLn k) _
        _ ≤ ((1 + 2 * ‖ℓ‖ * ‖u‖) * 2 ^ k) ^ j :=
            pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hc0 (h2k k)) (Nat.sub_le j i)
        _ = _ := mul_pow _ _ _
    have ht4 : 1 ≤ ((2 : ℝ) ^ k) ^ 4 * ℓ y ^ 2 := by
      have : (((2 : ℝ) ^ k) ^ 2 * -ℓ y) ^ 2 = ((2 : ℝ) ^ k) ^ 4 * ℓ y ^ 2 := by ring
      nlinarith
    calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (‖iteratedFDeriv ℝ i (fun t ↦ a k * (φ t - 1)) (g y)‖ * ‖g‖ ^ i) *
          ‖(p (L k y) (j - i)).compContinuousLinearMap fun _ ↦ L k‖
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (|a k| * |M₀ j| * ((((2 : ℝ) ^ k) ^ 2) ^ j * (‖ℓ‖ + 1) ^ j)) *
          ((∑ i ∈ Finset.range (j + 1), ‖p (L k y) i‖) *
            ((1 + 2 * ‖ℓ‖ * ‖u‖) ^ j * ((2 : ℝ) ^ k) ^ j)) :=
          Finset.sum_le_sum fun i hi ↦ by
            have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (hM i hi') (hgi i hi')
              (by positivity) (by positivity)) (by positivity)) (hpi i hi') (norm_nonneg _)
              (by positivity)
      _ = 2 ^ j * |a k| * |M₀ j| * (‖ℓ‖ + 1) ^ j * (1 + 2 * ‖ℓ‖ * ‖u‖) ^ j *
          (∑ i ∈ Finset.range (j + 1), ‖p (L k y) i‖) * ((((2 : ℝ) ^ k) ^ 2) ^ j *
            ((2 : ℝ) ^ k) ^ j) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul,
            (by exact_mod_cast Nat.sum_range_choose j :
              ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j)]
          ring
      _ ≤ 2 ^ j * |a k| * |M₀ j| * (‖ℓ‖ + 1) ^ j * (1 + 2 * ‖ℓ‖ * ‖u‖) ^ j *
          (∑ i ∈ Finset.range (j + 1), ‖p (L k y) i‖) * ((((2 : ℝ) ^ k) ^ 2) ^ j *
            ((2 : ℝ) ^ k) ^ j * (((2 : ℝ) ^ k) ^ 4 * ℓ y ^ 2)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) ht4) (by positivity)
      _ = _ := by ring
  have hy0S (y0 : E) (hy0 : y0 ∈ A ∩ W) (h0 : ℓ y0 = 0) : y0 ∈ A ∩ {y | 0 ≤ ℓ y} ∩ U :=
    ⟨⟨hy0.1, h0.ge⟩, hWU y0 hy0.2 h0.ge⟩
  have hRb (j : ℕ) (hj : (j : ℕ∞ω) ≤ n) (y0 : E) (hy0 : y0 ∈ A ∩ W) (h0 : ℓ y0 = 0) :
      ∃ K : ℝ, ∀ᶠ y in 𝓝[A ∩ {y | ℓ y < 0} ∩ W] y0, ∀ k, ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2 →
        ‖iteratedFDerivWithin ℝ j (C k) (A ∩ {y | ℓ y < 0} ∩ W ∩ L k ⁻¹' U) y‖ ≤
          |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 4) * ℓ y ^ 2 * K := by
    have hMb := hcut j hj
    have hM := hD j
    have ht : Tendsto (fun z ↦ ∑ i ∈ Finset.range (j + 1), ‖p z i‖)
        (𝓝[A ∩ {y | 0 ≤ ℓ y} ∩ U] y0) (𝓝 (∑ i ∈ Finset.range (j + 1), ‖p y0 i‖)) :=
      tendsto_finsetSum _ fun i hi ↦ by
        have hij : (i : ℕ∞ω) ≤ j := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        exact ((hf.cont i (hij.trans hj)) y0 (hy0S y0 hy0 h0)).norm
    obtain ⟨δ, hδ, hS⟩ := Metric.mem_nhdsWithin_iff.1 (ht (Iic_mem_nhds (lt_add_one _)))
    refine ⟨D j * (∑ i ∈ Finset.range (j + 1), ‖p y0 i‖ + 1), ?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_norm_id_add_smul_smulRight_sub_lt ℓ u h0 hδ)] with y hy hyL k hk
    have hLk := hyL hy.1.2 k hk
    rw [← hL] at hLk
    have hSk : ∑ i ∈ Finset.range (j + 1), ‖p (L k y) i‖ ≤
        ∑ i ∈ Finset.range (j + 1), ‖p y0 i‖ + 1 :=
      hS ⟨by rwa [Metric.mem_ball, dist_eq_norm],
        hmapsL k U y hy.1.1 (le_of_lt hy.1.2) (hWL y hy.2 hy.1.2 k hk)⟩
    calc _ ≤ |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 4) * ℓ y ^ 2 *
          (D j * ∑ i ∈ Finset.range (j + 1), ‖p (L k y) i‖) := hMb k y hy hk
      _ ≤ _ := by gcongr
  have hLfun (k : ℕ) := hL k
  have hVS (y : E) (hy : y ∈ A ∩ {y | ℓ y < 0} ∩ W) (k : ℕ)
      (hk : ((2 : ℝ) ^ k) ^ 2 * -ℓ y ≤ 2) : L k y ∈ A ∩ {y | 0 ≤ ℓ y} ∩ U :=
    hmapsL k U y hy.1.1 (le_of_lt hy.1.2) (hWL y hy.2 hy.1.2 k hk)
  have hFC (j : ℕ) (hj : (j : ℕ∞ω) ≤ n) (y0 : E) (hy0 : y0 ∈ A ∩ W) (h0 : ℓ y0 = 0) :
      ContinuousWithinAt (fun y ↦ P y j) (A ∩ {y | ℓ y < 0} ∩ W) y0 := by
    obtain ⟨K, hK⟩ := hRb j hj y0 hy0 h0
    have h := tendsto_of_hasSum_seeley ha haS hLfun (V := A ∩ {y | ℓ y < 0} ∩ W)
      (q := fun z ↦ p z j) (Q := fun y ↦ P y j) h0 (fun y hy ↦ hy.1.2) hVS
      (fun y hy ↦ by rw [hPn y hy.1.2 j]; exact hexp j hj y hy) hK
      (hf.cont j hj y0 (hy0S y0 hy0 h0))
    rw [← hPp y0 h0.ge j] at h
    exact h
  have hFD (j : ℕ) (hj : (j : ℕ∞ω) < n) (y0 : E) (hy0 : y0 ∈ A ∩ W) (h0 : ℓ y0 = 0) :
      HasFDerivWithinAt (fun y ↦ P y j) (P y0 (j + 1)).curryLeft
        (A ∩ {y | ℓ y < 0} ∩ W) y0 := by
    obtain ⟨K, hK⟩ := hRb j hj.le y0 hy0 h0
    rw [hPp y0 h0.ge (j + 1)]
    exact hasFDerivWithinAt_of_hasSum_seeley ha haS hLfun (V := A ∩ {y | ℓ y < 0} ∩ W)
      (q := fun z ↦ p z j) (Q := fun y ↦ P y j) h0 (fun y hy ↦ hy.1.2) hVS
      (fun y hy ↦ by rw [hPn y hy.1.2 j]; exact hexp j hj.le y hy) hK (hPp y0 h0.ge j)
      (hf.fderivWithin j hj y0 (hy0S y0 hy0 h0))
  have hlt (y : E) (hy : ℓ y < 0) : ∀ᶠ z in 𝓝 y, ℓ z < 0 :=
    (isOpen_lt ℓ.continuous continuous_const).mem_nhds hy
  have hPeq (y : E) (hy : ℓ y < 0) (j : ℕ) : (fun z ↦ P z j) =ᶠ[𝓝 y]
      fun z ↦ ftaylorSeriesWithin ℝ G (A ∩ {y | ℓ y < 0} ∩ W) z j :=
    (hlt y hy).mono fun z hz ↦ hPn z hz j
  have hSnhds (y : E) (hy : y ∈ A ∩ W ∩ {y | ℓ y ≤ 0}) (hyℓ : ℓ y < 0) :
      A ∩ {y | ℓ y < 0} ∩ W ∈ 𝓝[A ∩ W ∩ {y | ℓ y ≤ 0}] y :=
    mem_nhdsWithin.2 ⟨{z | ℓ z < 0}, isOpen_lt ℓ.continuous continuous_const, hyℓ,
      fun z hz ↦ ⟨⟨hz.2.1.1, hz.1⟩, hz.2.1.2⟩⟩
  have hcover : A ∩ W ∩ {y | ℓ y ≤ 0} ⊆ A ∩ W ∩ {y | 0 ≤ ℓ y} ∪ A ∩ {y | ℓ y < 0} ∩ W :=
    fun z hz ↦ (le_or_gt 0 (ℓ z)).elim (fun h' ↦ Or.inl ⟨hz.1, h'⟩)
      fun h' ↦ Or.inr ⟨⟨hz.1.1, h'⟩, hz.1.2⟩
  have hneg : HasFTaylorSeriesUpToOn n G P (A ∩ W ∩ {y | ℓ y ≤ 0}) :=
    { zero_eq := fun y hy ↦ by
        have hyl : ℓ y ≤ 0 := hy.2
        rcases hyl.lt_or_eq with h | h
        · rw [hPn y h]
          exact hSser.zero_eq y ⟨⟨hy.1.1, h⟩, hy.1.2⟩
        · rw [hPp y h.ge, hGf y h.ge]
          exact hf.zero_eq y (hy0S y hy.1 h)
      fderivWithin := fun j hj y hy ↦ by
        have hyl : ℓ y ≤ 0 := hy.2
        rcases hyl.lt_or_eq with h | h
        · rw [hPn y h]
          exact ((hSser.fderivWithin j hj y ⟨⟨hy.1.1, h⟩, hy.1.2⟩).mono_of_mem_nhdsWithin
            (hSnhds y hy h)).congr_of_eventuallyEq
            (eventually_nhdsWithin_of_eventually_nhds (hPeq y h j)) (hPn y h j)
        · exact ((hpos.fderivWithin j hj y ⟨hy.1, h.ge⟩).union (hFD j hj y hy.1 h)).mono hcover
      cont := fun j hj y hy ↦ by
        have hyl : ℓ y ≤ 0 := hy.2
        rcases hyl.lt_or_eq with h | h
        · exact ((hSser.cont j hj y ⟨⟨hy.1.1, h⟩, hy.1.2⟩).mono_of_mem_nhdsWithin
            (hSnhds y hy h)).congr_of_eventuallyEq
            (eventually_nhdsWithin_of_eventually_nhds (hPeq y h j)) (hPn y h j)
        · exact ((hpos.cont j hj y ⟨hy.1, h.ge⟩).union (hFC j hj y hy.1 h)).mono hcover }
  have hser : HasFTaylorSeriesUpToOn n G P (A ∩ W) :=
    (hpos.union hneg (fun y hy ↦ ⟨hy.1.1, closure_minimal
      Set.inter_subset_right (isClosed_le ℓ.continuous continuous_const) hy.2⟩) (fun y hy ↦
        ⟨hy.1.1, closure_minimal Set.inter_subset_right (isClosed_le continuous_const ℓ.continuous)
          hy.2⟩)).mono fun y hy ↦
      (le_total 0 (ℓ y)).elim (fun h ↦ Or.inl ⟨hy, h⟩) fun h ↦ Or.inr ⟨hy, h⟩
  refine ⟨W, hWo, hsub, hall, P, hser, fun j hj y hy B hB hb ↦ ?_⟩
  rw [← hu] at hb
  have hsingle (z : E) : ‖p z j‖ ≤ ∑ i ∈ Finset.range (j + 1), ‖p z i‖ :=
    Finset.single_le_sum (f := fun i ↦ ‖p z i‖) (fun i _ ↦ norm_nonneg _)
      (Finset.self_mem_range_succ _)
  rcases le_or_gt 0 (ℓ y) with hyℓ | hyℓ
  · rw [hPp y hyℓ]
    have h := hb 0 ⟨le_rfl, by norm_num⟩
    simp only [zero_smul, add_zero] at h
    exact (hsingle y).trans ((h ⟨⟨hy.1, hyℓ⟩, hWU y hy.2 hyℓ⟩).trans
      (le_mul_of_one_le_left hB (le_max_left _ _)))
  have hy' : y ∈ A ∩ {y | ℓ y < 0} ∩ W := ⟨⟨hy.1, hyℓ⟩, hy.2⟩
  rw [hPn y hyℓ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 (S j * C₀ j)) hB)
  rw [mul_assoc]
  refine (hexp j hj y hy').norm_le_of_bounded
    ((ha (3 * j + 4)).hasSum.mul_right (C₀ j * B)) fun k ↦ ?_
  have hbase := h2k k
  split_ifs with hk
  swap
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (hC₀ j) hB)
  have ht : (-(2 : ℝ) ^ k - 1) * ℓ y ∈ Icc (0 : ℝ) 4 := by
    refine ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) hyℓ.le, ?_⟩
    have hh := mul_le_mul_of_nonneg_right (by nlinarith :
      (2 : ℝ) ^ k + 1 ≤ 2 * ((2 : ℝ) ^ k) ^ 2) (neg_nonneg.mpr hyℓ.le)
    linarith
  have hby := hb _ ht
  rw [← hLy] at hby
  have hp := hby (hVS y hy' k hk)
  have hsq : ℓ y ^ 2 ≤ 4 := by
    have h := (le_mul_of_one_le_left (neg_nonneg.mpr hyℓ.le) (one_le_pow₀ hbase)).trans hk
    nlinarith
  have hd := hD j
  have h₁ := (hsingle (L k y)).trans hp
  have h₂ : ‖L k‖ ^ j ≤ (1 + 2 * ‖ℓ‖ * ‖u‖) ^ j * ((2 : ℝ) ^ k) ^ (3 * j + 4) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hLn k) j).trans ?_
    rw [mul_pow]
    gcongr
    omega
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul_of_nonneg_left ((hTn _ _ _).trans
    (mul_le_mul h₁ h₂ (by positivity) hB)) (abs_nonneg _)) (hcut j hj k y hy' hk)).trans ?_
  calc _ ≤ |a k| * (B * ((1 + 2 * ‖ℓ‖ * ‖u‖) ^ j * ((2 : ℝ) ^ k) ^ (3 * j + 4))) +
        |a k| * ((2 : ℝ) ^ k) ^ (3 * j + 4) * 4 * (D j * B) := by gcongr
    _ = _ := by unfold C₀; ring

/-- Seeley extension with uniqueness required only on the part of `A` in the open strip
`-ε < ℓ y < 0`. The chosen neighbourhood is cut down to `-ε < ℓ y`. -/
lemma exists_forall_contDiffOn_extension_of_nonneg_of_strip {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set E} {ℓ : E →L[ℝ] ℝ} {v : E} {ε : ℝ} (hε : 0 < ε)
    (hv : 0 < ℓ v) (hA : ∀ y ∈ A, ∀ t : ℝ, 0 ≤ t → y + t • v ∈ A)
    (hAu : UniqueDiffOn ℝ (A ∩ {y | ℓ y < 0} ∩ {y | -ε < ℓ y})) (f : E → F) :
    ∃ G : E → F, EqOn G f {y | 0 ≤ ℓ y} ∧ ∀ (n : ℕ∞) (U : Set E)
      (p : E → FormalMultilinearSeries ℝ E F), IsOpen U →
      HasFTaylorSeriesUpToOn n f p (A ∩ {y | 0 ≤ ℓ y} ∩ U) →
      ∃ W, IsOpen W ∧ {y | 0 ≤ ℓ y} ∩ U ⊆ W ∧ ContDiffOn ℝ n G (A ∩ W) := by
  obtain ⟨R, _, _, hR⟩ := exists_linearMap_extension_of_nonneg (F := F) hv hA
    (isOpen_lt continuous_const ℓ.continuous) (fun y hy ↦ (neg_neg_of_pos hε).trans_le hy) hAu
  refine ⟨R f, (hR f).1, fun n U p hU hf ↦ ?_⟩
  obtain ⟨W, hW, hsub, -, q, hq, -⟩ := (hR f).2.2 n U p hU hf
  exact ⟨W, hW, hsub, hq.contDiffOn⟩

/-- **Seeley extension across one facet.** For `A` stable under `y ↦ y + t • v` (`t ≥ 0`,
`0 < ℓ v`) with unique derivatives below the facet, one map `G`, equal to `f` on `{0 ≤ ℓ}`, is `C^n`
within `A ∩ W`, `W` an open set containing `{0 ≤ ℓ} ∩ U`, whenever `f` has a Taylor series up to
order `n` on `A ∩ {0 ≤ ℓ} ∩ U`, `U` open, for every `n : ℕ∞`. Below the facet `G` is Seeley's
locally finite sum `∑ₖ aₖ φ(4 ^ k (-ℓ y)) f(y - (1 + 2 ^ k) ℓ(y) u)`, `ℓ u = 1`. The
source and target can be arbitrary real normed spaces. The strip version requires uniqueness
only near the facet. -/
lemma exists_forall_contDiffOn_extension_of_nonneg {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set E} {ℓ : E →L[ℝ] ℝ}
    {v : E} (hv : 0 < ℓ v) (hA : ∀ y ∈ A, ∀ t : ℝ, 0 ≤ t → y + t • v ∈ A)
    (hAu : UniqueDiffOn ℝ (A ∩ {y | ℓ y < 0})) (f : E → F) :
    ∃ G : E → F, EqOn G f {y | 0 ≤ ℓ y} ∧ ∀ (n : ℕ∞) (U : Set E)
      (p : E → FormalMultilinearSeries ℝ E F), IsOpen U →
      HasFTaylorSeriesUpToOn n f p (A ∩ {y | 0 ≤ ℓ y} ∩ U) →
      ∃ W, IsOpen W ∧ {y | 0 ≤ ℓ y} ∩ U ⊆ W ∧ ContDiffOn ℝ n G (A ∩ W) := by
  exact exists_forall_contDiffOn_extension_of_nonneg_of_strip one_pos hv hA
    (hAu.inter (isOpen_lt continuous_const ℓ.continuous)) f

/-- Seeley extension across a polyhedral cone with nonempty interior: one map `G`, equal to `f`
on `C = {y | ∀ j ∈ s, 0 ≤ ℓ j y}`, is `C^n` on an open set containing `C ∩ U` whenever `f` is
`C^n` within `C ∩ U`, `U` open, for every `n : ℕ∞`; one facet at a time by
`exists_forall_contDiffOn_extension_of_nonneg`, reflecting along an interior point.
`exists_forall_contDiffOn_extension_polyhedralCone` drops the interior point. -/
lemma exists_forall_contDiffOn_extension_polyhedralCone_of_nonempty_interior {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}
    {s : Finset ι} {ℓ : ι → E →L[ℝ] ℝ} (hs : (interior {y | ∀ j ∈ s, 0 ≤ ℓ j y}).Nonempty)
    (f : E → F) :
    ∃ G : E → F, EqOn G f {y | ∀ j ∈ s, 0 ≤ ℓ j y} ∧ ∀ (n : ℕ∞) (U : Set E), IsOpen U →
      ContDiffOn ℝ n f ({y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U) →
      ∃ W, IsOpen W ∧ {y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U ⊆ W ∧ ContDiffOn ℝ n G W := by
  classical
  obtain ⟨v, hv⟩ := hs
  induction s using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨f, eqOn_refl f _, fun n U hU hf ↦ ⟨U, hU, inter_subset_right,
      hf.mono fun y hy ↦ ⟨fun j hj ↦ absurd hj (Finset.notMem_empty j), hy⟩⟩⟩
  | insert k T hk ih =>
    have hvT : v ∈ interior {y | ∀ j ∈ T, 0 ≤ ℓ j y} :=
      interior_mono (s := {y | ∀ j ∈ insert k T, 0 ≤ ℓ j y}) (t := {y | ∀ j ∈ T, 0 ≤ ℓ j y})
        (fun y hy j hj ↦ hy j (Finset.mem_insert_of_mem hj)) hv
    by_cases h0 : ℓ k = 0
    · simp only [Finset.forall_mem_insert, h0, zero_apply, le_refl, true_and]
      exact ih f hvT
    have hpos : 0 < ℓ k v := by
      simpa [← ((ℓ k).isOpenMap_of_ne_zero h0).preimage_interior_eq_interior_preimage
        (ℓ k).continuous, interior_Ici] using
        interior_mono (s := {y | ∀ j ∈ insert k T, 0 ≤ ℓ j y}) (t := ℓ k ⁻¹' Ici 0)
          (fun y hy ↦ hy k (Finset.mem_insert_self k T)) hv
    have hconv (S : Finset ι) : Convex ℝ {y | ∀ j ∈ S, 0 ≤ ℓ j y} :=
      fun x hx y hy a b ha hb _ j hj ↦ by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx j hj)) (mul_nonneg hb (hy j hj))
    obtain ⟨G₁, hG₁f, hG₁⟩ := exists_forall_contDiffOn_extension_of_nonneg
      (A := {y | ∀ j ∈ T, 0 ≤ ℓ j y}) hpos (fun y hy t ht j hj ↦ by
        rw [map_add, map_smul, smul_eq_mul]
        exact add_nonneg (hy j hj) (mul_nonneg ht (interior_subset hvT j hj)))
      ((uniqueDiffOn_convex (hconv T) ⟨v, hvT⟩).inter
        (isOpen_lt (ℓ k).continuous continuous_const)) f
    obtain ⟨G, hGG₁, hG⟩ := ih G₁ hvT
    refine ⟨G, fun y hy ↦ (hGG₁ fun j hj ↦ hy j (Finset.mem_insert_of_mem hj)).trans
      (hG₁f (hy k (Finset.mem_insert_self k T))), fun n U hU hf ↦ ?_⟩
    obtain ⟨W₁, hW₁, hsub₁, hG₁W⟩ := hG₁ n U _ hU ((hf.ftaylorSeriesWithin
      ((uniqueDiffOn_convex (hconv _) ⟨v, hv⟩).inter hU)).mono fun y hy ↦
        ⟨(Finset.forall_mem_insert _ _ _).2 ⟨hy.1.2, hy.1.1⟩, hy.2⟩)
    obtain ⟨W, hW, hsub, hGW⟩ := hG n W₁ hW₁ hG₁W
    exact ⟨W, hW, fun y hy ↦ hsub ⟨fun j hj ↦ hy.1 j (Finset.mem_insert_of_mem hj),
      hsub₁ ⟨hy.1 k (Finset.mem_insert_self k T), hy.2⟩⟩, hGW⟩

/-- One extension works for every order and every relatively open part of the cone.
Relative openness is expressed by pulling `U` back along the inclusion of the cone. -/
lemma exists_forall_contDiffOn_extension_polyhedralCone_of_isOpen_preimage
    {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    (ℓ : ι → E →L[ℝ] ℝ) (f : E → F) :
    ∃ G : E → F, EqOn G f {y | ∀ j ∈ s, 0 ≤ ℓ j y} ∧ ∀ (n : ℕ∞) (U : Set E),
      IsOpen ({y | ∀ j ∈ s, 0 ≤ ℓ j y} ↓∩ U) →
      ContDiffOn ℝ n f ({y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U) →
      ∃ W, IsOpen W ∧ {y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U ⊆ W ∧ ContDiffOn ℝ n G W := by
  classical
  let s₀ := s.filter fun j ↦ ∀ y, (∀ i ∈ s, 0 ≤ ℓ i y) → ℓ j y = 0
  let L : E →L[ℝ] (s₀ → ℝ) := ContinuousLinearMap.pi fun j ↦ ℓ j
  obtain ⟨P, hP⟩ := L.ker_closedComplemented_of_finiteDimensional_range
  let π : E →L[ℝ] E := L.ker.subtypeL ∘L P
  have hπ₀ (j : ι) (hj : j ∈ s₀) (y : E) : ℓ j (π y) = 0 :=
    congrFun (LinearMap.mem_ker.1 (P y).2) ⟨j, hj⟩
  have hπ (y : E) (hy : ∀ i ∈ s, 0 ≤ ℓ i y) : π y = y :=
    congrArg Subtype.val (hP ⟨y, LinearMap.mem_ker.2 (funext fun j ↦
      (Finset.mem_filter.1 j.2).2 y hy)⟩)
  have hw (j : ι) (hj : j ∈ s) (hj₀ : j ∉ s₀) : ∃ w, (∀ i ∈ s, 0 ≤ ℓ i w) ∧ 0 < ℓ j w := by
    obtain ⟨w, hw, hne⟩ : ∃ w, (∀ i ∈ s, 0 ≤ ℓ i w) ∧ ℓ j w ≠ 0 := by
      simpa [s₀, hj] using hj₀
    exact ⟨w, hw, (hw j hj).lt_of_ne' hne⟩
  choose! w hwC hwj using hw
  let s₁ := s.filter (· ∉ s₀)
  have hy₀C (i : ι) (hi : i ∈ s) : 0 ≤ ℓ i (∑ j ∈ s₁, w j) := by
    rw [map_sum]
    exact Finset.sum_nonneg fun j hj ↦
      hwC j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2 i hi
  have hy₀ (j : ι) (hj : j ∈ s₁) : 0 < ℓ j (∑ j ∈ s₁, w j) := by
    rw [map_sum]
    exact (hwj j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2).trans_le
      (Finset.single_le_sum (fun i hi ↦ hwC i (Finset.mem_filter.1 hi).1
        (Finset.mem_filter.1 hi).2 j (Finset.mem_filter.1 hj).1) hj)
  have hint : (interior {y | ∀ j ∈ s, 0 ≤ (ℓ j ∘L π) y}).Nonempty := by
    refine ⟨∑ j ∈ s₁, w j, mem_interior.2 ⟨{y | ∀ j ∈ s₁, 0 < ℓ j (π y)}, ?_, ?_, ?_⟩⟩
    · intro y hy j hj
      by_cases hj₀ : j ∈ s₀
      · exact (hπ₀ j hj₀ y).ge
      · exact (hy j (Finset.mem_filter.2 ⟨hj, hj₀⟩)).le
    · simp only [ofPred_forall]
      exact isOpen_biInter_finset fun j _ ↦ isOpen_lt continuous_const (by fun_prop)
    · intro j hj
      rw [hπ _ hy₀C]
      exact hy₀ j hj
  have hmem (U : Set E) (y : E) (hy : y ∈ {y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U) :
      y ∈ {y | ∀ j ∈ s, 0 ≤ (ℓ j ∘L π) y} ∩ π ⁻¹' U := by
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [ContinuousLinearMap.comp_apply, hπ y hy.1]
      exact hy.1 j hj
    · rw [mem_preimage, hπ y hy.1]
      exact hy.2
  obtain ⟨G, hGf, hG⟩ :=
    exists_forall_contDiffOn_extension_polyhedralCone_of_nonempty_interior hint (f ∘ π)
  refine ⟨G, fun y hy ↦ (hGf (hmem univ y ⟨hy, mem_univ y⟩).1).trans (congrArg f (hπ y hy)),
    fun n U hU hf ↦ ?_⟩
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
  rw [← Subtype.preimage_coe_eq_preimage_coe_iff.mp hVU] at hf ⊢
  obtain ⟨W, hW, hsub, hGW⟩ := hG n (π ⁻¹' V) (hV.preimage π.continuous)
    ((hf.comp_continuousLinearMap π).mono fun y hy ↦ ⟨hy.1, hy.2⟩)
  exact ⟨W, hW, fun y hy ↦ hsub (hmem V y hy), hGW⟩

/-- **Seeley extension across a polyhedral cone.** One map `G`, equal to `f` on
`C = {y | ∀ j ∈ s, 0 ≤ ℓ j y}`, is `C^n` on an open set containing `C ∩ U` whenever `f` is `C^n`
within `C ∩ U`, `U` open, for every `n : ℕ∞` and every such `U` at once. No hypothesis on the
cone: one with empty interior lies in the closed subspace cut out by its implicit equalities,
which has finite codimension; for a continuous projection `π` onto it, `π ⁻¹' C` is a cone with
nonempty interior and `f ∘ π` agrees with `f` on `C`. The extension is defined everywhere.
Its asserted regularity is on an open neighbourhood of each part under consideration. -/
lemma exists_forall_contDiffOn_extension_polyhedralCone {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    (ℓ : ι → E →L[ℝ] ℝ) (f : E → F) :
    ∃ G : E → F, EqOn G f {y | ∀ j ∈ s, 0 ≤ ℓ j y} ∧ ∀ (n : ℕ∞) (U : Set E), IsOpen U →
      ContDiffOn ℝ n f ({y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U) →
      ∃ W, IsOpen W ∧ {y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U ⊆ W ∧ ContDiffOn ℝ n G W := by
  obtain ⟨G, hGf, hG⟩ :=
    exists_forall_contDiffOn_extension_polyhedralCone_of_isOpen_preimage s ℓ f
  exact ⟨G, hGf, fun n U hU ↦ hG n U (hU.preimage continuous_subtype_val)⟩

/-- Extension to an ambient open neighbourhood of a relatively open part of a polyhedral
cone, including cones with empty interior. -/
lemma ContDiffOn.exists_isOpen_contDiffOn_extension_of_isOpen_preimage
    {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {s : Finset ι}
    {ℓ : ι → E →L[ℝ] ℝ} {r : ℕ∞} {U : Set E}
    (hU : IsOpen ({y | ∀ j ∈ s, 0 ≤ ℓ j y} ↓∩ U)) {f : E → F}
    (hf : ContDiffOn ℝ r f ({y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U)) :
    ∃ W, IsOpen W ∧ {y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U ⊆ W ∧
      ∃ G : E → F, ContDiffOn ℝ r G W ∧ EqOn G f ({y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U) := by
  obtain ⟨G, hGf, hG⟩ :=
    exists_forall_contDiffOn_extension_polyhedralCone_of_isOpen_preimage s ℓ f
  obtain ⟨W, hW, hsub, hGW⟩ := hG r U hU hf
  exact ⟨W, hW, hsub, G, hGW, fun y hy ↦ hGf hy.1⟩

/-- **`C^r` extension across a polyhedral cone.** A map `C^r` (`r : ℕ∞`) within
`C ∩ U`, `C = {y | ∀ j ∈ s, 0 ≤ ℓ j y}` and `U` open, is the restriction of a map `C^r` on an open
set containing `C ∩ U`; `exists_forall_contDiffOn_extension_polyhedralCone` gives one map for
every order. The relative version applies whenever the trace of `U` on `C` is open in `C`. -/
lemma ContDiffOn.exists_isOpen_contDiffOn_extension {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {s : Finset ι}
    {ℓ : ι → E →L[ℝ] ℝ} {r : ℕ∞} {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ r f ({y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U)) :
    ∃ W, IsOpen W ∧ {y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U ⊆ W ∧
      ∃ G : E → F, ContDiffOn ℝ r G W ∧ EqOn G f ({y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U) := by
  exact hf.exists_isOpen_contDiffOn_extension_of_isOpen_preimage
    (hU.preimage continuous_subtype_val)

/-- Local extension on a relatively open part of a polyhedral cone. -/
lemma ContDiffOn.exists_contDiffOn_extension_of_isOpen_preimage
    {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]
    {ℓ : ι → E →L[ℝ] ℝ} {r : ℕ∞} {U : Set E}
    (hU : IsOpen ({y | ∀ j, 0 ≤ ℓ j y} ↓∩ U)) {f : E → F}
    (hf : ContDiffOn ℝ r f ({y | ∀ j, 0 ≤ ℓ j y} ∩ U)) {x₀ : E}
    (hx₀ : x₀ ∈ {y | ∀ j, 0 ≤ ℓ j y} ∩ U) :
    ∃ V ∈ 𝓝 x₀, ∃ G : E → F, ContDiffOn ℝ r G V ∧ EqOn G f ({y | ∀ j, 0 ≤ ℓ j y} ∩ V) := by
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
  rw [← Subtype.preimage_coe_eq_preimage_coe_iff.mp hVU] at hf hx₀
  obtain ⟨G, hGf, hG⟩ := exists_forall_contDiffOn_extension_polyhedralCone Finset.univ ℓ f
  obtain ⟨W, hW, hsub, hGW⟩ := hG r V hV
    (hf.mono fun y hy ↦ ⟨fun j ↦ hy.1 j (Finset.mem_univ j), hy.2⟩)
  exact ⟨W, hW.mem_nhds (hsub ⟨fun j _ ↦ hx₀.1 j, hx₀.2⟩), G, hGW,
    fun y hy ↦ hGf fun j _ ↦ hy.1 j⟩

/-- Extension across a polyhedral cone near a point: a map `C^r` (`r : ℕ∞`) within
`{y | ∀ j, 0 ≤ ℓ j y} ∩ U`, `U` open, is near each point of `{y | ∀ j, 0 ≤ ℓ j y} ∩ U` the
restriction of a map `C^r` on a neighbourhood. The local form of
`ContDiffOn.exists_isOpen_contDiffOn_extension`. -/
lemma ContDiffOn.exists_contDiffOn_extension {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]
    {ℓ : ι → E →L[ℝ] ℝ} {r : ℕ∞} {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ r f ({y | ∀ j, 0 ≤ ℓ j y} ∩ U)) {x₀ : E}
    (hx₀ : x₀ ∈ {y | ∀ j, 0 ≤ ℓ j y} ∩ U) :
    ∃ V ∈ 𝓝 x₀, ∃ G : E → F, ContDiffOn ℝ r G V ∧ EqOn G f ({y | ∀ j, 0 ≤ ℓ j y} ∩ V) := by
  exact hf.exists_contDiffOn_extension_of_isOpen_preimage
    (hU.preimage continuous_subtype_val) hx₀

/-- On a closed set `s`, if every map `C^n` on `s ∩ u`, `u` open, agrees on `s ∩ u` with a map
`C^n` on an open set containing `s ∩ u`, then a map is `C^n` within `s` at `x` iff it agrees near
`x` on `insert x s` with a map `C^n` at `x`. -/
lemma IsClosed.contDiffWithinAt_iff_exists_contDiffAt {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {s : Set E} (hs : IsClosed s) {n : ℕ} {f : E → F} {x : E}
    (H : ∀ u, IsOpen u → ContDiffOn 𝕜 n f (s ∩ u) →
      ∃ g w, IsOpen w ∧ s ∩ u ⊆ w ∧ ContDiffOn 𝕜 n g w ∧ EqOn g f (s ∩ u)) :
    ContDiffWithinAt 𝕜 n f s x ↔ ∃ g, f =ᶠ[𝓝[insert x s] x] g ∧ ContDiffAt 𝕜 n g x := by
  refine ⟨fun hf ↦ ?_, fun ⟨g, hfg, hg⟩ ↦ hg.contDiffWithinAt.congr_of_eventuallyEq_insert hfg⟩
  by_cases hx : x ∈ s
  · obtain ⟨u, hu, hxu, hfu⟩ := hf.contDiffOn' le_rfl (by simp)
    rw [insert_eq_of_mem hx] at hfu ⊢
    obtain ⟨g, w, hw, hsw, hg, hgf⟩ := H u hu hfu
    exact ⟨g, mem_of_superset (inter_mem_nhdsWithin s (hu.mem_nhds hxu)) fun y hy ↦ (hgf hy).symm,
      hg.contDiffAt (hw.mem_nhds (hsw ⟨hx, hxu⟩))⟩
  · refine ⟨fun _ ↦ f x, mem_nhdsWithin.2 ⟨sᶜ, hs.isOpen_compl, hx, fun y hy ↦ ?_⟩,
      contDiffAt_const⟩
    rcases hy.2 with rfl | hys
    · rfl
    · exact absurd hys hy.1

/-- **`C^r` within a polyhedral cone is the restriction of a `C^r` map.** A map is `C^r`
(`r : ℕ∞`) within `C = {y | ∀ j ∈ s, 0 ≤ ℓ j y}` at `x` iff it agrees near `x` on `insert x C`
with a map `C^r` at `x`; the form of `analyticWithinAt_iff_exists_analyticAt`. At `r = ∞` the
orders are served by neighbourhoods that may shrink with the order, and the one extension of
`exists_forall_contDiffOn_extension_polyhedralCone` serves them all. This is the `C^r` counterpart,
for every `r : ℕ∞`, of the analytic form, the only one in Mathlib. The ranges of
`modelWithCornersEuclideanHalfSpace`, `modelWithCornersEuclideanQuadrant` and their products are
such cones. -/
lemma contDiffWithinAt_polyhedralCone_iff_exists_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} {s : Finset ι} {ℓ : ι → E →L[ℝ] ℝ} {r : ℕ∞} {f : E → F} {x : E} :
    ContDiffWithinAt ℝ r f {y | ∀ j ∈ s, 0 ≤ ℓ j y} x ↔
      ∃ g, f =ᶠ[𝓝[insert x {y | ∀ j ∈ s, 0 ≤ ℓ j y}] x] g ∧ ContDiffAt ℝ r g x := by
  refine ⟨fun hf ↦ ?_, fun ⟨g, hfg, hg⟩ ↦ hg.contDiffWithinAt.congr_of_eventuallyEq_insert hfg⟩
  by_cases hx : x ∈ {y | ∀ j ∈ s, 0 ≤ ℓ j y}
  · obtain ⟨G, hGf, hG⟩ := exists_forall_contDiffOn_extension_polyhedralCone s ℓ f
    refine ⟨G, ?_, contDiffWithinAt_univ.1 ?_⟩
    · rw [insert_eq_of_mem hx]
      exact eventually_nhdsWithin_of_forall fun y hy ↦ (hGf hy).symm
    rw [contDiffWithinAt_iff_forall_nat_le]
    intro m hm
    obtain ⟨u, hu, hxu, hfu⟩ := (hf.of_le (mod_cast hm : ((m : ℕ∞) : ℕ∞ω) ≤ r)).contDiffOn'
      le_rfl (by simp)
    rw [insert_eq_of_mem hx] at hfu
    obtain ⟨W, hW, hsub, hGW⟩ := hG m u hu hfu
    exact ((hGW x (hsub ⟨hx, hxu⟩)).contDiffAt (hW.mem_nhds (hsub ⟨hx, hxu⟩))).contDiffWithinAt
  · refine ⟨fun _ ↦ f x, mem_nhdsWithin.2 ⟨{y | ∀ j ∈ s, 0 ≤ ℓ j y}ᶜ, ?_, hx, fun y hy ↦ ?_⟩,
      contDiffAt_const⟩
    · simp only [ofPred_forall, isOpen_compl_iff]
      exact isClosed_biInter fun j _ ↦ isClosed_le continuous_const (ℓ j).continuous
    · rcases hy.2 with rfl | hys
      · rfl
      · exact absurd hys hy.1

/-- An analytic map within any set is near each point the restriction of a map analytic at that
point: the `C^ω` form of `analyticWithinAt_iff_exists_analyticAt`, with no hypothesis on the set.
-/
lemma contDiffWithinAt_omega_iff_exists_contDiffAt {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] {s : Set E} {f : E → F} {x : E} :
    ContDiffWithinAt 𝕜 ω f s x ↔ ∃ g, f =ᶠ[𝓝[insert x s] x] g ∧ ContDiffAt 𝕜 ω g x := by
  rw [contDiffWithinAt_omega_iff_analyticWithinAt, analyticWithinAt_iff_exists_analyticAt]
  refine exists_congr fun g ↦ and_congr_right fun _ ↦ ⟨fun h ↦ h.contDiffAt, fun h ↦ ?_⟩
  rw [← contDiffWithinAt_univ, contDiffWithinAt_omega_iff_analyticWithinAt,
    analyticWithinAt_univ] at h
  exact h

/-- Maps that agree on a set of unique differentiability have the same derivatives within it; at a
point where one of them is `C^n`, these are its derivatives, to order `n`. So an extension of `f`
from `s` has the derivatives of `f` within `s` on `s`. -/
lemma Set.EqOn.iteratedFDerivWithin_eq_iteratedFDeriv {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f g : E → F} {s : Set E} {x : E} {n : ℕ∞ω} {k : ℕ} (hfg : EqOn f g s)
    (hs : UniqueDiffOn 𝕜 s) (hg : ContDiffAt 𝕜 n g x) (hx : x ∈ s) (hk : k ≤ n) :
    iteratedFDerivWithin 𝕜 k f s x = iteratedFDeriv 𝕜 k g x :=
  (iteratedFDerivWithin_congr hfg hx k).trans
    (_root_.iteratedFDerivWithin_eq_iteratedFDeriv hs (hg.of_le hk) hx)
