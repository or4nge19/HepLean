/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Analytic.TaylorCoefficients
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.Symmetric
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Taylor–Young expansion within a convex set

At a boundary point the Taylor polynomial formed from within derivatives gives the
Peano remainder.

## i. Overview

On a convex set with nonempty interior over real or complex scalars,
two germs have contact of order `k` exactly when their derivatives agree through order `k`.
Over other nontrivially normed fields the analytic expansion gives uniqueness without
a characteristic assumption. Recovering a Taylor sum by division requires `k ! ≠ 0`.

## ii. Key results

* `apply_zero_eq_zero_of_sum_pow_smul`
* `ContDiffAt.isBigO_sub_taylorSum_omega`
* `ContDiffAt.isLittleO_sub_taylorSum_of_minSmoothness`
* `ContDiffAt.iteratedFDeriv_eq_of_isLittleO_sub_of_minSmoothness`

## iii. Table of contents

- A. Taylor–Young expansion within a convex set

## iv. References

* `Mathlib.Analysis.Analytic.IteratedFDeriv`
* `Mathlib.Analysis.Analytic.Uniqueness`
* `Mathlib.Analysis.Asymptotics.Lemmas`
-/

/-!
## A. Taylor–Young expansion within a convex set
-/

@[expose] public section

open Filter Topology

namespace Asymptotics.IsLittleO

variable {𝕜 : Type*} [NormedField 𝕜] {F : Type*} [NormedAddCommGroup F] [Module 𝕜 F]
  [NormSMulClass 𝕜 F] {k : ℕ} {a : ℕ → F} {l : Filter 𝕜} [NeBot l]

/-- The constant term of a polynomial negligible to its own degree along a filter tending to `0`
vanishes. -/
lemma apply_zero_eq_zero_of_sum_pow_smul
    (hp : (fun t : 𝕜 => ∑ j ∈ Finset.range (k + 1), t ^ j • a j) =o[l] (fun t : 𝕜 => t ^ k))
    (hl : l ≤ 𝓝 (0 : 𝕜)) :
    a 0 = 0 :=
  tendsto_nhds_unique
    (((by fun_prop : Continuous fun t : 𝕜 => ∑ j ∈ Finset.range (k + 1), t ^ j • a j).tendsto'
      0 (a 0) (by simp [Finset.sum_range_succ'])).mono_left hl)
    ((isLittleO_one_iff 𝕜).1 (hp.trans_isBigO
      ((((continuous_pow k).tendsto (0 : 𝕜)).mono_left hl).isBigO_one (F := 𝕜))))

/-- A polynomial negligible to its own degree has zero coefficients. Any nontrivial filter
tending to zero through nonzero scalars suffices, in particular a one-sided neighbourhood. -/
lemma eq_zero_of_sum_pow_smul
    (hp : (fun t : 𝕜 => ∑ j ∈ Finset.range (k + 1), t ^ j • a j) =o[l] (fun t : 𝕜 => t ^ k))
    (hl : l ≤ 𝓝[≠] (0 : 𝕜)) :
    ∀ j ≤ k, a j = 0 := by
  induction k generalizing a with
  | zero =>
    intro j hj
    rw [Nat.le_zero.1 hj]
    exact hp.apply_zero_eq_zero_of_sum_pow_smul (hl.trans nhdsWithin_le_nhds)
  | succ k ihk =>
    have ha0 := hp.apply_zero_eq_zero_of_sum_pow_smul (hl.trans nhdsWithin_le_nhds)
    have hp' : (fun t : 𝕜 => t • ∑ i ∈ Finset.range (k + 1), t ^ i • a (i + 1)) =o[l]
        (fun t : 𝕜 => t ^ (k + 1)) :=
      hp.congr_left fun t => by
        rw [Finset.sum_range_succ', ha0, smul_zero, add_zero, Finset.smul_sum]
        simp [pow_succ', mul_smul]
    have hdiv : (fun t : 𝕜 => ∑ i ∈ Finset.range (k + 1), t ^ i • a (i + 1))
        =o[l] (fun t : 𝕜 => t ^ k) := by
      refine isLittleO_iff.2 fun ε hε => ?_
      filter_upwards [isLittleO_iff.1 hp' hε, hl self_mem_nhdsWithin] with t ht ht0
      rw [norm_smul, pow_succ', norm_mul] at ht
      exact le_of_mul_le_mul_left (ht.trans_eq (by ring)) (norm_pos_iff.2 ht0)
    rintro (_ | i) hi
    · exact ha0
    · exact ihk hdiv i (Nat.le_of_succ_le_succ hi)

end Asymptotics.IsLittleO

section Diagonal

open Filter Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A sum of homogeneous terms negligible to its own degree at `0` vanishes on every diagonal:
scaling along a ray reduces to the one-variable case. -/
lemma Asymptotics.IsLittleO.apply_const_eq_zero_of_sum_diagonal {k : ℕ}
    {p : ∀ j : ℕ, E [×j]→L[𝕜] F}
    (hp : (fun h : E => ∑ j ∈ Finset.range (k + 1), p j (fun _ => h)) =o[𝓝 0]
      (fun h : E => ‖h‖ ^ k)) (v : E) :
    ∀ j ≤ k, p j (fun _ => v) = 0 := by
  have hm : (fun t : 𝕜 => ∑ i ∈ Finset.range (k + 1), t ^ i • p i (fun _ => v)) =o[𝓝[≠] 0]
      (fun t : 𝕜 => t ^ k) :=
    ((hp.comp_tendsto (((continuous_id.smul continuous_const).tendsto' (0 : 𝕜) 0
      (zero_smul 𝕜 v)).mono_left nhdsWithin_le_nhds)).trans_isBigO
      (IsBigO.of_bound (‖v‖ ^ k) (Eventually.of_forall fun t => by
        simp [norm_smul, mul_pow, mul_comm]))).congr_left fun t => by
      simp [ContinuousMultilinearMap.map_smul_univ]
  exact hm.eq_zero_of_sum_pow_smul le_rfl

end Diagonal

section Convex

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [TopologicalSpace 𝕜]
  [OrderTopology 𝕜] [ContinuousSMul 𝕜 E] {s : Set E}

/-- The interior of a convex set with nonempty interior is dense in the set. -/
lemma Convex.subset_closure_interior (hs : Convex 𝕜 s) (hi : (interior s).Nonempty) :
    s ⊆ closure (interior s) :=
  hs.closure_interior_eq_closure_of_nonempty_interior hi ▸ subset_closure

end Convex

section Iteration

open Set Filter
open scoped Topology ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The right curry of the `(n + 1)`-st within derivative is the `n`-th within derivative of the
within derivative. -/
lemma curryRight_iteratedFDerivWithin_succ {f : E → F} {s : Set E} {x : E} {n : ℕ}
    (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ s) :
    (iteratedFDerivWithin 𝕜 (n + 1) f s x).curryRight =
      iteratedFDerivWithin 𝕜 n (fderivWithin 𝕜 f s) s x := by
  ext v w
  simp [ContinuousMultilinearMap.curryRight_apply, iteratedFDerivWithin_succ_apply_right hs hx]

end Iteration

open Asymptotics Filter
open scoped ContDiff Topology Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a set with dense interior at the centre, differentiating the Taylor remainder gives
the Taylor remainder of the within derivative. -/
lemma hasFDerivWithinAt_sub_taylorSum {f : E → F} {s : Set E} {x y : E} {k : ℕ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f s) (hs : UniqueDiffOn ℝ s)
    (hx : x ∈ s) (hxi : x ∈ closure (interior s)) (hy : y ∈ s) :
    HasFDerivWithinAt (fun z : E => f z -
        ∑ j ∈ Finset.range (k + 1 + 1),
          (j ! : ℝ)⁻¹ • iteratedFDerivWithin ℝ j f s x (fun _ => z - x))
      (fderivWithin ℝ f s y - ∑ i ∈ Finset.range (k + 1),
        (i ! : ℝ)⁻¹ • iteratedFDerivWithin ℝ i (fderivWithin ℝ f s) s x
          (fun _ => y - x)) s y := by
  have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) : HasFDerivAt
      (fun z : E => ((i + 1)! : ℝ)⁻¹ •
        iteratedFDerivWithin ℝ (i + 1) f s x (fun _ => z - x))
      ((i ! : ℝ)⁻¹ • iteratedFDerivWithin ℝ i (fderivWithin ℝ f s) s x
        (fun _ => y - x)) y := by
    rw [← curryRight_iteratedFDerivWithin_succ hs hx]
    simpa [Function.comp_def] using
      ((iteratedFDerivWithin ℝ (i + 1) f s x).hasFDerivAt_factorialInv_smul_diagonal
        (hf.domDomCongr_iteratedFDerivWithin_of_le hs
          (by rw [minSmoothness_of_isRCLikeNormedField]
              exact_mod_cast Nat.succ_le_succ (Finset.mem_range_succ_iff.mp hi)) hx hxi)
        (y - x)).comp y ((hasFDerivAt_id y).sub_const x)
  have hd := ((hf.differentiableOn (by simp)) y hy).hasFDerivWithinAt.sub
    ((HasFDerivAt.sum hterm).add_const (f x)).hasFDerivWithinAt
  convert hd using 1
  ext z
  rw [Finset.sum_range_succ']
  simp [iteratedFDerivWithin_zero_apply]

section Carrier

universe u v

/-- Taylor–Young on a convex domain with nonempty interior, with `F : Type (max u v)`: the
induction on the order replaces `F` by `E →L[ℝ] F`, which stays in this universe family. Use
`ContDiffWithinAt.isLittleO_sub_taylorSumWithin` instead. -/
lemma isLittleO_sub_taylorSumWithin_aux
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (k : ℕ) {F : Type (max u v)} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : E → F} {s : Set E} {x : E}, ContDiffOn ℝ k f s → Convex ℝ s →
      (interior s).Nonempty → x ∈ s →
      (fun y : E => f y - ∑ j ∈ Finset.range (k + 1),
        (j ! : ℝ)⁻¹ • iteratedFDerivWithin ℝ j f s x (fun _ => y - x))
        =o[𝓝[s] x] (fun y : E => ‖y - x‖ ^ k) := by
  intro k
  induction k with
  | zero =>
    intro F _ _ f s x hf hs hi hx
    simpa [iteratedFDerivWithin_zero_apply, isLittleO_one_iff] using
      (hf.continuousOn x hx).tendsto.sub_const (f x)
  | succ k ih =>
    intro F _ _ f s x hf hs hi hx
    have hu := uniqueDiffOn_convex hs hi
    have hm := hs.isLittleO_pow_succ hx
      (fun y hy => hasFDerivWithinAt_sub_taylorSum hf hu hx (hs.subset_closure_interior hi hx) hy)
      (ih (hf.fderivWithin hu (by simp)) hs hi hx)
    have hzero : (∑ j ∈ Finset.range (k + 1 + 1),
        (j ! : ℝ)⁻¹ • iteratedFDerivWithin ℝ j f s x (fun _ => (0 : E))) = f x := by
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
        rw [ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (i + 1)) rfl, smul_zero]]
      simp [iteratedFDerivWithin_zero_apply]
    simpa only [hzero, sub_self, sub_zero] using hm

/-- Version of `ContDiffWithinAt.isLittleO_sub_taylorSumWithin` for `ContDiffOn` over `ℝ`, with
`E : Type u` to name the universe of the transport to `isLittleO_sub_taylorSumWithin_aux`. Use
`ContDiffWithinAt.isLittleO_sub_taylorSumWithin` instead. -/
lemma isLittleO_sub_taylorSumWithin_ulift_aux
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} {x : E} {k : ℕ}
    (hf : ContDiffOn ℝ k f s) (hs : Convex ℝ s) (hi : (interior s).Nonempty) (hx : x ∈ s) :
    (fun y : E => f y - ∑ j ∈ Finset.range (k + 1),
      (j ! : ℝ)⁻¹ • iteratedFDerivWithin ℝ j f s x (fun _ => y - x))
      =o[𝓝[s] x] (fun y : E => ‖y - x‖ ^ k) := by
  -- Move `F` into the carrier's universe family, then pull the remainder back through `ulift`.
  set g : F ≃L[ℝ] ULift.{u} F := ContinuousLinearEquiv.ulift.symm
  have hm := isLittleO_sub_taylorSumWithin_aux k
    (hf.continuousLinearMap_comp (g : F →L[ℝ] ULift.{u} F)) hs hi hx
  refine ((g.symm.isBigO_comp _ _).trans_isLittleO hm).congr_left fun y => ?_
  simp [g.iteratedFDerivWithin_comp_left f (uniqueDiffOn_convex hs hi) hx]

end Carrier

/-- Taylor–Young on a convex domain with nonempty interior, over `ℝ`: regularity is needed only
at the centre. The `RCLike` statement is `ContDiffWithinAt.isLittleO_sub_taylorSumWithin`. -/
lemma ContDiffWithinAt.isLittleO_sub_taylorSumWithin_real
    {f : E → F} {s : Set E} {x : E} {k : ℕ}
    (hf : ContDiffWithinAt ℝ k f s x) (hs : Convex ℝ s)
    (hi : (interior s).Nonempty) (hx : x ∈ s) :
    (fun y : E => f y - ∑ j ∈ Finset.range (k + 1),
      (j ! : ℝ)⁻¹ • iteratedFDerivWithin ℝ j f s x (fun _ => y - x))
      =o[𝓝[s] x] (fun y : E => ‖y - x‖ ^ k) := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf.contDiffOn' le_rfl (by simp)
  rw [Set.insert_eq_of_mem hx] at hfU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  have hi' : (interior (s ∩ Metric.ball x r)).Nonempty := by
    obtain ⟨y, hyb, hys⟩ := mem_closure_iff.mp (hs.subset_closure_interior hi hx)
      (Metric.ball x r) Metric.isOpen_ball (Metric.mem_ball_self hr)
    exact ⟨y, by simpa only [interior_inter, Metric.isOpen_ball.interior_eq] using ⟨hys, hyb⟩⟩
  have hm := isLittleO_sub_taylorSumWithin_ulift_aux
    (hfU.mono fun y (hy : y ∈ s ∩ Metric.ball x r) => ⟨hy.1, hball hy.2⟩)
    (hs.inter (convex_ball x r)) hi' ⟨hx, Metric.mem_ball_self hr⟩
  simpa only [iteratedFDerivWithin_inter_open Metric.isOpen_ball (Metric.mem_ball_self hr),
    nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr))] using hm

/-- A polynomial in the increments, negligible to its own degree on a convex domain, vanishes on
every increment within the domain: the ray from `x` to `y` reduces to the one-variable case. -/
lemma Asymptotics.IsLittleO.apply_eq_zero_of_sum_diagonalWithin {k : ℕ}
    {p : ∀ j : ℕ, E [×j]→L[ℝ] F} {s : Set E} {x y : E}
    (hp : (fun y => ∑ j ∈ Finset.range (k + 1), p j (fun _ => y - x))
      =o[𝓝[s] x] (fun y => ‖y - x‖ ^ k))
    (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s) : ∀ j ≤ k, p j (fun _ => y - x) = 0 := by
  have ht : Tendsto (fun t : ℝ => x + t • (y - x)) (𝓝[>] (0 : ℝ)) (𝓝[s] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
        with t ht0 ht1
      exact hs.add_smul_sub_mem hx hy ⟨ht0.le, ht1.le⟩
  have hm : (fun t : ℝ => ∑ j ∈ Finset.range (k + 1), t ^ j • p j (fun _ => y - x))
      =o[𝓝[>] (0 : ℝ)] (fun t => t ^ k) :=
    ((hp.comp_tendsto ht).trans_isBigO (IsBigO.of_bound (‖y - x‖ ^ k)
      (Eventually.of_forall fun t => by simp [norm_smul, mul_pow, mul_comm]))).congr_left
      fun t => by simp [ContinuousMultilinearMap.map_smul_univ]
  exact hm.eq_zero_of_sum_pow_smul (nhdsWithin_mono _ fun t ht => ne_of_gt ht)

/-- A symmetric polynomial which is negligible to its own degree on a convex domain with
nonempty interior has zero coefficients, even when the centre is a boundary point. -/
lemma Asymptotics.IsLittleO.eq_zero_of_sum_diagonalWithin {k : ℕ}
    {p : ∀ j : ℕ, E [×j]→L[ℝ] F} {s : Set E} {x : E}
    (hp : (fun y => ∑ j ∈ Finset.range (k + 1), p j (fun _ => y - x))
      =o[𝓝[s] x] (fun y => ‖y - x‖ ^ k))
    (hs : Convex ℝ s) (hi : (interior s).Nonempty) (hx : x ∈ s)
    (hsym : ∀ j ≤ k, (p j).IsSymmetric) : ∀ j ≤ k, p j = 0 := by
  obtain ⟨y, hy⟩ := hi
  intro j hj
  refine (hsym j hj).eq_zero_of_eventually_apply_const_eq_zero
    (Nat.cast_ne_zero.2 j.factorial_ne_zero) (x := y - x) ?_
  filter_upwards [((continuous_const.add continuous_id).tendsto' (y - x) y
      (add_sub_cancel x y)).eventually (isOpen_interior.mem_nhds hy)] with v hv
  simpa using hp.apply_eq_zero_of_sum_diagonalWithin hs hx (interior_subset hv) j hj

/-- Within derivatives are determined by contact on a convex domain, including at its boundary,
over `ℝ`. The `RCLike` statement is `ContDiffWithinAt.iteratedFDerivWithin_eq_of_isLittleO_sub`. -/
lemma ContDiffWithinAt.iteratedFDerivWithin_eq_of_isLittleO_sub_real
    {f g : E → F} {s : Set E} {x : E} {k : ℕ}
    (hf : ContDiffWithinAt ℝ k f s x) (hg : ContDiffWithinAt ℝ k g s x)
    (hs : Convex ℝ s) (hi : (interior s).Nonempty) (hx : x ∈ s)
    (hfg : (fun y => f y - g y) =o[𝓝[s] x] (fun y => ‖y - x‖ ^ k)) :
    ∀ j ≤ k, iteratedFDerivWithin ℝ j f s x = iteratedFDerivWithin ℝ j g s x := by
  have hu := uniqueDiffOn_convex hs hi
  have hxi := hs.subset_closure_interior hi hx
  have hp : (fun y => ∑ j ∈ Finset.range (k + 1),
      ((j ! : ℝ)⁻¹ • (iteratedFDerivWithin ℝ j f s x - iteratedFDerivWithin ℝ j g s x))
        (fun _ => y - x)) =o[𝓝[s] x] (fun y => ‖y - x‖ ^ k) := by
    refine (hfg.sub ((hf.isLittleO_sub_taylorSumWithin_real hs hi hx).sub
      (hg.isLittleO_sub_taylorSumWithin_real hs hi hx))).congr_left fun y => ?_
    simp only [smul_apply, sub_apply, smul_sub, Finset.sum_sub_distrib]
    abel
  have hsym (j : ℕ) (hj : j ≤ k) : ((j ! : ℝ)⁻¹ •
      (iteratedFDerivWithin ℝ j f s x - iteratedFDerivWithin ℝ j g s x)).IsSymmetric :=
    (ContinuousMultilinearMap.IsSymmetric.sub
      (hf.domDomCongr_iteratedFDerivWithin_of_le (j := j) hu
        (by rw [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast hj) hx hxi)
      (hg.domDomCongr_iteratedFDerivWithin_of_le (j := j) hu
        (by rw [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast hj) hx hxi)).smul _
  intro j hj
  exact sub_eq_zero.mp ((smul_eq_zero.mp
    (hp.eq_zero_of_sum_diagonalWithin hs hi hx hsym j hj)).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)))

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Taylor–Young at a boundary point. On a convex domain with nonempty interior, the within
Taylor polynomial of a `C^k` function has remainder `o(‖y - x‖ ^ k)`. Regularity is local at
`x`. -/
lemma ContDiffWithinAt.isLittleO_sub_taylorSumWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {s : Set E} {x : E} {k : ℕ}
    (hf : ContDiffWithinAt 𝕜 k f s x) (hs : Convex ℝ s)
    (hi : (interior s).Nonempty) (hx : x ∈ s) :
    (fun y : E => f y - ∑ j ∈ Finset.range (k + 1),
      (j ! : 𝕜)⁻¹ • iteratedFDerivWithin 𝕜 j f s x (fun _ => y - x))
      =o[𝓝[s] x] (fun y : E => ‖y - x‖ ^ k) := by
  let : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) (v : Fin j → E) :
      (j ! : 𝕜)⁻¹ • iteratedFDerivWithin 𝕜 j f s x v =
        (j ! : ℝ)⁻¹ • iteratedFDerivWithin ℝ j f s x v := by
    rw [← ((ContDiffWithinAt.restrictScalars_iteratedFDerivWithin_eventuallyEq (𝕜 := ℝ)
      (hf.of_le (Nat.cast_le.mpr (Finset.mem_range_succ_iff.mp hj))) (uniqueDiffOn_convex hs hi)
        hx).eq_of_nhdsWithin hx :
      (iteratedFDerivWithin 𝕜 j f s x).restrictScalars ℝ = iteratedFDerivWithin ℝ j f s x),
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    norm_num
  convert (hf.restrict_scalars ℝ).isLittleO_sub_taylorSumWithin_real hs hi hx using 1
  ext y
  rw [Finset.sum_congr rfl fun j hj => hterm j hj (fun _ => y - x)]

/-- Multivariate Taylor–Young expansion: a function `C^k` at `x` differs from its order-`k`
Taylor polynomial by `o(‖h‖ ^ k)`. Mathlib's `taylor_isLittleO` is the one-dimensional case. -/
lemma ContDiffAt.isLittleO_sub_taylorSum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {x : E} {k : ℕ} (hf : ContDiffAt 𝕜 k f x) :
    (fun h : E => f (x + h) -
        ∑ j ∈ Finset.range (k + 1), (j ! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 j f x (fun _ => h))
      =o[𝓝 0] (fun h : E => ‖h‖ ^ k) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have hm := hf.isLittleO_sub_taylorSumWithin convex_univ (by simp) (Set.mem_univ x)
  simp only [nhdsWithin_univ, iteratedFDerivWithin_univ] at hm
  simpa [Function.comp_def] using
    hm.comp_tendsto ((continuous_const.add continuous_id).tendsto' (0 : E) x (add_zero x))

/-- Contact on a convex domain determines every within derivative through the contact order. -/
lemma ContDiffWithinAt.iteratedFDerivWithin_eq_of_isLittleO_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f g : E → F} {s : Set E} {x : E} {k : ℕ}
    (hf : ContDiffWithinAt 𝕜 k f s x) (hg : ContDiffWithinAt 𝕜 k g s x)
    (hs : Convex ℝ s) (hi : (interior s).Nonempty) (hx : x ∈ s)
    (hfg : (fun y => f y - g y) =o[𝓝[s] x] (fun y => ‖y - x‖ ^ k)) :
    ∀ j ≤ k, iteratedFDerivWithin 𝕜 j f s x = iteratedFDerivWithin 𝕜 j g s x := by
  let : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  have hr := (hf.restrict_scalars ℝ).iteratedFDerivWithin_eq_of_isLittleO_sub_real
    (hg.restrict_scalars ℝ) hs hi hx hfg
  intro j hj
  have hjk : (j : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hj
  have hF := ((hf.of_le hjk).restrictScalars_iteratedFDerivWithin_eventuallyEq
    (𝕜 := ℝ) (uniqueDiffOn_convex hs hi) hx).eq_of_nhdsWithin hx
  have hG := ((hg.of_le hjk).restrictScalars_iteratedFDerivWithin_eventuallyEq
    (𝕜 := ℝ) (uniqueDiffOn_convex hs hi) hx).eq_of_nhdsWithin hx
  ext v
  exact congrArg (fun m : E [×j]→L[ℝ] F => m v) (hF.trans ((hr j hj).trans hG.symm))

/-- Bourbaki's contact criterion, including corners. Two locally `C^k` functions have order-`k`
contact precisely when their within derivatives agree through degree `k`. -/
lemma ContDiffWithinAt.isLittleO_sub_iff_iteratedFDerivWithin_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f g : E → F} {s : Set E} {x : E} {k : ℕ}
    (hf : ContDiffWithinAt 𝕜 k f s x) (hg : ContDiffWithinAt 𝕜 k g s x)
    (hs : Convex ℝ s) (hi : (interior s).Nonempty) (hx : x ∈ s) :
    (fun y => f y - g y) =o[𝓝[s] x] (fun y => ‖y - x‖ ^ k) ↔
      ∀ j ≤ k, iteratedFDerivWithin 𝕜 j f s x = iteratedFDerivWithin 𝕜 j g s x := by
  refine ⟨hf.iteratedFDerivWithin_eq_of_isLittleO_sub hg hs hi hx, fun h => ?_⟩
  refine ((hf.isLittleO_sub_taylorSumWithin hs hi hx).sub
    (hg.isLittleO_sub_taylorSumWithin hs hi hx)).congr_left fun y => ?_
  rw [Finset.sum_congr (s₁ := Finset.range (k + 1)) rfl
    (fun j hj => congrArg (fun m : E [×j]→L[𝕜] F => (j ! : 𝕜)⁻¹ • m (fun _ => y - x))
      (h j (Finset.mem_range_succ_iff.mp hj)))]
  abel

/-- Uniqueness of the Taylor expansion. Two functions that are `C^k` at `x` and agree to order
`k` there have the same iterated derivatives at `x` up to order `k`. -/
lemma ContDiffAt.iteratedFDeriv_eq_of_isLittleO_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f g : E → F} {x : E} {k : ℕ} (hf : ContDiffAt 𝕜 k f x) (hg : ContDiffAt 𝕜 k g x)
    (hfg : (fun h : E => f (x + h) - g (x + h)) =o[𝓝 0] (fun h : E => ‖h‖ ^ k)) :
    ∀ j ≤ k, iteratedFDeriv 𝕜 j f x = iteratedFDeriv 𝕜 j g x := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have hp : (fun y => f y - g y) =o[𝓝[Set.univ] x] (fun y => ‖y - x‖ ^ k) := by
    simpa [Function.comp_def] using
      hfg.comp_tendsto ((continuous_id.sub continuous_const).tendsto' x (0 : E) (sub_self x))
  simpa only [iteratedFDerivWithin_univ] using
    hf.iteratedFDerivWithin_eq_of_isLittleO_sub hg convex_univ (by simp) (Set.mem_univ x) hp

/-- A function `C^k` at `x` with `f (x + h) = o(‖h‖ ^ k)` has vanishing iterated derivatives at
`x` up to order `k`. -/
lemma ContDiffAt.iteratedFDeriv_eq_zero_of_isLittleO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    {k : ℕ} (hf : ContDiffAt 𝕜 k f x)
    (hfo : (fun h : E => f (x + h)) =o[𝓝 0] (fun h : E => ‖h‖ ^ k)) :
    ∀ j ≤ k, iteratedFDeriv 𝕜 j f x = 0 := by
  intro j hj
  rw [hf.iteratedFDeriv_eq_of_isLittleO_sub (g := fun _ => (0 : F)) contDiffAt_const
    (by simpa using hfo) j hj, iteratedFDeriv_fun_zero, Pi.zero_apply]

/-- The derivative of a smooth little-o: if `f` is `C^(k + 1)` at `x` and
`f (x + h) = o(‖h‖ ^ (k + 1))`, then `fderiv 𝕜 f (x + h) = o(‖h‖ ^ k)`. -/
lemma ContDiffAt.isLittleO_fderiv_of_isLittleO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    {k : ℕ} (hf : ContDiffAt 𝕜 (k + 1) f x)
    (hfo : (fun h : E => f (x + h)) =o[𝓝 0] (fun h : E => ‖h‖ ^ (k + 1))) :
    (fun h : E => fderiv 𝕜 f (x + h)) =o[𝓝 0] (fun h : E => ‖h‖ ^ k) := by
  have hzero := hf.iteratedFDeriv_eq_zero_of_isLittleO hfo
  have hDzero (j : ℕ) (hj : j ≤ k) : iteratedFDeriv 𝕜 j (fderiv 𝕜 f) x = 0 := by
    simpa only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      LinearIsometryEquiv.map_eq_zero_iff] using hzero (j + 1) (Nat.add_le_add_right hj 1)
  refine (hf.fderiv_right le_rfl).isLittleO_sub_taylorSum.congr_left fun h => ?_
  rw [Finset.sum_eq_zero fun j hj => by
    rw [hDzero j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    simp, sub_zero]

end RCLike

section minSmoothness

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Taylor–Young for `C^ω` germs, with the sharper remainder `O(‖h‖ ^ (k + 1))`, over any
nontrivially normed field in which `k !` is invertible. -/
lemma ContDiffAt.isBigO_sub_taylorSum_omega {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 ω f x) {k : ℕ} (hk : (k ! : 𝕜) ≠ 0) :
    (fun h : E => f (x + h) -
        ∑ j ∈ Finset.range (k + 1), (j ! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 j f x (fun _ => h))
      =O[𝓝 0] (fun h : E => ‖h‖ ^ (k + 1)) := by
  obtain ⟨p, hp⟩ := hf.analyticAt
  refine (hp.isBigO_sub_partialSum_pow (k + 1)).congr_left fun h => ?_
  refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial (Finset.mem_range_succ_iff.1 hj)
  have hj : (j ! : 𝕜) ≠ 0 := fun h0 => hk (by rw [hm, Nat.cast_mul, h0, zero_mul])
  rw [← hp.factorial_smul hf, ← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀ hj]

/-- Taylor–Young at the regularity `minSmoothness 𝕜 k`: for `C^k` germs over `ℝ` or `ℂ` and
`C^ω` germs otherwise, over any nontrivially normed field in which `k !` is invertible. -/
lemma ContDiffAt.isLittleO_sub_taylorSum_of_minSmoothness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    {k : ℕ} {n : ℕ∞ω} (hf : ContDiffAt 𝕜 n f x) (hn : minSmoothness 𝕜 k ≤ n)
    (hk : (k ! : 𝕜) ≠ 0) :
    (fun h : E => f (x + h) -
        ∑ j ∈ Finset.range (k + 1), (j ! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 j f x (fun _ => h))
      =o[𝓝 0] (fun h : E => ‖h‖ ^ k) := by
  by_cases hRC : IsRCLikeNormedField 𝕜
  · let _ := IsRCLikeNormedField.rclike 𝕜
    rw [minSmoothness_of_isRCLikeNormedField] at hn
    exact (hf.of_le hn).isLittleO_sub_taylorSum
  · have hn := (eq_omega_of_minSmoothness_le 𝕜 hRC hn).ge
    exact ((hf.of_le hn).isBigO_sub_taylorSum_omega hk).trans_isLittleO
      (isLittleO_norm_pow_norm_pow k.lt_succ_self)

/-- Uniqueness of the Taylor expansion at the regularity `minSmoothness 𝕜 k`, over any
nontrivially normed field and in every characteristic: germs with order-`k` contact have the same
iterated derivatives through order `k`. For `C^ω` germs take `hn := le_top`. -/
lemma ContDiffAt.iteratedFDeriv_eq_of_isLittleO_sub_of_minSmoothness {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f g : E → F} {x : E} {k : ℕ} {n : ℕ∞ω} (hf : ContDiffAt 𝕜 n f x)
    (hg : ContDiffAt 𝕜 n g x) (hn : minSmoothness 𝕜 k ≤ n)
    (hfg : (fun h : E => f (x + h) - g (x + h)) =o[𝓝 0] (fun h : E => ‖h‖ ^ k)) :
    ∀ j ≤ k, iteratedFDeriv 𝕜 j f x = iteratedFDeriv 𝕜 j g x := by
  by_cases hRC : IsRCLikeNormedField 𝕜
  · let _ := IsRCLikeNormedField.rclike 𝕜
    rw [minSmoothness_of_isRCLikeNormedField] at hn
    exact (hf.of_le hn).iteratedFDeriv_eq_of_isLittleO_sub (hg.of_le hn) hfg
  have hn := (eq_omega_of_minSmoothness_le 𝕜 hRC hn).ge
  have hu : ContDiffAt 𝕜 ω (f - g) x := (hf.of_le hn).sub (hg.of_le hn)
  obtain ⟨q, hq⟩ := hu.analyticAt
  have hP : (fun h : E => ∑ i ∈ Finset.range (k + 1), q i (fun _ => h)) =o[𝓝 0]
      (fun h : E => ‖h‖ ^ k) :=
    (hfg.sub ((hq.isBigO_sub_partialSum_pow (k + 1)).trans_isLittleO
      (isLittleO_norm_pow_norm_pow k.lt_succ_self))).congr_left fun h => by
        simp [FormalMultilinearSeries.partialSum]
  intro j hj
  have hdiag : (fun y : E => q j (fun _ => y)) = 0 :=
    funext fun v => hP.apply_const_eq_zero_of_sum_diagonal v j hj
  rw [← sub_eq_zero, ← iteratedFDeriv_sub_apply (hf.of_le (hn.trans' le_top))
    (hg.of_le (hn.trans' le_top))]
  ext v
  rw [hq.iteratedFDeriv_eq_sum hu, ← (q j).iteratedFDeriv_comp_diagonal 0 v, hdiag]
  simp

end minSmoothness
