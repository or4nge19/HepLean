/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Convex
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Analytic.IteratedFDeriv

/-!
# Taylor's theorem for a Taylor series on a convex set

Let `f` have a Taylor series `p` up to order `n : ℕ` on a convex set `s`
(`HasFTaylorSeriesUpToOn n f p s`), and let `x, y ∈ s` with `p x k` symmetric for `k ≤ n`.

## i. Overview

Write
`T` for the Taylor polynomial of order `n` of the jet at `x`,
`T h = ∑ j ≤ n, (j !)⁻¹ • p x j (h, …, h)`. If `‖p z n - p x n‖ ≤ C` on the segment `[x, y]`, then
for every `k ≤ n`
`‖p y k - D^k T (y - x)‖ ≤ C * ‖y - x‖ ^ (n - k)`.
At `k = 0` this is Taylor's formula with a mean-value remainder; the higher `k` are the same
statement for the derivatives, as Whitney's extension theorem uses it.

**Implementation notes**

Downward induction on `k`: the remainder `z ↦ p z k - D^k T (z - x)` vanishes at `x` (the
derivatives of `T` at `0` are the symmetric `p x k`) and has derivative
`(p z (k + 1) - D^(k + 1) T (z - x)).curryLeft` within the segment, bounded by the previous step;
the mean value inequality on the segment closes the step. The top case uses that `D^n T` is the
constant `p x n`.

## ii. Key results

* `HasFTaylorSeriesUpToOn.norm_sub_iteratedFDeriv_partialSum_le`: the estimate above.
* `ContDiffOn.norm_iteratedFDeriv_le_of_flat`: its form for a map flat to order `n` at `x`.

The estimate beats Mathlib's `map_add_eq_sum_add_integral_iteratedFDeriv` (integral remainder,
complete target, a map `C^(n+1)` near the segment) by needing only a Taylor series of order `n`
within a convex set, with no completeness, interior or finite dimension.

## iii. Table of contents

- A. Taylor's theorem for a Taylor series on a convex set

## iv. References

* `Mathlib.Analysis.Calculus.MeanValue`
* `Mathlib.Analysis.Normed.Module.Convex`
-/

/-!
## A. Taylor's theorem for a Taylor series on a convex set
-/

public section

open Set
open scoped Nat ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- At a point where a map is `C^n`, the `m`-th derivative, `m < n`, has the curried
`(m + 1)`-th derivative as derivative. -/
lemma ContDiffAt.hasFDerivAt_iteratedFDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] {f : E' → F'} {x : E'} {n : ℕ∞ω} {m : ℕ} (hf : ContDiffAt 𝕜 n f x)
    (hm : m < n) :
    HasFDerivAt (iteratedFDeriv 𝕜 m f) (iteratedFDeriv 𝕜 (m + 1) f x).curryLeft x := by
  convert (hf.differentiableAt_iteratedFDeriv hm).hasFDerivAt using 1
  ext u v
  rw [ContinuousMultilinearMap.curryLeft_apply, iteratedFDeriv_succ_apply_left, Fin.cons_zero,
    Fin.tail_cons]

/-- **Taylor's theorem on a convex set**, for the derivatives of every order up to `n`. -/
lemma HasFTaylorSeriesUpToOn.norm_sub_iteratedFDeriv_partialSum_le {s : Set E} {n : ℕ}
    {f : E → F} {p : E → FormalMultilinearSeries ℝ E F} (hf : HasFTaylorSeriesUpToOn n f p s)
    (hs : Convex ℝ s) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hp : ∀ k ≤ n, ∀ σ : Equiv.Perm (Fin k), (p x k).domDomCongr σ = p x k) {C : ℝ}
    (hC : ∀ z ∈ segment ℝ x y, ‖p z n - p x n‖ ≤ C) {k : ℕ} (hk : k ≤ n) :
    ‖p y k - iteratedFDeriv ℝ k
      (FormalMultilinearSeries.partialSum (fun j ↦ (j ! : ℝ)⁻¹ • p x j) (n + 1)) (y - x)‖ ≤
      C * ‖y - x‖ ^ (n - k) := by
  set T := FormalMultilinearSeries.partialSum (fun j ↦ (j ! : ℝ)⁻¹ • p x j) (n + 1) with hT
  have hTs : ContDiff ℝ ∞ T := FormalMultilinearSeries.contDiff_partialSum _ _
  have hseg : segment ℝ x y ⊆ s := hs.segment_subset hx hy
  have key : ∀ i k, k + i = n → ∀ y' ∈ segment ℝ x y,
      ‖p y' k - iteratedFDeriv ℝ k T (y' - x)‖ ≤ C * ‖y' - x‖ ^ i := by
    intro i
    induction i with
    | zero =>
      intro k hki y' hy'
      rw [add_zero] at hki
      rw [hki, hT, FormalMultilinearSeries.iteratedFDeriv_partialSum_factorial_succ _ n
        (hp n le_rfl), pow_zero, mul_one]
      exact hC y' hy'
    | succ i ih =>
      intro k hki y' hy'
      have hsub : segment ℝ x y' ⊆ segment ℝ x y :=
        (convex_segment x y).segment_subset (left_mem_segment ℝ x y) hy'
      have hderiv : ∀ z ∈ segment ℝ x y', HasFDerivWithinAt
          (fun z ↦ p z k - iteratedFDeriv ℝ k T (z - x))
          ((p z (k + 1) - iteratedFDeriv ℝ (k + 1) T (z - x)).curryLeft) (segment ℝ x y') z := by
        intro z hz
        have h1 := (hf.fderivWithin k (by exact_mod_cast (by omega : k < n)) z
          (hseg (hsub hz))).mono (hsub.trans hseg)
        have h2 : HasFDerivWithinAt (fun z ↦ iteratedFDeriv ℝ k T (z - x))
            (iteratedFDeriv ℝ (k + 1) T (z - x)).curryLeft (segment ℝ x y') z := by
          have h2' := ((hTs.contDiffAt (x := z - x)).hasFDerivAt_iteratedFDeriv
            (by exact_mod_cast ENat.natCast_lt_top k)).comp z ((hasFDerivAt_id z).sub_const x)
          rw [ContinuousLinearMap.comp_id] at h2'
          exact h2'.hasFDerivWithinAt
        convert h1.sub h2 using 1
        ext h v
        simp
      have hbound : ∀ z ∈ segment ℝ x y',
          ‖(p z (k + 1) - iteratedFDeriv ℝ (k + 1) T (z - x)).curryLeft‖ ≤
            C * ‖y' - x‖ ^ i := by
        intro z hz
        rw [ContinuousMultilinearMap.curryLeft_norm]
        refine (ih (k + 1) (by omega) z (hsub hz)).trans ?_
        have hC0 : 0 ≤ C := by simpa using hC x (left_mem_segment ℝ x y)
        gcongr
        exact norm_sub_le_of_mem_segment hz
      have h := (convex_segment x y').norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
        (left_mem_segment ℝ x y') (right_mem_segment ℝ x y')
      rw [sub_self, hT, FormalMultilinearSeries.iteratedFDeriv_partialSum_factorial_zero _
        (by omega) (hp k (by omega)), sub_self, sub_zero] at h
      calc _ ≤ C * ‖y' - x‖ ^ i * ‖y' - x‖ := h
        _ = C * ‖y' - x‖ ^ (i + 1) := by ring
  exact key (n - k) k (by omega) y (right_mem_segment ℝ x y)

/-- A map `C^n` on an open convex set `s` and **flat** to order `n` at `x ∈ s` (its derivatives of
order at most `n` vanish at `x`) satisfies `‖D^k f z‖ ≤ C * ‖z - x‖ ^ (n - k)` for `k ≤ n` and
`z ∈ s`, where `C` bounds `‖D^n f‖` on the segment `[x, z]`. -/
lemma ContDiffOn.norm_iteratedFDeriv_le_of_flat {s : Set E} {n k : ℕ} {f : E → F} {x z : E}
    {C : ℝ} (hf : ContDiffOn ℝ n f s) (hs : Convex ℝ s) (hso : IsOpen s) (hx : x ∈ s) (hz : z ∈ s)
    (hflat : ∀ j ≤ n, iteratedFDeriv ℝ j f x = 0)
    (hC : ∀ w ∈ segment ℝ x z, ‖iteratedFDeriv ℝ n f w‖ ≤ C) (hk : k ≤ n) :
    ‖iteratedFDeriv ℝ k f z‖ ≤ C * ‖z - x‖ ^ (n - k) := by
  have hpe : ∀ j, ∀ w ∈ s, ftaylorSeriesWithin ℝ f s w j = iteratedFDeriv ℝ j f w := fun j w hw ↦
    iteratedFDerivWithin_of_isOpen j hso hw
  have hpx : ∀ j ≤ n, ftaylorSeriesWithin ℝ f s x j = 0 := fun j hj ↦ by
    rw [hpe j x hx, hflat j hj]
  have hT : FormalMultilinearSeries.partialSum
      (fun j ↦ (j ! : ℝ)⁻¹ • ftaylorSeriesWithin ℝ f s x j) (n + 1) = 0 := by
    funext y
    simp only [FormalMultilinearSeries.partialSum, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hpx j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), smul_zero, zero_apply]
  have key := (hf.ftaylorSeriesWithin hso.uniqueDiffOn).norm_sub_iteratedFDeriv_partialSum_le hs
    hx hz (fun j hj σ ↦ by rw [hpx j hj]; rfl) (C := C) (fun w hw ↦ by
      rw [hpx n le_rfl, sub_zero, hpe n w (hs.segment_subset hx hz hw)]
      exact hC w hw) hk
  rwa [hT, iteratedFDeriv_zero, Pi.zero_apply, sub_zero, hpe k z hz] at key
