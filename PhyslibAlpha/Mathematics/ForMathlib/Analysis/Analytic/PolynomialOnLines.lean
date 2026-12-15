/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.CPolynomial
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Coefficients of a map that is polynomial on every line through a point

Let `f : X → Y` restrict to every line through `x₀` as a polynomial of degree `< N` with
coefficients `c m v`.

## i. Overview

Then any power series of `f` at `x₀` has degree-`m` term with diagonal `c m`
for `m < N`, and `0` beyond. Consequently, if `f` is analytic at `x₀`, each coefficient function
`c k` is the diagonal of a continuous `k`-linear map.

**Implementation notes**

Both descriptions are restricted to the line `t ↦ x₀ + t • v`, where
`p.compContinuousLinearMap (toSpanSingleton 𝕜 v)` and a finite power series agree by uniqueness of
one-variable power series. Neither completeness, finite dimension nor a characteristic hypothesis
enters; the field is nontrivially normed, hence infinite.

## ii. Key results

* `HasFPowerSeriesAt.apply_diagonal_of_eq_sum_pow_smul`: the diagonal of the degree-`m` term of a
  power series of `f` at `x₀` is `c m`.
* `AnalyticAt.exists_continuousMultilinearMap_diagonal`: each `c k` is the diagonal of a
  continuous `k`-linear map.

## iii. Table of contents

- A. Coefficients of a map that is polynomial on every line through a point

## iv. References

* `Mathlib.Analysis.Analytic.CPolynomial`
* `Mathlib.Analysis.Analytic.Constructions`
* `Mathlib.Analysis.Analytic.Uniqueness`
-/

/-!
## A. Coefficients of a map that is polynomial on every line through a point
-/

@[expose] public section

open Finset
open scoped ENNReal Topology

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The diagonals of the coefficients of a power series are read off the restrictions to lines.
The hypothesis is an exact polynomial identity on every line through the centre. -/
lemma HasFPowerSeriesAt.apply_diagonal_of_eq_sum_pow_smul
    {f : X → Y} {p : FormalMultilinearSeries 𝕜 X Y} {x₀ : X} {c : ℕ → X → Y} {N : ℕ}
    (hf : HasFPowerSeriesAt f p x₀)
    (hpoly : ∀ (v : X) (t : 𝕜), f (x₀ + t • v) = ∑ m ∈ Finset.range N, t ^ m • c m v)
    (v : X) (m : ℕ) :
    p m (fun _ ↦ v) = if m < N then c m v else 0 := by
  classical
  obtain ⟨r, hr⟩ := hf
  have h0 : ContinuousLinearMap.toSpanSingleton 𝕜 v (0 : 𝕜) = 0 := by simp
  have hshift : HasFPowerSeriesOnBall (fun y ↦ f (x₀ + y)) p 0 r :=
    { r_le := hr.r_le
      r_pos := hr.r_pos
      hasSum := fun hy ↦ by simpa using hr.hasSum hy }
  have hline : HasFPowerSeriesAt (fun t : 𝕜 ↦ f (x₀ + t • v))
      (p.compContinuousLinearMap (ContinuousLinearMap.toSpanSingleton 𝕜 v)) 0 := by
    have h := hshift.hasFPowerSeriesAt
    rw [← h0] at h
    simpa [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply]
      using h.compContinuousLinearMap
  set q : FormalMultilinearSeries 𝕜 𝕜 Y := fun m ↦
    ContinuousMultilinearMap.mkPiRing 𝕜 (Fin m) (if m < N then c m v else 0) with hq
  have hqapply : ∀ (i : ℕ) (t : 𝕜), q i (fun _ : Fin i ↦ t)
      = t ^ i • (if i < N then c i v else 0) := by
    intro i t
    rw [hq]
    simp
  have hfin : HasFiniteFPowerSeriesOnBall (fun t : 𝕜 ↦ f (x₀ + t • v)) q 0 N ⊤ := by
    refine HasFiniteFPowerSeriesOnBall.mk' (fun i hi ↦ ?_) (by simp) (fun t _ ↦ ?_)
    · rw [hq]
      simp [Nat.not_lt.2 hi, ContinuousMultilinearMap.mkPiRing_zero]
    · rw [zero_add, hpoly v t]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [hqapply i t, ite_eq_left (Finset.mem_range.1 hi)]
  have hqeq : q = p.compContinuousLinearMap (ContinuousLinearMap.toSpanSingleton 𝕜 v) :=
    hfin.toHasFPowerSeriesOnBall.hasFPowerSeriesAt.eq_formalMultilinearSeries hline
  have key := congrArg (fun a : FormalMultilinearSeries 𝕜 𝕜 Y ↦ a m fun _ : Fin m ↦ (1 : 𝕜)) hqeq
  simp only [hqapply m 1, one_pow, one_smul,
    FormalMultilinearSeries.compContinuousLinearMap_apply, Function.comp_def,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at key
  exact key.symm

/-- A map analytic at one point and polynomial on the lines through it has each coefficient
function realised as the diagonal of a continuous multilinear map. -/
lemma AnalyticAt.exists_continuousMultilinearMap_diagonal
    {f : X → Y} {x₀ : X} {c : ℕ → X → Y} {N k : ℕ} (hf : AnalyticAt 𝕜 f x₀)
    (hpoly : ∀ (v : X) (t : 𝕜), f (x₀ + t • v) = ∑ m ∈ Finset.range N, t ^ m • c m v)
    (hk : k < N) :
    ∃ p : ContinuousMultilinearMap 𝕜 (fun _ : Fin k ↦ X) Y, ∀ v, p (fun _ ↦ v) = c k v := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p k, fun v ↦ by simpa [hk] using hp.apply_diagonal_of_eq_sum_pow_smul hpoly v k⟩
