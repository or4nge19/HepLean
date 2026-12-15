/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullConvergence
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Einstein
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EinsteinLeviCivita
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.FutureCone
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.FinrankOne
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TimeOrientation

/-!
# Energy and convergence conditions

A covariant two-tensor `B` is nonnegative on the timelike cone if `B(v, v) ≥ 0` for every timelike
`v` (`0 < ⟪v, v⟫`).

## i. Overview

Applied to the Ricci curvature of the metric it is the *timelike convergence
condition*, to a stress-energy tensor `T` the *weak energy condition*, and to the trace-adjusted
tensor `T - (tr_g T / (n - 2)) g` the *strong energy condition*. The *null* conditions ask
`B(v, v) ≥ 0` on the null cone, and the *dominant energy condition* asks `T(u, v) ≥ 0` for timelike
`u`, `v` in one time cone (`0 < ⟪u, v⟫`), with no time orientation.

Timelike nonnegativity implies null nonnegativity in every signature: a null `k ≠ 0` has a vector
`w` with `⟪k, w⟫ > 0` by nondegeneracy, and `k + ε w` is timelike for small `ε > 0`. Einstein's
equation `G + Λ g = κ T` with `κ > 0` makes null convergence equivalent to the null energy
condition, for every `Λ` and in every dimension; outside dimension two, with `Λ = 0`, it makes
timelike convergence equivalent to the strong energy condition, and a positive cosmological
constant only helps. The convergence conditions are those of the metric: every Levi-Civita
connection has the Ricci curvature of the chosen one.

For a perfect fluid `T = (ρ + p) U♭ ⊗ U♭ - p g` with unit timelike velocity in a Lorentz vector
space of dimension `n ≥ 2`, the conditions read: null `ρ + p ≥ 0`; weak `ρ ≥ 0`, `ρ + p ≥ 0`;
dominant `ρ ≥ |p|`; and for `n ≥ 3` strong `ρ + p ≥ 0`, `(n - 3) ρ + (n - 1) p ≥ 0`. On a
manifold this fluid is O'Neill's `PseudoRiemannian.perfectFluid` of `-g`.

* `PseudoInnerProductSpace.NonnegOnTimelikeCone B`: `B(v, v) ≥ 0` for every timelike `v`.
* `PseudoInnerProductSpace.NonnegOnTimelikePairs B`: `B(u, v) ≥ 0` for timelike `u`, `v` in one
  time cone.
* `PseudoRiemannian.NullConvergence`, `PseudoRiemannian.TimelikeConvergence`: the convergence
  conditions on the Ricci curvature of the metric.
* `PseudoRiemannian.NullEnergyCondition`, `PseudoRiemannian.WeakEnergyCondition`,
  `PseudoRiemannian.StrongEnergyCondition`, `PseudoRiemannian.DominantEnergyCondition`: the
  energy conditions on a field of bilinear forms.

**Implementation notes**

The predicates are stated on any field of bilinear forms, in every dimension and signature, with
no time orientation; Hawking–Ellis (§4.3) take dimension four and a time-oriented Lorentzian
metric. The implication from timelike to null nonnegativity needs only nondegeneracy. Each
hypothesis is forced by a compiled countermodel in `Counterexample.EnergyCondition`: `-g` is
nonnegative on the null cone and not on the timelike cone (`not_nonnegOnTimelikeCone_neg`); at
`κ = 0` Einstein's equation says nothing about `T`
(`exists_satisfiesEinstein_zero_not_nullEnergyCondition`); in dimension two the trace reversal
fails (`not_timelikeConvergence_of_finrank_eq_two`); a negative cosmological constant breaks
timelike convergence in vacuum, de Sitter space in this `(+, -, …, -)` convention
(`not_timelikeConvergence_of_neg_cosmologicalConstant`); and the perfect-fluid criteria need
the dimension, the coindex and the normalization of `U`
(`nonnegOnNullCone_smulRight_sub_of_finrank_eq_one`,
`not_nonnegOnTimelikeCone_smulRight_sub_of_coindex_eq_two`,
`nonnegOnTimelikeCone_smulRight_sub_zero`). Positivity of the coupling, Einstein's equation and
timelike convergence are not hypotheses of Penrose's theorem, which uses null convergence only.
In dimension two `StrongEnergyCondition` reads Lean's `x / 0 = 0` and is the weak energy
condition.

## ii. Key results

* `PseudoInnerProductSpace.NonnegOnTimelikeCone.nonnegOnNullCone`: timelike implies null.
* `PseudoInnerProductSpace.nonnegOnTimelikeCone_iff_forall_isCausal`: timelike nonnegativity is
  nonnegativity on the causal vectors.
* `PseudoInnerProductSpace.nonnegOnTimelikePairs_iff_forall_mem_closedFutureCone`: the dominant
  energy condition is nonnegativity on all pairs of future causal vectors.
* `PseudoRiemannian.dominantEnergyCondition_iff_coneStructure`: the same criterion on the
  cones of any time orientation.
* `PseudoRiemannian.TimelikeConvergence.nullConvergence`,
  `PseudoRiemannian.timelikeConvergence_iff_forall_isCausal`.
* `PseudoRiemannian.nullConvergence_iff_nullEnergyCondition`: Einstein's equation on the null
  cone.
* `PseudoRiemannian.SatisfiesEinstein.ricci_apply_of_finrank_ne_two`,
  `PseudoRiemannian.timelikeConvergence_iff_of_satisfiesEinstein`,
  `PseudoRiemannian.timelikeConvergence_iff_strongEnergyCondition`,
  `PseudoRiemannian.StrongEnergyCondition.timelikeConvergence`: Einstein's equation on the
  timelike cone, with a cosmological constant.
* `PseudoRiemannian.DominantEnergyCondition.weakEnergyCondition`,
  `PseudoRiemannian.WeakEnergyCondition.nullEnergyCondition`.
* `PseudoRiemannian.nullConvergence_iff_of_isPseudoLeviCivitaConnection`,
  `PseudoRiemannian.timelikeConvergence_iff_of_isPseudoLeviCivitaConnection`: independence of the
  Levi-Civita connection.
* `PseudoInnerProductSpace.nonnegOnNullCone_smulRight_sub_iff`,
  `nonnegOnTimelikeCone_smulRight_sub_iff`, `nonnegOnTimelikePairs_smulRight_sub_iff`,
  `nonnegOnTimelikeCone_smulRight_sub_sub_iff`: the four conditions for a perfect fluid.
* `PseudoRiemannian.perfectFluid_negMetric`, `nullEnergyCondition_perfectFluid_iff`,
  `weakEnergyCondition_perfectFluid_iff`, `dominantEnergyCondition_perfectFluid_iff`,
  `strongEnergyCondition_perfectFluid_iff`: the same on a Lorentzian manifold.

## iii. Table of contents

- A. Energy and convergence conditions
- B. Perfect fluids
- C. Energy conditions
- D. Perfect fluids
- E. Convergence conditions
- F. Einstein's equation

## iv. References

* S. W. Hawking, G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University
  Press (1973), §4.3.
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Chapter 12.
-/

/-!
## A. Energy and convergence conditions
-/

public section

open Bundle Filter Module
open scoped Manifold ContDiff Topology

namespace PseudoInnerProductSpace

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [PseudoInnerProductSpace ℝ W] {B : W →L[ℝ] W →L[ℝ] ℝ}

/-- Nonnegativity of a covariant two-tensor on the timelike cone: `B(v, v) ≥ 0` for every timelike
`v`. Applied to stress-energy this is the weak energy condition, to Ricci curvature the timelike
convergence condition. -/
@[expose] def NonnegOnTimelikeCone (B : W →L[ℝ] W →L[ℝ] ℝ) : Prop :=
  ∀ v : W, IsTimelike v → 0 ≤ B v v

lemma nonnegOnTimelikeCone_iff : NonnegOnTimelikeCone B ↔ ∀ v : W, IsTimelike v → 0 ≤ B v v :=
  Iff.rfl

@[simp]
lemma nonnegOnTimelikeCone_zero : NonnegOnTimelikeCone (0 : W →L[ℝ] W →L[ℝ] ℝ) :=
  fun _ _ ↦ le_rfl

lemma NonnegOnTimelikeCone.add {B' : W →L[ℝ] W →L[ℝ] ℝ} (h : NonnegOnTimelikeCone B)
    (h' : NonnegOnTimelikeCone B') : NonnegOnTimelikeCone (B + B') :=
  fun v hv ↦ add_nonneg (h v hv) (h' v hv)

lemma NonnegOnTimelikeCone.smul (h : NonnegOnTimelikeCone B) {c : ℝ} (hc : 0 ≤ c) :
    NonnegOnTimelikeCone (c • B) :=
  fun v hv ↦ mul_nonneg hc (h v hv)

/-- The metric is nonnegative on the timelike cone. -/
lemma nonnegOnTimelikeCone_pseudoInnerSL :
    NonnegOnTimelikeCone (pseudoInnerSL : W →L[ℝ] W →L[ℝ] ℝ) :=
  fun _ hv ↦ le_of_lt hv

/-- **Timelike nonnegativity implies null nonnegativity**, in every signature: a nonzero null `v`
pairs positively with some `w`, and `v + ε w` is timelike for small `ε > 0`. -/
lemma NonnegOnTimelikeCone.nonnegOnNullCone (h : NonnegOnTimelikeCone B) :
    NonnegOnNullCone B := by
  intro v hv
  by_cases hv0 : v = 0
  · simp [hv0]
  obtain ⟨w, hw⟩ : ∃ w, 0 < pseudoInner ℝ v w := by
    by_contra hcon
    push Not at hcon
    refine hv0 (PseudoInnerProductSpace.pseudoInner_nondegenerate (𝕜 := ℝ) v fun w ↦ ?_)
    rw [pseudoInnerSL_apply]
    have h' := hcon (-w)
    rw [pseudoInner_neg_right, neg_nonpos] at h'
    exact le_antisymm (hcon w) h'
  have hexp (ε : ℝ) : B (v + ε • w) (v + ε • w) =
      B v v + ε * (B v w + B w v) + ε ^ 2 * B w w := by
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul]
    ring
  have hq (ε : ℝ) : pseudoInner ℝ (v + ε • w) (v + ε • w) =
      ε * (2 * pseudoInner ℝ v w + ε * pseudoInner ℝ w w) := by
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, hv, real_pseudoInner_comm v w]
    ring
  have hlim : Tendsto (fun ε : ℝ ↦ 2 * pseudoInner ℝ v w + ε * pseudoInner ℝ w w) (𝓝[>] 0)
      (𝓝 (2 * pseudoInner ℝ v w)) :=
    ((by fun_prop : Continuous fun ε : ℝ ↦ 2 * pseudoInner ℝ v w + ε * pseudoInner ℝ w w).tendsto'
      0 _ (by ring)).mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun ε : ℝ ↦ B v v + ε * (B v w + B w v) + ε ^ 2 * B w w) (𝓝[>] 0)
      (𝓝 (B v v)) :=
    ((by fun_prop : Continuous fun ε : ℝ ↦ B v v + ε * (B v w + B w v) + ε ^ 2 * B w w).tendsto'
      0 _ (by ring)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hB ?_
  filter_upwards [hlim.eventually_const_lt (by linarith : (0 : ℝ) < 2 * pseudoInner ℝ v w),
    self_mem_nhdsWithin] with ε hε hε0
  have ht : 0 < pseudoInner ℝ (v + ε • w) (v + ε • w) := by
    rw [hq]
    exact mul_pos hε0 hε
  rw [← hexp]
  exact h _ ht

/-- Timelike nonnegativity is nonnegativity on every causal vector. -/
lemma nonnegOnTimelikeCone_iff_forall_isCausal :
    NonnegOnTimelikeCone B ↔ ∀ v : W, IsCausal v → 0 ≤ B v v := by
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ h v ⟨hv.le, fun h0 ↦ by simp [h0, IsTimelike] at hv⟩⟩
  rcases hv.1.lt_or_eq with hlt | heq
  · exact h v hlt
  · exact h.nonnegOnNullCone v heq.symm

/-- Nonnegativity of a covariant two-tensor on pairs of timelike vectors in one time cone:
`B(u, v) ≥ 0` for timelike `u`, `v` with `0 < ⟪u, v⟫`. Applied to stress-energy this is the
dominant energy condition; no time orientation enters, and in a Lorentz vector space it is
nonnegativity on all pairs of future causal vectors
(`PseudoInnerProductSpace.nonnegOnTimelikePairs_iff_forall_mem_closedFutureCone`). -/
@[expose] def NonnegOnTimelikePairs (B : W →L[ℝ] W →L[ℝ] ℝ) : Prop :=
  ∀ u v : W, IsTimelike u → IsTimelike v → 0 < pseudoInner ℝ u v → 0 ≤ B u v

lemma nonnegOnTimelikePairs_iff : NonnegOnTimelikePairs B ↔
    ∀ u v : W, IsTimelike u → IsTimelike v → 0 < pseudoInner ℝ u v → 0 ≤ B u v :=
  Iff.rfl

/-- Nonnegativity on timelike pairs gives nonnegativity on the timelike cone. -/
lemma NonnegOnTimelikePairs.nonnegOnTimelikeCone (h : NonnegOnTimelikePairs B) :
    NonnegOnTimelikeCone B :=
  fun v hv ↦ h v v hv hv hv

/-- **The dominant energy condition in a time orientation**: in a Lorentz vector space,
nonnegativity on pairs of timelike vectors in one time cone is nonnegativity on all pairs of the
closed future cone of any timelike `τ`, that is on `0` and the future causal vectors. -/
lemma nonnegOnTimelikePairs_iff_forall_mem_closedFutureCone {τ : W} (hW : coindex W = 1)
    (hτ : IsTimelike τ) :
    NonnegOnTimelikePairs B ↔
      ∀ u ∈ closedFutureCone hW hτ, ∀ v ∈ closedFutureCone hW hτ, 0 ≤ B u v := by
  constructor
  · intro h u hu v hv
    have hexp (ε : ℝ) : B (u + ε • τ) (v + ε • τ) =
        B u v + ε * (B u τ + B τ v) + ε ^ 2 * B τ τ := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    have hB : Tendsto (fun ε : ℝ ↦ B u v + ε * (B u τ + B τ v) + ε ^ 2 * B τ τ) (𝓝[>] 0)
        (𝓝 (B u v)) :=
      ((by fun_prop : Continuous fun ε : ℝ ↦ B u v + ε * (B u τ + B τ v) + ε ^ 2 * B τ τ).tendsto'
        0 _ (by ring)).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hB ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hu' := (mem_futureTimelikeCone hW hτ).mp (add_smul_mem_futureTimelikeCone hW hτ hu hε)
    have hv' := (mem_futureTimelikeCone hW hτ).mp (add_smul_mem_futureTimelikeCone hW hτ hv hε)
    rw [← hexp]
    exact h _ _ hu'.1 hv'.1 (hu'.inner_pos_of_isFutureCausal hW hτ hv'.isFutureCausal)
  · intro h
    have key (u v : W) (hu : IsTimelike u) (hv : IsTimelike v) (huv : 0 < pseudoInner ℝ u v)
        (huτ : 0 < pseudoInner ℝ u τ) : 0 ≤ B u v := by
      have hvτ : 0 < pseudoInner ℝ v τ := by
        rcases (real_pseudoInner_comm v τ ▸ hτ.inner_ne_zero hW hv.isCausal).lt_or_gt with h' | h'
        · have hneg : IsFutureTimelike τ (-v) :=
            ⟨isTimelike_neg_iff.mpr hv, by rw [pseudoInner_neg_left]; linarith⟩
          have := IsFutureTimelike.inner_pos_of_isFutureCausal hW hτ ⟨hu, huτ⟩
            hneg.isFutureCausal
          rw [pseudoInner_neg_right] at this
          linarith
        · exact h'
      exact h u (futureTimelikeCone_subset_closedFutureCone hW hτ ⟨hu, huτ⟩) v
        (futureTimelikeCone_subset_closedFutureCone hW hτ ⟨hv, hvτ⟩)
    intro u v hu hv huv
    rcases (real_pseudoInner_comm u τ ▸ hτ.inner_ne_zero hW hu.isCausal).lt_or_gt with h' | h'
    · have := key (-u) (-v) (isTimelike_neg_iff.mpr hu) (isTimelike_neg_iff.mpr hv)
        (by rw [pseudoInner_neg_left, pseudoInner_neg_right, neg_neg]; exact huv)
        (by rw [pseudoInner_neg_left]; linarith)
      rwa [map_neg, map_neg, neg_apply, neg_neg] at this
    · exact key u v hu hv huv h'

/-!
## B. Perfect fluids

A perfect fluid with energy density `ρ`, pressure `p` and unit timelike velocity `U`, `⟪U, U⟫ = 1`,
is `T = (ρ + p) U♭ ⊗ U♭ - p g` in the `(+, -, …, -)` convention, `U♭ = ⟪U, ·⟫`; it is O'Neill's
`PseudoRiemannian.perfectFluid` of `-g` (`PseudoRiemannian.perfectFluid_negMetric`).
-/

section PerfectFluid

variable {U : W} {ρ p : ℝ}

/-- In a Lorentz vector space of dimension at least two, a unit timelike `U` has a unit spacelike
`e ⊥ U`, `⟪e, e⟫ = -1`: from a null `k`, `e = ⟪U, k⟫⁻¹ • k - U`. -/
lemma exists_inner_eq_zero_inner_self_eq_neg_one (hW : coindex W = 1)
    (hU : pseudoInner ℝ U U = 1) (hn : 2 ≤ finrank ℝ W) :
    ∃ e : W, pseudoInner ℝ U e = 0 ∧ pseudoInner ℝ e e = -1 := by
  obtain ⟨k, hk⟩ := exists_isNull_of_coindex_eq_one hW hn
  have hUt : IsTimelike U := isTimelike_def.2 (by rw [hU]; exact one_pos)
  have ha : pseudoInner ℝ U k ≠ 0 := hUt.inner_ne_zero hW hk.isCausal
  have hkU : pseudoInner ℝ k U = pseudoInner ℝ U k := by rw [real_pseudoInner_comm]
  refine ⟨(pseudoInner ℝ U k)⁻¹ • k - U, ?_, ?_⟩
  · rw [pseudoInner_sub_right, pseudoInner_smul_right, inv_mul_cancel₀ ha, hU, sub_self]
  · simp only [pseudoInner_sub_left, pseudoInner_sub_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, hk.1, hU, hkU, inv_mul_cancel₀ ha]
    field_simp
    ring

/-- **The null energy condition of a perfect fluid** `T = (ρ + p) U♭ ⊗ U♭ - p g`, `⟪U, U⟫ = 1`,
in a Lorentz vector space of dimension at least two: `ρ + p ≥ 0`. -/
lemma nonnegOnNullCone_smulRight_sub_iff (hW : coindex W = 1) (hU : pseudoInner ℝ U U = 1)
    (hn : 2 ≤ finrank ℝ W) :
    NonnegOnNullCone ((ρ + p) • (pseudoInnerSL (𝕜 := ℝ) U).smulRight (pseudoInnerSL (𝕜 := ℝ) U) -
      (p • pseudoInnerSL : W →L[ℝ] W →L[ℝ] ℝ)) ↔ 0 ≤ ρ + p := by
  refine ⟨fun h ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨e, he0, he1⟩ := exists_inner_eq_zero_inner_self_eq_neg_one hW hU hn
    have he0' : pseudoInner ℝ e U = 0 := by rw [real_pseudoInner_comm]; exact he0
    have hk : pseudoInner ℝ (U + e) (U + e) = 0 := by
      simp only [pseudoInner_add_left, pseudoInner_add_right, hU, he0, he0', he1]
      norm_num
    have h' := h (U + e) hk
    simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      pseudoInnerSL_apply (𝕜 := ℝ), hk, pseudoInner_add_right, hU, he0] at h'
    linarith
  · simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      pseudoInnerSL_apply (𝕜 := ℝ), hv, mul_zero, sub_zero]
    exact mul_nonneg h (mul_self_nonneg _)

/-- **The weak energy condition of a perfect fluid** `T = (ρ + p) U♭ ⊗ U♭ - p g`, `⟪U, U⟫ = 1`,
in a Lorentz vector space of dimension at least two: `ρ ≥ 0` and `ρ + p ≥ 0`. -/
lemma nonnegOnTimelikeCone_smulRight_sub_iff (hW : coindex W = 1) (hU : pseudoInner ℝ U U = 1)
    (hn : 2 ≤ finrank ℝ W) :
    NonnegOnTimelikeCone ((ρ + p) • (pseudoInnerSL (𝕜 := ℝ) U).smulRight
      (pseudoInnerSL (𝕜 := ℝ) U) - (p • pseudoInnerSL : W →L[ℝ] W →L[ℝ] ℝ)) ↔
        0 ≤ ρ ∧ 0 ≤ ρ + p := by
  have hUt : IsTimelike U := isTimelike_def.2 (by rw [hU]; exact one_pos)
  refine ⟨fun h ↦ ⟨?_, (nonnegOnNullCone_smulRight_sub_iff hW hU hn).1 h.nonnegOnNullCone⟩,
    fun h v hv ↦ ?_⟩
  · have h' := h U hUt
    simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      pseudoInnerSL_apply (𝕜 := ℝ), hU] at h'
    linarith
  · have hcs := inner_self_mul_inner_self_le hW hUt v
    rw [hU, one_mul] at hcs
    simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      pseudoInnerSL_apply (𝕜 := ℝ)]
    have key : (ρ + p) * (pseudoInner ℝ U v * pseudoInner ℝ U v) - p * pseudoInner ℝ v v =
        ρ * pseudoInner ℝ v v + (ρ + p) * (pseudoInner ℝ U v ^ 2 - pseudoInner ℝ v v) := by ring
    rw [key]
    exact add_nonneg (mul_nonneg h.1 hv.le) (mul_nonneg h.2 (sub_nonneg.2 hcs))

/-- **The dominant energy condition of a perfect fluid** `T = (ρ + p) U♭ ⊗ U♭ - p g`,
`⟪U, U⟫ = 1`, in a Lorentz vector space of dimension at least two: `ρ ≥ |p|`. With
`u = a U + u'` and `v = b U + v'`, `u', v' ⊥ U`, `T(u, v) = ρ a b - p ⟪u', v'⟫` and
`|⟪u', v'⟫| < a b`; the null pair `U ± e` gives the converse. -/
lemma nonnegOnTimelikePairs_smulRight_sub_iff (hW : coindex W = 1) (hU : pseudoInner ℝ U U = 1)
    (hn : 2 ≤ finrank ℝ W) :
    NonnegOnTimelikePairs ((ρ + p) • (pseudoInnerSL (𝕜 := ℝ) U).smulRight
      (pseudoInnerSL (𝕜 := ℝ) U) - (p • pseudoInnerSL : W →L[ℝ] W →L[ℝ] ℝ)) ↔ |p| ≤ ρ := by
  have hUt : IsTimelike U := isTimelike_def.2 (by rw [hU]; exact one_pos)
  constructor
  · intro h
    have hw := (nonnegOnTimelikeCone_smulRight_sub_iff hW hU hn).1 h.nonnegOnTimelikeCone
    obtain ⟨e, he0, he1⟩ := exists_inner_eq_zero_inner_self_eq_neg_one hW hU hn
    have he0' : pseudoInner ℝ e U = 0 := by rw [real_pseudoInner_comm]; exact he0
    have hmem (s : ℝ) (hs : s ^ 2 = 1) : U + s • e ∈ closedFutureCone hW hUt := by
      rw [mem_closedFutureCone]
      simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right, hU, he0, he0', he1]
      constructor <;> nlinarith
    have h' := (nonnegOnTimelikePairs_iff_forall_mem_closedFutureCone hW hUt).1 h _
      (hmem 1 (by norm_num)) _ (hmem (-1) (by norm_num))
    simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      pseudoInnerSL_apply (𝕜 := ℝ), pseudoInner_add_left, pseudoInner_add_right,
      real_pseudoInner_smul_left, pseudoInner_smul_right, hU, he0, he0', he1] at h'
    exact abs_le.2 ⟨by linarith [hw.2], by linarith⟩
  · intro h u v hu hv huv
    have hA : 0 < pseudoInner ℝ u u := hu
    have hB : 0 < pseudoInner ℝ v v := hv
    have e (x y : W) (hxU : pseudoInner ℝ x U = pseudoInner ℝ U x) :
        pseudoInner ℝ (x - pseudoInner ℝ U x • U) (y - pseudoInner ℝ U y • U) =
          pseudoInner ℝ x y - pseudoInner ℝ U x * pseudoInner ℝ U y := by
      simp only [pseudoInner_sub_left, pseudoInner_sub_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right, hU, hxU]
      ring
    have h0 (x : W) : pseudoInner ℝ U (x - pseudoInner ℝ U x • U) = 0 := by
      rw [pseudoInner_sub_right, pseudoInner_smul_right, hU, mul_one, sub_self]
    have huU : pseudoInner ℝ u U = pseudoInner ℝ U u := by rw [real_pseudoInner_comm]
    have hvU : pseudoInner ℝ v U = pseudoInner ℝ U v := by rw [real_pseudoInner_comm]
    have hcs := inner_sq_le_of_inner_eq_zero hW hUt (h0 u) (h0 v)
    rw [e u v huU, e u u huU, e v v hvU] at hcs
    have hau := inner_self_mul_inner_self_le hW hUt u
    have hbv := inner_self_mul_inner_self_le hW hUt v
    rw [hU, one_mul] at hau hbv
    have h1 : (pseudoInner ℝ u v - pseudoInner ℝ U u * pseudoInner ℝ U v) ^ 2 <
        (pseudoInner ℝ U u * pseudoInner ℝ U v) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hau hB.le,
        mul_pos hA (hB.trans_le hbv)]
    have h2 := sq_lt_sq.1 h1
    have h3 : 0 < pseudoInner ℝ U u * pseudoInner ℝ U v := by
      by_contra hn
      push Not at hn
      rw [abs_of_nonpos hn] at h2
      linarith [le_abs_self (pseudoInner ℝ u v - pseudoInner ℝ U u * pseudoInner ℝ U v)]
    rw [abs_of_pos h3] at h2
    have hp1 : p * (pseudoInner ℝ u v - pseudoInner ℝ U u * pseudoInner ℝ U v) ≤
        |p| * |pseudoInner ℝ u v - pseudoInner ℝ U u * pseudoInner ℝ U v| := by
      rw [← abs_mul]
      exact le_abs_self _
    have hp2 := mul_le_mul h h2.le (abs_nonneg _) ((abs_nonneg p).trans h)
    simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      pseudoInnerSL_apply (𝕜 := ℝ)]
    linarith

/-- **The strong energy condition of a perfect fluid** `T = (ρ + p) U♭ ⊗ U♭ - p g`,
`⟪U, U⟫ = 1`, in a Lorentz vector space of dimension `n ≥ 3`: `T - (tr_g T / (n - 2)) g` is the
perfect fluid with the same `ρ + p` and pressure `(ρ - p) / (n - 2)`, so the condition is
`ρ + p ≥ 0` and `(n - 3) ρ + (n - 1) p ≥ 0`. -/
lemma nonnegOnTimelikeCone_smulRight_sub_sub_iff [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    [T2Space W] [FiniteDimensional ℝ W] (hW : coindex W = 1) (hU : pseudoInner ℝ U U = 1)
    (hn : 2 < finrank ℝ W) :
    NonnegOnTimelikeCone ((ρ + p) • (pseudoInnerSL (𝕜 := ℝ) U).smulRight
        (pseudoInnerSL (𝕜 := ℝ) U) - (p • pseudoInnerSL : W →L[ℝ] W →L[ℝ] ℝ) -
      (metricTrace ((ρ + p) • (pseudoInnerSL (𝕜 := ℝ) U).smulRight (pseudoInnerSL (𝕜 := ℝ) U) -
        (p • pseudoInnerSL : W →L[ℝ] W →L[ℝ] ℝ)) / ((finrank ℝ W : ℝ) - 2)) • pseudoInnerSL) ↔
      0 ≤ ρ + p ∧ 0 ≤ ((finrank ℝ W : ℝ) - 3) * ρ + ((finrank ℝ W : ℝ) - 1) * p := by
  have hn' : (0 : ℝ) < (finrank ℝ W : ℝ) - 2 := sub_pos.2 (by exact_mod_cast hn)
  have hn0 := hn'.ne'
  have htr : metricTrace ((ρ + p) • (pseudoInnerSL (𝕜 := ℝ) U).smulRight
      (pseudoInnerSL (𝕜 := ℝ) U) - (p • pseudoInnerSL : W →L[ℝ] W →L[ℝ] ℝ)) =
        ρ + p - p * finrank ℝ W := by
    rw [metricTrace_sub, metricTrace_smul, metricTrace_smul, metricTrace_smulRight,
      sharpL_pseudoInnerSL, pseudoInnerSL_apply, hU, metricTrace_pseudoInnerSL, mul_one]
  rw [htr]
  set c := (ρ + p - p * finrank ℝ W) / ((finrank ℝ W : ℝ) - 2) with hc
  have hρc : 0 ≤ ρ - c ↔ 0 ≤ ((finrank ℝ W : ℝ) - 3) * ρ + ((finrank ℝ W : ℝ) - 1) * p := by
    have h : ρ - c = (((finrank ℝ W : ℝ) - 3) * ρ + ((finrank ℝ W : ℝ) - 1) * p) /
        ((finrank ℝ W : ℝ) - 2) := by
      rw [hc]
      field_simp
      ring
    rw [h, le_div_iff₀ hn', zero_mul]
  have hw := nonnegOnTimelikeCone_smulRight_sub_iff hW hU hn.le (ρ := ρ - c) (p := p + c)
  rw [hρc, show ρ - c + (p + c) = ρ + p by ring] at hw
  refine Iff.trans (forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_) (hw.trans and_comm)
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    pseudoInnerSL_apply (𝕜 := ℝ)]
  constructor <;> intro h <;> linarith

end PerfectFluid

end PseudoInnerProductSpace

namespace PseudoRiemannian

open PseudoInnerProductSpace
open CovariantDerivative (pseudoLeviCivitaConnection ContMDiffCovariantDerivative
  isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-!
## C. Energy conditions
-/

/-- The *null energy condition* on a field `T` of bilinear forms: `T(v, v) ≥ 0` for every null
`v`. -/
@[expose] def NullEnergyCondition
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x, NonnegOnNullCone (T x)

/-- The *weak energy condition*: `T(v, v) ≥ 0` for every timelike `v`. -/
@[expose] def WeakEnergyCondition
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x, NonnegOnTimelikeCone (T x)

/-- The *dominant energy condition*: `T(u, v) ≥ 0` for timelike `u`, `v` in one time cone,
`0 < ⟪u, v⟫`; no time orientation enters, and in coindex one it is nonnegativity on all pairs of
future causal vectors
(`PseudoInnerProductSpace.nonnegOnTimelikePairs_iff_forall_mem_closedFutureCone`). -/
@[expose] def DominantEnergyCondition
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x, NonnegOnTimelikePairs (T x)

variable {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

lemma nullEnergyCondition_iff : NullEnergyCondition T ↔ ∀ x, NonnegOnNullCone (T x) :=
  Iff.rfl

lemma weakEnergyCondition_iff : WeakEnergyCondition T ↔ ∀ x, NonnegOnTimelikeCone (T x) :=
  Iff.rfl

lemma dominantEnergyCondition_iff : DominantEnergyCondition T ↔
    ∀ x, NonnegOnTimelikePairs (T x) :=
  Iff.rfl

/-- The dominant energy condition is nonnegativity on pairs in each cone of any time
orientation. The closed future cone also contains zero, where either slot gives zero. -/
lemma dominantEnergyCondition_iff_coneStructure [IsManifold I 1 M] [IsLorentzian I M]
    (o : TimeOrientation I M) :
    DominantEnergyCondition T ↔
      ∀ x, ∀ u ∈ o.coneStructure.cone x, ∀ v ∈ o.coneStructure.cone x, 0 ≤ T x u v := by
  rw [dominantEnergyCondition_iff]
  refine forall_congr' fun x ↦ ?_
  obtain ⟨t, ht⟩ := o.nonempty_timecone x
  have hτ := o.isTimelike_of_mem_timecone ht
  have hm (v : TangentSpace I x) :
      v ∈ closedFutureCone (coindex_eq_one x) hτ ↔ v = 0 ∨ v ∈ o.coneStructure.cone x :=
    (mem_closedFutureCone_iff_eq_zero_or (coindex_eq_one x) hτ).trans
      (or_congr Iff.rfl (o.mem_coneStructure_cone_iff ht).symm)
  rw [nonnegOnTimelikePairs_iff_forall_mem_closedFutureCone (coindex_eq_one x) hτ]
  refine ⟨fun h u hu v hv ↦ h u ((hm u).2 (.inr hu)) v ((hm v).2 (.inr hv)), ?_⟩
  intro h u hu v hv
  rcases (hm u).1 hu with rfl | hu
  · simp
  rcases (hm v).1 hv with rfl | hv
  · simp
  exact h u hu v hv

/-- The weak energy condition implies the null one. -/
lemma WeakEnergyCondition.nullEnergyCondition (h : WeakEnergyCondition T) :
    NullEnergyCondition T :=
  fun x ↦ (h x).nonnegOnNullCone

/-- The dominant energy condition implies the weak one. -/
lemma DominantEnergyCondition.weakEnergyCondition (h : DominantEnergyCondition T) :
    WeakEnergyCondition T :=
  fun x ↦ (h x).nonnegOnTimelikeCone

/-!
## D. Perfect fluids
-/

section PerfectFluid

variable {ρ p : M → ℝ} {U : Π x : M, TangentSpace I x}

/-- O'Neill's perfect fluid, built from `-g`, in the `(+, -, …, -)` convention of `g`:
`T = (ρ + p) U♭ ⊗ U♭ - p g` with `U♭ = ⟪U, ·⟫`; its unit velocity `⟪U, U⟫_{-g} = -1` is
`⟪U, U⟫ = 1`. -/
lemma perfectFluid_negMetric (ρ p : M → ℝ) (U : Π x : M, TangentSpace I x) (x : M) :
    (letI := negMetric I M; perfectFluid ρ p U x) =
      (ρ x + p x) • (pseudoInnerSL (𝕜 := ℝ) (U x)).smulRight (pseudoInnerSL (𝕜 := ℝ) (U x)) -
        (p x • pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  ext u v
  have h : (letI := negMetric I M; perfectFluid ρ p U x) u v =
      (ρ x + p x) * ((-1 * pseudoInner ℝ (U x) u) * (-1 * pseudoInner ℝ (U x) v)) +
        p x * (-1 * pseudoInner ℝ u v) :=
    letI := negMetric I M; perfectFluid_apply u v
  rw [h]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    pseudoInnerSL_apply (𝕜 := ℝ)]
  ring

/-- **The null energy condition of a perfect fluid** with unit timelike velocity on a Lorentzian
manifold of dimension at least two: `ρ + p ≥ 0`. -/
lemma nullEnergyCondition_perfectFluid_iff [IsLorentzian I M]
    (hU : ∀ x, pseudoInner ℝ (U x) (U x) = 1) (hn : 2 ≤ finrank ℝ E) :
    NullEnergyCondition (letI := negMetric I M; perfectFluid ρ p U) ↔ ∀ x, 0 ≤ ρ x + p x :=
  forall_congr' fun x ↦ by
    rw [perfectFluid_negMetric]
    exact nonnegOnNullCone_smulRight_sub_iff (coindex_eq_one (I := I) x) (hU x) hn

/-- **The weak energy condition of a perfect fluid** with unit timelike velocity on a Lorentzian
manifold of dimension at least two: `ρ ≥ 0` and `ρ + p ≥ 0`. -/
lemma weakEnergyCondition_perfectFluid_iff [IsLorentzian I M]
    (hU : ∀ x, pseudoInner ℝ (U x) (U x) = 1) (hn : 2 ≤ finrank ℝ E) :
    WeakEnergyCondition (letI := negMetric I M; perfectFluid ρ p U) ↔
      ∀ x, 0 ≤ ρ x ∧ 0 ≤ ρ x + p x :=
  forall_congr' fun x ↦ by
    rw [perfectFluid_negMetric]
    exact nonnegOnTimelikeCone_smulRight_sub_iff (coindex_eq_one (I := I) x) (hU x) hn

/-- **The dominant energy condition of a perfect fluid** with unit timelike velocity on a
Lorentzian manifold of dimension at least two: `ρ ≥ |p|`. -/
lemma dominantEnergyCondition_perfectFluid_iff [IsLorentzian I M]
    (hU : ∀ x, pseudoInner ℝ (U x) (U x) = 1) (hn : 2 ≤ finrank ℝ E) :
    DominantEnergyCondition (letI := negMetric I M; perfectFluid ρ p U) ↔ ∀ x, |p x| ≤ ρ x :=
  forall_congr' fun x ↦ by
    rw [perfectFluid_negMetric]
    exact nonnegOnTimelikePairs_smulRight_sub_iff (coindex_eq_one (I := I) x) (hU x) hn

end PerfectFluid

variable [FiniteDimensional ℝ E]

/-- The *strong energy condition*: the trace-adjusted tensor `T - (tr_g T / (n - 2)) g` is
nonnegative on every timelike vector. Outside dimension two, with `κ ≠ 0` and `Λ = 0`, Einstein's
equation makes it `Ric / κ` (`PseudoRiemannian.SatisfiesEinstein.ricci_apply_of_finrank_ne_two`);
in dimension two it reads Lean's `x / 0 = 0` and is the weak energy condition. -/
@[expose] def StrongEnergyCondition
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x, NonnegOnTimelikeCone (T x - ((metricTrace (T x) / ((finrank ℝ E : ℝ) - 2)) •
    pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))

lemma strongEnergyCondition_iff : StrongEnergyCondition T ↔
    ∀ x, NonnegOnTimelikeCone (T x - ((metricTrace (T x) / ((finrank ℝ E : ℝ) - 2)) •
      pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  Iff.rfl

/-- **The strong energy condition of a perfect fluid** with unit timelike velocity on a Lorentzian
manifold of dimension `n ≥ 3`: `ρ + p ≥ 0` and `(n - 3) ρ + (n - 1) p ≥ 0`; in dimension four,
`ρ + 3p ≥ 0`. -/
lemma strongEnergyCondition_perfectFluid_iff [IsLorentzian I M] {ρ p : M → ℝ}
    {U : Π x : M, TangentSpace I x} (hU : ∀ x, pseudoInner ℝ (U x) (U x) = 1)
    (hn : 2 < finrank ℝ E) :
    StrongEnergyCondition (letI := negMetric I M; perfectFluid ρ p U) ↔
      ∀ x, 0 ≤ ρ x + p x ∧ 0 ≤ ((finrank ℝ E : ℝ) - 3) * ρ x + ((finrank ℝ E : ℝ) - 1) * p x :=
  forall_congr' fun x ↦ by
    rw [perfectFluid_negMetric]
    exact nonnegOnTimelikeCone_smulRight_sub_sub_iff (coindex_eq_one (I := I) x) (hU x) hn

/-!
## E. Convergence conditions
-/

variable [T2Space M] [IsManifold I 2 M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]

variable (I M) in
/-- The *timelike convergence condition* of the metric: `Ric(v, v) ≥ 0` for every timelike `v`. -/
@[expose] def TimelikeConvergence : Prop :=
  ∀ x : M, NonnegOnTimelikeCone ((pseudoLeviCivitaConnection I M).ricci x)

lemma timelikeConvergence_iff : TimelikeConvergence I M ↔
    ∀ x : M, NonnegOnTimelikeCone ((pseudoLeviCivitaConnection I M).ricci x) :=
  Iff.rfl

/-- Under timelike convergence, `Ric(v, v) ≥ 0` for every timelike `v`. -/
lemma TimelikeConvergence.ricci_nonneg (h : TimelikeConvergence I M) {x : M}
    {v : TangentSpace I x} (hv : IsTimelike v) : 0 ≤ (pseudoLeviCivitaConnection I M).ricci x v v :=
  h x v hv

/-- Timelike convergence implies null convergence, in every signature. -/
lemma TimelikeConvergence.nullConvergence (h : TimelikeConvergence I M) : NullConvergence I M :=
  fun x ↦ (h x).nonnegOnNullCone

/-- Timelike convergence is nonnegativity of Ricci curvature on every causal vector. -/
lemma timelikeConvergence_iff_forall_isCausal : TimelikeConvergence I M ↔
    ∀ x : M, ∀ v : TangentSpace I x, IsCausal v →
      0 ≤ (pseudoLeviCivitaConnection I M).ricci x v v :=
  forall_congr' fun _ ↦ nonnegOnTimelikeCone_iff_forall_isCausal

/-- The null convergence condition is that of every Levi-Civita connection of the metric. -/
lemma nullConvergence_iff_of_isPseudoLeviCivitaConnection
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection) :
    NullConvergence I M ↔ ∀ x : M, NonnegOnNullCone (cov.ricci x) := by
  rw [nullConvergence_iff, CovariantDerivative.ricci_congr
    ((isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I).curvatureTensor_eq hcov)]

/-- The timelike convergence condition is that of every Levi-Civita connection of the metric. -/
lemma timelikeConvergence_iff_of_isPseudoLeviCivitaConnection
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection) :
    TimelikeConvergence I M ↔ ∀ x : M, NonnegOnTimelikeCone (cov.ricci x) := by
  rw [timelikeConvergence_iff, CovariantDerivative.ricci_congr
    ((isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I).curvatureTensor_eq hcov)]

/-!
## F. Einstein's equation
-/

section Einstein

open CovariantDerivative

variable {Λ κ : ℝ}

/-- **Null convergence is the null energy condition** for a metric satisfying Einstein's equation
`G + Λ g = κ T` with `κ > 0`, for every cosmological constant and in every dimension: the
fibrewise statement `SatisfiesEinstein.nullConvergence_iff_nullEnergy` at every point. -/
lemma nullConvergence_iff_nullEnergyCondition (he : SatisfiesEinstein I M Λ κ T) (hκ : 0 < κ) :
    NullConvergence I M ↔ NullEnergyCondition T :=
  forall_congr' fun _ ↦ he.nullConvergence_iff_nullEnergy hκ

/-- Einstein's equation `G + Λ g = κ T` outside dimension two, on a pair of vectors, from the
trace-reversed equation `satisfiesEinstein_iff_ricci_eq`:
`Ric(u, v) = κ (T - (tr_g T / (n - 2)) g)(u, v) + (2Λ / (n - 2)) ⟪u, v⟫`. -/
lemma SatisfiesEinstein.ricci_apply_of_finrank_ne_two (he : SatisfiesEinstein I M Λ κ T)
    (hn : finrank ℝ E ≠ 2) (x : M) (u v : TangentSpace I x) :
    (pseudoLeviCivitaConnection I M).ricci x u v =
      κ * (T x - ((metricTrace (T x) / ((finrank ℝ E : ℝ) - 2)) • pseudoInnerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) u v +
        2 * Λ / ((finrank ℝ E : ℝ) - 2) * pseudoInner ℝ u v := by
  have h := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L u v)
    ((satisfiesEinstein_iff_ricci_eq hn).1 he x)
  simpa only [add_apply, smul_apply, smul_eq_mul, pseudoInnerSL_apply (𝕜 := ℝ)] using h

/-- **Timelike convergence under Einstein's equation**, with the exact cosmological and
coupling terms: outside dimension two, `G + Λ g = κ T` makes timelike convergence the
nonnegativity of `κ (T - (tr_g T / (n - 2)) g) + (2Λ / (n - 2)) g` on the timelike cone; for
`κ > 0` it is that of `T - (tr_g T / (n - 2)) g + (2Λ / (κ (n - 2))) g`. -/
lemma timelikeConvergence_iff_of_satisfiesEinstein (he : SatisfiesEinstein I M Λ κ T)
    (hn : finrank ℝ E ≠ 2) : TimelikeConvergence I M ↔ ∀ x, NonnegOnTimelikeCone
      (κ • (T x - ((metricTrace (T x) / ((finrank ℝ E : ℝ) - 2)) • pseudoInnerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) +
        ((2 * Λ / ((finrank ℝ E : ℝ) - 2)) • pseudoInnerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) := by
  refine forall_congr' fun x ↦ forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  rw [he.ricci_apply_of_finrank_ne_two hn x v v]
  simp only [add_apply, smul_apply, smul_eq_mul, pseudoInnerSL_apply (𝕜 := ℝ)]

/-- **Timelike convergence is the strong energy condition** for a metric satisfying Einstein's
equation `G = κ T` with `κ > 0`, outside dimension two. -/
lemma timelikeConvergence_iff_strongEnergyCondition (he : SatisfiesEinstein I M 0 κ T)
    (hκ : 0 < κ) (hn : finrank ℝ E ≠ 2) :
    TimelikeConvergence I M ↔ StrongEnergyCondition T := by
  refine forall_congr' fun x ↦ forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  rw [he.ricci_apply_of_finrank_ne_two hn x v v, mul_zero, zero_div, zero_mul, add_zero]
  exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h hκ, fun h ↦ mul_nonneg hκ.le h⟩

/-- **The strong energy condition gives timelike convergence** under Einstein's equation
`G + Λ g = κ T` with `κ ≥ 0` and a nonnegative cosmological constant, outside dimension two: in
dimension at least three the cosmological term is nonnegative on timelike vectors, in dimension
one Ricci curvature vanishes, and in dimension zero there is no timelike vector. -/
lemma StrongEnergyCondition.timelikeConvergence (h : StrongEnergyCondition T)
    (he : SatisfiesEinstein I M Λ κ T) (hκ : 0 ≤ κ) (hΛ : 0 ≤ Λ) (hn : finrank ℝ E ≠ 2) :
    TimelikeConvergence I M := by
  intro x v hv
  rcases Nat.lt_or_ge (finrank ℝ E) 2 with hlt | hge
  · obtain h0 | h1 : finrank ℝ E = 0 ∨ finrank ℝ E = 1 := by omega
    · have : Subsingleton (TangentSpace I x) := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp h0
      rw [Subsingleton.elim v 0] at hv
      exact absurd hv (by simp [IsTimelike])
    · rw [ricci_eq_zero_of_finrank_eq_one h1 x]
      exact le_rfl
  · have hn' : (0 : ℝ) < (finrank ℝ E : ℝ) - 2 := by
      rw [sub_pos]
      exact_mod_cast lt_of_le_of_ne hge (Ne.symm hn)
    rw [he.ricci_apply_of_finrank_ne_two hn x v v]
    exact add_nonneg (mul_nonneg hκ (h x v hv))
      (mul_nonneg (div_nonneg (by linarith) hn'.le) (le_of_lt hv))

end Einstein

end PseudoRiemannian
