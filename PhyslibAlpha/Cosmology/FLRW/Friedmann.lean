/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.Quadrature
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The scale factor of the closed Λ–dust universe

A closed Friedmann–Lemaître–Robertson–Walker (FLRW) universe with cosmological constant `Λ` and
dust of density `ρ = ρ₀ (a / s)³` has a scale factor `s(t)` obeying the Friedmann equation
`ṡ² = Λ s² / 3 - 1 + 8πG ρ₀ a³ / (3 s)`, that is `H(s)² = Λ / 3 - s⁻² + (8πG ρ₀ / 3) (a / s)³`
for the Hubble rate `H = ṡ / s`. On the expanding branch with `s(t₀) = a > √(3 / Λ)` and
`G ρ₀ ≥ 0`, the solution exists for all future time and tends to infinity; it is smooth, it
satisfies both Friedmann equations of a pressureless perfect fluid, which are Einstein's equation
on a closed Robertson–Walker spacetime, and `ṡ(t₀) = a H₀` with `H₀² = Λ / 3 - a⁻² + 8πG ρ₀ / 3`,
the initial data of `FLRW/InitialData.lean`.

## i. Overview

Since `H(s) ≥ √(Λ / 3 - a⁻²)` for `s ≥ a`, the whole future conformal time `∫_{t₀}^∞ dt / s` is
at most the conformal horizon `r_* = [a √(Λ / 3 - a⁻²)]⁻¹`: the past light cone of the comoving
observer at the pole meets the initial slice within polar angle `r_*` (`FLRW/Spacetime.lean`).

* `PseudoRiemannian.FLRW.friedmannRHS Λ G ρ₀ a`: the right side `ṡ²` of the Friedmann equation.
* `PseudoRiemannian.FLRW.conformalHorizon Λ a`: `r_* = [a √(Λ / 3 - a⁻²)]⁻¹`.
* `PseudoRiemannian.FLRW.IsFriedmannScale Λ G ρ₀ a t₀ t₁ s`: `s` is positive on `(t₁, ∞)`,
  `s(t₀) = a`, and `ṡ = √(friedmannRHS Λ G ρ₀ a s) > 0`: the expanding branch of the Friedmann
  equation, written as a first-order equation.

**Implementation notes**

`IsFriedmannScale` is defined by the first-order Friedmann equation, not by Einstein's equation:
both Friedmann equations are theorems about it, and Einstein's equation for the spacetime it
defines is `IsFriedmannScale.satisfiesEinstein_flrwMetric`. O'Neill's Friedmann equation
(Lemma 12.20) has `Λ = 0` and `G = 1`; here both are parameters.

## ii. Key results

* `PseudoRiemannian.FLRW.exists_isFriedmannScale`: global existence, with `s → ∞`, by quadrature.
* `PseudoRiemannian.FLRW.IsFriedmannScale.contDiffOn`: the scale factor is smooth.
* `PseudoRiemannian.FLRW.IsFriedmannScale.friedmann`, `friedmann_accel`: **Friedmann's
  equations** for dust.
* `PseudoRiemannian.FLRW.IsFriedmannScale.deriv_init`: `ṡ(t₀) = a H₀`.
* `PseudoRiemannian.FLRW.IsFriedmannScale.integral_inv_le`: the future conformal time is at most
  `r_*`.

## iii. Table of contents

- A. The scale factor of the closed Λ–dust universe

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Definition 12.7, Theorem 12.11 and Lemma 12.20.
-/

/-!
## A. The scale factor of the closed Λ–dust universe
-/

public section

open Set Filter Function Real
open scoped Topology ContDiff

namespace PseudoRiemannian.FLRW

@[expose] public section

/-- The right side of the Friedmann equation `ṡ² = Λ s² / 3 - 1 + 8πG ρ₀ a³ / (3 s)` of the
closed Λ–dust universe whose dust has density `ρ₀` at radius `a`, so that `ρ = ρ₀ (a / s)³`. -/
noncomputable def friedmannRHS (Λ G ρ₀ a σ : ℝ) : ℝ :=
  Λ * σ ^ 2 / 3 - 1 + 8 * π * G * ρ₀ * a ^ 3 / (3 * σ)

/-- The _conformal horizon_ `r_* = [a √(Λ / 3 - a⁻²)]⁻¹`, which bounds the future conformal time
of the expanding closed Λ–dust universe from radius `a` (`IsFriedmannScale.integral_inv_le`). -/
noncomputable def conformalHorizon (Λ a : ℝ) : ℝ := (a * √(Λ / 3 - (a ^ 2)⁻¹))⁻¹

/-- `s` is a _Friedmann scale factor_ of the expanding closed Λ–dust universe on `(t₁, ∞)` with
`s(t₀) = a`: it is positive and solves `ṡ = √(Λ s² / 3 - 1 + 8πG ρ₀ a³ / (3 s))` with positive
right side. -/
structure IsFriedmannScale (Λ G ρ₀ a t₀ t₁ : ℝ) (s : ℝ → ℝ) : Prop where
  lt : t₁ < t₀
  init : s t₀ = a
  pos : ∀ t ∈ Ioi t₁, 0 < s t
  rhs_pos : ∀ t ∈ Ioi t₁, 0 < friedmannRHS Λ G ρ₀ a (s t)
  hasDerivAt : ∀ t ∈ Ioi t₁, HasDerivAt s (√(friedmannRHS Λ G ρ₀ a (s t))) t

end

variable {Λ G ρ₀ a t₀ t₁ : ℝ} {s : ℝ → ℝ}

/-- The Friedmann right side is smooth away from `0`. -/
lemma contDiffAt_friedmannRHS {σ : ℝ} (hσ : σ ≠ 0) :
    ContDiffAt ℝ ∞ (friedmannRHS Λ G ρ₀ a) σ := by
  unfold friedmannRHS
  have h3 : (3 : ℝ) * σ ≠ 0 := mul_ne_zero (by norm_num) hσ
  fun_prop (disch := assumption)

/-- The derivative of the Friedmann right side. -/
lemma hasDerivAt_friedmannRHS {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (friedmannRHS Λ G ρ₀ a)
      (2 * Λ * σ / 3 - 8 * π * G * ρ₀ * a ^ 3 / (3 * σ ^ 2)) σ := by
  have h3 : (3 : ℝ) * σ ≠ 0 := mul_ne_zero (by norm_num) hσ
  have h1 : HasDerivAt (fun x : ℝ ↦ Λ * x ^ 2 / 3 - 1) (Λ * (2 * σ) / 3) σ := by
    have := ((hasDerivAt_pow 2 σ).const_mul Λ).div_const 3
    simpa using this.sub_const 1
  have h2 : HasDerivAt (fun x : ℝ ↦ 8 * π * G * ρ₀ * a ^ 3 / (3 * x))
      (-(8 * π * G * ρ₀ * a ^ 3) * 3 / (3 * σ) ^ 2) σ := by
    have h := ((hasDerivAt_id σ).const_mul (3 : ℝ)).inv h3
    have h' := h.const_mul (8 * π * G * ρ₀ * a ^ 3)
    convert h' using 1
    · ext x
      simp [div_eq_mul_inv]
    · simp only [mul_one, id]
      ring
  have hfun : friedmannRHS Λ G ρ₀ a =
      fun x ↦ (Λ * x ^ 2 / 3 - 1) + 8 * π * G * ρ₀ * a ^ 3 / (3 * x) := rfl
  rw [hfun]
  convert h1.add h2 using 1
  field_simp
  ring

/-- The dust term of the Friedmann right side is nonnegative for `G ρ₀ ≥ 0`. -/
lemma nonneg_friedmannRHS_term (hGρ : 0 ≤ G * ρ₀) {σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    0 ≤ 8 * π * G * ρ₀ * a ^ 3 / (3 * σ) := by
  rw [show 8 * π * G * ρ₀ * a ^ 3 = 8 * π * (G * ρ₀) * a ^ 3 by ring]
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hGρ) (by positivity)) (by positivity)

/-- `ṡ² ≥ s² (Λ / 3 - a⁻²)` once `s ≥ a`: the expansion rate is at least `√(Λ / 3 - a⁻²)`. -/
lemma lower_bound_friedmannRHS (ha : 0 < a) (hGρ : 0 ≤ G * ρ₀) {σ : ℝ} (hσ : a ≤ σ) :
    σ ^ 2 * (Λ / 3 - (a ^ 2)⁻¹) ≤ friedmannRHS Λ G ρ₀ a σ := by
  have hσ0 : 0 < σ := ha.trans_le hσ
  have h1 := nonneg_friedmannRHS_term hGρ ha.le hσ0
  have h2 : 1 ≤ σ ^ 2 * (a ^ 2)⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ ha.le hσ 2
  unfold friedmannRHS
  nlinarith

/-- `ṡ² ≤ (Λ / 3 + 8πG ρ₀ / 3) s²` once `s ≥ a`: no blow-up in finite time. -/
lemma upper_bound_friedmannRHS (ha : 0 < a) (hGρ : 0 ≤ G * ρ₀) {σ : ℝ} (hσ : a ≤ σ) :
    friedmannRHS Λ G ρ₀ a σ ≤ (Λ / 3 + 8 * π * G * ρ₀ / 3) * σ ^ 2 := by
  have hσ0 : 0 < σ := ha.trans_le hσ
  have h3 : a ^ 3 ≤ σ ^ 3 := pow_le_pow_left₀ ha.le hσ 3
  have hGρ' : 0 ≤ 8 * π * (G * ρ₀) := mul_nonneg (by positivity) hGρ
  have key : 8 * π * G * ρ₀ * a ^ 3 / (3 * σ) ≤ 8 * π * G * ρ₀ / 3 * σ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 8 * π * G * ρ₀ * a ^ 3 ≤ 8 * π * G * ρ₀ * σ ^ 3 := by
      have := mul_le_mul_of_nonneg_left h3 hGρ'
      linarith [show 8 * π * (G * ρ₀) * a ^ 3 = 8 * π * G * ρ₀ * a ^ 3 by ring,
        show 8 * π * (G * ρ₀) * σ ^ 3 = 8 * π * G * ρ₀ * σ ^ 3 by ring]
    nlinarith
  unfold friedmannRHS
  nlinarith

/-- The expanding closed Λ–dust universe exists for all future time: for `a > √(3 / Λ)` and
`G ρ₀ ≥ 0` there is a scale factor with `s(t₀) = a` on an open half-line `(t₁, ∞)`, `t₁ < t₀`, and
`s → ∞`. It is obtained by quadrature (`exists_hasDerivAt_eq_comp_of_pos`): the right side is
positive for `s > √(3 / Λ)` and at most `(Λ / 3 + 8πG ρ₀ / 3) s²` for `s ≥ a`. -/
lemma exists_isFriedmannScale (ha : 0 < a) (hΛ : (a ^ 2)⁻¹ < Λ / 3) (hGρ : 0 ≤ G * ρ₀)
    (t₀ : ℝ) : ∃ t₁ s, IsFriedmannScale Λ G ρ₀ a t₀ t₁ s ∧ Tendsto s atTop atTop := by
  have hΛ0 : 0 < Λ := by
    have : 0 < (a ^ 2)⁻¹ := by positivity
    linarith
  set a₀ := √(3 / Λ) with ha₀_def
  have ha₀a : a₀ < a := by
    rw [ha₀_def, Real.sqrt_lt' ha, div_lt_iff₀ hΛ0]
    have := (inv_lt_iff_one_lt_mul₀' (by positivity : (0 : ℝ) < a ^ 2)).mp
      (by linarith : (a ^ 2)⁻¹ < Λ / 3)
    nlinarith
  have hrhs (σ : ℝ) (hσ : σ ∈ Ioi a₀) : 0 < σ ∧ 0 < friedmannRHS Λ G ρ₀ a σ := by
    have hσ0 : 0 < σ := lt_of_le_of_lt (Real.sqrt_nonneg _) hσ
    refine ⟨hσ0, ?_⟩
    have hsq : 3 / Λ < σ ^ 2 := (Real.sqrt_lt' hσ0).mp hσ
    have h1 := nonneg_friedmannRHS_term hGρ ha.le hσ0
    have h2 : 3 < Λ * σ ^ 2 := by
      rw [div_lt_iff₀ hΛ0] at hsq
      linarith
    unfold friedmannRHS
    linarith
  set f : ℝ → ℝ := fun σ ↦ √(friedmannRHS Λ G ρ₀ a σ) with hf_def
  have hfc : ContinuousOn f (Ioi a₀) := fun σ hσ ↦
    ((contDiffAt_friedmannRHS (hrhs σ hσ).1.ne').continuousAt.sqrt).continuousWithinAt
  have hfpos (σ : ℝ) (hσ : σ ∈ Ioi a₀) : 0 < f σ := Real.sqrt_pos.mpr (hrhs σ hσ).2
  set K := √(Λ / 3 + 8 * π * G * ρ₀ / 3) with hK_def
  have hK2 : 0 < Λ / 3 + 8 * π * G * ρ₀ / 3 := by
    have : 0 ≤ 8 * π * (G * ρ₀) := mul_nonneg (by positivity) hGρ
    nlinarith [show 8 * π * (G * ρ₀) = 8 * π * G * ρ₀ by ring]
  have hK : 0 < K := Real.sqrt_pos.mpr hK2
  have hfle (σ : ℝ) (hσ : a ≤ σ) : f σ ≤ K * σ := by
    have hσ0 : 0 < σ := ha.trans_le hσ
    have hKσ : K * σ = √((Λ / 3 + 8 * π * G * ρ₀ / 3) * σ ^ 2) := by
      rw [Real.sqrt_mul hK2.le, Real.sqrt_sq hσ0.le]
    rw [hKσ]
    exact Real.sqrt_le_sqrt (upper_bound_friedmannRHS (Λ := Λ) ha hGρ hσ)
  have htop : Tendsto (fun S ↦ ∫ σ in a..S, (f σ)⁻¹) atTop atTop := by
    have hlog : Tendsto (fun S : ℝ ↦ K⁻¹ * Real.log (S / a)) atTop atTop :=
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const ha)).const_mul_atTop
        (inv_pos.mpr hK)
    refine tendsto_atTop_mono' atTop ?_ hlog
    filter_upwards [eventually_ge_atTop a] with S hS
    have hsub : uIcc a S ⊆ Ioi a₀ := by
      rw [uIcc_of_le hS]
      exact fun σ hσ ↦ lt_of_lt_of_le ha₀a hσ.1
    have hpos' : ∀ σ ∈ uIcc a S, 0 < σ := fun σ hσ ↦ (hrhs σ (hsub hσ)).1
    have hi1 : IntervalIntegrable (fun σ ↦ (f σ)⁻¹) MeasureTheory.volume a S :=
      ((hfc.mono hsub).inv₀ fun σ hσ ↦ (hfpos σ (hsub hσ)).ne').intervalIntegrable
    have hi2 : IntervalIntegrable (fun σ : ℝ ↦ K⁻¹ * σ⁻¹) MeasureTheory.volume a S :=
      (continuousOn_const.mul
        (continuousOn_inv₀.mono fun σ hσ ↦ (hpos' σ hσ).ne')).intervalIntegrable
    calc K⁻¹ * Real.log (S / a) = ∫ σ in a..S, K⁻¹ * σ⁻¹ := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le hS)]
      _ ≤ ∫ σ in a..S, (f σ)⁻¹ := by
          refine intervalIntegral.integral_mono_on hS hi2 hi1 fun σ hσ ↦ ?_
          have hσ0 : 0 < σ := ha.trans_le hσ.1
          rw [← mul_inv]
          exact inv_anti₀ (hfpos σ (lt_of_lt_of_le ha₀a hσ.1)) (hfle σ hσ.1)
  obtain ⟨t₁, ht₁, s, hs0, -, hmaps, hsd, hstop⟩ :=
    exists_hasDerivAt_eq_comp_of_pos ha₀a hfc hfpos htop t₀
  exact ⟨t₁, s, ⟨ht₁, hs0, fun t ht ↦ (hrhs _ (hmaps ht)).1, fun t ht ↦ (hrhs _ (hmaps ht)).2,
    hsd⟩, hstop⟩


namespace IsFriedmannScale

variable (h : IsFriedmannScale Λ G ρ₀ a t₀ t₁ s)
include h

/-- The scale factor is smooth. -/
lemma contDiffOn : ContDiffOn ℝ ∞ s (Ioi t₁) := by
  refine contDiffOn_of_hasDerivAt_comp (f := fun σ ↦ √(friedmannRHS Λ G ρ₀ a σ)) isOpen_Ioi
    h.hasDerivAt (V := {σ | 0 < σ ∧ 0 < friedmannRHS Λ G ρ₀ a σ})
    (fun t ht ↦ ⟨h.pos t ht, h.rhs_pos t ht⟩) ?_
  intro σ hσ
  exact ((contDiffAt_friedmannRHS hσ.1.ne').sqrt hσ.2.ne').contDiffWithinAt

/-- `ṡ = √(Λ s² / 3 - 1 + 8πG ρ₀ a³ / (3 s))`. -/
lemma deriv_eq {t : ℝ} (ht : t ∈ Ioi t₁) :
    deriv s t = √(friedmannRHS Λ G ρ₀ a (s t)) :=
  (h.hasDerivAt t ht).deriv

/-- The universe expands. -/
lemma strictMonoOn : StrictMonoOn s (Ioi t₁) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi t₁)
    (fun t ht ↦ (h.hasDerivAt t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  rw [h.deriv_eq ht]
  exact Real.sqrt_pos.mpr (h.rhs_pos t ht)

/-- `s ≥ a` after `t₀`. -/
lemma le_of_le {t : ℝ} (ht : t₀ ≤ t) : a ≤ s t := by
  rw [← h.init]
  exact h.strictMonoOn.monotoneOn h.lt (lt_of_lt_of_le h.lt ht) ht

/-- **Friedmann's first equation** `3 (ṡ² + 1) / s² - Λ = 8πG ρ` with the dust density
`ρ = ρ₀ (a / s)³`. -/
lemma friedmann {t : ℝ} (ht : t ∈ Ioi t₁) :
    3 * (deriv s t ^ 2 + 1) / s t ^ 2 - Λ = 8 * π * G * (ρ₀ * (a / s t) ^ 3) := by
  have hs := h.pos t ht
  rw [h.deriv_eq ht, Real.sq_sqrt (h.rhs_pos t ht).le, friedmannRHS]
  field_simp
  ring

/-- **Friedmann's second equation for dust** `-2 s̈ / s - (ṡ² + 1) / s² + Λ = 0`, pressure `0`. -/
lemma friedmann_accel {t : ℝ} (ht : t ∈ Ioi t₁) :
    -2 * deriv (deriv s) t / s t - (deriv s t ^ 2 + 1) / s t ^ 2 + Λ = 0 := by
  have hs := h.pos t ht
  have hR := h.rhs_pos t ht
  have hev : deriv s =ᶠ[𝓝 t] fun u ↦ √(friedmannRHS Λ G ρ₀ a (s u)) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u hu ↦ h.deriv_eq hu
  have hd : HasDerivAt (fun u ↦ √(friedmannRHS Λ G ρ₀ a (s u)))
      ((2 * Λ * s t / 3 - 8 * π * G * ρ₀ * a ^ 3 / (3 * s t ^ 2)) *
        √(friedmannRHS Λ G ρ₀ a (s t)) / (2 * √(friedmannRHS Λ G ρ₀ a (s t)))) t :=
    ((hasDerivAt_friedmannRHS hs.ne').comp t (h.hasDerivAt t ht)).sqrt hR.ne'
  have hdd : deriv (deriv s) t =
      (2 * Λ * s t / 3 - 8 * π * G * ρ₀ * a ^ 3 / (3 * s t ^ 2)) / 2 := by
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    have hq : √(friedmannRHS Λ G ρ₀ a (s t)) ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
    field_simp
  rw [hdd, h.deriv_eq ht, Real.sq_sqrt hR.le, friedmannRHS]
  field_simp
  ring

/-- The Hubble rate at `t₀`: `ṡ(t₀) = a H₀` on the expanding branch `H₀ > 0`, for
`H₀² = Λ / 3 - a⁻² + 8πG ρ₀ / 3`. -/
lemma deriv_init (ha : 0 < a) {H₀ : ℝ} (hH₀ : 0 < H₀)
    (hH : H₀ ^ 2 = Λ / 3 - (a ^ 2)⁻¹ + 8 * π * G * ρ₀ / 3) : deriv s t₀ = a * H₀ := by
  rw [h.deriv_eq h.lt, h.init]
  have : friedmannRHS Λ G ρ₀ a a = (a * H₀) ^ 2 := by
    rw [mul_pow, hH, friedmannRHS]
    field_simp
  rw [this, Real.sqrt_sq (mul_pos ha hH₀).le]

/-- The future conformal time is at most `r_* = [a √(Λ/3 - a⁻²)]⁻¹`:
`∫_{t₀}^t dt / s ≤ r_*` for every `t ≥ t₀`, since `ṡ ≥ s √(Λ/3 - a⁻²)` once `s ≥ a`. -/
lemma integral_inv_le (ha : 0 < a) (hΛ : (a ^ 2)⁻¹ < Λ / 3) (hGρ : 0 ≤ G * ρ₀) {t : ℝ}
    (ht : t₀ ≤ t) : ∫ u in t₀..t, (s u)⁻¹ ≤ conformalHorizon Λ a := by
  set Hm := √(Λ / 3 - (a ^ 2)⁻¹) with hHm_def
  have hHm : 0 < Hm := Real.sqrt_pos.mpr (by linarith)
  have hsub : Ici t₀ ⊆ Ioi t₁ := Ici_subset_Ioi.mpr h.lt
  have hcont : ContinuousOn (fun u ↦ (s u)⁻¹) (Ioi t₁) := fun u hu ↦
    ((h.hasDerivAt u hu).continuousAt.inv₀ (h.pos u hu).ne').continuousWithinAt
  have hint (u : ℝ) (hu : u ∈ Ici t₀) : IntervalIntegrable (fun u ↦ (s u)⁻¹)
      MeasureTheory.volume t₀ u := by
    refine (hcont.mono ?_).intervalIntegrable
    rw [uIcc_of_le hu]
    exact fun v hv ↦ hsub hv.1
  set φ : ℝ → ℝ := fun u ↦ (∫ v in t₀..u, (s v)⁻¹) + (Hm * s u)⁻¹ with hφ_def
  have hφd (u : ℝ) (hu : u ∈ Ici t₀) : HasDerivAt φ
      ((s u)⁻¹ + -(Hm * √(friedmannRHS Λ G ρ₀ a (s u))) / (Hm * s u) ^ 2) u := by
    have hu' := hsub hu
    have h1 := intervalIntegral.integral_hasDerivAt_right (hint u hu)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi u hu')
      (hcont.continuousAt (isOpen_Ioi.mem_nhds hu'))
    have h2 := ((h.hasDerivAt u hu').const_mul Hm).inv (mul_pos hHm (h.pos u hu')).ne'
    exact h1.add h2
  have hanti : AntitoneOn φ (Ici t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t₀)
      (fun u hu ↦ (hφd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hφd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    have hu := interior_subset hu
    rw [(hφd u hu).deriv]
    have hsu := h.pos u (hsub hu)
    have hau := h.le_of_le hu
    have hlow : s u * Hm ≤ √(friedmannRHS Λ G ρ₀ a (s u)) := by
      have hb := lower_bound_friedmannRHS (Λ := Λ) ha hGρ hau
      calc s u * Hm = √(s u ^ 2 * (Λ / 3 - (a ^ 2)⁻¹)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsu.le]
        _ ≤ _ := Real.sqrt_le_sqrt hb
    rw [neg_div, ← sub_eq_add_neg, sub_nonpos, div_eq_mul_inv, mul_pow, mul_inv]
    calc (s u)⁻¹ = Hm * (s u * Hm) * ((Hm ^ 2)⁻¹ * (s u ^ 2)⁻¹) := by
          field_simp
      _ ≤ Hm * √(friedmannRHS Λ G ρ₀ a (s u)) * ((Hm ^ 2)⁻¹ * (s u ^ 2)⁻¹) := by
          gcongr
  have hφ0 : φ t₀ = conformalHorizon Λ a := by
    simp only [hφ_def, intervalIntegral.integral_same, zero_add, h.init, conformalHorizon,
      mul_comm Hm a]
    rfl
  have hφt := hanti self_mem_Ici ht ht
  rw [hφ0] at hφt
  have hpos : 0 < (Hm * s t)⁻¹ := inv_pos.mpr (mul_pos hHm (h.pos t (hsub ht)))
  simp only [hφ_def] at hφt
  linarith

end IsFriedmannScale

end PseudoRiemannian.FLRW
