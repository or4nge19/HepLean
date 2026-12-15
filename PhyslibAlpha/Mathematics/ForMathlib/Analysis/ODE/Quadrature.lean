/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Autonomous scalar ODEs by quadrature

For `f` continuous and positive on a half-line `(a₀, ∞)`, the autonomous equation `s' = f(s)` is
solved by inverting the quadrature `S ↦ t₀ + ∫_a^S dσ / f(σ)`, a strictly increasing function
with derivative `1 / f`.

## i. Overview

If the quadrature diverges as `S → ∞`, the solution through `(t₀, a)` is
defined on an open half-line `(t₁, ∞)` and tends to infinity
(`exists_hasDerivAt_eq_comp_of_pos`): there is no blow-up in finite time. Solutions of
`s' = f ∘ s` are smooth when `f` is (`contDiffOn_of_hasDerivAt_comp`). The local existence theorem
(Picard–Lindelöf) gives no global solution; in one dimension quadrature does.

## ii. Key results

* `exists_hasDerivAt_eq_comp_of_pos`: global solutions by quadrature.
* `contDiffOn_of_hasDerivAt_comp`: smoothness of solutions of `s' = f ∘ s` for smooth `f`.
  Mathlib's `ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt` proves this on compact intervals for
  time-dependent `C^n` fields on a normed space; here it is the scalar `C^∞` case on an open set.

## iii. Table of contents

- A. Autonomous scalar ODEs by quadrature

## iv. References

* `Mathlib.Analysis.Calculus.Deriv.Inverse`
* `Mathlib.Analysis.Calculus.ContDiff.Deriv`
* `Mathlib.Analysis.Calculus.Deriv.MeanValue`
-/

/-!
## A. Autonomous scalar ODEs by quadrature
-/

public section

open Set Filter Function
open scoped Topology ContDiff

/-- Solutions of `s' = f ∘ s` are smooth when `f` is, by bootstrapping the derivative. -/
lemma contDiffOn_of_hasDerivAt_comp {f s : ℝ → ℝ} {U V : Set ℝ} (hU : IsOpen U)
    (hs : ∀ t ∈ U, HasDerivAt s (f (s t)) t) (hmaps : MapsTo s U V)
    (hf : ContDiffOn ℝ ∞ f V) : ContDiffOn ℝ ∞ s U := by
  have hd : DifferentiableOn ℝ s U := fun t ht ↦ (hs t ht).differentiableAt.differentiableWithinAt
  have hderiv : EqOn (deriv s) (f ∘ s) U := fun t ht ↦ (hs t ht).deriv
  refine contDiffOn_infty.mpr fun n ↦ ?_
  induction n with
  | zero => exact contDiffOn_zero.mpr hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨hd, by simp, ?_⟩
    exact ((hf.of_le (by exact_mod_cast le_top)).comp ih hmaps).congr hderiv

/-- Quadrature for an autonomous scalar ODE: if `f` is continuous and positive on `(a₀, ∞)` and
`∫_a^S dσ / f(σ) → ∞`, the equation `s' = f(s)` has an increasing solution through `(t₀, a)`,
defined on an open half-line `(t₁, ∞)`, `t₁ < t₀`, with values in `(a₀, ∞)` and `s → ∞`. It is
the inverse of `S ↦ t₀ + ∫_a^S dσ / f(σ)`. -/
lemma exists_hasDerivAt_eq_comp_of_pos {f : ℝ → ℝ} {a₀ a : ℝ} (ha : a₀ < a)
    (hf : ContinuousOn f (Ioi a₀)) (hpos : ∀ σ ∈ Ioi a₀, 0 < f σ)
    (htop : Tendsto (fun S ↦ ∫ σ in a..S, (f σ)⁻¹) atTop atTop) (t₀ : ℝ) :
    ∃ t₁ < t₀, ∃ s : ℝ → ℝ, s t₀ = a ∧ StrictMonoOn s (Ioi t₁) ∧ MapsTo s (Ioi t₁) (Ioi a₀) ∧
      (∀ t ∈ Ioi t₁, HasDerivAt s (f (s t)) t) ∧ Tendsto s atTop atTop := by
  set g : ℝ → ℝ := fun σ ↦ (f σ)⁻¹ with hg_def
  have hg : ContinuousOn g (Ioi a₀) := hf.inv₀ fun σ hσ ↦ (hpos σ hσ).ne'
  have hgpos (σ : ℝ) (hσ : σ ∈ Ioi a₀) : 0 < g σ := inv_pos.mpr (hpos σ hσ)
  set τ : ℝ → ℝ := fun S ↦ t₀ + ∫ σ in a..S, g σ with hτ_def
  have hint {S : ℝ} (hS : S ∈ Ioi a₀) : IntervalIntegrable g MeasureTheory.volume a S := by
    refine (hg.mono ?_).intervalIntegrable
    intro σ hσ
    rw [uIcc, mem_Icc] at hσ
    exact lt_of_lt_of_le (lt_min ha hS) hσ.1
  have hτd {S : ℝ} (hS : S ∈ Ioi a₀) : HasDerivAt τ (g S) S := by
    have h := intervalIntegral.integral_hasDerivAt_right (hint hS)
      (hg.stronglyMeasurableAtFilter isOpen_Ioi S hS) (hg.continuousAt (isOpen_Ioi.mem_nhds hS))
    exact h.const_add t₀
  have hτc : ContinuousOn τ (Ioi a₀) := fun S hS ↦ (hτd hS).continuousAt.continuousWithinAt
  have hτmono : StrictMonoOn τ (Ioi a₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi a₀) hτc fun S hS ↦ ?_
    rw [interior_Ioi] at hS
    rw [(hτd hS).deriv]
    exact hgpos S hS
  set a₁ := (a₀ + a) / 2 with ha₁_def
  have ha₀₁ : a₀ < a₁ := by simp only [ha₁_def]; linarith
  have ha₁a : a₁ < a := by simp only [ha₁_def]; linarith
  have hτa : τ a = t₀ := by simp [hτ_def]
  refine ⟨τ a₁, ?_, ?_⟩
  · rw [← hτa]
    exact hτmono ha₀₁ (ha₀₁.trans ha₁a) ha₁a
  have hsub : Ioi a₁ ⊆ Ioi a₀ := Ioi_subset_Ioi ha₀₁.le
  have hsurj (t : ℝ) (ht : t ∈ Ioi (τ a₁)) : ∃ S ∈ Ioi a₁, τ S = t := by
    obtain ⟨S₁, hS₁⟩ := (tendsto_atTop_add_const_left _ t₀ htop).eventually_gt_atTop t |>.and
      (eventually_ge_atTop a) |>.exists
    have hle : a₁ ≤ S₁ := ha₁a.le.trans hS₁.2
    obtain ⟨S, hS, hSt⟩ := intermediate_value_Icc hle (hτc.mono fun σ hσ ↦
      lt_of_lt_of_le ha₀₁ hσ.1) ⟨le_of_lt ht, le_of_lt hS₁.1⟩
    refine ⟨S, lt_of_le_of_ne hS.1 ?_, hSt⟩
    rintro rfl
    exact (ne_of_lt (mem_Ioi.mp ht)) hSt
  set s : ℝ → ℝ := invFunOn τ (Ioi a₁) with hs_def
  have hs_mem (t : ℝ) (ht : t ∈ Ioi (τ a₁)) : s t ∈ Ioi a₁ := invFunOn_mem (hsurj t ht)
  have hs_inv (t : ℝ) (ht : t ∈ Ioi (τ a₁)) : τ (s t) = t := invFunOn_eq (hsurj t ht)
  have hτmono₁ : StrictMonoOn τ (Ioi a₁) := hτmono.mono hsub
  have hs_left (S : ℝ) (hS : S ∈ Ioi a₁) : s (τ S) = S := by
    have hτS : τ S ∈ Ioi (τ a₁) := hτmono ha₀₁ (hsub hS) hS
    exact hτmono₁.injOn (hs_mem _ hτS) hS (hs_inv _ hτS)
  have hsmono : StrictMonoOn s (Ioi (τ a₁)) := by
    intro t ht t' ht' htt'
    by_contra hle
    have := hτmono₁.monotoneOn (hs_mem t' ht') (hs_mem t ht) (not_lt.mp hle)
    rw [hs_inv t ht, hs_inv t' ht'] at this
    exact absurd htt' (not_lt.mpr this)
  have himage : s '' Ioi (τ a₁) = Ioi a₁ := by
    refine Subset.antisymm (fun _ ⟨t, ht, h⟩ ↦ h ▸ hs_mem t ht) fun S hS ↦ ?_
    exact ⟨τ S, hτmono ha₀₁ (hsub hS) hS, hs_left S hS⟩
  have hscont (t : ℝ) (ht : t ∈ Ioi (τ a₁)) : ContinuousAt s t :=
    continuousAt_of_monotoneOn_of_image_mem_nhds hsmono.monotoneOn (isOpen_Ioi.mem_nhds ht)
      (by rw [himage]; exact isOpen_Ioi.mem_nhds (hs_mem t ht))
  refine ⟨s, ?_, hsmono, fun t ht ↦ hsub (hs_mem t ht), fun t ht ↦ ?_, ?_⟩
  · rw [← hτa]
    exact hs_left a ha₁a
  · have h := HasDerivAt.of_local_left_inverse (hscont t ht) (hτd (hsub (hs_mem t ht)))
      (hgpos _ (hsub (hs_mem t ht))).ne'
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun y hy ↦ hs_inv y hy)
    simpa [hg_def] using h
  · refine tendsto_atTop_atTop.mpr fun S ↦ ⟨τ (max S a), fun t ht ↦ ?_⟩
    have hmax : max S a ∈ Ioi a₁ := lt_of_lt_of_le ha₁a (le_max_right S a)
    have hτm : τ (max S a) ∈ Ioi (τ a₁) := hτmono ha₀₁ (hsub hmax) hmax
    have ht' : t ∈ Ioi (τ a₁) := lt_of_lt_of_le hτm ht
    calc S ≤ max S a := le_max_left S a
      _ = s (τ (max S a)) := (hs_left _ hmax).symm
      _ ≤ s t := hsmono.monotoneOn hτm ht' ht
