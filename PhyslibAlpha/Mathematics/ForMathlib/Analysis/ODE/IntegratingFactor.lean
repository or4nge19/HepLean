/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Integrating factors for integrable scalar coefficients

For a real normed space and an interval-integrable scalar coefficient `k`, a solution of the
homogeneous linear equation `f' = -k • f` is `f a` times the exponential of `-∫ k`.

## i. Overview

The absolutely
continuous formulation allows an almost-everywhere equation. For a continuous classical
solution, testing against continuous linear functionals recovers absolute continuity of each
scalar readout from the equation itself.

## ii. Key results

* `absolutelyContinuousOnInterval_of_hasDerivAt_of_intervalIntegrable`: a continuous function
  with an integrable interior derivative is absolutely continuous.
* `AbsolutelyContinuousOnInterval.eq_exp_neg_integral_smul`: the integrating factor for an
  absolutely continuous solution of an almost-everywhere equation.
* `eq_exp_neg_integral_smul_of_differentiableOn_of_ae`,
  `eq_exp_neg_integral_smul_of_hasDerivAt`: the same for a continuous solution, differentiable in
  the interior.

## iii. Table of contents

- A. Integrating factors for integrable scalar coefficients

## iv. References

* `Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun`
* `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`
* `Mathlib.Analysis.SpecialFunctions.ExpDeriv`
-/

/-!
## A. Integrating factors for integrable scalar coefficients
-/

public section

open Set Filter MeasureTheory
open scoped Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ} {k : ℝ → ℝ}

/-- A continuous real function with an integrable interior derivative is absolutely
continuous up to both endpoints. -/
lemma absolutelyContinuousOnInterval_of_hasDerivAt_of_intervalIntegrable {f g : ℝ → ℝ}
    (hf : ContinuousOn f (uIcc a b)) (hg : IntervalIntegrable g volume a b)
    (hd : ∀ t ∈ uIoo a b, HasDerivAt f (g t) t) : AbsolutelyContinuousOnInterval f a b := by
  have hp := hg.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ f a) a b :=
    (LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (hp.add hc).congr
  intro t ht
  have hsub := (ordConnected_uIcc).uIcc_subset (left_mem_uIcc : a ∈ uIcc a b) ht
  have hsub' : uIoo a t ⊆ uIoo a b := by
    intro x hx
    exact ⟨lt_of_le_of_lt (hsub (left_mem_Icc.mpr min_le_max)).1 hx.1,
      lt_of_lt_of_le hx.2 (hsub (right_mem_Icc.mpr min_le_max)).2⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right (hf.mono hsub)
    (fun x hx ↦ (hd x (hsub' hx)).hasDerivWithinAt) (hg.mono_set hsub)
  change (∫ u in a..t, g u) + f a = f t
  rw [h, sub_add_cancel]

/-- The exponential of the primitive of an integrable coefficient is absolutely
continuous on its interval of integration. -/
lemma IntervalIntegrable.absolutelyContinuousOnInterval_exp_integral
    (hk : IntervalIntegrable k volume a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (∫ u in a..t, k u)) a b := by
  let p (t : ℝ) := ∫ u in a..t, k u
  have hp : AbsolutelyContinuousOnInterval p a b :=
    hk.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  obtain ⟨C, hC⟩ := hp.exists_bound
  obtain ⟨K, hK⟩ := Real.contDiff_exp.contDiffOn.exists_lipschitzOnWith
    (n := 1) one_ne_zero (convex_Icc (-C) C) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (fun t ht ↦ abs_le.mp (hC t ht)) hp

/-- The integrating factor is valid for absolutely continuous normed-space-valued
solutions and an almost-everywhere equation with an integrable coefficient. -/
lemma AbsolutelyContinuousOnInterval.eq_exp_neg_integral_smul {f : ℝ → E}
    (hf : AbsolutelyContinuousOnInterval f a b) (hk : IntervalIntegrable k volume a b)
    (hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt f (-(k t) • f t) t) :
    f b = Real.exp (-(∫ t in a..b, k t)) • f a := by
  let p (t : ℝ) := ∫ u in a..t, k u
  have hExp := hk.absolutelyContinuousOnInterval_exp_integral
  have hZ := hExp.smul hf
  have hdZ : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt ((Real.exp ∘ p) • f) 0 t := by
    filter_upwards [hk.ae_hasDerivAt_integral, hd] with t hpt hft ht
    have hpt' : HasDerivAt p (k t) t := hpt ht a left_mem_uIcc
    have hprod : HasDerivAt ((Real.exp ∘ p) • f)
        (Real.exp (p t) • (-(k t) • f t) + (Real.exp (p t) * k t) • f t) t :=
      hpt'.exp.smul (hft ht)
    rwa [smul_smul, mul_neg, neg_smul, neg_add_cancel] at hprod
  obtain ⟨v, hv⟩ := hZ.const_of_ae_hasDerivAt_zero hdZ
  have he := (hv b right_mem_uIcc).trans (hv a left_mem_uIcc).symm
  change Real.exp (p b) • f b = Real.exp (p a) • f a at he
  simp only [p, intervalIntegral.integral_same, Real.exp_zero, one_smul] at he
  rw [← he, Real.exp_neg, inv_smul_smul₀ (Real.exp_ne_zero _)]

/-- Interior differentiability and an almost-everywhere scalar transport law already
determine both endpoint values. Absolute continuity of scalar evaluations follows from
their integrable derivatives. -/
lemma eq_exp_neg_integral_smul_of_differentiableOn_of_ae {f : ℝ → E}
    (hf : ContinuousOn f (uIcc a b)) (hfd : DifferentiableOn ℝ f (uIoo a b))
    (hk : IntervalIntegrable k volume a b)
    (hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt f (-(k t) • f t) t) :
    f b = Real.exp (-(∫ t in a..b, k t)) • f a := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  let g := L ∘ f
  have hg : ContinuousOn g (uIcc a b) := L.continuous.comp_continuousOn hf
  have hg' : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt g (-(k t) * g t) t := by
    filter_upwards [hd] with t ht hmem
    simpa only [g, Function.comp_apply, map_smul, smul_eq_mul] using
      L.hasFDerivAt.comp_hasDerivAt t (ht hmem)
  have hgi : IntervalIntegrable (deriv g) volume a b := by
    apply (hk.neg.mul_continuousOn hg).congr_ae
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hg'] with t ht hmem using (ht (uIoc_subset_uIcc hmem)).deriv.symm
  have hgd : DifferentiableOn ℝ g (uIoo a b) := L.differentiable.comp_differentiableOn hfd
  have hAC := absolutelyContinuousOnInterval_of_hasDerivAt_of_intervalIntegrable hg hgi
    (fun t ht ↦ hgd.hasDerivAt <| Ioo_mem_nhds ht.1 ht.2)
  simpa only [g, Function.comp_apply, map_smul] using hAC.eq_exp_neg_integral_smul hk hg'

/-- Classical transport with an integrable scalar coefficient. It suffices to solve the
equation in the open interval and extend continuously to its endpoints. -/
lemma eq_exp_neg_integral_smul_of_hasDerivAt {f : ℝ → E}
    (hf : ContinuousOn f (uIcc a b)) (hk : IntervalIntegrable k volume a b)
    (hd : ∀ t ∈ uIoo a b, HasDerivAt f (-(k t) • f t) t) :
    f b = Real.exp (-(∫ t in a..b, k t)) • f a := by
  apply eq_exp_neg_integral_smul_of_differentiableOn_of_ae hf
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt) hk
  filter_upwards [volume.ae_ne (min a b), volume.ae_ne (max a b)] with t h₁ h₂ ht
  exact hd t ⟨lt_of_le_of_ne ht.1 h₁.symm, lt_of_le_of_ne ht.2 h₂⟩
