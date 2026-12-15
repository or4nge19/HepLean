/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.IntegratingFactor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

import PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Grönwall's estimate with integrable growth and forcing

An almost-everywhere upper bound on the norm of the derivative controls a path in a real
normed space.

## i. Overview

Both the growth coefficient and forcing may be unbounded, including at the
endpoint where the data are prescribed; Mathlib's `norm_le_gronwallBound_of_norm_deriv_right_le`
has constant coefficients. The proof applies the scalar integrating factor to the norm of the
path, whose absolute continuity follows by bounding every displacement by the integral of the
speed bound.

## ii. Key results

* `AbsolutelyContinuousOnInterval.le_exp_integral_mul_add_integral`: the scalar Grönwall
  inequality for an absolutely continuous subsolution with integrable coefficients.
* `norm_le_exp_integral_mul_add_integral_of_norm_deriv_le`: the inhomogeneous Grönwall
  inequality for the norm of a path.
* `eq_zero_iff_of_norm_deriv_le_mul_of_intervalIntegrable`: a homogeneous norm inequality
  propagates a zero in both time directions.

## iii. Table of contents

- A. Grönwall's estimate with integrable growth and forcing

## iv. References

* `Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral`
* `Mathlib.MeasureTheory.Measure.Haar.Unique`
-/

/-!
## A. Grönwall's estimate with integrable growth and forcing
-/

public section

open Set MeasureTheory Filter
open scoped Topology Interval

/-- Scalar Grönwall inequality for an absolutely continuous subsolution with signed
integrable growth and forcing. The differential inequality is imposed almost everywhere. -/
lemma AbsolutelyContinuousOnInterval.le_exp_integral_mul_add_integral
    {r k q : ℝ → ℝ} {a b : ℝ} (hr : AbsolutelyContinuousOnInterval r a b) (hab : a ≤ b)
    (hk : IntervalIntegrable k volume a b) (hq : IntervalIntegrable q volume a b)
    (hB : ∀ᵐ t, t ∈ Ioo a b → deriv r t ≤ k t * r t + q t) :
    r b ≤ Real.exp (∫ t in a..b, k t) * (r a +
      ∫ t in a..b, Real.exp (-(∫ u in a..t, k u)) * q t) := by
  let w (t : ℝ) := Real.exp (∫ x in a..t, -k x)
  have hw : AbsolutelyContinuousOnInterval w a b :=
    hk.neg.absolutelyContinuousOnInterval_exp_integral
  have hprod := hw.fun_mul hr
  have hint : w b * r b - w a * r a ≤ ∫ t in a..b, w t * q t := by
    rw [← hprod.integral_deriv_eq_sub]
    apply intervalIntegral.integral_mono_ae_restrict hab hprod.intervalIntegrable_deriv
      (hq.continuousOn_mul hw.continuousOn)
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hk.neg.ae_hasDerivAt_integral, hB, hr.ae_differentiableAt,
      volume.ae_ne a, volume.ae_ne b] with t hkt hBt hrt hta htb ht
    have ht' : t ∈ uIcc a b := by simpa only [uIcc_of_le hab] using ht
    have hwt : HasDerivAt w (w t * -k t) t := (hkt ht' a left_mem_uIcc).exp
    have hrt' := (hrt ht').hasDerivAt
    have hto : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩
    have hdiff := hBt hto
    change deriv (w * r) t ≤ _
    rw [(hwt.mul hrt').deriv]
    have hwpos : 0 < w t := Real.exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left hdiff hwpos.le]
  have hw' (t : ℝ) : w t = Real.exp (-(∫ x in a..t, k x)) := by
    simp only [w, intervalIntegral.integral_neg]
  simp only [hw', intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul] at hint
  rw [← div_le_iff₀' (Real.exp_pos _), div_eq_inv_mul, ← Real.exp_neg]
  change Real.exp (-(∫ x in a..b, k x)) * r b ≤ _
  linarith

/-- Inhomogeneous Grönwall inequality with time-dependent integrable coefficients, an
almost-everywhere differential inequality in the interior, and continuous endpoint data. -/
lemma norm_le_exp_integral_mul_add_integral_of_norm_deriv_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {k q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hk : IntervalIntegrable k volume a b) (hq : IntervalIntegrable q volume a b)
    (hB : ∀ᵐ t, t ∈ Ioo a b → ‖deriv f t‖ ≤ k t * ‖f t‖ + q t) :
    ‖f b‖ ≤ Real.exp (∫ t in a..b, k t) * (‖f a‖ +
      ∫ t in a..b, Real.exp (-(∫ u in a..t, k u)) * q t) := by
  let r (t : ℝ) := ‖f t‖
  let B (t : ℝ) := k t * r t + q t
  let p (t : ℝ) := ∫ x in a..t, B x
  have hBi : IntervalIntegrable B volume a b :=
    (hk.mul_continuousOn (by simpa only [uIcc_of_le hab] using hc.norm)).add hq
  have hp : AbsolutelyContinuousOnInterval p a b :=
    hBi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hinc {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      |r y - r x| ≤ p y - p x := by
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hopen : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
    have hxyi : IntervalIntegrable B volume x y :=
      hBi.mono_set (by simpa only [uIcc_of_le hxy, uIcc_of_le hab] using hsub)
    have hax := hBi.mono_set (ordConnected_uIcc.uIcc_subset left_mem_uIcc
      (show x ∈ uIcc a b by rwa [uIcc_of_le hab]))
    have he := norm_sub_le_integral_of_norm_deriv_le_of_le hxy (hc.mono hsub) (hd.mono hopen)
      (hB.mono fun t ht hxt ↦ ht (hopen hxt)) hxyi
    have hadd := intervalIntegral.integral_add_adjacent_intervals hax hxyi
    change |‖f y‖ - ‖f x‖| ≤ (∫ z in a..y, B z) - ∫ z in a..x, B z
    linarith [abs_norm_sub_norm_le (f y) (f x)]
  have hr : AbsolutelyContinuousOnInterval r a b := by
    apply hp.of_dist_le
    intro x hx y hy
    rw [uIcc_of_le hab] at hx hy
    rcases le_total x y with h | h
    · simpa only [Real.dist_eq, abs_sub_comm (r x), abs_sub_comm (p x)] using
        (hinc hx hy h).trans (le_abs_self _)
    · exact (hinc hy hx h).trans (le_abs_self _)
  apply hr.le_exp_integral_mul_add_integral hab hk hq
  filter_upwards [hB] with t h ht
  exact ((le_abs_self _).trans
    (abs_deriv_norm_le (hd.differentiableAt (isOpen_Ioo.mem_nhds ht)))).trans (h ht)

/-- A homogeneous norm inequality with an integrable growth bound propagates a zero in
both time directions. It applies to noncommuting time-dependent operators through a bound
on their norms. -/
lemma eq_zero_iff_of_norm_deriv_le_mul_of_intervalIntegrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hk : IntervalIntegrable k volume a b)
    (hB : ∀ᵐ t, t ∈ Ioo a b → ‖deriv f t‖ ≤ k t * ‖f t‖) : f a = 0 ↔ f b = 0 := by
  have forward {g : ℝ → E} {L : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
      (hg : ContinuousOn g (Icc c d)) (hg' : DifferentiableOn ℝ g (Ioo c d))
      (hL : IntervalIntegrable L volume c d)
      (hbound : ∀ᵐ t, t ∈ Ioo c d → ‖deriv g t‖ ≤ L t * ‖g t‖) (h₀ : g c = 0) : g d = 0 := by
    have h := norm_le_exp_integral_mul_add_integral_of_norm_deriv_le hcd hg hg' hL
      (intervalIntegrable_const (c := (0 : ℝ)))
      (hbound.mono fun t h ht ↦ by simpa only [add_zero] using h ht)
    simpa [h₀] using h
  refine ⟨forward hab hc hd hk hB, ?_⟩
  intro hb
  have hcc : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) := fun _ ht ↦
    ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
  have hop : MapsTo Neg.neg (Ioo (-b) (-a)) (Ioo a b) := fun _ ht ↦
    ⟨lt_neg.mp ht.2, neg_lt.mp ht.1⟩
  have h := forward (g := f ∘ Neg.neg) (L := fun t ↦ k (-t)) (neg_le_neg hab)
    (hc.comp continuousOn_neg hcc) (hd.comp differentiable_neg.differentiableOn hop)
    (((IntervalIntegrable.iff_comp_neg (by finiteness)).mp hk).symm) ?_ (by simpa using hb)
  · simpa using h
  · filter_upwards
      [(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hB]
      with t htB ht
    have hdt := hd.hasDerivAt (isOpen_Ioo.mem_nhds (hop ht))
    rw [(hdt.scomp t (hasDerivAt_neg t)).deriv]
    simpa using htB (hop ht)
