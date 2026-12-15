/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Monotonicity criteria on a closed interval

A function with a derivative at every point of `[a, c]`, nonpositive on `(a, c)`, is antitone on
`[a, c]`.

## i. Overview

A continuous function that drops below its initial value arbitrarily close to the left
endpoint, and has no critical point below that value, is strictly antitone on the whole interval;
the proof uses a compact minimum and Fermat's theorem, with no continuity of the derivative. The
mirror statement, for a function that rises above its initial value, follows by negation.

## ii. Key results

* `antitoneOn_Icc_of_hasDerivAt`: Mathlib's `antitoneOn_of_hasDerivWithinAt_nonpos` on `[a, c]`,
  with `HasDerivAt` on the closed interval.
* `strictAntiOn_of_deriv_ne_zero_of_frequently_lt`: no turning below the initial value.
* `strictMonoOn_of_deriv_ne_zero_of_frequently_gt`: no turning above the initial value.

## iii. Table of contents

- A. Monotonicity criteria on a closed interval

## iv. References

* `Mathlib.Analysis.Calculus.Deriv.MeanValue`
* `Mathlib.Analysis.Calculus.LocalExtr.Basic`
-/

/-!
## A. Monotonicity criteria on a closed interval
-/

public section

open Set

/-- A function with a derivative at every point of `[a, c]`, nonpositive on `(a, c)`, is antitone
on `[a, c]`. This is Mathlib's `antitoneOn_of_hasDerivWithinAt_nonpos` for `D = Icc a c`, restated
with `HasDerivAt` on the closed interval, which supplies continuity. -/
lemma antitoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a c : ℝ}
    (hf : ∀ x ∈ Icc a c, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ Ioo a c, f' x ≤ 0) :
    AntitoneOn f (Icc a c) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a c)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [interior_Icc] at hx
    exact (hf x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    rw [(hf x (Ioo_subset_Icc_self hx)).deriv]
    exact hneg x hx

/-- No turning below the initial value. If a continuous function decreases arbitrarily
close to the left endpoint and has no critical point below its initial value, it strictly
decreases on the whole interval. Differentiability is needed only below that value. -/
lemma strictAntiOn_of_deriv_ne_zero_of_frequently_lt {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (ha : ∃ᶠ x in nhdsWithin a (Ioi a), f x < f a)
    (hd : ∀ x ∈ Ioo a b, f x < f a → HasDerivAt f (f' x) x ∧ f' x ≠ 0) :
    StrictAntiOn f (Icc a b) := by
  have hneg (x : ℝ) (hx : x ∈ Ioo a b) : f x < f a ∧ f' x < 0 := by
    have hnear : ∀ᶠ y in nhdsWithin a (Ioi a), y ∈ Ioo a x :=
      (show ∀ᶠ y in nhdsWithin a (Ioi a), a < y from self_mem_nhdsWithin).and
        ((eventually_lt_nhds hx.1).filter_mono nhdsWithin_le_nhds)
    obtain ⟨y, hy, hya⟩ := (ha.and_eventually hnear).exists
    have hyx : y ∈ Icc a x := ⟨hya.1.le, hya.2.le⟩
    obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hx.1.le) (hf.mono (Icc_subset_Icc_right hx.2.le))
    have hca : f c < f a := (hmin hyx).trans_lt hy
    have hac : a < c := lt_of_le_of_ne hc.1 (by
      intro he
      exact hca.ne (congrArg f he.symm))
    have hdc := hd c ⟨hac, hc.2.trans_lt hx.2⟩ hca
    have hcx : c = x := by
      by_contra hne
      exact hdc.2 ((hmin.isLocalMin (Icc_mem_nhds hac (hc.2.lt_of_ne hne))).hasDerivAt_eq_zero
        hdc.1)
    subst c
    refine ⟨hca, lt_of_le_of_ne ?_ hdc.2⟩
    have ht : a - x ∈ posTangentConeAt (Icc a x) x :=
      sub_mem_posTangentConeAt_of_segment_subset (by
        rw [segment_symm, segment_eq_Icc hx.1.le])
    have hs := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
      hdc.1.hasDerivWithinAt.hasFDerivWithinAt ht
    have hm : 0 ≤ (a - x) * f' x := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hs
    exact nonpos_of_mul_nonneg_right hm (sub_neg.mpr hx.1)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b) hf (f' := f') ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd x hx (hneg x hx).1).1.hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hneg x hx).2

/-- No turning above the initial value. If a continuous function increases arbitrarily
close to the left endpoint and has no critical point above its initial value, it strictly
increases on the whole interval. Differentiability is needed only above that value. -/
lemma strictMonoOn_of_deriv_ne_zero_of_frequently_gt {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (ha : ∃ᶠ x in nhdsWithin a (Ioi a), f a < f x)
    (hd : ∀ x ∈ Ioo a b, f a < f x → HasDerivAt f (f' x) x ∧ f' x ≠ 0) :
    StrictMonoOn f (Icc a b) := by
  have h := strictAntiOn_of_deriv_ne_zero_of_frequently_lt (f := -f) (f' := -f') hf.neg
    (ha.mono fun x hx ↦ neg_lt_neg hx) fun x hx hlt ↦
      ⟨(hd x hx (neg_lt_neg_iff.mp hlt)).1.neg, neg_ne_zero.mpr (hd x hx (neg_lt_neg_iff.mp hlt)).2⟩
  exact fun x hx y hy hxy ↦ neg_lt_neg_iff.mp (h hx hy hxy)
