/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The primitive of a function continuous on a closed interval

For `f` continuous on `[a, b]`, the primitive `x ↦ ∫_a^x f` is continuous on `[a, b]` and has
derivative `f x` at every interior point `x`.

## i. Overview

These are Mathlib's
`intervalIntegral.continuousOn_primitive_interval` and `intervalIntegral.integral_hasDerivAt_right`,
restated with continuity on the closed interval as the only hypothesis on `f`, the form in which
monotonicity arguments on `[a, b]` use the fundamental theorem of calculus.

## ii. Key results

* `ContinuousOn.continuousOn_primitive_Icc`, `ContinuousOn.hasDerivAt_primitive_of_mem_Ioo`:
  the primitive is continuous on `[a, b]` and has derivative `f x` at every `x ∈ (a, b)`.
* `ContinuousOn.hasDerivAt_primitive_of_isOpen`: the same on an open order-connected set, from
  any base point in it.
* `intervalIntegral.integral_one_sub_div_sq_mul` expresses a quadratic weighted
  integral through the second primitive.
* `intervalIntegral.exists_le_integral_one_sub_div_sq_mul` transfers an eventual
  lower bound on the first primitive to those weighted integrals.

## iii. Table of contents

- A. The primitive of a function continuous on a closed interval

## iv. References

* `Mathlib.MeasureTheory.Integral.DominatedConvergence`
* `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`
* `Mathlib.Analysis.Calculus.Deriv.Mul`
-/

/-!
## A. The primitive of a function continuous on a closed interval
-/

public section

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ}

/-- The primitive `x ↦ ∫_a^x f` of a function continuous on `[a, b]` is continuous on `[a, b]`. -/
lemma ContinuousOn.continuousOn_primitive_Icc (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b) :
    ContinuousOn (fun x ↦ ∫ t in a..x, f t) (Icc a b) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
    (f := f) (by rw [uIcc_of_le hab]; exact hf.integrableOn_Icc)
  rwa [uIcc_of_le hab] at this

/-- **Fundamental theorem of calculus at an interior point**: the primitive of a function
continuous on `[a, b]` has derivative `f x` at every `x ∈ (a, b)`. -/
lemma ContinuousOn.hasDerivAt_primitive_of_mem_Ioo [CompleteSpace E]
    (hf : ContinuousOn f (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y ↦ ∫ t in a..y, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)).intervalIntegrable)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- **Fundamental theorem of calculus on an open interval**: for `f` continuous on an open
order-connected set `U`, the primitive `x ↦ ∫_u^x f` from any `u ∈ U` has derivative `f x` at
every `x ∈ U`. -/
lemma ContinuousOn.hasDerivAt_primitive_of_isOpen [CompleteSpace E] {U : Set ℝ}
    (hf : ContinuousOn f U) (hU : IsOpen U) (hc : U.OrdConnected) {u x : ℝ} (hu : u ∈ U)
    (hx : x ∈ U) : HasDerivAt (fun y ↦ ∫ t in u..y, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (hc.uIcc_subset hu hx)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter hU x hx) (hf.continuousAt (hU.mem_nhds hx))

open Filter

/-- The quadratic weight gives twice the mean of the second primitive divided by
the interval length. Differentiating the two boundary terms together cancels the
first primitive. -/
lemma intervalIntegral.integral_one_sub_div_sq_mul {g : ℝ → ℝ}
    (hb : 0 < b) (hg : ContinuousOn g (Icc 0 b)) :
    (∫ t in (0 : ℝ)..b, (1 - t / b)^2 * g t) =
      2 / b^2 * ∫ t in (0 : ℝ)..b, ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, g r := by
  let G := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  let H := fun t ↦ ∫ s in (0 : ℝ)..t, G s
  let w := fun t : ℝ ↦ 1 - t / b
  have hG : ContinuousOn G (Icc 0 b) := hg.continuousOn_primitive_Icc hb.le
  have hH : ContinuousOn H (Icc 0 b) := hG.continuousOn_primitive_Icc hb.le
  have hw : Continuous w := by
    unfold w
    fun_prop
  have h₁ : IntervalIntegrable (fun t ↦ w t ^ 2 * g t) volume 0 b :=
    ((hw.pow 2).continuousOn.mul hg).intervalIntegrable_of_Icc hb.le
  have h₂ : IntervalIntegrable (fun t ↦ 2 / b^2 * H t) volume 0 b :=
    (continuousOn_const.mul hH).intervalIntegrable_of_Icc hb.le
  have he : (∫ t in (0 : ℝ)..b, w t ^ 2 * g t - 2 / b^2 * H t) = 0 := by
    let P := fun t ↦ w t ^ 2 * G t + (2 / b) * w t * H t
    have hc : ContinuousOn P (Icc 0 b) :=
      ((hw.pow 2).continuousOn.mul hG).add ((continuousOn_const.mul hw.continuousOn).mul hH)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hc _ (h₁.sub h₂)]
    · simp [P, G, H, w, hb.ne']
    intro t ht
    have hwt : HasDerivAt w (-(1 / b)) t :=
      ((hasDerivAt_id' t).div_const b).const_sub 1
    have hGt : HasDerivAt G (g t) t := hg.hasDerivAt_primitive_of_mem_Ioo ht
    have hHt : HasDerivAt H (G t) t := hG.hasDerivAt_primitive_of_mem_Ioo ht
    convert ((hwt.pow 2).mul hGt).add ((hwt.const_mul (2 / b)).mul hHt) using 1
    simp only [Pi.pow_apply]
    ring
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
    sub_eq_zero] at he
  exact he

/-- An eventual lower bound on the primitive yields the same lower bound for
quadratically weighted integrals up to a single error of order `1 / b`. The bound
allows arbitrary sign changes and does not require convergence at infinity. -/
lemma intervalIntegral.exists_le_integral_one_sub_div_sq_mul {g : ℝ → ℝ} {c : ℝ}
    (hg : ContinuousOn g (Ici 0)) (hc : ∀ᶠ t in atTop, c ≤ ∫ r in (0 : ℝ)..t, g r) :
    ∃ C : ℝ, ∀ b : ℝ, 0 < b → c - C / b ≤ ∫ t in (0 : ℝ)..b, (1 - t / b)^2 * g t := by
  let G := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  let H := fun t ↦ ∫ s in (0 : ℝ)..t, G s
  have hG {t : ℝ} (ht : 0 ≤ t) : ContinuousOn G (Icc 0 t) :=
    (hg.mono Icc_subset_Ici_self).continuousOn_primitive_Icc ht
  have hH {t : ℝ} (ht : 0 ≤ t) : ContinuousOn H (Icc 0 t) :=
    (hG ht).continuousOn_primitive_Icc ht
  obtain ⟨T, hT, h⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (eventually_forall_ge_atTop.mpr hc)).exists
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT)
    ((hH hT).sub (continuousOn_const.mul continuousOn_id) :
      ContinuousOn (fun t ↦ H t - c * t) (Icc 0 T))
  let D := c * x - H x
  have hl (t : ℝ) (ht : 0 ≤ t) : c * t - D ≤ H t := by
    rcases le_total t T with htT | htT
    · have h₀ : H x - c * x ≤ H t - c * t := hmin ⟨ht, htT⟩
      unfold D
      linarith
    have h₀ : H x - c * x ≤ H T - c * T := hmin ⟨hT, le_rfl⟩
    have hi := ((hG ht).mono (Icc_subset_Icc_left hT)).intervalIntegrable_of_Icc
      (μ := volume) htT
    have hm := integral_mono_on htT (intervalIntegrable_const (c := c)) hi
      (fun s hs ↦ h s hs.1)
    rw [integral_const, smul_eq_mul] at hm
    have he : H T + (∫ s in T..t, G s) = H t :=
      integral_add_adjacent_intervals ((hG hT).intervalIntegrable_of_Icc hT) hi
    unfold D
    linarith
  refine ⟨2 * D, fun b hb ↦ ?_⟩
  have hf : Continuous (fun t : ℝ ↦ c * t - D) := by fun_prop
  have hm := integral_mono_on hb.le (hf.intervalIntegrable (μ := volume) _ _)
    ((hH hb.le).intervalIntegrable_of_Icc hb.le) (fun t ht ↦ hl t ht.1)
  have he : (∫ t in (0 : ℝ)..b, c * t - D) = c * b^2 / 2 - D * b := by
    let P := fun t : ℝ ↦ c * t^2 / 2 - D * t
    have hd (t : ℝ) : HasDerivAt P (c * t - D) t := by
      convert ((((hasDerivAt_id' t).pow 2).const_mul c).div_const 2).sub
        ((hasDerivAt_id' t).const_mul D) using 1
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hf.intervalIntegrable _ _)]
    simp [P]
  rw [he] at hm
  rw [integral_one_sub_div_sq_mul hb (hg.mono Icc_subset_Ici_self)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 / b^2))
  apply le_of_eq
  field_simp
