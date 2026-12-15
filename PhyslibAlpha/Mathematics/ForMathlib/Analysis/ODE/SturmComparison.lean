/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Comparison for the scalar equation `r'' = -r q / 2`

The substitution `θ = 2 r' / r` turns the Riccati equation `θ' = -θ² / 2 - q` into the linear
equation `r'' = -r q / 2`.

## i. Overview

For it this file proves Taylor's formula with integral remainder,
in an arbitrary reparametrization; the tangent-line bound for `q ≥ 0`, with equality exactly
when `q` vanishes; a comparison of two positive solutions through their Wronskian, and
uniqueness from equal data; and the blow-up time of the Riccati inequality `θ' ≤ -θ² / d`. For
`r'' = -q r` with `q` nonincreasing it proves energy decay. Hypotheses are pointwise derivatives
on the open interval and continuity on the closed one.

**Implementation notes**

The factor `1 / 2` is the normalization of the Raychaudhuri equation, in which `θ = 2 r' / r`.
The zero of `r` is needed in `abs_le_abs_of_hasDerivAt_neg_mul_of_eq_zero`: for `q ≡ 1`,
`r = cos` and `p = -sin` give `|p (π / 2)| = 1 > 0 = |p 0|`.

## ii. Key results

* `add_sub_mul_sub_eq_integral_of_hasDerivAt`: `r a + (b - a) r'(a) - r b = ∫ (b - t) r q / 2`.
* `sub_le_mul_sub_and_eq_iff_of_hasDerivAt`: `r b - r a ≤ r'(a) (b - a)`, with equality iff
  `q = 0`.
* `antitoneOn_div_of_hasDerivAt_neg_mul`: if `q₂ ≤ q₁` and the Wronskian is nonpositive at `a`,
  then `r₁ / r₂` is antitone.
* `sub_lt_neg_div_of_deriv_le_neg_sq_div`: `b - a < -d / θ(a)`.
* `antitoneOn_sq_add_mul_sq_of_hasDerivAt`: for `r'' = -q r` with `q` nonincreasing, the energy
  `p² + q r²` is nonincreasing.
* `abs_le_abs_of_hasDerivAt_neg_mul_of_eq_zero`: from a zero of `r`, with `q ≥ 0`,
  `|p| ≤ |p(a)|`.

## iii. Table of contents

- A. Comparison for the scalar equation `r'' = -r q / 2`

## iv. References

* `Mathlib.Analysis.Calculus.Deriv.Inv`
* `Mathlib.Analysis.Calculus.Deriv.MeanValue`
* `Mathlib.Analysis.Calculus.Deriv.Mul`
-/

/-!
## A. Comparison for the scalar equation `r'' = -r q / 2`
-/

public section

open Set MeasureTheory Filter
open scoped Topology

/-- **Riccati substitution** with any coefficient `d`: if `r' = r θ / d` and
`θ' = -θ² / d - q`, then `(r θ / d)' = -r q / d`. The quadratic terms cancel, so `θ = d r' / r`
turns the Riccati equation into `r'' = -r q / d`. For `d = 0` both sides are Lean's `x / 0 = 0`. -/
lemma HasDerivAt.mul_div_of_riccati {r θ : ℝ → ℝ} {t q d : ℝ}
    (hr : HasDerivAt r (r t * θ t / d) t)
    (hθ : HasDerivAt θ (-(θ t ^ 2) / d - q) t) :
    HasDerivAt (fun u ↦ r u * θ u / d) (-r t * q / d) t :=
  ((hr.mul hθ).div_const d).congr_deriv (by ring)

/-- **Riccati substitution.** If `r' = r θ / 2` and `θ' = -θ² / 2 - q`, then
`(r θ / 2)' = -r q / 2`: the case `d = 2` of `HasDerivAt.mul_div_of_riccati`. -/
lemma HasDerivAt.mul_div_two_of_riccati {r θ : ℝ → ℝ} {t q : ℝ}
    (hr : HasDerivAt r (r t * θ t / 2) t)
    (hθ : HasDerivAt θ (-(θ t ^ 2) / 2 - q) t) :
    HasDerivAt (fun u ↦ r u * θ u / 2) (-r t * q / 2) t :=
  hr.mul_div_of_riccati hθ

/-- If `r' = v p` and `L' = -v`, then `(r + L p)' = L p'`. Here `L` is the remaining distance
to an endpoint in a parameter running at rate `v` against the parameter of `p = dr/dλ`. -/
lemma HasDerivAt.add_mul_of_hasDerivAt_neg {r L p : ℝ → ℝ} {t v f : ℝ}
    (hr : HasDerivAt r (v * p t) t) (hL : HasDerivAt L (-v) t) (hp : HasDerivAt p f t) :
    HasDerivAt (fun u ↦ r u + L u * p u) (L t * f) t :=
  (hr.add (hL.mul hp)).congr_deriv (by ring)

/-- Integral remainder in an arbitrary parameter. If `r' = v p`, `L' = -v`, `p' = -f` on
`(a, b)` and `L b = 0`, then `r a + L a p a - r b = ∫ L f`. Only continuity is required at the
endpoints. -/
lemma add_mul_sub_eq_integral_of_hasDerivAt {a b : ℝ} (hab : a ≤ b) {r p L v f : ℝ → ℝ}
    (hr : ContinuousOn r (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hL : ContinuousOn L (Icc a b)) (hb : L b = 0)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt r (v t * p t) t ∧ HasDerivAt L (-v t) t ∧
      HasDerivAt p (-f t) t) (hi : IntervalIntegrable (fun t ↦ L t * f t) volume a b) :
    r a + L a * p a - r b = ∫ t in a..b, L t * f t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hr.add (hL.mul hp))
    (fun t ht ↦ (HasDerivAt.add_mul_of_hasDerivAt_neg (hd t ht).1 (hd t ht).2.1 (hd t ht).2.2
      ).congr_deriv (show L t * -f t = -(L t * f t) by ring)) hi.neg
  simp only [Pi.add_apply, Pi.mul_apply, hb, zero_mul, add_zero, intervalIntegral.integral_neg] at h
  linarith

/-- For `r' = p` and `p' = -r q / 2`, the tangent value `r + (b - ·) p` at `b` has derivative
`-(b - t) r q / 2`. -/
lemma HasDerivAt.add_sub_mul_of_hasDerivAt {r p : ℝ → ℝ} {t b q : ℝ}
    (hd : HasDerivAt r (p t) t) (ha : HasDerivAt p (-r t * q / 2) t) :
    HasDerivAt (fun u ↦ r u + (b - u) * p u) (-(b - t) * r t * q / 2) t :=
  (hd.add (((hasDerivAt_const t b).sub (hasDerivAt_id t)).mul ha)).congr_deriv
    (by simp only [Pi.sub_apply, id_eq]; ring)

/-- **Taylor's formula with integral remainder for `r'' = -r q / 2`**:
`r a + (b - a) r'(a) - r b = ∫ (b - t) r q / 2`. The coefficient `q` may change sign, and only
continuity is required at the endpoints. -/
lemma add_sub_mul_sub_eq_integral_of_hasDerivAt {a b : ℝ} (hab : a ≤ b) {r p q : ℝ → ℝ}
    (hc : ContinuousOn r (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt r (p t) t)
    (ha : ∀ t ∈ Ioo a b, HasDerivAt p (-r t * q t / 2) t)
    (hi : IntervalIntegrable (fun t ↦ (b - t) * r t * q t / 2) volume a b) :
    r a + (b - a) * p a - r b = ∫ t in a..b, (b - t) * r t * q t / 2 := by
  let L := fun t ↦ b - t
  let f := fun t ↦ r t * q t / 2
  have he : (fun t ↦ L t * f t) = fun t ↦ (b - t) * r t * q t / 2 :=
    funext fun _ ↦ by dsimp [L, f]; ring
  have hL (t : ℝ) : HasDerivAt L (-1) t := by
    simpa only [Pi.sub_def, id_eq, zero_sub, L] using (hasDerivAt_const t b).sub (hasDerivAt_id t)
  have H := add_mul_sub_eq_integral_of_hasDerivAt (v := fun _ ↦ 1) (L := L) (f := f) hab hc hp
    (continuousOn_const.sub continuousOn_id) (sub_self b)
    (fun t ht ↦ ⟨(hd t ht).congr_deriv (one_mul _).symm, hL t,
      (ha t ht).congr_deriv (by dsimp [f]; ring)⟩) (by rwa [he])
  rwa [he] at H

/-- Tangent-line bound and rigidity for `r'' = -r q / 2`: a positive solution with `q ≥ 0`
lies below its tangent line at `a`, `r b - r a ≤ r'(a) (b - a)`, with equality iff `q = 0` on
`(a, b)`. The tangent value `r(t) + (b - t) r'(t)` is antitone. Continuity at the endpoints
suffices, so `r` may vanish at `a`. -/
lemma sub_le_mul_sub_and_eq_iff_of_hasDerivAt {a b : ℝ} (hab : a ≤ b) {r p q : ℝ → ℝ}
    (hc : ContinuousOn r (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt r (p t) t)
    (ha : ∀ t ∈ Ioo a b, HasDerivAt p (-r t * q t / 2) t)
    (hr : ∀ t ∈ Ioo a b, 0 < r t) (hq : ∀ t ∈ Ioo a b, 0 ≤ q t) :
    r b - r a ≤ p a * (b - a) ∧
      (r b - r a = p a * (b - a) ↔ ∀ t ∈ Ioo a b, q t = 0) := by
  let F := fun t ↦ r t + (b - t) * p t
  have hFc : ContinuousOn F (Icc a b) :=
    hc.add ((continuousOn_const.sub continuousOn_id).mul hp)
  have hFd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt F (-(b - t) * r t * q t / 2) t := by
    exact HasDerivAt.add_sub_mul_of_hasDerivAt (hd t ht) (ha t ht)
  have hanti : AntitoneOn F (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hFc
      (f' := fun t ↦ -(b - t) * r t * q t / 2)
    · intro t ht
      exact (hFd t (by simpa using ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (hr t ht).le) (hq t ht))
        (by norm_num)
  have hFa : F a = r a + (b - a) * p a := rfl
  have hFb : F b = r b := by simp [F]
  have hab' := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  rw [hFa, hFb] at hab'
  refine ⟨by linarith, ?_, ?_⟩
  · intro he t ht
    have he' : F a = F b := by rw [hFa, hFb]; linarith
    have hconst : F =ᶠ[𝓝 t] fun _ ↦ F a := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact le_antisymm (hanti (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self hs) hs.1.le)
        (he' ▸ hanti (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr hab) hs.2.le)
    have hz := (hFd t ht).unique ((hasDerivAt_const t (F a)).congr_of_eventuallyEq hconst)
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (by norm_num)) with h | h
    · rcases mul_eq_zero.mp h with h | h
      · linarith [ht.2]
      · linarith [hr t ht]
    · exact h
  · intro hz
    have hmono : MonotoneOn F (Icc a b) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hFc (f' := fun _ ↦ 0)
      · intro t ht
        rw [interior_Icc] at ht
        simpa [hz t ht] using (hFd t ht).hasDerivWithinAt (s := Ioo a b)
      · simp
    have h := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    rw [hFa, hFb] at h
    linarith

/-- Comparison of two solutions of `rᵢ'' = -rᵢ qᵢ / 2` through their Wronskian: if `q₂ ≤ q₁`,
`r₁ ≥ 0`, `r₂ > 0` and the Wronskian `r₁' r₂ - r₁ r₂'` is nonpositive at `a`, then `r₁ / r₂` is
antitone on `[a, b]`. -/
lemma antitoneOn_div_of_hasDerivAt_neg_mul {a b : ℝ} {r₁ p₁ q₁ r₂ p₂ q₂ : ℝ → ℝ}
    (hr₁ : ContinuousOn r₁ (Icc a b)) (hv₁ : ContinuousOn p₁ (Icc a b))
    (hr₂ : ContinuousOn r₂ (Icc a b)) (hv₂ : ContinuousOn p₂ (Icc a b))
    (hd₁ : ∀ t ∈ Ioo a b, HasDerivAt r₁ (p₁ t) t ∧ HasDerivAt p₁ (-r₁ t * q₁ t / 2) t)
    (hd₂ : ∀ t ∈ Ioo a b, HasDerivAt r₂ (p₂ t) t ∧ HasDerivAt p₂ (-r₂ t * q₂ t / 2) t)
    (h₁ : ∀ t ∈ Ioo a b, 0 ≤ r₁ t) (h₂ : ∀ t ∈ Icc a b, 0 < r₂ t)
    (hq : ∀ t ∈ Ioo a b, q₂ t ≤ q₁ t) (hinit : p₁ a * r₂ a ≤ r₁ a * p₂ a) :
    AntitoneOn (fun t ↦ r₁ t / r₂ t) (Icc a b) := by
  let W := fun t ↦ p₁ t * r₂ t - r₁ t * p₂ t
  have hw : AntitoneOn W (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      ((hv₁.mul hr₂).sub (hr₁.mul hv₂)) (f' := fun t ↦ r₁ t * r₂ t * (q₂ t - q₁ t) / 2)
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨h1, hp1⟩ := hd₁ t ht
      obtain ⟨h2, hp2⟩ := hd₂ t ht
      exact (((hp1.mul h2).sub (h1.mul hp2)).congr_deriv (by ring)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (h₁ t ht) (h₂ t (Ioo_subset_Icc_self ht)).le) (sub_nonpos.mpr (hq t ht)))
        (by norm_num)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (hr₁.div hr₂ fun t ht ↦ (h₂ t ht).ne') (f' := fun t ↦ W t / (r₂ t ^ 2))
  · intro t ht
    rw [interior_Icc] at ht
    exact ((hd₁ t ht).1.div (hd₂ t ht).1 (h₂ t (Ioo_subset_Icc_self ht)).ne').hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have h := hw (left_mem_Icc.mpr (ht.1.trans ht.2).le) (Ioo_subset_Icc_self ht) ht.1.le
    exact div_nonpos_of_nonpos_of_nonneg (h.trans (sub_nonpos.mpr hinit)) (sq_nonneg _)

/-- Two positive solutions of `r'' = -r q / 2` with the same value and derivative at `a` agree on
`[a, b]`. -/
lemma eqOn_of_hasDerivAt_neg_mul {a b : ℝ} {r₁ p₁ r₂ p₂ q : ℝ → ℝ}
    (hr₁ : ContinuousOn r₁ (Icc a b)) (hv₁ : ContinuousOn p₁ (Icc a b))
    (hr₂ : ContinuousOn r₂ (Icc a b)) (hv₂ : ContinuousOn p₂ (Icc a b))
    (hd₁ : ∀ t ∈ Ioo a b, HasDerivAt r₁ (p₁ t) t ∧ HasDerivAt p₁ (-r₁ t * q t / 2) t)
    (hd₂ : ∀ t ∈ Ioo a b, HasDerivAt r₂ (p₂ t) t ∧ HasDerivAt p₂ (-r₂ t * q t / 2) t)
    (h₁ : ∀ t ∈ Icc a b, 0 < r₁ t) (h₂ : ∀ t ∈ Icc a b, 0 < r₂ t)
    (hr : r₁ a = r₂ a) (hp : p₁ a = p₂ a) : EqOn r₁ r₂ (Icc a b) := by
  have h12 := antitoneOn_div_of_hasDerivAt_neg_mul hr₁ hv₁ hr₂ hv₂ hd₁ hd₂
    (fun t ht ↦ (h₁ t (Ioo_subset_Icc_self ht)).le) h₂ (fun _ _ ↦ le_rfl) (by rw [hr,hp,mul_comm])
  have h21 := antitoneOn_div_of_hasDerivAt_neg_mul hr₂ hv₂ hr₁ hv₁ hd₂ hd₁
    (fun t ht ↦ (h₂ t (Ioo_subset_Icc_self ht)).le) h₁ (fun _ _ ↦ le_rfl) (by rw [hr,hp,mul_comm])
  intro t ht
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  have h₁₂ := h12 ha ht ht.1
  have h₂₁ := h21 ha ht ht.1
  dsimp only at h₁₂ h₂₁
  rw [hr, div_self (h₂ a ha).ne'] at h₁₂ h₂₁
  exact le_antisymm ((div_le_one (h₂ t ht)).1 h₁₂) ((div_le_one (h₁ t ht)).1 h₂₁)

/-- **Riccati blow-up.** If `θ' ≤ -θ² / d` with `d > 0` and `θ(a) < 0`, then `θ` stays negative,
`(b - a) / d ≤ θ(b)⁻¹ - θ(a)⁻¹`, and so `b - a < -d / θ(a)`: a solution can exist for less than
`d / |θ(a)|`. Continuity at the endpoints suffices. -/
lemma sub_lt_neg_div_of_deriv_le_neg_sq_div {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d)
    {θ : ℝ → ℝ} (hc : ContinuousOn θ (Icc a b)) (hθ : ∀ t ∈ Ioo a b, DifferentiableAt ℝ θ t)
    (hR : ∀ t ∈ Ioo a b, deriv θ t ≤ -(θ t ^ 2 / d)) (ha : θ a < 0) :
    θ b < 0 ∧ (b-a)/d ≤ (θ b)⁻¹ - (θ a)⁻¹ ∧ b-a < -d / θ a := by
  have hdec : AntitoneOn θ (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hc (f' := deriv θ)
    · intro t ht
      rw [interior_Icc] at ht
      exact (hθ t ht).hasDerivAt.hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hR t ht).trans (neg_nonpos.mpr (div_nonneg (sq_nonneg _) hd.le))
  have hneg (t : ℝ) (ht : t ∈ Icc a b) : θ t < 0 :=
    (hdec (left_mem_Icc.mpr hab) ht ht.1).trans_lt ha
  have hinc : MonotoneOn (fun t ↦ (θ t)⁻¹ - t/d) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      ((hc.inv₀ (fun t ht ↦ (hneg t ht).ne)).sub (continuousOn_id.div_const d))
      (f' := fun t ↦ -deriv θ t / θ t ^ 2 - 1 / d)
    · intro t ht
      rw [interior_Icc] at ht
      exact (((hθ t ht).hasDerivAt.inv (hneg t (Ioo_subset_Icc_self ht)).ne).sub
        ((hasDerivAt_id t).div_const d)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hs := sq_pos_of_neg (hneg t (Ioo_subset_Icc_self ht))
      apply sub_nonneg.mpr
      rw [le_div_iff₀ hs]
      rw [one_div_mul_eq_div]
      linarith only [hR t ht]
  have hb := hneg b (right_mem_Icc.mpr hab)
  have h := hinc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp only at h
  have hr : (b-a)/d ≤ (θ b)⁻¹ - (θ a)⁻¹ := by rw [sub_div]; linarith only [h]
  have hh : (b-a)/d < -(θ a)⁻¹ := by linarith only [hr, inv_lt_zero.mpr hb]
  refine ⟨hb, hr, ?_⟩
  simpa only [div_eq_mul_inv, neg_mul, mul_neg, mul_comm d] using (div_lt_iff₀ hd).mp hh

/-- Energy decay for `r'' = -q r` with a nonincreasing coefficient, in an arbitrary
parametrization: if `r' = w p` and `p' = -w q r` on `(a, b)`, and `q' ≤ 0` there, then the energy
`p² + q r²` is antitone on `[a, b]`; its derivative is `q' r²`. -/
lemma antitoneOn_sq_add_mul_sq_of_hasDerivAt {a b : ℝ} {r p q q' w : ℝ → ℝ}
    (hrc : ContinuousOn r (Icc a b)) (hpc : ContinuousOn p (Icc a b))
    (hqc : ContinuousOn q (Icc a b))
    (hr : ∀ t ∈ Ioo a b, HasDerivAt r (w t * p t) t)
    (hp : ∀ t ∈ Ioo a b, HasDerivAt p (-(w t * q t * r t)) t)
    (hq : ∀ t ∈ Ioo a b, HasDerivAt q (q' t) t) (hq' : ∀ t ∈ Ioo a b, q' t ≤ 0) :
    AntitoneOn (fun t ↦ p t ^ 2 + q t * r t ^ 2) (Icc a b) := by
  have hE (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun t ↦ p t ^ 2 + q t * r t ^ 2) (q' t * r t ^ 2) t := by
    refine (((hp t ht).pow 2).add ((hq t ht).mul ((hr t ht).pow 2))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ((hpc.pow 2).add (hqc.mul (hrc.pow 2)))
    (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rw [interior_Icc] at ht
    exact (hE t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht
    rw [(hE t ht).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (hq' t ht) (sq_nonneg _)

/-- The slope from a zero of `r'' = -q r`, `0 ≤ q` nonincreasing, is bounded by its initial
value: under the hypotheses of `antitoneOn_sq_add_mul_sq_of_hasDerivAt`, with `q ≥ 0` and
`r a = 0`, `|p t| ≤ |p a|` on `[a, b]`, since `p t² ≤ p t² + q t r t² ≤ p a²`. -/
lemma abs_le_abs_of_hasDerivAt_neg_mul_of_eq_zero {a b : ℝ} {r p q q' w : ℝ → ℝ}
    (hrc : ContinuousOn r (Icc a b)) (hpc : ContinuousOn p (Icc a b))
    (hqc : ContinuousOn q (Icc a b))
    (hr : ∀ t ∈ Ioo a b, HasDerivAt r (w t * p t) t)
    (hp : ∀ t ∈ Ioo a b, HasDerivAt p (-(w t * q t * r t)) t)
    (hq : ∀ t ∈ Ioo a b, HasDerivAt q (q' t) t) (hq' : ∀ t ∈ Ioo a b, q' t ≤ 0)
    (hq0 : ∀ t ∈ Icc a b, 0 ≤ q t) (hr0 : r a = 0) {t : ℝ} (ht : t ∈ Icc a b) :
    |p t| ≤ |p a| := by
  have hE := antitoneOn_sq_add_mul_sq_of_hasDerivAt hrc hpc hqc hr hp hq hq'
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [hr0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at hE
  exact sq_le_sq.mp (le_trans (le_add_of_nonneg_right (mul_nonneg (hq0 t ht) (sq_nonneg _))) hE)
