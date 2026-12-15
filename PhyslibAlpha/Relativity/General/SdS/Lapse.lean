/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Schwarzschild–de Sitter lapse and its horizons

The Schwarzschild–de Sitter metric function is `SdS.lapse m Λ r = 1 − 2m/r − Λr²/3`
(`m = GM`; [CK], (2.2)); its positive roots are the horizons.

## i. Overview

At a root `r` set `η := Λr² − 1`;
then `2 − η = 6m/r` turns every statement about `η` into one about `m/r`.

Clearing the pole, `r F(r) = r − 2m − Λr³/3` is a cubic without `r²` term, so by **Vieta's
formulas** three distinct roots sum to zero and at most two roots are positive. In the
sub-extremal regime `9m²Λ < 1` the intermediate value theorem puts one root in `(2m, 3m)` and one
beyond `3m`; these are the black-hole and cosmological horizons `r_b`, `r_c`, and
`η(r_c) ∈ (0, 2)`. The static region `{r > 0, F(r) > 0}` is nonempty exactly when `m ≤ 0` or
`9m²Λ < 1`. With `γ = 16πG e^{2πt₀/β_c}` and `δ = 2 − η(r_c)`, the recoil coupling
`κ = 3γ/(4πδ)` is `(2r_c/M) e^{2πt₀/β_c}`, independent of `G`. On the degree-one harmonics of
`S²`, whose reproducing kernel is `3 cos Θ / (4π)` (`Θ` the angle between two points), the
operator `−Δ_{S²} + 1 − Λr_c²` acts as `δ`; so `κ cos Θ` is the dipole part of the kernel of
`γ (−Δ_{S²} + 1 − Λr_c²)⁻¹`, the eikonal phase of shockwave scattering on the cosmological horizon
([CK], (2.28)). As `G e^{2πt₀/β_c}` and `GM` tend to `0` at fixed ratio, `r_c → √(3/Λ)` and
only the dipole part survives ([CK], (2.32)).

* `PseudoRiemannian.SdS.lapse m Λ r`: `F(r) = 1 − 2m/r − Λr²/3`.

**Implementation notes**

`x / 0 = 0` gives the junk value `lapse m Λ 0 = 1`, so `r = 0` is never a root and the root
hypothesis `lapse m Λ r = 0` already forces `r ≠ 0`.

## ii. Key results

* `PseudoRiemannian.SdS.mul_lapse`: off the pole, `r F(r) = r − 2m − Λr³/3`.
* `mul_mul_lapse`: the extremal factorization
  `27m² r F(r) = −(r − 3m)²(r + 6m) − (9m²Λ − 1) r³`.
* `two_sub_eq_of_lapse_eq_zero`: `2 − η = 6m/r` at every root.
* `hasDerivAt_lapse`: `F'(r) = 2m/r² − 2Λr/3` off the pole.
* `hasDerivAt_deriv_lapse`: `F''(r) = −4m/r³ − 2Λ/3` off the pole.
* `sub_one_mem_Ioo_iff_lt_of_lapse_eq_zero`, `sub_one_mem_Ioo_iff_of_lapse_eq_zero`: at a
  positive root, `η ∈ (0, 2)` iff `m > 0` and `3m < r`, iff `m > 0` and `F'(r) < 0`.
* `sub_one_eq_zero_iff_of_lapse_eq_zero`: `η = 0` exactly at the Nariai radius `r = 3m`.
* `add_add_eq_zero_of_lapse_eq_zero`: three distinct roots of `F` sum to zero.
* `exists_horizons`: for `m, Λ > 0` and `9m²Λ < 1`, exactly two positive roots,
  `r_b ∈ (2m, 3m)` and `r_c > 3m`, and `η(r_c) ∈ (0, 2)`.
* `exists_lapse_ne_zero`: the lapse is nonzero somewhere on `r > 0`, for every `m` and `Λ`.
* `lapse_nonpos`, `exists_lapse_pos_iff`: the static region `{r > 0, F(r) > 0}` is nonempty
  exactly when `m ≤ 0` or `9m²Λ < 1`; at and beyond the Nariai bound it is empty.
* `recoilCoupling_eq`, `recoilCoupling_eq_of_lapse_eq_zero`: the recoil coupling
  `κ = 3γ/(4πδ) = (2r_c/M) e^{2πt₀/β_c}`, with `δ = 6GM/r_c`, resp. `δ = 2 − η` at a root.

## iii. Table of contents

- A. The Schwarzschild–de Sitter lapse and its horizons

## iv. References

* [CK] W. Cui and D. K. Kolchmeyer, *A de Sitter anti-scrambling algebra*, arXiv:2607.13665
  (2026), (2.2), (2.28) and (2.32).
-/

/-!
## A. The Schwarzschild–de Sitter lapse and its horizons
-/

@[expose] public section

namespace PseudoRiemannian.SdS

/-- The _Schwarzschild–de Sitter metric function_ `F(r) = 1 − 2m/r − Λr²/3`, `m = GM`
([CK], (2.2)); its positive roots are the horizons. At the pole, `x / 0 = 0` makes `F(0) = 1`. -/
noncomputable def lapse (m Λ r : ℝ) : ℝ := 1 - 2 * m / r - Λ * r ^ 2 / 3

end PseudoRiemannian.SdS

end

public section

namespace PseudoRiemannian.SdS

open Set

/-- No horizon at the pole: the junk value `F(0) = 1` is not a root. -/
lemma ne_zero_of_lapse_eq_zero {m Λ r : ℝ} (hF : lapse m Λ r = 0) : r ≠ 0 := by
  rintro rfl
  simp [lapse] at hF

/-- Clearing the pole turns the lapse into the depressed cubic `r − 2m − Λr³/3`, whose roots
are the horizons. -/
lemma mul_lapse (m Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r * lapse m Λ r = r - 2 * m - Λ * r ^ 3 / 3 := by
  unfold lapse
  field_simp

/-- The extremal factorization: off the pole,
`27m² r F(r) = −(r − 3m)²(r + 6m) − (9m²Λ − 1) r³`. At the Nariai value `9m²Λ = 1` the cubic
`r F(r)` has the double root `3m` and the root `−6m`. `r ≠ 0` is needed when `m ≠ 0`: at the pole
the left side is `0` and the right side `−54m³`. -/
lemma mul_mul_lapse (m Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    27 * m ^ 2 * (r * lapse m Λ r) =
      -((r - 3 * m) ^ 2 * (r + 6 * m)) - (9 * m ^ 2 * Λ - 1) * r ^ 3 := by
  rw [mul_lapse m Λ hr]
  ring

/-- At a horizon, `2 − η = 6m/r` with `η = Λr² − 1`: `F(r) = 0` reads
`Λr² = 3 − 6m/r`. -/
lemma two_sub_eq_of_lapse_eq_zero {m Λ r : ℝ} (hF : lapse m Λ r = 0) :
    2 - (Λ * r ^ 2 - 1) = 6 * m / r := by
  unfold lapse at hF
  linear_combination 3 * hF

/-- Off the pole the Newtonian term `−2m/r` raises the slope by `2m/r²` and the cosmological
term lowers it by `2Λr/3`; `r ≠ 0` is needed when `m ≠ 0` (pole of `−2m/r`). -/
lemma hasDerivAt_lapse (m Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (lapse m Λ) (2 * m / r ^ 2 - 2 * Λ * r / 3) r := by
  have h : HasDerivAt (fun x ↦ 1 - 2 * m * x⁻¹ - Λ * x ^ 2 / 3)
      (0 - 2 * m * -(r ^ 2)⁻¹ - Λ * ((2 : ℕ) * r ^ (2 - 1)) / 3) r :=
    ((hasDerivAt_const r (1 : ℝ)).fun_sub ((hasDerivAt_inv hr).const_mul (2 * m))).fun_sub
      (((hasDerivAt_pow 2 r).const_mul Λ).div_const 3)
  convert h using 1
  · funext x
    simp only [lapse, div_eq_mul_inv]
  · field_simp
    ring

/-- The second derivative of the lapse: off the pole, `F''(r) = −4m/r³ − 2Λ/3`, so the
curvature `−F''/2 = 2m/r³ + Λ/3` of the static base `−F dt² + dr²/F` is not identically zero
unless `m = Λ = 0`. `r ≠ 0` is needed when `m ≠ 0` (pole of `F' = 2m/r² − 2Λr/3`). -/
lemma hasDerivAt_deriv_lapse (m Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (lapse m Λ)) (-(4 * m / r ^ 3) - 2 * Λ / 3) r := by
  have h : HasDerivAt (fun y : ℝ ↦ 2 * m * (y ^ 2)⁻¹ - 2 * Λ / 3 * y)
      (2 * m * (-((2 : ℕ) * r ^ (2 - 1)) / (r ^ 2) ^ 2) - 2 * Λ / 3 * 1) r :=
    (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (2 * m)).sub
      ((hasDerivAt_id r).const_mul (2 * Λ / 3))
  refine (h.congr_deriv (by field_simp; ring)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hr] with y hy
  rw [(hasDerivAt_lapse m Λ hy).deriv]
  ring

/-- At a positive horizon, `η ∈ (0, 2)` iff `m > 0` and `3m < r`: by `2 − η = 6m/r`, `η < 2`
is `m > 0` and `η > 0` is `3m < r`. -/
lemma sub_one_mem_Ioo_iff_lt_of_lapse_eq_zero {m Λ r : ℝ} (hr : 0 < r)
    (hF : lapse m Λ r = 0) : Λ * r ^ 2 - 1 ∈ Ioo 0 2 ↔ 0 < m ∧ 3 * m < r := by
  have hη : Λ * r ^ 2 - 1 = 2 - 6 * m / r := by
    linarith [two_sub_eq_of_lapse_eq_zero hF]
  have h6 : 6 * m / r < 2 ↔ 3 * m < r := by
    rw [div_lt_iff₀ hr]
    constructor <;> intro h <;> linarith
  have h0 : 0 < 6 * m / r ↔ 0 < m := by
    rw [div_pos_iff_of_pos_right hr]
    constructor <;> intro h <;> linarith
  rw [hη, mem_Ioo, sub_pos, sub_lt_self_iff, h6, h0, and_comm]

/-- At a positive horizon, `η ∈ (0, 2)` iff `m > 0` and `F'(r) < 0`, i.e. `F` decreases
through the root, as at a cosmological horizon: on `F = 0`, `r² F'(r) = 6m − 2r`. -/
lemma sub_one_mem_Ioo_iff_of_lapse_eq_zero {m Λ r : ℝ} (hr : 0 < r)
    (hF : lapse m Λ r = 0) : Λ * r ^ 2 - 1 ∈ Ioo 0 2 ↔ 0 < m ∧ deriv (lapse m Λ) r < 0 := by
  have hc : r - 2 * m - Λ * r ^ 3 / 3 = 0 := by
    rw [← mul_lapse m Λ hr.ne', hF, mul_zero]
  have hr2 : 0 < r ^ 2 := by positivity
  have key : 2 * m / r ^ 2 - 2 * Λ * r / 3 = (6 * m - 2 * r) / r ^ 2 := by
    rw [eq_div_iff hr2.ne']
    field_simp
    linear_combination 6 * hc
  have hd : deriv (lapse m Λ) r < 0 ↔ 3 * m < r := by
    rw [(hasDerivAt_lapse m Λ hr.ne').deriv, key, div_lt_iff₀ hr2, zero_mul]
    constructor <;> intro h <;> linarith
  rw [sub_one_mem_Ioo_iff_lt_of_lapse_eq_zero hr hF, hd]

/-- The Nariai radius: at a horizon, `η = 0` exactly when `r = 3m`, by `2 − η = 6m/r`. -/
lemma sub_one_eq_zero_iff_of_lapse_eq_zero {m Λ r : ℝ} (hF : lapse m Λ r = 0) :
    Λ * r ^ 2 - 1 = 0 ↔ r = 3 * m := by
  have hη : Λ * r ^ 2 - 1 = 2 - 6 * m / r := by
    linarith [two_sub_eq_of_lapse_eq_zero hF]
  rw [hη, sub_eq_zero, eq_div_iff (ne_zero_of_lapse_eq_zero hF)]
  constructor <;> intro h <;> linarith

/-- **Vieta's formulas** for the lapse: `r F(r) = r − 2m − Λr³/3` has no `r²` term, so three
distinct roots sum to zero. Hence at most two horizons are positive, and any third root of a
sub-extremal black hole is `−(r_b + r_c)`. -/
lemma add_add_eq_zero_of_lapse_eq_zero {m Λ a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : lapse m Λ a = 0) (hb : lapse m Λ b = 0) (hc : lapse m Λ c = 0) :
    a + b + c = 0 := by
  have ha' : a - 2 * m - Λ * a ^ 3 / 3 = 0 := by
    rw [← mul_lapse m Λ (ne_zero_of_lapse_eq_zero ha), ha, mul_zero]
  have hb' : b - 2 * m - Λ * b ^ 3 / 3 = 0 := by
    rw [← mul_lapse m Λ (ne_zero_of_lapse_eq_zero hb), hb, mul_zero]
  have hc' : c - 2 * m - Λ * c ^ 3 / 3 = 0 := by
    rw [← mul_lapse m Λ (ne_zero_of_lapse_eq_zero hc), hc, mul_zero]
  have e1 : Λ * (a ^ 2 + a * b + b ^ 2) = 3 := by
    have h : (a - b) * (3 - Λ * (a ^ 2 + a * b + b ^ 2)) = 0 := by
      linear_combination 3 * (ha' - hb')
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) hab
    · linarith
  have e2 : Λ * (a ^ 2 + a * c + c ^ 2) = 3 := by
    have h : (a - c) * (3 - Λ * (a ^ 2 + a * c + c ^ 2)) = 0 := by
      linear_combination 3 * (ha' - hc')
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) hac
    · linarith
  have h : Λ * ((b - c) * (a + b + c)) = 0 := by
    linear_combination e1 - e2
  rcases mul_eq_zero.1 h with h | h
  · simp [h] at e1
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) hbc
    · exact h

/-- Sub-extremal Schwarzschild–de Sitter: for `m, Λ > 0` and `9m²Λ < 1` the positive
horizons are exactly a black-hole horizon `r_b ∈ (2m, 3m)` and a cosmological horizon `r_c > 3m`, so
`η(r_c) ∈ (0, 2)`. The cubic `r F(r)` is negative at `2m` and at `1/(Λm)`, positive at `3m`; Vieta's
formulas exclude a third positive root, and `2 − η = 6m/r_c` with `3m < r_c` places `η(r_c)`. -/
lemma exists_horizons {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (hsub : 9 * m ^ 2 * Λ < 1) :
    ∃ rb rc, 2 * m < rb ∧ rb < 3 * m ∧ 3 * m < rc ∧ Λ * rc ^ 2 - 1 ∈ Ioo 0 2 ∧
      {r : ℝ | 0 < r ∧ lapse m Λ r = 0} = {rb, rc} := by
  let f : ℝ → ℝ := fun r ↦ r - 2 * m - Λ * r ^ 3 / 3
  have hf : Continuous f := by fun_prop
  have root {r : ℝ} (hr : 0 < r) (h0 : f r = 0) : lapse m Λ r = 0 :=
    (mul_eq_zero.1 ((mul_lapse m Λ hr.ne').trans h0)).resolve_left hr.ne'
  have h2m : f (2 * m) < 0 := by
    have e : f (2 * m) = -(8 * Λ * m ^ 3 / 3) := by simp only [f]; ring
    rw [e, neg_lt_zero]
    positivity
  have h3m : 0 < f (3 * m) := by
    have e : f (3 * m) = m * (1 - 9 * m ^ 2 * Λ) := by simp only [f]; ring
    rw [e]
    exact mul_pos hm (by linarith)
  have hΛm : 0 < Λ * m := mul_pos hΛ hm
  have hR : 3 * m < (Λ * m)⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hΛm, inv_eq_one_div, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hΛ (pow_pos hm 2)]
  have hfR : f (Λ * m)⁻¹ < 0 := by
    have e : 3 * Λ ^ 2 * m ^ 3 * f (Λ * m)⁻¹ =
        3 * (Λ * m ^ 2) - 6 * (Λ * m ^ 2) ^ 2 - 1 := by
      simp only [f]
      field_simp
      ring
    have hx : 0 < Λ * m ^ 2 := mul_pos hΛ (pow_pos hm 2)
    have hneg : 3 * Λ ^ 2 * m ^ 3 * f (Λ * m)⁻¹ < 0 := by
      rw [e]
      nlinarith
    exact neg_of_mul_neg_right hneg (by positivity)
  obtain ⟨rb, ⟨hrb1, hrb2⟩, hrb⟩ :=
    intermediate_value_Ioo (by linarith) hf.continuousOn (show (0 : ℝ) ∈ Ioo _ _ from ⟨h2m, h3m⟩)
  obtain ⟨rc, ⟨hrc1, -⟩, hrc⟩ :=
    intermediate_value_Ioo' hR.le hf.continuousOn (show (0 : ℝ) ∈ Ioo _ _ from ⟨hfR, h3m⟩)
  have hFb : lapse m Λ rb = 0 := root (by linarith) hrb
  have hFc : lapse m Λ rc = 0 := root (by linarith) hrc
  have hη : Λ * rc ^ 2 - 1 ∈ Ioo 0 2 :=
    (sub_one_mem_Ioo_iff_lt_of_lapse_eq_zero (by linarith) hFc).2 ⟨hm, hrc1⟩
  refine ⟨rb, rc, hrb1, hrb2, hrc1, hη, ?_⟩
  ext r
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hr, hF⟩
    by_contra hne
    rw [not_or] at hne
    have := add_add_eq_zero_of_lapse_eq_zero hne.1 hne.2 (by linarith : rb < rc).ne hF hFb hFc
    linarith
  · rintro (rfl | rfl)
    · exact ⟨by linarith, hFb⟩
    · exact ⟨by linarith, hFc⟩

/-- The lapse vanishes identically on `r > 0` for no `m` and `Λ`: it is nonzero at one of
`r = 1, 2, 3`, since three distinct roots sum to zero (`add_add_eq_zero_of_lapse_eq_zero`). -/
lemma exists_lapse_ne_zero (m Λ : ℝ) : ∃ r, 0 < r ∧ lapse m Λ r ≠ 0 := by
  by_contra! h
  exact absurd (add_add_eq_zero_of_lapse_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (h 1 (by norm_num)) (h 2 (by norm_num)) (h 3 (by norm_num))) (by norm_num)

/-- No static region at or beyond the Nariai bound: for `m > 0` and `9m²Λ ≥ 1` the lapse is
nowhere positive on `r > 0`, by the extremal factorization `mul_mul_lapse`. Each hypothesis is
needed: `F(1) > 0` for `m = −1`, `Λ = 1`; `F(3) > 0` for `m = 1`, `Λ = 0`; `F(−1) > 0` for
`m = Λ = 1`. -/
lemma lapse_nonpos {m Λ r : ℝ} (hm : 0 < m) (hΛ : 1 ≤ 9 * m ^ 2 * Λ) (hr : 0 < r) :
    lapse m Λ r ≤ 0 := by
  nlinarith [mul_mul_lapse m Λ hr.ne',
    mul_nonneg (sq_nonneg (r - 3 * m)) (by positivity : (0 : ℝ) ≤ r + 6 * m),
    mul_nonneg (sub_nonneg.2 hΛ) (by positivity : (0 : ℝ) ≤ r ^ 3),
    (by positivity : (0 : ℝ) < 27 * m ^ 2 * r)]

/-- The static region `{r > 0, F(r) > 0}` is nonempty exactly when `m ≤ 0` or `9m²Λ < 1`.
For `m ≤ 0` the lapse is positive at `r = 1 / (1 + |Λ|)`; for `m > 0`, `9m²Λ < 1` at `r = 3m`,
where `F(3m) = (1 − 9m²Λ) / 3`; for `m > 0`, `9m²Λ ≥ 1` it is nowhere positive
(`lapse_nonpos`). -/
lemma exists_lapse_pos_iff {m Λ : ℝ} :
    (∃ r, 0 < r ∧ 0 < lapse m Λ r) ↔ m ≤ 0 ∨ 9 * m ^ 2 * Λ < 1 := by
  refine ⟨fun ⟨r, hr, hF⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra! h
    exact (lapse_nonpos h.1 h.2 hr).not_gt hF
  rcases le_or_gt m 0 with hm | hm
  · refine ⟨1 / (1 + |Λ|), by positivity, ?_⟩
    have hΛr : Λ * (1 / (1 + |Λ|)) ^ 2 ≤ 1 := by
      rw [div_pow, one_pow, ← div_eq_mul_one_div, div_le_one (by positivity)]
      nlinarith [le_abs_self Λ, abs_nonneg Λ]
    have hm' : 0 ≤ -(2 * m / (1 / (1 + |Λ|))) :=
      neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    rw [lapse]
    linarith
  · refine ⟨3 * m, by positivity, ?_⟩
    rw [lapse]
    field_simp
    nlinarith [h.resolve_left hm.not_ge]

/-- The recoil coupling ([CK], (2.28) and (2.32)): with `γ = 16πG e^{2πt₀/β_c}` and
`δ = 2 − η = 6GM/r_c`, `κ = 3γ/(4πδ) = (2r_c/M) e^{2πt₀/β_c}`, independent of `G`. For `M = 0`
or `r_c = 0` both sides are `0` through `x / 0 = 0`; `G ≠ 0` is needed since `G = 0` kills the
left side only. -/
lemma recoilCoupling_eq {G M rc t₀ βc : ℝ} (hG : G ≠ 0) :
    3 * (16 * Real.pi * G * Real.exp (2 * Real.pi * t₀ / βc)) /
        (4 * Real.pi * (6 * G * M / rc)) =
      2 * rc / M * Real.exp (2 * Real.pi * t₀ / βc) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  rcases eq_or_ne rc 0 with rfl | hrc
  · simp
  field_simp
  ring

/-- The recoil coupling at a horizon: at a root `r_c` of the lapse with `m = GM`,
`δ := 2 − η = 2 − (Λr_c² − 1)` equals `6GM/r_c`, so `κ = 3γ/(4πδ) = (2r_c/M) e^{2πt₀/β_c}` by
`recoilCoupling_eq`. `G ≠ 0` stays needed: for `G = 0`, `M ≠ 0` the left side is `0` and the right
is not, since a root has `r_c ≠ 0`. -/
lemma recoilCoupling_eq_of_lapse_eq_zero {G M Λ rc t₀ βc : ℝ} (hG : G ≠ 0)
    (hF : lapse (G * M) Λ rc = 0) :
    3 * (16 * Real.pi * G * Real.exp (2 * Real.pi * t₀ / βc)) /
        (4 * Real.pi * (2 - (Λ * rc ^ 2 - 1))) =
      2 * rc / M * Real.exp (2 * Real.pi * t₀ / βc) := by
  rw [two_sub_eq_of_lapse_eq_zero hF, ← mul_assoc 6 G M]
  exact recoilCoupling_eq hG

end PseudoRiemannian.SdS

end
