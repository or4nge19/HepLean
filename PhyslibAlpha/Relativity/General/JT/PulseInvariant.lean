/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The post-pulse invariant of de Sitter JT gravity

A null pulse with energy density `ρ` on the past horizon, absorbed with the retarded (past-fixed)
dressing, leaves the ambient de Sitter JT vacuum labelled by the `SO(2,1)` vector
`Y = (g(M₀ + M₂)/2, Φ + g M₁, g(M₀ − M₂)/2)` of the moments `M_j = ∫ vʲ ρ` ([CK], (4.65)). Its
Minkowski norm `C = (Φ + g M₁)² − g² M₀ M₂` decides the causal type of the zero-dilaton set:
timelike for `C > 0`, spacelike for `C < 0`. This file studies `C` as a closed formula in `ρ`: its
law under horizon translation, the distortion identity for `1 − C/Φ²`, and eikonal insufficiency:
translating a coherent profile `f` keeps its Fourier modulus `|𝓕 f|` and lowers `C`, so `|𝓕 f|`
does not decide the sign of `C` for `ρ = f'²/2`.

## i. Overview

No statement here mentions the dilaton. `C` is the invariant of the ambient post-pulse vacuum of
the retarded dressing, not of the observer's continuation through the pulse; its identification
with the norm of the post-pulse charge vector is `η_pulseCharge_eq_postPulseInvariant`
(`PseudoRiemannian/JT/Dilaton.lean`).

* `PseudoRiemannian.JT.postPulseInvariant Φ g ρ`: the invariant `C = (Φ + g M₁)² − g² M₀ M₂`.

## ii. Key results

* `postPulseInvariant_comp_add_right`: moving the pulse back by `a` lowers `C` by `2gΦaM₀`.
* `postPulseInvariant_comp_add_right_neg_iff`, `postPulseInvariant_comp_add_right_neg`: the
  translate has `C < 0` exactly past the root `C/(2gΦM₀)`.
* `postPulseInvariant_const_mul`: rescaling the amplitude of `ρ` is rescaling the coupling `g`.
* `one_sub_postPulseInvariant_div_sq`: the distortion identity for `1 − C/Φ²`.
* `eikonal_insufficiency`: translation keeps `|𝓕 f|` and lowers `C`, for `ρ = f'²/2`.
* `exists_norm_fourier_eq_postPulseInvariant_pos_neg`: for `gΦ > 0`, smooth profiles with equal
  `|𝓕 f|` and opposite signs of `C`.
* `not_exists_iff_postPulseInvariant_pos`: for `gΦ > 0`, no predicate of `|𝓕 f|` decides `C > 0`.

## iii. Table of contents

- A. The post-pulse invariant of de Sitter JT gravity

## iv. References

* [CK] W. Cui, D. K. Kolchmeyer, *A de Sitter anti-scrambling algebra*, arXiv:2607.13665, §4.3.
-/

/-!
## A. The post-pulse invariant of de Sitter JT gravity
-/

@[expose] public section

namespace PseudoRiemannian.JT

open MeasureTheory

/-- The _post-pulse invariant_ of a null-energy density `ρ` on the horizon line:
`C = (Φ + g M₁)² − g² M₀ M₂` with `M_j = ∫ vʲ ρ`, `Φ` the horizon dilaton and `g = 8πG`.
Junk: a non-integrable moment is `0`; the translation law assumes `ρ` and `v²ρ` integrable
(then `vρ` is too). -/
noncomputable def postPulseInvariant (Φ g : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  (Φ + g * ∫ v, v * ρ v) ^ 2 - g ^ 2 * (∫ v, ρ v) * ∫ v, v ^ 2 * ρ v

end PseudoRiemannian.JT

end

public section

namespace PseudoRiemannian.JT

open MeasureTheory FourierTransform Real
open scoped ContDiff

/-- Horizon translation: moving the pulse back by `a` shifts the moments to
`M₁ − aM₀` and `M₂ − 2aM₁ + a²M₀`, and the `g²` terms cancel in `C`, leaving `C − 2gΦaM₀`.
Only `M₀` and `M₂` need integrability: `|v| ≤ 1 + v²` controls `M₁`. -/
lemma postPulseInvariant_comp_add_right {ρ : ℝ → ℝ} (h₀ : Integrable ρ)
    (h₂ : Integrable fun v ↦ v ^ 2 * ρ v) (Φ g a : ℝ) :
    postPulseInvariant Φ g (fun v ↦ ρ (v + a)) =
      postPulseInvariant Φ g ρ - 2 * g * Φ * a * ∫ v, ρ v := by
  have h₁ : Integrable fun v ↦ v * ρ v := by
    refine (h₀.norm.add h₂.norm).mono' (continuous_id.aestronglyMeasurable.mul h₀.1)
      (.of_forall fun v ↦ ?_)
    simp only [norm_mul, Real.norm_eq_abs, Pi.add_apply, abs_pow, sq_abs]
    have : |v| ≤ 1 + v ^ 2 := by nlinarith [abs_nonneg v, sq_abs v]
    nlinarith [mul_le_mul_of_nonneg_right this (abs_nonneg (ρ v))]
  have e₀ : ∫ v, ρ (v + a) = ∫ v, ρ v := integral_add_right_eq_self ρ a
  have e₁ : ∫ v, v * ρ (v + a) = (∫ v, v * ρ v) - a * ∫ v, ρ v := by
    have := integral_add_right_eq_self (μ := volume) (fun w ↦ (w - a) * ρ w) a
    simp only [add_sub_cancel_right] at this
    rw [this, ← integral_const_mul, ← integral_sub h₁ (h₀.const_mul a)]
    congr 1
    ext w
    ring
  have e₂ : ∫ v, v ^ 2 * ρ (v + a) =
      (∫ v, v ^ 2 * ρ v) - 2 * a * (∫ v, v * ρ v) + a ^ 2 * ∫ v, ρ v := by
    have := integral_add_right_eq_self (μ := volume) (fun w ↦ (w - a) ^ 2 * ρ w) a
    simp only [add_sub_cancel_right] at this
    have hfun : (fun w ↦ (w - a) ^ 2 * ρ w) =
        fun w ↦ (w ^ 2 * ρ w - 2 * a * (w * ρ w)) + a ^ 2 * ρ w := by
      ext
      ring
    have hA : Integrable fun w ↦ w ^ 2 * ρ w - 2 * a * (w * ρ w) := h₂.sub (h₁.const_mul _)
    rw [this, hfun, integral_add hA (h₀.const_mul _),
      integral_sub h₂ (h₁.const_mul _), integral_const_mul, integral_const_mul]
  unfold postPulseInvariant
  rw [e₀, e₁, e₂]
  ring

/-- Translating past the root: by `postPulseInvariant_comp_add_right` `C` is affine in
the shift with slope `−2gΦM₀`, so for `gΦM₀ > 0` the translate has `C < 0` exactly past the root
`C/(2gΦM₀)`, where the zero-dilaton set of the ambient post-pulse vacuum becomes spacelike. -/
lemma postPulseInvariant_comp_add_right_neg_iff {ρ : ℝ → ℝ} (h₀ : Integrable ρ)
    (h₂ : Integrable fun v ↦ v ^ 2 * ρ v) {Φ g a : ℝ} (h : 0 < g * Φ * ∫ v, ρ v) :
    postPulseInvariant Φ g (fun v ↦ ρ (v + a)) < 0 ↔
      postPulseInvariant Φ g ρ / (2 * g * Φ * ∫ v, ρ v) < a := by
  rw [postPulseInvariant_comp_add_right h₀ h₂, div_lt_iff₀ (by linarith)]
  constructor <;> intro <;> linarith

/-- For `Φ, g, M₀ > 0`, a pulse moved back past
`C/(2gΦM₀)` leaves `C < 0` (`postPulseInvariant_comp_add_right_neg_iff`). -/
lemma postPulseInvariant_comp_add_right_neg {ρ : ℝ → ℝ} (h₀ : Integrable ρ)
    (h₂ : Integrable fun v ↦ v ^ 2 * ρ v) {Φ g a : ℝ}
    (hΦ : 0 < Φ) (hg : 0 < g) (hq : 0 < ∫ v, ρ v)
    (ha : postPulseInvariant Φ g ρ / (2 * g * Φ * ∫ v, ρ v) < a) :
    postPulseInvariant Φ g (fun v ↦ ρ (v + a)) < 0 :=
  (postPulseInvariant_comp_add_right_neg_iff h₀ h₂ (by positivity)).2 ha

/-- Rescaling the amplitude of `ρ` is rescaling the coupling `g = 8πG`: every moment is linear
in `ρ`, and `g` enters `C` only through `g M_j`. No integrability is needed, since
`∫ c * f = c * ∫ f` holds also for the junk value `0`. -/
lemma postPulseInvariant_const_mul (Φ g c : ℝ) (ρ : ℝ → ℝ) :
    postPulseInvariant Φ g (fun v ↦ c * ρ v) = postPulseInvariant Φ (g * c) ρ := by
  have e₁ : ∫ v, v * (c * ρ v) = c * ∫ v, v * ρ v := by
    rw [← integral_const_mul]
    congr 1
    ext v
    ring
  have e₂ : ∫ v, v ^ 2 * (c * ρ v) = c * ∫ v, v ^ 2 * ρ v := by
    rw [← integral_const_mul]
    congr 1
    ext v
    ring
  unfold postPulseInvariant
  rw [e₁, e₂, integral_const_mul]
  ring

/-- The distortion identity: `𝔟 = 1 − C/Φ²` is `2K/S + g²(M₀M₂ − M₁²)/Φ²`, with boost
energy `K = −2πM₁` and `S = 2πΦ/g`. For `q = M₀ > 0` the width term is
`(g q σ_v/Φ)²`, `σ_v² = M₂/q − (M₁/q)²`; it is stated division-free so that it holds for every
`ρ`. At `g = 0` the identity holds only through the junk value `x / 0 = 0`: `S = 2πΦ/0 = 0`
makes `2K/S = 0`, matching `1 − Φ²/Φ² = 0`. -/
lemma one_sub_postPulseInvariant_div_sq {Φ g : ℝ} (hΦ : Φ ≠ 0) (ρ : ℝ → ℝ) :
    1 - postPulseInvariant Φ g ρ / Φ ^ 2 =
      2 * (-2 * π * ∫ v, v * ρ v) / (2 * π * Φ / g) +
        g ^ 2 * ((∫ v, ρ v) * (∫ v, v ^ 2 * ρ v) - (∫ v, v * ρ v) ^ 2) / Φ ^ 2 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [postPulseInvariant, hΦ]
  unfold postPulseInvariant
  field_simp
  ring

/-- Eikonal insufficiency for the coherent flux `ρ = f'²/2`: translating the
profile only multiplies `𝓕 f` by a phase (`VectorFourier.fourierIntegral_comp_add_right`), so
the Fourier modulus `|𝓕 f|` is
unchanged, while `C` drops by `2gΦaM₀`. The Fourier half needs no hypothesis; the `C` half needs
only finite energy `∫ f'² < ∞` and finite `∫ v² f'²`, the hypotheses of
`postPulseInvariant_comp_add_right`; a compactly supported `C¹` or
piecewise-linear profile has both. `deriv f` is read literally: it is the a.e. slope of an
absolutely continuous `f`, and the junk `0` where `f` is not differentiable, so a step or Cantor
profile has `ρ = 0` a.e. and the law reads `Φ² = Φ²`. -/
lemma eikonal_insufficiency {f : ℝ → ℝ} (h₀ : Integrable fun v ↦ deriv f v ^ 2)
    (h₂ : Integrable fun v ↦ v ^ 2 * deriv f v ^ 2) (Φ g a : ℝ) :
    (∀ ξ, ‖𝓕 (fun v ↦ (f (v + a) : ℂ)) ξ‖ = ‖𝓕 (fun v ↦ (f v : ℂ)) ξ‖) ∧
      postPulseInvariant Φ g (fun v ↦ deriv (fun w ↦ f (w + a)) v ^ 2 / 2) =
        postPulseInvariant Φ g (fun v ↦ deriv f v ^ 2 / 2) -
          2 * g * Φ * a * ∫ v, deriv f v ^ 2 / 2 := by
  refine ⟨fun ξ ↦ ?_, ?_⟩
  · have := congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ ℝ)
      (fun v ↦ (f v : ℂ)) a) ξ
    change 𝓕 (fun v ↦ (f (v + a) : ℂ)) ξ = _ at this
    rw [this, Circle.norm_smul]
    rfl
  · simp only [deriv_comp_add_const]
    refine postPulseInvariant_comp_add_right (h₀.div_const 2) ?_ Φ g a
    simpa only [mul_div_assoc] using h₂.div_const 2

/-- Witnesses of eikonal insufficiency: two smooth profiles supported in `v < 0` with equal
Fourier modulus, one with `C > 0` and one with `C < 0` (timelike and spacelike zero-dilaton sets).
The first is a small multiple `ε b` of a bump on `[-3, -1]`, chosen by continuity at `ε = 0`,
where `C = Φ² > 0`; the second is its translate, moved back past `C/(2gΦM₀)` by eikonal
insufficiency. The signs of `Φ` and `g` enter only through `gΦ > 0`. At `gΦ = 0` there are no
witnesses: `C = Φ²` if `g = 0`, and `C = g²(M₁² − M₀M₂) ≤ 0` by Cauchy–Schwarz if `Φ = 0`.
For `gΦ < 0` moving back raises `C`, so this construction does not apply. -/
lemma exists_norm_fourier_eq_postPulseInvariant_pos_neg {Φ g : ℝ} (hgΦ : 0 < g * Φ) :
    ∃ f₁ f₂ : ℝ → ℝ, ContDiff ℝ ∞ f₁ ∧ HasCompactSupport f₁ ∧ tsupport f₁ ⊆ Set.Iio 0 ∧
      ContDiff ℝ ∞ f₂ ∧ HasCompactSupport f₂ ∧ tsupport f₂ ⊆ Set.Iio 0 ∧
      (∀ ξ, ‖𝓕 (fun v ↦ (f₁ v : ℂ)) ξ‖ = ‖𝓕 (fun v ↦ (f₂ v : ℂ)) ξ‖) ∧
      0 < postPulseInvariant Φ g (fun v ↦ deriv f₁ v ^ 2 / 2) ∧
      postPulseInvariant Φ g (fun v ↦ deriv f₂ v ^ 2 / 2) < 0 := by
  have hΦ : Φ ≠ 0 := right_ne_zero_of_mul hgΦ.ne'
  -- a smooth bump, `1` at `-2` and supported in `[-3, -1]`
  let b : ContDiffBump (-2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hR : b.rOut = 1 := rfl
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hbs : tsupport b ⊆ Set.Iio 0 := by
    rw [b.tsupport_eq, hR]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    exact Set.mem_Iio.2 (by linarith [hx.2])
  -- its flux `ρb = b'²/2` is continuous, compactly supported and not identically zero
  set ρb : ℝ → ℝ := fun v ↦ deriv b v ^ 2 / 2
  have hρc : Continuous ρb := by
    have := hb.continuous_deriv (by simp)
    fun_prop
  have hρs : HasCompactSupport ρb :=
    b.hasCompactSupport.deriv.comp_left (g := fun x : ℝ ↦ x ^ 2 / 2) (by norm_num)
  have hq : 0 < ∫ v, ρb v := by
    obtain ⟨x, hx⟩ : ∃ x, deriv b x ≠ 0 := by
      by_contra! h
      have h₁ : b (-2) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
      have h₀ : b 0 = 0 := b.zero_of_le_dist (by norm_num [hR, Real.dist_eq])
      have := is_const_of_deriv_eq_zero (hb.differentiable (by simp)) h (-2) 0
      linarith
    exact hρc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hρs
      (fun v ↦ by positivity) (x := x) (by positivity)
  -- `C` at amplitude `ε` is continuous in `ε` and equals `Φ² > 0` at `ε = 0`
  obtain ⟨ε, hε, hCε⟩ : ∃ ε > 0, 0 < postPulseInvariant Φ (g * ε ^ 2) ρb := by
    have hcont : Continuous fun ε : ℝ ↦ postPulseInvariant Φ (g * ε ^ 2) ρb := by
      unfold postPulseInvariant
      fun_prop
    have h0 : 0 < postPulseInvariant Φ (g * 0 ^ 2) ρb := by
      simp only [postPulseInvariant]
      norm_num
      positivity
    have := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hcont.tendsto 0)).eventually
      (lt_mem_nhds h0)
    obtain ⟨ε, h₁, h₂⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, h₂, h₁⟩
  set f₁ : ℝ → ℝ := fun v ↦ ε * b v with hf₁
  have hf₁c : ContDiff ℝ ∞ f₁ := contDiff_const.mul hb
  have hf₁s : HasCompactSupport f₁ := b.hasCompactSupport.mul_left (f := fun _ ↦ ε)
  have hρ₁ : (fun v ↦ deriv f₁ v ^ 2 / 2) = fun v ↦ ε ^ 2 * ρb v := by
    ext v
    rw [hf₁, deriv_const_mul_field]
    ring
  -- move the pulse back past `C/(2gΦM₀)`
  set C₁ := postPulseInvariant Φ (g * ε ^ 2) ρb
  have hpos : 0 < 2 * (g * ε ^ 2) * Φ * ∫ v, ρb v := by
    linarith [mul_pos (mul_pos hgΦ (pow_pos hε 2)) hq]
  set a := C₁ / (2 * (g * ε ^ 2) * Φ * ∫ v, ρb v) + 1 with ha
  have ha₀ : 0 < a := by linarith [div_pos hCε hpos]
  have hd₁ : Continuous (deriv f₁) := hf₁c.continuous_deriv (by simp)
  have hs₁ : HasCompactSupport fun v ↦ deriv f₁ v ^ 2 :=
    hf₁s.deriv.comp_left (g := fun x : ℝ ↦ x ^ 2) (by norm_num)
  obtain ⟨hF, hC⟩ := eikonal_insufficiency
    ((by fun_prop : Continuous fun v ↦ deriv f₁ v ^ 2).integrable_of_hasCompactSupport hs₁)
    ((by fun_prop : Continuous fun v : ℝ ↦ v ^ 2 * deriv f₁ v ^ 2)
      |>.integrable_of_hasCompactSupport hs₁.mul_left) Φ g a
  refine ⟨f₁, fun v ↦ f₁ (v + a), hf₁c, hf₁s, (tsupport_mul_subset_right).trans hbs,
    hf₁c.comp (contDiff_id.add contDiff_const), hf₁s.comp_homeomorph (Homeomorph.addRight a),
    ?_, fun ξ ↦ (hF ξ).symm, ?_, ?_⟩
  · intro x hx
    rw [show (fun v ↦ f₁ (v + a)) = f₁ ∘ Homeomorph.addRight a from rfl,
      tsupport_comp_eq_preimage] at hx
    have : x + a < 0 := (tsupport_mul_subset_right.trans hbs) hx
    exact Set.mem_Iio.2 (by linarith)
  · rw [hρ₁, postPulseInvariant_const_mul]
    exact hCε
  · rw [hC, hρ₁, postPulseInvariant_const_mul, integral_const_mul]
    have : C₁ / (2 * (g * ε ^ 2) * Φ * ∫ v, ρb v) < a := by rw [ha]; linarith
    rw [div_lt_iff₀ hpos] at this
    linarith

/-- No eikonal decision of the causal type: for `gΦ > 0` no predicate of the Fourier modulus
`|𝓕 f|` of smooth profiles supported in `v < 0` is equivalent to `C > 0` for `ρ = f'²/2`. At
`gΦ = 0` a constant predicate decides it: `C = Φ²` if `g = 0`, and `C ≤ 0` by Cauchy–Schwarz
(`M₁² ≤ M₀M₂`) if `Φ = 0`. -/
lemma not_exists_iff_postPulseInvariant_pos {Φ g : ℝ} (hgΦ : 0 < g * Φ) :
    ¬ ∃ F : (ℝ → ℝ) → Prop, ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ Set.Iio 0 →
        (F (fun ξ ↦ ‖𝓕 (fun v ↦ (f v : ℂ)) ξ‖) ↔
          0 < postPulseInvariant Φ g (fun v ↦ deriv f v ^ 2 / 2)) := by
  rintro ⟨F, hF⟩
  obtain ⟨f₁, f₂, h₁, c₁, s₁, h₂, c₂, s₂, heq, hpos, hneg⟩ :=
    exists_norm_fourier_eq_postPulseInvariant_pos_neg hgΦ
  have e₁ := hF f₁ h₁ c₁ s₁
  rw [funext heq] at e₁
  exact (hF f₂ h₂ c₂ s₂).1 (e₁.2 hpos) |>.not_ge hneg.le

end PseudoRiemannian.JT
