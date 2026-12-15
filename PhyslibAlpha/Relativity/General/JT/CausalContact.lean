/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Relativity.General.JT.CausalOrder
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.SpecialFunctions.Trigonometric.TanhAdd

/-!
# Causal contact across a JT pulse

This file applies the causal order of `dS₂` (`PseudoRiemannian/JT/CausalOrder.lean`), for the time
orientation `ambientTime`, to the zero set of the post-pulse vacuum dilaton `η (Y, ·)`.

## i. Overview

It proves
that causal contact between the observer and the south boundary is one-way, clauses (i)–(iii)
below, and computes the lead time of a shock.

In null coordinates, with `α = Y⁰ + Y²`, `β = Y⁰ - Y²`, `A = Y¹`, the zero set of `η (Y, X(u, v))`
off `A v = β` is the curve `u(v) = (α v - A)/(A v - β)` (`zeroCurveU`,
`associated_η_dS2Null_eq_zero_iff`). For `C = η (Y)` positive (for the post-pulse charge `A > 0`
follows from `C > 0` by Cauchy–Schwarz, `add_mul_pos_of_sq_sub_pos`), the observer leaves the pulse
at the exit point `X(u(v_e), v_e)` of its last ray `v_e < 0`, on the zero set with
`u(v_e) v₋ < 1 < u(v_e) v₊`, `v± = (A ± √C)/α` (`zeroCurveRoot`). The observer's branch `G` is the
branch of the zero set through it and the south boundary its antipode (`observerBranch`,
`southBoundary`, by the sign of the pairing with the exit point). Since the exit point pairs
negatively with `n(v₊)`, the south boundary is `nullBranch v₊ v₋` (`mem_southBoundary_iff`).

(i) No causal curve runs from the south boundary to any point of the causal past of `G`, where the
observer's worldline lies, because a causal chain from the south boundary to it would join the
antipodal branches (`not_causalLE_southBoundary`); exactly, `J⁺` of the south boundary is
`{u > 1/v₋}` (`exists_southBoundary_causalLE_iff'`), which misses the north boundary before and
inside the pulse (`v < 0`, `u ≤ u(v_e)`). (ii) A point `X(u, v)` with `v < v₊` signals to the south
boundary iff `u < 1/v₊` (`exists_southBoundary_causalLE_iff`). (iii) If the incoming geodesic
`G₀ : t ↦ (sinh t, 0, cosh t)` meets the zero set at `t_H`, so `tanh t_H = Y²/Y⁰`, and
`t_* = -ln v₊` is its last time of signalling to the south boundary, the lead time `t_H - t_*` has
`tanh (t_H - t_*) = √C/Y¹`; for a single shock it is `Δ = 2 artanh r`, `r = √C/Φ`, that is
`tanh Δ = 2r/(1 + r²)`. All statements concern the ambient vacua.

* `zeroCurveU Y v`: the zero curve `u(v)` in null coordinates.
* `zeroCurveRoot Y ε`: the roots `v± = (A ± √C)/α` of `P(v) = -α v² + 2 A v - β`.
* `observerBranch Y v_e`, `southBoundary Y v_e`: the two branches of the zero set, through and
  opposite the observer's exit point from the pulse.

**Conventions**

The causal relation is that of the spacetime metric `-g` of `dS₂` (`PseudoRiemannian.negMetric`),
for which `PseudoRiemannian.IsLorentzian` holds; the metric `g`, induced from `η`, is unchanged.

**Implementation notes**

The observer's exit point from the pulse fixes the south boundary, with no continuity argument in
the pulse strength. Clause (i) needs only `v ≤ v₋`, which is sharp
(`DeSitterCausalTest.exists_southBoundary_causalLE_beyond`) and contains `v < 0`, since `v₋ > 0`.

## ii. Key results

* `mem_southBoundary_iff`, `mem_observerBranch_iff`, `neg_mem_observerBranch_iff`: the south
  boundary is the branch ending at `v₊`, the antipode of the observer's branch.
* `exists_southBoundary_causalLE_iff`: clause (ii), for the south boundary.
* `not_causalLE_southBoundary`, `exists_southBoundary_causalLE_iff'`,
  `not_causalLE_southBoundary_of_le`: clause (i), both halves.
* `tanh_sub_eq_sqrt_div_of_signalling`: clause (iii), the lead time `tanh (t_H - t_*) = √C/Y¹`.
* `tanh_sub_eq_of_shock`: the lead time of a single shock, `tanh Δ = 2r/(1 + r²)`.

## iii. Table of contents

- A. The zero curve in null coordinates
- B. The south boundary and the observer's branch

## iv. References

* `PhyslibAlpha.Relativity.General.JT.CausalOrder`
* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.SpecialFunctions.Trigonometric.TanhAdd`
-/

open QuadraticMap PseudoRiemannian PseudoInnerProductSpace Set
open scoped Manifold ContDiff

namespace PseudoRiemannian.JT

/-!
## A. The zero curve in null coordinates
-/

@[expose] public section

/-- The zero curve `u(v) = (α v - A)/(A v - β)` of `η (Y, X(u, v))` in null coordinates, with
`α = Y⁰ + Y²`, `β = Y⁰ - Y²`, `A = Y¹`. -/
noncomputable def zeroCurveU (Y : Fin 3 → ℝ) (v : ℝ) : ℝ :=
  ((Y 0 + Y 2) * v - Y 1) / (Y 1 * v - (Y 0 - Y 2))

/-- The roots `v± = (A ± √C)/α` of `P(v) = -α v² + 2 A v - β` (`ε = ±1`): the null coordinates at
which the zero set of `η (Y, ·)` meets `I^±`. -/
noncomputable def zeroCurveRoot (Y : Fin 3 → ℝ) (ε : ℝ) : ℝ := (Y 1 + ε * √(η Y)) / (Y 0 + Y 2)

/-- The _observer's branch_ `G`: the branch of the zero set of `η (Y, ·)`
through the observer's exit point `X(u(v_e), v_e)` from the pulse, `v_e` its last ray: the zero-set
points pairing positively with the exit point. -/
def observerBranch (Y : Fin 3 → ℝ) (ve : ℝ) : Set dS₂ :=
  {q | associated η Y q = 0 ∧ 0 < associated η (q : Fin 3 → ℝ) (dS2Null (zeroCurveU Y ve) ve)}

/-- The _south boundary_: the branch of the zero set of `η (Y, ·)`
antipodal to the observer's branch `G`: the zero-set points pairing negatively with the exit
point. -/
def southBoundary (Y : Fin 3 → ℝ) (ve : ℝ) : Set dS₂ :=
  {q | associated η Y q = 0 ∧ associated η (q : Fin 3 → ℝ) (dS2Null (zeroCurveU Y ve) ve) < 0}

end

public section

/-- The vacuum dilaton in null coordinates:
`η (Y, X(u, v)) = (u (A v - β) - (α v - A)) / (1 - u v)`. -/
lemma associated_η_dS2Null_eq (Y : Fin 3 → ℝ) {u v : ℝ} (huv : u * v ≠ 1) :
    associated η Y (dS2Null u v) =
      (u * (Y 1 * v - (Y 0 - Y 2)) - ((Y 0 + Y 2) * v - Y 1)) / (1 - u * v) := by
  have h' : 1 - u * v ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
  rw [associated_η_apply]
  simp [dS2Null]
  field_simp
  ring

/-- The zero curve: off `A v = β`, `η (Y, X(u, v)) = 0` exactly when
`u = (α v - A)/(A v - β)`. -/
lemma associated_η_dS2Null_eq_zero_iff (Y : Fin 3 → ℝ) {u v : ℝ} (huv : u * v ≠ 1)
    (hD : Y 1 * v - (Y 0 - Y 2) ≠ 0) :
    associated η Y (dS2Null u v) = 0 ↔ u = zeroCurveU Y v := by
  rw [associated_η_dS2Null_eq Y huv, div_eq_zero_iff, or_iff_left (sub_ne_zero.2 (Ne.symm huv)),
    sub_eq_zero, zeroCurveU, eq_div_iff hD]

/-- Lead time from the crossing point. With `C = Y₁² + Y₂² − Y₀² ≥ 0` and
`s = √C`, the hyperbolic subtraction of `tanh t_* = (Y₀Y₂ − Y₁ s)/(Y₁² + Y₂²)` from
`tanh t_H = Y₂/Y₀` is `s / Y₁`. The crossing point exists iff `Y₂² < Y₀²`, which forces `Y₀ ≠ 0`
and `Y₀ Y₁ + Y₂ s ≠ 0`; `Y₀, Y₁, C > 0` is not assumed. At `Y₁ = 0` both sides are
`0` only through `x / 0 = 0`; the statement has content for `Y₁ ≠ 0`. -/
lemma tanh_sub_eq_sqrt_div {Y₀ Y₁ Y₂ : ℝ} (h₂ : Y₂ ^ 2 < Y₀ ^ 2)
    (hC : 0 ≤ Y₁ ^ 2 + Y₂ ^ 2 - Y₀ ^ 2) :
    (Y₂ / Y₀ - (Y₀ * Y₂ - Y₁ * √(Y₁ ^ 2 + Y₂ ^ 2 - Y₀ ^ 2)) / (Y₁ ^ 2 + Y₂ ^ 2)) /
        (1 - Y₂ / Y₀ * ((Y₀ * Y₂ - Y₁ * √(Y₁ ^ 2 + Y₂ ^ 2 - Y₀ ^ 2)) / (Y₁ ^ 2 + Y₂ ^ 2))) =
      √(Y₁ ^ 2 + Y₂ ^ 2 - Y₀ ^ 2) / Y₁ := by
  set s := √(Y₁ ^ 2 + Y₂ ^ 2 - Y₀ ^ 2)
  have hs : s ^ 2 = Y₁ ^ 2 + Y₂ ^ 2 - Y₀ ^ 2 := Real.sq_sqrt hC
  have hY0 : Y₀ ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg Y₂]
  have hD : 0 < Y₁ ^ 2 + Y₂ ^ 2 := by nlinarith [sq_nonneg Y₂, sq_pos_of_ne_zero hY0]
  have hdiff : (Y₀ * Y₁) ^ 2 - (Y₂ * s) ^ 2 = (Y₁ ^ 2 + Y₂ ^ 2) * (Y₀ ^ 2 - Y₂ ^ 2) := by
    rw [mul_pow Y₂ s, hs]
    ring
  have hK : Y₀ * Y₁ + Y₂ * s ≠ 0 := fun hK ↦ (mul_pos hD (sub_pos.2 h₂)).ne' <| by
    rw [← hdiff, eq_neg_of_add_eq_zero_left hK]
    ring
  have h1 : 1 - Y₂ / Y₀ * ((Y₀ * Y₂ - Y₁ * s) / (Y₁ ^ 2 + Y₂ ^ 2)) =
      Y₁ * (Y₀ * Y₁ + Y₂ * s) / (Y₀ * (Y₁ ^ 2 + Y₂ ^ 2)) := by
    field_simp
    ring
  have h2 : Y₂ / Y₀ - (Y₀ * Y₂ - Y₁ * s) / (Y₁ ^ 2 + Y₂ ^ 2) =
      s * (Y₀ * Y₁ + Y₂ * s) / (Y₀ * (Y₁ ^ 2 + Y₂ ^ 2)) := by
    field_simp
    linear_combination (-Y₂) * hs
  rw [h1, h2]
  rcases eq_or_ne Y₁ 0 with h | h
  · simp [h]
  · rw [div_div_div_cancel_right₀ (mul_ne_zero hY0 hD.ne'), mul_div_mul_right _ _ hK]

/-- `tanh (2 artanh r) = 2r/(1 + r²)` in rational form: for a null charge
`2 η(Y_b, Y_a) = |Y_b|² + |Y_a|²`, so `|Y_b| |Y_a| / η(Y_b, Y_a) = 2r/(1 + r²)` with
`r = |Y_a|/|Y_b|`. At `b = 0` the left side vanishes and the right side is `0` through
`a / 0 = 0`, so `0 < b` is not assumed; it has content for `b ≠ 0`. -/
lemma two_mul_div_one_add_sq (a b : ℝ) :
    a * b / ((a ^ 2 + b ^ 2) / 2) = 2 * (a / b) / (1 + (a / b) ^ 2) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · field_simp
    ring

/-- `A > 0` for the post-pulse charge, by Cauchy–Schwarz, with no continuity argument in the pulse
strength: `C = (Φ + g M₁)² - g² M₀ M₂ > 0`, `Φ > 0` and `M₁² ≤ M₀ M₂` force
`A = Φ + g M₁ > 0`. -/
lemma add_mul_pos_of_sq_sub_pos {Φ g M₀ M₁ M₂ : ℝ} (hΦ : 0 < Φ)
    (hw : M₁ ^ 2 ≤ M₀ * M₂) (hC : 0 < (Φ + g * M₁) ^ 2 - g ^ 2 * M₀ * M₂) : 0 < Φ + g * M₁ := by
  have h1 : 0 < Φ ^ 2 + 2 * g * Φ * M₁ := by nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg g)]
  have h2 : 0 < Φ + 2 * g * M₁ := by nlinarith
  rcases le_or_gt 0 M₁ with h | h
  · nlinarith
  · nlinarith

/-!
## B. The south boundary and the observer's branch
-/

section South

variable {Y : Fin 3 → ℝ} {ve : ℝ}

/-- The roots of `P`: for `α = Y⁰ + Y²`, `β = Y⁰ - Y²`, `A = Y¹` and `C = η (Y)` positive,
`0 < v₋ < v₊`. -/
lemma zeroCurveRoot_pos_lt (hα : 0 < Y 0 + Y 2) (hβ : 0 < Y 0 - Y 2) (hA : 0 < Y 1)
    (hY : 0 < η Y) : 0 < zeroCurveRoot Y (-1) ∧ zeroCurveRoot Y (-1) < zeroCurveRoot Y 1 := by
  have hs : √(η Y) ^ 2 = η Y := Real.sq_sqrt hY.le
  have hspos : 0 < √(η Y) := Real.sqrt_pos.mpr hY
  have hC : η Y = Y 1 ^ 2 - (Y 0 + Y 2) * (Y 0 - Y 2) := by rw [η_apply]; ring
  have hsA : √(η Y) < Y 1 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [zeroCurveRoot]
    exact div_pos (by linarith) hα
  · rw [zeroCurveRoot, zeroCurveRoot]
    exact div_lt_div_of_pos_right (by linarith) hα

/-- The data of the south boundary: with `α = Y⁰ + Y²`, `β = Y⁰ - Y²`, `A = Y¹` and `C = η (Y)`
positive, the roots satisfy `0 < v₋ < v₊`, and the exit point `X(u(v_e), v_e)` of a last ray
`v_e < v₋` is on the zero set with `u(v_e) v₋ < 1 < u(v_e) v₊`. Every `v_e < 0` qualifies, since
`v₋ > 0`. -/
lemma southBoundary_data (hα : 0 < Y 0 + Y 2) (hβ : 0 < Y 0 - Y 2) (hA : 0 < Y 1)
    (hY : 0 < η Y) (hve : ve < zeroCurveRoot Y (-1)) :
    0 < zeroCurveRoot Y (-1) ∧ zeroCurveRoot Y (-1) < zeroCurveRoot Y 1 ∧
      Y 1 * ve - (Y 0 - Y 2) ≠ 0 ∧ zeroCurveU Y ve * ve < 1 ∧
      zeroCurveU Y ve * zeroCurveRoot Y (-1) < 1 ∧ 1 < zeroCurveU Y ve * zeroCurveRoot Y 1 := by
  obtain ⟨hm0, hmp⟩ := zeroCurveRoot_pos_lt hα hβ hA hY
  have hs : √(η Y) ^ 2 = η Y := Real.sq_sqrt hY.le
  have hspos : 0 < √(η Y) := Real.sqrt_pos.mpr hY
  have hC : η Y = Y 1 ^ 2 - (Y 0 + Y 2) * (Y 0 - Y 2) := by rw [η_apply]; ring
  have hsA : √(η Y) < Y 1 := by nlinarith
  have hve' : (Y 0 + Y 2) * ve < Y 1 - √(η Y) := by
    rw [zeroCurveRoot, lt_div_iff₀ hα] at hve
    linarith
  have h1 : 0 < Y 1 - √(η Y) - (Y 0 + Y 2) * ve := by linarith
  have h2 : 0 < Y 1 + √(η Y) - (Y 0 + Y 2) * ve := by linarith
  have hD : Y 1 * ve - (Y 0 - Y 2) < 0 := by
    nlinarith [mul_lt_mul_of_pos_left hve' hA, mul_pos hspos (sub_pos.2 hsA)]
  have hu : zeroCurveU Y ve = (Y 1 - (Y 0 + Y 2) * ve) / ((Y 0 - Y 2) - Y 1 * ve) := by
    rw [zeroCurveU, ← neg_div_neg_eq]
    ring_nf
  have hden : 0 < (Y 0 - Y 2) - Y 1 * ve := by linarith
  refine ⟨hm0, hmp, hD.ne, ?_, ?_, ?_⟩
  · rw [hu, div_mul_eq_mul_div, div_lt_one hden]
    nlinarith [mul_pos h1 h2]
  · rw [hu, zeroCurveRoot, div_mul_div_comm, div_lt_one (by positivity)]
    nlinarith [mul_pos hspos h1]
  · rw [hu, zeroCurveRoot, div_mul_div_comm, one_lt_div (by positivity)]
    nlinarith [mul_pos hspos h2]

/-- The south branch `nullBranch v₊ v₋`: its null ends are orthogonal to `Y`. -/
lemma nullBranch_root_spec (hα : 0 < Y 0 + Y 2) (hY : 0 < η Y) :
    zeroCurveRoot Y 1 ≠ zeroCurveRoot Y (-1) ∧
      associated η Y (nullCharge (zeroCurveRoot Y 1)) = 0 ∧
      associated η Y (nullCharge (zeroCurveRoot Y (-1))) = 0 := by
  refine ⟨?_, associated_η_nullCharge_root hY.le hα.ne' 1 (by norm_num),
    associated_η_nullCharge_root hY.le hα.ne' (-1) (by norm_num)⟩
  rw [zeroCurveRoot, zeroCurveRoot, Ne, div_left_inj₀ hα.ne']
  intro h
  linarith [Real.sqrt_pos.mpr hY]

/-- The exit point `X(u(v_e), v_e)` lies on the antipode of the south branch `nullBranch v₊ v₋`:
it pairs negatively with the future null end `n(v₊)`, since `u(v_e) v₊ > 1`. -/
lemma exitPoint_spec (hα : 0 < Y 0 + Y 2) (hβ : 0 < Y 0 - Y 2) (hA : 0 < Y 1)
    (hY : 0 < η Y) (hve : ve < zeroCurveRoot Y (-1)) :
    ∃ a b : Fin 3 → ℝ, ∃ s₀ : ℝ, η a = 1 ∧ η b = -1 ∧ associated η a b = 0 ∧ 0 < b 0 ∧
      a - b = (-4 / (zeroCurveRoot Y 1 - zeroCurveRoot Y (-1)) ^ 2) •
        nullCharge (zeroCurveRoot Y (-1)) ∧
      (∀ s, nullBranch (zeroCurveRoot Y 1) (zeroCurveRoot Y (-1)) s =
        Real.cosh s • a + Real.sinh s • b) ∧
      associated η Y a = 0 ∧ associated η Y b = 0 ∧
      dS2Null (zeroCurveU Y ve) ve = -(Real.cosh s₀ • a + Real.sinh s₀ • b) := by
  obtain ⟨hne, hYp, hYm⟩ := nullBranch_root_spec hα hY
  obtain ⟨-, hmp, hD, huv, -, hup⟩ := southBoundary_data hα hβ hA hY hve
  obtain ⟨a, b, ha, hb, hab, hb0, hℓ, hℓ', he, hYab⟩ := nullBranch_spec hne
  obtain ⟨hYa, hYb⟩ := hYab Y hYp hYm
  have hNLmem : dS2Null (zeroCurveU Y ve) ve ∈ dS₂ := dS2Null_mem huv.ne
  have hNL0 : associated η Y (dS2Null (zeroCurveU Y ve) ve) = 0 :=
    (associated_η_dS2Null_eq_zero_iff Y huv.ne hD).mpr rfl
  have h1 : 0 < 1 - zeroCurveU Y ve * ve := by linarith
  have h3 : 0 < (zeroCurveRoot Y 1 - ve) * (zeroCurveRoot Y 1 * zeroCurveU Y ve - 1) :=
    mul_pos (by linarith [(southBoundary_data hα hβ hA hY hve).1]) (by rw [mul_comm]; linarith)
  have hNLℓ : associated η (dS2Null (zeroCurveU Y ve) ve) (a + b) < 0 := by
    rw [hℓ, associated_isSymm, associated_η_nullCharge_dS2Null, div_neg_iff]
    exact .inr ⟨by nlinarith [h3], h1⟩
  rcases eq_branch_or_eq_neg_branch hY.ne' ha hb hab hYa hYb (X := ⟨_, hNLmem⟩) hNL0 with
    ⟨s, hs⟩ | ⟨s, hs⟩
  · have hX : associated η ((⟨_, hNLmem⟩ : dS₂) : Fin 3 → ℝ) (a + b) < 0 := hNLℓ
    have e' : associated η ((⟨_, hNLmem⟩ : dS₂) : Fin 3 → ℝ) (a + b) = Real.exp (-s) := by
      rw [hs, ← Real.cosh_sub_sinh]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        associated_eq_self_apply, ha, hb, hab, associated_isSymm ℝ η b a]
      ring
    linarith [Real.exp_pos (-s)]
  · exact ⟨a, b, s, ha, hb, hab, hb0, hℓ', he, hYa, hYb, hs⟩

/-- The south boundary is the branch of the zero set ending at `v₊`: the antipode
of the observer's branch `G` is `nullBranch v₊ v₋`, the branch with future null end `n(v₊)` and
past null end `n(v₋)`. The exit point fixes the branch of `G` (`exitPoint_spec`). -/
lemma mem_southBoundary_iff (hα : 0 < Y 0 + Y 2) (hβ : 0 < Y 0 - Y 2) (hA : 0 < Y 1)
    (hY : 0 < η Y) (hve : ve < zeroCurveRoot Y (-1)) {q : dS₂} :
    q ∈ southBoundary Y ve ↔
      ∃ s, (q : Fin 3 → ℝ) = nullBranch (zeroCurveRoot Y 1) (zeroCurveRoot Y (-1)) s := by
  obtain ⟨a, b, s₀, ha, hb, hab, -, -, he, hYa, hYb, hs₀⟩ := exitPoint_spec hα hβ hA hY hve
  constructor
  · rintro ⟨hq0, hqNL⟩
    rcases eq_branch_or_eq_neg_branch hY.ne' ha hb hab hYa hYb hq0 with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact ⟨s, by rw [hs, he]⟩
    · rw [hs, hs₀, map_neg, map_neg, LinearMap.neg_apply, neg_neg,
        associated_η_branch ha hb hab] at hqNL
      linarith [Real.one_le_cosh (s - s₀)]
  · rintro ⟨s, hs⟩
    rw [he] at hs
    refine ⟨?_, ?_⟩
    · rw [hs, map_add, map_smul, map_smul, hYa, hYb, smul_zero, smul_zero, add_zero]
    · rw [hs, hs₀, map_neg, associated_η_branch ha hb hab]
      linarith [Real.one_le_cosh (s - s₀)]

/-- The observer's branch `G` is the antipode `-nullBranch v₊ v₋` of the south boundary. -/
lemma mem_observerBranch_iff (hα : 0 < Y 0 + Y 2) (hβ : 0 < Y 0 - Y 2) (hA : 0 < Y 1)
    (hY : 0 < η Y) (hve : ve < zeroCurveRoot Y (-1)) {q : dS₂} :
    q ∈ observerBranch Y ve ↔
      ∃ s, (q : Fin 3 → ℝ) = -nullBranch (zeroCurveRoot Y 1) (zeroCurveRoot Y (-1)) s := by
  obtain ⟨a, b, s₀, ha, hb, hab, -, -, he, hYa, hYb, hs₀⟩ := exitPoint_spec hα hβ hA hY hve
  constructor
  · rintro ⟨hq0, hqNL⟩
    rcases eq_branch_or_eq_neg_branch hY.ne' ha hb hab hYa hYb hq0 with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs, hs₀, map_neg, associated_η_branch ha hb hab] at hqNL
      linarith [Real.one_le_cosh (s - s₀)]
    · exact ⟨s, by rw [hs, he]⟩
  · rintro ⟨s, hs⟩
    rw [he] at hs
    refine ⟨?_, ?_⟩
    · rw [hs, map_neg, map_add, map_smul, map_smul, hYa, hYb, smul_zero, smul_zero, add_zero,
        neg_zero]
    · rw [hs, hs₀, map_neg, map_neg, LinearMap.neg_apply, neg_neg,
        associated_η_branch ha hb hab]
      linarith [Real.one_le_cosh (s - s₀)]

/-- The observer's exit point from the pulse lies on its branch `G`. -/
lemma exitPoint_mem_observerBranch (hD : Y 1 * ve - (Y 0 - Y 2) ≠ 0)
    (huv : zeroCurveU Y ve * ve < 1) :
    (⟨dS2Null (zeroCurveU Y ve) ve, dS2Null_mem huv.ne⟩ : dS₂) ∈ observerBranch Y ve := by
  have h1 : 0 < associated η (dS2Null (zeroCurveU Y ve) ve) (dS2Null (zeroCurveU Y ve) ve) := by
    rw [associated_eq_self_apply, η_dS2Null huv.ne]
    exact one_pos
  exact ⟨(associated_η_dS2Null_eq_zero_iff Y huv.ne hD).mpr rfl, h1⟩

/-- The south boundary is the antipode of `G`: `q ∈ S` iff `-q ∈ G`. -/
lemma neg_mem_observerBranch_iff {q : dS₂} :
    (⟨_, pseudosphere.neg_mem q.2⟩ : dS₂) ∈ observerBranch Y ve ↔ q ∈ southBoundary Y ve := by
  simp only [observerBranch, southBoundary, mem_ofPred_eq, map_neg, LinearMap.neg_apply,
    neg_eq_zero, neg_pos]

/-- Quantifiers over the south boundary are quantifiers over the parameter of
`nullBranch v₊ v₋`. -/
lemma exists_mem_southBoundary_iff (hα : 0 < Y 0 + Y 2) (hβ : 0 < Y 0 - Y 2) (hA : 0 < Y 1)
    (hY : 0 < η Y) (hve : ve < zeroCurveRoot Y (-1)) {P : dS₂ → Prop} :
    (∃ q ∈ southBoundary Y ve, P q) ↔
      ∃ r, P ⟨_, nullBranch_mem (nullBranch_root_spec hα hY).1 r⟩ := by
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨r, hr⟩ := (mem_southBoundary_iff hα hβ hA hY hve).mp hq
    obtain rfl : q = ⟨_, nullBranch_mem (nullBranch_root_spec hα hY).1 r⟩ := Subtype.ext hr
    exact ⟨r, h⟩
  · rintro ⟨r, h⟩
    exact ⟨_, (mem_southBoundary_iff hα hβ hA hY hve).mpr ⟨r, rfl⟩, h⟩

/-- Clause (ii), signalling to the south boundary: a point `X(u, v)` of the null patch with
`v < v₊` (for the north boundary before or inside the pulse, `v < 0`) can signal to the south
boundary iff `u < u_* = 1/v₊`. -/
lemma exists_southBoundary_causalLE_iff (hα : 0 < Y 0 + Y 2) (hβ : 0 < Y 0 - Y 2)
    (hA : 0 < Y 1) (hY : 0 < η Y) (hve : ve < zeroCurveRoot Y (-1)) {u v : ℝ}
    (huv : u * v < 1)
    (hv : v < zeroCurveRoot Y 1) :
    (letI := negMetric (𝓡 2) dS₂;
      ∃ q ∈ southBoundary Y ve,
        ambientTime.coneStructure.CausalLE ⟨dS2Null u v, dS2Null_mem huv.ne⟩ q) ↔
      u * zeroCurveRoot Y 1 < 1 := by
  rw [exists_mem_southBoundary_iff hα hβ hA hY hve,
    exists_causalLE_nullBranch_iff (nullBranch_root_spec hα hY).1 huv hv]

/-- Clause (i), one-way contact: no causal curve runs from the south boundary to any point of
the causal past of the observer's branch `G` (the observer's worldline, a future causal curve
reaching `G` at its exit point from the pulse, lies there), and none runs from a point of `G` to
the south boundary. A causal chain `q ≤ N ≤ p` would join the antipodal branches. -/
lemma not_causalLE_southBoundary (hα : 0 < Y 0 + Y 2) (hβ : 0 < Y 0 - Y 2)
    (hA : 0 < Y 1) (hY : 0 < η Y) (hve : ve < zeroCurveRoot Y (-1)) {p q N : dS₂}
    (hp : p ∈ observerBranch Y ve)
    (hq : q ∈ southBoundary Y ve)
    (hN : letI := negMetric (𝓡 2) dS₂; ambientTime.coneStructure.CausalLE N p) :
    letI := negMetric (𝓡 2) dS₂
    ¬ ambientTime.coneStructure.CausalLE q N ∧ ¬ ambientTime.coneStructure.CausalLE p q := by
  obtain ⟨a, b, -, ha, hb, hab, -, -, he, -, -, -⟩ := exitPoint_spec hα hβ hA hY hve
  obtain ⟨s, hs⟩ := (mem_southBoundary_iff hα hβ hA hY hve).mp hq
  obtain ⟨s', hs'⟩ := (mem_observerBranch_iff hα hβ hA hY hve).mp hp
  have hqβ : q = ⟨_, cosh_smul_add_sinh_smul_mem_dS2 ha hb hab s⟩ := Subtype.ext (hs.trans (he s))
  have hpβ : p = ⟨_, pseudosphere.neg_mem (cosh_smul_add_sinh_smul_mem_dS2 ha hb hab s')⟩ :=
    Subtype.ext (by rw [hs', he])
  obtain ⟨h1, h2⟩ := not_causalLE_antipodal_branch
    (β := fun r ↦ ⟨_, cosh_smul_add_sinh_smul_mem_dS2 ha hb hab r⟩)
    (β' := fun r ↦ ⟨_, pseudosphere.neg_mem (cosh_smul_add_sinh_smul_mem_dS2 ha hb hab r)⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) s s'
  subst hqβ hpβ
  exact ⟨fun h ↦ h1 (letI := negMetric (𝓡 2) dS₂; h.trans hN), h2⟩

/-- The causal future of the south boundary, exactly: a point `X(u, v)` of the null patch with
`v ≤ v₋` is reached from the south boundary iff `u > 1/v₋`; `J⁺` of a branch is
`{η (X, a - b) > 0}`, and `a - b ∝ -n(v₋)`. At `v = v₋` both sides fail. -/
lemma exists_southBoundary_causalLE_iff' (hα : 0 < Y 0 + Y 2) (hβ : 0 < Y 0 - Y 2)
    (hA : 0 < Y 1) (hY : 0 < η Y) (hve : ve < zeroCurveRoot Y (-1)) {u v : ℝ}
    (huv : u * v < 1)
    (hv : v ≤ zeroCurveRoot Y (-1)) :
    (letI := negMetric (𝓡 2) dS₂;
      ∃ q ∈ southBoundary Y ve,
        ambientTime.coneStructure.CausalLE q ⟨dS2Null u v, dS2Null_mem huv.ne⟩) ↔
      1 < u * zeroCurveRoot Y (-1) := by
  obtain ⟨a, b, -, -, -, -, hb0, hℓ', he, -, -, -⟩ := exitPoint_spec hα hβ hA hY hve
  have hne := (nullBranch_root_spec hα hY).1
  have hdata := southBoundary_data hα hβ hA hY hve
  have key := exists_causalLE_branch_iff' hb0 (β := fun r ↦ ⟨_, nullBranch_mem hne r⟩) he
    ⟨dS2Null u v, dS2Null_mem huv.ne⟩
  set w' := zeroCurveRoot Y (-1)
  have hμ : -4 / (zeroCurveRoot Y 1 - w') ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (pow_pos (sub_pos.mpr hdata.2.1) 2)
  have h1 : 0 < 1 - u * v := by linarith
  have h2 : 0 ≤ w' - v := by linarith
  have hpair : associated η (dS2Null u v) (a - b) =
      -4 / (zeroCurveRoot Y 1 - w') ^ 2 * ((w' - v) * (1 - w' * u) / (1 - u * v)) := by
    rw [hℓ', map_smul, smul_eq_mul, associated_isSymm, associated_η_nullCharge_dS2Null]
    ring
  rw [exists_mem_southBoundary_iff hα hβ hA hY hve, key, Subtype.coe_mk, hpair]
  constructor
  · intro h
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h' | h'
    · exact absurd h'.1 hμ.not_gt
    · rcases div_neg_iff.1 h'.2 with h3 | h3
      · linarith [h3.2]
      · nlinarith [h3.1]
  · intro h
    refine mul_pos_of_neg_of_neg hμ (div_neg_of_neg_of_pos ?_ h1)
    refine mul_neg_of_pos_of_neg (lt_of_le_of_ne h2 fun e ↦ ?_) (by linarith [mul_comm u w'])
    rw [eq_comm, sub_eq_zero] at e
    rw [← e] at huv
    linarith

/-- Clause (i) in null coordinates: the north boundary before and
inside the pulse has `v < 0` and `0 < u ≤ u_L`, with `u_L = u(v_e)` its value on the last ray; since
`u_L < 1/v₋`, no causal curve reaches it from the south boundary. The proof needs only `v ≤ v₋`,
which is sharp (`DeSitterCausalTest.exists_southBoundary_causalLE_beyond`) and contains
`v < 0`. -/
lemma not_causalLE_southBoundary_of_le (hα : 0 < Y 0 + Y 2) (hβ : 0 < Y 0 - Y 2)
    (hA : 0 < Y 1) (hY : 0 < η Y) (hve : ve < zeroCurveRoot Y (-1)) {u v : ℝ}
    (huv : u * v < 1)
    (hv : v ≤ zeroCurveRoot Y (-1)) (hu : u ≤ zeroCurveU Y ve) {q : dS₂}
    (hq : q ∈ southBoundary Y ve) :
    letI := negMetric (𝓡 2) dS₂
    ¬ ambientTime.coneStructure.CausalLE q ⟨dS2Null u v, dS2Null_mem huv.ne⟩ := by
  obtain ⟨hm0, -, -, -, hum, -⟩ := southBoundary_data hα hβ hA hY hve
  intro h
  have := (exists_southBoundary_causalLE_iff' hα hβ hA hY hve huv hv).mp ⟨q, hq, h⟩
  nlinarith [mul_le_mul_of_nonneg_right hu hm0.le]

/-- On `G₀(t) = X(eᵗ, -e⁻ᵗ)`, the criterion of `exists_southBoundary_causalLE_iff` reads
`t < -ln v₊`. -/
lemma exists_southBoundary_causalLE_exp_iff (hα : 0 < Y 0 + Y 2) (hβ : 0 < Y 0 - Y 2)
    (hA : 0 < Y 1) (hY : 0 < η Y) (hve : ve < zeroCurveRoot Y (-1)) (t : ℝ) :
    (letI := negMetric (𝓡 2) dS₂;
      ∃ q ∈ southBoundary Y ve, ambientTime.coneStructure.CausalLE
        ⟨dS2Null (Real.exp t) (-Real.exp (-t)), dS2Null_mem (exp_mul_neg_exp_neg_ne_one t)⟩ q) ↔
      t < -Real.log (zeroCurveRoot Y 1) := by
  have hw : 0 < zeroCurveRoot Y 1 :=
    (southBoundary_data hα hβ hA hY hve).1.trans (southBoundary_data hα hβ hA hY hve).2.1
  rw [exists_southBoundary_causalLE_iff hα hβ hA hY hve
    (by rw [mul_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; norm_num)
    (by linarith [Real.exp_pos (-t)]), ← Real.log_lt_log_iff (by positivity) one_pos,
    Real.log_mul (Real.exp_pos t).ne' hw.ne', Real.log_exp, Real.log_one]
  constructor <;> intro h <;> linarith

/-- The lead time, clause (iii): let `Y⁰, Y¹ > 0` and
`C = η (Y) > 0`. If the incoming geodesic `G₀ : t ↦ (sinh t, 0, cosh t)` meets the zero set at
proper time `t_H`, and `t_*` is the last time on `G₀` from which a signal reaches the south
boundary, then `tanh (t_H - t_*) = √C / Y¹`. Here `tanh t_H = Y²/Y⁰`, so
`(Y²)² < (Y⁰)²` follows from `|tanh| < 1` and is not assumed, and by the signalling criterion
`t_* = -ln v₊`, so `tanh t_* = (Y⁰Y² - Y¹√C)/((Y¹)² + (Y²)²)`; the subtraction is
`tanh_sub_eq_sqrt_div`. -/
lemma tanh_sub_eq_sqrt_div_of_signalling (hY0 : 0 < Y 0) (hY1 : 0 < Y 1)
    (hY : 0 < η Y) (hve : ve < zeroCurveRoot Y (-1)) {tH tS : ℝ}
    (hH : associated η Y ![Real.sinh tH, 0, Real.cosh tH] = 0)
    (hS : ∀ t, (letI := negMetric (𝓡 2) dS₂;
      ∃ q ∈ southBoundary Y ve, ambientTime.coneStructure.CausalLE
        ⟨dS2Null (Real.exp t) (-Real.exp (-t)), dS2Null_mem (exp_mul_neg_exp_neg_ne_one t)⟩ q) ↔
      t < tS) :
    Real.tanh (tH - tS) = √(η Y) / Y 1 := by
  rw [associated_η_apply] at hH
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_zero, add_zero] at hH
  have htH : Real.tanh tH = Y 2 / Y 0 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_div_iff (Real.cosh_pos tH).ne' hY0.ne']
    linarith
  have hlt : Y 2 < Y 0 := (div_lt_one hY0).1 (htH ▸ Real.tanh_lt_one tH)
  have hgt : -Y 0 < Y 2 := by
    rw [← neg_one_mul, ← lt_div_iff₀ hY0, ← htH]
    exact Real.neg_one_lt_tanh tH
  have hα : 0 < Y 0 + Y 2 := by linarith
  have hβ : 0 < Y 0 - Y 2 := by linarith
  have hw : 0 < zeroCurveRoot Y 1 :=
    (southBoundary_data hα hβ hY1 hY hve).1.trans (southBoundary_data hα hβ hY1 hY hve).2.1
  have key (t : ℝ) : t < tS ↔ t < -Real.log (zeroCurveRoot Y 1) := by
    rw [← hS t, exists_southBoundary_causalLE_exp_iff hα hβ hY1 hY hve]
  have htS : tS = -Real.log (zeroCurveRoot Y 1) :=
    le_antisymm (le_of_forall_lt fun t ht ↦ (key t).mp ht)
      (le_of_forall_lt fun t ht ↦ (key t).mpr ht)
  have hs : √(η Y) ^ 2 = -Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2 := by rw [Real.sq_sqrt hY.le, η_apply]
  have hC : η Y = Y 1 ^ 2 + Y 2 ^ 2 - Y 0 ^ 2 := by rw [η_apply]; ring
  have htS' : Real.tanh tS = (Y 0 * Y 2 - Y 1 * √(η Y)) / (Y 1 ^ 2 + Y 2 ^ 2) := by
    rw [htS, Real.tanh_neg, Real.tanh_log hw.ne', ← neg_div, div_eq_div_iff (by positivity)
      (by positivity), zeroCurveRoot, one_mul]
    field_simp
    linear_combination (-(Y 0 * Y 2) + Y 1 ^ 2 + Y 1 * √(η Y) - Y 2 ^ 2) * hs
  rw [Real.tanh_sub, htH, htS', hC]
  exact tanh_sub_eq_sqrt_div (sq_lt_sq' hgt hlt) (by rw [← hC]; exact hY.le)

/-- The lead time of a shock: for a single shock,
`Y - Φ e₁` null, the lead time `Δ = t_H - t_*` of `tanh_sub_eq_sqrt_div_of_signalling` has
`tanh Δ = 2r/(1 + r²)` with `r = √C/Φ`, the ratio `𝒮_a/𝒮_b` of the dynamical entropies after and
before the shock: `Δ = 2 artanh r`. The null charge gives `2 Φ Y¹ = Φ² + C`
(`two_mul_div_one_add_sq`), which with `Y¹, C > 0` forces `Φ > 0`, so it is not assumed. -/
lemma tanh_sub_eq_of_shock (hY0 : 0 < Y 0) (hY1 : 0 < Y 1)
    (hY : 0 < η Y) (hve : ve < zeroCurveRoot Y (-1)) {Φ : ℝ}
    (hshock : η (Y - Φ • Pi.single 1 1) = 0)
    {tH tS : ℝ} (hH : associated η Y ![Real.sinh tH, 0, Real.cosh tH] = 0)
    (hS : ∀ t, (letI := negMetric (𝓡 2) dS₂;
      ∃ q ∈ southBoundary Y ve, ambientTime.coneStructure.CausalLE
        ⟨dS2Null (Real.exp t) (-Real.exp (-t)), dS2Null_mem (exp_mul_neg_exp_neg_ne_one t)⟩ q) ↔
      t < tS) :
    Real.tanh (tH - tS) = 2 * (√(η Y) / Φ) / (1 + (√(η Y) / Φ) ^ 2) := by
  rw [tanh_sub_eq_sqrt_div_of_signalling hY0 hY1 hY hve hH hS, ← two_mul_div_one_add_sq]
  have hs : √(η Y) ^ 2 = η Y := Real.sq_sqrt hY.le
  rw [η_apply] at hshock
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hshock
  simp at hshock
  have hΦ : 0 < Φ := by nlinarith [η_apply Y]
  have hY1' : Y 1 = (√(η Y) ^ 2 + Φ ^ 2) / 2 / Φ := by
    rw [hs, η_apply]
    field_simp
    linear_combination (-1 : ℝ) * hshock
  rw [hY1', div_div_eq_mul_div, mul_comm]

end South

end

end PseudoRiemannian.JT
