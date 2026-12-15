/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Relativity.General.JT.TimeOrientation
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Pseudosphere.Geodesic
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# The causal order of `dS₂`

The causal relations of `dS₂` are those of its time orientation `ambientTime`
(`PseudoRiemannian/JT/TimeOrientation.lean`): `ambientTime.coneStructure.CausalLE` (`≤`) and
`ambientTime.coneStructure.ChronoLT` (`≪`), the relations of the cone structure engine: locally
Lipschitz causal curves and piecewise `C¹` timelike curves, the causality relations of O'Neill,
Chapter 14. Two points of
the hyperboloid are related exactly when their embedding product is at least one:
* `p ≤ q` iff `q = p`, or `η (p, q) ≥ 1` and `X⁰` increases from `p` to `q`, that is, `q - p` is
  future causal in `(ℝ³, -η)` (`causalLE_ambientTime_iff`);
* `p ≪ q` iff `η (p, q) > 1` and `X⁰` increases, that is, `q - p` is future timelike
  (`chronoLT_ambientTime_iff`).

## i. Overview

One inclusion is the bound of `J⁺` and `I⁺` by the ambient future cones
(`eq_or_isFutureCausal_sub_of_causalLE`, `isFutureTimelike_sub_of_chronoLT`). For the other, a
future null `q - p` gives the null line `p + s (q - p)` of `dS₂`; a future timelike `q - p` is
reached by two null segments `p → r → q`, along a future null `n ⊥ p` built from the `η`-cross
product, and by the timelike
geodesic `cosh s p + sinh s w`, whose velocity stays in the timecone of `q - p`.

For a timelike branch `β(s) = cosh s a + sinh s b` with future null end `ℓ = a + b`, the causal past
of `β` is `{X | η (X, ℓ) > 0}`: `η (β s, ℓ) = e^{-s}` bounds it, and `η (X, β s) → ∞` fills it
(`exists_causalLE_branch_iff`); antipodal branches are causally disconnected
(`not_causalLE_antipodal_branch`). A curve of this form in `dS₂` has `η a = 1`, `η b = -1` and
`a ⊥ b` (`forall_cosh_smul_add_sinh_smul_mem_dS2_iff`), so the branch theorems take the curve
alone. The branch `nullBranch w w'` with future null end `n(w)` (`nullCharge`) lies on the zero set
of `η (Y, ·)` when `w, w'` are the roots of `P(v) = -α v² + 2 A v - β`; since
`η (X(u, v), n(w)) = (w - v)(1 - w u)/(1 - u v)`, a point of the null patch with `v < w` signals to
it iff `u w < 1` (`exists_causalLE_nullBranch_iff`).

* `PseudoRiemannian.JT.nullBranch w w' s`: the timelike branch with null ends `n(w)` (future) and
  `n(w')` (past).

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`. The causal
relations are those of the spacetime metric `-g` of `dS₂` (`PseudoRiemannian.negMetric`), and the
ambient causal predicates those of `-η` (`PseudoRiemannian.JT.negη`); `η` and `g` are unchanged.

## ii. Key results

* `causalLE_ambientTime_iff`, `causalLE_ambientTime_iff_isFutureCausal`: the causal future of a
  point of `dS₂`.
* `chronoLT_ambientTime_iff`, `chronoLT_ambientTime_iff_isFutureTimelike`: the chronological
  future of a point of `dS₂`.
* `causalLE_or_causalLE_iff`, `chronoLT_or_chronoLT_iff`: two points are causally
  (chronologically) related iff `η (p, q) ≥ 1` (`> 1`).
* `exists_causalLE_branch_iff`, `exists_causalLE_branch_iff'`: the causal past and future of a
  timelike branch.
* `not_causalLE_antipodal_branch`: antipodal branches are causally disconnected.
* `eq_branch_or_eq_neg_branch`: a plane section is the union of two antipodal branches.
* `exists_causalLE_nullBranch_iff`: the signalling criterion `u w < 1`.

## iii. Table of contents

- A. The causal order of `dS₂`
- B. The form `η` on plane sections
- C. Null segments
- D. The causal and chronological futures of a point
- E. The causal past and future of a timelike branch
- F. Branches with null ends

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 14 (causality relations, p. 402).
-/

/-!
## A. The causal order of `dS₂`
-/

open QuadraticMap PseudoRiemannian PseudoInnerProductSpace Set Filter
open scoped Manifold ContDiff

namespace PseudoRiemannian.JT

public section

attribute [local instance] tangentPseudoInnerProductSpace

/-!
## B. The form `η` on plane sections
-/

lemma η_add (x y : Fin 3 → ℝ) : η (x + y) = η x + 2 * associated η x y + η y := by
  rw [η_apply, η_apply, η_apply, associated_η_apply]
  simp only [Pi.add_apply]
  ring

lemma η_sub (x y : Fin 3 → ℝ) : η (x - y) = η x - 2 * associated η x y + η y := by
  rw [η_apply, η_apply, η_apply, associated_η_apply]
  simp only [Pi.sub_apply]
  ring

/-- The quadratic form on an orthogonal combination: `η (a x + b w) = a² η x + b² η w`. -/
lemma η_smul_add_smul {x w : Fin 3 → ℝ} (h : associated η x w = 0) (a b : ℝ) :
    η (a • x + b • w) = a ^ 2 * η x + b ^ 2 * η w := by
  rw [associated_η_apply] at h
  rw [η_apply, η_apply, η_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (2 * a * b) * h

/-- A vector orthogonal to an orthogonal triple of non-null vectors vanishes. -/
lemma eq_zero_of_associated_η_eq_zero {e₁ e₂ e₃ d : Fin 3 → ℝ} (h12 : associated η e₁ e₂ = 0)
    (h13 : associated η e₁ e₃ = 0) (h23 : associated η e₂ e₃ = 0) (h1 : η e₁ ≠ 0) (h2 : η e₂ ≠ 0)
    (h3 : η e₃ ≠ 0) (hd1 : associated η d e₁ = 0) (hd2 : associated η d e₂ = 0)
    (hd3 : associated η d e₃ = 0) : d = 0 := by
  have h3' : e₃ ≠ 0 := fun h ↦ h3 (by simp [h])
  have hli := QuadraticForm.linearIndependent_of_associated_eq_zero h12 h13 h23 h1 h2 h3'
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hB : ⇑B = ![e₁, e₂, e₃] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  have hzero : associated η d = 0 := B.ext fun i ↦ by
    fin_cases i <;> simp [hB, hd1, hd2, hd3]
  exact associated_η_nondegenerate.1 d fun v ↦ by simp [hzero]

/-- Plane sections through a point: if `x₀ ∈ Y^⊥` with `η x₀ = 1`, and `w ⊥ x₀, Y` with
`η Y, η w ≠ 0`, every `x ⊥ Y` is `⟪x, x₀⟫ x₀ + (⟪x, w⟫ / η w) w`. -/
lemma eq_smul_add_smul_of_associated_η_eq_zero {Y x₀ w x : Fin 3 → ℝ} (hx₀ : η x₀ = 1)
    (hY : η Y ≠ 0) (hw : η w ≠ 0) (hYx₀ : associated η Y x₀ = 0)
    (hYw : associated η Y w = 0) (hx₀w : associated η x₀ w = 0) (hx : associated η Y x = 0) :
    x = associated η x x₀ • x₀ + (associated η x w / η w) • w := by
  have hwx₀ : associated η w x₀ = 0 := by rw [associated_isSymm]; exact hx₀w
  have hx₀Y : associated η x₀ Y = 0 := by rw [associated_isSymm]; exact hYx₀
  have hwY : associated η w Y = 0 := by rw [associated_isSymm]; exact hYw
  have hxY : associated η x Y = 0 := by rw [associated_isSymm]; exact hx
  rw [← sub_eq_zero]
  refine eq_zero_of_associated_η_eq_zero hx₀w hx₀Y hwY (by simp [hx₀]) hw hY ?_ ?_ ?_ <;>
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, associated_eq_self_apply, hx₀, hwx₀, hx₀w, hxY, hx₀Y,
      hwY]
  · ring
  · field_simp
    ring
  · ring

/-- For points of `dS₂`, `η (q - p) = 2 - 2 η (p, q)`. -/
lemma η_sub_dS2 (p q : dS₂) :
    η ((q : Fin 3 → ℝ) - p) = 2 - 2 * associated η (p : Fin 3 → ℝ) q := by
  rw [η_sub, mem_dS2_iff.mp q.2, mem_dS2_iff.mp p.2, associated_isSymm]
  ring

/-- A hyperbola lies on `dS₂` exactly when its axes are orthonormal: `cosh s a + sinh s b`
lies on `dS₂` for every `s` iff `η a = 1`, `η b = -1` and `a ⊥ b`. -/
lemma forall_cosh_smul_add_sinh_smul_mem_dS2_iff {a b : Fin 3 → ℝ} :
    (∀ s, Real.cosh s • a + Real.sinh s • b ∈ dS₂) ↔
      η a = 1 ∧ η b = -1 ∧ associated η a b = 0 := by
  simp only [mem_dS2_iff, η_add, QuadraticMap.map_smul, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h (-1)
    have hs : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.2 one_pos).ne'
    simp only [Real.cosh_zero, Real.sinh_zero, Real.cosh_neg, Real.sinh_neg] at h0 h2
    have ha : η a = 1 := by linear_combination h0
    have hB : Real.cosh 1 * Real.sinh 1 * associated η a b = 0 := by
      linear_combination (h1 - h2) / 4
    have hab : associated η a b = 0 :=
      (mul_eq_zero.1 hB).resolve_left (mul_ne_zero (Real.cosh_pos 1).ne' hs)
    have hb : Real.sinh 1 ^ 2 * (η b + 1) = 0 := by
      rw [ha, hab] at h1
      linear_combination h1 - Real.cosh_sq_sub_sinh_sq 1
    exact ⟨ha, by linear_combination (mul_eq_zero.1 hb).resolve_left (pow_ne_zero 2 hs), hab⟩
  · rintro ⟨ha, hb, hab⟩ s
    rw [ha, hb, hab]
    linear_combination Real.cosh_sq_sub_sinh_sq s

/-- The axes of a hyperbola branch of `dS₂` are orthonormal. -/
lemma branch_spec {a b : Fin 3 → ℝ} {β : ℝ → dS₂}
    (hβ : ∀ s, (β s : Fin 3 → ℝ) = Real.cosh s • a + Real.sinh s • b) :
    η a = 1 ∧ η b = -1 ∧ associated η a b = 0 :=
  forall_cosh_smul_add_sinh_smul_mem_dS2_iff.1 fun s ↦ hβ s ▸ (β s).2

/-- A hyperbola branch `cosh s a + sinh s b`, `η a = 1`, `η b = -1`, `a ⊥ b`, lies on `dS₂`. -/
lemma cosh_smul_add_sinh_smul_mem_dS2 {a b : Fin 3 → ℝ} (ha : η a = 1) (hb : η b = -1)
    (hab : associated η a b = 0) (s : ℝ) : Real.cosh s • a + Real.sinh s • b ∈ dS₂ :=
  forall_cosh_smul_add_sinh_smul_mem_dS2_iff.2 ⟨ha, hb, hab⟩ s

/-- The pairing of two points of a branch: `η (β s, β s') = cosh (s - s')`. -/
lemma associated_η_branch {a b : Fin 3 → ℝ} (ha : η a = 1) (hb : η b = -1)
    (hab : associated η a b = 0) (s s' : ℝ) :
    associated η (Real.cosh s • a + Real.sinh s • b) (Real.cosh s' • a + Real.sinh s' • b) =
      Real.cosh (s - s') := by
  have hba : associated η b a = 0 := by rw [associated_isSymm]; exact hab
  rw [Real.cosh_sub]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    associated_eq_self_apply, ha, hb, hab, hba]
  ring

/-!
## C. Null segments
-/

/-- A future null line `x + s v`, `v ⊥ x`, runs in `dS₂` from `x` to `x + v`. -/
lemma causalLE_add_of_null (x : dS₂) {v : Fin 3 → ℝ} (hxv : associated η (x : Fin 3 → ℝ) v = 0)
    (hv : η v = 0) (hfut : letI := negη; IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) v)
    (hmem : (x : Fin 3 → ℝ) + v ∈ dS₂) :
    letI := negMetric (𝓡 2) dS₂
    ambientTime.coneStructure.CausalLE x ⟨_, hmem⟩ := by
  have hS (s : ℝ) : (x : Fin 3 → ℝ) + s • v ∈ dS₂ :=
    pseudosphere.add_smul_mem x.2 ((inner_eq_associated_η _ _).trans hxv)
      ((inner_eq_associated_η _ _).trans ((associated_eq_self_apply _ _ _).trans hv)) s
  have hγ : ContMDiff 𝓘(ℝ) (𝓡 2) 1 (codRestrict (fun s : ℝ ↦ (x : Fin 3 → ℝ) + s • v) _ hS) :=
    ContMDiff.codRestrict_pseudosphere
      (by fun_prop : ContDiff ℝ 1 fun s : ℝ ↦ (x : Fin 3 → ℝ) + s • v).contMDiff hS
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ ↦ (x : Fin 3 → ℝ) + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add (x : Fin 3 → ℝ)
  have hc := causalPrec_ambientTime_of_hasDerivAt zero_lt_one hγ (fun s _ ↦ hd s) fun _ _ ↦ hfut
  have h0 : codRestrict (fun s : ℝ ↦ (x : Fin 3 → ℝ) + s • v) _ hS 0 = x :=
    Subtype.ext (by simp)
  have h1 : codRestrict (fun s : ℝ ↦ (x : Fin 3 → ℝ) + s • v) _ hS 1 = ⟨_, hmem⟩ :=
    Subtype.ext (by simp)
  have h := (letI := negMetric (𝓡 2) dS₂; hc.causalLE)
  rw [h0, h1] at h
  exact h

/-- Every point of `dS₂` has a future null direction `n ⊥ x`: `n = τ + τ × x`,
`τ = e₀ + X⁰ x`. -/
lemma exists_isFutureCausal_null (x : dS₂) :
    ∃ n : Fin 3 → ℝ, associated η (x : Fin 3 → ℝ) n = 0 ∧ η n = 0 ∧
      (letI := negη; IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) n) := by
  have hx := mem_dS2_iff.mp x.2
  set τ : Fin 3 → ℝ := Pi.single 0 1 + (x : Fin 3 → ℝ) 0 • (x : Fin 3 → ℝ) with hτ
  have hxτ : associated η (x : Fin 3 → ℝ) τ = 0 := by
    rw [hτ, map_add, map_smul, associated_isSymm, associated_η_single_left, smul_eq_mul,
      associated_eq_self_apply, hx]
    ring
  have hτx : associated η τ (x : Fin 3 → ℝ) = 0 := by rw [associated_isSymm]; exact hxτ
  have hτη : η τ = -1 - (x : Fin 3 → ℝ) 0 ^ 2 := η_single_add_smul x
  have hστ : associated η (killingGen τ x) τ = 0 := associated_η_killingGen_left τ x
  have hσx : associated η (killingGen τ x) (x : Fin 3 → ℝ) = 0 :=
    associated_η_killingGen_right τ x
  have hσ : η (killingGen τ x) = -η τ := by
    rw [η_killingGen_of_associated_eq_zero hτx, hx, mul_one]
  have hτσ : associated η τ (killingGen τ x) = 0 := by rw [associated_isSymm]; exact hστ
  have hn : η (τ + killingGen τ x) = 0 := by
    rw [η_add, hσ, hτσ]
    ring
  have hτ0 : 0 < τ 0 := by
    simp only [hτ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
    nlinarith [mul_self_nonneg ((x : Fin 3 → ℝ) 0)]
  have hτfut : letI := negη; IsFutureTimelike (Pi.single 0 1 : Fin 3 → ℝ) τ :=
    isFutureTimelike_single_iff.2 ⟨by rw [hτη]; nlinarith [sq_nonneg ((x : Fin 3 → ℝ) 0)], hτ0⟩
  have hpair : associated η (τ + killingGen τ x) τ = η τ := by
    rw [LinearMap.map_add₂, hστ, add_zero, associated_eq_self_apply]
  have hcaus : letI := negη; IsCausal (τ + killingGen τ x) := by
    refine ⟨le_of_eq (by rw [pseudoInner_negη_self, hn, neg_zero]), fun h ↦ ?_⟩
    rw [h, map_zero, LinearMap.zero_apply, hτη] at hpair
    nlinarith [sq_nonneg ((x : Fin 3 → ℝ) 0)]
  refine ⟨τ + killingGen τ x, ?_, hn, ?_⟩
  · rw [map_add, hxτ, associated_isSymm, hσx, add_zero]
  · exact (letI := negη;
      (isFutureCausal_congr coindex_negη isTimelike_single hτfut).2
        ⟨hcaus, by rw [pseudoInner_negη, hpair, hτη]; nlinarith [sq_nonneg ((x : Fin 3 → ℝ) 0)]⟩)

/-- A causal vector of `(ℝ³, -η)` with `η (w, n) < 0` for a future causal `n` is future
causal. -/
lemma isFutureCausal_of_associated_η_neg {n w : Fin 3 → ℝ}
    (hn : letI := negη; IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) n)
    (hw : letI := negη; IsCausal w) (h : associated η w n < 0) :
    letI := negη
    IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) w := by
  let _ := negη
  rcases hw.isFutureCausal_or_neg coindex_negη isTimelike_single with h' | h'
  · exact h'
  · have hle := h'.inner_nonneg coindex_negη isTimelike_single hn
    rw [pseudoInner_neg_left, pseudoInner_negη] at hle
    exact absurd h (by linarith)

/-- A future timelike displacement is reached by two null segments `p → r → q`. -/
lemma causalLE_ambientTime_of_isFutureTimelike {p q : dS₂}
    (h : letI := negη; IsFutureTimelike (Pi.single 0 1 : Fin 3 → ℝ) ((q : Fin 3 → ℝ) - p)) :
    letI := negMetric (𝓡 2) dS₂
    ambientTime.coneStructure.CausalLE p q := by
  obtain ⟨n, hpn, hn, hnfut⟩ := exists_isFutureCausal_null p
  have hpq := η_sub_dS2 p q
  have hlt : η ((q : Fin 3 → ℝ) - p) < 0 := (isFutureTimelike_single_iff.1 h).1
  have hqn : associated η ((q : Fin 3 → ℝ) - p) n = associated η n q := by
    rw [LinearMap.map_sub₂, hpn, sub_zero, associated_isSymm]
  have hnq : associated η n (q : Fin 3 → ℝ) < 0 := by
    have h' := (letI := negη;
      h.isFutureCausal.inner_pos_of_isTimelike coindex_negη isTimelike_single h.1 hnfut)
    rw [pseudoInner_negη, hqn] at h'
    linarith
  set s := (1 - associated η (p : Fin 3 → ℝ) q) / associated η n (q : Fin 3 → ℝ)
  have hs : 0 < s := div_pos_of_neg_of_neg (by linarith) hnq
  have hpn' : associated η (p : Fin 3 → ℝ) (s • n) = 0 := by rw [map_smul, hpn, smul_zero]
  have hsn : η (s • n) = 0 := by rw [QuadraticMap.map_smul, hn, smul_zero]
  have hrmem : (p : Fin 3 → ℝ) + s • n ∈ dS₂ :=
    pseudosphere.add_smul_mem p.2 ((inner_eq_associated_η _ _).trans hpn)
      ((inner_eq_associated_η _ _).trans ((associated_eq_self_apply _ _ _).trans hn)) s
  have h1 := causalLE_add_of_null p hpn' hsn (letI := negη; hnfut.smul hs) hrmem
  have hrq : associated η ((p : Fin 3 → ℝ) + s • n) q = 1 := by
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    simp only [s, div_mul_cancel₀ _ hnq.ne]
    ring
  have hrv : associated η ((p : Fin 3 → ℝ) + s • n) ((q : Fin 3 → ℝ) - (p + s • n)) = 0 := by
    rw [map_sub, hrq, associated_eq_self_apply, mem_dS2_iff.mp hrmem, sub_self]
  have hv : η ((q : Fin 3 → ℝ) - (p + s • n)) = 0 := by
    rw [η_sub, associated_isSymm, hrq, mem_dS2_iff.mp q.2, mem_dS2_iff.mp hrmem]
    ring
  have hqr : associated η ((q : Fin 3 → ℝ) - (p + s • n)) n = associated η n q := by
    rw [LinearMap.map_sub₂, LinearMap.map_add₂, LinearMap.map_smul₂, hpn, associated_eq_self_apply,
      hn, smul_zero, add_zero, sub_zero, associated_isSymm]
  have hne : (q : Fin 3 → ℝ) - (p + s • n) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, LinearMap.zero_apply] at hqr
    exact hnq.ne hqr.symm
  have hvfut : letI := negη
      IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) ((q : Fin 3 → ℝ) - (p + s • n)) :=
    isFutureCausal_of_associated_η_neg hnfut
      ⟨le_of_eq (by rw [pseudoInner_negη_self, hv, neg_zero]), hne⟩
      (by rw [hqr]; exact hnq)
  have hqmem : ((p : Fin 3 → ℝ) + s • n) + ((q : Fin 3 → ℝ) - (p + s • n)) ∈ dS₂ := by
    rw [add_sub_cancel]
    exact q.2
  have h2 := causalLE_add_of_null ⟨_, hrmem⟩ hrv hv hvfut hqmem
  have hq : (⟨_, hqmem⟩ : dS₂) = q := Subtype.ext (add_sub_cancel _ _)
  rw [hq] at h2
  exact (letI := negMetric (𝓡 2) dS₂; h1.trans h2)

/-- A future null displacement is a null segment `p + s (q - p)`. -/
lemma causalLE_ambientTime_of_null {p q : dS₂}
    (h : letI := negη; IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) ((q : Fin 3 → ℝ) - p))
    (hnull : η ((q : Fin 3 → ℝ) - p) = 0) :
    letI := negMetric (𝓡 2) dS₂
    ambientTime.coneStructure.CausalLE p q := by
  have hpq1 : associated η (p : Fin 3 → ℝ) q = 1 := by linarith [η_sub_dS2 p q]
  have hpv : associated η (p : Fin 3 → ℝ) ((q : Fin 3 → ℝ) - p) = 0 := by
    rw [map_sub, hpq1, associated_eq_self_apply, mem_dS2_iff.mp p.2, sub_self]
  have hqmem : (p : Fin 3 → ℝ) + ((q : Fin 3 → ℝ) - p) ∈ dS₂ := by
    rw [add_sub_cancel]
    exact q.2
  have h' := causalLE_add_of_null p hpv hnull h hqmem
  have hq : (⟨_, hqmem⟩ : dS₂) = q := Subtype.ext (add_sub_cancel _ _)
  rw [hq] at h'
  exact h'

/-!
## D. The causal and chronological futures of a point
-/

/-- The causal future of a point of `dS₂`, ambient form: `p ≤ q` iff `q = p` or `q - p` is
future causal in `(ℝ³, -η)`. -/
lemma causalLE_ambientTime_iff_isFutureCausal {p q : dS₂} :
    (letI := negMetric (𝓡 2) dS₂; ambientTime.coneStructure.CausalLE p q) ↔
      q = p ∨ (letI := negη; IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) ((q : Fin 3 → ℝ) - p)) := by
  constructor
  · exact eq_or_isFutureCausal_sub_of_causalLE
  rintro (rfl | h)
  · exact (letI := negMetric (𝓡 2) dS₂; Manifold.ConeStructure.causalLE_refl _ _)
  rcases (isFutureCausal_single_iff.1 h).1.lt_or_eq with hlt | hnull
  · exact causalLE_ambientTime_of_isFutureTimelike
      (isFutureTimelike_single_iff.2 ⟨hlt, (isFutureCausal_single_iff.1 h).2⟩)
  · exact causalLE_ambientTime_of_null h hnull

/-- The causal future of a point of `dS₂`: `p ≤ q` iff `q = p`, or
`η (p, q) ≥ 1` and `X⁰` increases from `p` to `q`. -/
lemma causalLE_ambientTime_iff {p q : dS₂} :
    (letI := negMetric (𝓡 2) dS₂; ambientTime.coneStructure.CausalLE p q) ↔
      q = p ∨ (1 ≤ associated η (p : Fin 3 → ℝ) q ∧ (p : Fin 3 → ℝ) 0 < (q : Fin 3 → ℝ) 0) := by
  rw [causalLE_ambientTime_iff_isFutureCausal, isFutureCausal_single_iff, η_sub_dS2,
    Pi.sub_apply, sub_pos]
  refine or_congr_right ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- The timelike geodesic of `dS₂` reaches a future timelike displacement: for `q - p` future
timelike, `cosh s p + sinh s w` runs from `p` to `q` with velocity in the timecone of `q - p`. -/
lemma chronoLT_ambientTime_of_isFutureTimelike {p q : dS₂}
    (h : letI := negη; IsFutureTimelike (Pi.single 0 1 : Fin 3 → ℝ) ((q : Fin 3 → ℝ) - p)) :
    letI := negMetric (𝓡 2) dS₂
    ambientTime.coneStructure.ChronoLT p q := by
  have hp := mem_dS2_iff.mp p.2
  have hq := mem_dS2_iff.mp q.2
  have hpq := η_sub_dS2 p q
  have hlt := (isFutureTimelike_single_iff.1 h).1
  set c := associated η (p : Fin 3 → ℝ) q with hcdef
  have hc : 1 < c := by linarith
  set k := √(c ^ 2 - 1) with hkdef
  have hk2 : k ^ 2 = c ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hk : 0 < k := Real.sqrt_pos.2 (by nlinarith)
  have hck : c - 1 < k := by nlinarith
  set w := k⁻¹ • ((q : Fin 3 → ℝ) - c • p) with hwdef
  have hpw : associated η (p : Fin 3 → ℝ) w = 0 := by
    rw [hwdef, map_smul, map_sub, map_smul, associated_eq_self_apply, hp, ← hcdef, smul_eq_mul,
      smul_eq_mul]
    ring
  have hkw : k • w = (q : Fin 3 → ℝ) - c • p := by
    rw [hwdef, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  have hqcp : η ((q : Fin 3 → ℝ) - c • p) = 1 - c ^ 2 := by
    rw [η_sub, QuadraticMap.map_smul, map_smul, hq, hp, associated_isSymm, ← hcdef, smul_eq_mul,
      smul_eq_mul]
    ring
  have hkw2 := congrArg η hkw
  rw [QuadraticMap.map_smul, smul_eq_mul, hqcp] at hkw2
  have hw : η w = -1 :=
    mul_left_cancel₀ (mul_ne_zero hk.ne' hk.ne') (by rw [hkw2]; linear_combination hk2)
  have hww : pseudoInner ℝ w w = -1 := by rw [inner_eq_associated_η, associated_eq_self_apply, hw]
  have hxw : pseudoInner ℝ (p : Fin 3 → ℝ) w = 0 := by rw [inner_eq_associated_η, hpw]
  have hS := pseudosphere.cosh_smul_add_sinh_smul_mem p.2 hxw hww
  have hγ : ContMDiff 𝓘(ℝ) (𝓡 2) 1 (codRestrict (fun s : ℝ ↦
      Real.cosh s • (p : Fin 3 → ℝ) + Real.sinh s • w) _ hS) :=
    ContMDiff.codRestrict_pseudosphere (by fun_prop : ContDiff ℝ 1 fun s : ℝ ↦
      Real.cosh s • (p : Fin 3 → ℝ) + Real.sinh s • w).contMDiff hS
  have hd (s : ℝ) : HasDerivAt (fun s ↦ Real.cosh s • (p : Fin 3 → ℝ) + Real.sinh s • w)
      (Real.sinh s • (p : Fin 3 → ℝ) + Real.cosh s • w) s :=
    ((Real.hasDerivAt_cosh s).smul_const _).add ((Real.hasDerivAt_sinh s).smul_const _)
  have hqp : (q : Fin 3 → ℝ) - p = (c - 1) • (p : Fin 3 → ℝ) + k • w := by
    rw [hkw, sub_smul, one_smul]
    abel
  have hcosh : Real.cosh (Real.arsinh k) = c := by
    rw [Real.cosh_arsinh, hk2, add_sub_cancel, Real.sqrt_sq (by linarith)]
  have hwp : associated η w p = 0 := by rw [associated_isSymm]; exact hpw
  have hpair (s : ℝ) : associated η (Real.sinh s • (p : Fin 3 → ℝ) + Real.cosh s • w)
      ((q : Fin 3 → ℝ) - p) = (c - 1) * Real.sinh s - k * Real.cosh s := by
    rw [hqp]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      associated_eq_self_apply, hp, hw, hpw, hwp]
    ring
  have hu (s : ℝ) : letI := negη
      IsFutureTimelike (Pi.single 0 1 : Fin 3 → ℝ)
        (Real.sinh s • (p : Fin 3 → ℝ) + Real.cosh s • w) := by
    let _ := negη
    refine (isFutureTimelike_congr coindex_negη isTimelike_single.isCausal h).2 ⟨?_, ?_⟩
    · rw [IsTimelike, pseudoInner_negη_self, η_smul_add_smul hpw, hp, hw]
      nlinarith [Real.cosh_sq_sub_sinh_sq s]
    · rw [pseudoInner_negη, hpair]
      nlinarith [Real.sinh_lt_cosh s, Real.cosh_pos s]
  have hcurve := chronoLT_ambientTime_of_hasDerivAt (Real.arsinh_pos_iff.2 hk) hγ
    (fun s _ ↦ hd s) (fun s _ ↦ hu s)
  have h0 : codRestrict (fun s : ℝ ↦ Real.cosh s • (p : Fin 3 → ℝ) + Real.sinh s • w) _ hS 0 =
      p := Subtype.ext (by simp)
  have hσ : codRestrict (fun s : ℝ ↦ Real.cosh s • (p : Fin 3 → ℝ) + Real.sinh s • w) _ hS
      (Real.arsinh k) = q :=
    Subtype.ext (by rw [val_codRestrict_apply, hcosh, Real.sinh_arsinh, hkw, add_sub_cancel])
  have hrel := hcurve
  rw [h0, hσ] at hrel
  exact hrel

/-- The chronological future of a point of `dS₂`, ambient form: `p ≪ q` iff `q - p` is future
timelike in `(ℝ³, -η)`. -/
lemma chronoLT_ambientTime_iff_isFutureTimelike {p q : dS₂} :
    (letI := negMetric (𝓡 2) dS₂; ambientTime.coneStructure.ChronoLT p q) ↔
      (letI := negη; IsFutureTimelike (Pi.single 0 1 : Fin 3 → ℝ) ((q : Fin 3 → ℝ) - p)) := by
  exact ⟨isFutureTimelike_sub_of_chronoLT, chronoLT_ambientTime_of_isFutureTimelike⟩

/-- The chronological future of a point of `dS₂`: `p ≪ q` iff `η (p, q) > 1` and `X⁰`
increases from `p` to `q`. -/
lemma chronoLT_ambientTime_iff {p q : dS₂} :
    (letI := negMetric (𝓡 2) dS₂; ambientTime.coneStructure.ChronoLT p q) ↔
      1 < associated η (p : Fin 3 → ℝ) q ∧ (p : Fin 3 → ℝ) 0 < (q : Fin 3 → ℝ) 0 := by
  rw [chronoLT_ambientTime_iff_isFutureTimelike, isFutureTimelike_single_iff, η_sub_dS2,
    Pi.sub_apply, sub_pos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- Two points of `dS₂` at equal time `X⁰` with `η (p, q) ≥ 1` are equal. -/
lemma eq_of_one_le_associated_η {p q : dS₂} (h : 1 ≤ associated η (p : Fin 3 → ℝ) q)
    (h0 : (p : Fin 3 → ℝ) 0 = (q : Fin 3 → ℝ) 0) : p = q := by
  have hpq := η_sub_dS2 p q
  have hη : η ((q : Fin 3 → ℝ) - p) ≤ 0 := by linarith
  rw [η_apply] at hη
  simp only [Pi.sub_apply, h0, sub_self] at hη
  have h1 : (q : Fin 3 → ℝ) 1 = (p : Fin 3 → ℝ) 1 := by nlinarith
  have h2 : (q : Fin 3 → ℝ) 2 = (p : Fin 3 → ℝ) 2 := by nlinarith
  refine Subtype.ext (funext fun i ↦ ?_)
  fin_cases i
  · exact h0
  · exact h1.symm
  · exact h2.symm

/-- Two points of `dS₂` are causally related exactly when their embedding product is at least
one. No `p ≠ q` is assumed; at `p = q` both sides hold. -/
lemma causalLE_or_causalLE_iff {p q : dS₂} :
    (letI := negMetric (𝓡 2) dS₂;
      ambientTime.coneStructure.CausalLE p q ∨ ambientTime.coneStructure.CausalLE q p) ↔
      1 ≤ associated η (p : Fin 3 → ℝ) q := by
  have hsym : associated η (q : Fin 3 → ℝ) p = associated η (p : Fin 3 → ℝ) q := by
    rw [associated_isSymm]
  have hpp : associated η (p : Fin 3 → ℝ) p = 1 := by
    rw [associated_eq_self_apply, mem_dS2_iff.mp p.2]
  rw [causalLE_ambientTime_iff, causalLE_ambientTime_iff, hsym]
  constructor
  · rintro ((rfl | h) | (rfl | h))
    · exact hpp.ge
    · exact h.1
    · exact hpp.ge
    · exact h.1
  · intro h
    rcases lt_trichotomy ((p : Fin 3 → ℝ) 0) ((q : Fin 3 → ℝ) 0) with h0 | h0 | h0
    · exact .inl (.inr ⟨h, h0⟩)
    · exact .inl (.inl (eq_of_one_le_associated_η h h0).symm)
    · exact .inr (.inr ⟨h, h0⟩)

/-- Two points of `dS₂` are chronologically related exactly when their embedding product
exceeds one. -/
lemma chronoLT_or_chronoLT_iff {p q : dS₂} :
    (letI := negMetric (𝓡 2) dS₂;
      ambientTime.coneStructure.ChronoLT p q ∨ ambientTime.coneStructure.ChronoLT q p) ↔
      1 < associated η (p : Fin 3 → ℝ) q := by
  have hsym : associated η (q : Fin 3 → ℝ) p = associated η (p : Fin 3 → ℝ) q := by
    rw [associated_isSymm]
  rw [chronoLT_ambientTime_iff, chronoLT_ambientTime_iff, hsym]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro h
    rcases lt_trichotomy ((p : Fin 3 → ℝ) 0) ((q : Fin 3 → ℝ) 0) with h0 | h0 | h0
    · exact .inl ⟨h, h0⟩
    · have hpq := eq_of_one_le_associated_η h.le h0
      rw [hpq, associated_eq_self_apply, mem_dS2_iff.mp q.2] at h
      exact absurd h (lt_irrefl 1)
    · exact .inr ⟨h, h0⟩

/-!
## E. The causal past and future of a timelike branch
-/

lemma tendsto_mul_exp_add_mul_exp_neg {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Tendsto (fun s ↦ c * Real.exp s + d * Real.exp (-s)) atTop atTop :=
  (Real.tendsto_exp_atTop.const_mul_atTop hc).atTop_add
    (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul d)

/-- The future null end `a + b` of a branch with `b⁰ > 0` is future causal. -/
lemma isFutureCausal_add_of_branch {a b : Fin 3 → ℝ} (ha : η a = 1) (hb : η b = -1)
    (hab : associated η a b = 0) (hb0 : 0 < b 0) :
    letI := negη
    IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) (a + b) := by
  let _ := negη
  have hbfut : IsFutureTimelike (Pi.single 0 1 : Fin 3 → ℝ) b :=
    isFutureTimelike_single_iff.2 ⟨by rw [hb]; norm_num, hb0⟩
  have hℓb : associated η (a + b) b = -1 := by
    rw [LinearMap.map_add₂, hab, associated_eq_self_apply, hb, zero_add]
  refine (isFutureCausal_congr coindex_negη isTimelike_single hbfut).2 ⟨⟨?_, fun h ↦ ?_⟩, ?_⟩
  · rw [pseudoInner_negη_self, η_add, ha, hb, hab]
    norm_num
  · rw [h, map_zero, LinearMap.zero_apply] at hℓb
    norm_num at hℓb
  · rw [pseudoInner_negη, hℓb]
    norm_num

/-- The causal past of a timelike branch: for a branch `β(s) = cosh s a + sinh s b` of `dS₂` with
`b⁰ > 0`, of future null end `ℓ = a + b`, a point `X` lies in the causal past of `β` iff
`η (X, ℓ) > 0`. Along `β`, `η (β s, ℓ) = e^{-s}`, and `η (X, β s) → ∞`. The conditions
`η a = 1`, `η b = -1`, `a ⊥ b` are not assumed: they follow from `β` taking values in `dS₂`
(`branch_spec`). -/
lemma exists_causalLE_branch_iff {a b : Fin 3 → ℝ} (hb0 : 0 < b 0) {β : ℝ → dS₂}
    (hβ : ∀ s, (β s : Fin 3 → ℝ) = Real.cosh s • a + Real.sinh s • b) (X : dS₂) :
    (letI := negMetric (𝓡 2) dS₂; ∃ s, ambientTime.coneStructure.CausalLE X (β s)) ↔
      0 < associated η (X : Fin 3 → ℝ) (a + b) := by
  obtain ⟨ha, hb, hab⟩ := branch_spec hβ
  have hba : associated η b a = 0 := by rw [associated_isSymm]; exact hab
  have hβℓ (s : ℝ) : associated η (β s : Fin 3 → ℝ) (a + b) = Real.exp (-s) := by
    rw [hβ, ← Real.cosh_sub_sinh]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      associated_eq_self_apply, ha, hb, hab, hba]
    ring
  have hℓ := isFutureCausal_add_of_branch ha hb hab hb0
  have hℓ0 : 0 < a 0 + b 0 := (isFutureCausal_single_iff.1 hℓ).2
  constructor
  · rintro ⟨s, hs⟩
    rcases causalLE_ambientTime_iff_isFutureCausal.mp hs with h | h
    · rw [← h, hβℓ]
      exact Real.exp_pos _
    · have hle := (letI := negη; h.inner_nonneg coindex_negη isTimelike_single hℓ)
      rw [pseudoInner_negη, LinearMap.map_sub₂, hβℓ] at hle
      linarith [Real.exp_pos (-s)]
  · intro hL
    have hη (s : ℝ) : associated η (X : Fin 3 → ℝ) (β s) =
        associated η (X : Fin 3 → ℝ) (a + b) / 2 * Real.exp s +
          associated η (X : Fin 3 → ℝ) (a - b) / 2 * Real.exp (-s) := by
      rw [hβ, map_add, map_add, map_sub, map_smul, map_smul, Real.cosh_eq, Real.sinh_eq]
      simp only [smul_eq_mul]
      ring
    have ht (s : ℝ) : (β s : Fin 3 → ℝ) 0 =
        (a 0 + b 0) / 2 * Real.exp s + (a 0 - b 0) / 2 * Real.exp (-s) := by
      rw [hβ, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Real.cosh_eq,
        Real.sinh_eq]
      ring
    have h1 : Tendsto (fun s ↦ associated η (X : Fin 3 → ℝ) (β s)) atTop atTop := by
      simp only [hη]
      exact tendsto_mul_exp_add_mul_exp_neg (by positivity) _
    have h2 : Tendsto (fun s ↦ (β s : Fin 3 → ℝ) 0) atTop atTop := by
      simp only [ht]
      exact tendsto_mul_exp_add_mul_exp_neg (by positivity) _
    obtain ⟨s, hs1, hs2⟩ :=
      ((h1.eventually_ge_atTop 1).and (h2.eventually_gt_atTop ((X : Fin 3 → ℝ) 0))).exists
    exact ⟨s, causalLE_ambientTime_iff.mpr (.inr ⟨hs1, hs2⟩)⟩

/-- The causal future of a timelike branch: for `β(s) = cosh s a + sinh s b` as in
`exists_causalLE_branch_iff`, with past null end `a - b`, `X ∈ J⁺(β)` iff `η (X, a - b) > 0`. -/
lemma exists_causalLE_branch_iff' {a b : Fin 3 → ℝ} (hb0 : 0 < b 0) {β : ℝ → dS₂}
    (hβ : ∀ s, (β s : Fin 3 → ℝ) = Real.cosh s • a + Real.sinh s • b) (X : dS₂) :
    (letI := negMetric (𝓡 2) dS₂; ∃ s, ambientTime.coneStructure.CausalLE (β s) X) ↔
      0 < associated η (X : Fin 3 → ℝ) (a - b) := by
  obtain ⟨ha, hb, hab⟩ := branch_spec hβ
  have hba : associated η b a = 0 := by rw [associated_isSymm]; exact hab
  have hβℓ (s : ℝ) : associated η (β s : Fin 3 → ℝ) (b - a) = -Real.exp s := by
    rw [hβ, ← Real.cosh_add_sinh]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, associated_eq_self_apply, ha, hb, hab, hba]
    ring
  have hβℓ' (s : ℝ) : associated η (β s : Fin 3 → ℝ) (a - b) = Real.exp s := by
    rw [← neg_sub, map_neg, hβℓ, neg_neg]
  have hbfut : letI := negη; IsFutureTimelike (Pi.single 0 1 : Fin 3 → ℝ) b :=
    isFutureTimelike_single_iff.2 ⟨by rw [hb]; norm_num, hb0⟩
  have hℓb : associated η (b - a) b = -1 := by
    rw [LinearMap.map_sub₂, associated_eq_self_apply, hb, hab, sub_zero]
  have hℓ : letI := negη; IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) (b - a) := by
    let _ := negη
    refine (isFutureCausal_congr coindex_negη isTimelike_single hbfut).2 ⟨⟨?_, fun h ↦ ?_⟩, ?_⟩
    · rw [pseudoInner_negη_self, η_sub, ha, hb, hba]
      norm_num
    · rw [h, map_zero, LinearMap.zero_apply] at hℓb
      norm_num at hℓb
    · rw [pseudoInner_negη, hℓb]
      norm_num
  have hℓ0 : 0 < b 0 - a 0 := (isFutureCausal_single_iff.1 hℓ).2
  constructor
  · rintro ⟨s, hs⟩
    rcases causalLE_ambientTime_iff_isFutureCausal.mp hs with h | h
    · rw [h, hβℓ']
      exact Real.exp_pos _
    · have hle := (letI := negη; h.inner_nonneg coindex_negη isTimelike_single hℓ)
      rw [pseudoInner_negη, LinearMap.map_sub₂, hβℓ] at hle
      rw [← neg_sub b a, map_neg]
      linarith [Real.exp_pos s]
  · intro hK
    have hη (r : ℝ) : associated η (β (-r) : Fin 3 → ℝ) X =
        associated η (X : Fin 3 → ℝ) (a - b) / 2 * Real.exp r +
          associated η (X : Fin 3 → ℝ) (a + b) / 2 * Real.exp (-r) := by
      rw [associated_isSymm, hβ, map_add, map_add, map_sub, map_smul, map_smul, Real.cosh_eq,
        Real.sinh_eq, neg_neg]
      simp only [smul_eq_mul]
      ring
    have ht (r : ℝ) : -(β (-r) : Fin 3 → ℝ) 0 =
        (b 0 - a 0) / 2 * Real.exp r + (-(a 0 + b 0)) / 2 * Real.exp (-r) := by
      rw [hβ, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Real.cosh_eq,
        Real.sinh_eq, neg_neg]
      ring
    have h1 : Tendsto (fun r ↦ associated η (β (-r) : Fin 3 → ℝ) X) atTop atTop := by
      simp only [hη]
      exact tendsto_mul_exp_add_mul_exp_neg (by positivity) _
    have h2 : Tendsto (fun r ↦ -(β (-r) : Fin 3 → ℝ) 0) atTop atTop := by
      simp only [ht]
      exact tendsto_mul_exp_add_mul_exp_neg (by positivity) _
    obtain ⟨r, hr1, hr2⟩ :=
      ((h1.eventually_ge_atTop 1).and (h2.eventually_gt_atTop (-(X : Fin 3 → ℝ) 0))).exists
    exact ⟨-r, causalLE_ambientTime_iff.mpr (.inr ⟨hr1, by linarith⟩)⟩

/-- Antipodal branches are causally disconnected:
a point of a timelike branch `β` and a point of its antipode `-β` are not causally related, since
`η (β s, -β s') = -cosh (s - s') ≤ -1`. In particular the two branches of the zero set of a vacuum
dilaton have no causal contact. The conditions `η a = 1`, `η b = -1`, `a ⊥ b` are not assumed:
they follow from `β` taking values in `dS₂`. -/
lemma not_causalLE_antipodal_branch {a b : Fin 3 → ℝ} {β β' : ℝ → dS₂}
    (hβ : ∀ s, (β s : Fin 3 → ℝ) = Real.cosh s • a + Real.sinh s • b)
    (hβ' : ∀ s, (β' s : Fin 3 → ℝ) = -(Real.cosh s • a + Real.sinh s • b)) (s s' : ℝ) :
    letI := negMetric (𝓡 2) dS₂
    ¬ ambientTime.coneStructure.CausalLE (β s) (β' s') ∧
      ¬ ambientTime.coneStructure.CausalLE (β' s') (β s) := by
  obtain ⟨ha, hb, hab⟩ := branch_spec hβ
  have e : associated η (β s : Fin 3 → ℝ) (β' s') = -Real.cosh (s - s') := by
    rw [hβ, hβ', map_neg, associated_η_branch ha hb hab]
  have hle : associated η (β s : Fin 3 → ℝ) (β' s') < 1 := by
    rw [e]
    linarith [Real.one_le_cosh (s - s')]
  have e' : associated η (β' s' : Fin 3 → ℝ) (β s) = associated η (β s : Fin 3 → ℝ) (β' s') := by
    rw [associated_isSymm]
  refine ⟨fun h ↦ hle.not_ge ?_, fun h ↦ hle.not_ge ?_⟩
  · exact causalLE_or_causalLE_iff.1 (.inl h)
  · rw [← e']
    exact causalLE_or_causalLE_iff.1 (.inl h)

/-- A point of a plane section lies on one of its two branches: for `a, b ⊥ Y` with `η a = 1`,
`η b = -1`, `a ⊥ b`, every `X ∈ dS₂ ∩ Y^⊥` is `cosh s a + sinh s b` or its antipode. -/
lemma eq_branch_or_eq_neg_branch {Y a b : Fin 3 → ℝ} (hY : η Y ≠ 0) (ha : η a = 1)
    (hb : η b = -1) (hab : associated η a b = 0) (hYa : associated η Y a = 0)
    (hYb : associated η Y b = 0) {X : dS₂} (hX : associated η Y X = 0) :
    (∃ s, (X : Fin 3 → ℝ) = Real.cosh s • a + Real.sinh s • b) ∨
      ∃ s, (X : Fin 3 → ℝ) = -(Real.cosh s • a + Real.sinh s • b) := by
  have hdec := eq_smul_add_smul_of_associated_η_eq_zero ha hY (by rw [hb]; norm_num) hYa hYb hab
    hX
  set c := associated η (X : Fin 3 → ℝ) a
  set d := associated η (X : Fin 3 → ℝ) b / η b
  have h1 := mem_dS2_iff.mp X.2
  rw [hdec, η_smul_add_smul hab, ha, hb] at h1
  have hcd : c ^ 2 = 1 + d ^ 2 := by linarith
  have hc0 : c ≠ 0 := by
    rintro h
    nlinarith [sq_nonneg d]
  rcases lt_or_gt_of_ne hc0 with hc | hc
  · refine .inr ⟨Real.arsinh (-d), ?_⟩
    rw [Real.cosh_arsinh, Real.sinh_arsinh, hdec, neg_sq, ← hcd, Real.sqrt_sq_eq_abs,
      abs_of_neg hc]
    module
  · refine .inl ⟨Real.arsinh d, ?_⟩
    rw [Real.cosh_arsinh, Real.sinh_arsinh, hdec, ← hcd, Real.sqrt_sq hc.le]

/-!
## F. Branches with null ends
-/

end

@[expose] public section

/-- The timelike branch of `dS₂` with future null end `n(w)` and past null end `n(w')`
(`w ≠ w'`): `cosh s a + sinh s b` with `a + b = n(w)` and `a - b = μ n(w')`,
`μ = -4 / (w - w')²` (`nullCharge`). For the roots `w = v₊`, `w' = v₋` of `P` it is the branch of
the zero set of `η (Y, ·)` that ends on `I⁺` at `(1/v₊, v₊)`: the south boundary
(`mem_southBoundary_iff`). -/
noncomputable def nullBranch (w w' s : ℝ) : Fin 3 → ℝ :=
  (Real.cosh s / 2) • (nullCharge w + (-4 / (w - w') ^ 2) • nullCharge w') +
    (Real.sinh s / 2) • (nullCharge w - (-4 / (w - w') ^ 2) • nullCharge w')

end

public section

attribute [local instance] tangentPseudoInnerProductSpace

/-- The branch `nullBranch w w'` is `cosh s a + sinh s b` with `a + b = n(w)`, `η a = 1`,
`η b = -1`, `a ⊥ b` and `b⁰ > 0`. -/
lemma nullBranch_spec {w w' : ℝ} (hw : w ≠ w') :
    ∃ a b : Fin 3 → ℝ, η a = 1 ∧ η b = -1 ∧ associated η a b = 0 ∧ 0 < b 0 ∧
      a + b = nullCharge w ∧ a - b = (-4 / (w - w') ^ 2) • nullCharge w' ∧
      (∀ s, nullBranch w w' s = Real.cosh s • a + Real.sinh s • b) ∧
      (∀ Y : Fin 3 → ℝ, associated η Y (nullCharge w) = 0 →
        associated η Y (nullCharge w') = 0 → associated η Y a = 0 ∧ associated η Y b = 0) := by
  have hd : w - w' ≠ 0 := sub_ne_zero.mpr hw
  refine ⟨(1 / 2 : ℝ) • (nullCharge w + (-4 / (w - w') ^ 2) • nullCharge w'),
    (1 / 2 : ℝ) • (nullCharge w - (-4 / (w - w') ^ 2) • nullCharge w'), ?_, ?_, ?_, ?_, ?_, ?_,
    fun s ↦ ?_, fun Y hY hY' ↦ ⟨?_, ?_⟩⟩
  · rw [η_apply]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, nullCharge, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  · rw [η_apply]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, nullCharge, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  · rw [associated_η_apply]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, nullCharge,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, nullCharge, Matrix.cons_val_zero]
    have e : 1 / 2 * ((1 + w ^ 2) / 2 - -4 / (w - w') ^ 2 * ((1 + w' ^ 2) / 2)) =
        1 / 2 * ((1 + w ^ 2) / 2 + 4 / (w - w') ^ 2 * ((1 + w' ^ 2) / 2)) := by ring
    rw [e]
    positivity
  · module
  · module
  · simp only [nullBranch]
    module
  · simp only [map_smul, map_add, smul_eq_mul, hY, hY', mul_zero, add_zero]
  · simp only [map_smul, map_sub, smul_eq_mul, hY, hY', mul_zero, sub_zero]

lemma nullBranch_mem {w w' : ℝ} (hw : w ≠ w') (s : ℝ) : nullBranch w w' s ∈ dS₂ := by
  obtain ⟨a, b, ha, hb, hab, -, -, -, he, -⟩ := nullBranch_spec hw
  rw [he]
  exact cosh_smul_add_sinh_smul_mem_dS2 ha hb hab s

/-- The branch `nullBranch w w'` lies on the zero set of `η (Y, ·)` when `n(w), n(w') ⊥ Y`. -/
lemma associated_η_nullBranch {Y : Fin 3 → ℝ} {w w' : ℝ} (hw : w ≠ w')
    (hY : associated η Y (nullCharge w) = 0) (hY' : associated η Y (nullCharge w') = 0)
    (s : ℝ) : associated η Y (nullBranch w w' s) = 0 := by
  obtain ⟨a, b, -, -, -, -, -, -, he, hab⟩ := nullBranch_spec hw
  obtain ⟨ha, hb⟩ := hab Y hY hY'
  rw [he, map_add, map_smul, map_smul, ha, hb, smul_zero, smul_zero, add_zero]

/-- The null generators at the roots `v± = (A ± √C)/α` of `P` are orthogonal to `Y`:
`η (Y, n(w)) = P(w) / 2`. -/
lemma associated_η_nullCharge_root {Y : Fin 3 → ℝ} (hY : 0 ≤ η Y) (hα : Y 0 + Y 2 ≠ 0)
    (ε : ℝ) (hε : ε ^ 2 = 1) :
    associated η Y (nullCharge ((Y 1 + ε * √(η Y)) / (Y 0 + Y 2))) = 0 := by
  have hs : √(η Y) ^ 2 = -Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2 := by rw [Real.sq_sqrt hY, η_apply]
  set w := (Y 1 + ε * √(η Y)) / (Y 0 + Y 2)
  have h1 : associated η Y (nullCharge w) =
      (-(Y 0 + Y 2) * w ^ 2 + 2 * Y 1 * w - (Y 0 - Y 2)) / 2 := by
    rw [associated_η_apply]
    simp only [nullCharge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hαw : (Y 0 + Y 2) * w = Y 1 + ε * √(η Y) := by
    simp only [w]
    field_simp
  have h2 : (Y 0 + Y 2) * (-(Y 0 + Y 2) * w ^ 2 + 2 * Y 1 * w - (Y 0 - Y 2)) = 0 := by
    linear_combination (-(Y 1 + ε * √(η Y)) - (Y 0 + Y 2) * w + 2 * Y 1) * hαw +
      (-(ε ^ 2)) * hs + (-(-Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2)) * hε
  rw [h1, (mul_eq_zero.mp h2).resolve_left hα, zero_div]

/-- The signalling criterion:
a point `X(u, v)` of the null patch with `v < w` lies in the causal past of the branch with future
null end `n(w)` iff `u w < 1`, since `η (X(u, v), n(w)) = (w - v)(1 - w u)/(1 - u v)`. -/
lemma exists_causalLE_nullBranch_iff {w w' : ℝ} (hw : w ≠ w') {u v : ℝ}
    (huv : u * v < 1) (hv : v < w) :
    (letI := negMetric (𝓡 2) dS₂;
      ∃ s, ambientTime.coneStructure.CausalLE ⟨dS2Null u v, dS2Null_mem huv.ne⟩
        ⟨nullBranch w w' s, nullBranch_mem hw s⟩) ↔ u * w < 1 := by
  obtain ⟨a, b, -, -, -, hb0, hℓ, -, he, -⟩ := nullBranch_spec hw
  rw [exists_causalLE_branch_iff hb0 (β := fun s ↦ ⟨_, nullBranch_mem hw s⟩) he, hℓ,
    Subtype.coe_mk, associated_isSymm, associated_η_nullCharge_dS2Null]
  have h1 : 0 < 1 - u * v := by linarith
  have h2 : 0 < w - v := by linarith
  have e : -((v - w) * (1 - w * u)) / (1 - u * v) = (w - v) * (1 - w * u) / (1 - u * v) := by
    ring
  rw [e, div_pos_iff_of_pos_right h1, mul_pos_iff_of_pos_left h2, sub_pos, mul_comm]

lemma exp_mul_neg_exp_neg_ne_one (t : ℝ) : Real.exp t * -Real.exp (-t) ≠ 1 := by
  rw [mul_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  norm_num

lemma dS2Null_exp_neg_exp (t : ℝ) :
    dS2Null (Real.exp t) (-Real.exp (-t)) = ![Real.sinh t, 0, Real.cosh t] := by
  have h : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  ext i
  fin_cases i <;> simp [dS2Null, Real.sinh_eq, Real.cosh_eq, h] <;> ring

/-- On the incoming geodesic `G₀ : X(t) = (sinh t, 0, cosh t) = X(eᵗ, -e⁻ᵗ)`, the signalling
criterion reads `eᵗ w < 1`, that is `t < t_* = -ln w` for `w > 0`; for `w = 0`
every point of `G₀` signals. -/
lemma exists_causalLE_nullBranch_iff_exp {w w' : ℝ} (hw : w ≠ w') (hw0 : 0 ≤ w) (t : ℝ) :
    (letI := negMetric (𝓡 2) dS₂;
      ∃ s, ambientTime.coneStructure.CausalLE
        ⟨dS2Null (Real.exp t) (-Real.exp (-t)), dS2Null_mem (exp_mul_neg_exp_neg_ne_one t)⟩
        ⟨nullBranch w w' s, nullBranch_mem hw s⟩) ↔ Real.exp t * w < 1 :=
  exists_causalLE_nullBranch_iff hw
    (by rw [mul_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; norm_num)
    (by linarith [Real.exp_pos (-t)])

end

end PseudoRiemannian.JT
