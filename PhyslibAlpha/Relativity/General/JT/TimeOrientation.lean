/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Relativity.General.JT.Charges
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TimeOrientation

/-!
# The time orientation of `dS₂`

`dS₂` is time-oriented by the ambient time: the tangential projection of `e₀ = ∂_{X⁰}`, at `x` the
vector `e₀ + X⁰ x` of `x^⊥`, of square `-1 - (X⁰)² < 0` (`inner_ambientTimeField`), as for the
Lorentz spheres after O'Neill, Lemma 5.32.

## i. Overview

It is an analytic field (`contMDiff_ambientTimeField`),
so it defines a `PseudoRiemannian.TimeOrientation` of the Lorentzian surface `(dS₂, -g)`
(`ambientTime`), a curved instance of the structure. Its causal relations are those of its cone
structure, `ambientTime.coneStructure.CausalLE` and `ambientTime.coneStructure.ChronoLT`
(`PseudoRiemannian/JT/CausalOrder.lean`). A tangent vector is future-directed exactly when `X⁰`
increases along it: `⟪v, T x⟫ = -dX⁰ (v)` (`inner_ambientTime_right`). The inclusion into
`(ℝ³, -η)` carries the future causal (timelike) vectors of `ambientTime` exactly to those of `e₀`
(`isFutureCausal_mvfderiv_coe_iff`), so `J` and `I` lie in the ambient future cones, and curves
with future causal (timelike) ambient velocity give `<` (`≪`).

The static Killing vector `ξ = u ∂_u - v ∂_v` (`PseudoRiemannian/JT/Charges.lean`) is timelike only
where `u v < 0`, so it is not a time orientation of `dS₂`. Inside the null patch it is future
timelike for `ambientTime` exactly on the static patch `u > 0 > v`
(`isFutureTimelike_skewField_killingGen_static_iff`): there the two orientations agree.

* `PseudoRiemannian.JT.ambientTimeField x`: the tangential projection of `e₀` at `x`.
* `PseudoRiemannian.JT.ambientTime`: the ambient time orientation of `dS₂`.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`. The
metrics `η` and `g` keep the signature `(-, +, +)`, and the causal predicates are those of the
spacetime pairings `-η` (`PseudoRiemannian.JT.negη`) and `-g` (`PseudoRiemannian.negMetric`), so
that their physical meaning is unchanged.

## ii. Key results

* `inner_ambientTimeField`, `contMDiff_ambientTimeField`: the field is timelike and analytic.
* `isTimeOrientable_dS2`: `dS₂` is time-orientable.
* `inner_mvfderiv_coe_single`, `inner_ambientTime_right`, `isFutureCausal_ambientTime_iff`:
  future-directed means `X⁰` increasing.
* `isFutureCausal_mvfderiv_coe_iff`, `isTimelike_mvfderiv_coe_iff`: the inclusion preserves the
  future causal and the timelike vectors.
* `causalPrec_ambientTime_of_hasDerivAt`, `chronoLT_ambientTime_of_hasDerivAt`: curves with future
  causal (timelike) ambient velocity.
* `eq_or_isFutureCausal_sub_of_causalLE`, `isFutureTimelike_sub_of_chronoLT`: `J` and `I` lie in
  the ambient future cones.
* `isFutureTimelike_skewField_killingGen_static_iff`: the static patch is where the static Killing
  vector is future timelike.

## iii. Table of contents

- A. The time orientation of `dS₂`
- B. The inclusion into `(ℝ³, -η)`

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Lemma 5.32 and the example after it (p. 145).
-/

/-!
## A. The time orientation of `dS₂`
-/

open QuadraticMap PseudoRiemannian PseudoInnerProductSpace Set
open scoped Manifold ContDiff

namespace PseudoRiemannian.JT

@[expose] public section

/-- The _ambient time field_ of `dS₂`: the tangential projection of `e₀ = ∂_{X⁰}`, carried to
`e₀ + X⁰ x` by the inclusion (`mvfderiv_coe_ambientTimeField`). -/
noncomputable def ambientTimeField (x : dS₂) : TangentSpace (𝓡 2) x :=
  pseudosphere.graphChartFun 2 x (Pi.single 0 1)

/-- The spacetime pairing `-η` of the embedding space, of signature `(+, -, -)`: the causal
predicates of `(ℝ³, η)` are stated for it. -/
noncomputable abbrev negη : PseudoInnerProductSpace ℝ (Fin 3 → ℝ) :=
  rescale (-1)

end

public section

attribute [local instance] tangentPseudoInnerProductSpace

lemma associated_η_single_left (x : Fin 3 → ℝ) :
    associated η (Pi.single 0 1 : Fin 3 → ℝ) x = -x 0 := by
  rw [associated_η_apply]
  simp

/-- The spacetime pairing is `-η`: `-⟪x, y⟫ = -associated η x y`. -/
lemma pseudoInner_negη (x y : Fin 3 → ℝ) :
    (letI := negη; pseudoInner ℝ x y) = -associated η x y := by
  rw [pseudoInner_rescale, inner_eq_associated_η, neg_one_mul]

/-- `-η (v, e₀) = v⁰`. -/
lemma pseudoInner_negη_single (v : Fin 3 → ℝ) :
    (letI := negη; pseudoInner ℝ v (Pi.single 0 1 : Fin 3 → ℝ)) = v 0 := by
  rw [pseudoInner_negη, associated_isSymm, associated_η_single_left, neg_neg]

/-- `-η (v, v) = -η v`. -/
lemma pseudoInner_negη_self (v : Fin 3 → ℝ) : (letI := negη; pseudoInner ℝ v v) = -η v := by
  rw [pseudoInner_negη, associated_eq_self_apply]

/-- `-η` has coindex one: `(ℝ³, -η)` is a Lorentz vector space. -/
lemma coindex_negη : (letI := negη; PseudoInnerProductSpace.coindex (Fin 3 → ℝ)) = 1 :=
  (coindex_rescale_of_neg (by norm_num)).trans index_eq_one

/-- `e₀` is a unit timelike vector of `-η`. -/
lemma isTimelike_single : letI := negη; IsTimelike (Pi.single 0 1 : Fin 3 → ℝ) :=
  isTimelike_rescale_neg_iff.mpr (by rw [inner_eq_associated_η, associated_η_single_left]; simp)

/-- The inclusion `dS₂ → ℝ³` is isometric, read with `Subtype.val`. -/
lemma inner_mvfderiv_coe_dS2 (x : dS₂) (u w : TangentSpace (𝓡 2) x) :
    pseudoInner ℝ (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x u)
      (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x w) = pseudoInner ℝ u w :=
  isIsometricImmersion_coe_pseudosphere.inner_mvfderiv x u w

/-- The inclusion `(dS₂, -g) → (ℝ³, -η)` is isometric. -/
lemma isIsometricImmersion_coe_dS2_neg :
    letI := negMetric (𝓡 2) dS₂
    letI : ∀ y : Fin 3 → ℝ, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :=
      letI := negη; tangentPseudoInnerProductSpace (Fin 3 → ℝ)
    IsIsometricImmersion (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ ((⟨(↑), contMDiff_coe_pseudosphere⟩ :
      C^1⟮(𝓡 2), dS₂; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) : dS₂ → Fin 3 → ℝ) := by
  have h := isIsometricImmersion_coe_pseudosphere (V := Fin 3 → ℝ) (c := 1) (n := 2)
  have hc := h.contMDiff
  have hi (x : dS₂) (u v : TangentSpace (𝓡 2) x) :=
    congrArg (fun r : ℝ ↦ -1 * r) (h.inner_mfderiv x u v)
  let _ := negMetric (𝓡 2) dS₂
  let _ : ∀ y : Fin 3 → ℝ, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :=
    letI := negη; tangentPseudoInnerProductSpace (Fin 3 → ℝ)
  exact ⟨hc, hi⟩

/-- The ambient time field is carried to `e₀ + X⁰ x`. -/
lemma mvfderiv_coe_ambientTimeField (x : dS₂) :
    mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x (ambientTimeField x) =
      Pi.single 0 1 + (x : Fin 3 → ℝ) 0 • (x : Fin 3 → ℝ) := by
  rw [ambientTimeField, pseudosphere.mvfderiv_coe_graphChartFun, div_one, inner_eq_associated_η,
    associated_isSymm, associated_η_single_left, neg_smul, sub_neg_eq_add]

/-- `η (e₀ + X⁰ x) = -1 - (X⁰)²` on `dS₂`. -/
lemma η_single_add_smul (x : dS₂) :
    η (Pi.single 0 1 + (x : Fin 3 → ℝ) 0 • (x : Fin 3 → ℝ)) = -1 - (x : Fin 3 → ℝ) 0 ^ 2 := by
  have hx := mem_dS2_iff.mp x.2
  rw [η_apply] at hx
  rw [η_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, zero_add, Fin.reduceEq]
  linear_combination (x : Fin 3 → ℝ) 0 ^ 2 * hx

/-- The ambient time field is timelike: its square is `-1 - (X⁰)²`. -/
lemma inner_ambientTimeField (x : dS₂) :
    pseudoInner ℝ (ambientTimeField x) (ambientTimeField x) = -1 - (x : Fin 3 → ℝ) 0 ^ 2 := by
  rw [← inner_mvfderiv_coe_dS2, mvfderiv_coe_ambientTimeField, inner_eq_associated_η,
    associated_eq_self_apply, η_single_add_smul]

/-- The ambient time field is timelike for `-g`. -/
lemma isTimelike_ambientTimeField (x : dS₂) :
    letI := negMetric (𝓡 2) dS₂
    IsTimelike (ambientTimeField x) :=
  isTimelike_rescale_neg_iff.mpr (by
    rw [inner_ambientTimeField]
    nlinarith [sq_nonneg ((x : Fin 3 → ℝ) 0)])

/-- The ambient time field is analytic, a tangential projection of a constant field. -/
lemma contMDiff_ambientTimeField {m : ℕ∞ω} :
    ContMDiff (𝓡 2) (𝓡 2).tangent m (T% ambientTimeField) :=
  pseudosphere.contMDiff_graphChartFun_section contMDiff_const

end

@[expose] public section

/-- The ambient time field is continuous, as a section of the tangent bundle. -/
lemma continuous_ambientTimeField :
    Continuous fun x : dS₂ ↦ (⟨x, ambientTimeField x⟩ : TangentBundle (𝓡 2) dS₂) :=
  (contMDiff_ambientTimeField (m := 0)).continuous

/-- The _ambient time orientation_ of `(dS₂, -g)` (O'Neill, p. 145, after Lemma 5.32): the
timecones of the timelike field `ambientTimeField`, the tangential projection of `e₀`. A causal
vector is future-directed when `X⁰` increases along it (`isFutureCausal_ambientTime_iff`). -/
noncomputable def ambientTime :
    letI := negMetric (𝓡 2) dS₂
    TimeOrientation (𝓡 2) dS₂ :=
  letI := negMetric (𝓡 2) dS₂
  TimeOrientation.ofField ambientTimeField continuous_ambientTimeField isTimelike_ambientTimeField

end

public section

attribute [local instance] tangentPseudoInnerProductSpace

/-- The future causal cone of `ambientTime` is the causal cone of the ambient time field. -/
lemma mem_coneStructure_ambientTime_cone {x : dS₂} {v : TangentSpace (𝓡 2) x} :
    (letI := negMetric (𝓡 2) dS₂; v ∈ ambientTime.coneStructure.cone x) ↔
      (letI := negMetric (𝓡 2) dS₂; IsFutureCausal (ambientTimeField x) v) := by
  let _ := negMetric (𝓡 2) dS₂
  exact TimeOrientation.mem_coneStructure_ofField_cone

/-- The timelike cone of `ambientTime` is the timecone of the ambient time field. -/
lemma mem_timelike_coneStructure_ambientTime_cone {x : dS₂} {v : TangentSpace (𝓡 2) x} :
    (letI := negMetric (𝓡 2) dS₂; v ∈ ambientTime.coneStructure.timelike.cone x) ↔
      (letI := negMetric (𝓡 2) dS₂; IsFutureTimelike (ambientTimeField x) v) := by
  let _ := negMetric (𝓡 2) dS₂
  rw [← SetLike.mem_coe, TimeOrientation.timelike_coneStructure]
  exact Iff.rfl

/-- `(dS₂, -g)` is time-orientable. -/
lemma isTimeOrientable_dS2 :
    letI := negMetric (𝓡 2) dS₂
    IsTimeOrientable (𝓡 2) dS₂ :=
  ⟨ambientTime⟩

/-- Future-directed means `X⁰` increasing: `⟪dι v, e₀⟫ = ⟪v, ambientTime x⟫`. -/
lemma inner_mvfderiv_coe_single (x : dS₂) (v : TangentSpace (𝓡 2) x) :
    pseudoInner ℝ (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x v) (Pi.single 0 1 : Fin 3 → ℝ) =
      pseudoInner ℝ v (ambientTimeField x) := by
  rw [← inner_mvfderiv_coe_dS2, mvfderiv_coe_ambientTimeField,
    pseudoInner_add_right, pseudoInner_smul_right,
    real_pseudoInner_comm (x : Fin 3 → ℝ) _, inner_mvfderiv_coe_pseudosphere,
    mul_zero, add_zero]

/-- `inner_mvfderiv_coe_single` for `-η` and `-g`: `-η (dι v, e₀) = -g (v, ambientTimeField x)`, the
pairing of `-η` (`negη`) being `-1` times that of `η` by definition. -/
lemma inner_mvfderiv_coe_single_neg (x : dS₂) (v : TangentSpace (𝓡 2) x) :
    -1 * pseudoInner ℝ (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x v) (Pi.single 0 1 : Fin 3 → ℝ) =
      (letI := negMetric (𝓡 2) dS₂; pseudoInner ℝ v (ambientTimeField x)) :=
  congrArg (fun r : ℝ ↦ -1 * r) (inner_mvfderiv_coe_single x v)

/-- The time orientation pairs a tangent vector with minus its rate of `X⁰`:
`⟪v, T x⟫ = -dX⁰ (v)` for the ambient time field `T`. -/
lemma inner_ambientTime_right (x : dS₂) (v : TangentSpace (𝓡 2) x) :
    pseudoInner ℝ v (ambientTimeField x) =
      -mvfderiv (𝓡 2) (fun y : dS₂ ↦ (y : Fin 3 → ℝ) 0) x v := by
  rw [← inner_mvfderiv_coe_single, inner_eq_associated_η, associated_isSymm,
    associated_η_single_left, mvfderiv_coe_apply]

/-- A causal vector of `(dS₂, -g)` is future-directed iff `X⁰` increases along it. -/
lemma isFutureCausal_ambientTime_iff {x : dS₂} {v : TangentSpace (𝓡 2) x} :
    (letI := negMetric (𝓡 2) dS₂; IsFutureCausal (ambientTimeField x) v) ↔
      (letI := negMetric (𝓡 2) dS₂; IsCausal v) ∧
        0 < mvfderiv (𝓡 2) (fun y : dS₂ ↦ (y : Fin 3 → ℝ) 0) x v := by
  rw [isFutureCausal_rescale_neg_iff, isCausal_rescale_neg_iff, inner_ambientTime_right,
    neg_lt_zero]

/-- Future causal vectors of `(ℝ³, -η)` relative to `e₀`: `η v ≤ 0` and `X⁰` increasing. -/
lemma isFutureCausal_single_iff {v : Fin 3 → ℝ} :
    (letI := negη; IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) v) ↔ η v ≤ 0 ∧ 0 < v 0 := by
  have e : pseudoInner ℝ v (Pi.single 0 1 : Fin 3 → ℝ) = -v 0 := by
    rw [inner_eq_associated_η, associated_isSymm, associated_η_single_left]
  simp only [isFutureCausal_rescale_neg_iff, e, inner_eq_associated_η, associated_eq_self_apply,
    neg_lt_zero]
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun h0 ↦ ?_⟩, h.2⟩⟩
  rw [h0] at h
  simp at h

/-- Future timelike vectors of `(ℝ³, -η)` relative to `e₀`: `η v < 0` and `X⁰` increasing. -/
lemma isFutureTimelike_single_iff {v : Fin 3 → ℝ} :
    (letI := negη; IsFutureTimelike (Pi.single 0 1 : Fin 3 → ℝ) v) ↔ η v < 0 ∧ 0 < v 0 := by
  rw [isFutureTimelike_rescale_neg_iff, inner_eq_associated_η, associated_eq_self_apply,
    inner_eq_associated_η, associated_isSymm, associated_η_single_left, neg_lt_zero]

/-- The static patch is where the static Killing vector is future timelike: in the null patch,
`ξ = u ∂_u - v ∂_v` is future timelike for the ambient time orientation of `(dS₂, -g)` exactly when
`u > 0 > v`. -/
lemma isFutureTimelike_skewField_killingGen_static_iff (p : nullDomain) :
    (letI := negMetric (𝓡 2) dS₂;
      IsFutureTimelike (ambientTimeField (nullChart p))
        (pseudosphere.skewField 2 (killingGen (-Pi.single 1 1)) (nullChart p))) ↔
      0 < p.1.1 ∧ p.1.2 < 0 := by
  have hD : 0 < 1 - p.1.1 * p.1.2 := sub_pos.mpr (mem_nullDomain.mp p.2)
  rw [isFutureTimelike_rescale_neg_iff, ← isTimelike_rescale_neg_iff,
    isTimelike_skewField_killingGen_static_iff, inner_ambientTime_right,
    mvfderiv_time_skewField_killingGen_static_eq, neg_lt_zero, div_pos_iff_of_pos_right hD,
    sub_pos]
  constructor
  · rintro ⟨h, h'⟩
    rcases lt_or_ge 0 p.1.1 with hu | hu
    · exact ⟨hu, by nlinarith⟩
    · nlinarith
  · rintro ⟨hu, hv⟩
    exact ⟨mul_neg_of_pos_of_neg hu hv, by linarith⟩

/-- The static Killing vector is future timelike for `-g` in the static patch `u > 0 > v`. -/
lemma isFutureTimelike_skewField_killingGen_static (p : nullDomain) (hu : 0 < p.1.1)
    (hv : p.1.2 < 0) :
    letI := negMetric (𝓡 2) dS₂
    IsFutureTimelike (ambientTimeField (nullChart p))
      (pseudosphere.skewField 2 (killingGen (-Pi.single 1 1)) (nullChart p)) :=
  (isFutureTimelike_skewField_killingGen_static_iff p).2 ⟨hu, hv⟩

/-!
## B. The inclusion into `(ℝ³, -η)`
-/

/-- The inclusion of `(dS₂, -g)` into `(ℝ³, -η)` carries the future causal vectors of the ambient
time field exactly to the future causal vectors of `e₀`. -/
lemma isFutureCausal_mvfderiv_coe_iff {x : dS₂} {v : TangentSpace (𝓡 2) x} :
    (letI := negη; IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) (mvfderiv (𝓡 2) Subtype.val x v)) ↔
      (letI := negMetric (𝓡 2) dS₂; IsFutureCausal (ambientTimeField x) v) := by
  have h₂ := inner_mvfderiv_coe_single x v
  rw [isFutureCausal_rescale_neg_iff, isFutureCausal_rescale_neg_iff, inner_mvfderiv_coe_dS2, h₂]
  refine ⟨fun ⟨⟨hc, _⟩, ht⟩ ↦ ⟨⟨hc, fun h0 ↦ ?_⟩, ht⟩, fun ⟨⟨hc, _⟩, ht⟩ ↦ ⟨⟨hc, fun h0 ↦ ?_⟩, ht⟩⟩
  · rw [h0, pseudoInner_zero_left] at ht
    exact lt_irrefl _ ht
  · rw [← h₂, h0, pseudoInner_zero_left] at ht
    exact lt_irrefl _ ht

/-- The inclusion of `(dS₂, -g)` into `(ℝ³, -η)` carries the future timelike vectors of the ambient
time field exactly to the future timelike vectors of `e₀`. -/
lemma isFutureTimelike_mvfderiv_coe_iff {x : dS₂} {v : TangentSpace (𝓡 2) x} :
    (letI := negη; IsFutureTimelike (Pi.single 0 1 : Fin 3 → ℝ)
      (mvfderiv (𝓡 2) Subtype.val x v)) ↔
      (letI := negMetric (𝓡 2) dS₂; IsFutureTimelike (ambientTimeField x) v) := by
  rw [isFutureTimelike_rescale_neg_iff, isFutureTimelike_rescale_neg_iff, inner_mvfderiv_coe_dS2,
    inner_mvfderiv_coe_single]

/-- The inclusion of `(dS₂, -g)` into `(ℝ³, -η)` preserves timelike vectors. -/
lemma isTimelike_mvfderiv_coe_iff {x : dS₂} {v : TangentSpace (𝓡 2) x} :
    (letI := negη; IsTimelike (mvfderiv (𝓡 2) Subtype.val x v)) ↔
      (letI := negMetric (𝓡 2) dS₂; IsTimelike v) := by
  rw [isTimelike_rescale_neg_iff, isTimelike_rescale_neg_iff, inner_mvfderiv_coe_dS2]

/-- The ambient velocity of a curve of `dS₂` is the image of its velocity. -/
lemma mvfderiv_coe_velocity {γ : ℝ → dS₂} {s : ℝ} (hγ : ContMDiff 𝓘(ℝ) (𝓡 2) 1 γ) {u : Fin 3 → ℝ}
    (hd : HasDerivAt (fun s ↦ (γ s : Fin 3 → ℝ)) u s) :
    mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) (γ s) (velocity (𝓡 2) γ s).2 = u :=
  (hasDerivAt_comp_velocity ((contMDiff_coe_pseudosphere (m := 1) (γ s)).mdifferentiableAt
    one_ne_zero) ((hγ s).mdifferentiableAt one_ne_zero)).unique hd

/-- A curve of `dS₂` whose ambient velocity is future causal on `[a, b]` joins its ends by `<`. -/
lemma causalPrec_ambientTime_of_hasDerivAt {γ : ℝ → dS₂} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiff 𝓘(ℝ) (𝓡 2) 1 γ) {u : ℝ → Fin 3 → ℝ}
    (hd : ∀ s ∈ Icc a b, HasDerivAt (fun s ↦ (γ s : Fin 3 → ℝ)) (u s) s)
    (hu : ∀ s ∈ Icc a b, letI := negη; IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) (u s)) :
    letI := negMetric (𝓡 2) dS₂
    ambientTime.coneStructure.CausalPrec (γ a) (γ b) := by
  let _ := negMetric (𝓡 2) dS₂
  refine Manifold.ConeStructure.causalPrec_of_contMDiff hab hγ fun s hs ↦
    (mem_coneStructure_ambientTime_cone (x := γ s) (v := (velocity (𝓡 2) γ s).2)).2
      ((isFutureCausal_mvfderiv_coe_iff (x := γ s) (v := (velocity (𝓡 2) γ s).2)).1 ?_)
  rw [mvfderiv_coe_velocity hγ (hd s hs)]
  exact hu s hs

/-- A curve of `dS₂` whose ambient velocity is future timelike on `[a, b]` joins its ends by
`≪`. -/
lemma chronoLT_ambientTime_of_hasDerivAt {γ : ℝ → dS₂} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiff 𝓘(ℝ) (𝓡 2) 1 γ) {u : ℝ → Fin 3 → ℝ}
    (hd : ∀ s ∈ Icc a b, HasDerivAt (fun s ↦ (γ s : Fin 3 → ℝ)) (u s) s)
    (hu : ∀ s ∈ Icc a b, letI := negη; IsFutureTimelike (Pi.single 0 1 : Fin 3 → ℝ) (u s)) :
    letI := negMetric (𝓡 2) dS₂
    ambientTime.coneStructure.ChronoLT (γ a) (γ b) := by
  let _ := negMetric (𝓡 2) dS₂
  refine Manifold.ConeStructure.chronoLT_of_contMDiff hab hγ fun s hs ↦
    (mem_timelike_coneStructure_ambientTime_cone (x := γ s) (v := (velocity (𝓡 2) γ s).2)).2
      ((isFutureTimelike_mvfderiv_coe_iff (x := γ s) (v := (velocity (𝓡 2) γ s).2)).1 ?_)
  rw [mvfderiv_coe_velocity hγ (hd s hs)]
  exact hu s hs

/-- `J` lies in the ambient future cone: `p ≤ q` implies `q = p` or `q - p` future causal in
`(ℝ³, -η)`. -/
lemma eq_or_isFutureCausal_sub_of_causalLE {p q : dS₂}
    (h : letI := negMetric (𝓡 2) dS₂; ambientTime.coneStructure.CausalLE p q) :
    q = p ∨ (letI := negη; IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) ((q : Fin 3 → ℝ) - p)) := by
  let _ := negMetric (𝓡 2) dS₂
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) 1 ((↑) : dS₂ → Fin 3 → ℝ) :=
    contMDiff_coe_pseudosphere
  have hC : ∀ x : dS₂, ∀ v ∈ ambientTime.coneStructure.cone x, (letI := negη;
      IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) (mvfderiv (𝓡 2) Subtype.val x v)) :=
    fun x v hv ↦ isFutureCausal_mvfderiv_coe_iff.2 (mem_coneStructure_ambientTime_cone.1 hv)
  rcases (letI := negη; h.eq_or_isFutureCausal_sub coindex_negη isTimelike_single hc hC) with h | h
  · exact .inl (Subtype.ext h)
  · exact .inr h

/-- `I` lies in the ambient timecone: `p ≪ q` implies that `q - p` is future timelike in
`(ℝ³, -η)`. -/
lemma isFutureTimelike_sub_of_chronoLT {p q : dS₂}
    (h : letI := negMetric (𝓡 2) dS₂; ambientTime.coneStructure.ChronoLT p q) :
    letI := negη
    IsFutureTimelike (Pi.single 0 1 : Fin 3 → ℝ) ((q : Fin 3 → ℝ) - p) := by
  let _ := negMetric (𝓡 2) dS₂
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) 1 ((↑) : dS₂ → Fin 3 → ℝ) :=
    contMDiff_coe_pseudosphere
  have hC : ∀ x : dS₂, ∀ v ∈ ambientTime.coneStructure.cone x, (letI := negη;
      IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) (mvfderiv (𝓡 2) Subtype.val x v)) :=
    fun x v hv ↦ isFutureCausal_mvfderiv_coe_iff.2 (mem_coneStructure_ambientTime_cone.1 hv)
  have hT : ∀ x : dS₂, ∀ v ∈ ambientTime.coneStructure.timelike.cone x, (letI := negη;
      IsTimelike (mvfderiv (𝓡 2) Subtype.val x v)) := fun x v hv ↦
    isTimelike_mvfderiv_coe_iff.2 (mem_timelike_coneStructure_ambientTime_cone.1 hv).1
  exact (letI := negη; h.isFutureTimelike_sub coindex_negη isTimelike_single hc hC hT)

end

end PseudoRiemannian.JT
