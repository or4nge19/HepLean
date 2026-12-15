/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Relativity.General.JT.CausalContact
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Pseudosphere.Isometry

/-!
# `O⁺(2,1)` covariance of the causal order of `dS₂`

A linear isometry `f` of `(ℝ³, η)` is *orthochronous* when `f e₀` is future-directed,
`η (f e₀, e₀) < 0`.

## i. Overview

It then maps future causal vectors to future causal vectors
(`isFutureCausal_of_isOrthogonal`), and its restriction `φ` to `dS₂`
(`pseudosphere.diffeomorphOfIsOrthogonal`, an isometry) carries the time orientation `ambientTime`
into its own timecones: `dι(dφ(T x)) = f(e₀ + X⁰ x)` is future-directed
(`inner_mfderiv_diffeomorphOfIsOrthogonal_ambientTime_neg`). By the invariance of the causal
relations under time-orientation-preserving isometries
(`PseudoRiemannian.causalLE_iff_of_isometry`), `φ p ≤ φ q ↔ p ≤ q` and `φ p ≪ φ q ↔ p ≪ q` on
`dS₂` (`causalLE_diffeomorphOfIsOrthogonal_iff`).

Every spacelike `Y` is carried to `√(η Y) e₁` by an orthochronous isometry: a rotation in the
`(X¹, X²)`-plane followed by a boost in the `(X⁰, X¹)`-plane (`frameBoost`,
`exists_orthochronous_eq_smul_single`). This `SO(2,1)` rotation reduces a general incoming vacuum
`Y_b` to `(0, |Y_b|, 0)`: in the frame `f` the
observer's pre-shock worldline is `φ⁻¹(G₀)`, on the zero set of `Y_b`, the antipodal boundary is
the image `φ⁻¹(S)` of the south boundary of `f Y_a`, and the lead time of a single shock is
`tanh Δ = 2r/(1 + r²)`, `r = |Y_a|/|Y_b|` (`tanh_sub_eq_of_shock_frame`).

* `planeRotation c s`, `planeBoost ch sh`: a rotation in the `(X¹, X²)`-plane and a boost in the
  `(X⁰, X¹)`-plane.
* `frameBoost Y`: the orthochronous isometry carrying a spacelike `Y` to `√(η Y) e₁`.

**Conventions**

The causal predicates are those of the spacetime pairings `-η` (`PseudoRiemannian.JT.negη`) and
`-g` (`PseudoRiemannian.negMetric`), of signature `(+, -, -)`; `η` and `g` are unchanged.

**Implementation notes**

Only orthochronicity is used, so the group is the orthochronous `O⁺(2,1)`, reflections in spacelike
directions included, not only `SO⁺(2,1)`. Orthochronicity cannot be dropped: the antipodal map, the
restriction of `-1`, does not preserve `≤` (`DeSitterCausalTest.antipodal_not_causalLE`).

## ii. Key results

* `isFutureCausal_of_isOrthogonal`: orthochronous isometries preserve the future cone.
* `causalLE_diffeomorphOfIsOrthogonal_iff`: `O⁺(2,1)` acts on `dS₂` by causal automorphisms.
* `exists_orthochronous_eq_smul_single`: the frame of a spacelike vector.
* `associated_η_symm_diffeomorphOfIsOrthogonal_observer`: the observer's worldline in the frame.
* `tanh_sub_eq_of_shock_frame`: the lead time of a single shock in a general frame.

## iii. Table of contents

- A. `O⁺(2,1)` covariance of the causal order of `dS₂`
- B. Orthochronous isometries act on `dS₂` by causal automorphisms
- C. The lead time of a shock in a general frame

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983:
  Definition 4.23 (pseudospheres, p. 110), Lemma 5.32 (time orientation, p. 145), Definition 9.5
  and Proposition 9.8 (their isometries, pp. 237 and 239).
-/

/-!
## A. `O⁺(2,1)` covariance of the causal order of `dS₂`
-/

open QuadraticMap PseudoRiemannian PseudoInnerProductSpace Set
open scoped Manifold ContDiff

namespace PseudoRiemannian.JT

@[expose] public section

/-- The rotation `(x⁰, x¹, x²) ↦ (x⁰, c x¹ + s x², −s x¹ + c x²)` in the `(X¹, X²)`-plane. -/
noncomputable def planeRotation (c s : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ![x 0, c * x 1 + s * x 2, -(s * x 1) + c * x 2]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- The boost `(x⁰, x¹, x²) ↦ (ch x⁰ − sh x¹, −sh x⁰ + ch x¹, x²)` in the `(X⁰, X¹)`-plane. -/
noncomputable def planeBoost (ch sh : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ![ch * x 0 - sh * x 1, -(sh * x 0) + ch * x 1, x 2]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- The frame of a spacelike vector: the rotation by `(Y¹, Y²)/ρ`, `ρ = √((Y¹)² + (Y²)²)`,
followed by the boost of rapidity `artanh (Y⁰/ρ)`, carries `Y` to `√(η Y) e₁`. -/
noncomputable def frameBoost (Y : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (planeBoost (√(Y 1 ^ 2 + Y 2 ^ 2) / √(η Y)) (Y 0 / √(η Y))).comp
    (planeRotation (Y 1 / √(Y 1 ^ 2 + Y 2 ^ 2)) (Y 2 / √(Y 1 ^ 2 + Y 2 ^ 2)))

end

public section

attribute [local instance] tangentPseudoInnerProductSpace

lemma planeRotation_apply (c s : ℝ) (x : Fin 3 → ℝ) :
    planeRotation c s x = ![x 0, c * x 1 + s * x 2, -(s * x 1) + c * x 2] :=
  rfl

lemma planeBoost_apply (ch sh : ℝ) (x : Fin 3 → ℝ) :
    planeBoost ch sh x = ![ch * x 0 - sh * x 1, -(sh * x 0) + ch * x 1, x 2] :=
  rfl

/-- `η`-orthogonality, read on the pairing. -/
lemma isOrthogonal_iff_associated {f : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} :
    (pseudoInnerSL (𝕜 := ℝ) (E := Fin 3 → ℝ)).toBilinForm.IsOrthogonal f ↔
      ∀ x y, associated η (f x) (f y) = associated η x y :=
  Iff.rfl

lemma isOrthogonal_planeRotation {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    (pseudoInnerSL (𝕜 := ℝ) (E := Fin 3 → ℝ)).toBilinForm.IsOrthogonal (planeRotation c s) := by
  rw [isOrthogonal_iff_associated]
  intro x y
  simp only [associated_η_apply, planeRotation_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (x 1 * y 1 + x 2 * y 2) * h

lemma isOrthogonal_planeBoost {ch sh : ℝ} (h : ch ^ 2 - sh ^ 2 = 1) :
    (pseudoInnerSL (𝕜 := ℝ) (E := Fin 3 → ℝ)).toBilinForm.IsOrthogonal (planeBoost ch sh) := by
  rw [isOrthogonal_iff_associated]
  intro x y
  simp only [associated_η_apply, planeBoost_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-(x 0 * y 0) + x 1 * y 1) * h

lemma frameBoost_apply (Y x : Fin 3 → ℝ) :
    frameBoost Y x = planeBoost (√(Y 1 ^ 2 + Y 2 ^ 2) / √(η Y)) (Y 0 / √(η Y))
      (planeRotation (Y 1 / √(Y 1 ^ 2 + Y 2 ^ 2)) (Y 2 / √(Y 1 ^ 2 + Y 2 ^ 2)) x) :=
  rfl

/-- The frame of a spacelike vector: for `η Y > 0`, `frameBoost Y` is an
orthochronous isometry of `(ℝ³, η)` carrying `Y` to `√(η Y) e₁`. -/
lemma exists_orthochronous_eq_smul_single {Y : Fin 3 → ℝ} (hY : 0 < η Y) :
    ∃ f : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ),
      (pseudoInnerSL (𝕜 := ℝ) (E := Fin 3 → ℝ)).toBilinForm.IsOrthogonal f ∧
      associated η (f (Pi.single 0 1)) (Pi.single 0 1) < 0 ∧
      f Y = √(η Y) • Pi.single 1 1 := by
  have hC : η Y = -Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2 := η_apply Y
  set ρ := √(Y 1 ^ 2 + Y 2 ^ 2)
  set N := √(η Y)
  have hρ2 : ρ ^ 2 = Y 1 ^ 2 + Y 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hN2 : N ^ 2 = η Y := Real.sq_sqrt hY.le
  have hN : 0 < N := Real.sqrt_pos.mpr hY
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (Y 0)])
  have hr := isOrthogonal_planeRotation (c := Y 1 / ρ) (s := Y 2 / ρ) (by
    field_simp; linarith)
  have hb := isOrthogonal_planeBoost (ch := ρ / N) (sh := Y 0 / N) (by
    field_simp; linarith)
  rw [isOrthogonal_iff_associated] at hr hb
  have hRY : planeRotation (Y 1 / ρ) (Y 2 / ρ) Y = ![Y 0, ρ, 0] := by
    ext i
    fin_cases i <;>
      simp only [planeRotation_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk]
    · field_simp
      linarith
    · field_simp
      ring
  have hNρ : 0 < ρ / N := div_pos hρ hN
  refine ⟨frameBoost Y, ?_, ?_, ?_⟩
  · rw [isOrthogonal_iff_associated]
    intro x y
    rw [frameBoost_apply, frameBoost_apply, hb, hr]
  · rw [frameBoost_apply]
    simp only [planeRotation_apply, planeBoost_apply, associated_η_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne,
      Fin.reduceEq]
    nlinarith
  · rw [frameBoost_apply, hRY]
    ext i
    fin_cases i <;>
      simp only [planeBoost_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ite_false,
        ite_true]
    · field_simp
      ring
    · field_simp
      nlinarith
    · simp

/-!
## B. Orthochronous isometries act on `dS₂` by causal automorphisms
-/

section Action

variable {f : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
  (hf : (pseudoInnerSL (𝕜 := ℝ) (E := Fin 3 → ℝ)).toBilinForm.IsOrthogonal f)

include hf in
/-- Orthochronous isometries preserve the future cone of `-η`: if `η (f e₀, e₀) < 0`, `f` maps
future causal vectors to future causal vectors. -/
lemma isFutureCausal_of_isOrthogonal
    (horth : associated η (f (Pi.single 0 1)) (Pi.single 0 1) < 0) {w : Fin 3 → ℝ}
    (hw : letI := negη; IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) w) :
    letI := negη
    IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ) (f w) := by
  rw [isOrthogonal_iff_associated] at hf
  let _ := negη
  have hfe : IsFutureTimelike (Pi.single 0 1 : Fin 3 → ℝ) (f (Pi.single 0 1)) := by
    refine ⟨?_, by rw [pseudoInner_negη]; linarith⟩
    rw [IsTimelike, pseudoInner_negη, hf, ← pseudoInner_negη]
    exact isTimelike_single
  have hwt : 0 < -associated η w (Pi.single 0 1) := by
    rw [← pseudoInner_negη]
    exact hw.2
  refine (isFutureCausal_congr coindex_negη isTimelike_single hfe).2 ⟨⟨?_, fun h ↦ ?_⟩, ?_⟩
  · rw [pseudoInner_negη, hf, ← pseudoInner_negη]
    exact hw.1.1
  · have h' := hf w (Pi.single 0 1)
    rw [h, map_zero, LinearMap.zero_apply] at h'
    linarith
  · rw [pseudoInner_negη, hf, ← pseudoInner_negη]
    exact hw.2

include hf in
/-- The action preserves the ambient time orientation: for orthochronous `f`,
`⟪dφ(T x), T(φ x)⟫ = ⟪f(e₀ + X⁰ x), e₀⟫ < 0`. -/
lemma inner_mfderiv_diffeomorphOfIsOrthogonal_ambientTime_neg
    (horth : associated η (f (Pi.single 0 1)) (Pi.single 0 1) < 0) (x : dS₂) :
    pseudoInner ℝ (mfderiv (𝓡 2) (𝓡 2) (pseudosphere.diffeomorphOfIsOrthogonal 2 f hf) x
      (ambientTimeField x)) (ambientTimeField (pseudosphere.diffeomorphOfIsOrthogonal 2 f hf x)) <
      0 := by
  rw [← inner_mvfderiv_coe_single, mvfderiv_coe_diffeomorphOfIsOrthogonal f hf,
    mvfderiv_coe_ambientTimeField]
  have hT : letI := negη
      IsFutureCausal (Pi.single 0 1 : Fin 3 → ℝ)
        (Pi.single 0 1 + (x : Fin 3 → ℝ) 0 • (x : Fin 3 → ℝ)) := by
    rw [isFutureCausal_single_iff, η_single_add_smul]
    refine ⟨by nlinarith [sq_nonneg ((x : Fin 3 → ℝ) 0)], ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
    nlinarith [sq_nonneg ((x : Fin 3 → ℝ) 0)]
  have h := (isFutureCausal_of_isOrthogonal hf horth hT).2
  rw [pseudoInner_negη, ← inner_eq_associated_η] at h
  linarith

include hf in
/-- `O⁺(2,1)` acts on `dS₂` by causal automorphisms: for an orthochronous isometry `f` of
`(ℝ³, η)` with restriction `φ`, `φ p ≤ φ q ↔ p ≤ q` and `φ p ≪ φ q ↔ p ≪ q` for the time
orientation `ambientTime` of `(dS₂, -g)`: the differential of `φ` is isometric and maps the time
orientation to itself, so `φ` and its inverse preserve the cones (`ConeStructure.CausalLE.map`,
`ConeStructure.CausalLE.of_map`). -/
lemma causalLE_diffeomorphOfIsOrthogonal_iff
    (horth : associated η (f (Pi.single 0 1)) (Pi.single 0 1) < 0) {p q : dS₂} :
    letI := negMetric (𝓡 2) dS₂
    (ambientTime.coneStructure.CausalLE (pseudosphere.diffeomorphOfIsOrthogonal 2 f hf p)
        (pseudosphere.diffeomorphOfIsOrthogonal 2 f hf q) ↔
          ambientTime.coneStructure.CausalLE p q) ∧
      (ambientTime.coneStructure.ChronoLT (pseudosphere.diffeomorphOfIsOrthogonal 2 f hf p)
        (pseudosphere.diffeomorphOfIsOrthogonal 2 f hf q) ↔
          ambientTime.coneStructure.ChronoLT p q) := by
  set φ : Diffeomorph (𝓡 2) (𝓡 2) dS₂ dS₂ ω := pseudosphere.diffeomorphOfIsOrthogonal 2 f hf
  have hι := (isIsometry_diffeomorphOfIsOrthogonal (c := 1) (n := 2) f hf).isIsometricImmersion
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 φ := φ.contMDiff.of_le le_top
  have hψ : ContMDiff (𝓡 2) (𝓡 2) 1 φ.symm := φ.symm.contMDiff.of_le le_top
  have hg (x : dS₂) (u w : TangentSpace (𝓡 2) x) : -1 * pseudoInner ℝ
      (mfderiv (𝓡 2) (𝓡 2) φ x u) (mfderiv (𝓡 2) (𝓡 2) φ x w) = -1 * pseudoInner ℝ u w :=
    congrArg (fun r : ℝ ↦ -1 * r) (hι.inner_mfderiv x u w)
  have hneg (x : dS₂) : 0 < -1 * pseudoInner ℝ (mfderiv (𝓡 2) (𝓡 2) φ x (ambientTimeField x))
      (ambientTimeField (φ x)) := by
    linarith [inner_mfderiv_diffeomorphOfIsOrthogonal_ambientTime_neg hf horth x]
  have hφψ (y : dS₂) : φ (φ.symm y) = y := φ.apply_symm_apply y
  let _ := negMetric (𝓡 2) dS₂
  have hi (x : dS₂) : IsIsometricAt (𝓡 2) (𝓡 2) φ x := hg x
  have hT (x : dS₂) : ambientTimeField x ∈ ambientTime.timecone x :=
    (isTimelike_ambientTimeField x).isFutureTimelike_self
  have hT' (x : dS₂) :
      mfderiv (𝓡 2) (𝓡 2) φ x (ambientTimeField x) ∈ ambientTime.timecone (φ x) :=
    ⟨(hi x _ _).trans_gt (isTimelike_ambientTimeField x :
      0 < pseudoInner ℝ (ambientTimeField x) (ambientTimeField x)), hneg x⟩
  have hcone (x : dS₂) (v : TangentSpace (𝓡 2) x) :=
    ambientTime.mfderiv_mem_coneStructure_cone_iff ambientTime (v := v) (hi x) (hT x) (hT' x)
  have hT₁ (x : dS₂) (v : TangentSpace (𝓡 2) x) :
      mfderiv (𝓡 2) (𝓡 2) φ x v ∈ ambientTime.coneStructure.timelike.cone (φ x) ↔
        v ∈ ambientTime.coneStructure.timelike.cone x := by
    rw [← SetLike.mem_coe, ← SetLike.mem_coe, TimeOrientation.timelike_coneStructure,
      TimeOrientation.timelike_coneStructure]
    exact (hcone x v).2
  refine ⟨⟨fun h ↦ ?_, fun h ↦ h.map hc fun x v hv ↦ (hcone x v).1.2 hv⟩,
    ⟨fun h ↦ ?_, fun h ↦ h.map hc fun x v hv ↦ (hT₁ x v).2 hv⟩⟩
  · have h' := h.of_map hc hψ hφψ fun x v hv ↦ (hcone x v).1.1 hv
    rwa [φ.symm_apply_apply, φ.symm_apply_apply] at h'
  · have h' := h.of_map hc hψ hφψ fun x v hv ↦ (hT₁ x v).1 hv
    rwa [φ.symm_apply_apply, φ.symm_apply_apply] at h'

end Action

/-!
## C. The lead time of a shock in a general frame
-/

section Frame

variable {f : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
  (hf : (pseudoInnerSL (𝕜 := ℝ) (E := Fin 3 → ℝ)).toBilinForm.IsOrthogonal f)

/-- The observer's pre-shock worldline in the frame `f`: with `f Y_b = |Y_b| e₁`, the curve
`φ⁻¹(G₀(t))`, `G₀(t) = X(eᵗ, −e⁻ᵗ) = (sinh t, 0, cosh t)`, lies on the zero set of `Y_b`. -/
lemma associated_η_symm_diffeomorphOfIsOrthogonal_observer {Yb : Fin 3 → ℝ}
    (hfb : f Yb = √(η Yb) • Pi.single 1 1) (t : ℝ) :
    associated η Yb ((pseudosphere.diffeomorphOfIsOrthogonal 2 f hf).symm
      ⟨dS2Null (Real.exp t) (-Real.exp (-t)), dS2Null_mem (exp_mul_neg_exp_neg_ne_one t)⟩ :
        Fin 3 → ℝ) = 0 := by
  have hx : f ((pseudosphere.diffeomorphOfIsOrthogonal 2 f hf).symm
      ⟨dS2Null (Real.exp t) (-Real.exp (-t)), dS2Null_mem (exp_mul_neg_exp_neg_ne_one t)⟩ :
        Fin 3 → ℝ) = dS2Null (Real.exp t) (-Real.exp (-t)) :=
    congrArg Subtype.val ((pseudosphere.diffeomorphOfIsOrthogonal 2 f hf).apply_symm_apply
      ⟨dS2Null (Real.exp t) (-Real.exp (-t)), dS2Null_mem (exp_mul_neg_exp_neg_ne_one t)⟩)
  rw [← (isOrthogonal_iff_associated.mp hf), hx, hfb, dS2Null_exp_neg_exp]
  simp [associated_η_apply]

include hf in
/-- The lead time of a shock in a general frame: let `f` be an
orthochronous isometry of `(ℝ³, η)` with `f Y_b = |Y_b| e₁` (it exists for `η Y_b > 0`,
`exists_orthochronous_eq_smul_single`; the theorem does not assume `η Y_b > 0`, which follows
from the single shock with `η Y_a > 0`), so that the observer's pre-shock worldline is
`φ⁻¹(G₀)` (`associated_η_symm_diffeomorphOfIsOrthogonal_observer`). Let the pulse be a single
shock, `f Y_a = f Y_b + g q Q(v̄)` with `g q > 0` and `v̄ < 0`, with `η Y_a > 0`, and let the
antipodal boundary be `φ⁻¹(S)`, the south boundary of `f Y_a` carried back. If `φ⁻¹(G₀)` meets the
zero set of `Y_a` at `t_H` and `t_*` is its last time of signalling to the antipodal boundary, then
`tanh (t_H − t_*) = 2r/(1 + r²)` with `r = |Y_a|/|Y_b| = 𝒮_a/𝒮_b`, that is `t_H − t_* = Δ`. -/
lemma tanh_sub_eq_of_shock_frame {Yb Ya : Fin 3 → ℝ}
    (horth : associated η (f (Pi.single 0 1)) (Pi.single 0 1) < 0)
    (hfb : f Yb = √(η Yb) • Pi.single 1 1) {g q v : ℝ} (hgq : 0 < g * q) (hv : v < 0)
    (hfa : f Ya = f Yb + (g * q) • nullCharge v) (hYa : 0 < η Ya) {tH tS : ℝ}
    (hH : associated η Ya ((pseudosphere.diffeomorphOfIsOrthogonal 2 f hf).symm
      ⟨dS2Null (Real.exp tH) (-Real.exp (-tH)), dS2Null_mem (exp_mul_neg_exp_neg_ne_one tH)⟩ :
        Fin 3 → ℝ) = 0)
    (hS : ∀ t, (letI := negMetric (𝓡 2) dS₂;
      ∃ p ∈ (pseudosphere.diffeomorphOfIsOrthogonal 2 f hf).symm '' southBoundary (f Ya) v,
      ambientTime.coneStructure.CausalLE ((pseudosphere.diffeomorphOfIsOrthogonal 2 f hf).symm
        ⟨dS2Null (Real.exp t) (-Real.exp (-t)), dS2Null_mem (exp_mul_neg_exp_neg_ne_one t)⟩) p) ↔
          t < tS) :
    Real.tanh (tH - tS) = 2 * (√(η Ya) / √(η Yb)) / (1 + (√(η Ya) / √(η Yb)) ^ 2) := by
  have hfo := isOrthogonal_iff_associated.mp hf
  have hYe : f Ya = √(η Yb) • Pi.single 1 1 + (g * q) • nullCharge v := by rw [hfa, hfb]
  have hηY : η (f Ya) = η Ya := by
    rw [← associated_eq_self_apply ℝ η (f Ya), ← associated_eq_self_apply ℝ η Ya]
    exact hfo Ya Ya
  have h0 : f Ya 0 = g * q * ((1 + v ^ 2) / 2) := by rw [hYe]; simp [nullCharge]
  have h1 : f Ya 1 = √(η Yb) + g * q * v := by rw [hYe]; simp [nullCharge]
  have h2 : f Ya 2 = g * q * ((1 - v ^ 2) / 2) := by rw [hYe]; simp [nullCharge]
  have hηe : η (f Ya) = √(η Yb) * (√(η Yb) + 2 * (g * q) * v) := by
    rw [η_apply, h0, h1, h2]
    ring
  have hY : 0 < η (f Ya) := hηY ▸ hYa
  have hgqv : g * q * v < 0 := mul_neg_of_pos_of_neg hgq hv
  have hpos : 0 < √(η Yb) + 2 * (g * q) * v :=
    pos_of_mul_pos_right (hηe ▸ hY) (Real.sqrt_nonneg _)
  have hY1 : 0 < f Ya 1 := by
    rw [h1]
    linarith
  have hY0 : 0 < f Ya 0 := by rw [h0]; positivity
  have hshock : η (f Ya - √(η Yb) • Pi.single 1 1) = 0 := by
    rw [hYe, add_sub_cancel_left, QuadraticMap.map_smul, η_nullCharge, smul_zero]
  have hG (t : ℝ) : ((pseudosphere.diffeomorphOfIsOrthogonal 2 f hf
      ((pseudosphere.diffeomorphOfIsOrthogonal 2 f hf).symm ⟨dS2Null (Real.exp t)
        (-Real.exp (-t)), dS2Null_mem (exp_mul_neg_exp_neg_ne_one t)⟩)) : Fin 3 → ℝ) =
        dS2Null (Real.exp t) (-Real.exp (-t)) := by
    rw [Diffeomorph.apply_symm_apply]
  have hH' : associated η (f Ya) ![Real.sinh tH, 0, Real.cosh tH] = 0 := by
    rw [← dS2Null_exp_neg_exp, ← hG tH, pseudosphere.coe_diffeomorphOfIsOrthogonal_apply, hfo]
    exact hH
  have hcausal (a b : dS₂) := (causalLE_diffeomorphOfIsOrthogonal_iff hf horth (p := a) (q := b)).1
  have hS' (t : ℝ) : (letI := negMetric (𝓡 2) dS₂;
      ∃ p ∈ southBoundary (f Ya) v, ambientTime.coneStructure.CausalLE
      ⟨dS2Null (Real.exp t) (-Real.exp (-t)), dS2Null_mem (exp_mul_neg_exp_neg_ne_one t)⟩ p) ↔
        t < tS := by
    rw [← hS t]
    constructor
    · rintro ⟨p, hp, hpt⟩
      refine ⟨(pseudosphere.diffeomorphOfIsOrthogonal 2 f hf).symm p, ⟨p, hp, rfl⟩, ?_⟩
      rw [← hcausal, Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]
      exact hpt
    · rintro ⟨_, ⟨p, hp, rfl⟩, hpt⟩
      refine ⟨p, hp, ?_⟩
      rw [← hcausal, Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply] at hpt
      exact hpt
  have hα : 0 < f Ya 0 + f Ya 2 := by
    rw [h0, h2]
    linarith
  have hβ : 0 < f Ya 0 - f Ya 2 := by
    rw [h0, h2]
    nlinarith [mul_pos hgq (pow_pos (neg_pos.mpr hv) 2)]
  rw [← hηY]
  exact tanh_sub_eq_of_shock hY0 hY1 hY (hv.trans (zeroCurveRoot_pos_lt hα hβ hY1 hY).1) hshock
    hH' hS'

end Frame

end

end PseudoRiemannian.JT
