/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Relativity.General.PpWave.EinsteinScalar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A coordinate system for massless scalar waves of class C²

Write `H = -B'(u) ‖x‖²`.

## i. Overview

Translating `v` by `B(u) ‖x‖² / 2` cancels the `du²` term against
the differential of the translation. The resulting metric has the regularity of `B`, one
derivative more than the displayed profile. We compute its connection and Ricci tensor
directly so no third derivative of the coordinate transformation is used.

## ii. Key results

* `form_shift` identifies the metric as the pullback under the global coordinate translation.
* `ricci_primitive` gives `Ric = n B' du ⊗ du`.
* `exists_isEinsteinScalarSolution` takes `B' = κ f'² / n` for every `C²` scalar profile.

## iii. Table of contents

- A. A coordinate system for massless scalar waves of class C²

## iv. References

* `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`
-/

/-!
## A. A coordinate system for massless scalar waves of class C²
-/

open Bundle NormedSpace CovariantDerivative PseudoInnerProductSpace Module ContinuousLinearMap
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace PseudoRiemannian.PpWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : ℝ → ℝ} {r : ℕ∞ω}

local notation "W" => ℝ × ℝ × E
local notation "𝓙" => 𝓘(ℝ, W)
local notation "K" => constField ((0, 1, 0) : W)
local notation "πu" => ContinuousLinearMap.fst ℝ ℝ (ℝ × E)
local notation "πv" => ContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℝ E)
  (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))
local notation "πx" => ContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ E)
  (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))

@[expose] public section

/-- The translation from the primitive coordinates back to Brinkmann coordinates. -/
def shift (B : ℝ → ℝ) (p : W) : W := (p.1, p.2.1 + B p.1 * ‖p.2.2‖ ^ 2 * 2⁻¹, p.2.2)

omit [InnerProductSpace ℝ E] in
/-- The coordinate translation is globally invertible by changing the sign of `B`. -/
lemma shift_neg_shift (B : ℝ → ℝ) (p : W) : shift (-B) (shift B p) = p := by
  simp [shift]

/-- Regularity of the coordinate translation, hence also of its inverse. -/
lemma contDiff_shift (hB : ContDiff ℝ r B) : ContDiff ℝ r (shift (E := E) B) := by
  unfold shift
  have hx : ContDiff ℝ r (fun p : W ↦ ‖p.2.2‖ ^ 2) := (contDiff_norm_sq ℝ).comp (πx).contDiff
  exact (πu).contDiff.prodMk (((πv).contDiff.add
    (((hB.comp (πu).contDiff).mul hx).mul contDiff_const)).prodMk (πx).contDiff)

/-- The pairing after translating the null coordinate. -/
def primitiveForm (B : ℝ → ℝ) (p : W) : W →L[ℝ] W →L[ℝ] ℝ :=
  let α : W →L[ℝ] ℝ := (innerSL ℝ p.2.2).comp πx
  form 0 p + B p.1 • ((πu).smulRight α + α.smulRight πu)

/-- The mixed terms of the metric in primitive coordinates. -/
lemma primitiveForm_apply (p a b : W) :
    primitiveForm B p a b = a.1 * b.2.1 + a.2.1 * b.1 + ⟪a.2.2, b.2.2⟫_ℝ +
      B p.1 * (a.1 * ⟪p.2.2, b.2.2⟫_ℝ + ⟪p.2.2, a.2.2⟫_ℝ * b.1) := by
  have hz : form 0 p a b = a.1 * b.2.1 + a.2.1 * b.1 + ⟪a.2.2, b.2.2⟫_ℝ := by
    rw [form_apply, Pi.zero_apply, zero_mul, add_zero]
  rw [← hz]
  rfl

/-- The exact pullback identity. Only the first derivative of the primitive enters. -/
lemma form_shift (p a b : W) (hB : DifferentiableAt ℝ B p.1) :
    form (fun z ↦ -deriv B z.1 * ‖z.2‖ ^ 2) (shift B p)
      (fderiv ℝ (shift B) p a) (fderiv ℝ (shift B) p b) = primitiveForm B p a b := by
  have hb := hB.hasDerivAt.comp_hasFDerivAt p (πu).hasFDerivAt
  have ht := (hb.mul (πx).hasFDerivAt.norm_sq).mul_const (2 : ℝ)⁻¹
  have hd := (πu).hasFDerivAt.prodMk (((πv).hasFDerivAt.add ht).prodMk (πx).hasFDerivAt)
  have he := hd.fderiv
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, comp_apply, coe_fst',
    coe_snd'] at he
  unfold shift
  rw [form_apply, primitiveForm_apply, he]
  simp [two_smul]
  ring

/-- Symmetry of the primitive pairing. -/
lemma primitiveForm_comm (p a b : W) : primitiveForm B p a b = primitiveForm B p b a := by
  rw [primitiveForm_apply, primitiveForm_apply, real_inner_comm a.2.2 b.2.2]
  ring

/-- The null cross term keeps the primitive pairing nondegenerate. -/
lemma primitiveForm_nondegenerate (p a : W)
    (ha : ∀ b, primitiveForm B p a b = 0) : a = 0 := by
  have hu : a.1 = 0 := by simpa [primitiveForm_apply] using ha (0, 1, 0)
  have hx : a.2.2 = 0 := by simpa [primitiveForm_apply, hu] using ha (0, 0, a.2.2)
  have hv : a.2.1 = 0 := by simpa [primitiveForm_apply, hu, hx] using ha (1, 0, 0)
  exact Prod.ext hu (Prod.ext hv hx)

variable [FiniteDimensional ℝ E]

/-- Regularity is measured on the primitive itself. -/
lemma contDiff_primitiveForm (hB : ContDiff ℝ r B) :
    let _ : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) :=
      toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ)
    let _ : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] ℝ) :=
      toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ) (𝕜' := ℝ)
    ContDiff ℝ r (primitiveForm (E := E) B) := by
  let : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) :=
      toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ)
  let : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] ℝ) :=
      toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ) (𝕜' := ℝ)
  refine (contDiff_clm_apply_iff (𝕜 := ℝ) (n := r) (D := W) (E := W)
    (F := W →L[ℝ] ℝ) (f := primitiveForm (E := E) B)).mpr fun a ↦ ?_
  refine (contDiff_clm_apply_iff (𝕜 := ℝ) (n := r) (D := W) (E := W)
    (F := ℝ) (f := fun p ↦ primitiveForm B p a)).mpr fun b ↦ ?_
  simp_rw [primitiveForm_apply]
  have hb : ContDiff ℝ r (fun p : W ↦ B p.1) := hB.comp (πu).contDiff
  have hx (x : E) : ContDiff ℝ r (fun p : W ↦ ⟪p.2.2, x⟫_ℝ) :=
    (πx).contDiff.inner ℝ contDiff_const
  exact contDiff_const.add
    (hb.mul ((contDiff_const.mul (hx _)).add ((hx _).mul contDiff_const)))

/-- The same pp-wave in coordinates with a mixed `du dx` term. -/
def primitiveMetric (hB : ContDiff ℝ r B) :
    ContMDiffPseudoRiemannianMetric 𝓙 r W (TangentSpace 𝓙 : W → Type _) :=
  .ofContDiff (primitiveForm B) primitiveForm_comm primitiveForm_nondegenerate
    (contDiff_primitiveForm hB)

/-- Evaluation of the translated bundle metric. -/
lemma inner_primitiveMetric (hB : ContDiff ℝ r B) :
    letI := (primitiveMetric (E := E) hB).toPseudoInnerProductSpace
    ∀ (p : W) (a b : TangentSpace 𝓙 p),
      pseudoInner ℝ a b = primitiveForm B p (fromTangentSpace p a) (fromTangentSpace p b) :=
  fun _ _ _ ↦ rfl

/-- The primitive metric has the same index as the unshifted metric at the origin. -/
lemma index_primitiveMetric (hB : ContDiff ℝ r B) (p : W) :
    letI := (primitiveMetric (E := E) hB).toPseudoInnerProductSpace
    PseudoRiemannian.index 𝓙 p = 1 := by
  let _ := (primitiveMetric (E := E) hB).toPseudoInnerProductSpace
  have h0 : ContDiff ℝ r (fun _ : ℝ × E ↦ (0 : ℝ)) := contDiff_const
  rw [index_eq_of_preconnectedSpace r p (0 : W)]
  refine Eq.trans ?_ (index_metric h0 (0 : W))
  apply congrArg sigNeg
  refine QuadraticMap.ext fun v ↦ ?_
  rw [toQuadraticForm_apply, toQuadraticForm_apply, inner_primitiveMetric hB, inner_metric h0]
  simp [primitiveForm_apply, form_apply]

/-- First differential of the metric in primitive coordinates. -/
lemma fderiv_primitiveForm (hB : ContDiff ℝ 1 B) (p a b c : W) :
    fderiv ℝ (primitiveForm B) p a b c =
      deriv B p.1 * a.1 * (b.1 * ⟪p.2.2, c.2.2⟫_ℝ + ⟪p.2.2, b.2.2⟫_ℝ * c.1) +
        B p.1 * (b.1 * ⟪a.2.2, c.2.2⟫_ℝ + ⟪a.2.2, b.2.2⟫_ℝ * c.1) := by
  let : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) :=
    toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ)
  let : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] ℝ) :=
    toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ) (𝕜' := ℝ)
  let L : W →L[ℝ] ℝ := b.1 • (innerSL ℝ c.2.2).comp πx + c.1 • (innerSL ℝ b.2.2).comp πx
  have he : (fun y ↦ primitiveForm B y b c) = fun y ↦
      (b.1 * c.2.1 + b.2.1 * c.1 + ⟪b.2.2, c.2.2⟫_ℝ) + B y.1 * L y := by
    funext y
    simp only [primitiveForm_apply, L, add_apply, smul_apply, comp_apply, coe_snd',
      innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm c.2.2 y.2.2, real_inner_comm b.2.2 y.2.2, mul_comm c.1]
  have hb := (hB.differentiable one_ne_zero p.1).hasDerivAt.comp_hasFDerivAt p
    (πu).hasFDerivAt
  have hd := ((hb.mul L.hasFDerivAt).const_add
    (b.1 * c.2.1 + b.2.1 * c.1 + ⟪b.2.2, c.2.2⟫_ℝ)).fderiv
  simp only [Pi.mul_apply, Function.comp_apply] at hd
  rw [fderiv_apply₂ ((contDiff_primitiveForm (E := E) hB).differentiable one_ne_zero p), he, hd]
  simp only [L, add_apply, smul_apply, comp_apply, coe_snd', coe_fst',
    innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm c.2.2 a.2.2, real_inner_comm b.2.2 a.2.2,
    real_inner_comm c.2.2 p.2.2, real_inner_comm b.2.2 p.2.2]
  ring

/-- In primitive coordinates the longitudinal derivative of the coefficient occurs only in
the `uu` entry. -/
lemma christoffel_primitiveForm (hB : ContDiff ℝ 1 B) (p a b : W) :
    christoffel (primitiveForm B) p a b =
      (0, B p.1 * ⟪a.2.2, b.2.2⟫_ℝ - B p.1 * deriv B p.1 * (a.1 * b.1) * ‖p.2.2‖ ^ 2,
        (deriv B p.1 * (a.1 * b.1)) • p.2.2) := by
  have hi := isInvertible_of_nondegenerate (primitiveForm_nondegenerate (B := B) p)
  refine hi.injective (ContinuousLinearMap.ext fun c ↦ ?_)
  rw [apply_christoffel hi, fderiv_primitiveForm hB, fderiv_primitiveForm hB,
    fderiv_primitiveForm hB, primitiveForm_apply]
  simp only [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm c.2.2 a.2.2, real_inner_comm c.2.2 b.2.2, real_inner_comm b.2.2 a.2.2]
  ring

/-- The derivative of the primitive Christoffel symbols requires at most `B''`. -/
lemma fderiv_christoffel_primitiveForm (hB : ContDiff ℝ 2 B) (p c a b : W) :
    fderiv ℝ (christoffel (primitiveForm B)) p c a b =
      (0, deriv B p.1 * c.1 * ⟪a.2.2, b.2.2⟫_ℝ -
        ((B p.1 * deriv (deriv B) p.1 + deriv B p.1 * deriv B p.1) * c.1 *
          (a.1 * b.1) * ‖p.2.2‖ ^ 2 +
          B p.1 * deriv B p.1 * (a.1 * b.1) * (2 * ⟪p.2.2, c.2.2⟫_ℝ)),
        (deriv B p.1 * (a.1 * b.1)) • c.2.2 +
          (deriv (deriv B) p.1 * c.1 * (a.1 * b.1)) • p.2.2) := by
  let : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) :=
    toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ)
  let : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] ℝ) :=
    toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ) (𝕜' := ℝ)
  have hΓ : ContDiff ℝ 1 (christoffel (primitiveForm (E := E) B)) :=
    contDiffOn_univ.mp (contDiffOn_christoffel isOpen_univ
      ((contDiff_primitiveForm (E := E) hB).of_le (by norm_num)).contDiffOn
      fun x _ ↦ isInvertible_of_nondegenerate (primitiveForm_nondegenerate x))
  have hb := (hB.differentiable two_ne_zero p.1).hasDerivAt.comp_hasFDerivAt p
    (πu).hasFDerivAt
  have hd := (hB.differentiable_deriv_two p.1).hasDerivAt.comp_hasFDerivAt p
    (πu).hasFDerivAt
  have hv := (hb.mul_const ⟪a.2.2, b.2.2⟫_ℝ).sub
    (((hb.mul hd).mul_const (a.1 * b.1)).mul (πx).hasFDerivAt.norm_sq)
  have hx := (hd.mul_const (a.1 * b.1)).fun_smul (πx).hasFDerivAt
  have he := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).prodMk (hv.prodMk hx)
  rw [fderiv_christoffel_apply (hΓ.differentiable one_ne_zero p)]
  simp_rw [christoffel_primitiveForm (hB.of_le one_le_two)]
  have hdΓ := he.fderiv
  simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, comp_apply,
    coe_snd'] at hdΓ
  rw [hdΓ]
  simp [two_smul]
  constructor
  · ring
  · rw [mul_comm (a.1 * b.1)]

/-- The trace of the transverse curvature operator is `n B'`. -/
lemma ricci_primitive (hB : ContDiff ℝ 2 B) (p : W) :
    letI := (primitiveMetric (E := E) hB).toPseudoInnerProductSpace
    (pseudoLeviCivitaConnection 𝓙 W).ricci p =
      (deriv B p.1 * finrank ℝ E) •
        (mvfderiv 𝓙 Prod.fst p).smulRight (mvfderiv 𝓙 Prod.fst p) := by
  let _ := (primitiveMetric (E := E) hB).toPseudoInnerProductSpace
  have hc := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := W) 𝓙
  have h (a b : W) : (pseudoLeviCivitaConnection 𝓙 W).ricci p (constField a p)
      (constField b p) = deriv B p.1 * finrank ℝ E * (a.1 * b.1) := by
    rw [constField, constField, hc.ricci_eq_trace (inner_primitiveMetric hB),
      ← map_sub, ← map_add, ← map_sub]
    refine (trace_eq_transverse _ ((deriv B p.1 * (a.1 * b.1)) • LinearMap.id) ?_ ?_ ?_).trans ?_
    · intro s
      simp [fderiv_christoffel_primitiveForm hB, christoffel_primitiveForm (hB.of_le one_le_two)]
    · intro s
      simp [fderiv_christoffel_primitiveForm hB, christoffel_primitiveForm (hB.of_le one_le_two)]
    · intro z
      simp [fderiv_christoffel_primitiveForm hB, christoffel_primitiveForm (hB.of_le one_le_two)]
    · rw [map_smul, LinearMap.trace_id, smul_eq_mul]
      ring
  refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ?_
  simpa only [constField, ContinuousLinearEquiv.symm_apply_apply, smul_apply, smulRight_apply,
    smul_eq_mul, mvfderiv_fst] using h (fromTangentSpace p a) (fromTangentSpace p b)

/-- A primitive with the prescribed derivative gives the coupled solution. -/
lemma isEinsteinScalarSolution_primitive (hB : ContDiff ℝ 2 B) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {κ : ℝ} (hd : ∀ u, deriv B u * finrank ℝ E = κ * deriv f u ^ 2) :
    letI := (primitiveMetric (E := E) hB).toPseudoInnerProductSpace
    IsEinsteinScalarSolution 𝓙 W 0 κ (f ∘ Prod.fst) (fun _ ↦ 0) := by
  let _ := (primitiveMetric (E := E) hB).toPseudoInnerProductSpace
  refine (isEinsteinScalarSolution_iff_of_ricci ?_ ?_ _ (ricci_primitive hB) hf κ).mpr
    (fun p ↦ hd p.1)
  · intro p
    refine gradient_eq_iff.mpr fun w ↦ ?_
    rw [inner_primitiveMetric hB, primitiveForm_apply, mvfderiv_fst]
    simp [constField]
  · intro p
    have hc := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := W) 𝓙
    have hK := (TangentBundle.mdifferentiableAt_section_model_space_iff
      (Y := K) (x := p)).mpr (by simp [constField])
    refine ContinuousLinearMap.ext fun a ↦ (fromTangentSpace (𝕜 := ℝ) p).injective ?_
    rw [hc.fromTangentSpace_apply (inner_primitiveMetric hB) hK,
      christoffel_primitiveForm (hB.of_le one_le_two)]
    simp [constField]

variable (E) in
/-- Every `C²` profile with nonzero derivative somewhere gives a global Lorentzian solution
in both signature conventions with nonzero differential somewhere. The pullback gives the profile
even when the original coordinates only display a `C¹` field of forms. -/
lemma exists_isEinsteinScalarSolution [Nontrivial E]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hn : ∃ t, deriv f t ≠ 0) (κ : ℝ) :
    ∃ (B : ℝ → ℝ) (hB : ContDiff ℝ 2 B),
      (∀ p a b : W, form (fun z ↦ -κ / finrank ℝ E * deriv f z.1 ^ 2 * ‖z.2‖ ^ 2)
        (shift B p) (fderiv ℝ (shift B) p a) (fderiv ℝ (shift B) p b) =
          primitiveForm B p a b) ∧
      (letI := (primitiveMetric (E := E) hB).toPseudoInnerProductSpace
       (∀ p : W, PseudoRiemannian.index 𝓙 p = 1) ∧
       IsEinsteinScalarSolution 𝓙 W 0 κ (f ∘ Prod.fst) (fun _ ↦ 0) ∧
       (letI := negMetric 𝓙 W
        IsLorentzian 𝓙 W ∧ IsEinsteinScalarSolution 𝓙 W 0 κ (f ∘ Prod.fst) (fun _ ↦ 0))) ∧
      ∃ p : W, mvfderiv 𝓙 (f ∘ Prod.fst) p ≠ 0 := by
  let g := fun t ↦ κ / finrank ℝ E * deriv f t ^ 2
  have hg : ContDiff ℝ 1 g := contDiff_const.mul (hf.deriv'.pow 2)
  let A := fun u ↦ ∫ t in (0 : ℝ)..u, g t
  have hd (u : ℝ) : HasDerivAt A (g u) u :=
    (hg.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt
  have he : deriv A = g := funext fun u ↦ (hd u).deriv
  have ha : ContDiff ℝ 2 A := by
    rw [← one_add_one_eq_two, contDiff_succ_iff_deriv, he]
    exact ⟨fun u ↦ (hd u).differentiableAt, by simp, hg⟩
  refine ⟨A, ha, ?_, ?_, ?_⟩
  · intro p a b
    have hs := form_shift p a b (hd p.1).differentiableAt
    simpa only [he, g, neg_div, neg_mul] using hs
  · let _ := (primitiveMetric (E := E) ha).toPseudoInnerProductSpace
    have hs : IsEinsteinScalarSolution 𝓙 W 0 κ (f ∘ Prod.fst) (fun _ ↦ 0) := by
      refine isEinsteinScalarSolution_primitive ha hf fun u ↦ ?_
      have hdim : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
      rw [he]
      dsimp [g]
      rw [mul_right_comm, div_mul_cancel₀ _ hdim]
    have hi := index_primitiveMetric (E := E) ha
    refine ⟨hi, hs, isLorentzian_negMetric_iff.mpr hi, ?_⟩
    exact (isEinsteinScalarSolution_rescaleMetric_iff (-1) 0 κ (f ∘ Prod.fst)
      (fun _ ↦ 0)).mpr (by simpa only [mul_zero] using hs)
  · obtain ⟨u, hu⟩ := hn
    exact ⟨(u, 0, 0), mvfderiv_ne_zero _ hu⟩

end

end PseudoRiemannian.PpWave
