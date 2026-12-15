/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.Transformation

/-!
# Cotton curvature and the obstruction in dimension three

We use the convention `C(u,v,w) = (∇ᵤP)(v,w) - (∇ᵥP)(u,w)`.

## i. Overview

The alternating derivative of the Hessian is curvature applied to the gradient.
This accounts for the Weyl term in the conformal change of Cotton.

## ii. Key results

* `homBundle_bilin_sub_apply`
* `cotton_eq_zero_of_eventually_curvatureTensor_eq_zero`
* `IsPseudoLeviCivitaConnection.cotton_exp_two_mul`
* `IsPseudoLeviCivitaConnection.cotton_eq_zero_of_conformal_flat`

## iii. Table of contents

- A. Cotton curvature and the obstruction in dimension three

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.Transformation`
-/

/-!
## A. Cotton curvature and the obstruction in dimension three
-/

public section

open Bundle FiberBundle Filter Module PseudoInnerProductSpace PseudoRiemannian
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {φ : M → ℝ} {x : M}

/-- A field of bilinear forms as a section of the iterated hom bundle. -/
local notation "TB% " B => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (B y)

/-- The connection induced on covariant two-tensors. -/
local notation "∇₂" d =>
  CovariantDerivative.homBundle d (CovariantDerivative.homBundle d (trivial I M ℝ))

section Bilinear

variable [IsManifold I 2 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

omit [T2Space M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- Subtraction of differentiable covariant two-tensors commutes with the induced
connection. -/
lemma homBundle_bilin_sub_apply
    {A B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hA : MDiffAt (TB% A) x) (hB : MDiffAt (TB% B) x) (u v w : TangentSpace I x) :
    (∇₂ cov) (A - B) x u v w = (∇₂ cov) A x u v w - (∇₂ cov) B x u v w := by
  have he : A - B + B = A := by
    funext y
    ext a b
    exact sub_add_cancel (A y a b) (B y a b)
  have h := (∇₂ cov).isCovariantDerivativeOnUniv.add (mdifferentiableAt_sub_section hA hB) hB
  rw [he] at h
  rw [h]
  exact (add_sub_cancel_right ((∇₂ cov) (A - B) x u v w) ((∇₂ cov) B x u v w)).symm

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

omit [T2Space M] in
/-- A metric connection differentiates a multiple of the metric in its scalar
coefficient. This version allows a further differentiable bilinear summand. -/
lemma IsPseudoMetricCompatible.homBundle_bilin_add_smul_metric_apply
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hc : cov.IsPseudoMetricCompatible)
    {A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hA : MDiffAt (TB% A) x) {q : M → ℝ} (hq : MDiffAt q x)
    (u v w : TangentSpace I x) :
    (∇₂ cov) (fun y ↦ A y + q y • pseudoInnerSL) x u v w =
      (∇₂ cov) A x u v w + mvfderiv I q x u * pseudoInner ℝ v w := by
  let g : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun _ ↦ pseudoInnerSL
  have hg : MDiffAt (TB% g) x := mdifferentiableAt_pseudoInnerSL (I := I) x
  have h := (∇₂ cov).isCovariantDerivativeOnUniv
  have hl := h.leibniz hg hq
  have hg₀ : (∇₂ cov) g x = 0 := hc.homBundle_pseudoInnerSL x
  rw [hg₀] at hl
  have he := h.add hA (hq.smul_section hg)
  rw [hl] at he
  refine (congrArg (fun L ↦ L u v w) he).trans ?_
  simp only [add_apply, smul_apply, zero_apply, smul_zero, zero_add,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rfl

end Bilinear

section Definition

variable [IsManifold I 2 M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

/-- The Schouten field in the continuous hom bundle. Its underlying bilinear form is
the algebraic Schouten projection of curvature. -/
@[expose] noncomputable def schouten (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ((finrank ℝ E : ℝ) - 2)⁻¹ •
    (cov.ricci x - (cov.scalarCurvature x / (2 * ((finrank ℝ E : ℝ) - 1))) • pseudoInnerSL)

/-- Forgetting continuity recovers the Schouten projection. -/
lemma toLinearMap₁₂_schouten (x : M) :
    (cov.schouten x).toLinearMap₁₂ = metricForm.schouten toBilinForm_nondegenerate
      ((cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)) := by
  rw [LinearMap.BilinForm.schouten_apply, ← cov.scalarCurvature_eq, ← cov.toLinearMap₁₂_ricci]
  rfl

/-- Cotton curvature is the alternating covariant derivative of Schouten. -/
@[expose] noncomputable def cotton (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := by
  letI : IsNormableSpace ℝ (TangentSpace I x) := isNormableSpace_of_finiteDimensional
  exact (∇₂ cov) cov.schouten x - ((∇₂ cov) cov.schouten x).flip

/-- The first two indices of Cotton alternate. -/
lemma cotton_apply (x : M) (u v w : TangentSpace I x) :
    cov.cotton x u v w =
      (∇₂ cov) cov.schouten x u v w - (∇₂ cov) cov.schouten x v u w :=
  rfl

end Definition

section Hessian

variable [IsManifold I 3 M]
  {cov D : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative cov 1]

/-- Ricci commutation for third derivatives of a scalar, with the last index lowered. -/
lemma IsPseudoLeviCivitaConnection.homBundle_hessian_sub_swap
    (hc : cov.IsPseudoLeviCivitaConnection) (hφ : ContMDiff I 𝓘(ℝ) 3 φ)
    (x : M) (u v w : TangentSpace I x) :
    (∇₂ cov) (cov.hessian (trivial I M ℝ) φ) x u v w -
      (∇₂ cov) (cov.hessian (trivial I M ℝ) φ) x v u w =
        -mvfderiv I φ x (cov.curvatureTensor x u v w) := by
  have hφ₂ : ContMDiff I 𝓘(ℝ) 2 φ := hφ.of_le (by norm_num)
  have hg : CMDiffAt 2 (T% (gradient I φ)) x := (hφ x).gradient (n := 2)
  have hh : MDiffAt (TB% (cov.hessian (trivial I M ℝ) φ)) x := by
    have : IsManifold I (1 + 1 + 1) M := by norm_num; infer_instance
    exact (cov.contMDiff_hessian_trivial (n := 1) (by norm_num)
      (hφ.of_le (by norm_num)) x).mdifferentiableAt one_ne_zero
  have he : cov (gradient I φ) =
      fun y ↦ (sharpL (TangentSpace I y)).comp (cov.hessian (trivial I M ℝ) φ y) :=
    funext fun y ↦ hc.isPseudoMetricCompatible.cov_gradient (hφ₂ y)
  have hd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (cov (gradient I φ) y)) x := by
    rw [he]
    exact mdifferentiableAt_sharpL_comp hh
  have hu := mdifferentiableAt_extend I E u
  have hv := mdifferentiableAt_extend I E v
  have h := cov.hessian_sub_hessian_eq_curvature_sub_torsion cov (gradient I φ) hd hu hv
  rw [← cov.curvatureTensor_apply hu hv hg, hc.torsion] at h
  simp only [extend_apply_self, Pi.zero_apply, zero_apply, map_zero, sub_zero] at h
  rw [hessian, he] at h
  have k := congrArg (fun z ↦ pseudoInner ℝ z w) h
  rw [pseudoInner_sub_left, hc.isPseudoMetricCompatible.homBundle_sharpL_comp hh,
    hc.isPseudoMetricCompatible.homBundle_sharpL_comp hh, pseudoInner_sharpL_left,
    pseudoInner_sharpL_left, hc.isPseudoMetricCompatible.inner_curvatureTensor,
    inner_gradient_left] at k
  exact k

omit [T2Space M] [ContMDiffCovariantDerivative cov 1] in
/-- The derivative of the half squared length of a gradient is the Hessian paired
with that gradient, with no restriction on the causal character of the gradient. -/
lemma IsPseudoMetricCompatible.mvfderiv_half_gradient_sq
    (hc : cov.IsPseudoMetricCompatible) (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ pseudoInner ℝ (gradient I φ y) (gradient I φ y) * (2 : ℝ)⁻¹) x u =
      cov.hessian (trivial I M ℝ) φ x u (gradient I φ x) := by
  have hU := hφ.mdifferentiableAt_gradient
  have h := hc.mvfderiv_inner_eq (extend E u) hU hU
  simp only [extend_apply_self] at h
  rw [real_pseudoInner_comm (cov (gradient I φ) x u) (gradient I φ x)] at h
  rw [mvfderiv_fun_mul (hU.pseudoInner_bundle hU) mdifferentiableAt_const, mvfderiv_const,
    add_apply, smul_apply, smul_apply, h, hc.hessian_eq_inner_cov_gradient hφ]
  simp only [zero_apply, smul_eq_mul]
  ring

/-- Differentiating the Schouten correction. The derivative of the metric square
contributes the Hessian evaluated on the gradient. -/
lemma IsPseudoMetricCompatible.homBundle_schoutenCorrection
    (hc : cov.IsPseudoMetricCompatible) (hφ : ContMDiff I 𝓘(ℝ) 3 φ)
    (x : M) (u v w : TangentSpace I x) :
    (∇₂ cov) (fun y ↦ schoutenCorrection (mvfderiv I φ y)
        (cov.hessian (trivial I M ℝ) φ y)) x u v w =
      (∇₂ cov) (cov.hessian (trivial I M ℝ) φ) x u v w -
        (cov.hessian (trivial I M ℝ) φ x u v * mvfderiv I φ x w +
          mvfderiv I φ x v * cov.hessian (trivial I M ℝ) φ x u w) +
        cov.hessian (trivial I M ℝ) φ x u (gradient I φ x) * pseudoInner ℝ v w := by
  let a := mvfderiv I φ
  let H : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    cov.hessian (trivial I M ℝ) φ
  let U := gradient I φ
  let q := fun y ↦ pseudoInner ℝ (U y) (U y) * (2 : ℝ)⁻¹
  let B := fun y ↦ (a y).smulRight (a y)
  have h₂ : CMDiffAt 2 φ x := (hφ x).of_le (by norm_num)
  have ha : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (a y)) x :=
    (contMDiffAt_trivial (n := 1) h₂).mdifferentiableAt one_ne_zero
  have hB : MDiffAt (TB% B) x := ha.smulRight_bundle ha
  have hH : MDiffAt (TB% H) x := by
    have : IsManifold I (1 + 1 + 1) M := by norm_num; infer_instance
    exact (cov.contMDiff_hessian_trivial (n := 1) (by norm_num)
      (hφ.of_le (by norm_num)) x).mdifferentiableAt one_ne_zero
  have hU : MDiffAt (T% U) x := h₂.mdifferentiableAt_gradient
  have hq : MDiffAt q x := (hU.pseudoInner_bundle hU).mul mdifferentiableAt_const
  have he : (fun y ↦ schoutenCorrection (mvfderiv I φ y)
      (cov.hessian (trivial I M ℝ) φ y)) =
      (fun y ↦ (H - B) y + q y • pseudoInnerSL) := by
    funext y
    have hi : q y = a y (sharpL _ (a y)) / 2 := by
      simp only [q, U, inner_gradient_left, div_eq_mul_inv]
      rfl
    rw [hi]
    rfl
  have hd : mvfderiv I q x u = H x u (U x) := hc.mvfderiv_half_gradient_sq h₂ u
  have hb : (∇₂ cov) B x u = (H x u).smulRight (a x) + (a x).smulRight (H x u) :=
    cov.homBundle_smulRight (cov.homBundle (trivial I M ℝ)) ha ha u
  have hsub : MDiffAt (TB% (H - B)) x := mdifferentiableAt_sub_section hH hB
  have hsum := hc.homBundle_bilin_add_smul_metric_apply hsub hq u v w
  rw [cov.homBundle_bilin_sub_apply hH hB, hd, hb] at hsum
  rw [he]
  exact hsum

end Hessian

section Transformation

variable [IsManifold I 4 M]
  {cov D : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative cov 2] [ContMDiffCovariantDerivative D 2]

variable (cov) in
/-- The Schouten field of a twice differentiable connection is differentiable. -/
lemma mdifferentiableAt_schouten (x : M) : MDiffAt (TB% cov.schouten) x := by
  have hr := (cov.contMDiff_ricci x).mdifferentiableAt one_ne_zero
  have hs : MDiffAt (fun y ↦ cov.scalarCurvature y / (2 * ((finrank ℝ E : ℝ) - 1))) x := by
    simp only [div_eq_mul_inv]
    exact (cov.mdifferentiableAt_scalarCurvature x).mul mdifferentiableAt_const
  have hg := hs.smul_section (mdifferentiableAt_pseudoInnerSL (I := I) x)
  exact (mdifferentiableAt_const (c := ((finrank ℝ E : ℝ) - 2)⁻¹)).smul_section
    (mdifferentiableAt_sub_section hr hg)

/-- The alternating derivative of Schouten vanishes where curvature vanishes locally. -/
lemma cotton_eq_zero_of_eventually_curvatureTensor_eq_zero
    (h : ∀ᶠ y in 𝓝 x, cov.curvatureTensor y = 0) : cov.cotton x = 0 := by
  have hs : ∀ᶠ y in 𝓝 x, cov.schouten y = 0 := by
    filter_upwards [h] with y hy
    ext a b
    have hr := cov.toLinearMap₁₂_schouten y
    rw [hy] at hr
    have hz : (cov.schouten y).toLinearMap₁₂ = 0 := hr.trans (map_zero _)
    exact congrArg (fun B ↦ B a b) hz
  have hd := (∇₂ cov).isCovariantDerivativeOnUniv
  have hz := hd.congr_of_eventuallyEq (cov.mdifferentiableAt_schouten x)
    (mdifferentiableAt_zeroSection ℝ _) univ_mem hs
  ext u v w
  have he : (∇₂ cov) cov.schouten x = 0 := hz.trans hd.zero
  rw [cotton_apply, he]
  simp

/-- The conformal change of Cotton is contraction of the mixed Weyl tensor with `dφ`. -/
lemma IsPseudoLeviCivitaConnection.cotton_exp_two_mul
    (hc : cov.IsPseudoLeviCivitaConnection)
    (hφ : ContMDiff I 𝓘(ℝ) 3 φ)
    (hD : let _h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _)
            (fun _ ↦ (Real.exp_pos _).ne')
            (contMDiff_exp_two_mul (hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)))
          let _ := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
            (fun _ ↦ (Real.exp_pos _).ne')
          D.IsPseudoLeviCivitaConnection) (x : M)
    (h₁ : finrank ℝ E ≠ 1) (h₂ : finrank ℝ E ≠ 2) (u v w : TangentSpace I x) :
    (letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
       (fun _ ↦ (Real.exp_pos _).ne')
     D.cotton x u v w) = cov.cotton x u v w +
      mvfderiv I φ x (metricForm.weyl toBilinForm_nondegenerate
        ((cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)) u v w) := by
  have hf : ContMDiff I 𝓘(ℝ) 2 φ := hφ.of_le (by norm_num)
  have he := hc.difference_exp_two_mul (hf.of_le one_le_two) hD
  have hg := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _)
    (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul hf)
  let P := cov.schouten
  let S := (letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
              (fun y ↦ (Real.exp_pos (2 * φ y)).ne')
            D.schouten)
  let Q := fun y ↦ schoutenCorrection (mvfderiv I φ y) (cov.hessian (trivial I M ℝ) φ y)
  have hP : MDiffAt (TB% P) x := cov.mdifferentiableAt_schouten x
  have hS : MDiffAt (TB% S) x := by
    let _ := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
      (fun _ ↦ (Real.exp_pos _).ne')
    exact D.mdifferentiableAt_schouten x
  have hs : S = P - Q := by
    funext y
    ext a b
    have hk := hc.schouten_exp_two_mul hf hD y h₁ h₂
    have h' := (letI := rescaleBy (TangentSpace I) (fun z ↦ Real.exp (2 * φ z))
                  (fun _ ↦ (Real.exp_pos _).ne')
                D.toLinearMap₁₂_schouten y)
    rw [← h', ← cov.toLinearMap₁₂_schouten] at hk
    exact congrArg (fun B ↦ B a b) hk
  have hq : Q = P - S := by
    rw [hs]
    funext y
    ext a b
    exact (sub_sub_cancel (P y a b) (Q y a b)).symm
  have hQ : MDiffAt (TB% Q) x := by
    rw [hq]
    exact mdifferentiableAt_sub_section hP hS
  have hder (a b : TangentSpace I x) :
      (∇₂ D) S x a b w = (∇₂ cov) P x a b w - (∇₂ cov) Q x a b w -
        S x (weylTerm (mvfderiv I φ x) b a) w - S x b (weylTerm (mvfderiv I φ x) w a) := by
    rw [cov.homBundle_bilin_eq_sub_difference D hS, he, hs,
      cov.homBundle_bilin_sub_apply hP hQ]
  have ha (a b : TangentSpace I x) :
      S x a b = P x a b - Q x a b := by rw [hs]; rfl
  have hk : mvfderiv I φ x (metricForm.weyl toBilinForm_nondegenerate
        ((cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)) u v w) =
      mvfderiv I φ x (cov.curvatureTensor x u v w) -
        (mvfderiv I φ x u * P x v w + pseudoInner ℝ v w * P x u (gradient I φ x) -
          pseudoInner ℝ u w * P x v (gradient I φ x) - mvfderiv I φ x v * P x u w) := by
    rw [LinearMap.BilinForm.weyl_apply, ← cov.toLinearMap₁₂_schouten,
      LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, map_sub]
    congr 1
    rw [← inner_gradient_right φ, ← metricForm_apply,
      LinearMap.BilinForm.apply_kulkarniNomizu_apply]
    simp only [metricForm_apply, inner_gradient_right]
    rfl
  have hd : (letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
                (fun _ ↦ (Real.exp_pos _).ne');
             D.cotton x u v w) = (∇₂ D) S x u v w - (∇₂ D) S x v u w := rfl
  rw [hd, hder, hder, weylTerm_comm _ v u, hk, cotton_apply]
  have hsw := cov.hessian_trivial_symm hc.torsion (hf x) v u
  have hsym : P x v u = P x u v := by
    have h := hc.isPseudoMetricCompatible.isAlgebraicCurvature_curvatureTensor hc.torsion x
    have e := h.schouten_isSymm toBilinForm_nondegenerate toBilinForm_isSymm
    rw [← cov.toLinearMap₁₂_schouten] at e
    exact e.eq v u
  have hC := hc.homBundle_hessian_sub_swap hφ x u v w
  have hq' := hc.isPseudoMetricCompatible.homBundle_schoutenCorrection hφ x
  simp only [Q, hq', weylTerm_apply, map_sub, map_add, map_smul, smul_eq_mul]
  simp only [ha, hsym, Q, schoutenCorrection_apply, hsw, real_pseudoInner_comm u w,
    real_pseudoInner_comm v w, real_pseudoInner_comm u v]
  unfold gradient
  simp only [pseudoInner_sharpL_right]
  unfold P
  linear_combination -hC

/-- In dimension three a flat conformal scale near a point forces Cotton to vanish
there, even in indefinite signature. -/
lemma IsPseudoLeviCivitaConnection.cotton_eq_zero_of_conformal_flat
    (hc : cov.IsPseudoLeviCivitaConnection)
    (hφ : ContMDiff I 𝓘(ℝ) 3 φ)
    (hD : let _h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _)
            (fun _ ↦ (Real.exp_pos _).ne')
            (contMDiff_exp_two_mul (hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)))
          let _ := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
            (fun _ ↦ (Real.exp_pos _).ne')
          D.IsPseudoLeviCivitaConnection) (x : M)
    (hn : finrank ℝ E = 3) (hflat : ∀ᶠ y in 𝓝 x, D.curvatureTensor y = 0) :
    cov.cotton x = 0 := by
  have hf : ContMDiff I 𝓘(ℝ) 2 φ := hφ.of_le (by norm_num)
  have hg := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _)
    (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul hf)
  have hz := (letI := rescaleBy (TangentSpace I) (fun z ↦ Real.exp (2 * φ z))
                (fun _ ↦ (Real.exp_pos _).ne')
              cotton_eq_zero_of_eventually_curvatureTensor_eq_zero hflat)
  have hw := hc.weyl_exp_two_mul hf hD x (by omega)
  rw [hflat.self_of_nhds] at hw
  have hzero : metricForm.weyl toBilinForm_nondegenerate
      ((cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)) = 0 := by
    rw [← hw]
    exact map_zero _
  ext u v w
  have h := hc.cotton_exp_two_mul hφ hD x (by omega) (by omega) u v w
  rw [hz, hzero] at h
  simpa using h.symm

end Transformation
end CovariantDerivative
