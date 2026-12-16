/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.Connection

/-!
# Exact Weyl connections

The difference formula for the Levi-Civita connection uses just the first jet of
the scale.

## i. Overview

It works for a nowhere-zero multiple of either sign and specializes to
the positive multiples `exp (2φ)` and `Ω²` on manifolds with corners.

## ii. Key results

* `mvfderiv_log_abs`
* `pseudoLeviCivitaConnection_exp_two_mul_apply`
* `IsPseudoLeviCivitaConnection.difference_rescaleBy_sq`
* `IsPseudoLeviCivitaConnection.addOneForm_log_abs`

## iii. Table of contents

- A. Exact Weyl connections

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.Connection`
-/

/-!
## A. Exact Weyl connections
-/

public section

open Bundle PseudoInnerProductSpace PseudoRiemannian
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f φ Ω : M → ℝ} {x : M}

/-- The logarithmic derivative, valid for either sign of the scale. -/
lemma mvfderiv_log_abs (hΩ : MDiffAt Ω x) (h : Ω x ≠ 0) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ Real.log |Ω y|) x u = (Ω x)⁻¹ * mvfderiv I Ω x u := by
  simp only [Real.log_abs]
  rw [mvfderiv_comp_apply_eq_deriv_mul (Real.differentiableAt_log h) hΩ,
    (Real.hasDerivAt_log h).deriv]

/-- The factor `exp (2φ)` has logarithmic derivative `2 dφ`. -/
lemma mvfderiv_exp_two_mul (hφ : MDiffAt φ x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ Real.exp (2 * φ y)) x u =
      2 * Real.exp (2 * φ x) * mvfderiv I φ x u := by
  have hd : MDiffAt (fun y ↦ 2 * φ y) x := mdifferentiableAt_const.mul hφ
  rw [mvfderiv_comp_apply_eq_deriv_mul Real.differentiableAt_exp hd,
    Real.deriv_exp, mvfderiv_fun_mul mdifferentiableAt_const hφ, mvfderiv_const]
  simp only [smul_zero, add_zero, smul_apply, smul_eq_mul]
  ring

/-- Exponentiating twice a function preserves its differentiability order. -/
lemma contMDiff_exp_two_mul {n : ℕ∞ω} (hφ : ContMDiff I 𝓘(ℝ) n φ) :
    ContMDiff I 𝓘(ℝ) n (fun y ↦ Real.exp (2 * φ y)) := by
  have h : ContMDiff I 𝓘(ℝ) n (fun _ : M ↦ (2 : ℝ)) := contMDiff_const
  exact Real.contDiff_exp.comp_contMDiff (h.smul hφ)

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov D : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The finite change of Levi-Civita connection for `f g`, given `df = 2 f α` at the
point. This includes negative multiples, without a choice of logarithm. -/
lemma IsPseudoLeviCivitaConnection.difference_rescaleBy
    (hc : cov.IsPseudoLeviCivitaConnection) (hf : ContMDiff I 𝓘(ℝ) 1 f) (hn : ∀ y, f y ≠ 0)
    (hD : let _h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _) hn hf
          letI := rescaleBy (TangentSpace I) f hn
          D.IsPseudoLeviCivitaConnection)
    {α : TangentSpace I x →L[ℝ] ℝ} (hd : ∀ u, mvfderiv I f x u = 2 * f x * α u) :
    D.difference cov x = weylTerm α := by
  let g := fun y : M ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)
  have he (u v w : TangentSpace I x) :
      cov.homBundle (cov.homBundle (trivial I M ℝ)) (f • g) x u v w =
        2 * f x * α u * pseudoInner ℝ v w := by
    have hl := (cov.homBundle (cov.homBundle (trivial I M ℝ))).isCovariantDerivativeOnUniv.leibniz
      (mdifferentiableAt_pseudoInnerSL (I := I) x) ((hf x).mdifferentiableAt one_ne_zero)
    rw [hc.isPseudoMetricCompatible.homBundle_pseudoInnerSL] at hl
    simp only [g, hl, add_apply, smul_apply, zero_apply, smul_zero, zero_add,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, hd]
    rfl
  have hp (v u w : TangentSpace I x) :
      f x * pseudoInner ℝ (weylTerm α v u) w =
        (cov.homBundle (cov.homBundle (trivial I M ℝ)) (f • g) x u v w +
          cov.homBundle (cov.homBundle (trivial I M ℝ)) (f • g) x v u w -
          cov.homBundle (cov.homBundle (trivial I M ℝ)) (f • g) x w u v) / 2 := by
    rw [he, he, he, pseudoInner_weylTerm, real_pseudoInner_comm u v]
    ring
  have ht : cov.torsion x = 0 := by rw [hc.torsion]; rfl
  have h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _) hn hf
  let _ := rescaleBy (TangentSpace I) f hn
  rw [hD.difference_eq_koszulTensor ht]
  ext v u
  exact koszulTensor_apply_eq_iff.mpr (hp v u)

/-- The Levi-Civita difference for `exp (2φ) g` on any differentiable section. -/
lemma pseudoLeviCivitaConnection_exp_two_mul_apply (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    (let _h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _)
        (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul hφ)
     letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
       (fun _ ↦ (Real.exp_pos _).ne')
     pseudoLeviCivitaConnection I M) Y x u =
      pseudoLeviCivitaConnection I M Y x u +
        (mvfderiv I φ x u • Y x + mvfderiv I φ x (Y x) • u -
          pseudoInner ℝ u (Y x) • gradient I φ x) := by
  let f := fun y ↦ Real.exp (2 * φ y)
  have hn : ∀ y, f y ≠ 0 := fun _ ↦ (Real.exp_pos _).ne'
  have hf := contMDiff_exp_two_mul hφ
  have h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _) hn hf
  let D := (letI := rescaleBy (TangentSpace I) f hn; pseudoLeviCivitaConnection I M)
  have hd := (letI := rescaleBy (TangentSpace I) f hn
              isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := M) I)
  have hc := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := M) I
  have he := hc.difference_rescaleBy (D := D) hf hn hd
    (α := mvfderiv I φ x) (mvfderiv_exp_two_mul ((hφ x).mdifferentiableAt one_ne_zero))
  rw [D.apply_eq_add_difference (pseudoLeviCivitaConnection I M) hY, he, add_apply,
    weylTerm_apply, real_pseudoInner_comm u (Y x)]
  rfl

/-- For the metric `Ω² g` the Weyl one-form is `d log |Ω|`, even for negative `Ω`. -/
lemma IsPseudoLeviCivitaConnection.difference_rescaleBy_sq
    (hc : cov.IsPseudoLeviCivitaConnection) (hΩ : ContMDiff I 𝓘(ℝ) 1 Ω) (hn : ∀ y, Ω y ≠ 0)
    (hD : let _h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _)
            (fun y ↦ mul_ne_zero (hn y) (hn y)) (hΩ.smul hΩ)
          letI := rescaleBy (TangentSpace I) (fun y ↦ Ω y * Ω y)
            (fun y ↦ mul_ne_zero (hn y) (hn y))
          D.IsPseudoLeviCivitaConnection) (x : M) :
    D.difference cov x = weylTerm (mvfderiv I (fun y ↦ Real.log |Ω y|) x) := by
  have hs : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ Ω y * Ω y) := hΩ.smul hΩ
  refine hc.difference_rescaleBy hs (fun y ↦ mul_ne_zero (hn y) (hn y)) hD ?_
  intro u
  have hd := (hΩ x).mdifferentiableAt one_ne_zero
  rw [mvfderiv_log_abs hd (hn x) u, mvfderiv_fun_mul hd hd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have := hn x
  field_simp
  ring

/-- The Weyl connection of an exact logarithmic scale is itself Levi-Civita for
the squared scale. The scale may have either sign. -/
lemma IsPseudoLeviCivitaConnection.addOneForm_log_abs
    (hc : cov.IsPseudoLeviCivitaConnection) (hΩ : ContMDiff I 𝓘(ℝ) 1 Ω) (hn : ∀ y, Ω y ≠ 0) :
    let A := fun y ↦ weylTerm (mvfderiv I (fun z ↦ Real.log |Ω z|) y)
    let _h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
      (TangentSpace I : M → Type _) (fun y ↦ mul_ne_zero (hn y) (hn y)) (hΩ.smul hΩ)
    letI := rescaleBy (TangentSpace I) (fun y ↦ Ω y * Ω y)
      (fun y ↦ mul_ne_zero (hn y) (hn y))
    (cov.addOneForm A).IsPseudoLeviCivitaConnection := by
  let α := mvfderiv I (fun z ↦ Real.log |Ω z|)
  let A := fun y ↦ weylTerm (α y)
  let D := cov.addOneForm A
  have ht : D.torsion = 0 := (cov.torsion_addOneForm_weylTerm α).trans hc.torsion
  have h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
    (TangentSpace I : M → Type _) (fun y ↦ mul_ne_zero (hn y) (hn y)) (hΩ.smul hΩ)
  let f := fun y ↦ Ω y * Ω y
  have hf : ∀ y, f y ≠ 0 := fun y ↦ mul_ne_zero (hn y) (hn y)
  let C := (letI := rescaleBy (TangentSpace I) f hf; pseudoLeviCivitaConnection I M)
  have hC := (letI := rescaleBy (TangentSpace I) f hf
              isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := M) I)
  have hz (y : M) : D.difference C y = 0 := by
    have e : C.difference cov y = A y := hc.difference_rescaleBy_sq hΩ hn hC y
    have he := D.difference_add_difference C cov y
    rw [e, difference_addOneForm] at he
    exact add_right_cancel (he.trans (zero_add _).symm)
  let _ := rescaleBy (TangentSpace I) f hf
  refine ⟨(isPseudoMetricCompatible_iff_derivPseudoMetricTensor_eq_zero D).mpr ?_, ht⟩
  funext y
  ext u v w
  rw [C.derivPseudoMetricTensor_eq_sub_difference D,
    (isPseudoMetricCompatible_iff_derivPseudoMetricTensor_eq_zero C).mp hC.isPseudoMetricCompatible,
    hz]
  simp

end CovariantDerivative
