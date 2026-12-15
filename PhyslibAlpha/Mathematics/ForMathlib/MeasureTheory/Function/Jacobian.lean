/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Density.Basic

/-!
# Change of variables for densities

A function of frames obeying the `|det|` law, `ρ y (L ∘ b) = |det L| • ρ y b`, is integrated over
an image by pulling the frame back along the derivative.

## i. Overview

The `|det|` law is exactly the interface
of `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`; no orientation enters.

## ii. Key results

* `MeasureTheory.setIntegral_image_density`: change of variables for a function of frames obeying
  the `|det|` law.
* `MeasureTheory.integrableOn_and_integral_norm_le_of_ae_eq_abs_det_smul`: a function a.e. equal
  to `|det Ψ'| • G`, with `G` measurable and bounded by `C`, on a measurable set where `Ψ` is
  injective and `Ψ '' s` has finite measure, is integrable there with `∫ ‖g‖ ≤ C * μ (Ψ '' s)`.
  This is the integrability half of
  `MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul` applied to `1`.

## iii. Table of contents

- A. Change of variables for densities

## iv. References

* `Mathlib.MeasureTheory.Function.Jacobian`
-/

/-!
## A. Change of variables for densities
-/

@[expose] public section

open MeasureTheory Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}

/-- Change of variables for densities: a field `ρ` of densities integrates over `f '' s` as
`ρ (f x)` of the frame pulled back along `f' x`. No orientation enters. -/
lemma MeasureTheory.setIntegral_image_density [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {s : Set E} {f : E → E} {f' : E → E →L[ℝ] E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s)
    (ρ : E → Module.AbsDensity ℝ E W (Fin n)) (b : Fin n → E) :
    ∫ y in f '' s, ρ y b ∂μ = ∫ x in s, ρ (f x) (⇑(f' x) ∘ b) ∂μ := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hs hf' hf]
  exact setIntegral_congr_fun hs fun x _ ↦ ((ρ (f x)).map_comp_continuousLinearMap (f' x) b).symm

/-- Integrable against a Jacobian: on a measurable `s` on which `Ψ` is injective with
derivative `Ψ'` and `Ψ '' s` has finite measure, a function a.e. equal to `|det Ψ'| • G` with `G`
measurable and bounded by `C` is integrable, with `∫ ‖g‖ ≤ C * μ (Ψ '' s)`. -/
lemma MeasureTheory.integrableOn_and_integral_norm_le_of_ae_eq_abs_det_smul
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set E}
    (hs : MeasurableSet s) {Ψ : E → E}
    {Ψ' : E → E →L[ℝ] E} (hΨ : ∀ z ∈ s, HasFDerivWithinAt Ψ (Ψ' z) s z) (hinj : InjOn Ψ s)
    (hfin : μ (Ψ '' s) ≠ ⊤) {G g : E → W} (hG : AEStronglyMeasurable G (μ.restrict s)) {C : ℝ}
    (hC : ∀ z ∈ s, ‖G z‖ ≤ C) (hg : g =ᵐ[μ.restrict s] fun z ↦ |(Ψ' z).det| • G z) :
    IntegrableOn g s μ ∧ ∫ z in s, ‖g z‖ ∂μ ≤ C * μ.real (Ψ '' s) := by
  have h1 : IntegrableOn (fun z ↦ |(Ψ' z).det|) s μ := by
    simpa using (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs hΨ hinj
      (g := fun _ ↦ (1 : ℝ))).1 (integrableOn_const hfin)
  have h2 : ∫ z in s, |(Ψ' z).det| ∂μ = μ.real (Ψ '' s) := by
    simpa using (integral_image_eq_integral_abs_det_fderiv_smul μ hs hΨ hinj
      (fun _ ↦ (1 : ℝ))).symm
  have hb : ∀ᵐ z ∂(μ.restrict s), ‖|(Ψ' z).det| • G z‖ ≤ C * |(Ψ' z).det| :=
    (ae_restrict_iff' hs).2 (Eventually.of_forall fun z hz ↦ by
      rw [norm_smul, Real.norm_of_nonneg (abs_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hC z hz) (abs_nonneg _))
  have hm : IntegrableOn (fun z ↦ |(Ψ' z).det| • G z) s μ :=
    Integrable.mono' (h1.const_mul C) (h1.aestronglyMeasurable.smul hG) hb
  refine ⟨hm.congr hg.symm, ?_⟩
  calc ∫ z in s, ‖g z‖ ∂μ = ∫ z in s, ‖|(Ψ' z).det| • G z‖ ∂μ :=
        integral_congr_ae (hg.fun_comp norm)
    _ ≤ ∫ z in s, C * |(Ψ' z).det| ∂μ :=
        integral_mono_ae hm.norm (h1.const_mul C) hb
    _ = C * μ.real (Ψ '' s) := by rw [integral_const_mul, h2]
