/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Rescaled derivatives under an invariant measure

## i. Overview

`∫ ‖D(ψ (r⁻¹ • (x - c)))‖ ∂μ = r ^ (d - 1) ∫ ‖Dψ‖ ∂μ` on a real space of dimension `d`, for every
map `ψ` (both sides use the same `fderiv` junk value off differentiability,
`fderiv_comp_smul`) and every translation-invariant `μ` finite on compacts (a multiple of
`addHaar`, `MeasureTheory.Measure.isAddLeftInvariant_eq_smul`): the scaling behind cutoffs of
small `(d - 1)`-content.

## ii. Key results

* `MeasureTheory.integral_norm_fderiv_comp_inv_smul_sub`

## iii. Table of contents

- A. Rescaled derivatives under an invariant measure

## iv. References

* `Mathlib.Analysis.Calculus.FDeriv.Add`
* `Mathlib.Analysis.Calculus.FDeriv.Equiv`
* `Mathlib.MeasureTheory.Measure.Haar.NormedSpace`
-/

/-!
## A. Rescaled derivatives under an invariant measure
-/

@[expose] public section

open MeasureTheory Measure Module

/-- Rescaled derivatives: `x ↦ ψ (r⁻¹ • (x - c))` has `∫ ‖D·‖` equal to `r ^ (d - 1)` times
that of `ψ`. -/
lemma MeasureTheory.integral_norm_fderiv_comp_inv_smul_sub {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddLeftInvariant]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : E → F) (c : E) {r : ℝ} (hr : 0 < r) :
    ∫ x, ‖fderiv ℝ (fun x ↦ ψ (r⁻¹ • (x - c))) x‖ ∂μ =
      r ^ ((finrank ℝ E : ℝ) - 1) * ∫ x, ‖fderiv ℝ ψ x‖ ∂μ := by
  have hd (z : E) :
      fderiv ℝ (fun x ↦ ψ (r⁻¹ • (x - c))) z = r⁻¹ • fderiv ℝ ψ (r⁻¹ • (z - c)) := by
    simpa [sub_eq_add_neg] using
      (fderiv_comp_add_right (f := fun y ↦ ψ (r⁻¹ • y)) (x := z) (-c)).trans
        (fderiv_comp_smul (f := ψ) (x := z + -c) r⁻¹)
  simp_rw [hd, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ ‖fderiv ℝ ψ (r⁻¹ • x)‖) c,
    isAddLeftInvariant_eq_smul μ addHaar, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure,
    integral_comp_inv_smul_of_nonneg addHaar (fun y ↦ ‖fderiv ℝ ψ y‖) hr.le,
    Real.rpow_sub_one hr.ne', Real.rpow_natCast, smul_comm, NNReal.smul_def, smul_eq_mul,
    smul_eq_mul]
  ring
