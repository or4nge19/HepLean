/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Function.Jacobian
public import PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Alternating.Determinant

/-!
# From the absolute determinant law to densities

A frame function with the transformation law of a density agrees with the density built
from any one basis.

## i. Overview

This identifies its oriented form and its integrals.

## ii. Key results

* `Module.Density.ofBasis_eq_of_map_comp`
* `Orientation.exists_eq_frameSign_smul_of_map_comp`
* `MeasureTheory.setIntegral_image_of_map_comp`
* `Module.Basis.setIntegral_addHaar_eq_of_map_comp`

## iii. Table of contents

- A. From the absolute determinant law to densities

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Function.Jacobian`
* `PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Measure.Lebesgue.EqHaar`
* `PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Alternating.Determinant`
-/

/-!
## A. From the absolute determinant law to densities
-/

@[expose] public section

open Module MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}


/-- The absolute determinant law on all frames determines a density from its value on
one basis. No condition on dependent frames needs to be imposed separately. -/
lemma Module.Density.ofBasis_eq_of_map_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℝ E) {ρ : (ι → E) → W}
    (hρ : ∀ (L : E →L[ℝ] E) b, ρ (⇑L ∘ b) = |L.det| • ρ b) :
    ⇑(Module.Density.ofBasis (χ := MulChar.abs ℝ) e (ρ e)) = ρ := by
  funext b
  let L : E →L[ℝ] E := LinearMap.toContinuousLinearMap (e.constr ℝ b)
  have hb : ⇑L ∘ e = b := funext fun i ↦ by simp [L]
  rw [← hb, Module.Density.map_comp_continuousLinearMap, hρ, Module.Density.ofBasis_apply_self]

/-- A frame function obeying the absolute determinant law is an oriented top form
multiplied by the frame sign. -/
lemma Orientation.exists_eq_frameSign_smul_of_map_comp [Fact (finrank ℝ E = n)]
    (o : Orientation ℝ E (Fin n)) (ρ : (Fin n → E) → W)
    (hρ : ∀ (L : E →L[ℝ] E) b, ρ (⇑L ∘ b) = |L.det| • ρ b) :
    ∃ φ : E [⋀^Fin n]→L[ℝ] W, ∀ b, ρ b = o.frameSign b • φ b := by
  let e := Module.finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  rw [← Module.Density.ofBasis_eq_of_map_comp e hρ]
  exact o.exists_eq_frameSign_smul _

/-- On any measurable domain, the absolute determinant law suffices for change of variables
even when the index type of the frames does not match the dimension. -/
lemma MeasureTheory.setIntegral_image_of_map_comp {ι : Type*}
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {s : Set E} {f : E → E} {f' : E → E →L[ℝ] E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s)
    (ρ : E → (ι → E) → W) (hρ : ∀ y (L : E →L[ℝ] E) b, ρ y (⇑L ∘ b) = |L.det| • ρ y b)
    (b : ι → E) :
    ∫ y in f '' s, ρ y b ∂μ = ∫ x in s, ρ (f x) (⇑(f' x) ∘ b) ∂μ := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hs hf' hf]
  exact setIntegral_congr_fun hs fun x _ ↦ (hρ (f x) (f' x) b).symm

/-- Integration of a frame function satisfying the absolute determinant law is independent
of the basis and of the corresponding normalization of Haar measure. -/
lemma Module.Basis.setIntegral_addHaar_eq_of_map_comp [MeasurableSpace E] [BorelSpace E]
    {ρ : E → (Fin n → E) → W} (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b)
    (e e' : Basis (Fin n) ℝ E) (s : Set E) :
    ∫ x in s, ρ x e' ∂e'.addHaar = ∫ x in s, ρ x e ∂e.addHaar := by
  let d : E → Module.AbsDensity ℝ E W (Fin n) := fun x ↦ Module.Density.ofBasis e (ρ x e)
  have hd : ρ = fun x ↦ ⇑(d x) :=
    funext fun x ↦ (Module.Density.ofBasis_eq_of_map_comp e (hρ x)).symm
  rw [hd]
  exact e.setIntegral_addHaar_eq_of_abs_det (ρ := d) e' s
