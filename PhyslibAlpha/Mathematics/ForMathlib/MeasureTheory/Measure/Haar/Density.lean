/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Density.Basic

/-!
# Densities and Haar measures

On a finite-dimensional real normed space, a nonzero real density of the degree of the dimension
is a Haar measure read on frames: the measure `ρ.addHaar` of a density gives each parallelepiped
the absolute value of the density on its frame (`Module.Density.addHaar_parallelepiped`), `0` for
the zero density, and an additive Haar measure `μ` is the measure of the density `μ.toDensity`
that reads `μ` on parallelepipeds, in the degree of the dimension
(`MeasureTheory.Measure.toDensity_apply`, `MeasureTheory.Measure.addHaar_toDensity`).

## i. Overview

In that
degree, nonnegative densities correspond one to one to the measures that are additive Haar
measures or `0` (`Module.Density.toDensity_addHaar`). This is the pointwise form of Bourbaki's
measure of a density (*Variétés* 10.1.6): on a vector space, the module of a nonzero top form is a
Haar measure.

* `Module.Density.addHaar`: the Haar measure of a real density, `|ρ e| • e.addHaar` for any basis.
* `MeasureTheory.Measure.toDensity`: the density of a measure, read on parallelepipeds.
* `MeasureTheory.modulusChar K`: the modulus of a locally compact field, `mod_K`, as a
  multiplicative character: the character of Bourbaki's densities over `K`; over `ℝ` it is `|·|`
  (`MeasureTheory.modulusChar_real`).

## ii. Key results

* `addHaar`
* `modulusChar`
* `modulusChar_coe_units`
* `modulusChar_real`

## iii. Table of contents

- A. Densities and Haar measures

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.1.6.
-/

/-!
## A. Densities and Haar measures
-/

@[expose] public section

open MeasureTheory Module

noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Fintype ι]

namespace Module.Density

open Classical in
/-- The **Haar measure of a real density**: `|ρ e| • e.addHaar` for a basis `e` of `V` indexed by
`ι`, which does not depend on `e`, and `0` when there is none. -/
def addHaar (ρ : Module.AbsDensity ℝ V ℝ ι) : Measure V :=
  if h : Nonempty (Basis ι ℝ V) then ENNReal.ofReal |ρ h.some| • h.some.addHaar else 0

/-- The Haar measure of a density reads it on parallelepipeds: the parallelepiped of a frame `b`
has measure `|ρ b|`. -/
@[simp]
lemma addHaar_parallelepiped (ρ : Module.AbsDensity ℝ V ℝ ι) (b : ι → V) :
    ρ.addHaar (parallelepiped b) = ENNReal.ofReal |ρ b| := by
  classical
  rw [addHaar]
  split_ifs with h
  · rw [_root_.smul_apply, Measure.addHaar_parallelepiped, smul_eq_mul,
      ← ENNReal.ofReal_mul (abs_nonneg _), ρ.apply_eq_det_smul h.some b, MulChar.abs_apply,
      smul_eq_mul, abs_mul, abs_abs, mul_comm]
  · have : IsEmpty (Basis ι ℝ V) := not_nonempty_iff.1 h
    rw [ρ.apply_eq_zero_of_isEmpty, abs_zero, ENNReal.ofReal_zero]
    rfl

lemma addHaar_eq_smul [DecidableEq ι] (ρ : Module.AbsDensity ℝ V ℝ ι) (e : Basis ι ℝ V) :
    ρ.addHaar = ENNReal.ofReal |ρ e| • e.addHaar := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis e
  have hl : ρ.addHaar.IsAddLeftInvariant := by
    rw [addHaar, dite_eq_left (⟨e⟩ : Nonempty (Basis ι ℝ V))]
    infer_instance
  have : IsFiniteMeasureOnCompacts ρ.addHaar := by
    rw [addHaar, dite_eq_left (⟨e⟩ : Nonempty (Basis ι ℝ V))]
    exact IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  rw [Measure.addHaarMeasure_unique ρ.addHaar e.parallelepiped, ← Basis.addHaar_def,
    Basis.coe_parallelepiped, addHaar_parallelepiped]

@[simp]
lemma addHaar_zero : (0 : Module.AbsDensity ℝ V ℝ ι).addHaar = 0 := by
  classical
  rw [addHaar]
  split_ifs
  · rw [zero_apply, abs_zero, ENNReal.ofReal_zero, zero_smul]
  · rfl

/-- The Haar measure of a nonzero density is an additive Haar measure. -/
lemma isAddHaarMeasure_addHaar {ρ : Module.AbsDensity ℝ V ℝ ι} (hρ : ρ ≠ 0) :
    ρ.addHaar.IsAddHaarMeasure := by
  classical
  obtain ⟨b, hb⟩ := exists_apply_ne_zero hρ
  obtain ⟨e, he⟩ := ρ.exists_basis_coe_eq_of_apply_ne_zero hb
  have : FiniteDimensional ℝ V := Module.Finite.of_basis e
  rw [addHaar_eq_smul ρ e, he]
  exact Measure.IsAddHaarMeasure.smul _ (by simpa using hb) ENNReal.ofReal_ne_top

/-- The Haar measure of a density is the Haar measure of its absolute value. -/
@[simp]
lemma addHaar_neg (ρ : Module.AbsDensity ℝ V ℝ ι) : (-ρ).addHaar = ρ.addHaar := by
  classical
  rw [addHaar, addHaar]
  split_ifs
  · rw [neg_apply, abs_neg]
  · rfl

end Module.Density

namespace MeasureTheory.Measure

open Classical in
/-- The **density of a measure** in degree `ι`: the density whose value on a basis `e` is the
measure of the parallelepiped of `e`, read on a basis indexed by `ι`, `0` when there is none. For
an additive Haar measure it reads the measure on every parallelepiped
(`MeasureTheory.Measure.toDensity_apply`). -/
def toDensity (μ : Measure V) : Module.AbsDensity ℝ V ℝ ι :=
  if h : Nonempty (Basis ι ℝ V) then Module.Density.ofBasis h.some (μ.real (parallelepiped h.some))
  else 0

/-- An additive Haar measure is read by its density on parallelepipeds, in the degree of the
dimension; in any other degree every density is `0` (`Module.Density.apply_eq_zero_of_isEmpty`).
-/
@[simp]
lemma toDensity_apply (μ : Measure V) [μ.IsAddHaarMeasure] [h : Nonempty (Basis ι ℝ V)]
    (b : ι → V) : μ.toDensity b = μ.real (parallelepiped b) := by
  classical
  rw [toDensity, dite_eq_left h]
  have : FiniteDimensional ℝ V := Module.Finite.of_basis h.some
  have hμ : μ = μ (parallelepiped h.some) • h.some.addHaar := by
    rw [← Basis.coe_parallelepiped, Basis.addHaar_def]
    exact Measure.addHaarMeasure_unique μ _
  rw [Module.Density.ofBasis_apply, MulChar.abs_apply, smul_eq_mul]
  conv_rhs => rw [hμ]
  rw [measureReal_def, measureReal_def, _root_.smul_apply, Measure.addHaar_parallelepiped,
    smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  exact mul_comm _ _

/-- The density of an additive Haar measure is nonnegative. -/
lemma toDensity_nonneg (μ : Measure V) [μ.IsAddHaarMeasure] (b : ι → V) :
    0 ≤ μ.toDensity b := by
  rcases isEmpty_or_nonempty (Basis ι ℝ V) with h | h
  · rw [Module.Density.apply_eq_zero_of_isEmpty]
  · rw [toDensity_apply]
    rw [measureReal_def]
    exact ENNReal.toReal_nonneg

/-- **Haar measures are densities**: an additive Haar measure is the measure of its density, in
the degree of the dimension. -/
lemma addHaar_toDensity (μ : Measure V) [μ.IsAddHaarMeasure] [Nonempty (Basis ι ℝ V)] :
    (μ.toDensity (ι := ι)).addHaar = μ := by
  classical
  set e := Classical.arbitrary (Basis ι ℝ V)
  have : FiniteDimensional ℝ V := Module.Finite.of_basis e
  rw [Module.Density.addHaar_eq_smul _ e, toDensity_apply, measureReal_def,
    abs_of_nonneg ENNReal.toReal_nonneg, ← Basis.coe_parallelepiped,
    ENNReal.ofReal_toReal e.parallelepiped.isCompact.measure_ne_top, Basis.addHaar_def]
  exact (Measure.addHaarMeasure_unique μ e.parallelepiped).symm

end MeasureTheory.Measure

/-- **Nonnegative densities are Haar measures**: a nonnegative density is the density of its Haar
measure. -/
lemma Module.Density.toDensity_addHaar {ρ : Module.AbsDensity ℝ V ℝ ι} (hρ : ∀ b, 0 ≤ ρ b) :
    ρ.addHaar.toDensity = ρ := by
  classical
  rcases isEmpty_or_nonempty (Basis ι ℝ V) with h | ⟨⟨e⟩⟩
  · exact Subsingleton.elim _ _
  have : Nonempty (Basis ι ℝ V) := ⟨e⟩
  by_cases hρ0 : ρ = 0
  · subst hρ0
    rw [addHaar_zero, MeasureTheory.Measure.toDensity, dite_eq_left ⟨e⟩]
    exact ext fun b ↦ by
      rw [ofBasis_apply, measureReal_def, zero_apply]
      simp
  have := isAddHaarMeasure_addHaar hρ0
  exact ext fun b ↦ by
    rw [MeasureTheory.Measure.toDensity_apply, measureReal_def, addHaar_parallelepiped,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (hρ b)]

namespace MeasureTheory

open scoped NNReal Pointwise

/-- The **modulus** of a locally compact field `K` (Bourbaki, *Variétés* 10.1.1; Mathlib's
`distribHaarChar`): `mod_K a` is the factor by which multiplication by `a` scales a Haar measure of
`K`, extended by `0` at `0`. Its densities are Bourbaki's densities over `K` (10.1.5–10.1.6). -/
noncomputable def modulusChar (K : Type*) [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [LocallyCompactSpace K] : MulChar K ℝ≥0 :=
  MulChar.ofUnitHom (distribHaarChar K (G := Kˣ)).toHomUnits

lemma modulusChar_coe_units {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [LocallyCompactSpace K] (a : Kˣ) : modulusChar K a = distribHaarChar K a := by
  rw [modulusChar, MulChar.ofUnitHom_coe]
  rfl

/-- **Over `ℝ` the modulus is the absolute value**: Bourbaki's real densities are the densities
of `MulChar.abs ℝ`. -/
lemma modulusChar_real (x : ℝ) : (modulusChar ℝ x : ℝ) = MulChar.abs ℝ x := by
  rw [MulChar.abs_apply]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [MulChar.map_zero, NNReal.coe_zero, abs_zero]
  · have hs : volume (Set.Icc (0 : ℝ) 1) ≠ 0 := by simp
    have hs' : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp
    have h := distribHaarChar_eq_of_measure_smul_eq_mul (G := ℝˣ) (μ := volume)
      (g := Units.mk0 x hx) (r := Real.nnabs x) hs hs' (by
        rw [Units.smul_def, Units.val_mk0, Measure.addHaar_smul, Module.finrank_self, pow_one]
        simp only [ENNReal.ofReal, Real.toNNReal_abs])
    have hu := modulusChar_coe_units (Units.mk0 x hx)
    rw [Units.val_mk0] at hu
    rw [hu, h, Real.coe_nnabs]

end MeasureTheory
