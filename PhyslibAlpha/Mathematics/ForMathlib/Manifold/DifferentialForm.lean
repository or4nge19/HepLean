/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.ContinuousAlternatingMap
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Defs

/-!
# Differential forms on manifolds

A `C^n` differential `k`-form on a manifold `M` modelled on `E`, with values in a normed space
`F`, is a `C^n` section of the bundle of continuous alternating maps
`x ↦ TangentSpace I x [⋀^Fin k]→L[𝕜] F` (Bourbaki, *Variétés* 8.3.1), `DifferentialForm I F k n`.

## i. Overview

This file proves that the chart readings `DifferentialForm.coord` and `DifferentialForm.chartRepr`,
from which the exterior derivative is computed, are linear in the form field.

**Implementation notes**

The chart readings take a fibrewise field `Π x, TangentSpace I x [⋀^Fin k]→L[𝕜] F`, to which a
form coerces, so that the exterior derivative and the pullback can be stated with regularity as a
hypothesis. Derivatives are taken within `Set.range I`, so manifolds with corners are included;
on a boundaryless model this is Mathlib's `extDeriv` (`DifferentialForm.extDerivChart_eq_extDeriv`).
The alternating Hom bundle is a `C^n` vector bundle by
`ContMDiffVectorBundle.continuousAlternatingMap_of_contDiff`.

## ii. Key results

* `DifferentialForm.coord_add`
* `DifferentialForm.chartRepr_smul`
* `DifferentialForm.extDerivChart_eq_extDeriv`
* `DifferentialForm.chartRepr_modelSpace`

## iii. Table of contents

- A. Differential forms on manifolds

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 8.3.1.
-/

/-!
## A. Differential forms on manifolds
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff
open ContinuousAlternatingMap

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- On a `C^∞` manifold the bundle of `F`-valued `k`-forms is a `C^∞` vector bundle. -/
instance differentialForm_contMDiffVectorBundle (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (k : ℕ) [IsManifold I ∞ M] :
    ContMDiffVectorBundle ∞ (E [⋀^Fin k]→L[𝕜] F)
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[𝕜] (Trivial M F x)) I :=
  inferInstance

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {k : ℕ} {n : ℕ∞ω}

/-- The chart readout is additive in the form field. -/
lemma DifferentialForm.coord_add (σ τ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x)
    (x₀ x : M) :
    DifferentialForm.coord I (σ + τ) x₀ x =
      DifferentialForm.coord I σ x₀ x + DifferentialForm.coord I τ x₀ x := by
  ext v
  simp only [DifferentialForm.coord, inCoordinates, compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    Pi.add_apply, ContinuousAlternatingMap.add_apply, map_add]

/-- The chart readout commutes with scalar multiplication of the form field. -/
lemma DifferentialForm.coord_smul (c : 𝕜)
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x₀ x : M) :
    DifferentialForm.coord I (c • σ) x₀ x = c • DifferentialForm.coord I σ x₀ x := by
  ext v
  simp only [DifferentialForm.coord, inCoordinates, compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    Pi.smul_apply, ContinuousAlternatingMap.smul_apply, map_smul]

/-- The preferred-chart representative is additive in the form field. -/
lemma DifferentialForm.chartRepr_add
    (σ τ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x₀ : M) :
    DifferentialForm.chartRepr I (σ + τ) x₀ =
      DifferentialForm.chartRepr I σ x₀ + DifferentialForm.chartRepr I τ x₀ :=
  funext fun _ ↦ DifferentialForm.coord_add I σ τ x₀ _

/-- The preferred-chart representative commutes with scalar multiplication of the form field. -/
lemma DifferentialForm.chartRepr_smul (c : 𝕜)
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x₀ : M) :
    DifferentialForm.chartRepr I (c • σ) x₀ = c • DifferentialForm.chartRepr I σ x₀ :=
  funext fun _ ↦ DifferentialForm.coord_smul I c σ x₀ _

/-- On a boundaryless model, chartwise `d` is Mathlib's unrestricted `extDeriv`. -/
lemma DifferentialForm.extDerivChart_eq_extDeriv [I.Boundaryless]
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x₀ : M) :
    DifferentialForm.extDerivChart I σ x₀ =
      _root_.extDeriv (DifferentialForm.chartRepr I σ x₀) := by
  simp [DifferentialForm.extDerivChart, ModelWithCorners.range_eq_univ, extDerivWithin_univ]

end

section ModelSpace
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {k : ℕ}

/-- On a model space the preferred extended chart is the identity, so the chart representative
is the chart readout. -/
lemma DifferentialForm.chartRepr_modelSpace
    (σ : Π x : E, TangentSpace 𝓘(𝕜, E) x [⋀^Fin k]→L[𝕜] Trivial E F x) (x₀ : E) :
    DifferentialForm.chartRepr 𝓘(𝕜, E) σ x₀ = DifferentialForm.coord 𝓘(𝕜, E) σ x₀ := by
  rw [DifferentialForm.chartRepr]
  exact writtenInExtChartAt_model_space

end ModelSpace
