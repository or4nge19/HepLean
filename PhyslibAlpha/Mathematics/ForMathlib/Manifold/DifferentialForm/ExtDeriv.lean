/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.LieBracket
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.TangentCoordChange
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.ZeroSet
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.WrittenInExtChartAt

/-!
# Exterior derivative of differential forms on manifolds

The exterior derivative `DifferentialForm.extDeriv` of a form field is, at `x`, Mathlib's
`extDerivWithin` along `range I` of its representative in the preferred chart at `x`, read back
to the fibre (Bourbaki, *Variétés* 8.3.5).

## i. Overview

This file proves that it is linear and local, that it
raises the degree and lowers the regularity by one, that `d ∘ d = 0`, and that on a model space it
is Mathlib's `extDeriv`.

* `DifferentialForm.extDerivₗ`: `d` as a `𝕜`-linear map from `C^n` `k`-forms to `C^m`
  `(k + 1)`-forms, `m + 1 ≤ n`.

**Implementation notes**

The operator acts on fibrewise fields `Π x, TangentSpace I x [⋀^Fin k]→L[𝕜] F`, to which a
`ContMDiffSection` coerces, with regularity as a hypothesis, as for `VectorField.mlieBracket`.
Derivatives are taken within `range I`, so manifolds with corners are included; chart changes are
Mathlib's `extDerivWithin_pullback` along `extChartTransition`. The statements about `d ∘ d` and
the regularity of `d` ask regularity of the form at the point only, on a manifold of class
`minSmoothness 𝕜 2`, Mathlib's class for the Lie bracket, where it spreads to a neighbourhood
(`DifferentialForm.chartRepr_extDeriv_eventuallyEq`).

## ii. Key results

* `DifferentialForm.inCoordinates_extDeriv`, `DifferentialForm.inCoordinates_extDeriv_coordChange`,
  `DifferentialForm.inCoordinates_extDeriv_of_mem_source`: `d` in the preferred chart and in any
  other chart containing the point.
* `DifferentialForm.extDeriv_add`, `DifferentialForm.extDeriv_fun_smul_apply`: additivity, and the
  Leibniz rule for a function times a form.
* `DifferentialForm.extDeriv_congr_of_eventuallyEq`: `d` at a point sees the field only near it.
* `DifferentialForm.contMDiffAt_extDeriv`, `DifferentialForm.extDeriv_extDeriv_apply`: `d σ` is
  `C^m` at `x` when `σ` is `C^n` at `x` and `m + 1 ≤ n`, and `d (d σ) x = 0`.
* `DifferentialForm.extDerivₗ_comp_extDerivₗ`: `d ∘ d = 0` as linear maps.
* `DifferentialForm.extDeriv_modelSpace`: on a model space `d` is Mathlib's `extDeriv`.

## iii. Table of contents

- A. Exterior derivative of differential forms on manifolds

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 8.3.5.
-/

/-!
## A. Exterior derivative of differential forms on manifolds
-/

@[expose] public section

open Bundle FiberBundle TangentBundle Set Filter
open scoped Manifold ContDiff Topology
open ContinuousAlternatingMap

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {k : ℕ} {n : ℕ∞ω}

local notation "AF" => E [⋀^Fin k]→L[𝕜] F
local notation "AE" =>
  fun (y : M) ↦ TangentSpace I y [⋀^Fin k]→L[𝕜] (Trivial M F y)
local notation "AF'" => E [⋀^Fin (k + 1)]→L[𝕜] F
local notation "AE'" =>
  fun (y : M) ↦ TangentSpace I y [⋀^Fin (k + 1)]→L[𝕜] (Trivial M F y)

/-- Characterizing identity: preferred coordinates of the fibrewise exterior derivative are
`DifferentialForm.extDerivChart`, Mathlib's `extDerivWithin (range I)` of the preferred-chart
representative, evaluated at the chart centre. On a boundaryless model this is the unrestricted
`extDeriv`, by `DifferentialForm.extDerivChart_eq_extDeriv`. -/
lemma DifferentialForm.inCoordinates_extDeriv
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x : M) :
    inCoordinates E F x x x x (DifferentialForm.extDeriv (I := I) σ x) =
      DifferentialForm.extDerivChart (I := I) σ x (extChartAt I x x) :=
  inCoordinates_trivializationAt_symm (F₁ := E) (F₂ := F)
    (E₁ := TangentSpace I) (E₂ := Trivial M F) x _

/-- The coordinates of the alternating bundle of `TM` with a trivial value bundle, at two
centres, differ by precomposition with the tangent coordinate change. -/
lemma inCoordinates_tangent_trivial_coordChange
    {ι : Type*} {x₀ x : M} (hx : x ∈ (chartAt H x₀).source)
    (ϕ : TangentSpace I x [⋀^ι]→L[𝕜] (Trivial M F x)) :
    inCoordinates E F x₀ x x₀ x ϕ =
      (inCoordinates E F x x x x ϕ).compContinuousLinearMap
        (tangentCoordChange I x₀ x x) := by
  have hxT : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hx
  rw [ContinuousAlternatingMap.inCoordinates_coordChange_trivial hxT]
  rw [TangentBundle.coordChangeL_trivializationAt_eq_tangentCoordChange
    hx (mem_chart_source H x)]

/-- Chart readout of a form at two centres differs by `tangentCoordChange`. -/
lemma DifferentialForm.coord_coordChange
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) {x₀ x : M}
    (hx : x ∈ (chartAt H x₀).source) :
    DifferentialForm.coord (I := I) σ x₀ x =
      (DifferentialForm.coord (I := I) σ x x).compContinuousLinearMap
        (tangentCoordChange I x₀ x x) :=
  inCoordinates_tangent_trivial_coordChange (I := I) (ι := Fin k) hx (σ x)

/-- Chart readout at an overlap point, relative to two chart centres, via the tangent cocycle. -/
lemma DifferentialForm.coord_coordChange_of_mem_source
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) {x₀ x y : M}
    (hy₀ : y ∈ (chartAt H x₀).source) (hy : y ∈ (chartAt H x).source) :
    DifferentialForm.coord (I := I) σ x₀ y =
      (DifferentialForm.coord (I := I) σ x y).compContinuousLinearMap
        (tangentCoordChange I x₀ x y) := by
  have h₀ := DifferentialForm.coord_coordChange (I := I) σ hy₀
  have hx := DifferentialForm.coord_coordChange (I := I) σ hy
  have hcomp :
      tangentCoordChange I x₀ y y =
        (tangentCoordChange I x y y).comp (tangentCoordChange I x₀ x y) := by
    ext v
    exact (tangentCoordChange_comp (I := I) (w := x₀) (x := x) (y := y) (z := y) (v := v)
      (by
        rw [extChartAt_source, extChartAt_source, extChartAt_source]
        exact ⟨⟨hy₀, hy⟩, mem_chart_source H y⟩)).symm
  rw [h₀, hcomp, ← ContinuousAlternatingMap.compContinuousLinearMap_comp, hx]

/-- Transformation law: preferred coordinates of fibrewise `d` at a foreign centre are the
chartwise `extDeriv` precomposed by `tangentCoordChange`. -/
lemma DifferentialForm.inCoordinates_extDeriv_coordChange
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) {x₀ x : M}
    (hx : x ∈ (chartAt H x₀).source) :
    inCoordinates E F x₀ x x₀ x (DifferentialForm.extDeriv (I := I) σ x) =
      (DifferentialForm.extDerivChart (I := I) σ x (extChartAt I x x)).compContinuousLinearMap
        (tangentCoordChange I x₀ x x) := by
  rw [inCoordinates_tangent_trivial_coordChange (I := I) (ι := Fin (k + 1)) hx]
  rw [DifferentialForm.inCoordinates_extDeriv]

/-- The preferred-chart representative, evaluated at the extended-chart image, is the chart
readout. -/
lemma DifferentialForm.chartRepr_extChartAt
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) {x₀ x : M}
    (hx : x ∈ (extChartAt I x₀).source) :
    DifferentialForm.chartRepr (I := I) σ x₀ (extChartAt I x₀ x) =
      DifferentialForm.coord (I := I) σ x₀ x :=
  writtenInExtChartAt_eq_of_mem_source _ hx

/-- The chart readout of a form field at its own centre is the form itself: both tangent
trivialization maps are the identity there. -/
lemma DifferentialForm.coord_self
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x : M) :
    DifferentialForm.coord (I := I) σ x x = σ x := by
  simp only [DifferentialForm.coord, ContinuousAlternatingMap.inCoordinates,
    Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_compContinuousAlternatingMap, TangentBundle.symmL_trivializationAt_self]
  exact ContinuousAlternatingMap.compContinuousLinearMap_id _

/-- The preferred-chart representative of a form field, read at a point of the chart: the readout
of the form at that point, at its own centre, precomposed with the tangent coordinate change.
`DifferentialForm.coord_self` turns the readout into the form itself. -/
lemma DifferentialForm.chartRepr_apply_eq
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    DifferentialForm.chartRepr (I := I) σ x₀ z =
      (DifferentialForm.coord (I := I) σ ((extChartAt I x₀).symm z)
          ((extChartAt I x₀).symm z)).compContinuousLinearMap
        (tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z)) := by
  have hsrc : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    have := (extChartAt I x₀).map_target hz
    rwa [extChartAt_source] at this
  show DifferentialForm.coord (I := I) σ x₀ ((extChartAt I x₀).symm z) = _
  rw [DifferentialForm.coord_coordChange (I := I) σ hsrc]

/-- The chart representative at a chart point sees the field only at the point the chart names. -/
lemma DifferentialForm.chartRepr_congr_apply
    {σ τ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (h : σ ((extChartAt I x₀).symm z) = τ ((extChartAt I x₀).symm z)) :
    DifferentialForm.chartRepr (I := I) σ x₀ z = DifferentialForm.chartRepr (I := I) τ x₀ z := by
  simp only [DifferentialForm.chartRepr_apply_eq (I := I) σ x₀ hz,
    DifferentialForm.chartRepr_apply_eq (I := I) τ x₀ hz, DifferentialForm.coord, h]

/-- The value of the exterior derivative at a point, as the alternatization of the chart
derivative: the definition, with the fibre reading at the chart centre cancelled. -/
lemma DifferentialForm.extDeriv_eq_alternatizeUncurryFin
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x₀ : M) :
    DifferentialForm.extDeriv (I := I) σ x₀ =
      ContinuousAlternatingMap.alternatizeUncurryFin
        (fderivWithin 𝕜 (DifferentialForm.chartRepr (I := I) σ x₀) (range I)
          (extChartAt I x₀ x₀)) :=
  (DifferentialForm.coord_self (I := I) (DifferentialForm.extDeriv (I := I) σ) x₀).symm.trans
    (DifferentialForm.inCoordinates_extDeriv (I := I) σ x₀)

/-- Chart representatives of a form, evaluated at the two extended-chart images of an overlap
point, differ by `tangentCoordChange`. -/
lemma DifferentialForm.chartRepr_coordChange
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) {x₀ x y : M}
    (hy₀ : y ∈ (chartAt H x₀).source) (hy : y ∈ (chartAt H x).source) :
    DifferentialForm.chartRepr (I := I) σ x₀ (extChartAt I x₀ y) =
      (DifferentialForm.chartRepr (I := I) σ x (extChartAt I x y)).compContinuousLinearMap
        (tangentCoordChange I x₀ x y) := by
  have hy₀' : y ∈ (extChartAt I x₀).source := by
    simpa [extChartAt_source (I := I)] using hy₀
  have hy' : y ∈ (extChartAt I x).source := by
    simpa [extChartAt_source (I := I)] using hy
  rw [DifferentialForm.chartRepr_extChartAt (I := I) σ hy₀',
    DifferentialForm.chartRepr_extChartAt (I := I) σ hy',
    DifferentialForm.coord_coordChange_of_mem_source (I := I) σ hy₀ hy]

/-- On the natural overlap of two extended charts, the preferred-chart representative at `x₀`
is the pullback of the representative at `x` along `extChartTransition`. -/
lemma DifferentialForm.chartRepr_eqOn_extChartTransition
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x₀ x : M) :
    EqOn (DifferentialForm.chartRepr (I := I) σ x₀)
      (fun z ↦ (DifferentialForm.chartRepr (I := I) σ x
          (extChartTransition (𝕜 := 𝕜) I x₀ x z)).compContinuousLinearMap
        (fderivWithin 𝕜 (extChartTransition (𝕜 := 𝕜) I x₀ x) (range I) z))
      (extChartTransitionSource (𝕜 := 𝕜) I x₀ x) := by
  intro z hz
  set y := (extChartAt I x₀).symm z
  have hy₀ : y ∈ (chartAt H x₀).source := by
    simpa [extChartAt_source (I := I), y] using
      PartialEquiv.map_target (extChartAt I x₀) hz.1
  have hy : y ∈ (chartAt H x).source := hz.2
  have hz' : z = extChartAt I x₀ y :=
    (PartialEquiv.right_inv (extChartAt I x₀) hz.1).symm
  have hf : extChartTransition (𝕜 := 𝕜) I x₀ x z = extChartAt I x y := by
    have hy₀' : y ∈ (extChartAt I x₀).source := by
      simpa [extChartAt_source (I := I)] using hy₀
    rw [hz', extChartTransition, PartialEquiv.left_inv (extChartAt I x₀) hy₀']
  have htcc :
      fderivWithin 𝕜 (extChartTransition (𝕜 := 𝕜) I x₀ x) (range I) z =
        tangentCoordChange I x₀ x y := by
    rw [hz', tangentCoordChange_def]
    rfl
  change DifferentialForm.chartRepr (I := I) σ x₀ z =
    (DifferentialForm.chartRepr (I := I) σ x
      (extChartTransition (𝕜 := 𝕜) I x₀ x z)).compContinuousLinearMap
      (fderivWithin 𝕜 (extChartTransition (𝕜 := 𝕜) I x₀ x) (range I) z)
  rw [hf, htcc, hz']
  exact DifferentialForm.chartRepr_coordChange (I := I) σ hy₀ hy

/-- The preferred-chart representative of a form field differentiable at `x` is differentiable
within `range I` at its own chart centre: same-centre `mdifferentiableAt_section`. -/
lemma DifferentialForm.differentiableWithinAt_chartRepr
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, AF)) (fun y ↦ TotalSpace.mk' AF y (σ y)) x) :
    DifferentiableWithinAt 𝕜 (DifferentialForm.chartRepr I σ x) (range I) (extChartAt I x x) :=
  ((mdifferentiableAt_section (IB := I) (F := AF) (E := AE) σ).mp
    hσ).differentiableWithinAt_writtenInExtChartAt

/-- Fibrewise `d` is additive at a point where both form fields are differentiable. -/
lemma DifferentialForm.extDeriv_add
    {σ τ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, AF)) (fun y ↦ TotalSpace.mk' AF y (σ y)) x)
    (hτ : MDifferentiableAt I (I.prod 𝓘(𝕜, AF)) (fun y ↦ TotalSpace.mk' AF y (τ y)) x) :
    DifferentialForm.extDeriv I (σ + τ) x =
      DifferentialForm.extDeriv I σ x + DifferentialForm.extDeriv I τ x := by
  rw [DifferentialForm.extDeriv, DifferentialForm.extDeriv, DifferentialForm.extDeriv,
    DifferentialForm.extDerivChart, DifferentialForm.chartRepr_add,
    extDerivWithin_add (x := extChartAt I x x)
      (I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x)))
      (DifferentialForm.differentiableWithinAt_chartRepr I hσ)
      (DifferentialForm.differentiableWithinAt_chartRepr I hτ),
    ← Trivialization.coe_symmₗ (R := 𝕜) _ (mem_baseSet_trivializationAt AF' AE' x),
    LinearMap.map_add]
  rfl

/-- Fibrewise `d` commutes with scalar multiplication. -/
lemma DifferentialForm.extDeriv_smul (c : 𝕜)
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x : M) :
    DifferentialForm.extDeriv I (c • σ) x = c • DifferentialForm.extDeriv I σ x := by
  rw [DifferentialForm.extDeriv, DifferentialForm.extDeriv, DifferentialForm.extDerivChart,
    DifferentialForm.chartRepr_smul, extDerivWithin_smul (x := extChartAt I x x) c _
      (I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))),
    ← Trivialization.coe_symmₗ (R := 𝕜) _ (mem_baseSet_trivializationAt AF' AE' x),
    LinearMap.map_smul]
  rfl

/-- Fibrewise `d` commutes with negation. -/
lemma DifferentialForm.extDeriv_neg
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x : M) :
    DifferentialForm.extDeriv I (-σ) x = -DifferentialForm.extDeriv I σ x := by
  simpa only [neg_one_smul] using DifferentialForm.extDeriv_smul I (-1 : 𝕜) σ x

omit [IsManifold I 1 M] in
variable {I} in
/-- A form field of degree above the rank of the model vanishes: every tangent space has the rank
of `E` (`ContinuousAlternatingMap.eq_zero_of_rank_lt`). -/
lemma DifferentialForm.eq_zero_of_rank_lt {d : ℕ}
    (σ : Π x : M, TangentSpace I x [⋀^Fin d]→L[𝕜] Trivial M F x)
    (h : Module.rank 𝕜 E < d) : σ = 0 :=
  funext fun x => ContinuousAlternatingMap.eq_zero_of_rank_lt (σ x)
    (by simpa using h : Module.rank 𝕜 E < Fintype.card (Fin d))

/-- Fibrewise `d` of the zero form field is zero. -/
lemma DifferentialForm.extDeriv_zero :
    DifferentialForm.extDeriv I (M := M) (F := F) (k := k) 0 = 0 :=
  funext fun x => by
    simpa only [zero_smul, Pi.zero_apply] using
      DifferentialForm.extDeriv_smul I (F := F) (k := k) (0 : 𝕜) 0 x

/-- Fibrewise `d` of a finite sum, at a point where every summand is differentiable. -/
lemma DifferentialForm.extDeriv_finset_sum {ι : Type*} (s : Finset ι)
    {σ : ι → Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {x : M}
    (hσ : ∀ i ∈ s, MDifferentiableAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) y (σ i y)) x) :
    DifferentialForm.extDeriv I (∑ i ∈ s, σ i) x =
      ∑ i ∈ s, DifferentialForm.extDeriv I (σ i) x := by
  classical
  have key : MDifferentiableAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) y ((∑ i ∈ s, σ i) y)) x ∧
      DifferentialForm.extDeriv I (∑ i ∈ s, σ i) x =
        ∑ i ∈ s, DifferentialForm.extDeriv I (σ i) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨mdifferentiableAt_zeroSection 𝕜
        (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[𝕜] Trivial M F y),
        congrFun (DifferentialForm.extDeriv_zero I) x⟩
    | insert a s ha ih =>
      obtain ⟨h₁, h₂⟩ := ih fun i hi ↦ hσ i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        DifferentialForm.extDeriv_add I (hσ a (Finset.mem_insert_self a s)) h₁, h₂]
      exact ⟨mdifferentiableAt_add_section (hσ a (Finset.mem_insert_self a s)) h₁, rfl⟩
  exact key.2

/-- **Leibniz rule** for a function times a form: `d (φ σ) = φ dσ + dφ ∧ σ` at a point where both
are differentiable, `dφ ∧ σ` evaluated as `∑ (-1)^i dφ (vᵢ) σ (v without vᵢ)`, $d\varphi$ read in
the chart at the point (`MDifferentiableAt.mfderiv`). -/
lemma DifferentialForm.extDeriv_fun_smul_apply {φ : M → 𝕜}
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {x : M}
    (hφ : MDifferentiableAt I 𝓘(𝕜) φ x)
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) y (σ y)) x) (v : Fin (k + 1) → E) :
    DifferentialForm.extDeriv I (fun y ↦ φ y • σ y) x v -
        φ x • DifferentialForm.extDeriv I σ x v =
      ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) • (fderivWithin 𝕜 (φ ∘ (extChartAt I x).symm) (range I)
        (extChartAt I x x) (v i) • σ x (Fin.removeNth i v)) := by
  have hc : DifferentialForm.chartRepr I (fun y ↦ φ y • σ y) x =
      fun z ↦ φ ((extChartAt I x).symm z) • DifferentialForm.chartRepr I σ x z :=
    funext fun z ↦ by
      ext v
      simp only [DifferentialForm.chartRepr, writtenInExtChartAt, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, Function.comp_apply, id_eq, DifferentialForm.coord,
        ContinuousAlternatingMap.inCoordinates, compContinuousLinearMap_apply,
        ContinuousLinearMap.compContinuousAlternatingMap_coe, ContinuousAlternatingMap.smul_apply,
        map_smul]
  have hW : writtenInExtChartAt I 𝓘(𝕜) x φ = fun z ↦ φ ((extChartAt I x).symm z) := by
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]
    rfl
  have hφw := hφ.differentiableWithinAt_writtenInExtChartAt
  rw [hW] at hφw
  have hCAM : DifferentialForm.extDeriv I (fun y ↦ φ y • σ y) x -
      φ x • DifferentialForm.extDeriv I σ x = ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderivWithin 𝕜 (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x x)).smulRight
          (DifferentialForm.chartRepr I σ x (extChartAt I x x))) := by
    rw [DifferentialForm.extDeriv_eq_alternatizeUncurryFin,
      DifferentialForm.extDeriv_eq_alternatizeUncurryFin, hc,
      fderivWithin_fun_smul (I.uniqueDiffOn _
        (extChartAt_target_subset_range x (mem_extChartAt_target x))) hφw
        (DifferentialForm.differentiableWithinAt_chartRepr I hσ),
      (extChartAt I x).left_inv (mem_extChartAt_source x),
      ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
      ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_add, map_smul]
    exact add_sub_cancel_left _ _
  exact (congrArg (fun T ↦ T v) hCAM).trans
    ((ContinuousAlternatingMap.alternatizeUncurryFin_apply _ v).trans
      (Finset.sum_congr rfl fun i _ ↦ congrArg (fun w ↦ (-1) ^ (i : ℕ) •
        (fderivWithin 𝕜 (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) (v i) • w))
        ((congrArg (fun T : E [⋀^Fin k]→L[𝕜] F ↦ T (Fin.removeNth i v))
          (DifferentialForm.chartRepr_extChartAt I σ (mem_extChartAt_source x))).trans
          (congrArg (fun T : E [⋀^Fin k]→L[𝕜] F ↦ T (Fin.removeNth i v))
            (DifferentialForm.coord_self I σ x)))))

/-- Form fields agreeing near a point have the same exterior derivative there: `d` is read off
`fderivWithin (range I)` of the preferred-chart representative, which sees the field only near the
centre. -/
lemma DifferentialForm.extDeriv_congr_of_eventuallyEq
    {σ τ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {x₀ : M}
    (h : ∀ᶠ x in 𝓝 x₀, σ x = τ x) :
    DifferentialForm.extDeriv I σ x₀ = DifferentialForm.extDeriv I τ x₀ := by
  have key : DifferentialForm.chartRepr I σ x₀ =ᶠ[𝓝[range I] (extChartAt I x₀ x₀)]
      DifferentialForm.chartRepr I τ x₀ := by
    filter_upwards [nhdsWithin_le_nhds (extChartAt_preimage_mem_nhds (I := I) h)] with z hz
    show DifferentialForm.coord I σ x₀ ((extChartAt I x₀).symm z) =
      DifferentialForm.coord I τ x₀ ((extChartAt I x₀).symm z)
    exact congrArg (ContinuousAlternatingMap.inCoordinates E F x₀ _ x₀ _) hz
  have hx : DifferentialForm.chartRepr I σ x₀ (extChartAt I x₀ x₀) =
      DifferentialForm.chartRepr I τ x₀ (extChartAt I x₀ x₀) := by
    show DifferentialForm.coord I σ x₀ ((extChartAt I x₀).symm (extChartAt I x₀ x₀)) =
      DifferentialForm.coord I τ x₀ ((extChartAt I x₀).symm (extChartAt I x₀ x₀))
    rw [(extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
    exact congrArg (ContinuousAlternatingMap.inCoordinates E F x₀ _ x₀ _) h.self_of_nhds
  rw [DifferentialForm.extDeriv_eq_alternatizeUncurryFin,
    DifferentialForm.extDeriv_eq_alternatizeUncurryFin, key.fderivWithin_eq hx]

/-- Fibrewise `d` vanishes on an open set where the field does. -/
lemma DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem {U : Set M} (hU : IsOpen U)
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} (hσ : ∀ y ∈ U, σ y = 0)
    {y : M} (hy : y ∈ U) : DifferentialForm.extDeriv I σ y = 0 :=
  (DifferentialForm.extDeriv_congr_of_eventuallyEq I (τ := 0)
    (Filter.mem_of_superset (hU.mem_nhds hy) hσ)).trans
    (congrFun (DifferentialForm.extDeriv_zero I) y)

/-- Near a chart centre, the coordinates of fibrewise `d` at a foreign centre are the chartwise
`extDerivWithin` in the destination chart: Mathlib's `extDerivWithin_pullback` of the preferred
representative along `extChartTransition`. -/
lemma DifferentialForm.inCoordinates_extDeriv_of_mem_source
    [IsManifold I (minSmoothness 𝕜 2) M]
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {x₀ x : M}
    (hx : x ∈ (chartAt H x₀).source)
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, AF)) (fun y ↦ TotalSpace.mk' AF y (σ y)) x) :
    inCoordinates E F x₀ x x₀ x (DifferentialForm.extDeriv (I := I) σ x) =
      DifferentialForm.extDerivChart (I := I) σ x₀ (extChartAt I x₀ x) := by
  rw [DifferentialForm.inCoordinates_extDeriv_coordChange (I := I) σ hx]
  set z₀ := extChartAt I x₀ x
  set f := extChartTransition (𝕜 := 𝕜) I x₀ x
  set ηx := DifferentialForm.chartRepr (I := I) σ x
  set ηx₀ := DifferentialForm.chartRepr (I := I) σ x₀
  have hx' : x ∈ (extChartAt I x₀).source := by
    simpa [extChartAt_source (I := I)] using hx
  have hf0 : f z₀ = extChartAt I x x :=
    extChartTransition_extChartAt (I := I) hx'
  have hsrc : extChartTransitionSource (𝕜 := 𝕜) I x₀ x ∈ 𝓝[range I] z₀ :=
    extChartTransitionSource_mem_nhdsWithin_range (I := I) hx (mem_chart_source H x)
  have hz0s : z₀ ∈ extChartTransitionSource (𝕜 := 𝕜) I x₀ x :=
    extChartAt_mem_extChartTransitionSource (I := I) hx (mem_chart_source H x)
  have hz0r : z₀ ∈ range I :=
    extChartAt_target_subset_range (I := I) (x := x₀) (PartialEquiv.map_source _ hx')
  have heqOn := DifferentialForm.chartRepr_eqOn_extChartTransition (I := I) σ x₀ x
  have heq : ηx₀ =ᶠ[𝓝[range I] z₀]
      (fun z ↦ (ηx (f z)).compContinuousLinearMap (fderivWithin 𝕜 f (range I) z)) :=
    heqOn.eventuallyEq_of_mem hsrc
  have hdext :
      extDerivWithin ηx₀ (range I) z₀ =
        extDerivWithin (fun z ↦ (ηx (f z)).compContinuousLinearMap
          (fderivWithin 𝕜 f (range I) z)) (range I) z₀ := by
    simp only [extDerivWithin, heq.fderivWithin_eq_of_mem hz0r]
  have hη : DifferentiableWithinAt 𝕜 ηx (range I) (f z₀) := by
    simpa [ηx, hf0] using
      DifferentialForm.differentiableWithinAt_chartRepr I hσ
  have hfC : ContDiffWithinAt 𝕜 (minSmoothness 𝕜 2) f (range I) z₀ :=
    ((contDiffOn_extChartTransition (I := I) (n := minSmoothness 𝕜 2) x₀ x).contDiffWithinAt
      hz0s).mono_of_mem_nhdsWithin hsrc
  have hpull :=
    extDerivWithin_pullback (x := z₀) (s := range I) (t := range I) (f := f)
      hη hfC le_rfl I.uniqueDiffOn
      (I.range_subset_closure_interior hz0r) hz0r
      (extChartTransition_mapsTo_modelRange (I := I) x₀ x)
  have htcc : fderivWithin 𝕜 f (range I) z₀ = tangentCoordChange I x₀ x x := by
    change fderivWithin 𝕜 (extChartAt I x ∘ (extChartAt I x₀).symm) (range I) z₀ = _
    rw [tangentCoordChange_def]
  simp only [DifferentialForm.extDerivChart, ηx, ηx₀] at hdext hpull ⊢
  rw [hdext, hpull, hf0, htcc]

/-- A form field is `C^n` at `x` iff its preferred-chart representative is `C^n` within `range I`
at the chart centre (`Bundle.contMDiffAt_section_iff`, `contMDiffAt_iff_source`). -/
lemma DifferentialForm.contMDiffAt_iff_contDiffWithinAt_chartRepr
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {x : M} :
    ContMDiffAt I (I.prod 𝓘(𝕜, AF)) n (fun y ↦ TotalSpace.mk' AF y (σ y)) x ↔
      ContDiffWithinAt 𝕜 n (DifferentialForm.chartRepr I σ x) (range I) (extChartAt I x x) :=
  (contMDiffAt_section_iff (F := AF) (E := AE) x).trans
    (contMDiffAt_iff_source.trans contMDiffWithinAt_iff_contDiffWithinAt)

alias ⟨DifferentialForm.contDiffWithinAt_chartRepr,
  DifferentialForm.contMDiffAt_of_contDiffWithinAt_chartRepr⟩ :=
  DifferentialForm.contMDiffAt_iff_contDiffWithinAt_chartRepr

/-- A form section reads with the same regularity in every chart containing the point,
provided its alternating bundle and the base have that regularity. -/
lemma DifferentialForm.contDiffWithinAt_chartRepr_of_mem_source
    [IsManifold I n M]
    [ContMDiffVectorBundle n (E [⋀^Fin k]→L[𝕜] F)
      (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[𝕜] Trivial M F y) I]
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {x₀ p : M}
    (hp : p ∈ (extChartAt I x₀).source)
    (hσ : ContMDiffAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) y (σ y)) p) :
    ContDiffWithinAt 𝕜 n (DifferentialForm.chartRepr I σ x₀) (range I)
      (extChartAt I x₀ p) := by
  have hb : p ∈ (trivializationAt (E [⋀^Fin k]→L[𝕜] F)
      (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[𝕜] Trivial M F y) x₀).baseSet := by
    rw [trivializationAt_continuousAlternatingMap_baseSet]
    exact ⟨by simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I] using hp,
      mem_univ _⟩
  have hc : ContMDiffAt I 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F) n
      (DifferentialForm.coord I σ x₀) p := by
    convert! (Trivialization.contMDiffAt_section_iff
      (trivializationAt (E [⋀^Fin k]→L[𝕜] F)
        (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[𝕜] Trivial M F y) x₀) hb).1 hσ using 1
  have hc' : ContMDiffAt I 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F) n
      (DifferentialForm.coord I σ x₀) ((extChartAt I x₀).symm (extChartAt I x₀ p)) := by
    rwa [(extChartAt I x₀).left_inv hp]
  exact contMDiffWithinAt_iff_contDiffWithinAt.1 (hc'.comp_contMDiffWithinAt _
    (contMDiffWithinAt_extChartAt_symm_range x₀ ((extChartAt I x₀).map_source hp)))

/-- Chartwise `d` of a form field of class `C^n` at `x` is `C^m` within `range I` at the chart
centre, whenever `m + 1 ≤ n` (`ContDiffWithinAt.fderivWithin_right`,
`ContinuousAlternatingMap.alternatizeUncurryFinCLM`). -/
lemma DifferentialForm.contDiffWithinAt_extDerivChart {m : ℕ∞ω}
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(𝕜, AF)) n (fun y ↦ TotalSpace.mk' AF y (σ y)) x)
    (hmn : m + 1 ≤ n) :
    ContDiffWithinAt 𝕜 m (DifferentialForm.extDerivChart I σ x) (range I) (extChartAt I x x) := by
  have hd := (DifferentialForm.contDiffWithinAt_chartRepr I hσ).fderivWithin_right
    I.uniqueDiffOn hmn (extChartAt_target_subset_range x (mem_extChartAt_target x))
  exact hd.continuousLinearMap_comp (ContinuousAlternatingMap.alternatizeUncurryFinCLM 𝕜 E F)

/-- On the extended-chart target, preferred coordinates of fibrewise `d` read along the inverse
chart are chartwise `d`. -/
lemma DifferentialForm.inCoordinates_extDeriv_extChartAt_symm
    [IsManifold I (minSmoothness 𝕜 2) M]
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x}
    {x₀ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, AF)) (fun y ↦ TotalSpace.mk' AF y (σ y))
      ((extChartAt I x₀).symm z)) :
    inCoordinates E F x₀ ((extChartAt I x₀).symm z) x₀ ((extChartAt I x₀).symm z)
        (DifferentialForm.extDeriv I σ ((extChartAt I x₀).symm z)) =
      DifferentialForm.extDerivChart I σ x₀ z := by
  have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa [extChartAt_source (I := I)] using (extChartAt I x₀).map_target hz
  rw [DifferentialForm.inCoordinates_extDeriv_of_mem_source I hy hσ,
    (extChartAt I x₀).right_inv hz]

/-- Near its chart centre, the chart representative of `d σ` is chartwise `d σ`, for a form field
of class `C^1` at the centre. The field is then `C^1` near the centre, where
`DifferentialForm.inCoordinates_extDeriv_extChartAt_symm` applies: on a manifold of class
`minSmoothness 𝕜 2` the
alternating bundle is `C^1`, so regularity at a point spreads to a neighbourhood. -/
lemma DifferentialForm.chartRepr_extDeriv_eventuallyEq [IsManifold I (minSmoothness 𝕜 2) M]
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {x₀ : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(𝕜, AF)) 1 (fun y ↦ TotalSpace.mk' AF y (σ y)) x₀) :
    DifferentialForm.chartRepr I (DifferentialForm.extDeriv I σ) x₀
      =ᶠ[𝓝[range I] extChartAt I x₀ x₀] DifferentialForm.extDerivChart I σ x₀ := by
  have : IsManifold I 2 M := .of_le (le_minSmoothness (𝕜 := 𝕜))
  filter_upwards [extChartAt_target_mem_nhdsWithin x₀, nhdsWithin_le_nhds
    (extChartAt_preimage_mem_nhds ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hσ))]
    with z hz hσz
  exact DifferentialForm.inCoordinates_extDeriv_extChartAt_symm I hz
    (hσz.mdifferentiableAt one_ne_zero)

/-- Fibrewise `d` of a form field of class `C^n` at `x₀` is `C^m` at `x₀` whenever `m + 1 ≤ n`, on
a manifold of class `minSmoothness 𝕜 2`. -/
lemma DifferentialForm.contMDiffAt_extDeriv [IsManifold I (minSmoothness 𝕜 2) M]
    {m : ℕ∞ω} (hmn : m + 1 ≤ n)
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {x₀ : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(𝕜, AF)) n (fun y ↦ TotalSpace.mk' AF y (σ y)) x₀) :
    ContMDiffAt I (I.prod 𝓘(𝕜, AF')) m
      (fun y ↦ TotalSpace.mk' AF' y (DifferentialForm.extDeriv I σ y)) x₀ :=
  (contMDiffAt_section_iff (s := DifferentialForm.extDeriv I σ) x₀).mpr
    (contMDiffAt_iff_source.mpr (contMDiffWithinAt_iff_contDiffWithinAt.mpr
      ((DifferentialForm.contDiffWithinAt_extDerivChart I hσ hmn).congr_of_eventuallyEq_of_mem
        (DifferentialForm.chartRepr_extDeriv_eventuallyEq I (hσ.of_le (le_add_self.trans hmn)))
        (extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)))))

/-- The exterior derivative of a `C¹` form supported in a closed set vanishes outside its
interior. The manifold class is the one used for continuity of the exterior derivative. -/
lemma DifferentialForm.extDeriv_eq_zero_of_notMem_interior
    [IsManifold I (minSmoothness 𝕜 2) M]
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x}
    {K : Set M} (hK : IsClosed K) (hσK : ∀ y ∉ K, σ y = 0) {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) y (σ y)) x)
    (hx : x ∉ interior K) : DifferentialForm.extDeriv I σ x = 0 :=
  VectorBundle.eq_zero_of_frequently 𝕜
    (DifferentialForm.contMDiffAt_extDeriv I (m := 0) (by simp) hσ).continuousAt
    ((mem_closure_iff_frequently.1 (by rw [closure_compl]; exact hx : x ∈ closure Kᶜ)).mono
      fun y hy ↦ DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem I hK.isOpen_compl hσK hy)

/-- Fibrewise `d` of a `C^n` form field is `C^m` whenever `m + 1 ≤ n`. -/
lemma DifferentialForm.contMDiff_extDeriv [IsManifold I (minSmoothness 𝕜 2) M]
    {m : ℕ∞ω} (hmn : m + 1 ≤ n)
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x}
    (hσ : ContMDiff I (I.prod 𝓘(𝕜, AF)) n (fun y ↦ TotalSpace.mk' AF y (σ y))) :
    ContMDiff I (I.prod 𝓘(𝕜, AF')) m
      (fun y ↦ TotalSpace.mk' AF' y (DifferentialForm.extDeriv I σ y)) :=
  fun x₀ ↦ DifferentialForm.contMDiffAt_extDeriv I hmn (hσ x₀)

/-- `d ∘ d = 0` at a point, for a form field of class `minSmoothness 𝕜 2` there, as Mathlib's
`extDeriv_extDeriv_apply`: near the chart centre the representative of `d σ` is chartwise `d σ`,
and Mathlib's `extDerivWithin_extDerivWithin_apply` applies on `range I`. -/
lemma DifferentialForm.extDeriv_extDeriv_apply [IsManifold I (minSmoothness 𝕜 2) M]
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(𝕜, AF)) n (fun y ↦ TotalSpace.mk' AF y (σ y)) x)
    (hn : minSmoothness 𝕜 2 ≤ n) :
    DifferentialForm.extDeriv I (DifferentialForm.extDeriv I σ) x = 0 := by
  have hz : extChartAt I x x ∈ range I :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  rw [DifferentialForm.extDeriv, DifferentialForm.extDerivChart,
    (DifferentialForm.chartRepr_extDeriv_eventuallyEq I
      (hσ.of_le (one_le_two.trans (le_minSmoothness.trans hn)))).extDerivWithin_eq_of_mem hz,
    DifferentialForm.extDerivChart, extDerivWithin_extDerivWithin_apply
      (DifferentialForm.contDiffWithinAt_chartRepr I hσ) hn I.uniqueDiffOn
      (I.range_subset_closure_interior hz) hz,
    ← Trivialization.coe_symmₗ (R := 𝕜) _ (mem_baseSet_trivializationAt _ _ x),
    LinearMap.map_zero]

/-- The exterior derivative as a `𝕜`-linear map from `C^n` `k`-forms to `C^m` `(k + 1)`-forms,
on a manifold of class `minSmoothness 𝕜 2`, whenever `m + 1 ≤ n`. -/
def DifferentialForm.extDerivₗ {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ} {n : ℕ∞ω}
    [IsManifold I (minSmoothness 𝕜 2) M] {m : ℕ∞ω} (hmn : m + 1 ≤ n) :
    DifferentialForm (M := M) I F k n →ₗ[𝕜] DifferentialForm (M := M) I F (k + 1) m where
  toFun σ := ⟨DifferentialForm.extDeriv I σ, DifferentialForm.contMDiff_extDeriv I hmn σ.2⟩
  map_add' σ τ := ContMDiffSection.ext fun x ↦ by
    have hn : n ≠ 0 := (zero_lt_one.trans_le (le_add_self.trans hmn)).ne'
    change DifferentialForm.extDeriv I ⇑(σ + τ) x = _
    rw [ContMDiffSection.coe_add]
    exact DifferentialForm.extDeriv_add I ((σ.contMDiff x).mdifferentiableAt hn)
      ((τ.contMDiff x).mdifferentiableAt hn)
  map_smul' c σ := ContMDiffSection.ext fun x ↦ by
    change DifferentialForm.extDeriv I ⇑(c • σ) x = _
    rw [ContMDiffSection.coe_smul]
    exact DifferentialForm.extDeriv_smul I c σ x

@[simp]
lemma DifferentialForm.extDerivₗ_apply [IsManifold I (minSmoothness 𝕜 2) M]
    {m : ℕ∞ω} (hmn : m + 1 ≤ n) (σ : DifferentialForm (M := M) I F k n)
    (x : M) :
    DifferentialForm.extDerivₗ I hmn σ x = DifferentialForm.extDeriv I σ x :=
  rfl

/-- `d ∘ d = 0` as linear maps. -/
lemma DifferentialForm.extDerivₗ_comp_extDerivₗ [IsManifold I (minSmoothness 𝕜 2) M]
    {m l : ℕ∞ω} (hmn : m + 1 ≤ n) (hlm : l + 1 ≤ m)
    (hn : minSmoothness 𝕜 2 ≤ n) :
    (DifferentialForm.extDerivₗ I (M := M) (F := F) (k := k + 1) hlm).comp
      (DifferentialForm.extDerivₗ I (k := k) hmn) = 0 :=
  LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦
    DifferentialForm.extDeriv_extDeriv_apply I (σ.contMDiff x) hn

end

section ModelSpace
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ι : Type*}
  {k : ℕ} {n : ℕ∞ω}

/-- On a model space, the coordinates of the alternating bundle of `TM` with a trivial value
bundle are the identity. -/
lemma inCoordinates_tangent_trivial_modelSpace (x₀ x : E)
    (ϕ : TangentSpace 𝓘(𝕜, E) x [⋀^ι]→L[𝕜] (Trivial E F x)) :
    inCoordinates (F₁ := E) (F₂ := F) (E₁ := TangentSpace 𝓘(𝕜, E)) (E₂ := Trivial E F)
      x₀ x x₀ x ϕ = ϕ := by
  -- Unfolded `ContinuousAlternatingMap.inCoordinates` is postcomposition by the trivial-bundle
  -- chart and precomposition by the tangent-bundle chart; both are the identity on a model space.
  -- `TangentBundle.symmL_model_space` spells the second one `(1 : E →L[𝕜] E)`, which does not
  -- rewrite under `ContinuousAlternatingMap.compContinuousLinearMap`: that slot is indexed by the
  -- fibre, so the identity has to be typed at `TangentSpace 𝓘(𝕜, E) x`
  -- (`TangentBundle.symmL_model_space_id`).
  simp only [ContinuousAlternatingMap.inCoordinates, TangentBundle.symmL_model_space_id,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_compContinuousAlternatingMap]
  exact ContinuousAlternatingMap.compContinuousLinearMap_id ϕ

/-- On a model space the preferred-chart readout of a form is the form itself. -/
lemma DifferentialForm.coord_modelSpace
    (σ : Π x : E, TangentSpace 𝓘(𝕜, E) x [⋀^Fin k]→L[𝕜] Trivial E F x) (x₀ x : E) :
    DifferentialForm.coord 𝓘(𝕜, E) σ x₀ x = σ x :=
  inCoordinates_tangent_trivial_modelSpace (ι := Fin k) x₀ x (σ x)

end ModelSpace

section ModelSpaceFibre
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {k : ℕ} {n : ℕ∞ω}

local notation "AF" => E [⋀^Fin k]→L[𝕜] F
local notation "AE" =>
  fun (y : E) ↦ TangentSpace 𝓘(𝕜, E) y [⋀^Fin k]→L[𝕜] (Trivial E F y)

/-- On a model space the fibrewise exterior derivative is Mathlib's `extDeriv`. -/
lemma DifferentialForm.extDeriv_modelSpace
    (σ : Π x : E, TangentSpace 𝓘(𝕜, E) x [⋀^Fin k]→L[𝕜] Trivial E F x) (x : E) :
    DifferentialForm.extDeriv 𝓘(𝕜, E) σ x = _root_.extDeriv (fun y : E ↦ σ y) x := by
  have hcoord := DifferentialForm.inCoordinates_extDeriv 𝓘(𝕜, E) σ x
  rw [inCoordinates_tangent_trivial_modelSpace (ι := Fin (k + 1))] at hcoord
  refine hcoord.trans ?_
  rw [DifferentialForm.extDerivChart_eq_extDeriv, DifferentialForm.chartRepr_modelSpace]
  congr 1
  funext y
  exact DifferentialForm.coord_modelSpace σ x y

/-- On a model space, a `C^n` form field is a `C^n` map into the model fibre: the preferred
trivialization of the alternating bundle is the identity there
(`Bundle.contMDiffAt_section_iff`). -/
lemma DifferentialForm.contDiff_coord_modelSpace
    {σ : Π x : E, TangentSpace 𝓘(𝕜, E) x [⋀^Fin k]→L[𝕜] Trivial E F x}
    (hσ : ContMDiff 𝓘(𝕜, E) (𝓘(𝕜, E).prod 𝓘(𝕜, AF)) n (fun y ↦ TotalSpace.mk' AF y (σ y)))
    (x₀ : E) : ContDiff 𝕜 n (DifferentialForm.coord 𝓘(𝕜, E) σ x₀) := by
  rw [← contMDiff_iff_contDiff]
  intro x
  have hread :
      DifferentialForm.coord 𝓘(𝕜, E) σ x₀ = fun y ↦ (trivializationAt AF AE x ⟨y, σ y⟩).2 := by
    funext y
    simp [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
      inCoordinates_tangent_trivial_modelSpace, DifferentialForm.coord_modelSpace]
    rfl
  rw [hread]
  exact (contMDiffAt_section_iff (E := AE) (F := AF) (s := σ) x).mp (hσ x)

/-- On a model space a form field is `C^n` within a set `P` at `x` iff it is so as a map into the
model fibre. -/
lemma DifferentialForm.contMDiffWithinAt_section_modelSpace_iff
    {σ : Π x : E, TangentSpace 𝓘(𝕜, E) x [⋀^Fin k]→L[𝕜] Trivial E F x} {P : Set E} {x : E} :
    ContMDiffWithinAt 𝓘(𝕜, E) (𝓘(𝕜, E).prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F)) n
        (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) x (σ x)) P x ↔
      ContMDiffWithinAt (M' := E [⋀^Fin k]→L[𝕜] F) 𝓘(𝕜, E) 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F) n
        (fun y ↦ σ y) P x := by
  rw [contMDiffWithinAt_section_iff]
  refine Iff.of_eq (congrArg (fun g ↦ ContMDiffWithinAt (M' := E [⋀^Fin k]→L[𝕜] F) 𝓘(𝕜, E)
    𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F) n g P x) (funext fun y ↦ ?_))
  simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
    inCoordinates_tangent_trivial_modelSpace]
  rfl

end ModelSpaceFibre
