/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EinsteinLeviCivita
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
public import PhyslibAlpha.Relativity.General.CoordinateMetric.PseudoRiemannian

/-!
# Curvature in a spacetime frame

The component formulas for a coordinate metric compute the curvature of its Levi-Civita connection.

## i. Overview

Where the metric is differentiable and nondegenerate, the Koszul identity identifies the
Christoffel maps. Differentiating their equality gives the curvature components in the convention
of `CovariantDerivative.curvature`, namely `R = -R^{O'Neill}` in Lemma 3.38. The trace contracts
`R^ρ_{σρν}`, so the intrinsic Ricci form receives the direction `ν` before the field index `σ`.
Keeping this order avoids appealing to a symmetry theorem in the contraction.

## ii. Key results

- `christoffelMap_eq_christoffel` identifies the connection coefficients at a point.
- `riemannInChartLM_basis` expresses the components in the spacetime basis.
- `ricciScalar_eq_scalarCurvatureInChart` identifies the two contractions.
- `curvatureTensor_eq_sum_riemannComp_mul` gives the curvature operator on every tangent vector.
- `satisfiesEinstein_iff_ofChart` tests the equation in the preferred chart at each point.
- `satisfiesEinstein_iff_components` gives the converse on a regular spacetime patch.

## iii. Table of contents

- A. Connection coefficients and curvature in a frame
- B. Comparison with a Levi-Civita connection

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3.
  [ref: oneill_1983_semi_riemannian]
-/

/-!
## A. Connection coefficients and curvature in a frame
-/

public section

open scoped Manifold ContDiff Topology
open PseudoRiemannian Lorentz.Vector Filter

namespace GeneralRelativity.CoordinateMetric

variable {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}

/-- Lowering the output index reduces equality of the Christoffel maps to the Koszul identity. -/
lemma christoffelMap_eq_christoffel (hx : x ∈ C.domain) (hg : DifferentiableAt ℝ C.metricForm x) :
    C.christoffelMap x = PseudoRiemannian.christoffel C.metricForm x := by
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦
    (C.metricForm_isInvertible hx).injective (ContinuousLinearMap.ext fun w ↦ ?_)
  rw [C.metricForm_christoffelMap hx hg, PseudoRiemannian.apply_christoffel
    (C.metricForm_isInvertible hx)]

section Chart

variable (hdom : C.domain ∈ 𝓝 x) (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ C.metricForm z)
  (hΓ : DifferentiableAt ℝ C.christoffelMap x)

include hdom hg hΓ

/-- If the metric is differentiable on a regular neighbourhood, the connection coefficients
need only be differentiable at the evaluation point. -/
lemma riemannInChartLM_basis (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    riemannInChartLM C.metricForm x (basis ν) (basis σ) (basis μ) ρ =
      C.riemannComp x ρ σ μ ν := by
  have he : C.christoffelMap =ᶠ[𝓝 x] PseudoRiemannian.christoffel C.metricForm := by
    filter_upwards [hdom, hg] with y hy hdy using C.christoffelMap_eq_christoffel hy hdy
  simp only [riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk, ← he.fderiv_eq, ← he.eq_of_nhds,
    Lorentz.Vector.apply_sub, Lorentz.Vector.apply_add, C.fderiv_christoffelMap_basis hΓ,
    riemannComp_formula, Finset.sum_sub_distrib]
  rw [C.christoffelMap_basis_left, C.christoffelMap_basis_left]
  simp only [christoffelMap_basis, add_sub_assoc]

/-- The diagonal of the curvature endomorphism contracts the first and third indices. -/
lemma ricciComp_eq_ricciInChart (σ ν : Fin 1 ⊕ Fin d) :
    C.ricciComp x σ ν = ricciInChart C.metricForm x (basis ν) (basis σ) := by
  rw [ricciInChart_apply, LinearMap.trace_eq_matrix_trace ℝ basis, C.ricciComp_def]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, basis_repr_apply,
    C.riemannInChartLM_basis hdom hg hΓ]

/-- Contracting with the inverse matrix is the trace after raising one index. -/
lemma ricciScalar_eq_scalarCurvatureInChart :
    C.ricciScalar x = scalarCurvatureInChart C.metricForm x := by
  have hx := mem_of_mem_nhds hdom
  rw [scalarCurvatureInChart, C.trace_inverse_comp hx, C.ricciScalar_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    congrArg₂ (· * ·) (C.ginvComp_symm hx j i) (C.ricciComp_eq_ricciInChart hdom hg hΓ j i)

end Chart

/-!
## B. Comparison with a Levi-Civita connection
-/

open Bundle FiberBundle CovariantDerivative

section Manifold

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (SpaceTime d) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I 2 M]
  [∀ y : M, PseudoInnerProductSpace ℝ (TangentSpace I y)]
  [IsContMDiffPseudoRiemannianBundle I 1 (SpaceTime d) (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I (SpaceTime d) (TangentSpace I : M → Type _)}
  {p y : M}

private lemma eventually_differentiableAt_metricForm
    (hx : x ∈ (extChartAt I p).target) (hG : C.metricForm =ᶠ[𝓝 x] metricInChart I p) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ C.metricForm z := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have ho := isOpen_extChartAt_target (I := I) p
  filter_upwards [ho.mem_nhds hx, hG.eventually_nhds] with z hz he
  exact (((contDiffOn_metricInChart (I := I) (n := 1) p).contDiffAt
    (ho.mem_nhds hz)).differentiableAt one_ne_zero).congr_of_eventuallyEq he

/-- Agreement of the metrics on a neighbourhood identifies the connection coefficients there.
The coordinate metric may be defined on a smaller patch than the chart. -/
lemma christoffelMap_eventuallyEq_connectionCoeff (hcov : cov.IsPseudoLeviCivitaConnection)
    (hx : x ∈ (extChartAt I p).target) (hdom : C.domain ∈ 𝓝 x)
    (hG : C.metricForm =ᶠ[𝓝 x] metricInChart I p) :
    C.christoffelMap =ᶠ[𝓝 x] cov.connectionCoeff p := by
  refine EventuallyEq.trans ?_ (hcov.connectionCoeff_eventuallyEq_christoffel hx).symm
  filter_upwards [hdom, C.eventually_differentiableAt_metricForm hx hG, hG.eventually_nhds]
    with z hz hd he
  exact (C.christoffelMap_eq_christoffel hz hd).trans
    (Filter.EventuallyEq.christoffel_eq he)

variable [T2Space M] [ContMDiffVectorBundle 2 (SpaceTime d) (TangentSpace I : M → Type _) I]
  [ContMDiffCovariantDerivative cov 1]

private lemma differentiableAt_christoffelMap_of_chart (hcov : cov.IsPseudoLeviCivitaConnection)
    (hx : x ∈ (extChartAt I p).target) (hdom : C.domain ∈ 𝓝 x)
    (hG : C.metricForm =ᶠ[𝓝 x] metricInChart I p) : DifferentiableAt ℝ C.christoffelMap x := by
  have he := C.christoffelMap_eventuallyEq_connectionCoeff hcov hx hdom hG
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) (SpaceTime d) (TangentSpace I : M → Type _) I := by
    norm_num
    infer_instance
  have hc : ContDiffOn ℝ 1 (cov.connectionCoeff p) (extChartAt I p).target :=
    (cov.contDiffOn_connectionCoeff (n := 1) (by norm_num) p).mono fun z hz ↦
      ⟨hz, by simpa using (extChartAt I p).map_target hz⟩
  exact ((hc.contDiffAt ((isOpen_extChartAt_target p).mem_nhds hx)).differentiableAt
    one_ne_zero).congr_of_eventuallyEq he

/-- The curvature commutator on an arbitrary vector, in a spacetime frame. In particular
the mixed components determine its value independently of the extension of that vector. -/
lemma curvatureTensor_eq_sum_riemannComp_mul (hcov : cov.IsPseudoLeviCivitaConnection)
    (hy : y ∈ (chartAt H p).source) (hdom : C.domain ∈ 𝓝 (extChartAt I p y))
    (hG : C.metricForm =ᶠ[𝓝 (extChartAt I p y)] metricInChart I p) (ρ μ ν : Fin 1 ⊕ Fin d)
    (w : TangentSpace I y) :
    let e := trivializationAt (SpaceTime d) (TangentSpace I) p
    e.continuousLinearMapAt ℝ y
        (cov.curvatureTensor y (e.symmL ℝ y (basis μ)) (e.symmL ℝ y (basis ν)) w) ρ =
      ∑ σ, C.riemannComp (extChartAt I p y) ρ σ μ ν * e.continuousLinearMapAt ℝ y w σ := by
  intro e
  have hx := (extChartAt I p).map_source (x := y) (by simpa using hy)
  have hg := C.eventually_differentiableAt_metricForm hx hG
  have hΓ := C.differentiableAt_christoffelMap_of_chart hcov hx hdom hG
  have ht : y ∈ e.baseSet := by simpa [e] using hy
  let R := (e.continuousLinearMapAt ℝ y).comp
    ((cov.curvatureTensor y (e.symmL ℝ y (basis μ)) (e.symmL ℝ y (basis ν))).comp (e.symmL ℝ y))
  have hr (σ : Fin 1 ⊕ Fin d) : R (basis σ) ρ = C.riemannComp (extChartAt I p y) ρ σ μ ν := by
    rw [← C.riemannInChartLM_basis hdom hg hΓ, riemannInChartLM_congr hG]
    dsimp only [R, e, ContinuousLinearMap.comp_apply]
    rw [hcov.continuousLinearMapAt_curvatureTensor hy]
    rfl
  have h := congrFun (map_apply_eq_basis_mulVec R.toLinearMap (e.continuousLinearMapAt ℝ y w)) ρ
  simp only [Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply, basis_repr_apply,
    ContinuousLinearMap.coe_coe, hr] at h
  simpa only [R, ContinuousLinearMap.comp_apply, e.symmL_continuousLinearMapAt ht] using h

/-- The Ricci tensor of the connection in an arbitrary chart, in the slot
order of the coordinate contraction. -/
lemma ricciComp_eq_ricci (hcov : cov.IsPseudoLeviCivitaConnection)
    (hy : y ∈ (chartAt H p).source) (hdom : C.domain ∈ 𝓝 (extChartAt I p y))
    (hG : C.metricForm =ᶠ[𝓝 (extChartAt I p y)] metricInChart I p) (σ ν : Fin 1 ⊕ Fin d) :
    C.ricciComp (extChartAt I p y) σ ν =
      cov.ricci y ((trivializationAt (SpaceTime d) (TangentSpace I) p).symmL ℝ y (basis ν))
        ((trivializationAt (SpaceTime d) (TangentSpace I) p).symmL ℝ y (basis σ)) := by
  have hx := (extChartAt I p).map_source (x := y) (by simpa using hy)
  have hg := C.eventually_differentiableAt_metricForm hx hG
  have hΓ := C.differentiableAt_christoffelMap_of_chart hcov hx hdom hG
  rw [C.ricciComp_eq_ricciInChart hdom hg hΓ, ricci_symmL_eq_ricciInChart hcov hy,
    ricciInChart_apply, ricciInChart_apply, riemannInChartLM_congr hG]

/-- The Einstein components are the values of the intrinsic Einstein tensor on the chart frame.
Regularity of the connection supplies the derivatives of the Christoffel symbols. -/
lemma einsteinComp_eq_einsteinTensor (hcov : cov.IsPseudoLeviCivitaConnection)
    (hy : y ∈ (chartAt H p).source) (hdom : C.domain ∈ 𝓝 (extChartAt I p y))
    (hG : C.metricForm =ᶠ[𝓝 (extChartAt I p y)] metricInChart I p) (σ ν : Fin 1 ⊕ Fin d) :
    C.einsteinComp (extChartAt I p y) σ ν =
      cov.einsteinTensor y ((trivializationAt (SpaceTime d) (TangentSpace I) p).symmL ℝ y (basis ν))
        ((trivializationAt (SpaceTime d) (TangentSpace I) p).symmL ℝ y (basis σ)) := by
  have hx := (extChartAt I p).map_source (x := y) (by simpa using hy)
  have hg := C.eventually_differentiableAt_metricForm hx hG
  have hΓ := C.differentiableAt_christoffelMap_of_chart hcov hx hdom hG
  rw [einsteinComp_def, C.ricciComp_eq_ricci hcov hy hdom hG,
    C.ricciScalar_eq_scalarCurvatureInChart hdom hg hΓ, scalarCurvatureInChart_congr hG,
    C.gComp_symm _ σ ν, ← C.metricForm_basis, hG.eq_of_nhds, metricInChart_apply hy,
    einsteinTensor_apply, scalarCurvature_eq_scalarCurvatureInChart hcov hy]
  ring

/-- Einstein's equation at a point can be checked in any one coordinate frame. The stress
tensor need not be symmetric, and the criterion works also for zero coupling. -/
lemma einsteinTensor_add_smul_eq_iff_components (hcov : cov.IsPseudoLeviCivitaConnection)
    (hy : y ∈ (chartAt H p).source) (hdom : C.domain ∈ 𝓝 (extChartAt I p y))
    (hG : C.metricForm =ᶠ[𝓝 (extChartAt I p y)] metricInChart I p) (Λ κ : ℝ)
    (T : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :
    cov.einsteinTensor y + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) = κ • T ↔
      ∀ σ ν, C.einsteinComp (extChartAt I p y) σ ν + Λ * C.gComp (extChartAt I p y) σ ν =
        κ * T ((trivializationAt (SpaceTime d) (TangentSpace I) p).symmL ℝ y (basis ν))
          ((trivializationAt (SpaceTime d) (TangentSpace I) p).symmL ℝ y (basis σ)) := by
  let e := trivializationAt (SpaceTime d) (TangentSpace I) p
  have ht : y ∈ e.baseSet := by simpa [e] using hy
  let b := basis.map (e.continuousLinearEquivAt ℝ y ht).toLinearEquiv.symm
  have hb (i : Fin 1 ⊕ Fin d) : b i = e.symmL ℝ y (basis i) := by
    simp [b, ← e.symm_continuousLinearEquivAt_eq ht]
  have hcomp (σ ν : Fin 1 ⊕ Fin d) :
      C.einsteinComp (extChartAt I p y) σ ν + Λ * C.gComp (extChartAt I p y) σ ν =
        cov.einsteinTensor y (b ν) (b σ) + Λ * pseudoInner ℝ (b ν) (b σ) := by
    rw [hb, hb, C.einsteinComp_eq_einsteinTensor hcov hy hdom hG, C.gComp_symm _ σ ν,
      ← C.metricForm_basis, hG.eq_of_nhds, metricInChart_apply hy]
  constructor
  · intro h σ ν
    rw [hcomp, (einsteinTensor_add_smul_eq_iff_apply.mp h) (b ν) (b σ), hb, hb]
  · intro h
    refine ContinuousLinearMap.coe_injective (b.ext fun ν ↦ ?_)
    refine ContinuousLinearMap.coe_injective (b.ext fun σ ↦ ?_)
    have h' := h σ ν
    rw [hcomp, hb, hb] at h'
    simp only [ContinuousLinearMap.coe_coe, add_apply, smul_apply, smul_eq_mul, hb]
    exact h'

/-- The intrinsic equation holds precisely when the components in the preferred chart at each
point satisfy it. No derivatives of the stress tensor occur. -/
lemma satisfiesEinstein_iff_ofChart [ContMDiffCovariantDerivative
    (pseudoLeviCivitaConnection I M) 1] (Λ κ : ℝ)
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :
    SatisfiesEinstein I M Λ κ T ↔ ∀ (y : M) σ ν,
      (ofChart I y).einsteinComp (extChartAt I y y) σ ν +
        Λ * (ofChart I y).gComp (extChartAt I y y) σ ν =
          κ * formInChart y T (extChartAt I y y) (basis ν) (basis σ) := by
  refine forall_congr' fun y ↦ ?_
  have hy := mem_chart_source H y
  have hz := (extChartAt I y).map_source (x := y) (by simp)
  have ho := (isOpen_extChartAt_target y).mem_nhds hz
  have he : (ofChart I y).metricForm =ᶠ[𝓝 (extChartAt I y y)] metricInChart I y :=
    eventually_of_mem ho fun _ h ↦ metricForm_ofChart h
  simp only [formInChart_apply hy]
  exact (ofChart I y).einsteinTensor_add_smul_eq_iff_components
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) hy ho he Λ κ (T y)

end Manifold

/-- Coordinate Ricci components on a regular open patch of spacetime. -/
lemma ricciComp_eq_ricci_on_patch {U : TopologicalSpace.Opens (SpaceTime d)}
    (hU : (U : Set (SpaceTime d)) ⊆ C.domain)
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun z ↦ C.gComp z i j) U)
    (y : U) (σ ν : Fin 1 ⊕ Fin d) :
    letI := C.tangentPseudoInner hU
    letI := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
    C.ricciComp y σ ν = (pseudoLeviCivitaConnection 𝓘(ℝ, SpaceTime d) U).ricci y
      (basis ν) (basis σ) := by
  let _ := C.tangentPseudoInner hU
  let _ := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
  have hdom : C.domain ∈ 𝓝 (extChartAt 𝓘(ℝ, SpaceTime d) y y) := by
    rw [U.extChartAt_eq_coe]
    exact mem_of_superset (U.isOpen.mem_nhds y.2) hU
  have he : C.metricForm =ᶠ[𝓝 (extChartAt 𝓘(ℝ, SpaceTime d) y y)]
      metricInChart 𝓘(ℝ, SpaceTime d) y := by
    rw [U.extChartAt_eq_coe]
    exact (TopologicalSpace.Opens.metricInChart_eventuallyEq
      (g := C.metricForm) (fun _ _ _ ↦ rfl) y y).symm
  have h := C.ricciComp_eq_ricci
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, SpaceTime d))
    (U.mem_chartAt_source y y) hdom he σ ν
  simp only [U.extChartAt_eq_coe, U.symmL_trivializationAt] at h
  exact h

/-- On an open regular patch the coordinate equations for a twice continuously differentiable
metric are equivalent to the intrinsic equation for its tangent-space pairing. -/
lemma satisfiesEinstein_iff_components {U : TopologicalSpace.Opens (SpaceTime d)}
    (hU : (U : Set (SpaceTime d)) ⊆ C.domain)
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun z ↦ C.gComp z i j) U) (Λ κ : ℝ)
    (T : Π y : U, TangentSpace 𝓘(ℝ, SpaceTime d) y →L[ℝ]
      TangentSpace 𝓘(ℝ, SpaceTime d) y →L[ℝ] ℝ) :
    letI := C.tangentPseudoInner hU
    letI := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
    SatisfiesEinstein 𝓘(ℝ, SpaceTime d) U Λ κ T ↔ ∀ (y : U) σ ν,
      C.einsteinComp y σ ν + Λ * C.gComp y σ ν = κ * T y (basis ν) (basis σ) := by
  let _ := C.tangentPseudoInner hU
  let _ := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
  refine forall_congr' fun y ↦ ?_
  have hdom : C.domain ∈ 𝓝 (extChartAt 𝓘(ℝ, SpaceTime d) y y) := by
    rw [U.extChartAt_eq_coe]
    exact mem_of_superset (U.isOpen.mem_nhds y.2) hU
  have he : C.metricForm =ᶠ[𝓝 (extChartAt 𝓘(ℝ, SpaceTime d) y y)]
      metricInChart 𝓘(ℝ, SpaceTime d) y := by
    rw [U.extChartAt_eq_coe]
    exact (TopologicalSpace.Opens.metricInChart_eventuallyEq
      (g := C.metricForm) (fun _ _ _ ↦ rfl) y y).symm
  have h := C.einsteinTensor_add_smul_eq_iff_components
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, SpaceTime d))
    (U.mem_chartAt_source y y) hdom he Λ κ (T y)
  simp only [U.extChartAt_eq_coe, U.symmL_trivializationAt] at h
  exact h

end GeneralRelativity.CoordinateMetric
