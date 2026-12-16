/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.ClassicalFieldTheory.WaveEquation.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.RoughLaplacian
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Connection
public import PhyslibAlpha.Relativity.General.CoordinateMetric.MinkowskiDalembertian

/-!
# Scalar wave operators in spacetime charts

## i. Overview

On an open patch the coordinate Hessian is the Levi-Civita Hessian. Taking its metric
trace identifies the coordinate wave operator with the intrinsic Laplacian. The metric
components are `C¹` on the patch. The scalar field need only be `C²` near the evaluation point.

## ii. Key results

* `GeneralRelativity.CoordinateMetric.covariantHessianForm_eq_hessian`
* `GeneralRelativity.CoordinateMetric.covariantDalembertian_eq_laplacian`
* `WaveEquation.smoothWaveOperator_eq_minkowskiDalembertian`

## iii. Table of contents

- A. Open spacetime patches
- B. The sign of the Minkowski operator

## iv. References

* `PhyslibAlpha.Relativity.General.CoordinateMetric.Hessian`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.RoughLaplacian`
-/

public section

open scoped Manifold ContDiff
open PseudoRiemannian CovariantDerivative

/-!
## A. Open spacetime patches
-/

namespace GeneralRelativity.CoordinateMetric

variable {d : ℕ} (C : CoordinateMetric d) {U : TopologicalSpace.Opens (SpaceTime d)}
  (hU : (U : Set (SpaceTime d)) ⊆ C.domain)
  (hg : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ C.gComp z i j) U)
  {φ : SpaceTime d → ℝ} {x : U}

/-- On the patch, the coordinate Hessian agrees as a bilinear form with the intrinsic
Hessian of the restricted function. -/
lemma covariantHessianForm_eq_hessian (hφ : ContDiffAt ℝ 2 φ x) :
    letI := C.tangentPseudoInner hU
    letI := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
    C.covariantHessianForm φ x =
      (pseudoLeviCivitaConnection 𝓘(ℝ, SpaceTime d) U).hessian
        (CovariantDerivative.trivial 𝓘(ℝ, SpaceTime d) U ℝ) (φ ∘ Subtype.val) x := by
  let _ := C.tangentPseudoInner hU
  let _ := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
  have hd : DifferentiableAt ℝ C.metricForm x :=
    C.differentiableAt_metricForm_iff.mpr fun i j ↦
      ((hg i j).contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt one_ne_zero
  have hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection
    (M := U) 𝓘(ℝ, SpaceTime d)
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [covariantHessianForm_apply, C.christoffelMap_eq_christoffel (hU x.property) hd]
  exact (hcov.hessian_coord_opens (g := C.metricForm) (fun _ _ _ ↦ rfl)
    (x := x) hφ u v).symm

/-- The inverse metric in the coordinate trace raises the same index as the intrinsic
musical isomorphism, in any signature. -/
lemma covariantDalembertian_eq_laplacian (hφ : ContDiffAt ℝ 2 φ x) :
    letI := C.tangentPseudoInner hU
    letI := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
    C.covariantDalembertian φ x = laplacian 𝓘(ℝ, SpaceTime d) (φ ∘ Subtype.val) x := by
  let _ := C.tangentPseudoInner hU
  let _ := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
  have hf : ContMDiffAt 𝓘(ℝ, SpaceTime d) 𝓘(ℝ) 2 (φ ∘ (Subtype.val : U → SpaceTime d)) x :=
    contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr hφ)
  rw [C.covariantDalembertian_eq_trace φ (hU x.property)
      ((hφ.fderiv_right (m := 1) (by rw [one_add_one_eq_two])).differentiableAt one_ne_zero),
    laplacian_eq_metricTrace_hessian hf, PseudoInnerProductSpace.metricTrace_eq_trace_sharpL,
    ← PseudoInnerProductSpace.inverse_flatEquiv,
    C.covariantHessianForm_eq_hessian hU hg (x := x) hφ]
  rfl

end GeneralRelativity.CoordinateMetric

/-!
## B. The sign of the Minkowski operator
-/

namespace WaveEquation

open Minkowski GeneralRelativity.CoordinateMetric

/-- The smooth scalar equation uses positive time square, so the coordinate
d'Alembertian and the smooth field operator have the same sign. -/
lemma smoothWaveOperator_eq_minkowskiDalembertian {d : ℕ} (u : smoothFields d ℝ) :
    (smoothWaveOperator u : SpaceTime d → ℝ) = minkowskiDalembertian u.val := by
  funext x
  rw [smoothWaveOperator_coe, Finset.sum_apply, minkowskiDalembertian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ginvComp_minkowski]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hj ↦ by rw [minkowskiMatrix.off_diag_zero hj.symm, zero_mul])]
  rfl

end WaveEquation
