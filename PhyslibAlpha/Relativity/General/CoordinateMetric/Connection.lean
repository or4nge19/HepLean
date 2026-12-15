/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Coordinates
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PseudoMetric
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
public import PhyslibAlpha.Relativity.General.CoordinateMetric.PseudoRiemannian
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann

/-!
# Covariant derivatives on a coordinate patch

The Levi-Civita connection on a regular patch and its action on differentiable vector fields.

## i. Overview

On any open subset of the regular domain the metric gives a pairing on the tangent bundle.
Evaluating the torsion and covariant derivative of this pairing on constant fields identifies
the two tensors with the symmetry and compatibility equations for the Christoffel map.
On a varying field, the commutator of the resulting covariant derivatives recovers
the mixed Riemann components in Physlib's index order. Tracing the first and output slots
gives the Ricci form. Physlib places its two arguments in the reverse order. Symmetry of
the inverse metric suffices to compute scalar curvature without assuming Ricci symmetry.

## ii. Key results

- `CoordinateMetric.covariantDerivative_const_iff` characterizes the Christoffel map at a point
  by the vanishing of the torsion and the covariant derivative of the metric there.
- `CoordinateMetric.torsion_eq_zero_and_isPseudoMetricCompatible_ofChristoffel`
  gives a torsion-free metric connection.
- `CoordinateMetric.covariantDerivative_apply` determines its action on differentiable fields.
- `CoordinateMetric.commutator_eq_sum_riemannComp_mul` computes the action of curvature.
- `CoordinateMetric.ricciComp_eq_ricciContraction` identifies Ricci components with a trace.
- `CoordinateMetric.einsteinComp_eq_ricciContraction_sub_smul` subtracts half the scalar curvature
  times the metric from the Ricci form.

## iii. Table of contents

- A. Torsion and metric compatibility in a coordinate frame
- B. Curvature of the coordinate connection
- C. Ricci and Einstein curvature

## iv. References

- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Chapter 3,
  Levi-Civita Connections and Curvature. [ref: oneill_1983_semi_riemannian]
- S. M. Carroll, *Lecture Notes on General Relativity* (1997), Eq. (3.67)
  (https://arxiv.org/pdf/gr-qc/9712019#page=83) and Eqs. (3.90), (3.92) and (3.95)
  (https://arxiv.org/pdf/gr-qc/9712019#page=88). [ref: Carroll1997]

-/

@[expose] public section

open scoped Manifold ContDiff Topology
open CovariantDerivative

namespace GeneralRelativity.CoordinateMetric

/-!

## A. Torsion and metric compatibility in a coordinate frame

-/

variable {d : ℕ} (C : CoordinateMetric d) {U : TopologicalSpace.Opens (SpaceTime d)}
  (hU : (U : Set (SpaceTime d)) ⊆ C.domain)
  (hg : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ C.gComp z i j) U)
  (cov : CovariantDerivative 𝓘(ℝ, SpaceTime d) (SpaceTime d)
    (TangentSpace 𝓘(ℝ, SpaceTime d) : U → Type _))

/-- The covariant derivative of the metric on constant fields is the derivative of the
pairing minus one correction for each covariant slot. No torsion hypothesis is needed. -/
lemma derivPseudoMetricTensor_apply_const (x : U) (u v w : SpaceTime d) :
    letI := C.tangentPseudoInner hU
    letI := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
    cov.derivPseudoMetricTensor x v w u =
      fderiv ℝ C.metricForm x.val u v w - C.metricForm x (cov (fun _ ↦ v) x u) w -
        C.metricForm x v (cov (fun _ ↦ w) x u) := by
  let _ := C.tangentPseudoInner hU
  let _ := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
  let P (v : SpaceTime d) : ∀ y : U, TangentSpace 𝓘(ℝ, SpaceTime d) y := fun _ ↦ v
  have hd (v : SpaceTime d) := (mdifferentiableAt_vectorField_iff (P v) x).mpr
    (mdifferentiableAt_const (c := v))
  have hreg : ContDiffAt ℝ 1 C.metricForm x.val :=
    C.contDiffAt_metricForm_iff.mpr fun i j ↦ (hg i j x x.2).contDiffAt (U.isOpen.mem_nhds x.2)
  have hdiff := hreg.differentiableAt one_ne_zero
  have he : mvfderiv 𝓘(ℝ, SpaceTime d)
      ((fun z ↦ C.metricForm z v w) ∘ (Subtype.val : U → SpaceTime d)) x u =
      fderiv ℝ (fun z ↦ C.metricForm z v w) x.val u := by
    rw [mvfderiv, mfderiv_comp_subtypeVal, mfderiv_eq_fderiv]
    rfl
  rw [C.fderiv_metricForm_apply hdiff, ← he]
  exact cov.derivPseudoMetricTensor_apply (hd v) (hd w) u

/-- The Christoffel formula for constant vector fields at a point holds precisely when
the connection is torsion-free and preserves the metric at that point. -/
lemma covariantDerivative_const_iff (x : U) :
    letI := C.tangentPseudoInner hU
    letI := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
    (∀ u v : SpaceTime d, cov (fun _ ↦ v) x u = C.christoffelMap x u v) ↔
      cov.torsion x = 0 ∧ cov.derivPseudoMetricTensor x = 0 := by
  let _ := C.tangentPseudoInner hU
  let _ := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
  let P (v : SpaceTime d) : ∀ y : U, TangentSpace 𝓘(ℝ, SpaceTime d) y := fun _ ↦ v
  let A (u v : SpaceTime d) : SpaceTime d := cov (P v) x u
  have ht (u v : SpaceTime d) : cov.torsion x u v = A u v - A v u :=
    cov.torsion_apply_const x u v
  have hreg : ContDiffAt ℝ 1 C.metricForm x.val :=
    C.contDiffAt_metricForm_iff.mpr fun i j ↦ (hg i j x x.2).contDiffAt (U.isOpen.mem_nhds x.2)
  have hdiff := hreg.differentiableAt one_ne_zero
  have hm (u v w : SpaceTime d) : cov.derivPseudoMetricTensor x v w u =
      fderiv ℝ C.metricForm x.val u v w - C.metricForm x (A u v) w -
        C.metricForm x v (A u w) :=
    C.derivPseudoMetricTensor_apply_const hU hg cov x u v w
  constructor
  · intro h
    have he (u v : SpaceTime d) : A u v = C.christoffelMap x u v := h u v
    have tor (u v : SpaceTime d) : cov.torsion x u v = 0 := by
      rw [ht, he, he, C.christoffelMap_symm, sub_self]
      rfl
    have met (u v w : SpaceTime d) : cov.derivPseudoMetricTensor x v w u = 0 := by
      rw [hm, he, he, C.fderiv_metricForm_eq (hU x.2) hdiff, add_sub_cancel_left, sub_self]
    exact ⟨ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => tor u v,
      ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
        ContinuousLinearMap.ext fun u => met u v w⟩
  · rintro ⟨h₁, h₂⟩
    refine C.eq_christoffelMap_of_symm_of_compatible (hU x.2) hdiff A ?_ ?_
    · intro u v
      apply sub_eq_zero.mp
      rw [← ht, h₁]
      rfl
    · intro u v w
      rw [← sub_eq_zero, ← sub_sub, ← hm, h₂]
      rfl

include hg in
/-- The Christoffel formula gives a torsion-free metric connection on any regular open patch
with continuously differentiable metric components. -/
lemma torsion_eq_zero_and_isPseudoMetricCompatible_ofChristoffel :
    letI := C.tangentPseudoInner hU
    let conn := ofChristoffel (fun x : U ↦ C.christoffelMap x)
    conn.torsion = 0 ∧ conn.IsPseudoMetricCompatible := by
  let _ := C.tangentPseudoInner hU
  let _ := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
  let Γ := fun x : U ↦ C.christoffelMap x
  have h (x : U) := (C.covariantDerivative_const_iff hU hg (ofChristoffel Γ) x).mp
    (ofChristoffel_apply_const Γ x)
  exact ⟨funext fun x => (h x).1,
    (ofChristoffel Γ).isPseudoMetricCompatible_iff_derivPseudoMetricTensor_eq_zero.mpr
      (funext fun x => (h x).2)⟩

/-- At a point where torsion and the covariant derivative of the metric vanish, the
connection is determined on every vector field differentiable there. -/
lemma covariantDerivative_apply (x : U) {Y : U → SpaceTime d}
    (hY : MDifferentiableAt 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, SpaceTime d) Y x) (u : SpaceTime d) :
    letI := C.tangentPseudoInner hU
    letI := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
    cov.torsion x = 0 → cov.derivPseudoMetricTensor x = 0 →
      cov Y x u = mvfderiv 𝓘(ℝ, SpaceTime d) Y x u + C.christoffelMap x u (Y x) := by
  let _ := C.tangentPseudoInner hU
  let _ := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
  intro ht hm
  let Γ := fun x : U ↦ C.christoffelMap x
  have h := C.torsion_eq_zero_and_isPseudoMetricCompatible_ofChristoffel hU hg
  have hmetric :=
    (ofChristoffel Γ).isPseudoMetricCompatible_iff_derivPseudoMetricTensor_eq_zero.mp h.2
  have he := eq_of_torsion_eq_of_derivPseudoMetricTensor_eq
    (cov := cov) (cov' := ofChristoffel Γ) (ht.trans (congrFun h.1 x).symm)
    (hm.trans (congrFun hmetric x).symm)
    ((mdifferentiableAt_vectorField_iff (U := U) (𝕜 := ℝ) Y x).mpr hY)
  exact (DFunLike.congr_fun he u).trans (ofChristoffel_apply Γ Y x u)

/-!

## B. Curvature of the coordinate connection

-/

open Lorentz.Vector

/-- The mixed components are the matrix entries of the curvature endomorphism. -/
lemma curvatureOfChristoffel_basis {x : SpaceTime d} (hΓ : DifferentiableAt ℝ C.christoffelMap x)
    (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    curvatureOfChristoffel C.christoffelMap x (basis μ) (basis ν) (basis σ) ρ =
      C.riemannComp x ρ σ μ ν := by
  simp only [curvatureOfChristoffel_apply, Lorentz.Vector.apply_sub, Lorentz.Vector.apply_add,
    C.fderiv_christoffelMap_basis hΓ, riemannComp_formula, Finset.sum_sub_distrib]
  rw [C.christoffelMap_basis_left, C.christoffelMap_basis_left]
  simp only [christoffelMap_basis, add_sub_assoc]

/-- The commutator of the coordinate covariant derivatives acts on a varying field
by the mixed Riemann tensor at the point. Differentiability of the first derivative
is required only at the evaluation point. -/
lemma commutator_eq_sum_riemannComp_mul {x : U}
    (hΓ : DifferentiableAt ℝ C.christoffelMap x.val) {Y : SpaceTime d → SpaceTime d}
    (hY : ∀ᶠ z in 𝓝 x.val, DifferentiableAt ℝ Y z)
    (hD : DifferentiableAt ℝ (fderiv ℝ Y) x.val) (ρ μ ν : Fin 1 ⊕ Fin d) :
    let cov := ofChristoffel (C.christoffelMap ∘ (Subtype.val : U → SpaceTime d))
    Lorentz.Vector.coordCLM ρ (cov (fun y ↦ cov (Y ∘ Subtype.val) y (basis ν)) x (basis μ) -
      cov (fun y ↦ cov (Y ∘ Subtype.val) y (basis μ)) x (basis ν)) =
        ∑ σ, C.riemannComp x ρ σ μ ν * Y x σ := by
  let R := curvatureOfChristoffel C.christoffelMap x.val (basis μ) (basis ν)
  have hs : IsSymmSndFDerivAt ℝ Y x.val :=
    second_derivative_symmetric_of_eventually (hY.mono fun _ h ↦ h.hasFDerivAt) hD.hasFDerivAt
  have hc := ofChristoffel_commutator (x := x) hΓ hY.self_of_nhds hD hs (basis μ) (basis ν)
  refine (congrArg (fun z : SpaceTime d ↦ z ρ) hc).trans ?_
  have h := congrFun (map_apply_eq_basis_mulVec R.toLinearMap (Y x)) ρ
  simpa only [Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply, basis_repr_apply,
    ContinuousLinearMap.coe_coe, R, C.curvatureOfChristoffel_basis hΓ] using! h

/-!

## C. Ricci and Einstein curvature

-/

variable {x : SpaceTime d} (hΓ : DifferentiableAt ℝ C.christoffelMap x)

include hΓ

/-- In `R^ρ_{σρν}` the field index `σ` comes first. The intrinsic trace takes the
direction `ν` first. This identity does not require the Ricci form to be symmetric. -/
lemma ricciComp_eq_ricciContraction (σ ν : Fin 1 ⊕ Fin d) :
    C.ricciComp x σ ν =
      (curvatureOfChristoffel C.christoffelMap x).ricciContraction (basis ν) (basis σ) := by
  rw [ContinuousLinearMap.ricciContraction_apply, LinearMap.trace_eq_matrix_trace ℝ basis,
    C.ricciComp_def]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, basis_repr_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.flip_apply, C.curvatureOfChristoffel_basis hΓ]

/-- Scalar curvature is the trace of the Ricci form with one index raised. -/
lemma ricciScalar_eq_trace (hx : x ∈ C.domain) :
    let B := (curvatureOfChristoffel C.christoffelMap x).ricciContraction
    C.ricciScalar x =
      LinearMap.trace ℝ (SpaceTime d) ((C.metricForm x).inverse.comp B).toLinearMap := by
  dsimp only
  rw [C.trace_inverse_comp hx, C.ricciScalar_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    congrArg₂ (· * ·) (C.ginvComp_symm hx j i) (C.ricciComp_eq_ricciContraction hΓ j i)

/-- Subtracting half the scalar curvature times the metric from the Ricci form gives the
Einstein components in any dimension. A derivative of the connection at the point suffices. -/
lemma einsteinComp_eq_ricciContraction_sub_smul (hx : x ∈ C.domain) (σ ν : Fin 1 ⊕ Fin d) :
    let B := (curvatureOfChristoffel C.christoffelMap x).ricciContraction
    let S := LinearMap.trace ℝ (SpaceTime d) ((C.metricForm x).inverse.comp B).toLinearMap
    C.einsteinComp x σ ν = (B - ((1 / 2 : ℝ) * S) • C.metricForm x) (basis ν) (basis σ) := by
  dsimp only
  rw [einsteinComp_def, C.ricciComp_eq_ricciContraction hΓ, C.ricciScalar_eq_trace hΓ hx,
    C.gComp_symm x σ ν, ← C.metricForm_basis]
  rfl

end GeneralRelativity.CoordinateMetric
