/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Coordinates
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PseudoMetric
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
public import PhyslibAlpha.Relativity.General.CoordinateMetric.PseudoRiemannian

/-!
# Covariant derivatives on a coordinate patch

The Levi-Civita connection on a regular patch and its action on differentiable vector fields.

## i. Overview

On any open subset of the regular domain the metric gives a pairing on the tangent bundle.
Evaluating the torsion and covariant derivative of this pairing on constant fields identifies
the two tensors with the symmetry and compatibility equations for the Christoffel map.

## ii. Key results

- `CoordinateMetric.covariantDerivative_const_iff` characterizes the Christoffel map at a point
  by the vanishing of the torsion and the covariant derivative of the metric there.

- `CoordinateMetric.torsion_eq_zero_and_isPseudoMetricCompatible_ofChristoffel`
  gives a torsion-free metric connection.
- `CoordinateMetric.covariantDerivative_apply` determines its action on differentiable fields.

## iii. Table of contents

- A. Torsion and metric compatibility in a coordinate frame

## iv. References

- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Chapter 3,
  Levi-Civita Connections. [ref: oneill_1983_semi_riemannian]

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

/-- The Christoffel formula gives a torsion-free metric connection on any regular open patch
with continuously differentiable metric components. -/
lemma torsion_eq_zero_and_isPseudoMetricCompatible_ofChristoffel :
    letI := C.tangentPseudoInner hU
    letI := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
    let conn := ofChristoffel (fun x : U ↦ C.christoffelMap x)
    conn.torsion = 0 ∧ conn.IsPseudoMetricCompatible := by
  let _ := C.tangentPseudoInner hU
  let _ := (C.isContMDiffPseudoRiemannianBundle_iff hU).mpr hg
  let Γ := fun x : U ↦ C.christoffelMap x
  have h (x : U) := (C.covariantDerivative_const_iff hU hg (ofChristoffel Γ) x).mp
    (ofChristoffel_apply_const Γ x)
  exact ⟨funext fun x => (h x).1, funext fun x => (h x).2⟩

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
  have h := (C.covariantDerivative_const_iff hU hg cov x).mpr ⟨ht, hm⟩
  have he := cov.eq_of_apply_const (ofChristoffel Γ) x
    (fun a b ↦ (h a b).trans (ofChristoffel_apply_const Γ x a b).symm)
    ((mdifferentiableAt_vectorField_iff (U := U) (𝕜 := ℝ) Y x).mpr hY)
  exact (DFunLike.congr_fun he u).trans (ofChristoffel_apply Γ Y x u)

end GeneralRelativity.CoordinateMetric
