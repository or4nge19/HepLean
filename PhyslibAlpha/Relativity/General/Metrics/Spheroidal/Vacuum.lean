/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Connection
public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.EinsteinCurv
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullConvergence

/-!
# Null convergence and the mixed Einstein equation in the spheroidal chart

## i. Overview

On a regular open patch with a C² profile, the radial and polar directions of
`SpheroidalMetric` are orthogonal. Their mixed Einstein component is independent
of the radial profile and vanishes precisely where the cosine of the polar angle vanishes.
These points have empty interior in a regular patch. Consequently any stress tensor satisfying
the Einstein equation must have a nonzero mixed component on an open dense set.

At every point of the patch the Ricci tensor is negative on a radial null vector.
In particular this metric fails null convergence even at the equator.

The obstruction applies to this ansatz for the metric coefficients. It places no
restriction on using spheroidal coordinates for other metrics.

## ii. Key results

* `isContMDiffPseudoRiemannianBundle_iff` characterizes regularity on any open patch.
* `einstein_etaxi_eq` eliminates both scale functions and the focal parameter.
* `ricci_radial_null` computes the exact null contraction.
* `not_nonnegOnNullCone_of_einstein` rules out sources satisfying null energy for `0 ≤ κ`.
* `isOpen_and_dense_mixed_ne_zero` rules out a locally diagonal source.
* `satisfiesEinstein_zero_iff_isEmpty` rules out vacuum for every cosmological constant.

## iii. Table of contents

- A. Regularity of the metric
- B. Coordinate contractions
- C. Intrinsic field equations

## iv. References

The component calculations use `SpheroidalMetric.ricci_tt`, `ricci_xixi` and
`einstein_etaxi`. The intrinsic comparison uses `CoordinateMetric.ricciComp_eq_ricci`
and `CoordinateMetric.satisfiesEinstein_iff_components`.
-/

public section

open scoped Manifold ContDiff Topology
open Filter TopologicalSpace PseudoRiemannian CovariantDerivative

namespace GeneralRelativity.Metrics.Spheroidal.SpheroidalMetric

variable {S : SpheroidalMetric} {U : Opens (SpaceTime 3)}

/-!
## A. Regularity of the metric
-/

/-- On a regular patch the radial profile and the metric have the same regularity. -/
lemma isContMDiffPseudoRiemannianBundle_iff {n : ℕ∞ω}
    (hU : (U : Set (SpaceTime 3)) ⊆ S.regular) :
    letI := S.toCoordinateMetric.tangentPseudoInner (U := U) hU
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, SpaceTime 3) n (SpaceTime 3)
      (TangentSpace 𝓘(ℝ, SpaceTime 3) : U → Type _) ↔
        ContDiffOn ℝ n S.metricFn (radialCoord '' (U : Set (SpaceTime 3))) := by
  let _ := S.toCoordinateMetric.tangentPseudoInner (U := U) hU
  rw [S.toCoordinateMetric.isContMDiffPseudoRiemannianBundle_iff (U := U) hU]
  simp_rw [toCoordinateMetric_gComp]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    exact ((S.contDiffAt_gComp_iff x (hU hx).1).mp fun i j ↦
      (h i j).contDiffAt (U.isOpen.mem_nhds hx)).contDiffWithinAt
  · intro h i j x hx
    have ho : IsOpenMap radialCoord := SpaceTime.isOpenMap_coord (Sum.inr 0)
    exact ((S.contDiffAt_gComp_iff x (hU hx).1).mpr (h.contDiffAt
      ((ho _ U.isOpen).mem_nhds (Set.mem_image_of_mem radialCoord hx))) i j).contDiffWithinAt

/-!
## B. Coordinate contractions
-/

/-- All dependence on the profile and the focal parameter cancels from the mixed
Einstein equation. Only differentiability of the profile near the radius is needed. -/
lemma einstein_etaxi_eq (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hd : ∀ᶠ s in 𝓝 (radialCoord x), DifferentiableAt ℝ S.metricFn s) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 1) (Sum.inr 0) =
      -(Real.cosh (radialCoord x) * Real.sin (polarAngle x) * Real.cos (polarAngle x)) /
        (Real.sinh (radialCoord x) *
          (Real.sinh (radialCoord x) ^ 2 + Real.sin (polarAngle x) ^ 2)) := by
  have ha := S.a_ne_zero hx
  have hr := S.sinh_ne_zero hx
  have hp := S.sin_ne_zero hx
  have hs := S.sinh_sq_add_sin_sq_ne_zero hx
  rw [S.einstein_etaxi x hx hd.self_of_nhds.continuousAt hd hd.self_of_nhds]
  unfold scale axialScale
  field_simp
  ring

/-- The polar cosine gives the exact zero set of the mixed component. -/
lemma einstein_etaxi_eq_zero_iff (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hd : ∀ᶠ s in 𝓝 (radialCoord x), DifferentiableAt ℝ S.metricFn s) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 1) (Sum.inr 0) = 0 ↔
      Real.cos (polarAngle x) = 0 := by
  rw [S.einstein_etaxi_eq x hx hd]
  simp [div_eq_zero_iff, S.sinh_ne_zero hx, S.sin_ne_zero hx, S.sinh_sq_add_sin_sq_ne_zero hx,
    (Real.cosh_pos _).ne']

/-- The diagonal combination along a radial null vector. The derivatives of
the radial profile cancel, even where the polar cosine vanishes. -/
lemma ricci_tt_add_sq_mul_ricci_xixi (S : SpheroidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular)
    (he : ∀ᶠ s in 𝓝 (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (h₂ : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inl 0) (Sum.inl 0) +
      S.metricFn (radialCoord x) ^ 2 * S.toCoordinateMetric.ricciComp x (Sum.inr 0) (Sum.inr 0) =
      -(S.metricFn (radialCoord x) ^ 2) *
        (2 + (Real.sin (polarAngle x) * Real.cos (polarAngle x) /
          (Real.sinh (radialCoord x) ^ 2 + Real.sin (polarAngle x) ^ 2)) ^ 2) := by
  have hf := he.self_of_nhds
  have ha := S.a_ne_zero hx
  have hr := S.sinh_ne_zero hx
  have hp := S.sin_ne_zero hx
  have hs := S.sinh_sq_add_sin_sq_ne_zero hx
  have h₀ := hx.1
  rw [S.ricci_tt x hx hf.continuousAt he hf h₂,
    S.ricci_xixi x hx hf.continuousAt he hf h₂, div_pow,
    mul_pow (Real.sin _) (Real.cos _) 2, Real.cos_sq',
    Real.cosh_sq]
  unfold scale axialScale
  field_simp
  ring

/-!
## C. Intrinsic field equations
-/

variable (hU : (U : Set (SpaceTime 3)) ⊆ S.regular)
  (hf : ContDiffOn ℝ 2 S.metricFn (radialCoord '' (U : Set (SpaceTime 3))))
  {Λ κ : ℝ} {T : Π x : U, TangentSpace 𝓘(ℝ, SpaceTime 3) x →L[ℝ]
    TangentSpace 𝓘(ℝ, SpaceTime 3) x →L[ℝ] ℝ}

/-- A radial null vector and the exact Ricci contraction on it. The estimate
`Ric(v,v) ≤ -2 f²` is sharp at the equator and holds for either sign of the profile. -/
lemma ricci_radial_null (x : U) :
    letI := S.toCoordinateMetric.tangentPseudoInner (U := U) hU
    letI := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
    let f := S.metricFn (radialCoord x)
    let v : TangentSpace 𝓘(ℝ, SpaceTime 3) x :=
      Lorentz.Vector.basis (Sum.inl 0) + f • Lorentz.Vector.basis (Sum.inr 0)
    pseudoInner ℝ v v = 0 ∧
      (pseudoLeviCivitaConnection 𝓘(ℝ, SpaceTime 3) U).ricci x v v =
        -(f ^ 2) * (2 + (Real.sin (polarAngle x) * Real.cos (polarAngle x) /
          (Real.sinh (radialCoord x) ^ 2 + Real.sin (polarAngle x) ^ 2)) ^ 2) := by
  let C := S.toCoordinateMetric
  let _ := C.tangentPseudoInner (U := U) hU
  let _ := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
  let f := S.metricFn (radialCoord x)
  let t : SpaceTime 3 := Lorentz.Vector.basis (Sum.inl 0)
  let r : SpaceTime 3 := Lorentz.Vector.basis (Sum.inr 0)
  have hx := hU x.2
  have h₀ : f ≠ 0 := hx.1
  constructor
  · suffices C.metricForm x (t + f • r) (t + f • r) = 0 from this
    simp only [t, r, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, C.metricForm_basis]
    unfold C
    rw [toCoordinateMetric_gComp, toCoordinateMetric_gComp, toCoordinateMetric_gComp,
      toCoordinateMetric_gComp, gComp_tt, gComp_xixi, gComp_off _ _ (by simp),
      gComp_off _ _ (by simp)]
    unfold f at *
    field_simp
    ring
  · have ho : IsOpenMap radialCoord := SpaceTime.isOpenMap_coord (Sum.inr 0)
    have hd := hf.contDiffAt ((ho _ U.isOpen).mem_nhds (Set.mem_image_of_mem radialCoord x.2))
    have he := (hd.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
    have h₂ := (hd.derivWithin (m := 1) (by norm_num)).differentiableAt_one
    have hz (σ ν : Fin 1 ⊕ Fin 3) :=
      S.ricciComp_eq_zero_of_ne x hx hd.continuousAt he he.self_of_nhds h₂ (σ := σ) (ν := ν)
    have hg := (C.isContMDiffPseudoRiemannianBundle_iff (n := 2) (U := U) hU).mp inferInstance
    have hr := C.ricciComp_eq_ricci_on_patch (U := U) hU hg x
    have htr := hz (σ := Sum.inl 0) (ν := Sum.inr 0) (by simp) (by simp) (by simp)
    have hrt := hz (σ := Sum.inr 0) (ν := Sum.inl 0) (by simp) (by simp) (by simp)
    let R : SpaceTime 3 →L[ℝ] SpaceTime 3 →L[ℝ] ℝ :=
      (pseudoLeviCivitaConnection 𝓘(ℝ, SpaceTime 3) U).ricci x
    have hR (i j : Fin 1 ⊕ Fin 3) :
        R (Lorentz.Vector.basis i) (Lorentz.Vector.basis j) = C.ricciComp x j i := (hr j i).symm
    suffices R (t + f • r) (t + f • r) =
        C.ricciComp x (Sum.inl 0) (Sum.inl 0) + f ^ 2 * C.ricciComp x (Sum.inr 0) (Sum.inr 0)
      from this.trans (S.ricci_tt_add_sq_mul_ricci_xixi x hx he h₂)
    simp only [t, r, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hR]
    unfold C
    rw [htr, hrt]
    ring

/-- This metric violates the null convergence condition at every point. -/
lemma not_nonnegOnNullCone_ricci (x : U) :
    letI := S.toCoordinateMetric.tangentPseudoInner (U := U) hU
    letI := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
    ¬ PseudoInnerProductSpace.NonnegOnNullCone
      ((pseudoLeviCivitaConnection 𝓘(ℝ, SpaceTime 3) U).ricci x) := by
  let _ := S.toCoordinateMetric.tangentPseudoInner (U := U) hU
  let _ := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
  obtain ⟨hn, hr⟩ := ricci_radial_null hU hf x
  intro h
  have h' := h _ hn
  rw [hr] at h'
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (hU x.2).1))
    (by positivity)).not_ge h'

/-- For nonnegative coupling even a pointwise source for this ansatz must
violate the null energy condition, independently of the cosmological constant. -/
lemma not_nonnegOnNullCone_of_einstein (x : U) (hκ : 0 ≤ κ)
    {B : TangentSpace 𝓘(ℝ, SpaceTime 3) x →L[ℝ] TangentSpace 𝓘(ℝ, SpaceTime 3) x →L[ℝ] ℝ} :
    letI := S.toCoordinateMetric.tangentPseudoInner (U := U) hU
    letI := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
    (pseudoLeviCivitaConnection 𝓘(ℝ, SpaceTime 3) U).einsteinTensor x +
      (Λ • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace 𝓘(ℝ, SpaceTime 3) x →L[ℝ] TangentSpace 𝓘(ℝ, SpaceTime 3) x →L[ℝ] ℝ) = κ • B →
      ¬ PseudoInnerProductSpace.NonnegOnNullCone B := by
  let _ := S.toCoordinateMetric.tangentPseudoInner (U := U) hU
  let _ := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
  intro he h
  exact not_nonnegOnNullCone_ricci hU hf x
    (CovariantDerivative.nullConvergence_of_nullEnergy he hκ h)

private lemma mixed_component (y : U) :
    letI := S.toCoordinateMetric.tangentPseudoInner (U := U) hU
    letI := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
    SatisfiesEinstein 𝓘(ℝ, SpaceTime 3) U Λ κ T →
      κ * T y (Lorentz.Vector.basis (Sum.inr 0)) (Lorentz.Vector.basis (Sum.inr 1)) =
        S.toCoordinateMetric.einsteinComp y (Sum.inr 1) (Sum.inr 0) := by
  let _ := S.toCoordinateMetric.tangentPseudoInner (U := U) hU
  let _ := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
  intro h
  have hg := (S.toCoordinateMetric.isContMDiffPseudoRiemannianBundle_iff
    (n := 2) (U := U) hU).mp inferInstance
  refine ((S.toCoordinateMetric.satisfiesEinstein_iff_components (U := U) hU hg Λ κ T).mp h
    y (Sum.inr 1) (Sum.inr 0)).symm.trans ?_
  rw [toCoordinateMetric_gComp, gComp_off _ _ (by simp), mul_zero, add_zero]

/-- The coupled mixed stress is fixed by the angular scales, without any
symmetry or differentiability assumption on the stress tensor. -/
lemma mixed_stress_eq (y : U) :
    letI := S.toCoordinateMetric.tangentPseudoInner (U := U) hU
    letI := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
    SatisfiesEinstein 𝓘(ℝ, SpaceTime 3) U Λ κ T →
      κ * T y (Lorentz.Vector.basis (Sum.inr 0)) (Lorentz.Vector.basis (Sum.inr 1)) =
        -(Real.cosh (radialCoord y) * Real.sin (polarAngle y) * Real.cos (polarAngle y)) /
          (Real.sinh (radialCoord y) *
            (Real.sinh (radialCoord y) ^ 2 + Real.sin (polarAngle y) ^ 2)) := by
  let _ := S.toCoordinateMetric.tangentPseudoInner (U := U) hU
  let _ := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
  intro h
  have he := mixed_component hU hf y h
  have hd := hf.contDiffAt (((show IsOpenMap radialCoord from
    SpaceTime.isOpenMap_coord (Sum.inr 0)) _ U.isOpen).mem_nhds
      (Set.mem_image_of_mem radialCoord y.2))
  exact he.trans (S.einstein_etaxi_eq y (hU y.2)
    ((hd.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero))

/-- The coupled radial-polar stress is nonzero on an open dense subset. -/
lemma isOpen_and_dense_mixed_ne_zero :
    letI := S.toCoordinateMetric.tangentPseudoInner (U := U) hU
    letI := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
    let V := {y : U |
      κ * T y (Lorentz.Vector.basis (Sum.inr 0)) (Lorentz.Vector.basis (Sum.inr 1)) ≠ 0}
    SatisfiesEinstein 𝓘(ℝ, SpaceTime 3) U Λ κ T → IsOpen V ∧ Dense V := by
  let _ := S.toCoordinateMetric.tangentPseudoInner (U := U) hU
  let _ := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
  intro V h
  have he : V = {y : U | Real.cos (polarAngle y) ≠ 0} := by
    ext y
    have hy := hU y.2
    simp only [V, Set.mem_ofPred_eq, mixed_stress_eq hU hf y h]
    simp [div_eq_zero_iff, S.sinh_ne_zero hy, S.sin_ne_zero hy, S.sinh_sq_add_sin_sq_ne_zero hy,
      (Real.cosh_pos _).ne']
  have hp : IsOpenMap (fun y : U ↦ polarAngle y) :=
    (show IsOpenMap polarAngle from SpaceTime.isOpenMap_coord (Sum.inr 1)).comp
      U.isOpen.isOpenMap_subtype_val
  have hc : Continuous (fun y : U ↦ polarAngle y) :=
    (Lorentz.Vector.coordCLM (Sum.inr 1 : Fin 1 ⊕ Fin 3)).continuous.comp continuous_subtype_val
  rw [he]
  refine ⟨isOpen_ne_fun (Real.continuous_cos.comp hc) continuous_const,
    fun x ↦ mem_closure_iff_frequently.mpr ?_⟩
  intro hz
  have hcos : Real.cos =ᶠ[𝓝 (polarAngle x)] fun _ ↦ 0 := by
    have h₀ : {y : U | Real.cos (polarAngle y) = 0} ∈ 𝓝 x :=
      hz.mono fun _ hy ↦ not_not.mp hy
    filter_upwards [hp.image_mem_nhds h₀] with t ht
    obtain ⟨y, hy, rfl⟩ := ht
    exact hy
  have hd := hcos.deriv_eq
  rw [Real.deriv_cos, deriv_const'] at hd
  exact S.sin_ne_zero (hU x.2) (neg_eq_zero.mp hd)

/-- No nonempty regular open patch of this metric family is vacuum, for any Λ. -/
lemma satisfiesEinstein_zero_iff_isEmpty (Λ κ : ℝ) :
    letI := S.toCoordinateMetric.tangentPseudoInner (U := U) hU
    letI := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
    SatisfiesEinstein 𝓘(ℝ, SpaceTime 3) U Λ κ 0 ↔ IsEmpty U := by
  let _ := S.toCoordinateMetric.tangentPseudoInner (U := U) hU
  let _ := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun h x ↦ h.false x |>.elim⟩
  obtain ⟨hn, hr⟩ := ricci_radial_null hU hf x
  have he := CovariantDerivative.ricci_null (h x) hn
  rw [hr] at he
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (hU x.2).1))
    (by positivity)).ne (he.trans (mul_zero κ))

end GeneralRelativity.Metrics.Spheroidal.SpheroidalMetric
