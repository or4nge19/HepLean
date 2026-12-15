/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.LeviCivita
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.VectorSpace
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Affine completeness on conformally rescaled null lines

The affine parameter on a flat null line for `exp (2φ) g` is the integral of the scale
divided by its initial value.

## i. Overview

A lower bound for `φ` along the line ensures the new
parameter covers all of `ℝ`. This works in every signature and requires just a `C¹`
metric. The proof constructs a geodesic directly, without using uniqueness of the spray.

## ii. Key results

* `Continuous.exists_hasDerivAt_inv_comp`
* `mdifferentiableAt_rescaledConstField`
* `rescaledConstField_parallel_of_null`
* `geodesicDomain_eq_univ_exp_two_mul_of_null`

## iii. Table of contents

- A. Affine completeness on conformally rescaled null lines

## iv. References

* `Mathlib.Analysis.Calculus.Deriv.Inverse`
* `Mathlib.Analysis.Calculus.Deriv.MeanValue`
* `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`
-/

/-!
## A. Affine completeness on conformally rescaled null lines
-/

public section

open Filter Set Manifold PseudoRiemannian CovariantDerivative
open Bundle NormedSpace PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

/-- The inverse of the primitive of a continuous speed bounded away from zero
globally solves the reciprocal differential equation. -/
lemma Continuous.exists_hasDerivAt_inv_comp {g : ℝ → ℝ} (hg : Continuous g) {d : ℝ} (hd : 0 < d)
    (hb : ∀ t, d ≤ g t) :
    ∃ s : ℝ → ℝ, s 0 = 0 ∧ ∀ t, HasDerivAt s (g (s t))⁻¹ t := by
  let G := fun u ↦ ∫ t in (0 : ℝ)..u, g t
  have h0 : G 0 = 0 := by simp [G]
  have hG (x : ℝ) : HasDerivAt G (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hm : StrictMono G := strictMono_of_deriv_pos fun x ↦ by
    rw [(hG x).deriv]
    exact hd.trans_le (hb x)
  have he (x : ℝ) : HasDerivAt (fun u ↦ G u - d * u) (g x - d) x := by
    simpa [Pi.sub_def] using (hG x).sub ((hasDerivAt_id' x).const_mul d)
  have hn : Monotone (fun u ↦ G u - d * u) :=
    monotone_of_deriv_nonneg (fun x ↦ (he x).differentiableAt) fun x ↦ by
      rw [(he x).deriv]
      exact sub_nonneg.mpr (hb x)
  have hs : Function.Surjective G := by
    intro y
    let a := |y| / d
    have ha : 0 ≤ a := div_nonneg (abs_nonneg _) hd.le
    have hda : d * a = |y| := mul_div_cancel₀ _ hd.ne'
    have hc : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hG x).continuousAt
    suffices h : y ∈ Icc (G (-a)) (G a) by
      obtain ⟨u, -, hu⟩ := intermediate_value_Icc (neg_le_self ha) hc.continuousOn h
      exact ⟨u, hu⟩
    constructor
    · have h := hn (neg_nonpos.mpr ha)
      dsimp only at h
      rw [mul_neg, hda, h0] at h
      linarith [neg_abs_le y]
    · have h := hn ha
      dsimp only at h
      rw [hda, h0] at h
      linarith [le_abs_self y]
  let e := hm.orderIsoOfSurjective G hs
  refine ⟨e.symm, ?_, fun t ↦ ?_⟩
  · exact (congrArg e.symm h0.symm).trans (e.symm_apply_apply _)
  exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hG _)
    (hd.trans_le (hb _)).ne' (Eventually.of_forall e.apply_symm_apply)

namespace CovariantDerivative

attribute [local instance] tangentPseudoInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [PseudoInnerProductSpace ℝ E]

local notation "I₀" => 𝓘(ℝ, E)
local notation "D₀" => trivialTangent ℝ E
local notation "V₀" => (TangentSpace I₀ : E → Type _)

local instance : IsContMDiffPseudoRiemannianBundle I₀ ω E V₀ := by
  unfold tangentPseudoInnerProductSpace
  infer_instance

variable {φ : E → ℝ}

/-- The field along a null line with velocity normalized at the starting point. -/
@[expose] noncomputable def rescaledConstField (φ : E → ℝ) (x v y : E) : TangentSpace I₀ y :=
  Real.exp (2 * (φ x - φ y)) • v

omit [FiniteDimensional ℝ E] [PseudoInnerProductSpace ℝ E] in
/-- Differentiability of the rescaled constant field. -/
lemma mdifferentiableAt_rescaledConstField (hφ : ContMDiff I₀ 𝓘(ℝ) 1 φ) (x v y : E) :
    MDifferentiableAt I₀ (I₀).tangent (T% (rescaledConstField φ x v)) y := by
  apply TangentBundle.mdifferentiableAt_section_model_space_iff.mpr
  have hc : Differentiable ℝ φ :=
    (contMDiff_iff_contDiff.mp hφ).differentiable one_ne_zero
  exact ((differentiableAt_const (2 : ℝ)).mul
    ((differentiableAt_const (φ x)).sub (hc y))).exp.smul (differentiableAt_const v)

/-- The rescaled null field is parallel in its own direction. -/
lemma rescaledConstField_parallel_of_null (hφ : ContMDiff I₀ 𝓘(ℝ) 1 φ) (x v : E)
    (hv : pseudoInner ℝ v v = 0) (y : E) :
    letI := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E) V₀
      (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul hφ)
    letI := rescaleBy (TangentSpace I₀) (fun u ↦ Real.exp (2 * φ u))
      (fun _ ↦ (Real.exp_pos _).ne')
    pseudoLeviCivitaConnection I₀ E (rescaledConstField φ x v) y
      (rescaledConstField φ x v y) = 0 := by
  let Y := rescaledConstField φ x v
  let a := fun z ↦ Real.exp (2 * (φ x - φ z))
  have hd := mdifferentiableAt_rescaledConstField hφ x v y
  have ht := pseudoLeviCivitaConnection_exp_two_mul_apply hφ (Y := Y) hd (Y y)
  have hu := IsPseudoLeviCivitaConnection.uniqueness I₀
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I₀)
    isPseudoLeviCivitaConnection_trivialTangent (Y := Y) hd (Y y)
  have hn : pseudoInner ℝ (Y y) (Y y) = 0 := by
    have hh : pseudoInner ℝ (a y • v) (a y • v) = 0 := by
      rw [real_pseudoInner_smul_left, pseudoInner_smul_right, hv, mul_zero, mul_zero]
    exact hh
  have hf := (contMDiff_iff_contDiff.mp hφ).differentiable one_ne_zero y
  have ha : DifferentiableAt ℝ a y := by unfold a; fun_prop
  let w := fromTangentSpace (𝕜 := ℝ) y (Y y)
  have hd' : fderiv ℝ a y w = -(2 * a y * mvfderiv I₀ φ y (Y y)) := by
    have h := mvfderiv_exp_two_mul (φ := fun z ↦ φ x - φ z)
      (I := I₀) (mdifferentiableAt_const.sub ((hφ y).mdifferentiableAt one_ne_zero)) (Y y)
    simp only [mvfderiv_eq_fderiv] at h ⊢
    rw [fderiv_const_sub] at h
    simpa [a, w] using h
  have hD : D₀ Y y (Y y) = -(2 * mvfderiv I₀ φ y (Y y)) • Y y := by
    rw [trivialTangent_apply]
    have h : (fun z ↦ fromTangentSpace (𝕜 := ℝ) z (Y z)) = fun z ↦ a z • v := rfl
    have hh : fderiv ℝ (fun z ↦ a z • v) y w =
        -(2 * mvfderiv I₀ φ y (Y y)) • (a y • v) := by
      rw [fderiv_smul_const ha, ContinuousLinearMap.smulRight_apply, hd', smul_smul]
      ring_nf
    rw [h]
    exact hh
  rw [hu, hn, zero_smul, sub_zero, hD, ← add_smul, ← two_mul, neg_smul, neg_add_cancel] at ht
  exact ht


/-- For a conformal deformation of a flat metric, a null direction is complete in
both time directions if the exponent is bounded below along that line. -/
lemma geodesicDomain_eq_univ_exp_two_mul_of_null (hφ : ContMDiff I₀ 𝓘(ℝ) 1 φ) (x v : E)
    (hv : pseudoInner ℝ v v = 0) {b : ℝ} (hb : ∀ t : ℝ, b ≤ φ (x + t • v)) :
    letI := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E) V₀
      (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul hφ)
    letI := rescaleBy (TangentSpace I₀) (fun u ↦ Real.exp (2 * φ u))
      (fun _ ↦ (Real.exp_pos _).ne')
    (pseudoLeviCivitaConnection I₀ E).geodesicDomain ⟨x, v⟩ = univ := by
  let g := fun t : ℝ ↦ Real.exp (2 * (φ (x + t • v) - φ x))
  have hc : Continuous g := by
    have := hφ.continuous
    unfold g
    fun_prop
  have hb' (t : ℝ) : Real.exp (2 * (b - φ x)) ≤ g t :=
    Real.exp_le_exp.mpr (by linarith [hb t])
  obtain ⟨s, hs, hd⟩ := hc.exists_hasDerivAt_inv_comp (Real.exp_pos _) hb'
  let γ := fun t ↦ x + s t • v
  let Y := rescaledConstField φ x v
  have hdγ (t : ℝ) : HasDerivAt γ (Y (γ t) : E) t := by
    have he : (g (s t))⁻¹ = Real.exp (2 * (φ x - φ (γ t))) := by
      unfold g γ
      rw [← Real.exp_neg]
      congr 1
      ring
    have hh := ((hd t).smul_const v).const_add x
    rw [he] at hh
    exact hh
  have hm (t : ℝ) : MDifferentiableAt 𝓘(ℝ) I₀ γ t :=
    mdifferentiableAt_iff_differentiableAt.mpr (hdγ t).differentiableAt
  have hvel : velocity I₀ γ = fun t ↦ (⟨γ t, Y (γ t)⟩ : TangentBundle I₀ E) := by
    funext t
    rw [velocity_model_space, (hdγ t).deriv]
    rfl
  have hvd : MDifferentiable 𝓘(ℝ) (I₀).tangent (velocity I₀ γ) := by
    rw [hvel]
    exact fun t ↦ (mdifferentiableAt_rescaledConstField hφ x v (γ t)).comp t (hm t)
  have he : velocityWithin I₀ γ univ 0 = ⟨x, v⟩ := by
    rw [velocityWithin_univ, hvel]
    have hγ : γ 0 = x := by simp [γ, hs]
    dsimp only
    rw [hγ]
    simp [Y, rescaledConstField]
  have hY := rescaledConstField_parallel_of_null hφ x v hv
  let _ := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E) V₀
    (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul hφ)
  let _ := rescaleBy (TangentSpace I₀) (fun u ↦ Real.exp (2 * φ u))
    (fun _ ↦ (Real.exp_pos _).ne')
  let D := pseudoLeviCivitaConnection I₀ E
  have hgeo : D.IsGeodesicOn γ univ := by
    refine (D.isGeodesicOn_univ_iff_acceleration_eq_zero γ hvd).mpr fun t ↦ ?_
    rw [D.acceleration_eq_covDerivAlong]
    have hV (u : ℝ) : (velocity I₀ γ u).2 = Y (γ u) := by
      exact congrArg (fun z : TangentBundle I₀ E ↦ (z.2 : E)) (congrFun hvel u)
    simp only [hV]
    have hh := D.covDerivAlong_apply_section γ (σ := Y)
      (mdifferentiableAt_rescaledConstField hφ x v _) (hm t)
    exact hh.trans ((congrArg (D Y (γ t)) (hV t)).trans (hY (γ t)))
  have ht := hgeo.subset_geodesicDomain isPreconnected_univ (mem_univ _)
  rw [he] at ht
  exact univ_subset_iff.mp ht

end CovariantDerivative
