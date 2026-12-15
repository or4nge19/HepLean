/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Derivatives of specific functions on manifolds

* The inclusion of an open set.

## i. Overview

An open subset `U` of a charted space carries the restricted
  charts, so `Subtype.val : U → M` is the identity when it is written in them
  (`writtenInExtChartAt_subtype_val`), and its tangent map is the identity of the model space at
  every point (`mfderiv_subtype_val`).
* Continuous linear maps. `HasMFDerivAt.clm_comp` and `HasMFDerivAt.clm_apply` are the manifold
  forms of `HasFDerivAt.clm_comp` and `HasFDerivAt.clm_apply`.
* A continuous family against a frozen vector. If `K y (φ y)` is constant near `x` and `K` is
  continuous at `x`, then `y ↦ K y (φ x)` has derivative `-(K x ∘ T φ)` wherever `φ` has one
  (`HasMFDerivAt.clm_apply_const_of_eventually_eq`; no derivative of `K` is asked). With a
  continuous left inverse of `K` the two maps are differentiable together, so the formula holds
  for `mfderiv` unconditionally (`mfderiv_clm_apply_const_of_eventually_eq`). This computes the
  derivative of the coordinate change of a vector bundle that is only continuous.

## ii. Key results

* `writtenInExtChartAt_subtype_val`
* `HasMFDerivAt.clm_apply`
* `HasMFDerivAt.clm_apply_const_of_eventually_eq`
* `mfderiv_clm_apply_const_of_eventually_eq`

## iii. Table of contents

- A. Derivatives of specific functions on manifolds

## iv. References

* `Mathlib.Analysis.Calculus.FDeriv.CompCLM`
* `Mathlib.Geometry.Manifold.ContMDiff.Basic`
* `Mathlib.Geometry.Manifold.MFDeriv.FDeriv`
-/

/-!
## A. Derivatives of specific functions on manifolds
-/

public section

open Filter Set TopologicalSpace

open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Written in the preferred charts, the inclusion of an open set is the identity on the target
of the chart of `U`. -/
lemma writtenInExtChartAt_subtype_val {U : Opens M} (x : U) {y : E}
    (hy : y ∈ (extChartAt I x).target) :
    writtenInExtChartAt I I x (Subtype.val : U → M) y = y := by
  rw [extChartAt_target] at hy
  have h1 : (Subtype.val : U → M) ((extChartAt I x).symm y) = (extChartAt I (x : M)).symm y :=
    (chartAt H (x : M)).subtypeRestr_symm_apply ⟨x⟩ hy.1
  have h2 : y ∈ (extChartAt I (x : M)).target := by
    rw [extChartAt_target]
    exact ⟨(chartAt H (x : M)).subtypeRestr_target_subset ⟨x⟩ hy.1, hy.2⟩
  exact (congrArg (extChartAt I (x : M)) h1).trans ((extChartAt I (x : M)).right_inv h2)

/-- The inclusion of an open set has the identity as its tangent map. -/
lemma hasMFDerivAt_subtype_val {U : Opens M} (x : U) :
    HasMFDerivAt I I (Subtype.val : U → M) x (ContinuousLinearMap.id 𝕜 E) :=
  ⟨continuous_subtype_val.continuousAt,
    (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin (I := I) x)
        fun _ hy => writtenInExtChartAt_subtype_val x hy)
      (writtenInExtChartAt_subtype_val x (mem_extChartAt_target (I := I) x))⟩

/-- The tangent map of the inclusion of an open set is the identity. -/
lemma mfderiv_subtype_val {U : Opens M} (x : U) :
    mfderiv I I (Subtype.val : U → M) x = ContinuousLinearMap.id 𝕜 E :=
  (hasMFDerivAt_subtype_val x).mfderiv

section CLM

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
variable {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]

/--
Manifold derivative formula for composing two varying continuous linear maps.

This is the manifold analogue of `HasFDerivAt.clm_comp`.
-/
lemma HasMFDerivAt.clm_comp
    {g : M → F₂ →L[𝕜] F₃} {f : M → F₁ →L[𝕜] F₂} {x : M}
    {g' : TangentSpace I x →L[𝕜] (F₂ →L[𝕜] F₃)}
    {f' : TangentSpace I x →L[𝕜] (F₁ →L[𝕜] F₂)}
    (hg : HasMFDerivAt I 𝓘(𝕜, F₂ →L[𝕜] F₃) g x g')
    (hf : HasMFDerivAt I 𝓘(𝕜, F₁ →L[𝕜] F₂) f x f') :
    HasMFDerivAt I 𝓘(𝕜, F₁ →L[𝕜] F₃) (fun y => (g y).comp (f y)) x
      (by
        exact
          ((ContinuousLinearMap.compL 𝕜 F₁ F₂ F₃ (g x)).comp f' +
            ((ContinuousLinearMap.compL 𝕜 F₁ F₂ F₃).flip (f x)).comp g' :
              TangentSpace I x →L[𝕜] (F₁ →L[𝕜] F₃))) := by
  let compMap : (F₂ →L[𝕜] F₃) × (F₁ →L[𝕜] F₂) → F₁ →L[𝕜] F₃ := fun p => p.1.comp p.2
  have hcomp :
      HasMFDerivAt 𝓘(𝕜, (F₂ →L[𝕜] F₃) × (F₁ →L[𝕜] F₂)) 𝓘(𝕜, F₁ →L[𝕜] F₃)
        compMap (g x, f x)
        ((ContinuousLinearMap.compL 𝕜 F₁ F₂ F₃ (g x)).comp
          (ContinuousLinearMap.snd 𝕜 (F₂ →L[𝕜] F₃) (F₁ →L[𝕜] F₂)) +
          ((ContinuousLinearMap.compL 𝕜 F₁ F₂ F₃).flip (f x)).comp
            (ContinuousLinearMap.fst 𝕜 (F₂ →L[𝕜] F₃) (F₁ →L[𝕜] F₂))) := by
    simpa [compMap] using
      ((HasFDerivAt.clm_comp (c := Prod.fst) (d := Prod.snd) (x := (g x, f x))
        hasFDerivAt_fst hasFDerivAt_snd).hasMFDerivAt)
  have hpair :
      HasMFDerivAt I 𝓘(𝕜, (F₂ →L[𝕜] F₃) × (F₁ →L[𝕜] F₂)) (fun y => (g y, f y)) x (g'.prod f') :=
    hg.prodMk hf
  refine (HasMFDerivAt.comp x hcomp hpair).congr_mfderiv ?_
  ext v
  rfl

/--
Manifold derivative formula for applying a varying continuous linear map to a varying vector.

This is the manifold analogue of `HasFDerivAt.clm_apply`.
-/
lemma HasMFDerivAt.clm_apply
    {g : M → F₁ →L[𝕜] F₂} {f : M → F₁} {x : M}
    {g' : TangentSpace I x →L[𝕜] (F₁ →L[𝕜] F₂)}
    {f' : TangentSpace I x →L[𝕜] F₁}
    (hg : HasMFDerivAt I 𝓘(𝕜, F₁ →L[𝕜] F₂) g x g')
    (hf : HasMFDerivAt I 𝓘(𝕜, F₁) f x f') :
    HasMFDerivAt I 𝓘(𝕜, F₂) (fun y => g y (f y)) x
      (by
        exact
          ((g x).comp f' + (ContinuousLinearMap.apply 𝕜 F₂ (f x)).comp g' :
            TangentSpace I x →L[𝕜] F₂)) := by
  let applyMap : (F₁ →L[𝕜] F₂) × F₁ → F₂ := fun p => p.1 p.2
  have happly :
      HasMFDerivAt 𝓘(𝕜, (F₁ →L[𝕜] F₂) × F₁) 𝓘(𝕜, F₂)
        applyMap (g x, f x)
        ((g x).comp (ContinuousLinearMap.snd 𝕜 (F₁ →L[𝕜] F₂) F₁) +
          (ContinuousLinearMap.fst 𝕜 (F₁ →L[𝕜] F₂) F₁).flip (f x)) := by
    simpa [applyMap] using
      ((HasFDerivAt.clm_apply (c := Prod.fst) (u := Prod.snd) (x := (g x, f x))
        hasFDerivAt_fst hasFDerivAt_snd).hasMFDerivAt)
  have hpair :
      HasMFDerivAt I 𝓘(𝕜, (F₁ →L[𝕜] F₂) × F₁) (fun y => (g y, f y)) x (g'.prod f') :=
    hg.prodMk hf
  refine (HasMFDerivAt.comp x happly hpair).congr_mfderiv ?_
  ext v
  rfl

/-- Differentiating a continuous family of linear maps against a frozen vector: if `K y (φ y)` is
constant near `x`, `K` is continuous at `x` and `φ` has derivative `D` at `x`, then
`y ↦ K y (φ x)` has derivative `-(K x ∘ D)` at `x`. -/
lemma HasMFDerivAt.clm_apply_const_of_eventually_eq {K : M → F₁ →L[𝕜] F₂} {φ : M → F₁} {x : M}
    {D : TangentSpace I x →L[𝕜] F₁} (hK : ContinuousAt K x) (hφ : HasMFDerivAt I 𝓘(𝕜, F₁) φ x D)
    (hKφ : ∀ᶠ y in 𝓝 x, K y (φ y) = K x (φ x)) :
    HasMFDerivAt I 𝓘(𝕜, F₂) (fun y => K y (φ x)) x (-((K x).comp D)) := by
  refine ⟨hK.clm_apply continuousAt_const,
    ((HasFDerivWithinAt.clm_apply_const_of_eventually_eq (K := K ∘ (extChartAt I x).symm)
      (φ := φ ∘ (extChartAt I x).symm) ?_ hφ.2 ?_).congr_fderiv ?_).congr (fun y _ => ?_) ?_⟩
  · simpa only [ContinuousWithinAt, Function.comp_apply, extChartAt_to_inv] using
      hK.tendsto.comp (map_extChartAt_symm_nhdsWithin_range (I := I) x).le
  · simpa only [Function.comp_apply, extChartAt_to_inv] using
      Tendsto.eventually (map_extChartAt_symm_nhdsWithin_range (I := I) x).le hKφ
  · exact congrArg (fun L : F₁ →L[𝕜] F₂ => -(L.comp D)) (congrArg K (extChartAt_to_inv x))
  · simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id_eq, extChartAt_to_inv]
  · simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id_eq, extChartAt_to_inv]


/-- The derivative of a continuous family of isomorphisms against a frozen vector: if `L` is
a left inverse of `K` near `x`, both continuous at `x`, and `K y (φ y)` is constant near `x`, then
`y ↦ K y (φ x)` has derivative `-(K x ∘ T φ)` at `x`, whether `φ` is differentiable there or not:
the two maps are differentiable together. -/
lemma mfderiv_clm_apply_const_of_eventually_eq {K : M → F₁ →L[𝕜] F₂} {L : M → F₂ →L[𝕜] F₁}
    {φ : M → F₁} {x : M} (hK : ContinuousAt K x) (hL : ContinuousAt L x)
    (hKφ : ∀ᶠ y in 𝓝 x, K y (φ y) = K x (φ x)) (hLK : ∀ᶠ y in 𝓝 x, ∀ v, L y (K y v) = v) :
    mfderiv I 𝓘(𝕜, F₂) (fun y => K y (φ x)) x = -((K x).comp (mfderiv I 𝓘(𝕜, F₁) φ x)) := by
  by_cases hd : MDifferentiableAt I 𝓘(𝕜, F₁) φ x
  · exact (HasMFDerivAt.clm_apply_const_of_eventually_eq hK hd.hasMFDerivAt hKφ).mfderiv
  refine (mfderiv_zero_of_not_mdifferentiableAt fun hψ => hd
    ((HasMFDerivAt.clm_apply_const_of_eventually_eq hL hψ.hasMFDerivAt
      (hLK.mono fun y hy => (hy _).trans (hLK.self_of_nhds _).symm)).mdifferentiableAt
        |>.congr_of_eventuallyEq
      ((hLK.and hKφ).mono fun y hy => (hy.1 (φ y)).symm.trans (congrArg (L y) hy.2)))).trans
    (ContinuousLinearMap.ext fun u => ?_)
  exact (neg_eq_zero.2 ((congrArg (K x)
    (DFunLike.congr_fun (mfderiv_zero_of_not_mdifferentiableAt hd) u)).trans (map_zero _))).symm

end CLM

end
