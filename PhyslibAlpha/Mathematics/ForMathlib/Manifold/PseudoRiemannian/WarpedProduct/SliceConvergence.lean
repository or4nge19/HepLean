/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.FlatRobertsonWalker
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TrappedSurface
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LorentzianLength

/-!
# Convergence of the spatial slices in a flat Robertson–Walker spacetime

The time field is a unit normal.

## i. Overview

The expansion on any future normal is the
product of the dimension, the logarithmic scale derivative and the normal speed.
An affine scale and one spatial dimension give vanishing Ricci curvature.

## ii. Key results

* `isSpacelikeImmersion_flatSlice`
* `cov_flatSlice_time`
* `nullExpansion_flatSlice`
* `ricci_flat_of_deriv_deriv_eq_zero`

## iii. Table of contents

- A. Convergence of the spatial slices in a flat Robertson–Walker spacetime

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TrappedSurface`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LorentzianLength`
-/

/-!
## A. Convergence of the spatial slices in a flat Robertson–Walker spacetime
-/

public section

open Set TopologicalSpace Module PseudoInnerProductSpace CovariantDerivative Bundle
open scoped Manifold ContDiff

namespace PseudoRiemannian

namespace RobertsonWalker

attribute [local instance] tangentPseudoInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J : Opens ℝ} {a : ℝ → ℝ}

local notation "Iₜ" => 𝓘(ℝ, ℝ)
local notation "Iᵥ" => 𝓘(ℝ, V)
local notation "Iₘ" => (ModelWithCorners.prod Iₜ Iᵥ)
local notation "T" => liftB Iₜ Iᵥ (F := V) (unitTime J)

variable {t : J}

local notation "ι" => (fun x : V ↦ (t, x))
local notation "D" => pseudoLeviCivitaConnection Iₘ (J × V)

variable [∀ x : J × V, PseudoInnerProductSpace ℝ (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) x)]
  (hW : letI := (base J).toPseudoInnerProductSpace
    letI := negMetric 𝓘(ℝ, ℝ) J
    letI := negMetric 𝓘(ℝ, V) V
    IsWarpedProduct 𝓘(ℝ, ℝ) 𝓘(ℝ, V) V (a ∘ (Subtype.val : J → ℝ)))
include hW

/-- The spatial slice with its canonical parametrization is spacelike. -/
lemma isSpacelikeImmersion_flatSlice (t : J) :
    IsSpacelikeImmersion Iᵥ Iₘ ∞ (fun x : V ↦ (t, x)) := by
  refine isSpacelikeImmersion_iff.mpr ⟨contMDiff_const.prodMk contMDiff_id, ?_⟩
  intro p u hu
  let _ := (base J).toPseudoInnerProductSpace
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  rw [mfderiv_prodMk_right_eq_inrT (IB := Iₜ) (IF := Iᵥ) (t, p),
    hW.inner_inrT_inrT, inner_negFiber]
  exact mul_neg_of_pos_of_neg (pow_pos (hW.pos _) 2)
    (neg_lt_zero.mpr (real_inner_self_pos.mpr (by simpa using hu)))

/-- The cosmic time field annihilates the tangent image of the flat slice. -/
lemma flatSlice_time_normal (p : V) (u : TangentSpace Iᵥ p) :
    pseudoInner ℝ (T (ι p)) (mfderiv Iᵥ Iₘ ι p u) = 0 := by
  let _ := (base J).toPseudoInnerProductSpace
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  rw [mfderiv_prodMk_right_eq_inrT (IB := Iₜ) (IF := Iᵥ) (t, p), liftB_apply,
    hW.inner_inlT_inrT]

/-- Every future timelike normal of the flat slice is the cosmic time vector
scaled by its Lorentzian speed. -/
lemma eq_sqrt_smul_of_flatSlice_normal [IsLorentzian Iₘ (J × V)]
    {p : V} {k : TangentSpace Iₘ (ι p)} (ht : k ∈ (flatTimeOrientation hW).timecone (ι p))
    (hk : ∀ u, pseudoInner ℝ k (mfderiv Iᵥ Iₘ ι p u) = 0) :
    k = √(pseudoInner ℝ k k) • T (ι p) := by
  let b := mfderiv Iₘ Iₜ Prod.fst (ι p) k
  let w := mfderiv Iₘ Iᵥ Prod.snd (ι p) k
  let d := tangentSpaceCastModel Iₜ t b
  have hb : b = d • unitTime J t := by
    apply (tangentSpaceCastModel Iₜ t).injective
    rw [map_smul, unitTime, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have he : k = d • T (ι p) + mfderiv Iᵥ Iₘ ι p w := by
    calc
      _ = inlT Iₜ Iᵥ (ι p) b + inrT Iₜ Iᵥ (ι p) w := (inlT_add_inrT _ k).symm
      _ = _ := by
        rw [hb, map_smul, mfderiv_prodMk_right_eq_inrT (IB := Iₜ) (IF := Iᵥ) (t, p)]
        rfl
  have hw : w = 0 := by
    by_contra hn
    have hh := hk w
    rw [he, pseudoInner_add_left, real_pseudoInner_smul_left, flatSlice_time_normal hW,
      mul_zero, zero_add] at hh
    exact ((isSpacelikeImmersion_flatSlice hW t).pseudoInner_mfderiv_neg hn).ne hh
  rw [hw, map_zero, add_zero] at he
  have hd := ((mem_flatCone_iff hW).mp
    ((flatTimeOrientation hW).timecone_subset_coneStructure_cone _ ht)).2
  rw [he, real_pseudoInner_smul_left, inner_flatUnitTime hW, mul_one] at hd
  rw [he, sqrt_inner_smul, abs_of_pos hd, inner_flatUnitTime hW, Real.sqrt_one, mul_one]

variable [FiniteDimensional ℝ V]
  [IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 1 (ℝ × V)
    (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) : J × V → Type _)]

/-- The Weingarten equation of the slice in cosmic time. -/
lemma cov_flatSlice_time (ha : DifferentiableAt ℝ a t) (p : V) (u : TangentSpace Iᵥ p) :
    D T (ι p) (mfderiv Iᵥ Iₘ ι p u) = (deriv a t / a t) • mfderiv Iᵥ Iₘ ι p u := by
  let _ := (base J).toPseudoInnerProductSpace
  have hB := (isPseudoLeviCivitaConnection_negMetric_iff _).mpr
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection Iₜ (M := J))
  have hF := (isPseudoLeviCivitaConnection_negMetric_iff _).mpr
    (isPseudoLeviCivitaConnection_trivialTangent (V := V))
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  have hD := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection Iₘ (M := J × V)
  have hf : MDiffAt (a ∘ (Subtype.val : J → ℝ)) t :=
    ha.mdifferentiableAt.comp t ((contMDiff_subtype_val (n := 1) t).mdifferentiableAt one_ne_zero)
  have hT : MDiffAt (T% (unitTime J)) t := (contMDiff_unitTime J t).mdifferentiableAt (by simp)
  rw [mfderiv_prodMk_right_eq_inrT (IB := Iₜ) (IF := Iᵥ) (t, p),
    hW.cov_liftB_inrT hD hB hF (x := ι p) hf hT, mvfderiv_unitTime]
  rfl

/-- The expansion for every future normal, with no unit-speed restriction. -/
lemma nullExpansion_flatSlice [IsLorentzian Iₘ (J × V)] (ha : DifferentiableAt ℝ a t)
    (hi : IsSpacelikeImmersion Iᵥ Iₘ 2 ι) (p : V) (k : TangentSpace Iₘ (ι p))
    (ht : k ∈ (flatTimeOrientation hW).timecone (ι p))
    (hk : ∀ u, pseudoInner ℝ k (mfderiv Iᵥ Iₘ ι p u) = 0) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    (hi.isIsometricImmersion one_le_two).nullExpansion D p k =
      (deriv a t / a t * finrank ℝ V) * √(pseudoInner ℝ k k) := by
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  let h := hi.isIsometricImmersion one_le_two
  have hD := (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection
    Iₘ (M := J × V)).isPseudoMetricCompatible
  have hT : MDiffAt (T% T) (ι p) :=
    (contMDiff_liftB (contMDiff_unitTime J) (ι p)).mdifferentiableAt (by simp)
  have he := h.nullExpansion_of_cov_normal_eq_smul hD
    (Z := T) (flatSlice_time_normal hW) hT (cov_flatSlice_time hW ha p)
  let v : (ι *ᵖ (TangentSpace Iₘ : J × V → Type _)) p := T (ι p)
  refine (congrArg (h.nullExpansion D p) (eq_sqrt_smul_of_flatSlice_normal hW ht hk)).trans ?_
  exact (h.nullExpansion_smul D _ v).trans (by rw [he]; ring)

variable [IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 2 (ℝ × V)
    (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) : J × V → Type _)]

/-- In two spacetime dimensions a linear scale gives zero Ricci curvature. -/
lemma ricci_flat_of_deriv_deriv_eq_zero (ha : ∀ t ∈ J, ContDiffAt ℝ 2 a t)
    (hn : finrank ℝ V = 1) (x : J × V) (h₂ : deriv (deriv a) x.1 = 0)
    (v : TangentSpace Iₘ x) : (D).ricci x v v = 0 := by
  let _ := (base J).toPseudoInnerProductSpace
  have hB := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection Iₜ (M := J)
  have he := hessian_unitTime J (inner_base J) hB x.1 (ha x.1 x.1.2)
  have hB' := (isPseudoLeviCivitaConnection_negMetric_iff _).mpr hB
  have hF := (isPseudoLeviCivitaConnection_negMetric_iff _).mpr
    (isPseudoLeviCivitaConnection_trivialTangent (V := V))
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  have hD := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection Iₘ (M := J × V)
  have hf := contMDiff_scale ha x.1
  have hu : pseudoInner ℝ (unitTime J x.1) (unitTime J x.1) = 1 := by
    rw [inner_negBase, unitTime, ContinuousLinearEquiv.apply_symm_apply, one_mul]
  have hu₀ : unitTime J x.1 ≠ 0 := by
    intro hz
    rw [hz, pseudoInner_zero_left] at hu
    exact zero_ne_one hu
  rw [hW.ricci_apply_eq hD hB' hF hf, ricci_eq_zero_of_finrank_eq_one (finrank_self ℝ),
    ricci_eq_zero_of_finrank_eq_one hn,
    ← hB'.divergence_gradient_eq_laplacian hf.mdifferentiableAt_gradient,
    hB'.isPseudoMetricCompatible.divergence_gradient_eq_of_finrank_eq_one
      (finrank_self ℝ) hf hu₀,
    hessian_trivial_eq_smul_pseudoInnerSL_of_finrank_eq_one (finrank_self ℝ) hu₀, he,
    h₂, hu, hn]
  simp

end RobertsonWalker
end PseudoRiemannian
