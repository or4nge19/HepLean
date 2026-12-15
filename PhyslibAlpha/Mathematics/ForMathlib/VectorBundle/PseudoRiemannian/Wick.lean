/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Wick
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Sharp

/-!
# Wick metrics on vector bundles

The covector need not be exact and the bundle need not be a tangent bundle.

## i. Overview

Regularity is proved in the bundle of bilinear forms itself, at all orders including
zero and the analytic order. Boundedness of the unit balls follows in fibre coordinates
without assigning a second topology to a fibre.

## ii. Key results

* `ContMDiff.spatialForm` and `ContMDiff.wickForm` preserve the common regularity.
* `Bundle.wickMetric` produces a Mathlib `ContMDiffRiemannianMetric`.

## iii. Table of contents

- A. Wick metrics on vector bundles

## iv. References

* `Mathlib.Geometry.Manifold.Algebra.LieGroup`
* `Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection`
-/

/-!
## A. Wick metrics on vector bundles
-/

@[expose] public noncomputable section

open Bundle PseudoInnerProductSpace Bornology
open scoped Manifold ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The subunit ellipsoid of a positive bilinear form is bounded in any finite-dimensional
fibre coordinates, without a norm on the fibre. -/
lemma ContinuousLinearMap.isVonNBounded_of_pos
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] (g : V →L[ℝ] V →L[ℝ] ℝ) (e : F ≃L[ℝ] V)
    (hp : ∀ v, v ≠ 0 → 0 < g v v) : IsVonNBounded ℝ {v : V | g v v < 1} := by
  let L : F →L[ℝ] F →L[ℝ] ℝ :=
    ContinuousLinearMap.precomp ℝ e.toContinuousLinearMap ∘L (g ∘L e.toContinuousLinearMap)
  have hc : Continuous (fun w : F ↦ g (e w) (e w)) := L.continuous.clm_apply continuous_id
  have hpos : ∀ w ∈ Metric.sphere (0 : F) 1, 0 < g (e w) (e w) := by
    intro w hw
    refine hp _ (e.map_ne_zero_iff.mpr ?_)
    rintro rfl
    simp at hw
  obtain ⟨δ, hδ, hmin⟩ :=
    (isCompact_sphere (0 : F) 1).exists_forall_le' hc.continuousOn hpos
  have hB := (NormedSpace.isVonNBounded_closedBall ℝ F (√(1 / δ))).image
    e.toContinuousLinearMap
  refine IsVonNBounded.subset ?_ hB
  intro v hv
  refine ⟨e.symm v, ?_, e.apply_symm_apply _⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases eq_or_ne (e.symm v) 0 with hz | hz
  · rw [hz, norm_zero]
    exact Real.sqrt_nonneg _
  have hn := norm_pos_iff.mpr hz
  have hu : ‖e.symm v‖⁻¹ • e.symm v ∈ Metric.sphere (0 : F) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hb := hmin _ hu
  rw [map_smul, e.apply_symm_apply, map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul,
    le_inv_mul_iff₀ hn, le_inv_mul_iff₀ hn] at hb
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hδ).mpr ?_)
  rw [sq, mul_assoc]
  exact hb.trans (le_of_lt hv)

namespace Bundle

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, T2Space (E x)] [∀ x, FiniteDimensional ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContMDiffPseudoRiemannianBundle IB n F E]
  {α : ∀ x, E x →L[ℝ] ℝ}
  (hα : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ E y →L[ℝ] ℝ) x (α x)))

include hα

/-- Smoothness of the dual square, also at null covectors. -/
lemma _root_.ContMDiff.apply_sharpL :
    ContMDiff IB 𝓘(ℝ) n (fun x ↦ α x (sharpL (E x) (α x))) := by
  have hu := hα.sharpL_bundle
  simpa only [pseudoInner_sharpL_left] using hu.pseudoInner_bundle hu

/-- Smoothness of the spatial form on the non-null locus. -/
lemma _root_.ContMDiff.spatialForm (hn : ∀ x, α x (sharpL (E x) (α x)) ≠ 0) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y ↦ E y →L[ℝ] E y →L[ℝ] ℝ) x (spatialForm (α x))) := by
  have ha := hα.apply_sharpL.inv₀ hn
  exact fun x ↦ ((contMDiff_pseudoInnerSL IB n F E x).neg_section).add_section
    ((ha x).smul_section ((hα x).smulRight_bundle (hα x)))

/-- The rotated bilinear form depends smoothly on the covector even through the null cone. -/
lemma _root_.ContMDiff.wickForm :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y ↦ E y →L[ℝ] E y →L[ℝ] ℝ) x (wickForm (α x))) := by
  have ha := hα.apply_sharpL.neg
  exact fun x ↦ ((ha x).smul_section (contMDiff_pseudoInnerSL IB n F E x)).add_section
    (((hα x).smulRight_bundle (hα x)).const_smul_section (a := (2 : ℝ)))

/-- The Wick metric of a timelike covector on a Lorentzian vector bundle. -/
def wickMetric (hE : ∀ x, coindex (E x) = 1) (ht : ∀ x, IsTimelike (sharpL (E x) (α x))) :
    ContMDiffRiemannianMetric IB n F E where
  inner x := wickForm (α x)
  symm x := wickForm_comm (α x)
  pos x _ hv := wickForm_pos (hE x) (ht x) hv
  isVonNBounded x := (wickForm (α x)).isVonNBounded_of_pos
    ((trivializationAt F E x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt F E x)).symm
    (fun _ hv ↦ wickForm_pos (hE x) (ht x) hv)
  contMDiff := hα.wickForm

end Bundle
