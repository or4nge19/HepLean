/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EnergyCondition
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NormalGenerator
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullIndex

/-!
# Positive index beyond the affine comparison time

On a normal null geodesic, the linear scalar test function detects a positive direction of the
submanifold index form at every time strictly beyond `-d / θ` under nonnegative null Ricci
curvature.

## i. Overview

For a trapped surface the normalized normals have comparison time one.

## ii. Key results

* `IsIsometricImmersion.exists_submanifoldIndexForm_pos_of_affine_time_gt`
* `TimeOrientation.IsClosedFutureTrappedSurface.exists_submanifoldIndexForm_pos_of_one_lt`

## iii. Table of contents

- A. Positive index beyond the affine comparison time

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EnergyCondition`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NormalGenerator`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullIndex`
-/

/-!
## A. Positive index beyond the affine comparison time
-/

public section

open Bundle Set Filter Module MeasureTheory
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {s : Set ℝ} {a b : ℝ}

namespace PseudoRiemannian

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  {ι : N → M} {o : TimeOrientation I M} {p : N} {k : TangentSpace I (ι p)}

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "T" => fun t ↦ TotalSpace.snd (velocityWithin I γ (Icc 0 b) t)

/-- A normal geodesic with negative initial expansion admits a transverse direction of positive
index after the comparison time. Only the Ricci sign on the open segment is used. -/
lemma IsIsometricImmersion.exists_submanifoldIndexForm_pos_of_affine_time_gt
    [∀ x : N, PseudoInnerProductSpace ℝ (TangentSpace J x)]
    (h : IsIsometricImmersion J I 2 ι) (hi : IsSpacelikeImmersion J I 2 ι)
    (hd : finrank ℝ E = finrank ℝ F + 2) (hb : 0 < b)
    (hg : (Dg).IsGeodesicOn γ (Icc 0 b)) (hk : o.IsFutureNullNormal J ι p k)
    (h0 : velocityWithin I γ (Icc 0 b) 0 = ⟨ι p, k⟩) (hθ : h.nullExpansion Dg p k < 0)
    (hRic : ∀ t ∈ Ioo 0 b, 0 ≤ (Dg).ricci (γ t) (T t) (T t))
    (ht : -(finrank ℝ F : ℝ) / h.nullExpansion Dg p k < b) :
    ∃ (V : ∀ t, TangentSpace I (γ t)) (u : TangentSpace J p),
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (Icc 0 b) ∧
      (⟨γ 0, V 0⟩ : TangentBundle I M) = ⟨ι p, mfderiv J I ι p u⟩ ∧ V b = 0 ∧
      (∀ t ∈ Icc 0 b, pseudoInner ℝ (V t) (T t) = 0) ∧
      0 < h.submanifoldIndexForm Dg p k γ 0 b u u V V := by
  refine h.exists_submanifoldIndexForm_pos_of_integral_ricci_gt
    (isPseudoMetricCompatible_pseudoLeviCivitaConnection I) hb hg h0 hk.pseudoInner_self
    hk.pseudoInner_mfderiv hd ?_ (f := fun t ↦ 1 - t / b) ?_ ?_ ?_
  · intro u hu
    rw [← h.inner_mfderiv p u u]
    exact hi.pseudoInner_mfderiv_neg hu
  · fun_prop
  · simp [hb.ne']
  · exact linear_test_lt_of_affine_time_gt (R := fun t ↦ (Dg).ricci (γ t) (T t) (T t))
      hb hθ hRic ht

/-- For an expansion-normalized normal of a trapped surface, any parameter in the maximal
domain strictly above one gives a positive index direction, under null convergence.
Strict trapping ensures that the normalized expansion is nonzero even without a separate
dimension hypothesis. -/
lemma TimeOrientation.IsClosedFutureTrappedSurface.exists_submanifoldIndexForm_pos_of_one_lt
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    (hRic : NullConvergence I M)
    {z : TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _))}
    (hz : letI := (hi.metric one_le_two).toPseudoInnerProductSpace
          z ∈ o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg)
    (hdom : b ∈ (Dg).geodesicDomain ⟨ι z.proj, z.2⟩) (ht : 1 < b) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    let γ := (Dg).maximalGeodesic ⟨ι z.proj, z.2⟩
    ∃ (V : ∀ t, TangentSpace I (γ t)) (u : TangentSpace J z.proj),
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (Icc 0 b) ∧
      (⟨γ 0, V 0⟩ : TangentBundle I M) = ⟨ι z.proj, mfderiv J I ι z.proj u⟩ ∧ V b = 0 ∧
      (∀ t ∈ Icc 0 b, pseudoInner ℝ (V t) (velocityWithin I γ (Icc 0 b) t).2 = 0) ∧
      0 < (hi.isIsometricImmersion one_le_two).submanifoldIndexForm
        Dg z.proj z.2 γ 0 b u u V V := by
  have hd := hP.finrank_eq
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  obtain ⟨hk, hn⟩ := (TimeOrientation.mem_normalizedFutureNullNormals _ _).mp hz
  have hb : 0 < b := zero_lt_one.trans ht
  obtain ⟨hg, h0⟩ := (Dg).isGeodesicOn_maximalGeodesic_Icc hb hdom
  have hneg := hP.nullExpansion_neg hi hk
  refine (hi.isIsometricImmersion one_le_two).exists_submanifoldIndexForm_pos_of_affine_time_gt
    hi hd hb hg hk h0 hneg ?_ ?_
  · intro t htm
    apply hRic
    have hT := hg.isParallelOn_velocityWithin
    exact ((isPseudoMetricCompatible_pseudoLeviCivitaConnection I).inner_eq_of_isParallelOn
      ordConnected_Icc hT hT (left_mem_Icc.mpr hb.le) (Ioo_subset_Icc_self htm)).trans
        ((pseudoInner_eq_of_tangentBundle_eq h0 h0).trans hk.pseudoInner_self)
  · rw [← hn, div_self hneg.ne]
    exact ht

end PseudoRiemannian
