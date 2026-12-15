/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module


public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NormalMaximizer
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Uniqueness for the Jacobi equation along geodesics

Transport a basis and its metric dual along the curve.

## i. Overview

Pairing with the
first frame and reconstructing in the second gives a linear differential
system on a fixed vector space, with continuous coefficients.

## ii. Key results

* `eq_zero_of_linear_second_order`
* `eq_zero_of_jacobi`

## iii. Table of contents

- A. Uniqueness for the Jacobi equation along geodesics

## iv. References

* `Mathlib.Analysis.ODE.ExistUnique`
-/

/-!
## A. Uniqueness for the Jacobi equation along geodesics
-/

public section

open Bundle Filter Set PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff NNReal

namespace CovariantDerivative

variable {a b : ℝ}

/-- Uniqueness for a linear second-order system with terminal data and
derivatives taken within the interval. -/
lemma eq_zero_of_linear_second_order {ι : Type*} [Fintype ι]
    {A : ℝ → ι → ι → ℝ} (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b))
    {x y : ℝ → ι → ℝ} (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hdx : ∀ t ∈ Ioc a b, ∀ i, HasDerivWithinAt (fun r ↦ x r i) (y t i) (Icc a b) t)
    (hdy : ∀ t ∈ Ioc a b, ∀ i, HasDerivWithinAt (fun r ↦ y r i)
      (∑ j, A t i j * x t j) (Icc a b) t) (hx0 : x b = 0) (hy0 : y b = 0) :
    ∀ t ∈ Icc a b, x t = 0 ∧ y t = 0 := by
  let L : ℝ →
      ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ((ι → ℝ) × (ι → ℝ)) := fun t ↦ LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (z.2, fun i ↦ ∑ j, A t i j * z.1 j)
      map_add' := by
        intro u v
        ext <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r u
        ext <;> simp [smul_eq_mul, Finset.mul_sum, mul_left_comm] }
  have hc : ContinuousOn L (Icc a b) := by
    refine continuousOn_clm_apply.mpr fun z ↦ ContinuousOn.prodMk continuousOn_const ?_
    exact continuousOn_pi.mpr fun i ↦ continuousOn_finsetSum _ fun j _ ↦
      (hA i j).mul continuousOn_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hl (t) (ht : t ∈ Ioc a b) : LipschitzOnWith C.toNNReal (L t) univ :=
    (L t).lipschitzWith.lipschitzOnWith.weaken (NNReal.coe_le_coe.mp
      ((hC t (Ioc_subset_Icc_self ht)).trans (Real.le_coe_toNNReal _)))
  have hd (t) (ht : t ∈ Ioc a b) :
      HasDerivWithinAt (fun r ↦ (x r, y r)) (L t (x t, y t)) (Iic t) t := by
    have hu : Icc a b ∈ 𝓝[≤] t := mem_of_superset (Ioc_mem_nhdsLE ht.1)
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    exact ((hasDerivWithinAt_pi.mpr (hdx t ht)).prodMk
      (hasDerivWithinAt_pi.mpr (hdy t ht))).mono_of_mem_nhdsWithin hu
  have h := ODE_solution_unique_of_mem_Icc_left (v := fun t ↦ L t) (s := fun _ ↦ univ)
    hl (hx.prodMk hy) hd (fun _ _ ↦ mem_univ _) (g := fun _ ↦ 0) continuousOn_const
    (fun t _ ↦ by rw [map_zero]; exact (hasDerivAt_const _ _).hasDerivWithinAt)
    (fun _ _ ↦ mem_univ _) (Prod.ext hx0 hy0)
  exact fun _ ht ↦ Prod.mk.inj (h ht)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {γ : ℝ → M} {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] {V : ∀ t, TangentSpace I (γ t)}

local notation "S" => Icc a b
local notation "DV" => cov.covDerivWithin γ S V
local notation "T" => fun t ↦ TotalSpace.snd (velocityWithin I γ S t)

/-- A Jacobi field vanishes identically if its terminal value and covariant
derivative vanish. The proof works in any signature. -/
lemma eq_zero_of_jacobi (hm : cov.IsPseudoMetricCompatible) (hab : a < b)
    (hg : cov.IsGeodesicOn γ S)
    (hV : MDifferentiableOn 𝓘(ℝ) I.tangent (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) S)
    (hD : MDifferentiableOn 𝓘(ℝ) I.tangent
      (fun t ↦ (⟨γ t, DV t⟩ : TangentBundle I M)) S)
    (hj : ∀ t ∈ Ioc a b, cov.covDerivWithin γ S DV t =
      -cov.tidalMap (γ t) (T t) (V t))
    (hv : V b = 0) (hd : DV b = 0) : ∀ t ∈ S, V t = 0 := by
  have : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  have : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 1) zero_le
  have hu := uniqueDiffOn_Icc hab
  have hγ := hg.contMDiffOn_one hu
  have hb := right_mem_Icc.mpr hab.le
  let e := Module.finBasis ℝ (TangentSpace I (γ b))
  let d := metricForm.dualBasis toBilinForm_nondegenerate e
  choose Y hY hy using fun i ↦ cov.exists_isParallelOn ordConnected_Icc hγ hb (e i)
  choose Z hZ hz using fun i ↦ cov.exists_isParallelOn ordConnected_Icc hγ hb (d i)
  have he (t) (ht : t ∈ S) (v : TangentSpace I (γ t)) :
      ∑ i, pseudoInner ℝ v (Y i t) • Z i t = v := by
    let P := cov.parallelTransportAlong ordConnected_Icc hγ hb ht
    obtain ⟨w, rfl⟩ := P.surjective v
    have hp := congrArg P (d.sum_repr w)
    rw [map_sum] at hp
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hp
    have h₁ : P (e i) = Y i t := by
      rw [← hy i]; exact cov.parallelTransportAlong_apply ordConnected_Icc hγ hb ht (hY i)
    have h₂ : P (d i) = Z i t := by
      rw [← hz i]; exact cov.parallelTransportAlong_apply ordConnected_Icc hγ hb ht (hZ i)
    rw [map_smul, ← h₁, ← h₂]
    exact congrArg (· • P (d i)) ((hm.inner_parallelTransportAlong ordConnected_Icc hγ
      hb ht w (e i)).trans (by
        unfold d
        rw [LinearMap.BilinForm.dualBasis_repr_apply, metricForm_apply]))
  let A := fun t i j ↦ -pseudoInner ℝ (cov.tidalMap (γ t) (T t) (Z j t)) (Y i t)
  have hA (i j) : ContinuousOn (fun t ↦ A t i j) S :=
    (cov.continuousOn_inner_curvatureTensor (hZ j).1.continuousOn
      hg.isParallelOn_velocityWithin.1.continuousOn hg.isParallelOn_velocityWithin.1.continuousOn
      (hY i).1.continuousOn).neg
  let x := fun t i ↦ pseudoInner ℝ (V t) (Y i t)
  let y := fun t i ↦ pseudoInner ℝ (DV t) (Y i t)
  have hx (i) (t) (ht : t ∈ S) := mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    ((hV t ht).pseudoInner_bundle ((hY i).1 t ht))
  have hy' (i) (t) (ht : t ∈ S) := mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    ((hD t ht).pseudoInner_bundle ((hY i).1 t ht))
  have hx0 : x b = 0 := by ext; simp [x, hv]
  have hy0 : y b = 0 := by ext; simp [y, hd]
  have hdx (t) (ht : t ∈ Ioc a b) (i) :
      HasDerivWithinAt (fun r ↦ x r i) (y t i) S t := by
    have ht' := Ioc_subset_Icc_self ht
    refine (hx i t ht').hasDerivWithinAt.congr_deriv ?_
    rw [hm.derivWithin_inner_covDerivWithin (hu _ ht') (hV t ht') ((hY i).1 t ht'),
      (hY i).2 t ht', pseudoInner_zero_right, add_zero]
  have hdy (t) (ht : t ∈ Ioc a b) (i) :
      HasDerivWithinAt (fun r ↦ y r i) (∑ j, A t i j * x t j) S t := by
    have ht' := Ioc_subset_Icc_self ht
    refine (hy' i t ht').hasDerivWithinAt.congr_deriv ?_
    rw [hm.derivWithin_inner_covDerivWithin (hu _ ht') (hD t ht') ((hY i).1 t ht'),
      (hY i).2 t ht', pseudoInner_zero_right, add_zero, hj t ht, pseudoInner_neg_left,
      real_pseudoInner_comm, ← real_pseudoInnerSL_apply, ← he t ht' (V t), map_sum,
      map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, real_pseudoInnerSL_apply,
      real_pseudoInner_comm _ (Y i t)]
    unfold A x
    rw [neg_mul, mul_comm]
  have h := eq_zero_of_linear_second_order (x := x) (y := y) hA
    (continuousOn_pi.mpr fun i t ht ↦ (hx i t ht).continuousWithinAt)
    (continuousOn_pi.mpr fun i t ht ↦ (hy' i t ht).continuousWithinAt)
    hdx hdy hx0 hy0
  intro t ht
  have hz' : x t = 0 := (h t ht).1
  refine (he t ht (V t)).symm.trans ?_
  exact Finset.sum_eq_zero fun i _ ↦
    (congrArg (· • Z i t) (congrFun hz' i)).trans (zero_smul _ _)

end CovariantDerivative
