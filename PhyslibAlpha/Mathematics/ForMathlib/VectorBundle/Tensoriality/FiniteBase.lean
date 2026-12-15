/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Mixed
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.TaylorYoung
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tensoriality.Pointwise

/-!
# Tensoriality over a finite-dimensional base

A second-order expansion factors a section vanishing at a point as a finite sum of
products with scalar factors vanishing there.

## i. Overview

This gives pointwise evaluation of a
tensorial operation without a dimension bound on the fibre.

## ii. Key results

* `ContDiffWithinAt.exists_isLittleO_sub_partialSum_range`
* `eq_zero_of_finiteDimensional_base`
* `pointwise_of_finiteDimensional_base`
* `pointwise_of_or`

## iii. Table of contents

- A. Tensoriality over a finite-dimensional base

## iv. References

* `Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions`
* `Mathlib.Geometry.Manifold.Notation`
* `Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable`
-/

/-!
## A. Tensoriality over a finite-dimensional base
-/

@[expose] public section

open Asymptotics Bundle Filter Module Set
open scoped ContDiff Manifold Nat Topology

section Hadamard

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Taylor's formula within a model range**: a function of class `minSmoothness 𝕜 k` within
`range I` agrees with a polynomial of degree `k` to order `o(‖y - x‖ ^ k)` there. -/
lemma ContDiffWithinAt.exists_isLittleO_sub_partialSum_range {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {f : E → F} {x : E} {k : ℕ} {n : ℕ∞ω}
    (hf : ContDiffWithinAt 𝕜 n f (range I) x) (hn : minSmoothness 𝕜 k ≤ n) (hx : x ∈ range I) :
    ∃ p : FormalMultilinearSeries 𝕜 E F,
      (fun y => f y - p.partialSum (k + 1) (y - x)) =o[𝓝[range I] x] fun y => ‖y - x‖ ^ k := by
  by_cases hRC : IsRCLikeNormedField 𝕜
  · let _ := IsRCLikeNormedField.rclike 𝕜
    let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    rw [minSmoothness_of_isRCLikeNormedField] at hn
    refine ⟨fun j => (j ! : 𝕜)⁻¹ • iteratedFDerivWithin 𝕜 j f (range I) x, ?_⟩
    simpa [FormalMultilinearSeries.partialSum] using
      (hf.of_le hn).isLittleO_sub_taylorSumWithin I.convex_range I.nonempty_interior hx
  rw [minSmoothness_of_not_isRCLikeNormedField hRC] at hn
  rw [I.range_eq_univ_of_not_isRCLikeNormedField hRC, contDiffWithinAt_univ] at hf
  obtain ⟨p, hp⟩ := (hf.of_le hn).analyticAt
  refine ⟨p, ?_⟩
  rw [I.range_eq_univ_of_not_isRCLikeNormedField hRC, nhdsWithin_univ]
  simpa [Function.comp_def] using (((hp.isBigO_sub_partialSum_pow (k + 1)).trans_isLittleO
    (isLittleO_norm_pow_norm_pow k.lt_succ_self)).comp_tendsto
      ((continuous_id.sub continuous_const).tendsto' x 0 (sub_self x)))

/-- **Hadamard's lemma at order two**: on a finite-dimensional space over a complete field, a
function vanishing at `u₀` with an order-two expansion within `s` is `∑ i, a i • b i`, with `a i`
differentiable and vanishing at `u₀` and `b i` differentiable within `s` at `u₀`. -/
lemma exists_sum_smul_of_isLittleO_sub_partialSum [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
    {g : E → F} {s : Set E} {u₀ : E} {p : FormalMultilinearSeries 𝕜 E F}
    (hg : (fun u => g u - p.partialSum 3 (u - u₀)) =o[𝓝[s] u₀] fun u => ‖u - u₀‖ ^ 2)
    (hu₀ : u₀ ∈ s) (hg₀ : g u₀ = 0) :
    ∃ a : Fin (finrank 𝕜 E) → E → 𝕜, ∃ b : Fin (finrank 𝕜 E) → E → F,
      (∀ i, a i u₀ = 0) ∧ (∀ i, Differentiable 𝕜 (a i)) ∧
        (∀ i, DifferentiableWithinAt 𝕜 (b i) s u₀) ∧ ∀ u, g u = ∑ i, a i u • b i u := by
  classical
  let e := Module.finBasis 𝕜 E
  let c := e.equivFun.toContinuousLinearEquiv
  let w : Fin (finrank 𝕜 E) → E → 𝕜 := fun i u =>
    if i = (Finset.univ.exists_max_image (fun j => ‖c (u - u₀) j‖) ⟨i, Finset.mem_univ i⟩).choose
    then (c (u - u₀) i)⁻¹ else 0
  have hp0 (v : Fin 0 → E) : p 0 v = 0 := by
    simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, hg₀,
      (p 1).map_coord_zero (m := fun _ => 0) 0 rfl, (p 2).map_coord_zero (m := fun _ => 0) 0 rfl,
      Subsingleton.elim v (fun _ => 0)] using hg.isBigO.eq_zero_of_norm_pow_within hu₀ two_ne_zero
  have hexp (m : ℕ) (h : E) : p (m + 1) (fun _ => h) =
      ∑ i, c h i • (p (m + 1)).curryLeft (e i) fun _ => h :=
    calc p (m + 1) (fun _ => h) = p (m + 1) (Fin.cons h fun _ => h) :=
          congrArg (p (m + 1)) (Fin.cons_self_tail fun _ : Fin (m + 1) => h).symm
      _ = (p (m + 1)).curryLeft h fun _ => h := ((p (m + 1)).curryLeft_apply h _).symm
      _ = (p (m + 1)).curryLeft (∑ i, e.equivFun h i • e i) fun _ => h := by rw [e.sum_equivFun]
      _ = ∑ i, c h i • (p (m + 1)).curryLeft (e i) fun _ => h := by
        simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply]
        rfl
  have hsel (u : E) (hu : u ≠ u₀) : ∑ i, c (u - u₀) i * w i u = 1 :=
    (Function.ne_iff.1 ((map_ne_zero_iff c c.injective).2 (sub_ne_zero.2 hu))).elim
      fun i₀ hi₀ => by
        rw [Finset.sum_eq_single (Finset.univ.exists_max_image (fun j => ‖c (u - u₀) j‖)
          ⟨i₀, Finset.mem_univ i₀⟩).choose (fun i _ hi => by simp only [w, ite_eq_right hi,
              mul_zero])
          (by simp)]
        simp only [w, ite_true]
        exact mul_inv_cancel₀ (norm_pos_iff.1 ((norm_pos_iff.2 hi₀).trans_le
          ((Finset.univ.exists_max_image (fun j => ‖c (u - u₀) j‖)
            ⟨i₀, Finset.mem_univ i₀⟩).choose_spec.2 i₀ (Finset.mem_univ i₀))))
  have hw (i : Fin (finrank 𝕜 E)) (u : E) :
      ‖w i u‖ ≤ ‖(c.symm : (Fin (finrank 𝕜 E) → 𝕜) →L[𝕜] E)‖ * ‖‖u - u₀‖⁻¹‖ := by
    rw [Real.norm_eq_abs, abs_inv, abs_norm]
    simp only [w]
    split_ifs with hi
    · rcases eq_or_ne (c (u - u₀) i) 0 with hz | hz
      · simp only [hz, inv_zero, norm_zero]
        positivity
      rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.2 fun h0 => hz (by simp [h0])),
        inv_mul_le_iff₀ (norm_pos_iff.2 hz), mul_comm]
      exact ((c.symm_apply_apply (u - u₀)) ▸
        (c.symm : (Fin (finrank 𝕜 E) → 𝕜) →L[𝕜] E).le_opNorm (c (u - u₀))).trans
          (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
            fun j => hi ▸ (Finset.univ.exists_max_image (fun j => ‖c (u - u₀) j‖)
              ⟨i, Finset.mem_univ i⟩).choose_spec.2 j (Finset.mem_univ j)) (norm_nonneg _))
    · simp only [norm_zero]
      positivity
  have hR0 : g u₀ - p.partialSum 3 0 = 0 := by
    simpa using hg.isBigO.eq_zero_of_norm_pow_within hu₀ two_ne_zero
  have hrem (i : Fin (finrank 𝕜 E)) : HasFDerivWithinAt
      (fun u => w i u • (g u - p.partialSum 3 (u - u₀))) (0 : E →L[𝕜] F) s u₀ := by
    refine hasFDerivWithinAt_iff_isLittleO.2 (isLittleO_norm_right.1 ?_)
    simpa [hR0, sq, ← mul_assoc, inv_mul_mul_self] using
      (IsBigO.of_bound _ (Eventually.of_forall (hw i))).smul_isLittleO hg
  refine ⟨fun i u => c (u - u₀) i, fun i u => (∑ m ∈ Finset.range 2,
      (p (m + 1)).curryLeft (e i) fun _ => u - u₀) + w i u • (g u - p.partialSum 3 (u - u₀)),
    fun i => by simp, fun i => by fun_prop, fun i => ?_, fun u => ?_⟩
  · refine DifferentiableWithinAt.add (DifferentiableAt.differentiableWithinAt
      (DifferentiableAt.fun_sum fun m _ => ?_)) (hrem i).differentiableWithinAt
    exact (((p (m + 1)).curryLeft (e i)).hasFDerivAt _).differentiableAt.comp u₀
      (differentiableAt_pi.2 fun _ => differentiableAt_id.sub_const u₀)
  · simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Finset.sum_smul]
    rcases eq_or_ne u u₀ with rfl | hu
    · simp [hg₀]
    rw [hsel u hu, one_smul, ← Finset.sum_congr rfl fun m _ => hexp m (u - u₀)]
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ', hp0]

end Hadamard

section Bundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {A : Type*} [AddCommGroup A] [Module 𝕜 A]

namespace TensorialAt

/-- **Tensoriality over a finite-dimensional base**: an operation tensorial at `x` vanishes on a
section of class `minSmoothness 𝕜 2` at `x` that vanishes at `x`, for any fibre. -/
lemma eq_zero_of_finiteDimensional_base [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
    {Φ : (Π x : M, V x) → A} {x : M} (hΦ : TensorialAt I F Φ x) {τ : Π x : M, V x}
    (hτ : ContMDiffAt I (I.prod 𝓘(𝕜, F)) (minSmoothness 𝕜 2) (T% τ) x) (hτx : τ x = 0) :
    Φ τ = 0 := by
  have hx := FiberBundle.mem_baseSet_trivializationAt F V x
  have hφ : MDiffAt (extChartAt I x) x := contMDiffAt_extChartAt.mdifferentiableAt one_ne_zero
  have hr : extChartAt I x x ∈ range I := ⟨chartAt H x x, rfl⟩
  obtain ⟨p, hp⟩ := ContDiffWithinAt.exists_isLittleO_sub_partialSum_range
    (contMDiffAt_iff.1 ((contMDiffAt_section_iff x).1 hτ)).2 le_rfl hr
  obtain ⟨a, b, ha₀, ha, hb, hab⟩ := exists_sum_smul_of_isLittleO_sub_partialSum hp hr (by
    simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_to_inv, hτx]
    exact ((trivializationAt F V x).linear 𝕜 hx).map_zero)
  have hloc : ∀ᶠ y in 𝓝 x, τ y = ∑ i, a i (extChartAt I x y) •
      (trivializationAt F V x).symmL 𝕜 y (b i (extChartAt I x y)) := by
    filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds hx,
      extChartAt_source_mem_nhds (I := I) x] with y hy hy'
    calc τ y = (trivializationAt F V x).symmL 𝕜 y ((trivializationAt F V x) ⟨y, τ y⟩).2 := by
          rw [(trivializationAt F V x).symmL_apply hy,
            (trivializationAt F V x).symm_apply_apply_mk hy]
      _ = (trivializationAt F V x).symmL 𝕜 y
            (∑ i, a i (extChartAt I x y) • b i (extChartAt I x y)) := by
          rw [← hab]
          simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
            id_eq]
          rw [(extChartAt I x).left_inv hy']
      _ = _ := by simp only [map_sum, map_smul]
  have haφ (i : Fin (finrank 𝕜 E)) : MDiffAt (fun y => a i (extChartAt I x y)) x :=
    (mdifferentiableAt_iff_differentiableAt.2 (ha i _)).comp x hφ
  have hσ (i : Fin (finrank 𝕜 E)) :
      MDiffAt (T% fun y => (trivializationAt F V x).symmL 𝕜 y (b i (extChartAt I x y))) x := by
    refine (mdifferentiableAt_section _ _).2 ((mdifferentiableWithinAt_univ.1
      ((mdifferentiableWithinAt_iff_differentiableWithinAt.2 (hb i)).comp x
        hφ.mdifferentiableWithinAt fun y _ => ⟨chartAt H x y, rfl⟩)).congr_of_eventuallyEq ?_)
    filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds hx] with y hy
    rw [(trivializationAt F V x).symmL_apply hy, (trivializationAt F V x).apply_mk_symm hy]
    rfl
  exact (hΦ.local (hτ.mdifferentiableAt (lt_of_lt_of_le (by norm_num : (0 : ℕ∞ω) < 2)
      le_minSmoothness).ne') (MDifferentiableAt.sum_section fun i _ =>
        (haφ i).smul_section (hσ i)) hloc).trans ((hΦ.sum _ fun i _ =>
          (haφ i).smul_section (hσ i)).trans (Finset.sum_eq_zero fun i _ =>
            (hΦ.smul (haφ i) (hσ i)).trans (by rw [ha₀ i, zero_smul])))

/-- **Pointwise evaluation over a finite-dimensional base**: sections agreeing at `x` have the same
image, when one is differentiable at `x` and their difference is of class `minSmoothness 𝕜 2`. -/
lemma pointwise_of_finiteDimensional_base [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
    {Φ : (Π x : M, V x) → A} {x : M} (hΦ : TensorialAt I F Φ x) {σ σ' : Π x : M, V x}
    (hσ' : MDiffAt (T% σ') x)
    (hd : ContMDiffAt I (I.prod 𝓘(𝕜, F)) (minSmoothness 𝕜 2) (T% (σ - σ')) x)
    (hσσ' : σ x = σ' x) : Φ σ = Φ σ' := by
  rw [← add_sub_cancel σ' σ, hΦ.add hσ' (hd.mdifferentiableAt
      (lt_of_lt_of_le (by norm_num : (0 : ℕ∞ω) < 2) le_minSmoothness).ne'),
    hΦ.eq_zero_of_finiteDimensional_base hd (by rw [Pi.sub_apply, hσσ', sub_self]), add_zero]

/-- **Pointwise evaluation when the fibre or the base is finite-dimensional**, with no smoothness
of the bundle: `eq_zero_of_finiteDimensional_fibre` on the fibre branch and
`pointwise_of_finiteDimensional_base` on the base branch. -/
lemma pointwise_of_or [CompleteSpace 𝕜]
    {Φ : (Π x : M, V x) → A} {x : M} (hΦ : TensorialAt I F Φ x) {σ σ' : Π x : M, V x}
    (hσ : MDiffAt (T% σ) x) (hσ' : MDiffAt (T% σ') x)
    (hEF : FiniteDimensional 𝕜 F ∨ FiniteDimensional 𝕜 E ∧
      ContMDiffAt I (I.prod 𝓘(𝕜, F)) (minSmoothness 𝕜 2) (T% (σ - σ')) x)
    (hσσ' : σ x = σ' x) : Φ σ = Φ σ' :=
  hEF.elim (fun _ => by
      rw [← add_sub_cancel σ' σ, hΦ.add hσ' (mdifferentiableAt_sub_section hσ hσ'),
        hΦ.eq_zero_of_finiteDimensional_fibre (mdifferentiableAt_sub_section hσ hσ')
          (by rw [Pi.sub_apply, hσσ', sub_self]), add_zero])
    fun ⟨_, hd⟩ => hΦ.pointwise_of_finiteDimensional_base hσ' hd hσσ'

end TensorialAt

end Bundle
