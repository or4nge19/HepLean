/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.BumpFunction.Cutoff
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.BumpFunction.PartitionOfUnity
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.DifferentialForm.HalfSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.DifferentialForm.IntegrationByParts
public import PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Measure.Hausdorff

/-!
# Stokes for polyhedra in a finite-dimensional space

Let `E` be an oriented real space of dimension `k + 1`, and `P ⊆ E` a set that near a compact `K`
is locally a finite union of finite intersections of closed half-spaces (Bourbaki, *Variétés*
11.3.1).

## i. Overview

Its boundary is read on *sheets*: finitely many distinct closed half-spaces `{ℓ j ≤ c j}`,
each with a normal `nv j` and a parametrization `w ↦ p j + L j w` of its hyperplane by a
`k`-dimensional `E₁`; a parameter `w` counts on sheet `j` when `P` agrees near `p j + L j w` with
`{ℓ j ≤ c j}` (a *flat* point). Given the sheets, for a `k`-form `σ`, `C¹` on `P` and vanishing
off `K`, the oriented integral of `dσ` over the interior of `P` is the sum over the sheets of the
integrals of `σ` over their flat parameters, oriented outward-first. This is the model-space case
of Bourbaki, *Variétés* 11.3.4, for a form on an oriented space, with the integral taken over the
interior.

**Implementation notes**

Capacity cutoffs at the skeleton
(`MeasureTheory.exists_contDiff_cutoff_of_hausdorffMeasure_eq_zero`) reduce the statement to forms
vanishing near it. Such a form splits, by a finite partition of unity near `K \ Z`, into pieces on
which both sides vanish or agree by Stokes on a half-space (`setIntegral_extDeriv_halfSpace_eq`);
the cutoffs are then removed by dominated convergence.

Bourbaki asks the form to be `C¹` on the whole manifold; here `σ` is `C¹` only on `P`, with no
extension across the corners, and `P` is asked nothing away from `K`.

## ii. Key results

* `exists_sheets_of_eventuallyEq_polyhedron`: sheets exist, with a compact skeleton `Z` that is
  `H^k`-null, Haar-null and null on every sheet, off which `P` near each point of `K` fills an open
  set, misses its interior, or is one of the half-spaces; and `P ∩ K` is closed.
* `setIntegral_interior_extDeriv_eq_sum_sheets`: polyhedral Stokes, read on sheets.
* `setIntegral_interior_extDeriv_eq_sum_sheets_of_eventually_eq_zero`: the case of a form vanishing
  near the skeleton.
* `ContDiffOn.exists_bound_fderiv_interior`, `ContDiffOn.integrableOn_interior_extDeriv_apply`,
  `ContinuousOn.integrable_indicator_setOf_eventuallyEq`: bounds, and integrability of both
  integrands.

## iii. Table of contents

- A. Stokes for polyhedra in a finite-dimensional space

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.BumpFunction.Cutoff`
* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.BumpFunction.PartitionOfUnity`
* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.DifferentialForm.HalfSpace`
-/

/-!
## A. Stokes for polyhedra in a finite-dimensional space
-/

@[expose] public section

open Set Filter Module MeasureTheory Function Metric
open scoped Topology NNReal ENNReal
open Topology

noncomputable section

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near a point of `P`, a map `C¹` within `P` has bounded derivative on the interior of `P`:
the within derivative is continuous within `P` at the point and is the derivative at interior
points. -/
lemma ContDiffWithinAt.exists_isOpen_bound_fderiv_interior {τ : E → F} {P : Set E} {x₀ : E}
    (hτ : ContDiffWithinAt ℝ 1 τ P x₀) :
    ∃ W, IsOpen W ∧ x₀ ∈ W ∧ ∃ C, ∀ x ∈ interior P ∩ W, ‖fderiv ℝ τ x‖ ≤ C := by
  obtain ⟨u, hu, -, f', hf', hcont⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (n := 0) (by simp)).1 (by simpa using hτ)
  obtain ⟨V, hV, hVu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((hcont.continuousWithinAt.norm).eventually (gt_mem_nhds (lt_add_one ‖f' x₀‖)))
  obtain ⟨V', hV', hV'u⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hu
  have hsub : interior P ∩ interior (V ∩ V') ⊆ u := fun z hz ↦
    hV'u ⟨(interior_subset hz.2).2, Or.inr (interior_subset hz.1)⟩
  refine ⟨interior (V ∩ V'), isOpen_interior, mem_interior_iff_mem_nhds.2 (inter_mem hV hV'),
    ‖f' x₀‖ + 1, fun x hx ↦ ?_⟩
  rw [((hf' x (hsub hx)).hasFDerivAt (mem_of_superset
    ((isOpen_interior.inter isOpen_interior).mem_nhds hx) hsub)).fderiv]
  exact (hVu ⟨(interior_subset hx.2 : x ∈ V ∩ V').1, hsub hx⟩).le

/-- A map `C¹` on `P` has bounded derivative on the interior when `P ∩ tsupport τ` is
compact: finitely many of the neighbourhoods of
`ContDiffWithinAt.exists_isOpen_bound_fderiv_interior` cover it, and off `tsupport τ` the
derivative vanishes. -/
lemma ContDiffOn.exists_bound_fderiv_interior {τ : E → F} {P : Set E}
    (hτ : ContDiffOn ℝ 1 τ P) (hc : IsCompact (P ∩ tsupport τ)) :
    ∃ C, ∀ x ∈ interior P, ‖fderiv ℝ τ x‖ ≤ C := by
  choose! W hWo hxW C hC using fun x₀ (hx₀ : x₀ ∈ P ∩ tsupport τ) ↦
    (hτ x₀ hx₀.1).exists_isOpen_bound_fderiv_interior
  obtain ⟨t, hts, ht, hcov⟩ := hc.elim_finite_subcover_image (fun x hx ↦ hWo x hx) fun x hx ↦
    mem_biUnion hx (hxW x hx)
  refine ⟨∑ y ∈ ht.toFinset, |C y|, fun x hx ↦ ?_⟩
  by_cases hxW : x ∈ ⋃ y ∈ t, W y
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hxW
    exact (hC y (hts hy) x ⟨hx, hxy⟩).trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun y _ ↦ abs_nonneg (C y)) (ht.mem_toFinset.2 hy)))
  · rw [(notMem_tsupport_iff_eventuallyEq.1 fun hxs ↦
      hxW (hcov ⟨interior_subset hx, hxs⟩)).fderiv_eq]
    simpa using Finset.sum_nonneg fun y _ ↦ abs_nonneg (C y)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A map continuous on `P`, with `P ∩ tsupport τ` compact, is bounded on `P`. -/
lemma ContinuousOn.exists_bound_of_isCompact_inter_tsupport {τ : E → F} {P : Set E}
    (hτ : ContinuousOn τ P) (hc : IsCompact (P ∩ tsupport τ)) : ∃ C, ∀ x ∈ P, ‖τ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (hτ.mono inter_subset_left)
  refine ⟨max C 0, fun x hx ↦ ?_⟩
  by_cases hxs : x ∈ tsupport τ
  · exact (hC x ⟨hx, hxs⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hxs, norm_zero]
    exact le_max_right _ _

omit [NormedSpace ℝ E] in
/-- A set agreeing near each point of a closed `K` with a closed set meets `K` in a closed set. -/
lemma IsClosed.inter_of_forall_eventuallyEq {P K : Set E} (hK : IsClosed K)
    (hP : ∀ x ∈ K, ∃ Q, IsClosed Q ∧ P =ᶠ[𝓝 x] Q) : IsClosed (P ∩ K) := by
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  have hyK : y ∈ K := hK.closure_subset (closure_mono inter_subset_right hy)
  obtain ⟨Q, hQ, hPQ⟩ := hP y hyK
  refine ⟨(hPQ.mem_iff.self_of_nhds).2 (hQ.closure_subset ?_), hyK⟩
  rw [mem_closure_iff_frequently] at hy ⊢
  exact (hy.and_eventually hPQ.mem_iff).mono fun z hz ↦ hz.2.1 hz.1.1

/-- A map `C¹` on `P` and supported in the interior of `P` is `C¹`. -/
lemma ContDiffOn.contDiff_of_tsupport_subset_interior {τ : E → F} {P : Set E}
    (hτ : ContDiffOn ℝ 1 τ P) (hτP : tsupport τ ⊆ interior P) : ContDiff ℝ 1 τ :=
  contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hx : x ∈ tsupport τ
    · exact hτ.contDiffAt (mem_interior_iff_mem_nhds.1 (hτP hx))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hx)

/-- A map `C¹` on `P`, supported in an open `U` on which `P` agrees with `S`, is `C¹` on `S`. -/
lemma ContDiffOn.contDiffOn_of_inter_eq {τ : E → F} {P S U : Set E} (hτ : ContDiffOn ℝ 1 τ P)
    (hU : IsOpen U) (hPU : P ∩ U = S ∩ U) (hτU : tsupport τ ⊆ U) : ContDiffOn ℝ 1 τ S :=
  fun x hx ↦ by
    by_cases hxU : x ∈ U
    · refine (contDiffWithinAt_inter (hU.mem_nhds hxU)).1 ?_
      rw [← hPU]
      exact (hτ x (hPU.symm ▸ ⟨hx, hxU⟩ : x ∈ P ∩ U).1).mono inter_subset_left
    · exact (contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hxU (hτU h))).contDiffWithinAt

end Bounds

section Integrable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ W] in
/-- A bounded function, `AEStronglyMeasurable` on a set of finite measure, is integrable on it.
This is Mathlib's `MeasureTheory.IntegrableOn.of_bound`, restated with `μ s ≠ ∞`, a bound at every
point of a measurable `s`. -/
lemma MeasureTheory.IntegrableOn.of_bound_of_measure_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f : α → W} (hs : μ s ≠ ∞)
    (hf : AEStronglyMeasurable f (μ.restrict s)) {M : ℝ} (hM : ∀ x ∈ s, ‖f x‖ ≤ M)
    (hsm : MeasurableSet s) : IntegrableOn f s μ := by
  have h := Measure.integrableOn_of_bounded (μ := μ.restrict s) (s := univ) (M := M)
    (by rwa [Measure.restrict_apply MeasurableSet.univ, univ_inter]) hf
    (by rw [Measure.restrict_univ]; exact (ae_restrict_mem hsm).mono fun x hx ↦ hM x hx)
  rwa [IntegrableOn, Measure.restrict_univ] at h

/-- Sets agreeing on `U` carry the same integral of a function vanishing off `U`. -/
lemma MeasureTheory.setIntegral_eq_setIntegral_of_inter_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A B U : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : A ∩ U = B ∩ U) {f : α → W} (hf : ∀ x ∉ U, f x = 0) :
    ∫ x in A, f x ∂μ = ∫ x in B, f x ∂μ := by
  rw [← integral_indicator hA, ← integral_indicator hB]
  refine congrArg _ (funext fun x ↦ ?_)
  by_cases hxU : x ∈ U
  · by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem (h ▸ ⟨hx, hxU⟩ : x ∈ B ∩ U).1]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun hxB ↦
        hx (h.symm ▸ ⟨hxB, hxU⟩ : x ∈ A ∩ U).1]
  · simp [indicator, hf x hxU]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `dτ` vanishes off the support of `τ`. -/
lemma extDeriv_apply_eq_zero_of_notMem_tsupport {n : ℕ} {τ : E → E [⋀^Fin n]→L[ℝ] W} {x : E}
    (hx : x ∉ tsupport τ) (v : Fin (n + 1) → E) : extDeriv τ x v = 0 := by
  rw [(notMem_tsupport_iff_eventuallyEq.1 hx).extDeriv_eq, extDeriv, fderiv_zero,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, Pi.zero_apply, map_zero]
  rfl

/-- `dτ` is integrable on the interior of `P` for `τ` `C¹` on `P` with `P ∩ tsupport τ`
compact. -/
lemma ContDiffOn.integrableOn_interior_extDeriv_apply (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] {n : ℕ} {τ : E → E [⋀^Fin n]→L[ℝ] W} {P : Set E}
    (hτ : ContDiffOn ℝ 1 τ P) (hc : IsCompact (P ∩ tsupport τ)) (v : Fin (n + 1) → E) :
    IntegrableOn (fun x ↦ extDeriv τ x v) (interior P) μ := by
  obtain ⟨C, hC⟩ := hτ.exists_bound_fderiv_interior hc
  have h1 : ContinuousOn (fderiv ℝ τ) (interior P) :=
    (hτ.mono interior_subset).continuousOn_fderiv_of_isOpen isOpen_interior le_rfl
  have hcont : ContinuousOn (fun x ↦ extDeriv τ x v) (interior P) :=
    (ContinuousAlternatingMap.apply ℝ E W v).continuous.comp_continuousOn
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E W).continuous.comp_continuousOn h1)
  have hm : MeasurableSet (interior P ∩ tsupport τ) :=
    isOpen_interior.measurableSet.inter (isClosed_tsupport _).measurableSet
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := interior P ∩ tsupport τ) ?_
    isOpen_interior.measurableSet fun x hx ↦
      extDeriv_apply_eq_zero_of_notMem_tsupport (fun h ↦ hx.2 ⟨hx.1, h⟩) v
  refine MeasureTheory.IntegrableOn.of_bound_of_measure_ne_top
    ((measure_mono (inter_subset_inter_left _ interior_subset)).trans_lt hc.measure_lt_top).ne
    ((hcont.mono inter_subset_left).aestronglyMeasurable hm)
    (M := (n + 1) * C * ∏ i, ‖v i‖) (fun x hx ↦ ?_) hm
  calc ‖extDeriv τ x v‖ ≤ ‖extDeriv τ x‖ * ∏ i, ‖v i‖ := (extDeriv τ x).le_opNorm v
    _ ≤ (n + 1) * C * ∏ i, ‖v i‖ := by
      gcongr
      exact (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _).trans
        (mul_le_mul_of_nonneg_left (hC x hx.1) (by positivity))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The boundary integrand of a parametrized flat piece is integrable: on the set of
parameters `w` at which `P` agrees near `p + L w` with `{ℓ ≤ c}`, a map continuous on `P` (with
`P ∩ tsupport τ` compact) read along `w ↦ p + L w` is integrable. -/
lemma ContinuousOn.integrable_indicator_setOf_eventuallyEq (μ₁ : Measure E₁)
    [IsFiniteMeasureOnCompacts μ₁] {n : ℕ} {τ : E → E [⋀^Fin n]→L[ℝ] W} {P : Set E}
    (hτ : ContinuousOn τ P) (hc : IsCompact (P ∩ tsupport τ)) {ℓ : E →L[ℝ] ℝ} {c : ℝ}
    {L : E₁ →L[ℝ] E} (hL : Injective L) {p : E} (hpL : ∀ w, ℓ (p + L w) ≤ c)
    (u : Fin n → E) (κ : ℝ) :
    Integrable ({w | P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c}}.indicator
      fun w ↦ κ • τ (p + L w) u) μ₁ := by
  obtain ⟨C, hC⟩ := hτ.exists_bound_of_isCompact_inter_tsupport hc
  have he : Continuous fun w : E₁ ↦ p + L w := by fun_prop
  have hFo : IsOpen {w | P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c}} :=
    (isOpen_setOf_eventuallyEq_nhds P {y | ℓ y ≤ c}).preimage he
  have hFP : ∀ w ∈ {w | P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c}}, p + L w ∈ P := fun w hw ↦
    (hw.mem_iff.self_of_nhds).2 (hpL w)
  have hcl : IsClosedEmbedding fun w : E₁ ↦ p + L w :=
    (Homeomorph.addLeft p).isClosedEmbedding.comp
      (LinearMap.isClosedEmbedding_of_injective (f := (L : E₁ →ₗ[ℝ] E))
        (LinearMap.ker_eq_bot.2 hL))
  set T := (fun w ↦ p + L w) ⁻¹' (P ∩ tsupport τ)
  have hT : IsCompact T := hcl.isCompact_preimage hc
  rw [integrable_indicator_iff hFo.measurableSet]
  have hm : MeasurableSet ({w | P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c}} ∩ T) :=
    hFo.measurableSet.inter hT.isClosed.measurableSet
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := {w | P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c}} ∩ T)
    ?_ hFo.measurableSet fun w hw ↦ ?_
  · refine MeasureTheory.IntegrableOn.of_bound_of_measure_ne_top
      ((measure_mono inter_subset_right).trans_lt hT.measure_lt_top).ne ?_
      (M := |κ| * C * ∏ i, ‖u i‖) (fun w hw ↦ ?_) hm
    · refine ContinuousOn.aestronglyMeasurable ?_ hm
      exact (continuous_const.smul (ContinuousAlternatingMap.apply ℝ E W u).continuous)
        |>.comp_continuousOn (hτ.comp he.continuousOn fun w hw ↦ hFP w hw.1)
    · rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (((τ (p + L w)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hC _ (hFP w hw.1)) (by positivity))) (abs_nonneg κ)
  · have hns : p + L w ∉ tsupport τ := fun h ↦ hw.2 ⟨hw.1, hFP w hw.1, h⟩
    rw [image_eq_zero_of_notMem_tsupport hns]
    simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `d` of a scalar multiple: `d (χ • σ) = χ • dσ` up to a term bounded by
`(n + 1) ‖Dχ‖ ‖σ‖ ∏ ‖vᵢ‖`. -/
lemma norm_extDeriv_smul_apply_sub_le {n : ℕ} {χ : E → ℝ} {σ : E → E [⋀^Fin n]→L[ℝ] W}
    {x : E} (hχ : DifferentiableAt ℝ χ x) (hσ : DifferentiableAt ℝ σ x) (v : Fin (n + 1) → E) :
    ‖extDeriv (fun y ↦ χ y • σ y) x v - χ x • extDeriv σ x v‖ ≤
      (n + 1) * (‖fderiv ℝ χ x‖ * ‖σ x‖) * ∏ i, ‖v i‖ := by
  have h : extDeriv (fun y ↦ χ y • σ y) x - χ x • extDeriv σ x =
      ContinuousAlternatingMap.alternatizeUncurryFin ((fderiv ℝ χ x).smulRight (σ x)) := by
    rw [extDeriv, extDeriv, fderiv_fun_smul hχ hσ,
      ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
      ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
      ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_add, map_smul,
      add_sub_cancel_left]
  have h' : extDeriv (fun y ↦ χ y • σ y) x v - χ x • extDeriv σ x v =
      ContinuousAlternatingMap.alternatizeUncurryFin ((fderiv ℝ χ x).smulRight (σ x)) v := by
    rw [← h]
    rfl
  rw [h']
  calc _ ≤ ‖ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ χ x).smulRight (σ x))‖ * ∏ i, ‖v i‖ := ContinuousAlternatingMap.le_opNorm _ _
    _ ≤ _ := by
      gcongr
      refine (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _).trans ?_
      rw [ContinuousLinearMap.norm_smulRight_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Multiplying by a scalar function keeps `P ∩ tsupport` compact. -/
lemma IsCompact.inter_tsupport_smul {n : ℕ} {P : Set E} {σ : E → E [⋀^Fin n]→L[ℝ] W}
    (hc : IsCompact (P ∩ tsupport σ)) (χ : E → ℝ) :
    IsCompact (P ∩ tsupport fun x ↦ χ x • σ x) := by
  have h := hc.inter_right (isClosed_tsupport fun x ↦ χ x • σ x)
  rwa [inter_assoc, inter_eq_right.2 (tsupport_smul_subset_right χ σ)] at h

/-- The cutoff limit on the region side: for cutoffs `χ_m ∈ [0, 1]` tending to `1` off a
null set with `∫ ‖Dχ_m‖ → 0`, `∫_{int P} d(χ_m σ) → ∫_{int P} dσ`. -/
lemma tendsto_setIntegral_interior_extDeriv_smul (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {n : ℕ} {P Z : Set E} {σ : E → E [⋀^Fin n]→L[ℝ] W} (hσ : ContDiffOn ℝ 1 σ P)
    (hc : IsCompact (P ∩ tsupport σ)) (hZ : μ Z = 0) {χ : ℕ → E → ℝ}
    (hχ : ∀ m, ContDiff ℝ 1 (χ m)) (hχc : ∀ m, HasCompactSupport (fderiv ℝ (χ m)))
    (hχ01 : ∀ m x, χ m x ∈ Icc (0 : ℝ) 1) (hχ1 : ∀ x ∉ Z, ∀ᶠ m in atTop, χ m x = 1)
    (hχd : Tendsto (fun m ↦ ∫ x, ‖fderiv ℝ (χ m) x‖ ∂μ) atTop (𝓝 0)) (v : Fin (n + 1) → E) :
    Tendsto (fun m ↦ ∫ x in interior P, extDeriv (fun y ↦ χ m y • σ y) x v ∂μ) atTop
      (𝓝 (∫ x in interior P, extDeriv σ x v ∂μ)) := by
  obtain ⟨S, hS⟩ := hσ.continuousOn.exists_bound_of_isCompact_inter_tsupport hc
  have hg := hσ.integrableOn_interior_extDeriv_apply μ hc v
  have hA : Tendsto (fun m ↦ ∫ x in interior P, χ m x • extDeriv σ x v ∂μ) atTop
      (𝓝 (∫ x in interior P, extDeriv σ x v ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖extDeriv σ x v‖)
      (fun m ↦ (hχ m).continuous.aestronglyMeasurable.smul hg.aestronglyMeasurable) hg.norm
      (fun m ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 m x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 m x).2
    · filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hZ)] with x hx
      exact tendsto_const_nhds.congr' ((hχ1 x hx).mono fun m hm ↦ by
        beta_reduce
        rw [hm, one_smul])
  have hint : ∀ m, Integrable (fun x ↦ ‖fderiv ℝ (χ m) x‖) μ := fun m ↦
    ((hχ m).continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport (hχc m).norm
  have hD : Tendsto (fun m ↦ ∫ x in interior P, (extDeriv (fun y ↦ χ m y • σ y) x v -
      χ m x • extDeriv σ x v) ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m ↦ (n + 1) * max S 0 * (∏ i, ‖v i‖) *
      ∫ x, ‖fderiv ℝ (χ m) x‖ ∂μ) (fun m ↦ ?_) ?_
    · refine (norm_integral_le_of_norm_le (g := fun x ↦ (n + 1) * max S 0 * (∏ i, ‖v i‖) *
        ‖fderiv ℝ (χ m) x‖) ((hint m).const_mul _).integrableOn ?_).trans ?_
      · filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
        refine ((norm_extDeriv_smul_apply_sub_le ((hχ m).differentiable one_ne_zero x)
          ((hσ.contDiffAt (mem_interior_iff_mem_nhds.1 hx)).differentiableAt one_ne_zero)
            v).trans ?_).trans_eq (by ring : (n + 1) * (‖fderiv ℝ (χ m) x‖ * max S 0) *
              ∏ i, ‖v i‖ = _)
        gcongr
        exact (hS x (interior_subset hx)).trans (le_max_left _ _)
      · rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (setIntegral_le_integral (hint m)
          (Eventually.of_forall fun x ↦ norm_nonneg _)) (by positivity))
    · simpa using hχd.const_mul ((n + 1) * max S 0 * ∏ i, ‖v i‖)
  have hsum := hA.add hD
  rw [add_zero] at hsum
  refine hsum.congr fun m ↦ ?_
  have h1 : IntegrableOn (fun x ↦ χ m x • extDeriv σ x v) (interior P) μ :=
    Integrable.mono' hg.norm ((hχ m).continuous.aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 m x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 m x).2)
  have h2 : IntegrableOn (fun x ↦ extDeriv (fun y ↦ χ m y • σ y) x v) (interior P) μ :=
    ((hχ m).contDiffOn.smul hσ).integrableOn_interior_extDeriv_apply μ
      (hc.inter_tsupport_smul (χ m)) v
  rw [← integral_add (f := fun x ↦ χ m x • extDeriv σ x v)
    (g := fun x ↦ extDeriv (fun y ↦ χ m y • σ y) x v - χ m x • extDeriv σ x v) h1 (h2.sub h1)]
  exact congrArg _ (funext fun x ↦ add_sub_cancel _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cutoff limit on a boundary sheet: for cutoffs `χ_m ∈ [0, 1]` tending to `1` off a
set whose preimage in the sheet is null, the sheet integrals of `χ_m σ` tend to that of `σ`. -/
lemma tendsto_integral_indicator_setOf_eventuallyEq_smul (μ₁ : Measure E₁)
    [IsFiniteMeasureOnCompacts μ₁] {n : ℕ} {P Z : Set E} {σ : E → E [⋀^Fin n]→L[ℝ] W}
    (hσ : ContinuousOn σ P) (hc : IsCompact (P ∩ tsupport σ)) {ℓ : E →L[ℝ] ℝ} {c : ℝ}
    {L : E₁ →L[ℝ] E} (hL : Injective L) {p : E} (hpL : ∀ w, ℓ (p + L w) ≤ c)
    (hZ : μ₁ {w | p + L w ∈ Z} = 0) {χ : ℕ → E → ℝ} (hχ : ∀ m, Continuous (χ m))
    (hχ01 : ∀ m x, χ m x ∈ Icc (0 : ℝ) 1) (hχ1 : ∀ x ∉ Z, ∀ᶠ m in atTop, χ m x = 1)
    (u : Fin n → E) (κ : ℝ) :
    Tendsto (fun m ↦ ∫ w, {w | P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c}}.indicator
      (fun w ↦ κ • (χ m (p + L w) • σ (p + L w)) u) w ∂μ₁) atTop
      (𝓝 (∫ w, {w | P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c}}.indicator
        (fun w ↦ κ • σ (p + L w) u) w ∂μ₁)) := by
  have hg := hσ.integrable_indicator_setOf_eventuallyEq μ₁ hc hL hpL u κ
  refine tendsto_integral_of_dominated_convergence _
    (fun m ↦ (((hχ m).continuousOn.smul hσ).integrable_indicator_setOf_eventuallyEq μ₁
      (hc.inter_tsupport_smul (χ m)) hL hpL u κ).aestronglyMeasurable) hg.norm
    (fun m ↦ Eventually.of_forall fun w ↦ ?_) ?_
  · by_cases hw : w ∈ {w | P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c}}
    · rw [indicator_of_mem hw, indicator_of_mem hw, ContinuousAlternatingMap.smul_apply,
        smul_comm, norm_smul (χ m _), Real.norm_eq_abs, abs_of_nonneg (hχ01 m _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 m _).2
    · rw [indicator_of_notMem hw, indicator_of_notMem hw]
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ] with w hw
    refine tendsto_const_nhds.congr' ((hχ1 _ hw).mono fun m hm ↦ ?_)
    beta_reduce
    by_cases hw' : w ∈ {w | P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c}}
    · rw [indicator_of_mem hw', indicator_of_mem hw', hm, one_smul]
    · rw [indicator_of_notMem hw', indicator_of_notMem hw']

end Integrable

section Sheets

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₁ = k)]
  {N : ℕ} {ℓ : Fin N → E →L[ℝ] ℝ} {c : Fin N → ℝ} {nv : Fin N → E} {L : Fin N → E₁ →L[ℝ] E}
  {p : Fin N → E}

/-- A piece inside the interior of `P` contributes nothing to either side. -/
lemma sheets_integral_eq_zero_of_tsupport_subset_interior (o : Orientation ℝ E (Fin (k + 1)))
    {P : Set E} {τ : E → E [⋀^Fin k]→L[ℝ] W}
    (hτ : ContDiffOn ℝ 1 τ P) (hτc : HasCompactSupport τ) (hτP : tsupport τ ⊆ interior P)
    (hn : ∀ j, ℓ j (nv j) = 1) (hpL : ∀ j w, ℓ j (p j + L j w) = c j) :
    ∫ x in interior P, o.frameSign (finBasisOfFinrankEq ℝ E Fact.out) •
        extDeriv τ x (finBasisOfFinrankEq ℝ E Fact.out)
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar = 0 ∧
      ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) •
          τ (p j + L j w) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) w
        ∂(finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar = 0 := by
  have hτ' := hτ.contDiff_of_tsupport_subset_interior hτP
  refine ⟨?_, Finset.sum_eq_zero fun j _ ↦ ?_⟩
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [extDeriv_apply_eq_zero_of_notMem_tsupport (fun h ↦ hx (hτP h)), smul_zero],
      integral_smul, integral_extDeriv_apply_eq_zero_of_integrable _
        (hτ'.differentiable one_ne_zero) (hτ'.continuous.integrable_of_hasCompactSupport hτc)
        (fun w ↦ ((hτ'.continuous_fderiv one_ne_zero).clm_apply
          continuous_const).integrable_of_hasCompactSupport (hτc.fderiv_apply (𝕜 := ℝ) w)),
      smul_zero]
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}
    · rw [indicator_of_mem hw, image_eq_zero_of_notMem_tsupport fun h ↦
        (mem_and_notMem_interior_of_eventuallyEq_setOf_le (fun h0 ↦ by simpa [h0] using hn j)
          (hpL j w) hw).2.1 (hτP h)]
      simp
    · rw [indicator_of_notMem hw]
      rfl

/-- A piece missing the interior of `P` contributes nothing to either side. -/
lemma sheets_integral_eq_zero_of_inter_interior_eq_empty (o : Orientation ℝ E (Fin (k + 1)))
    {P U : Set E} (hU : IsOpen U) (hUP : U ∩ interior P = ∅) {τ : E → E [⋀^Fin k]→L[ℝ] W}
    (hτU : tsupport τ ⊆ U) (hn : ∀ j, ℓ j (nv j) = 1) (hpL : ∀ j w, ℓ j (p j + L j w) = c j) :
    ∫ x in interior P, o.frameSign (finBasisOfFinrankEq ℝ E Fact.out) •
        extDeriv τ x (finBasisOfFinrankEq ℝ E Fact.out)
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar = 0 ∧
      ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) •
          τ (p j + L j w) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) w
        ∂(finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar = 0 := by
  refine ⟨setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_,
    Finset.sum_eq_zero fun j _ ↦ integral_eq_zero_of_ae (Eventually.of_forall fun w ↦ ?_)⟩
  · rw [extDeriv_apply_eq_zero_of_notMem_tsupport (fun h ↦ (hUP ▸ ⟨hτU h, hx⟩ :
      x ∈ (∅ : Set E))), smul_zero]
  · by_cases hw : w ∈ {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}
    · rw [indicator_of_mem hw, image_eq_zero_of_notMem_tsupport fun h ↦
        ((mem_and_notMem_interior_of_eventuallyEq_setOf_le (fun h0 ↦ by simpa [h0] using hn j)
          (hpL j w) hw).2.2 U (hU.mem_nhds (hτU h))).ne_empty hUP]
      simp
    · rw [indicator_of_notMem hw]
      rfl

/-- A half-space piece: where `P` agrees on an open set containing the support of `τ` with
the half-space of the sheet `j₀`, the interior integral of `dτ` is the boundary sum. -/
lemma setIntegral_interior_extDeriv_eq_sum_sheets_of_inter_eq
    (o : Orientation ℝ E (Fin (k + 1))) {P U : Set E} (hU : IsOpen U)
    {τ : E → E [⋀^Fin k]→L[ℝ] W} (hτ : ContDiffOn ℝ 1 τ P)
    (hτc : HasCompactSupport τ) (hτU : tsupport τ ⊆ U) (hn : ∀ j, ℓ j (nv j) = 1)
    (hL : ∀ j, Injective (L j)) (hℓL : ∀ j w, ℓ j (L j w) = 0) (hp : ∀ j, ℓ j (p j) = c j)
    (hd : ∀ j j', {y | ℓ j y ≤ c j} = {y | ℓ j' y ≤ c j'} → j = j') (j₀ : Fin N)
    (hPU : P ∩ U = {y | ℓ j₀ y ≤ c j₀} ∩ U) :
    ∫ x in interior P, o.frameSign (finBasisOfFinrankEq ℝ E Fact.out) •
        extDeriv τ x (finBasisOfFinrankEq ℝ E Fact.out)
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar =
      ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) •
          τ (p j + L j w) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) w
        ∂(finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar := by
  have hℓ : ∀ j, ℓ j ≠ 0 := fun j h ↦ by simpa [h] using hn j
  have hpL : ∀ j w, ℓ j (p j + L j w) = c j := fun j w ↦ by rw [map_add, hp, hℓL, add_zero]
  have hint : interior P ∩ U = {y | ℓ j₀ y < c j₀} ∩ U := by
    rw [← (ContinuousLinearMap.interior_setOf_le (hℓ j₀) (c j₀)), ← hU.interior_eq,
      ← interior_inter, ← interior_inter, hPU]
  rw [setIntegral_eq_setIntegral_of_inter_eq isOpen_interior.measurableSet
    (isOpen_lt (ℓ j₀).continuous continuous_const).measurableSet hint fun x hx ↦ by
      rw [extDeriv_apply_eq_zero_of_notMem_tsupport (fun h ↦ hx (hτU h)), smul_zero],
    setIntegral_extDeriv_halfSpace_eq o (hn j₀) (hL j₀) (hℓL j₀) (hp j₀)
      (hτ.contDiffOn_of_inter_eq hU hPU hτU) hτc]
  rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _)]
  · refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ {w | P =ᶠ[𝓝 (p j₀ + L j₀ w)] {y | ℓ j₀ y ≤ c j₀}}
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw]
      beta_reduce
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hw (eventuallyEq_of_inter_eq hU hPU (hτU h))]
      simp
  · intro j _ hj
    refine integral_eq_zero_of_ae (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}
    · rw [indicator_of_mem hw, image_eq_zero_of_notMem_tsupport fun h ↦ hj (hd j j₀
        (ContinuousLinearMap.setOf_le_eq_of_eventuallyEq (hℓ j) (hpL j w)
          (hw.symm.trans (eventuallyEq_of_inter_eq hU hPU (hτU h)))))]
      simp
    · rw [indicator_of_notMem hw]
      rfl

/-- Both sides are additive over finitely many forms `C¹` on `P` with `P ∩ tsupport` compact. -/
lemma sheets_integral_finsetSum (o : Orientation ℝ E (Fin (k + 1))) {P : Set E} {ι : Type*}
    (s : Finset ι) {τ : ι → E → E [⋀^Fin k]→L[ℝ] W} (hτ : ∀ i ∈ s, ContDiffOn ℝ 1 (τ i) P)
    (hc : ∀ i ∈ s, IsCompact (P ∩ tsupport (τ i))) {T : E → E [⋀^Fin k]→L[ℝ] W}
    (hT : ∀ x, T x = ∑ i ∈ s, τ i x) (hL : ∀ j, Injective (L j))
    (hpL : ∀ j w, ℓ j (p j + L j w) ≤ c j) :
    ∫ x in interior P, o.frameSign (finBasisOfFinrankEq ℝ E Fact.out) •
        extDeriv T x (finBasisOfFinrankEq ℝ E Fact.out)
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar =
      ∑ i ∈ s, ∫ x in interior P, o.frameSign (finBasisOfFinrankEq ℝ E Fact.out) •
        extDeriv (τ i) x (finBasisOfFinrankEq ℝ E Fact.out)
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar ∧
    ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) •
          T (p j + L j w) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) w
        ∂(finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar =
      ∑ i ∈ s, ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) •
          τ i (p j + L j w) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) w
        ∂(finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar := by
  obtain rfl : T = fun x ↦ ∑ i ∈ s, τ i x := funext hT
  refine ⟨?_, ?_⟩
  · rw [← integral_finsetSum (f := fun i x ↦ o.frameSign (finBasisOfFinrankEq ℝ E
      (Fact.out : finrank ℝ E = k + 1)) • extDeriv (τ i) x (finBasisOfFinrankEq ℝ E Fact.out)) _
      fun i hi ↦ ((hτ i hi).integrableOn_interior_extDeriv_apply _ (hc i hi) _).smul _]
    refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ ?_
    rw [extDeriv, fderiv_fun_sum fun i hi ↦
        ((hτ i hi).contDiffAt (mem_interior_iff_mem_nhds.1 hx)).differentiableAt one_ne_zero,
      ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
      map_sum, ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
    rfl
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_finsetSum _ fun i hi ↦
      ((hτ i hi).continuousOn.integrable_indicator_setOf_eventuallyEq _ (hc i hi) (hL j) (hpL j)
        _ _)]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only
    rw [← Finset.sum_apply, ← Finset.indicator_sum]
    refine congrArg (fun f ↦ indicator _ f w) (funext fun w ↦ ?_)
    rw [Finset.sum_apply, ContinuousAlternatingMap.sum_apply, Finset.smul_sum]

/-- **Polyhedral Stokes on the model away from the skeleton**: for a form `C¹` on `P`, vanishing
off a compact `K` and near `Z`, a partition of unity subordinate to the trichotomy cover of `K \ Z`
reads the interior integral of `dτ` as the sum over the sheets of the boundary integrals. -/
lemma setIntegral_interior_extDeriv_eq_sum_sheets_of_eventually_eq_zero
    (o : Orientation ℝ E (Fin (k + 1))) {P K Z : Set E} (hK : IsCompact K)
    {τ : E → E [⋀^Fin k]→L[ℝ] W} (hτK : ∀ x ∉ K, τ x = 0) (hτZ : ∀ᶠ x in 𝓝ˢ Z, τ x = 0)
    (hτ : ContDiffOn ℝ 1 τ P) (hc : IsCompact (P ∩ tsupport τ)) (hn : ∀ j, ℓ j (nv j) = 1)
    (hL : ∀ j, Injective (L j)) (hℓL : ∀ j w, ℓ j (L j w) = 0) (hp : ∀ j, ℓ j (p j) = c j)
    (hd : ∀ j j', {y | ℓ j y ≤ c j} = {y | ℓ j' y ≤ c j'} → j = j')
    (hcl : ∀ y ∈ K \ Z, ∃ U, IsOpen U ∧ y ∈ U ∧ (U ⊆ interior P ∨ U ∩ interior P = ∅ ∨
      ∃ j, P ∩ U = {x | ℓ j x ≤ c j} ∩ U)) :
    ∫ x in interior P, o.frameSign (finBasisOfFinrankEq ℝ E Fact.out) •
        extDeriv τ x (finBasisOfFinrankEq ℝ E Fact.out)
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar =
      ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) •
          τ (p j + L j w) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) w
        ∂(finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar := by
  have hpL : ∀ j w, ℓ j (p j + L j w) = c j := fun j w ↦ by rw [map_add, hp, hℓL, add_zero]
  obtain ⟨O, hOo, hZO, hO0⟩ := mem_nhdsSet_iff_exists.1 hτZ
  have hclU : ∀ y, ∃ U : Set E, IsOpen U ∧ (y ∈ K \ Z → y ∈ U ∧ (U ⊆ interior P ∨
      U ∩ interior P = ∅ ∨ ∃ j, P ∩ U = {x | ℓ j x ≤ c j} ∩ U)) ∧ (y ∉ K \ Z → U = ∅) :=
    fun y ↦ by
      by_cases hy : y ∈ K \ Z
      · obtain ⟨U, hU, hyU, h⟩ := hcl y hy
        exact ⟨U, hU, fun _ ↦ ⟨hyU, h⟩, fun h' ↦ absurd hy h'⟩
      · exact ⟨∅, isOpen_empty, fun h' ↦ absurd h' hy, fun _ ↦ rfl⟩
  choose U hUo hUK hU0 using hclU
  obtain ⟨s, ψ, hψ, hψ1⟩ := (hK.diff hOo).exists_finset_contDiff_sum_eq_one U
    fun y hy ↦ (hUo y).mem_nhds (hUK y ⟨hy.1, fun hz ↦ hy.2 (hZO hz)⟩).1
  have hτs : ∀ y ∈ s, ContDiffOn ℝ 1 (fun x ↦ ψ y x • τ x) P := fun y hy ↦
    ((hψ y hy).1.of_le (m := 1) (by simp)).contDiffOn.smul hτ
  have hτU : ∀ y ∈ s, tsupport (fun x ↦ ψ y x • τ x) ⊆ U y := fun y hy ↦
    (tsupport_smul_subset_left _ _).trans (hψ y hy).2.2
  have hT : ∀ x, τ x = ∑ y ∈ s, ψ y x • τ x := fun x ↦ by
    by_cases hx : x ∈ K \ O
    · rw [← Finset.sum_smul, hψ1 x hx, one_smul]
    · by_cases hxK : x ∈ K
      · rw [(hO0 (not_not.1 fun h ↦ hx ⟨hxK, h⟩) : τ x = 0)]
        simp
      · rw [hτK x hxK]
        simp
  obtain ⟨hsumL, hsumB⟩ := sheets_integral_finsetSum (E₁ := E₁) o s hτs
    (fun y _ ↦ hc.inter_tsupport_smul (ψ y)) hT hL fun j w ↦ (hpL j w).le
  rw [hsumL, hsumB]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  by_cases hyKZ : y ∈ K \ Z
  · rcases (hUK y hyKZ).2 with h | h | ⟨j₀, hj₀⟩
    · obtain ⟨h1, h2⟩ := sheets_integral_eq_zero_of_tsupport_subset_interior (E₁ := E₁) (W := W)
        o (hτs y hy) (hψ y hy).2.1.smul_right ((hτU y hy).trans h) hn hpL
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := sheets_integral_eq_zero_of_inter_interior_eq_empty (E₁ := E₁) o
        (hUo y) h (hτU y hy) hn hpL
      rw [h1, h2]
    · exact setIntegral_interior_extDeriv_eq_sum_sheets_of_inter_eq o (hUo y) (hτs y hy)
        (hψ y hy).2.1.smul_right (hτU y hy) hn hL hℓL hp hd j₀ hj₀
  · obtain ⟨h1, h2⟩ := sheets_integral_eq_zero_of_inter_interior_eq_empty (E₁ := E₁) o
      (hUo y) (by rw [hU0 y hyKZ, empty_inter]) (hτU y hy) hn hpL
    rw [h1, h2]

/-- **Polyhedral Stokes on the model, read on sheets**: for a form `C¹` on `P`, vanishing off a
compact `K`, the interior integral of `dσ` is the sum over the sheets of the boundary integrals,
when `P` near each point of `K` off a compact `H^k`-null `Z` fills an open set, misses its
interior, or is the half-space of a sheet. -/
lemma setIntegral_interior_extDeriv_eq_sum_sheets (o : Orientation ℝ E (Fin (k + 1)))
    {P K Z : Set E} (hK : IsCompact K) (hPK : IsClosed (P ∩ K)) {σ : E → E [⋀^Fin k]→L[ℝ] W}
    (hσK : ∀ x ∉ K, σ x = 0) (hσ : ContDiffOn ℝ 1 σ P) {N : ℕ} {ℓ : Fin N → E →L[ℝ] ℝ}
    {c : Fin N → ℝ} {nv : Fin N → E} {L : Fin N → E₁ →L[ℝ] E} {p : Fin N → E}
    (hn : ∀ j, ℓ j (nv j) = 1) (hL : ∀ j, Injective (L j)) (hℓL : ∀ j w, ℓ j (L j w) = 0)
    (hp : ∀ j, ℓ j (p j) = c j) (hd : ∀ j j', {y | ℓ j y ≤ c j} = {y | ℓ j' y ≤ c j'} → j = j')
    (hZc : IsCompact Z) (hZH : Measure.hausdorffMeasure (k : ℝ) Z = 0)
    (hZμ : (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar Z = 0)
    (hZ₁ : ∀ j, (finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar
      {w | p j + L j w ∈ Z} = 0)
    (hcl : ∀ y ∈ K \ Z, ∃ U, IsOpen U ∧ y ∈ U ∧ (U ⊆ interior P ∨ U ∩ interior P = ∅ ∨
      ∃ j, P ∩ U = {x | ℓ j x ≤ c j} ∩ U)) :
    ∫ x in interior P, o.frameSign (finBasisOfFinrankEq ℝ E Fact.out) •
        extDeriv σ x (finBasisOfFinrankEq ℝ E Fact.out)
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar =
      ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) •
          σ (p j + L j w) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) w
        ∂(finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar := by
  set bE := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)
  set b₁ := finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)
  have htsK : tsupport σ ⊆ K :=
    closure_minimal (fun x hx ↦ not_not.1 fun h ↦ hx (hσK x h)) hK.isClosed
  have hc : IsCompact (P ∩ tsupport σ) := by
    rw [← inter_eq_right.2 htsK, ← inter_assoc]
    exact (hK.of_isClosed_subset hPK inter_subset_right).inter_right (isClosed_tsupport σ)
  have hpL : ∀ j w, ℓ j (p j + L j w) = c j := fun j w ↦ by rw [map_add, hp, hℓL, add_zero]
  have hZ0 : Measure.hausdorffMeasure ((finrank ℝ E : ℝ) - 1) Z = 0 := by
    rwa [(Fact.out : finrank ℝ E = k + 1), Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hcut : ∀ m : ℕ, ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝ˢ Z, χ x = 0) ∧ (∀ x ∉ thickening (1 / ((m : ℝ) + 1)) Z, χ x = 1) ∧
      HasCompactSupport (fderiv ℝ χ) ∧ ∫ x, ‖fderiv ℝ χ x‖ ∂bE.addHaar < 1 / ((m : ℝ) + 1) :=
    fun m ↦ MeasureTheory.exists_contDiff_cutoff_of_hausdorffMeasure_eq_zero bE.addHaar hZc hZ0
      (isOpen_thickening.mem_nhdsSet.2 (self_subset_thickening (by positivity) Z))
      (by positivity)
  choose χ hχs hχ01 hχ0 hχ1 hχc hχd using hcut
  have hχ1' : ∀ x ∉ Z, ∀ᶠ m in atTop, χ m x = 1 := fun x hx ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hZc.isClosed.isOpen_compl x hx
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop M] with m hm
    refine hχ1 m x fun hxT ↦ ?_
    obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 hxT
    exact hball (mem_ball.2 (by
      rw [dist_comm]
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < M + 1)
        (by exact_mod_cast Nat.add_le_add_right hm 1 : (M : ℝ) + 1 ≤ m + 1)])) hz
  have hχ1s : ∀ m, ContDiff ℝ 1 (χ m) := fun m ↦ (hχs m).of_le (by exact_mod_cast le_top)
  have hdz : Tendsto (fun m ↦ ∫ x, ‖fderiv ℝ (χ m) x‖ ∂bE.addHaar) atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ integral_nonneg fun x ↦ norm_nonneg _) (fun m ↦ (hχd m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have heq : ∀ m, ∫ x in interior P, o.frameSign bE •
        extDeriv (fun y ↦ χ m y • σ y) x bE ∂bE.addHaar =
      ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ b₁)) •
          (χ m (p j + L j w) • σ (p j + L j w)) (⇑(L j) ∘ b₁)) w ∂b₁.addHaar := fun m ↦
    setIntegral_interior_extDeriv_eq_sum_sheets_of_eventually_eq_zero o hK
      (fun x hx ↦ by rw [hσK x hx, smul_zero]) ((hχ0 m).mono fun x hx ↦ by rw [hx, zero_smul])
      ((hχ1s m).contDiffOn.smul hσ) (hc.inter_tsupport_smul (χ m)) hn hL hℓL hp hd hcl
  have hlimL : Tendsto (fun m ↦ ∫ x in interior P, o.frameSign bE •
      extDeriv (fun y ↦ χ m y • σ y) x bE ∂bE.addHaar) atTop
      (𝓝 (∫ x in interior P, o.frameSign bE • extDeriv σ x bE ∂bE.addHaar)) := by
    simp_rw [integral_smul]
    exact (tendsto_setIntegral_interior_extDeriv_smul bE.addHaar hσ hc hZμ hχ1s hχc hχ01 hχ1'
      hdz bE).const_smul _
  have hlimB := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦
    tendsto_integral_indicator_setOf_eventuallyEq_smul b₁.addHaar hσ.continuousOn hc (hL j)
      (fun w ↦ (hpL j w).le) (hZ₁ j) (fun m ↦ (hχs m).continuous) hχ01 hχ1'
      (⇑(L j) ∘ b₁) (o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ b₁)))
  exact tendsto_nhds_unique (hlimL.congr heq) hlimB

/-- The trichotomy passes to a set agreeing on an open `V`: if `Q` near `U` fills, misses, or
is cut out by some `S` with `R S`, and `P ∩ V = Q ∩ V`, the same holds for `P` on `U ∩ V`. -/
lemma trichotomy_inter_of_inter_eq {X : Type*} [TopologicalSpace X] {P Q U V : Set X}
    {R : Set X → Prop} (hV : IsOpen V) (hPQ : P ∩ V = Q ∩ V)
    (h : U ⊆ interior Q ∨ U ∩ interior Q = ∅ ∨ ∃ S, R S ∧ Q ∩ U = S ∩ U) :
    U ∩ V ⊆ interior P ∨ U ∩ V ∩ interior P = ∅ ∨ ∃ S, R S ∧ P ∩ (U ∩ V) = S ∩ (U ∩ V) := by
  have hint : interior P ∩ V = interior Q ∩ V := by
    rw [← hV.interior_eq, ← interior_inter, ← interior_inter, hPQ]
  rcases h with h | h | ⟨S, hS, h⟩
  · exact Or.inl fun z hz ↦ (hint.symm ▸ ⟨h hz.1, hz.2⟩ : z ∈ interior P ∩ V).1
  · refine Or.inr (Or.inl (eq_empty_of_forall_notMem fun z hz ↦ ?_))
    exact (h ▸ ⟨hz.1.1, (hint ▸ ⟨hz.2, hz.1.2⟩ : z ∈ interior Q ∩ V).1⟩ : z ∈ (∅ : Set X))
  · refine Or.inr (Or.inr ⟨S, hS, ?_⟩)
    rw [inter_comm U V, ← inter_assoc, hPQ, inter_assoc, inter_comm V U, ← inter_assoc, h,
      inter_assoc]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A measure vanishing on the intersections of distinct hyperplanes of a description vanishes on
its skeleton. -/
lemma measure_inter_skeleton_eq_zero (ν : Measure E) {a b : ℕ}
    (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ) (T : Set E)
    (h : ∀ i j i' j', ℓ i j ≠ 0 → ℓ i' j' ≠ 0 → {y | ℓ i j y = c i j} ≠ {y | ℓ i' j' y = c i' j'} →
      ν ({z | ℓ i j z = c i j} ∩ {z | ℓ i' j' z = c i' j'}) = 0) :
    ν (T ∩ ⋃ (i : Fin a) (j : Fin b) (i' : Fin a) (j' : Fin b),
      {_z : E | ℓ i j ≠ 0 ∧ ℓ i' j' ≠ 0 ∧ {y | ℓ i j y = c i j} ≠ {y | ℓ i' j' y = c i' j'}} ∩
        ({z | ℓ i j z = c i j} ∩ {z | ℓ i' j' z = c i' j'})) = 0 := by
  refine measure_mono_null inter_subset_right ?_
  simp only [measure_iUnion_null_iff]
  intro i j i' j'
  by_cases hc : ℓ i j ≠ 0 ∧ ℓ i' j' ≠ 0 ∧ {y | ℓ i j y = c i j} ≠ {y | ℓ i' j' y = c i' j'}
  · exact measure_mono_null inter_subset_right (h i j i' j' hc.1 hc.2.1 hc.2.2)
  · simp only [hc, ofPred_false, empty_inter, measure_empty]

/-- Sheets of a locally polyhedral set (Bourbaki, *Variétés* 11.3.1): near a compact `K` on
which `P` is locally a finite union of finite intersections of closed half-spaces, there are
finitely many distinct closed half-spaces `{ℓ j ≤ c j}` (each with a unit normal `nv j` and a
parametrization `p j + L j` of its boundary by `E₁`) and a compact `Z`, `H^k`-null, Haar-null and
null on every sheet, such that near each point of `K` off `Z`, `P` fills an open set, misses its
interior, or is one of the half-spaces; and `P ∩ K` is closed. -/
lemma exists_sheets_of_eventuallyEq_polyhedron {P K : Set E} (hK : IsCompact K)
    (hP : ∀ x ∈ K, ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ),
      P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) :
    ∃ (N : ℕ) (ℓ : Fin N → E →L[ℝ] ℝ) (c : Fin N → ℝ) (nv : Fin N → E)
      (L : Fin N → E₁ →L[ℝ] E) (p : Fin N → E) (Z : Set E),
      (∀ j, ℓ j (nv j) = 1) ∧ (∀ j, Injective (L j)) ∧ (∀ j w, ℓ j (L j w) = 0) ∧
      (∀ j, ℓ j (p j) = c j) ∧ (∀ j j', {y | ℓ j y ≤ c j} = {y | ℓ j' y ≤ c j'} → j = j') ∧
      IsCompact Z ∧ Measure.hausdorffMeasure (k : ℝ) Z = 0 ∧
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar Z = 0 ∧
      (∀ j, (finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar
        {w | p j + L j w ∈ Z} = 0) ∧
      (∀ y ∈ K \ Z, ∃ U, IsOpen U ∧ y ∈ U ∧ (U ⊆ interior P ∨ U ∩ interior P = ∅ ∨
        ∃ j, P ∩ U = {x | ℓ j x ≤ c j} ∩ U)) ∧ IsClosed (P ∩ K) := by
  classical
  have hloc : ∀ x ∈ K, ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ)
      (r : ℝ), 0 < r ∧ ∀ z ∈ ball x r, (z ∈ P ↔ z ∈ ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) :=
    fun x hx ↦ by
      obtain ⟨a, b, ℓ, c, h⟩ := hP x hx
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h.mem_iff
      exact ⟨a, b, ℓ, c, r, hr, fun z hz ↦ hball hz⟩
  choose! a b ℓd cd r hr hPQ using hloc
  obtain ⟨s, hsK, hcov⟩ := hK.elim_nhds_subcover (fun x ↦ ball x (r x / 2))
    fun x hx ↦ ball_mem_nhds x (half_pos (hr x hx))
  -- the half-spaces of all constraints, both orientations
  set ℓι : (Σ x : s, Fin (a x) × Fin (b x) × Bool) → E →L[ℝ] ℝ := fun q ↦
    if q.2.2.2 then ℓd q.1 q.2.1 q.2.2.1 else -ℓd q.1 q.2.1 q.2.2.1 with hℓι
  set cι : (Σ x : s, Fin (a x) × Fin (b x) × Bool) → ℝ := fun q ↦
    if q.2.2.2 then cd q.1 q.2.1 q.2.2.1 else -cd q.1 q.2.1 q.2.2.1 with hcι
  set 𝒮 : Finset (Set E) := (Finset.univ.filter fun q ↦ ℓι q ≠ 0).image
    fun q ↦ {y | ℓι q y ≤ cι q} with h𝒮
  set e : Fin 𝒮.card ≃ 𝒮 := 𝒮.equivFin.symm
  have hmem : ∀ j : Fin 𝒮.card, ∃ q, ℓι q ≠ 0 ∧ {y | ℓι q y ≤ cι q} = (e j : Set E) :=
    fun j ↦ by
      obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 (e j).2
      exact ⟨q, (Finset.mem_filter.1 hq).2, hqe⟩
  choose qj hqj hqe using hmem
  have hparam : ∀ j, ∃ (n : E) (L : E₁ →L[ℝ] E) (p : E), ℓι (qj j) n = 1 ∧ Injective L ∧
      (∀ w, ℓι (qj j) (L w) = 0) ∧ ℓι (qj j) p = cι (qj j) := fun j ↦
    ContinuousLinearMap.exists_hyperplane_param (k := k) Fact.out Fact.out (hqj j) _
  choose nv L p hn hL hℓL hp using hparam
  have hsheet : ∀ q, ℓι q ≠ 0 → ∃ j, {y | ℓι (qj j) y ≤ cι (qj j)} = {y | ℓι q y ≤ cι q} :=
    fun q hq ↦ ⟨e.symm ⟨_, Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩,
      rfl⟩⟩, by rw [hqe, e.apply_symm_apply]⟩
  have hd : ∀ j j', {y | ℓι (qj j) y ≤ cι (qj j)} = {y | ℓι (qj j') y ≤ cι (qj j')} → j = j' :=
    fun j j' h ↦ e.injective (Subtype.ext (by rw [← hqe, ← hqe, h]))
  -- the skeleton
  set Skel : E → Set E := fun x ↦ ⋃ (i : Fin (a x)) (j : Fin (b x)) (i' : Fin (a x))
    (j' : Fin (b x)), {_z : E | ℓd x i j ≠ 0 ∧ ℓd x i' j' ≠ 0 ∧
      {y | ℓd x i j y = cd x i j} ≠ {y | ℓd x i' j' y = cd x i' j'}} ∩
      ({z | ℓd x i j z = cd x i j} ∩ {z | ℓd x i' j' z = cd x i' j'}) with hSkel
  set Z := ⋃ x ∈ s, K ∩ closedBall x (r x / 2) ∩ Skel x with hZ
  have hSkelc : ∀ x, IsClosed (Skel x) := fun x ↦ isClosed_iUnion_of_finite fun i ↦
    isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun i' ↦
      isClosed_iUnion_of_finite fun j' ↦ isClosed_const.inter
        ((isClosed_eq (ℓd x i j).continuous continuous_const).inter
          (isClosed_eq (ℓd x i' j' ).continuous continuous_const))
  have hZc : IsCompact Z := s.finite_toSet.isCompact_biUnion fun x _ ↦
    (hK.inter_right isClosed_closedBall).inter_right (hSkelc x)
  have hZnull : ∀ ν : Measure E, (∀ x ∈ s, ∀ i j i' j', ℓd x i j ≠ 0 → ℓd x i' j' ≠ 0 →
      {y | ℓd x i j y = cd x i j} ≠ {y | ℓd x i' j' y = cd x i' j'} →
      ν ({z | ℓd x i j z = cd x i j} ∩ {z | ℓd x i' j' z = cd x i' j'}) = 0) → ν Z = 0 :=
    fun ν h ↦ (measure_biUnion_null_iff s.countable_toSet).2 fun x hx ↦
      measure_inter_skeleton_eq_zero ν (ℓd x) (cd x) _ (h x hx)
  have hcl : ∀ y ∈ K \ Z, ∃ U, IsOpen U ∧ y ∈ U ∧ (U ⊆ interior P ∨ U ∩ interior P = ∅ ∨
      ∃ j, P ∩ U = {x | ℓι (qj j) x ≤ cι (qj j)} ∩ U) := by
    rintro y ⟨hyK, hyZ⟩
    obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.1 (hcov hyK)
    obtain ⟨U₀, hU₀, hyU₀, htri⟩ := exists_isOpen_polyhedron_trichotomy (y := y)
      fun i j i' j' h1 h2 h3 h4 ↦ by_contra fun hne ↦ hyZ (mem_iUnion₂.2 ⟨x, hxs,
        ⟨hyK, ball_subset_closedBall hyx⟩, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2
          ⟨i', mem_iUnion.2 ⟨j', ⟨h1, h2, hne⟩, h3, h4⟩⟩⟩⟩⟩)
    refine ⟨U₀ ∩ ball x (r x), hU₀.inter isOpen_ball,
      ⟨hyU₀, ball_subset_ball (half_le_self (hr x (hsK x hxs)).le) hyx⟩,
      (trichotomy_inter_of_inter_eq (R := fun S ↦ ∃ j, S = {x | ℓι (qj j) x ≤ cι (qj j)})
        isOpen_ball
        (Set.ext fun z ↦ and_congr_left (hPQ x (hsK x hxs) z))
        (htri.imp_right (Or.imp_right ?_))).imp_right
          (Or.imp_right fun ⟨_, ⟨j, hj⟩, h⟩ ↦ ⟨j, hj ▸ h⟩)⟩
    rintro ⟨i, j, hℓ0, -, sg, hsg, hQS⟩
    rcases hsg with rfl | rfl
    · obtain ⟨j₀, hj₀⟩ := hsheet ⟨⟨x, hxs⟩, i, j, true⟩ (by simpa [hℓι] using hℓ0)
      refine ⟨_, ⟨j₀, rfl⟩, hQS.trans ?_⟩
      rw [hj₀]
      congr 1
      ext z
      simp [hℓι, hcι]
    · obtain ⟨j₀, hj₀⟩ := hsheet ⟨⟨x, hxs⟩, i, j, false⟩ (by simpa [hℓι] using hℓ0)
      refine ⟨_, ⟨j₀, rfl⟩, hQS.trans ?_⟩
      rw [hj₀]
      congr 1
      ext z
      simp [hℓι, hcι]
  refine ⟨𝒮.card, fun j ↦ ℓι (qj j), fun j ↦ cι (qj j), nv, L, p, Z, hn, hL, hℓL, hp, hd, hZc,
    hZnull _ fun x _ i j i' j' h1 h2 h3 ↦
      Measure.hausdorffMeasure_setOf_eq_inter_eq_zero Fact.out h1 h2 h3,
    hZnull _ fun x _ i j i' j' h1 _ _ ↦ measure_mono_null (fun z hz ↦ hz.1)
      (Measure.addHaar_preimage_linearMap_singleton _ (L := (ℓd x i j : E →ₗ[ℝ] ℝ))
        (fun h ↦ h1 (ContinuousLinearMap.coe_injective h)) (cd x i j)),
    fun j ↦ ?_, hcl, IsClosed.inter_of_forall_eventuallyEq hK.isClosed fun x hx ↦ ?_⟩
  · have hm : Measurable fun w ↦ p j + L j w :=
      (by fun_prop : Continuous fun w ↦ p j + L j w).measurable
    refine (Measure.map_apply hm hZc.isClosed.measurableSet).symm.trans
      (hZnull _ fun x _ i j' i' j'' h1 h2 h3 ↦ ?_)
    rw [Measure.map_apply hm ((isClosed_eq (ℓd x i j').continuous continuous_const).inter
      (isClosed_eq (ℓd x i' j'').continuous continuous_const)).measurableSet]
    exact Measure.addHaar_preimage_setOf_eq_inter_eq_zero (k := k) Fact.out Fact.out _ (hn j)
      (hL j) (hℓL j) (p j) h1 h2 h3
  · obtain ⟨a', b', ℓ', c', h⟩ := hP x hx
    exact ⟨_, isClosed_iUnion_of_finite fun i ↦ isClosed_iInter fun j ↦
      isClosed_le (ℓ' i j).continuous continuous_const, h⟩

end Sheets
