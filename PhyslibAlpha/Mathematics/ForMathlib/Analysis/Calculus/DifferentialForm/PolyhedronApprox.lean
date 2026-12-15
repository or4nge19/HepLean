/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.DifferentialForm.Polyhedron
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap.Precomp
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.Extension
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.ContinuousOn

/-!
# Stokes for polyhedra and approximable forms

This file proves a weak form of `setIntegral_interior_extDeriv_eq_sum_sheets`.

## i. Overview

A pair `(τ, ρ)` of a
`k`-form and a `(k + 1)`-form, continuous on the points of `P` adherent to its interior, satisfies
`∫_{int P} ρ = ∑ sheets ∫ τ` as soon as, near every point off the skeleton where `P` is convex with
interior, `τ` is the bounded limit of forms `C¹` on `P` whose exterior derivatives tend boundedly
to `ρ` on the interior. This is the form that a `C¹` image of a polyhedron needs: a pulled-back
form is only continuous, and its approximants are pull-backs along smooth approximations of the map
on convex pieces. The file also describes the cells of a polyhedral germ, and the image of a
polyhedron under a map `C¹` on it with invertible derivative.

**Implementation notes**

No smoothness of `τ` or `ρ`, no closedness of `P` (only of `P ∩ K`) and no extension across the
corners is asked: the cutoffs act at the skeleton, and the approximants are asked only at the
points of `P`. The normed structures on linear maps into alternating maps are cached as local
instances, since their synthesis fails at this library's default `maxSynthPendingDepth` of `1`.

## ii. Key results

* `setIntegral_interior_eq_sum_sheets_of_tendsto`: polyhedral Stokes for approximable forms.
* `setIntegral_interior_smul_add_eq_sum_sheets_of_tendsto`: one piece of a partition of unity, in
  the interior of `P` or on the half-space of a sheet.
* `extDeriv_fun_smul_eq`: Leibniz, `d (χ • σ) = χ • dσ + dχ ∧ σ`.
* `tendsto_integral_indicator_setOf_eventuallyEq_of_tendsto`: sheet integrals pass to bounded
  limits.
* `exists_ball_cells_of_eventuallyEq_polyhedron`, `exists_convex_subset_of_mem_closure_interior`,
  `uniqueDiffOn_inter_closure_interior`: the cells of a polyhedral germ; the part of `P` adherent
  to its interior has unique derivatives.
* `hausdorffMeasure_image_inter_eq_zero_of_contDiffOn`: a map `C¹` on a locally polyhedral set
  carries `H^d`-null sets to `H^d`-null sets.
* `exists_tendsto_pullback_of_convex`: the approximants of a pull-back `h^* σ` with `h` only `C¹`,
  along the approximations of `ContDiffOn.exists_contDiff_approx_of_convex`.
* `nhdsWithin_image_eq_map_of_continuousWithinAt_invFunOn`,
  `mem_interior_image_of_hasFDerivWithinAt`, `exists_map_nhdsWithin_image_eq_halfSpace`,
  `pos_of_eventually_notMem_image`: the germ of the image of `P` under a map `C¹` on it with
  invertible derivative, where the inverse is continuous; interior points go to interior points,
  and at a flat point a local inverse straightens the image onto the half-space.

## iii. Table of contents

- A. Stokes for polyhedra and approximable forms

## iv. References

* `Mathlib.Analysis.Convex.Measure`
* `Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff`
-/

/-!
## A. Stokes for polyhedra and approximable forms
-/

@[expose] public section

open Set Filter Module MeasureTheory Function Metric
open scoped Topology NNReal ENNReal
open Topology
open scoped ContDiff

noncomputable section

/-!
The native normed structures on the linear maps into alternating maps, cached under stable
names: `ContinuousLinearMap.smulRightL` is stated for a normable target, and reading its value in
the operator norm at this nested operator space fails at this library's default
`maxSynthPendingDepth` of `1`. Each is `inferInstance`.
-/

/-- The operator norm on linear maps into alternating maps, cached. -/
local instance instNormedAddCommGroupCLMAlt {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (k : ℕ) :
    NormedAddCommGroup (E →L[ℝ] E [⋀^Fin k]→L[ℝ] W) := inferInstance

/-- The normed-space structure on linear maps into alternating maps, cached. -/
local instance instNormedSpaceCLMAlt {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (k : ℕ) :
    NormedSpace ℝ (E →L[ℝ] E [⋀^Fin k]→L[ℝ] W) := inferInstance

section Approx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Leibniz for `d` of a scalar multiple: `d (χ • σ) = χ • dσ + dχ ∧ σ`. -/
lemma extDeriv_fun_smul_eq {n : ℕ} {χ : E → ℝ} {σ : E → E [⋀^Fin n]→L[ℝ] W} {x : E}
    (hχ : DifferentiableAt ℝ χ x) (hσ : DifferentiableAt ℝ σ x) :
    extDeriv (fun y ↦ χ y • σ y) x = χ x • extDeriv σ x +
      ContinuousAlternatingMap.alternatizeUncurryFin ((fderiv ℝ χ x).smulRight (σ x)) := by
  rw [extDeriv, extDeriv, fderiv_fun_smul hχ hσ,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_add, map_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The sheet integrals pass to the limit: maps `F m`, continuous on a set `Q` containing the
flat points, uniformly bounded there, vanishing off a common compact `T`, and converging at almost
every flat parameter, have converging sheet integrals. -/
lemma tendsto_integral_indicator_setOf_eventuallyEq_of_tendsto (μ₁ : Measure E₁)
    [IsFiniteMeasureOnCompacts μ₁] {n : ℕ} {P Q T : Set E} {F : ℕ → E → E [⋀^Fin n]→L[ℝ] W}
    {G : E → E [⋀^Fin n]→L[ℝ] W} (hF : ∀ m, ContinuousOn (F m) Q) (hT : IsCompact T)
    (hFT : ∀ m, ∀ x ∉ T, F m x = 0) {C : ℝ} (hFC : ∀ m, ∀ x ∈ Q, ‖F m x‖ ≤ C)
    {ℓ : E →L[ℝ] ℝ} {c : ℝ} {L : E₁ →L[ℝ] E} (hL : Injective L) {p : E}
    (hQ : ∀ w, P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c} → p + L w ∈ Q)
    (hFG : ∀ᵐ w ∂μ₁, P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c} →
      Tendsto (fun m ↦ F m (p + L w)) atTop (𝓝 (G (p + L w))))
    (u : Fin n → E) (κ : ℝ) :
    Tendsto (fun m ↦ ∫ w, {w | P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c}}.indicator
      (fun w ↦ κ • F m (p + L w) u) w ∂μ₁) atTop
      (𝓝 (∫ w, {w | P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c}}.indicator
        (fun w ↦ κ • G (p + L w) u) w ∂μ₁)) := by
  have he : Continuous fun w : E₁ ↦ p + L w := by fun_prop
  set S := {w | P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c}}
  have hSo : IsOpen S := (isOpen_setOf_eventuallyEq_nhds P {y | ℓ y ≤ c}).preimage he
  have hcl : IsClosedEmbedding fun w : E₁ ↦ p + L w :=
    (Homeomorph.addLeft p).isClosedEmbedding.comp
      (LinearMap.isClosedEmbedding_of_injective (f := (L : E₁ →ₗ[ℝ] E))
        (LinearMap.ker_eq_bot.2 hL))
  have hTc : IsCompact ((fun w ↦ p + L w) ⁻¹' T) := hcl.isCompact_preimage hT
  refine tendsto_integral_of_dominated_convergence
    (((fun w ↦ p + L w) ⁻¹' T).indicator fun _ ↦ |κ| * max C 0 * ∏ i, ‖u i‖) (fun m ↦ ?_)
    ((integrable_indicator_iff hTc.isClosed.measurableSet).2
      (integrableOn_const hTc.measure_lt_top.ne)) (fun m ↦ Eventually.of_forall fun w ↦ ?_) ?_
  · refine (aestronglyMeasurable_indicator_iff hSo.measurableSet).2 ?_
    exact ((continuous_const.smul (ContinuousAlternatingMap.apply ℝ E W u).continuous)
      |>.comp_continuousOn ((hF m).comp he.continuousOn fun w hw ↦ hQ w hw)).aestronglyMeasurable
      hSo.measurableSet
  · by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      by_cases hwT : p + L w ∈ T
      · rw [indicator_of_mem ((mem_preimage (f := fun w ↦ p + L w)).2 hwT), norm_smul,
          Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (((F m (p + L w)).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right ((hFC m _ (hQ w hw)).trans (le_max_left _ _))
            (by positivity))) (abs_nonneg κ)
      · rw [hFT m _ hwT]
        simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) _
    · rw [indicator_of_notMem hw, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ by positivity) _
  · filter_upwards [hFG] with w hw
    by_cases hwS : w ∈ S
    · rw [indicator_of_mem hwS]
      simp only [indicator_of_mem hwS]
      exact (((ContinuousAlternatingMap.apply ℝ E W u).continuous.tendsto _).comp
        (hw hwS)).const_smul κ
    · simp only [indicator_of_notMem hwS]
      exact tendsto_const_nhds

omit [NormedSpace ℝ W] in
/-- A map continuous on an open `s`, bounded there and vanishing on `s` off a compact `T`, is
integrable on `s`. -/
lemma MeasureTheory.IntegrableOn.of_continuousOn_of_bound {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {s T : Set E} {f : E → W}
    (hs : IsOpen s) (hf : ContinuousOn f s) (hT : IsCompact T) (hfT : ∀ x ∈ s, x ∉ T → f x = 0)
    {B : ℝ} (hB : ∀ x ∈ s, ‖f x‖ ≤ B) : IntegrableOn f s μ := by
  have hm : MeasurableSet (s ∩ T) := hs.measurableSet.inter hT.isClosed.measurableSet
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := s ∩ T) ?_ hs.measurableSet
    fun x hx ↦ hfT x hx.1 fun h ↦ hx.2 ⟨hx.1, h⟩
  exact MeasureTheory.IntegrableOn.of_bound_of_measure_ne_top
    ((measure_mono inter_subset_right).trans_lt hT.measure_lt_top).ne
    ((hf.mono inter_subset_left).aestronglyMeasurable hm) (fun x hx ↦ hB x hx.1) hm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The sheet integrand is integrable for a map continuous and bounded on a set `Q` containing
the flat points and vanishing off a compact `T`. -/
lemma integrable_indicator_setOf_eventuallyEq_of_continuousOn (μ₁ : Measure E₁)
    [IsFiniteMeasureOnCompacts μ₁] {n : ℕ} {P Q T : Set E} {F : E → E [⋀^Fin n]→L[ℝ] W}
    (hF : ContinuousOn F Q) (hT : IsCompact T) (hFT : ∀ x ∉ T, F x = 0) {C : ℝ}
    (hFC : ∀ x ∈ Q, ‖F x‖ ≤ C) {ℓ : E →L[ℝ] ℝ} {c : ℝ} {L : E₁ →L[ℝ] E} (hL : Injective L)
    {p : E} (hQ : ∀ w, P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c} → p + L w ∈ Q) (u : Fin n → E)
    (κ : ℝ) :
    Integrable ({w | P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c}}.indicator fun w ↦ κ • F (p + L w) u) μ₁ := by
  have he : Continuous fun w : E₁ ↦ p + L w := by fun_prop
  set S := {w | P =ᶠ[𝓝 (p + L w)] {y | ℓ y ≤ c}}
  have hSo : IsOpen S := (isOpen_setOf_eventuallyEq_nhds P {y | ℓ y ≤ c}).preimage he
  have hcl : IsClosedEmbedding fun w : E₁ ↦ p + L w :=
    (Homeomorph.addLeft p).isClosedEmbedding.comp
      (LinearMap.isClosedEmbedding_of_injective (f := (L : E₁ →ₗ[ℝ] E))
        (LinearMap.ker_eq_bot.2 hL))
  have hTc : IsCompact ((fun w ↦ p + L w) ⁻¹' T) := hcl.isCompact_preimage hT
  refine Integrable.mono' ((integrable_indicator_iff hTc.isClosed.measurableSet).2
    (integrableOn_const (C := |κ| * max C 0 * ∏ i, ‖u i‖) hTc.measure_lt_top.ne))
    ((aestronglyMeasurable_indicator_iff hSo.measurableSet).2 ?_)
    (Eventually.of_forall fun w ↦ ?_)
  · exact ((continuous_const.smul (ContinuousAlternatingMap.apply ℝ E W u).continuous)
      |>.comp_continuousOn (hF.comp he.continuousOn fun w hw ↦ hQ w hw)).aestronglyMeasurable
      hSo.measurableSet
  · by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      by_cases hwT : p + L w ∈ T
      · rw [indicator_of_mem ((mem_preimage (f := fun w ↦ p + L w)).2 hwT), norm_smul,
          Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (((F (p + L w)).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right ((hFC _ (hQ w hw)).trans (le_max_left _ _))
            (by positivity))) (abs_nonneg κ)
      · rw [hFT _ hwT]
        simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) _
    · rw [indicator_of_notMem hw, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ by positivity) _

variable {k : ℕ} [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₁ = k)]
  {N : ℕ} {ℓ : Fin N → E →L[ℝ] ℝ} {c : Fin N → ℝ} {nv : Fin N → E} {L : Fin N → E₁ →L[ℝ] E}
  {p : Fin N → E}

/-- **Stokes for one approximable piece**: if `θ m`, `C¹` on `P ∩ U`, tend to `τ` on `P ∩ U` with
`dθ m → ρ` on `interior P ∩ U`, boundedly, and `U` lies in the interior of `P` or cuts `P` as the
half-space of a sheet, then for `φ` `C¹` and supported in `U` the interior integral of
`φ • ρ + dφ ∧ τ` is the sum over the sheets of the boundary integrals of `φ • τ`. -/
lemma setIntegral_interior_smul_add_eq_sum_sheets_of_tendsto
    (o : Orientation ℝ E (Fin (k + 1))) {P U : Set E} (hU : IsOpen U)
    {τ : E → E [⋀^Fin k]→L[ℝ] W} {ρ : E → E [⋀^Fin (k + 1)]→L[ℝ] W} {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U)
    {θ : ℕ → E → E [⋀^Fin k]→L[ℝ] W} (hθ : ∀ m, ContDiffOn ℝ 1 (θ m) (P ∩ U))
    (hθτ : ∀ x ∈ P ∩ U, Tendsto (fun m ↦ θ m x) atTop (𝓝 (τ x)))
    (hθρ : ∀ x ∈ interior P ∩ U, Tendsto (fun m ↦ extDeriv (θ m) x) atTop (𝓝 (ρ x)))
    {C : ℝ} (hC : ∀ m, ∀ x ∈ P ∩ U, ‖θ m x‖ ≤ C ∧ (x ∈ interior P → ‖extDeriv (θ m) x‖ ≤ C))
    (hn : ∀ j, ℓ j (nv j) = 1) (hL : ∀ j, Injective (L j)) (hℓL : ∀ j w, ℓ j (L j w) = 0)
    (hp : ∀ j, ℓ j (p j) = c j) (hd : ∀ j j', {y | ℓ j y ≤ c j} = {y | ℓ j' y ≤ c j'} → j = j')
    (hPU : U ⊆ interior P ∨ ∃ j, P ∩ U = {x | ℓ j x ≤ c j} ∩ U) :
    ∫ x in interior P, o.frameSign (finBasisOfFinrankEq ℝ E Fact.out) •
        (φ x • ρ x + ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ φ x).smulRight (τ x))) (finBasisOfFinrankEq ℝ E Fact.out)
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar =
      ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) •
          (φ (p j + L j w) • τ (p j + L j w)) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) w
        ∂(finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar := by
  set bE := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)
  set b₁ := finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)
  have hpL : ∀ j w, ℓ j (p j + L j w) = c j := fun j w ↦ by rw [map_add, hp, hℓL, add_zero]
  set Θ : ℕ → E → E [⋀^Fin k]→L[ℝ] W := fun m x ↦ φ x • θ m x with hΘdef
  have h0 : ∀ x ∉ tsupport φ, φ =ᶠ[𝓝 x] 0 := fun x hx ↦ notMem_tsupport_iff_eventuallyEq.1 hx
  have hΘ : ∀ m, ContDiffOn ℝ 1 (Θ m) P := fun m x hx ↦ by
    by_cases hxU : x ∈ U
    · exact (contDiffWithinAt_inter (hU.mem_nhds hxU)).1
        (hφ.contDiffWithinAt.smul (hθ m x ⟨hx, hxU⟩))
    · exact (contDiffAt_const.congr_of_eventuallyEq ((h0 x fun h ↦ hxU (hφU h)).mono
        fun y hy ↦ by simp only [hΘdef, hy, Pi.zero_apply, zero_smul] :
          Θ m =ᶠ[𝓝 x] fun _ ↦ 0)).contDiffWithinAt
  have hΘc : ∀ m, HasCompactSupport (Θ m) := fun m ↦ hφc.smul_right
  have hΘU : ∀ m, tsupport (Θ m) ⊆ tsupport φ := fun m ↦ tsupport_smul_subset_left _ _
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨Mφ', hMφ'⟩ := (hφ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hφc.fderiv (𝕜 := ℝ))
  set C' := max C 0
  have hθC : ∀ m, ∀ x ∈ P ∩ U, ‖θ m x‖ ≤ C' := fun m x hx ↦ (hC m x hx).1.trans (le_max_left _ _)
  have hθC' : ∀ m, ∀ x ∈ interior P ∩ U, ‖extDeriv (θ m) x‖ ≤ C' := fun m x hx ↦
    ((hC m x ⟨interior_subset hx.1, hx.2⟩).2 hx.1).trans (le_max_left _ _)
  have hdiff : ∀ m, ∀ x ∈ interior P ∩ U, DifferentiableAt ℝ (θ m) x := fun m x hx ↦
    ((hθ m).contDiffAt (mem_of_superset ((isOpen_interior.inter hU).mem_nhds hx)
      (inter_subset_inter_left _ interior_subset))).differentiableAt one_ne_zero
  have hform : ∀ m, ∀ x ∈ interior P ∩ U, extDeriv (Θ m) x = φ x • extDeriv (θ m) x +
      ContinuousAlternatingMap.alternatizeUncurryFin ((fderiv ℝ φ x).smulRight (θ m x)) :=
    fun m x hx ↦ extDeriv_fun_smul_eq ((hφ.differentiable one_ne_zero) x) (hdiff m x hx)
  have hout : ∀ m, ∀ x ∉ tsupport φ, extDeriv (Θ m) x = 0 := fun m x hx ↦
    ContinuousAlternatingMap.ext fun v ↦ extDeriv_apply_eq_zero_of_notMem_tsupport
      (fun h ↦ hx (hΘU m h)) v
  have hout' : ∀ x ∉ tsupport φ, φ x • ρ x + ContinuousAlternatingMap.alternatizeUncurryFin
      ((fderiv ℝ φ x).smulRight (τ x)) = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport hx, (h0 x hx).fderiv_eq, fderiv_zero]
    simp only [zero_smul, Pi.zero_apply, ContinuousLinearMap.zero_smulRight, zero_add]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E W)
  have heq : ∀ m, ∫ x in interior P, o.frameSign bE • extDeriv (Θ m) x bE ∂bE.addHaar =
      ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ b₁)) •
          Θ m (p j + L j w) (⇑(L j) ∘ b₁)) w ∂b₁.addHaar := fun m ↦ by
    rcases hPU with h | ⟨j₀, hj₀⟩
    · obtain ⟨h1, h2⟩ := sheets_integral_eq_zero_of_tsupport_subset_interior (E₁ := E₁) o (hΘ m)
        (hΘc m) (((hΘU m).trans hφU).trans h) hn hpL
      rw [h1, h2]
    · exact setIntegral_interior_extDeriv_eq_sum_sheets_of_inter_eq o hU (hΘ m) (hΘc m)
        ((hΘU m).trans hφU) hn hL hℓL hp hd j₀ hj₀
  have hB : ∀ m, ∀ x ∈ interior P, ‖o.frameSign bE • extDeriv (Θ m) x bE‖ ≤
      (tsupport φ).indicator (fun _ ↦ |o.frameSign bE| *
        ((Mφ * C' + (k + 1) * (Mφ' * C')) * ∏ i, ‖bE i‖)) x := fun m x hx ↦ by
    by_cases hxs : x ∈ tsupport φ
    · rw [indicator_of_mem hxs, norm_smul, Real.norm_eq_abs, hform m x ⟨hx, hφU hxs⟩]
      refine mul_le_mul_of_nonneg_left (((ContinuousAlternatingMap.le_opNorm _ _)).trans
        (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          (by positivity))) (abs_nonneg _)
      · rw [norm_smul]
        exact mul_le_mul (hMφ x) (hθC' m x ⟨hx, hφU hxs⟩) (norm_nonneg _)
          ((norm_nonneg _).trans (hMφ x))
      · refine (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _).trans ?_
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hMφ' x)
          (hθC m x ⟨interior_subset hx, hφU hxs⟩) (norm_nonneg _)
          ((norm_nonneg _).trans (hMφ' x))) (by positivity)
    · rw [hout m x hxs, indicator_of_notMem hxs]
      simp
  have hlimL : Tendsto (fun m ↦ ∫ x in interior P, o.frameSign bE • extDeriv (Θ m) x bE
      ∂bE.addHaar) atTop (𝓝 (∫ x in interior P, o.frameSign bE •
        (φ x • ρ x + ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ φ x).smulRight (τ x))) bE ∂bE.addHaar)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun m ↦ ?_)
      ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).2
        (integrableOn_const hφc.isCompact.measure_lt_top.ne)).integrableOn
      (fun m ↦ (ae_restrict_mem isOpen_interior.measurableSet).mono fun x hx ↦ hB m x hx) ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ isOpen_interior.measurableSet)
      refine continuous_const.smul (ContinuousAlternatingMap.apply ℝ E W bE).continuous
        |>.comp_continuousOn ?_
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E W).continuous.comp_continuousOn
        (((hΘ m).mono interior_subset).continuousOn_fderiv_of_isOpen isOpen_interior le_rfl)
    · filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
      by_cases hxs : x ∈ tsupport φ
      · simp only [hform _ x ⟨hx, hφU hxs⟩]
        refine ((((ContinuousAlternatingMap.apply ℝ E W bE).continuous.tendsto _).comp
          (((hθρ x ⟨hx, hφU hxs⟩).const_smul (φ x)).add ?_))).const_smul _
        exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E W).continuous.tendsto _).comp
          (((ContinuousLinearMap.smulRightL ℝ E (E [⋀^Fin k]→L[ℝ] W)
            (fderiv ℝ φ x)).continuous.tendsto _).comp (hθτ x ⟨interior_subset hx, hφU hxs⟩))
      · simp only [hout _ x hxs, hout' x hxs]
        exact tendsto_const_nhds
  have hlimB := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦
    tendsto_integral_indicator_setOf_eventuallyEq_of_tendsto b₁.addHaar (F := Θ)
      (G := fun x ↦ φ x • τ x) (Q := P) (fun m ↦ (hΘ m).continuousOn) hφc.isCompact
      (fun m x hx ↦ by simp only [hΘdef, image_eq_zero_of_notMem_tsupport hx, zero_smul])
      (C := (max Mφ 0) * C') (fun m x hx ↦ by
        by_cases hxU : x ∈ U
        · rw [hΘdef, norm_smul]
          exact mul_le_mul ((hMφ x).trans (le_max_left _ _)) (hθC m x ⟨hx, hxU⟩) (norm_nonneg _)
            (le_max_right _ _)
        · rw [hΘdef]
          simp only [image_eq_zero_of_notMem_tsupport fun h ↦ hxU (hφU h), zero_smul, norm_zero]
          positivity)
      (hL j) (fun w hw ↦ (hw.mem_iff.self_of_nhds).2 (hpL j w).le)
      (Eventually.of_forall fun w hw ↦ by
        by_cases hxU : p j + L j w ∈ U
        · exact (hθτ _ ⟨(hw.mem_iff.self_of_nhds).2 (hpL j w).le, hxU⟩).const_smul _
        · simp only [hΘdef, image_eq_zero_of_notMem_tsupport fun h ↦ hxU (hφU h), zero_smul]
          exact tendsto_const_nhds)
      (⇑(L j) ∘ b₁) (o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ b₁)))
  exact tendsto_nhds_unique (hlimL.congr heq) hlimB

/-- **Polyhedral Stokes for approximable forms**: `τ` and `ρ`, continuous on the points of `P`
adherent to its interior and vanishing off the interior of the compact `K`, satisfy
`∫_{int P} ρ = ∑ sheets ∫ τ` when near each point of `K` off the skeleton `Z` where `P` is convex
with interior, `τ` is the bounded limit of `C¹` forms whose `d` tend boundedly to `ρ` on the
interior. -/
lemma setIntegral_interior_eq_sum_sheets_of_tendsto (o : Orientation ℝ E (Fin (k + 1)))
    {P K Z : Set E} (hK : IsCompact K) (hPK : IsClosed (P ∩ K))
    {τ : E → E [⋀^Fin k]→L[ℝ] W} {ρ : E → E [⋀^Fin (k + 1)]→L[ℝ] W}
    (hτK : ∀ x ∉ interior K, τ x = 0) (hρK : ∀ x ∉ interior K, ρ x = 0)
    (hτ : ContinuousOn τ (P ∩ closure (interior P)))
    (hρ : ContinuousOn ρ (P ∩ closure (interior P)))
    (hn : ∀ j, ℓ j (nv j) = 1) (hL : ∀ j, Injective (L j)) (hℓL : ∀ j w, ℓ j (L j w) = 0)
    (hp : ∀ j, ℓ j (p j) = c j) (hd : ∀ j j', {y | ℓ j y ≤ c j} = {y | ℓ j' y ≤ c j'} → j = j')
    (hZc : IsCompact Z) (hZH : Measure.hausdorffMeasure (k : ℝ) Z = 0)
    (hZμ : (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar Z = 0)
    (hZ₁ : ∀ j, (finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar
      {w | p j + L j w ∈ Z} = 0)
    (hcl : ∀ y ∈ K \ Z, ∃ U, IsOpen U ∧ y ∈ U ∧ (U ⊆ interior P ∨ U ∩ interior P = ∅ ∨
      ∃ j, P ∩ U = {x | ℓ j x ≤ c j} ∩ U))
    (happ : ∀ y ∈ (P ∩ K) \ Z, ∀ U, IsOpen U → y ∈ U → Convex ℝ (P ∩ U) →
      (interior (P ∩ U)).Nonempty → ∃ V, IsOpen V ∧ y ∈ V ∧
        ∃ θ : ℕ → E → E [⋀^Fin k]→L[ℝ] W, (∀ m, ContDiffOn ℝ 1 (θ m) (P ∩ V)) ∧
          (∀ x ∈ P ∩ V, Tendsto (fun m ↦ θ m x) atTop (𝓝 (τ x))) ∧
          (∀ x ∈ interior P ∩ V, Tendsto (fun m ↦ extDeriv (θ m) x) atTop (𝓝 (ρ x))) ∧
          ∃ C, ∀ m, ∀ x ∈ P ∩ V, ‖θ m x‖ ≤ C ∧ (x ∈ interior P → ‖extDeriv (θ m) x‖ ≤ C)) :
    ∫ x in interior P, o.frameSign (finBasisOfFinrankEq ℝ E Fact.out) •
        ρ x (finBasisOfFinrankEq ℝ E Fact.out)
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar =
      ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) •
          τ (p j + L j w) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) w
        ∂(finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar := by
  set bE := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)
  set b₁ := finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)
  set μ := bE.addHaar
  have hpL : ∀ j w, ℓ j (p j + L j w) = c j := fun j w ↦ by rw [map_add, hp, hℓL, add_zero]
  set P'' := P ∩ closure (interior P)
  have hPc : IsCompact (P'' ∩ K) := hK.of_isClosed_subset (by
    simpa only [P'', inter_right_comm] using hPK.inter isClosed_closure) inter_subset_right
  have hτK' : ∀ x ∉ K, τ x = 0 := fun x hx ↦ hτK x fun h ↦ hx (interior_subset h)
  have hρK' : ∀ x ∉ K, ρ x = 0 := fun x hx ↦ hρK x fun h ↦ hx (interior_subset h)
  have htsτ : tsupport τ ⊆ K :=
    closure_minimal (fun x hx ↦ not_not.1 fun h ↦ hx (hτK' x h)) hK.isClosed
  have htsρ : tsupport ρ ⊆ K :=
    closure_minimal (fun x hx ↦ not_not.1 fun h ↦ hx (hρK' x h)) hK.isClosed
  have hcτ : IsCompact (P'' ∩ tsupport τ) := by
    rw [← inter_eq_right.2 htsτ, ← inter_assoc]
    exact hPc.inter_right (isClosed_tsupport τ)
  have hcρ : IsCompact (P'' ∩ tsupport ρ) := by
    rw [← inter_eq_right.2 htsρ, ← inter_assoc]
    exact hPc.inter_right (isClosed_tsupport ρ)
  obtain ⟨Sτ, hSτ⟩ := hτ.exists_bound_of_isCompact_inter_tsupport hcτ
  obtain ⟨Sρ, hSρ⟩ := hρ.exists_bound_of_isCompact_inter_tsupport hcρ
  have hintP : interior P ⊆ P'' := fun x hx ↦ ⟨interior_subset hx, subset_closure hx⟩
  have hflat : ∀ j w, P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j} → p j + L j w ∈ P'' :=
    fun j w hw ↦ by
      obtain ⟨h1, -, h3⟩ := mem_and_notMem_interior_of_eventuallyEq_setOf_le
        (fun h0 ↦ by simpa [h0] using hn j) (hpL j w) hw
      exact ⟨h1, mem_closure_iff_nhds.2 fun U hU ↦ (h3 U hU)⟩
  -- the good neighbourhoods of the points of `K` off the skeleton
  have hpiece : ∀ y ∈ K \ Z, ∀ r > 0, y ∈ P → Convex ℝ (P ∩ ball y r) →
      (interior (P ∩ ball y r)).Nonempty → (∀ V, ball y r ∩ V ⊆ interior P ∨
        ∃ j, P ∩ (ball y r ∩ V) = {x | ℓ j x ≤ c j} ∩ (ball y r ∩ V)) →
      ∃ U, IsOpen U ∧ y ∈ U ∧ (U ∩ interior P = ∅ ∨
        ((U ⊆ interior P ∨ ∃ j, P ∩ U = {x | ℓ j x ≤ c j} ∩ U) ∧
        ∃ θ : ℕ → E → E [⋀^Fin k]→L[ℝ] W, (∀ m, ContDiffOn ℝ 1 (θ m) (P ∩ U)) ∧
          (∀ x ∈ P ∩ U, Tendsto (fun m ↦ θ m x) atTop (𝓝 (τ x))) ∧
          (∀ x ∈ interior P ∩ U, Tendsto (fun m ↦ extDeriv (θ m) x) atTop (𝓝 (ρ x))) ∧
          ∃ C, ∀ m, ∀ x ∈ P ∩ U, ‖θ m x‖ ≤ C ∧
            (x ∈ interior P → ‖extDeriv (θ m) x‖ ≤ C))) := by
    intro y hy r hr hyP hc hi htype
    obtain ⟨V, hV, hyV, θ, h1, h2, h3, C, h4⟩ :=
      happ y ⟨⟨hyP, hy.1⟩, hy.2⟩ _ isOpen_ball (mem_ball_self hr) hc hi
    exact ⟨ball y r ∩ V, isOpen_ball.inter hV, ⟨mem_ball_self hr, hyV⟩, Or.inr ⟨htype V, θ,
      fun m ↦ (h1 m).mono (inter_subset_inter_right P inter_subset_right),
      fun x hx ↦ h2 x (inter_subset_inter_right P inter_subset_right hx),
      fun x hx ↦ h3 x (inter_subset_inter_right _ inter_subset_right hx), C,
      fun m x hx ↦ h4 m x (inter_subset_inter_right P inter_subset_right hx)⟩⟩
  have hhalf : ∀ {y : E} {r : ℝ} {U₀ : Set E} (j : Fin N), ball y r ⊆ U₀ →
      P ∩ U₀ = {x | ℓ j x ≤ c j} ∩ U₀ → P ∩ ball y r = {x | ℓ j x ≤ c j} ∩ ball y r :=
    fun j hrU hj ↦ by rw [← inter_eq_right.2 hrU, ← inter_assoc, hj, inter_assoc]
  have hgood : ∀ y ∈ K \ Z, ∃ U, IsOpen U ∧ y ∈ U ∧ (U ∩ interior P = ∅ ∨
      ((U ⊆ interior P ∨ ∃ j, P ∩ U = {x | ℓ j x ≤ c j} ∩ U) ∧
        ∃ θ : ℕ → E → E [⋀^Fin k]→L[ℝ] W, (∀ m, ContDiffOn ℝ 1 (θ m) (P ∩ U)) ∧
          (∀ x ∈ P ∩ U, Tendsto (fun m ↦ θ m x) atTop (𝓝 (τ x))) ∧
          (∀ x ∈ interior P ∩ U, Tendsto (fun m ↦ extDeriv (θ m) x) atTop (𝓝 (ρ x))) ∧
          ∃ C, ∀ m, ∀ x ∈ P ∩ U, ‖θ m x‖ ≤ C ∧ (x ∈ interior P → ‖extDeriv (θ m) x‖ ≤ C))) := by
    intro y hy
    obtain ⟨U₀, hU₀, hyU₀, htri⟩ := hcl y hy
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU₀ y hyU₀
    rcases htri with h | h | ⟨j, hj⟩
    · exact hpiece y hy r hr (interior_subset (h (hrU (mem_ball_self hr))))
        (by rw [inter_eq_right.2 ((hrU.trans h).trans interior_subset)]; exact convex_ball y r)
        ⟨y, by
          rw [inter_eq_right.2 ((hrU.trans h).trans interior_subset), isOpen_ball.interior_eq]
          exact mem_ball_self hr⟩
        fun V ↦ Or.inl (inter_subset_left.trans (hrU.trans h))
    · exact ⟨U₀, hU₀, hyU₀, Or.inl h⟩
    · by_cases hyP : y ∈ P
      · by_cases hi : (interior (P ∩ ball y r)).Nonempty
        · exact hpiece y hy r hr hyP (by
            rw [hhalf j hrU hj]
            exact (convex_halfSpace_le (ℓ j : E →ₗ[ℝ] ℝ).isLinear (c j)).inter (convex_ball y r))
            hi fun V ↦ Or.inr ⟨j, by rw [← inter_assoc, hhalf j hrU hj, inter_assoc]⟩
        · refine ⟨ball y r, isOpen_ball, mem_ball_self hr, Or.inl ?_⟩
          rw [inter_comm, ← isOpen_ball.interior_eq, ← interior_inter]
          exact not_nonempty_iff_eq_empty.1 hi
      · refine ⟨ball y r ∩ {x | c j < ℓ j x}, isOpen_ball.inter
          (isOpen_lt continuous_const (ℓ j).continuous), ⟨mem_ball_self hr, (not_le.1 fun hle ↦
            hyP ((hhalf j hrU hj).symm ▸ ⟨hle, mem_ball_self hr⟩ : y ∈ P ∩ ball y r).1 :
              c j < ℓ j y)⟩, Or.inl
          (eq_empty_of_forall_notMem fun x hx ↦ ?_)⟩
        exact (not_le.2 hx.1.2 : ¬ ℓ j x ≤ c j)
          (hhalf j hrU hj ▸ ⟨interior_subset hx.2, hx.1.1⟩ : x ∈ {x | ℓ j x ≤ c j} ∩ ball y r).1
  choose! U hUo hyU hUt using hgood
  classical
  set U' : E → Set E := fun y ↦ if y ∈ K \ Z then U y else ∅ with hU'def
  have hU'o : ∀ y, IsOpen (U' y) := fun y ↦ by
    by_cases hy : y ∈ K \ Z
    · simp only [hU'def, ite_eq_left hy]
      exact hUo y hy
    · simp only [hU'def, ite_eq_right hy]
      exact isOpen_empty
  set Λ : E → (E →L[ℝ] ℝ) →L[ℝ] E [⋀^Fin (k + 1)]→L[ℝ] W := fun x ↦
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E W).comp
      ((ContinuousLinearMap.smulRightL ℝ E (E [⋀^Fin k]→L[ℝ] W)).flip (τ x)) with hΛ
  have hΛapp : ∀ x D, Λ x D = ContinuousAlternatingMap.alternatizeUncurryFin (D.smulRight (τ x)) :=
    fun x D ↦ rfl
  -- a piece supported off the interior contributes nothing
  have hoff : ∀ (φ : E → ℝ) (x : E), x ∉ tsupport φ →
      o.frameSign bE • (φ x • ρ x + Λ x (fderiv ℝ φ x)) bE = 0 := fun φ x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport hx, (notMem_tsupport_iff_eventuallyEq.1 hx).fderiv_eq,
      fderiv_zero, Pi.zero_apply, map_zero, zero_smul, zero_add,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero]
  have hzero : ∀ φ : E → ℝ, ∀ V : Set E, IsOpen V → V ∩ interior P = ∅ → tsupport φ ⊆ V →
      ∫ x in interior P, o.frameSign bE • (φ x • ρ x + Λ x (fderiv ℝ φ x)) bE ∂μ =
        ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
          (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ b₁)) •
            (φ (p j + L j w) • τ (p j + L j w)) (⇑(L j) ∘ b₁)) w ∂b₁.addHaar := by
    intro φ V hV hVP hφV
    rw [(sheets_integral_eq_zero_of_inter_interior_eq_empty (E₁ := E₁) o hV hVP
      (τ := fun x ↦ φ x • τ x) ((tsupport_smul_subset_left _ _).trans hφV) hn hpL).2]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      hoff φ x fun h ↦ (hVP ▸ ⟨hφV h, hx⟩ : x ∈ (∅ : Set E))
  -- the cutoffs at the skeleton
  have hZ0 : Measure.hausdorffMeasure ((finrank ℝ E : ℝ) - 1) Z = 0 := by
    rwa [(Fact.out : finrank ℝ E = k + 1), Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hcut : ∀ m : ℕ, ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝ˢ Z, χ x = 0) ∧ (∀ x ∉ thickening (1 / ((m : ℝ) + 1)) Z, χ x = 1) ∧
      HasCompactSupport (fderiv ℝ χ) ∧ ∫ x, ‖fderiv ℝ χ x‖ ∂μ < 1 / ((m : ℝ) + 1) :=
    fun m ↦ MeasureTheory.exists_contDiff_cutoff_of_hausdorffMeasure_eq_zero μ hZc hZ0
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
  have hdz : Tendsto (fun m ↦ ∫ x, ‖fderiv ℝ (χ m) x‖ ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ integral_nonneg fun x ↦ norm_nonneg _) (fun m ↦ (hχd m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  set Sτ' := max Sτ 0
  set Sρ' := max Sρ 0
  have hτb : ∀ x ∈ interior P, ‖τ x‖ ≤ Sτ' := fun x hx ↦ (hSτ x (hintP hx)).trans (le_max_left _ _)
  have hρb : ∀ x ∈ interior P, ‖ρ x‖ ≤ Sρ' := fun x hx ↦ (hSρ x (hintP hx)).trans (le_max_left _ _)
  have hτc : ContinuousOn τ (interior P) := hτ.mono hintP
  have hρc : ContinuousOn ρ (interior P) := hρ.mono hintP
  -- the region integrand of a `C¹` scalar times the pair is integrable
  have hintL : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      IntegrableOn (fun x ↦ o.frameSign bE • (φ x • ρ x + Λ x (fderiv ℝ φ x)) bE)
        (interior P) μ := fun φ hφ hφc ↦ by
    obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    obtain ⟨Mφ', hMφ'⟩ := (hφ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (hφc.fderiv (𝕜 := ℝ))
    refine IntegrableOn.of_continuousOn_of_bound isOpen_interior ?_ hφc.isCompact
      (fun x _ hx ↦ ?_) (B := |o.frameSign bE| * ((Mφ * Sρ' + (k + 1) * (Mφ' * Sτ')) *
        ∏ i, ‖bE i‖)) fun x hx ↦ ?_
    · refine continuous_const.smul (ContinuousAlternatingMap.apply ℝ E W bE).continuous
        |>.comp_continuousOn ((hφ.continuous.continuousOn.smul hρc).add ?_)
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E W).continuous.comp_continuousOn
        (((ContinuousLinearMap.smulRightL ℝ E (E [⋀^Fin k]→L[ℝ] W)).continuous.comp_continuousOn
          (hφ.continuous_fderiv one_ne_zero).continuousOn).clm_apply hτc)
    · exact hoff φ x hx
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left (((ContinuousAlternatingMap.le_opNorm _ _)).trans
        (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          (by positivity))) (abs_nonneg _)
      · rw [norm_smul]
        exact mul_le_mul (hMφ x) (hρb x hx) (norm_nonneg _) ((norm_nonneg _).trans (hMφ x))
      · rw [hΛapp]
        refine (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _).trans ?_
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hMφ' x) (hτb x hx) (norm_nonneg _)
          ((norm_nonneg _).trans (hMφ' x))) (by positivity)
  -- the sheet integrand of a continuous scalar times `τ` is integrable
  have hintB : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ → ∀ j,
      Integrable ({w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ b₁)) •
          (φ (p j + L j w) • τ (p j + L j w)) (⇑(L j) ∘ b₁))) b₁.addHaar := fun φ hφ hφc j ↦ by
    obtain ⟨Mφ, hMφ⟩ := hφ.bounded_above_of_compact_support hφc
    exact integrable_indicator_setOf_eventuallyEq_of_continuousOn b₁.addHaar
      (F := fun x ↦ φ x • τ x) (Q := P'') (hφ.continuousOn.smul hτ) hφc.isCompact
      (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])
      (C := Mφ * Sτ') (fun x hx ↦ by
        rw [norm_smul]
        exact mul_le_mul (hMφ x) ((hSτ x hx).trans (le_max_left _ _)) (norm_nonneg _)
          ((norm_nonneg _).trans (hMφ x)))
      (hL j) (hflat j) _ _
  -- for each cutoff, Stokes for `χ_m τ` with the weak derivative `χ_m ρ + dχ_m ∧ τ`
  choose O hOo hZO hO0 using fun m ↦ mem_nhdsSet_iff_exists.1 (hχ0 m)
  choose s ψ hψ hψ1 using fun m ↦
    (hK.diff (hOo m)).exists_finset_contDiff_sum_eq_one U' fun y hy ↦ (hU'o y).mem_nhds (by
      simp only [hU'def]
      rw [ite_eq_left (mem_sdiff_of_mem hy.1 fun hz ↦ hy.2 (hZO m hz))]
      exact hyU y (mem_sdiff_of_mem hy.1 fun hz ↦ hy.2 (hZO m hz)))
  set φ : ℕ → E → E → ℝ := fun m y x ↦ ψ m y x * χ m x with hφdef
  have hφs : ∀ m, ∀ y ∈ s m, ContDiff ℝ 1 (φ m y) := fun m y hy ↦
    ((hψ m y hy).1.of_le (m := 1) (by simp)).mul (hχ1s m)
  have hφc : ∀ m, ∀ y ∈ s m, HasCompactSupport (φ m y) := fun m y hy ↦
    (hψ m y hy).2.1.mul_right
  have hφU : ∀ m, ∀ y ∈ s m, tsupport (φ m y) ⊆ U' y := fun m y hy ↦
    tsupport_mul_subset_left.trans (hψ m y hy).2.2
  have hsum : ∀ m, ∀ x ∈ K, ∑ y ∈ s m, φ m y x = χ m x := fun m x hx ↦ by
    rw [← Finset.sum_mul]
    by_cases hxO : x ∈ O m
    · rw [(hO0 m hxO : χ m x = 0), mul_zero]
    · rw [hψ1 m x ⟨hx, hxO⟩, one_mul]
  have hsum' : ∀ m, ∀ x ∈ interior K, ∑ y ∈ s m, fderiv ℝ (φ m y) x = fderiv ℝ (χ m) x :=
    fun m x hx ↦ by
      rw [← fderiv_fun_sum fun y hy ↦ ((hφs m y hy).differentiable one_ne_zero) x]
      exact Filter.EventuallyEq.fderiv_eq (eventually_of_mem (isOpen_interior.mem_nhds hx)
        fun z hz ↦ hsum m z (interior_subset hz))
  have hJ : ∀ m, ∀ y ∈ s m, ∫ x in interior P, o.frameSign bE •
      (φ m y x • ρ x + Λ x (fderiv ℝ (φ m y) x)) bE ∂μ =
      ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ b₁)) •
          (φ m y (p j + L j w) • τ (p j + L j w)) (⇑(L j) ∘ b₁)) w ∂b₁.addHaar :=
    fun m y hy ↦ by
      by_cases hyKZ : y ∈ K \ Z
      · rcases hUt y hyKZ with h | ⟨htype, θ, h1, h2, h3, C, h4⟩
        · exact hzero (φ m y) (U y) (hUo y hyKZ) h ((ite_eq_left hyKZ : U' y = U y) ▸ hφU m y hy)
        · exact setIntegral_interior_smul_add_eq_sum_sheets_of_tendsto o (hUo y hyKZ)
            (hφs m y hy) (hφc m y hy)
              ((ite_eq_left hyKZ : U' y = U y) ▸ hφU m y hy) h1 h2 h3 h4 hn hL
            hℓL hp hd htype
      · exact hzero (φ m y) ∅ isOpen_empty (empty_inter _)
          ((ite_eq_right hyKZ : U' y = ∅) ▸ hφU m y hy)
  have hLsum : ∀ m, ∫ x in interior P, o.frameSign bE •
      (χ m x • ρ x + Λ x (fderiv ℝ (χ m) x)) bE ∂μ = ∑ y ∈ s m, ∫ x in interior P,
        o.frameSign bE • (φ m y x • ρ x + Λ x (fderiv ℝ (φ m y) x)) bE ∂μ := fun m ↦ by
    rw [← integral_finsetSum (s m) fun y hy ↦ hintL (φ m y) (hφs m y hy) (hφc m y hy)]
    refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ ?_
    by_cases hxK : x ∈ interior K
    · rw [← hsum m x (interior_subset hxK), ← hsum' m x hxK, map_sum, Finset.sum_smul,
        ← Finset.sum_add_distrib, ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
    · simp [hΛ, hτK x hxK, hρK x hxK]
  have hBsum : ∀ m, ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
      (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ b₁)) •
        (χ m (p j + L j w) • τ (p j + L j w)) (⇑(L j) ∘ b₁)) w ∂b₁.addHaar =
      ∑ y ∈ s m, ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ b₁)) •
          (φ m y (p j + L j w) • τ (p j + L j w)) (⇑(L j) ∘ b₁)) w ∂b₁.addHaar := fun m ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_finsetSum _ fun y hy ↦ hintB (φ m y) (hφs m y hy).continuous (hφc m y hy) j]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only
    rw [← Finset.sum_apply, ← Finset.indicator_sum]
    refine congrArg (fun f ↦ indicator _ f w) (funext fun w ↦ ?_)
    by_cases hzK : p j + L j w ∈ interior K
    · rw [Finset.sum_apply, ← hsum m _ (interior_subset hzK), Finset.sum_smul,
        ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
    · simp [hτK _ hzK]
  have heq : ∀ m, ∫ x in interior P, o.frameSign bE • (χ m x • ρ x + Λ x (fderiv ℝ (χ m) x)) bE ∂μ =
      ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ b₁)) •
          (χ m (p j + L j w) • τ (p j + L j w)) (⇑(L j) ∘ b₁)) w ∂b₁.addHaar := fun m ↦ by
    rw [hLsum m, hBsum m]
    exact Finset.sum_congr rfl (hJ m)
  -- `m → ∞`
  have hρi : IntegrableOn (fun x ↦ o.frameSign bE • ρ x bE) (interior P) μ :=
    IntegrableOn.of_continuousOn_of_bound isOpen_interior
      (continuous_const.smul (ContinuousAlternatingMap.apply ℝ E W bE).continuous
        |>.comp_continuousOn hρc) hK (fun x _ hx ↦ by
          rw [hρK' x hx, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero])
      (B := |o.frameSign bE| * (Sρ' * ∏ i, ‖bE i‖)) fun x hx ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (((ρ x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hρb x hx) (by positivity))) (abs_nonneg _)
  have hint : ∀ m, Integrable (fun x ↦ ‖fderiv ℝ (χ m) x‖) μ := fun m ↦
    ((hχ1s m).continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport (hχc m).norm
  have hA : Tendsto (fun m ↦ ∫ x in interior P, o.frameSign bE • (χ m x • ρ x) bE ∂μ) atTop
      (𝓝 (∫ x in interior P, o.frameSign bE • ρ x bE ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun m ↦ ?_) hρi.norm
      (fun m ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · exact (continuous_const.smul (ContinuousAlternatingMap.apply ℝ E W bE).continuous
        |>.comp_continuousOn ((hχs m).continuous.continuousOn.smul hρc)).aestronglyMeasurable
        isOpen_interior.measurableSet
    · rw [ContinuousAlternatingMap.smul_apply, smul_comm, norm_smul (χ m x), Real.norm_eq_abs,
        abs_of_nonneg (hχ01 m x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 m x).2
    · filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hZμ)] with x hx
      exact tendsto_const_nhds.congr' ((hχ1' x hx).mono fun m hm ↦ by
        beta_reduce
        rw [hm, one_smul])
  have hΛm : ∀ m, ContinuousOn (fun x ↦ o.frameSign bE • Λ x (fderiv ℝ (χ m) x) bE)
      (interior P) := fun m ↦
    continuous_const.smul (ContinuousAlternatingMap.apply ℝ E W bE).continuous
      |>.comp_continuousOn ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E W).continuous
        |>.comp_continuousOn (((ContinuousLinearMap.smulRightL ℝ E
          (E [⋀^Fin k]→L[ℝ] W)).continuous.comp_continuousOn
          ((hχ1s m).continuous_fderiv one_ne_zero).continuousOn).clm_apply hτc))
  have hΛb : ∀ m, ∀ x ∈ interior P, ‖o.frameSign bE • Λ x (fderiv ℝ (χ m) x) bE‖ ≤
      |o.frameSign bE| * ((k + 1) * Sτ' * ∏ i, ‖bE i‖) * ‖fderiv ℝ (χ m) x‖ := fun m x hx ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((ContinuousAlternatingMap.le_opNorm _ _).trans ?_)
      (abs_nonneg _)
    rw [hΛapp]
    calc _ ≤ ((k + 1) * ‖(fderiv ℝ (χ m) x).smulRight (τ x)‖) * ∏ i, ‖bE i‖ :=
          mul_le_mul_of_nonneg_right
            (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _) (by positivity)
      _ ≤ ((k + 1) * (‖fderiv ℝ (χ m) x‖ * Sτ')) * ∏ i, ‖bE i‖ := by
          rw [ContinuousLinearMap.norm_smulRight_apply]
          gcongr
          exact hτb x hx
      _ = _ := by ring
  have hB : Tendsto (fun m ↦ ∫ x in interior P, o.frameSign bE • Λ x (fderiv ℝ (χ m) x) bE ∂μ)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m ↦ |o.frameSign bE| * ((k + 1) * Sτ' * ∏ i, ‖bE i‖) *
      ∫ x, ‖fderiv ℝ (χ m) x‖ ∂μ) (fun m ↦ ?_) ?_
    · refine (norm_integral_le_of_norm_le (g := fun x ↦ |o.frameSign bE| *
        ((k + 1) * Sτ' * ∏ i, ‖bE i‖) * ‖fderiv ℝ (χ m) x‖) ((hint m).const_mul _).integrableOn
        ?_).trans ?_
      · filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
        exact hΛb m x hx
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (hint m)
          (Eventually.of_forall fun x ↦ norm_nonneg _)) (by positivity)
    · simpa using hdz.const_mul (|o.frameSign bE| * ((k + 1) * Sτ' * ∏ i, ‖bE i‖))
  have hlimL := hA.add hB
  rw [add_zero] at hlimL
  have hI1 : ∀ m, IntegrableOn (fun x ↦ o.frameSign bE • (χ m x • ρ x) bE) (interior P) μ :=
    fun m ↦ hρi.norm.mono' ((continuous_const.smul (ContinuousAlternatingMap.apply ℝ E W
      bE).continuous |>.comp_continuousOn ((hχs m).continuous.continuousOn.smul
        hρc)).aestronglyMeasurable isOpen_interior.measurableSet) (Eventually.of_forall fun x ↦ by
          rw [ContinuousAlternatingMap.smul_apply, smul_comm, norm_smul (χ m x), Real.norm_eq_abs,
            abs_of_nonneg (hχ01 m x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 m x).2)
  have hI2 : ∀ m, IntegrableOn (fun x ↦ o.frameSign bE • Λ x (fderiv ℝ (χ m) x) bE)
      (interior P) μ := fun m ↦
    ((hint m).const_mul _).integrableOn.mono' ((hΛm m).aestronglyMeasurable
      isOpen_interior.measurableSet) ((ae_restrict_mem isOpen_interior.measurableSet).mono
        fun x hx ↦ hΛb m x hx)
  have hlimL' : Tendsto (fun m ↦ ∫ x in interior P, o.frameSign bE •
      (χ m x • ρ x + Λ x (fderiv ℝ (χ m) x)) bE ∂μ) atTop
      (𝓝 (∫ x in interior P, o.frameSign bE • ρ x bE ∂μ)) := by
    refine hlimL.congr fun m ↦ ?_
    rw [← integral_add (hI1 m) (hI2 m)]
    refine setIntegral_congr_fun isOpen_interior.measurableSet fun x _ ↦ ?_
    rw [ContinuousAlternatingMap.add_apply, smul_add]
  have hlimB := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦
    tendsto_integral_indicator_setOf_eventuallyEq_of_tendsto b₁.addHaar
      (F := fun m x ↦ χ m x • τ x) (G := τ) (Q := P'')
      (fun m ↦ (hχs m).continuous.continuousOn.smul hτ) hK
      (fun m x hx ↦ by rw [hτK' x hx, smul_zero]) (C := Sτ') (fun m x hx ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 m x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 m x).2 |>.trans
          ((hSτ x hx).trans (le_max_left _ _)))
      (hL j) (hflat j) (by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hZ₁ j)] with w hw _
        exact tendsto_const_nhds.congr' ((hχ1' _ hw).mono fun m hm ↦ by
          beta_reduce
          rw [hm, one_smul]))
      (⇑(L j) ∘ b₁) (o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ b₁)))
  exact tendsto_nhds_unique (hlimL'.congr heq) hlimB

end Approx

section Cells

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The cells of a polyhedral germ: if `P` agrees near `x` with `⋃ i, ⋂ j, {ℓ i j ≤ c i j}`,
then on a ball around `x` every cell meets `P`'s ball inside `P`, and every point of `P` in the
ball lies in a cell containing `x`. -/
lemma exists_ball_cells_of_eventuallyEq_polyhedron {P : Set E} {x : E} {a b : ℕ}
    {ℓ : Fin a → Fin b → E →L[ℝ] ℝ} {c : Fin a → Fin b → ℝ}
    (h : P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) :
    ∃ r > 0, (∀ i, (⋂ j, {y | ℓ i j y ≤ c i j}) ∩ ball x r ⊆ P) ∧
      ∀ z ∈ P ∩ ball x r, ∃ i, x ∈ ⋂ j, {y | ℓ i j y ≤ c i j} ∧ z ∈ ⋂ j, {y | ℓ i j y ≤ c i j} := by
  have hcl : ∀ i, IsClosed (⋂ j, {y | ℓ i j y ≤ c i j}) := fun i ↦
    isClosed_iInter fun j ↦ isClosed_le (ℓ i j).continuous continuous_const
  have hfar : ∀ᶠ z in 𝓝 x, ∀ i, x ∉ ⋂ j, {y | ℓ i j y ≤ c i j} →
      z ∉ ⋂ j, {y | ℓ i j y ≤ c i j} :=
    eventually_all.2 fun i ↦ by
      by_cases hx : x ∈ ⋂ j, {y | ℓ i j y ≤ c i j}
      · exact Eventually.of_forall fun z hz ↦ absurd hx hz
      · exact eventually_of_mem ((hcl i).isOpen_compl.mem_nhds hx) fun z hz _ ↦ hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h.mem_iff.and hfar)
  refine ⟨r, hr, fun i z hz ↦ (hball z hz.2).1.2 (mem_iUnion.2 ⟨i, hz.1⟩), fun z hz ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 ((hball z hz.2).1.1 hz.1)
  exact ⟨i, not_not.1 fun hx ↦ (hball z hz.2).2 i hx hi, hi⟩

/-- A convex cell with interior at a point adherent to the interior of a polyhedral germ: if
`x ∈ closure (interior P)` and `P` agrees near `x` with a finite union of finite intersections of
closed half-spaces, some convex `C ⊆ P` with nonempty interior contains `x`. -/
lemma exists_convex_subset_of_mem_closure_interior {P : Set E} {x : E} {a b : ℕ}
    {ℓ : Fin a → Fin b → E →L[ℝ] ℝ} {c : Fin a → Fin b → ℝ}
    (h : P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) (hx : x ∈ closure (interior P)) :
    ∃ C ⊆ P, Convex ℝ C ∧ (interior C).Nonempty ∧ x ∈ C := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨r, hr, hsub, hcov⟩ := exists_ball_cells_of_eventuallyEq_polyhedron h
  set μ := (Module.finBasis ℝ E).addHaar
  have hconv : ∀ i, Convex ℝ (⋂ j, {y | ℓ i j y ≤ c i j}) := fun i ↦
    convex_iInter fun j ↦ convex_halfSpace_le (ℓ i j : E →ₗ[ℝ] ℝ).isLinear (c i j)
  obtain ⟨z, hz⟩ := mem_closure_iff_nhds.1 hx (ball x r) (ball_mem_nhds x hr)
  have hU : 0 < μ (interior P ∩ ball x r) :=
    (isOpen_interior.inter isOpen_ball).measure_pos μ ⟨z, hz.2, hz.1⟩
  obtain ⟨i, hxi, hμ⟩ : ∃ i, x ∈ ⋂ j, {y | ℓ i j y ≤ c i j} ∧
      μ (⋂ j, {y | ℓ i j y ≤ c i j}) ≠ 0 := by
    by_contra hn
    push Not at hn
    refine hU.ne' (measure_mono_null (t := ⋃ i ∈ {i | x ∈ ⋂ j, {y | ℓ i j y ≤ c i j}},
      ⋂ j, {y | ℓ i j y ≤ c i j}) (fun w hw ↦ ?_) ((measure_biUnion_null_iff
        (Set.toFinite _).countable).2 fun i hi ↦ hn i hi))
    obtain ⟨i, hxi, hwi⟩ := hcov w ⟨interior_subset hw.1, hw.2⟩
    exact mem_biUnion hxi hwi
  have hint : (interior (⋂ j, {y | ℓ i j y ≤ c i j})).Nonempty := by
    by_contra hn
    refine hμ (measure_mono_null (subset_closure.trans (subset_of_eq ?_))
      ((hconv i).addHaar_frontier μ))
    rw [frontier, not_nonempty_iff_eq_empty.1 hn, sdiff_empty]
  have hxc : x ∈ closure (interior (⋂ j, {y | ℓ i j y ≤ c i j})) := by
    rw [(hconv i).closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure hxi
  refine ⟨(⋂ j, {y | ℓ i j y ≤ c i j}) ∩ ball x r, hsub i, (hconv i).inter (convex_ball x r), ?_,
    hxi, mem_ball_self hr⟩
  obtain ⟨w, hw⟩ := mem_closure_iff_nhds.1 hxc (ball x r) (ball_mem_nhds x hr)
  exact ⟨w, by rw [interior_inter, isOpen_ball.interior_eq]; exact ⟨hw.2, hw.1⟩⟩

/-- Unique derivatives on the adherent part of a locally polyhedral set: if `P` is near each
of its points a finite union of finite intersections of closed half-spaces, `P ∩ closure
(interior P)` has unique derivatives. -/
lemma uniqueDiffOn_inter_closure_interior {P : Set E}
    (hP : ∀ x ∈ P, ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ),
      P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) :
    UniqueDiffOn ℝ (P ∩ closure (interior P)) := fun x hx ↦ by
  obtain ⟨a, b, ℓ, c, h⟩ := hP x hx.1
  obtain ⟨C, hCP, hC, hCi, hxC⟩ := exists_convex_subset_of_mem_closure_interior h hx.2
  refine (uniqueDiffOn_convex hC hCi x hxC).mono fun z hz ↦ ⟨hCP hz, closure_mono
    (interior_mono hCP) ?_⟩
  rw [hC.closure_interior_eq_closure_of_nonempty_interior hCi]
  exact subset_closure hz

omit [FiniteDimensional ℝ E] in
/-- A map `C¹` on a polyhedral germ is piecewise Lipschitz near the point: near `x ∈ P`, `h`
carries the `H^d`-null sets inside `P` to `H^d`-null sets (Lipschitz on each convex cell through
`x`, `ContDiffWithinAt.exists_lipschitzOnWith`). -/
lemma exists_mem_nhdsWithin_hausdorffMeasure_image_inter_eq_zero {P Z : Set E} {x : E}
    (hx : x ∈ P) {a b : ℕ} {ℓ : Fin a → Fin b → E →L[ℝ] ℝ} {c : Fin a → Fin b → ℝ}
    (hPx : P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {h : E → F} (hh : ContDiffOn ℝ 1 h P)
    [MeasurableSpace E] [BorelSpace E] {d : ℝ} (hd : 0 ≤ d)
    (hZ : Measure.hausdorffMeasure d Z = 0) :
    ∃ t ∈ 𝓝[P] x, Measure.hausdorffMeasure d (h '' (Z ∩ t)) = 0 := by
  obtain ⟨r, hr, hsub, hcov⟩ := exists_ball_cells_of_eventuallyEq_polyhedron hPx
  have hlip : ∀ i, ∃ K : ℝ≥0, ∃ t : Set E, (x ∈ ⋂ j, {y | ℓ i j y ≤ c i j} →
      LipschitzOnWith K h t) ∧ ∀ᶠ z in 𝓝 x, x ∈ ⋂ j, {y | ℓ i j y ≤ c i j} →
        z ∈ (⋂ j, {y | ℓ i j y ≤ c i j}) ∩ ball x r → z ∈ t := fun i ↦ by
    by_cases hxi : x ∈ ⋂ j, {y | ℓ i j y ≤ c i j}
    · obtain ⟨K, t, ht, hKt⟩ := ((hh x hx).mono (hsub i)).exists_lipschitzOnWith
        ((convex_iInter fun j ↦ convex_halfSpace_le (ℓ i j : E →ₗ[ℝ] ℝ).isLinear
          (c i j)).inter (convex_ball x r))
      exact ⟨K, t, fun _ ↦ hKt, (eventually_nhdsWithin_iff.1 ht).mono fun z hz _ ↦ hz⟩
    · exact ⟨0, ∅, fun h' ↦ absurd h' hxi, Eventually.of_forall fun z h' ↦ absurd h' hxi⟩
  choose K t hKt hev using hlip
  refine ⟨P ∩ (ball x r ∩ {z | ∀ i, x ∈ ⋂ j, {y | ℓ i j y ≤ c i j} →
    z ∈ (⋂ j, {y | ℓ i j y ≤ c i j}) ∩ ball x r → z ∈ t i}),
    inter_mem_nhdsWithin P (inter_mem (ball_mem_nhds x hr) (eventually_all.2 hev)),
    measure_mono_null (t := ⋃ i ∈ {i | x ∈ ⋂ j, {y | ℓ i j y ≤ c i j}}, h '' (Z ∩ t i))
      ?_ ((measure_biUnion_null_iff (Set.toFinite _).countable).2 fun i hi ↦ ?_)⟩
  · rintro _ ⟨z, ⟨hzZ, hzP, hzr, hzt⟩, rfl⟩
    obtain ⟨i, hxi, hzi⟩ := hcov z ⟨hzP, hzr⟩
    exact mem_biUnion hxi (mem_image_of_mem h ⟨hzZ, hzt i hxi ⟨hzi, hzr⟩⟩)
  · refine le_antisymm (((hKt i hi).mono inter_subset_right).hausdorffMeasure_image_le hd
      |>.trans ?_) zero_le
    rw [measure_mono_null inter_subset_left hZ, mul_zero]

/-- Images of `H^d`-null sets under a map `C¹` on a locally polyhedral set are `H^d`-null:
near each point `h` is Lipschitz on each convex cell through it, and countably many such
neighbourhoods cover `P`. -/
lemma hausdorffMeasure_image_inter_eq_zero_of_contDiffOn {P Z : Set E}
    (hP : ∀ x ∈ P, ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ),
      P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {h : E → F} (hh : ContDiffOn ℝ 1 h P)
    [MeasurableSpace E] [BorelSpace E] {d : ℝ} (hd : 0 ≤ d)
    (hZ : Measure.hausdorffMeasure d Z = 0) :
    Measure.hausdorffMeasure d (h '' (Z ∩ P)) = 0 := by
  have hloc : ∀ x ∈ P, ∃ t ∈ 𝓝[P] x, Measure.hausdorffMeasure d (h '' (Z ∩ t)) = 0 :=
    fun x hx ↦ by
      obtain ⟨a, b, ℓ, c, hPx⟩ := hP x hx
      exact exists_mem_nhdsWithin_hausdorffMeasure_image_inter_eq_zero hx hPx hh hd hZ
  choose! t ht hnull using hloc
  obtain ⟨T, hTP, hTc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin ht
  refine measure_mono_null (t := ⋃ x ∈ T, h '' (Z ∩ t x)) ?_
    ((measure_biUnion_null_iff hTc).2 fun x hx ↦ hnull x (hTP hx))
  rintro _ ⟨z, ⟨hzZ, hzP⟩, rfl⟩
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hcov hzP)
  exact mem_biUnion hx (mem_image_of_mem h ⟨hzZ, hzx⟩)

/-- A compact neighbourhood on which a set stays polyhedral: a compact `C` inside `P`, where
`P` is near each of its points a finite union of finite intersections of closed half-spaces, lies
in the interior of a compact `Kw` near each point of which `P` is still such a germ (the points
where `P` is a polyhedral germ form an open set). -/
lemma exists_isCompact_subset_interior_eventuallyEq_polyhedron {P C : Set E} (hC : IsCompact C)
    (hCP : C ⊆ P)
    (hP : ∀ x ∈ P, ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ),
      P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) :
    ∃ Kw, IsCompact Kw ∧ C ⊆ interior Kw ∧ ∀ x ∈ Kw, ∃ (a b : ℕ)
      (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ),
        P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j} := by
  obtain ⟨δ, hδ, hδG⟩ := hC.exists_cthickening_subset_open (t := {x | ∃ (a b : ℕ)
      (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ),
        P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}})
    (isOpen_iff_mem_nhds.2 fun x ⟨a, b, ℓ, c, h⟩ ↦
      (Eventually.eventually_nhds h).mono fun y hy ↦ ⟨a, b, ℓ, c, hy⟩) fun x hx ↦ hP x (hCP hx)
  exact ⟨cthickening δ C, hC.cthickening, (self_subset_thickening hδ C).trans
    (interior_maximal (thickening_subset_cthickening δ C) isOpen_thickening), fun x hx ↦ hδG hx⟩

end Cells

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Pullback approximants on a convex piece: near a point `y` of `P` at which `P` is locally
closed and `P ∩ U` is convex with interior, for `h` `C¹` on `P` with values in a closed convex
`R` with interior and in an open `O`, and `σ` `C¹` on `R ∩ O`, the pullbacks `a • g_m^* σ` along
smooth approximations `g_m` of `h` are `C¹` on `P` near `y`, tend boundedly to the pullback
`a • h^* σ` read with `fderivWithin ℝ h P`, and their exterior derivatives tend boundedly to
`a • h^* (dσ)` at interior points, `dσ` read within `R`. -/
lemma exists_tendsto_pullback_of_convex {k : ℕ} {P U R O : Set E} {y : E} (hU : IsOpen U)
    (hyU : y ∈ U) (hPc : ∃ Q, IsClosed Q ∧ P =ᶠ[𝓝 y] Q) (hconv : Convex ℝ (P ∩ U))
    (hint : (interior (P ∩ U)).Nonempty) {h : E → E} (hh : ContDiffOn ℝ 1 h P)
    (hR : Convex ℝ R) (hRc : IsClosed R) (hRi : (interior R).Nonempty) (hhR : MapsTo h P R)
    (hO : IsOpen O) (hhO : MapsTo h P O) {σ : E → E [⋀^Fin k]→L[ℝ] W}
    (hσ : ContDiffOn ℝ 1 σ (R ∩ O)) (a : ℝ) :
    ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ ∃ θ : ℕ → E → E [⋀^Fin k]→L[ℝ] W,
      (∀ m, ContDiffOn ℝ 1 (θ m) (P ∩ V)) ∧
      (∀ x ∈ P ∩ V, Tendsto (fun m ↦ θ m x) atTop
        (𝓝 (a • (σ (h x)).compContinuousLinearMap (fderivWithin ℝ h P x)))) ∧
      (∀ x ∈ interior P ∩ V, Tendsto (fun m ↦ extDeriv (θ m) x) atTop
        (𝓝 (a • (extDerivWithin σ R (h x)).compContinuousLinearMap (fderivWithin ℝ h P x)))) ∧
      ∃ C, ∀ m, ∀ x ∈ P ∩ V, ‖θ m x‖ ≤ C ∧ (x ∈ interior P → ‖extDeriv (θ m) x‖ ≤ C) := by
  obtain ⟨Q, hQ, hPQ⟩ := hPc
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.1 hU y hyU
  obtain ⟨r₁, hr₁, hr₁Q⟩ := Metric.eventually_nhds_iff_ball.1 hPQ.mem_iff
  set r := min r₀ r₁ / 2 with hrdef
  have hr : 0 < r := by positivity
  have hrr : r < min r₀ r₁ := half_lt_self (lt_min hr₀ hr₁)
  have hcb : closedBall y r ⊆ ball y (min r₀ r₁) := closedBall_subset_ball hrr
  set Kc := P ∩ closedBall y r with hKcdef
  have hKcQ : Kc = Q ∩ closedBall y r := by
    ext z
    refine ⟨fun hz ↦ ⟨(hr₁Q z (ball_subset_ball (min_le_right _ _) (hcb hz.2))).1 hz.1, hz.2⟩,
      fun hz ↦ ⟨(hr₁Q z (ball_subset_ball (min_le_right _ _) (hcb hz.2))).2 hz.1, hz.2⟩⟩
  have hKcU : Kc ⊆ P ∩ U := fun z hz ↦
    ⟨hz.1, hr₀U (ball_subset_ball (min_le_left _ _) (hcb hz.2))⟩
  have hKc : IsCompact Kc := hKcQ ▸ (isCompact_closedBall y r).inter_left hQ
  have hus : UniqueDiffOn ℝ (P ∩ U) := uniqueDiffOn_convex hconv hint
  have hhs : ContDiffOn ℝ 1 h (P ∩ U) := hh.mono inter_subset_left
  have hDeq : ∀ x ∈ P ∩ U, fderivWithin ℝ h (P ∩ U) x = fderivWithin ℝ h P x := fun x hx ↦
    fderivWithin_inter (hU.mem_nhds hx.2)
  obtain ⟨D₀, hD₀⟩ := hKc.exists_bound_of_continuousOn
    ((hhs.continuousOn_fderivWithin hus le_rfl).mono hKcU)
  have hhK : IsCompact (h '' Kc) := hKc.image_of_continuousOn (hh.continuousOn.mono fun z hz ↦ hz.1)
  obtain ⟨δ, hδ, hδO⟩ := hhK.exists_cthickening_subset_open hO (image_subset_iff.2 fun z hz ↦
    hhO hz.1)
  set T := cthickening δ (h '' Kc) ∩ R with hTdef
  have hT : IsCompact T := hhK.cthickening.inter_right hRc
  have hTRO : T ⊆ R ∩ O := fun z hz ↦ ⟨hz.2, hδO hz.1⟩
  have huRO : UniqueDiffOn ℝ (R ∩ O) := (uniqueDiffOn_convex hR hRi).inter hO
  have hdσ : ContinuousOn (fderivWithin ℝ σ R) (R ∩ O) :=
    (hσ.continuousOn_fderivWithin huRO le_rfl).congr fun z hz ↦
      (fderivWithin_inter (hO.mem_nhds hz.2)).symm
  have hdσ' : ContinuousOn (extDerivWithin σ R) (R ∩ O) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E W).continuous.comp_continuousOn hdσ
  obtain ⟨Bσ, hBσ⟩ := hT.exists_bound_of_continuousOn (hσ.continuousOn.mono hTRO)
  obtain ⟨Be, hBe⟩ := hT.exists_bound_of_continuousOn (hdσ'.mono hTRO)
  set e : ℕ → ℝ := fun m ↦ min δ 1 / ((m : ℝ) + 1) with hedef
  have he : ∀ m, 0 < e m := fun m ↦ by positivity
  have he1 : ∀ m, e m ≤ 1 := fun m ↦ (div_le_self (by positivity)
    (le_add_of_nonneg_left (Nat.cast_nonneg m))).trans (min_le_right _ _)
  have heδ : ∀ m, e m ≤ δ := fun m ↦ (div_le_self (by positivity)
    (le_add_of_nonneg_left (Nat.cast_nonneg m))).trans (min_le_left _ _)
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa [hedef, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (min δ 1)
  choose g hg hgR hgε using fun m ↦ ContDiffOn.exists_contDiff_approx_of_convex hconv hint
    isOpen_univ (hhs.mono inter_subset_left) hKc (fun z hz ↦ ⟨hKcU hz, mem_univ z⟩) (he m)
  have hgT : ∀ m, ∀ x ∈ Kc, g m x ∈ T := fun m x hx ↦
    ⟨mem_cthickening_of_dist_le _ (h x) δ _ (mem_image_of_mem h hx)
      ((dist_eq_norm _ _).trans_le ((hgε m x hx).1.le.trans (heδ m))),
      closure_minimal (convexHull_min (image_subset_iff.2 fun z hz ↦ by exact hhR hz.1.1) hR) hRc
        (hgR m x hx)⟩
  have hgD : ∀ m, ∀ x ∈ Kc, ‖fderiv ℝ (g m) x‖ ≤ D₀ + 1 := fun m x hx ↦ by
    calc ‖fderiv ℝ (g m) x‖ ≤ ‖fderivWithin ℝ h (P ∩ U) x‖ + e m := by
          linarith [norm_le_insert' (fderiv ℝ (g m) x) (fderivWithin ℝ h (P ∩ U) x),
            (hgε m x hx).2]
      _ ≤ D₀ + 1 := add_le_add (hD₀ x hx) (he1 m)
  set Φ : (E [⋀^Fin k]→L[ℝ] W) × (E →L[ℝ] E) → E [⋀^Fin k]→L[ℝ] W :=
    fun p ↦ ContinuousAlternatingMap.compContinuousLinearMapCLM p.2 p.1 with hΦ
  have hΦc : Continuous Φ :=
    ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (n := 0)).continuous.comp
      continuous_snd).clm_apply continuous_fst
  set Φ' : (E [⋀^Fin (k + 1)]→L[ℝ] W) × (E →L[ℝ] E) → E [⋀^Fin (k + 1)]→L[ℝ] W :=
    fun p ↦ ContinuousAlternatingMap.compContinuousLinearMapCLM p.2 p.1 with hΦ'
  have hΦ'c : Continuous Φ' :=
    ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (n := 0)).continuous.comp
      continuous_snd).clm_apply continuous_fst
  have hs'o : IsOpen (interior P ∩ ball y r) := isOpen_interior.inter isOpen_ball
  have h2 : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top
  have hmap : ∀ m, MapsTo (g m) (interior P ∩ ball y r) (R ∩ O) := fun m z hz ↦
    hTRO (hgT m z ⟨interior_subset hz.1, ball_subset_closedBall hz.2⟩)
  have hpb : ∀ m, ∀ x ∈ interior P ∩ ball y r,
      extDeriv (fun z ↦ a • (σ (g m z)).compContinuousLinearMap (fderiv ℝ (g m) z)) x =
      a • (extDerivWithin σ R (g m x)).compContinuousLinearMap (fderiv ℝ (g m) x) := fun m x hx ↦ by
    refine (extDeriv_smul a (fun z ↦ (σ (g m z)).compContinuousLinearMap (fderiv ℝ (g m) z))
      (x := x)).trans ?_
    congr 1
    calc extDeriv (fun z ↦ (σ (g m z)).compContinuousLinearMap (fderiv ℝ (g m) z)) x
        = extDerivWithin (fun z ↦ (σ (g m z)).compContinuousLinearMap
            (fderivWithin ℝ (g m) (interior P ∩ ball y r) z)) (interior P ∩ ball y r) x := by
          rw [extDeriv, extDerivWithin, ← fderivWithin_of_isOpen hs'o hx]
          exact congrArg _ (fderivWithin_congr (fun z hz ↦ by rw [fderivWithin_of_isOpen hs'o hz])
            (by rw [fderivWithin_of_isOpen hs'o hx]))
      _ = _ := extDerivWithin_pullback (t := R ∩ O)
          ((hσ.differentiableOn one_ne_zero) (g m x) (hmap m hx))
          ((hg m).contDiffWithinAt.of_le h2) le_rfl hs'o.uniqueDiffOn
          (subset_closure (hs'o.interior_eq.symm ▸ hx)) hx (hmap m)
      _ = _ := by
          rw [fderivWithin_of_isOpen hs'o hx, extDerivWithin, extDerivWithin,
            fderivWithin_inter (hO.mem_nhds (hmap m hx).2)]
  have hg1 : ∀ x ∈ Kc, Tendsto (fun m ↦ g m x) atTop (𝓝 (h x)) := fun x hx ↦
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ (hgε m x hx).1.le) he0)
  have hg1' : ∀ x ∈ Kc, Tendsto (fun m ↦ g m x) atTop (𝓝[R ∩ O] (h x)) := fun x hx ↦
    tendsto_nhdsWithin_iff.2 ⟨hg1 x hx, Eventually.of_forall fun m ↦ hTRO (hgT m x hx)⟩
  have hgd : ∀ x ∈ Kc, Tendsto (fun m ↦ fderiv ℝ (g m) x) atTop (𝓝 (fderivWithin ℝ h P x)) :=
    fun x hx ↦ by
      rw [← hDeq x (hKcU hx)]
      exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun m ↦ (hgε m x hx).2.le) he0)
  have hKcV : ∀ x ∈ P ∩ ball y r, x ∈ Kc := fun x hx ↦ ⟨hx.1, ball_subset_closedBall hx.2⟩
  refine ⟨ball y r, isOpen_ball, mem_ball_self hr,
    (ball_subset_ball ((le_of_lt hrr).trans (min_le_left _ _))).trans hr₀U,
    fun m x ↦ a • (σ (g m x)).compContinuousLinearMap (fderiv ℝ (g m) x), fun m ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_, max (|a| * (Bσ * (D₀ + 1) ^ k))
      (|a| * (Be * (D₀ + 1) ^ (k + 1))), fun m x hx ↦ ⟨?_, fun hxi ↦ ?_⟩⟩
  · exact (((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin k)
      (E := E) (F := E) (G := W) (n := 1)).comp_contDiffOn ((hg m).fderiv_right (m := 1)
        (WithTop.coe_le_coe.2 le_top)).contDiffOn).clm_apply (hσ.comp ((hg m).of_le
          (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffOn fun x hx ↦
            hTRO (hgT m x (hKcV x hx)))).const_smul a
  · exact ((hΦc.tendsto (σ (h x), fderivWithin ℝ h P x)).comp
      ((((hσ.continuousOn (h x) ⟨hhR hx.1, hhO hx.1⟩).tendsto).comp
        (hg1' x (hKcV x hx))).prodMk_nhds (hgd x (hKcV x hx)))).const_smul a
  · refine Tendsto.congr (fun m ↦ (hpb m x hx).symm) ?_
    exact ((hΦ'c.tendsto (extDerivWithin σ R (h x), fderivWithin ℝ h P x)).comp
      ((((hdσ' (h x) ⟨hhR (interior_subset hx.1), hhO (interior_subset hx.1)⟩).tendsto).comp
        (hg1' x (hKcV x ⟨interior_subset hx.1, hx.2⟩))).prodMk_nhds
          (hgd x (hKcV x ⟨interior_subset hx.1, hx.2⟩)))).const_smul a
  · refine le_max_of_le_left ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left
      (((σ (g m x)).norm_compContinuousLinearMap_le _).trans ?_) (abs_nonneg a)
    rw [Fintype.card_fin]
    exact mul_le_mul (hBσ _ (hgT m x (hKcV x hx)))
      (pow_le_pow_left₀ (norm_nonneg _) (hgD m x (hKcV x hx)) k)
      (by positivity) ((norm_nonneg _).trans (hBσ _ (hgT m x (hKcV x hx))))
  · refine le_max_of_le_right ?_
    rw [hpb m x ⟨hxi, hx.2⟩, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left
      (((extDerivWithin σ R (g m x)).norm_compContinuousLinearMap_le _).trans ?_) (abs_nonneg a)
    rw [Fintype.card_fin]
    exact mul_le_mul (hBe _ (hgT m x (hKcV x hx)))
      (pow_le_pow_left₀ (norm_nonneg _) (hgD m x (hKcV x hx)) (k + 1)) (by positivity)
      ((norm_nonneg _).trans (hBe _ (hgT m x (hKcV x hx))))

end Pullback

section Image

/-- The germ of an image at a point where the inverse is continuous: for `h` injective on
`P`, continuous within `P` at `z ∈ P`, with `invFunOn h P` continuous within `h '' P` at `h z`,
the germ of `h '' P` at `h z` is the image of the germ of `P` at `z`. -/
lemma nhdsWithin_image_eq_map_of_continuousWithinAt_invFunOn {α β : Type*}
    [TopologicalSpace α] [Nonempty α] [TopologicalSpace β] {P : Set α} {h : α → β} {z : α}
    (hz : z ∈ P) (hi : InjOn h P) (hc : ContinuousWithinAt h P z)
    (hhe : ContinuousWithinAt (invFunOn h P) (h '' P) (h z)) :
    𝓝[h '' P] (h z) = map h (𝓝[P] z) := by
  refine le_antisymm ?_ hc.tendsto_nhdsWithin_image
  have h0 : invFunOn h P (h z) = z := hi.leftInvOn_invFunOn hz
  have hg : Tendsto (invFunOn h P) (𝓝[h '' P] (h z)) (𝓝[P] z) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [ContinuousWithinAt, h0] using hhe,
      eventually_nhdsWithin_of_forall fun y hy ↦ invFunOn_mem (by simpa using hy)⟩
  calc 𝓝[h '' P] (h z) = map (h ∘ invFunOn h P) (𝓝[h '' P] (h z)) :=
        (map_id.symm.trans (map_congr (eventually_nhdsWithin_of_forall fun y hy ↦
          (invFunOn_eq (by simpa using hy)).symm)))
    _ = map h (map (invFunOn h P) (𝓝[h '' P] (h z))) := (map_map).symm
    _ ≤ map h (𝓝[P] z) := map_mono hg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Interior points go to interior points under a map `C¹` on `P` with invertible derivative
(the inverse function theorem). -/
lemma mem_interior_image_of_hasFDerivWithinAt [CompleteSpace E] {P : Set E} {h : E → F}
    {z : E} (hz : z ∈ interior P) (hh : ContDiffOn ℝ 1 h P) {L : E ≃L[ℝ] F}
    (hd : HasFDerivWithinAt h (L : E →L[ℝ] F) P z) : h z ∈ interior (h '' P) := by
  have hP : P ∈ 𝓝 z := mem_interior_iff_mem_nhds.1 hz
  have hs := (hh.contDiffAt hP).hasStrictFDerivAt (hd.hasFDerivAt hP) one_ne_zero
  rw [mem_interior_iff_mem_nhds, ← hs.map_nhds_eq_of_equiv]
  exact image_mem_map hP

/-- Unique derivatives at a point of a half-space germ: if `P` is near `z` the closed half-space
`{ℓ ≤ c}`, `ℓ ≠ 0`, `ℓ z ≤ c`, then `P` has unique derivatives at `z`. -/
lemma uniqueDiffWithinAt_of_eventuallyEq_halfSpace {P : Set E} {z : E} {ℓ : E →L[ℝ] ℝ}
    {c : ℝ} (hℓ : ℓ ≠ 0) (hz : P =ᶠ[𝓝 z] {y | ℓ y ≤ c}) (hzc : ℓ z ≤ c) :
    UniqueDiffWithinAt ℝ P z := by
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := not_forall.1 fun h0 ↦ hℓ (ContinuousLinearMap.ext h0)
  have hkey : ℓ ((ℓ v)⁻¹ • v) = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  have hw : z - (ℓ v)⁻¹ • v ∈ {y | ℓ y < c} := by
    simp only [mem_ofPred_eq, map_sub, hkey]
    linarith
  exact (uniqueDiffWithinAt_congr (nhdsWithin_eq_iff_eventuallyEqSet.2 hz)).2
    (uniqueDiffWithinAt_convex (convex_halfSpace_le (ℓ : E →ₗ[ℝ] ℝ).isLinear c)
      ⟨_, interior_maximal (s := {w | (ℓ : E →ₗ[ℝ] ℝ) w ≤ c}) (t := {y | ℓ y < c})
        (fun y (hy : ℓ y < c) ↦ hy.le) (isOpen_lt ℓ.continuous continuous_const) hw⟩
      (subset_closure hzc))

/-- Extension across a half-space (the one-facet case of `ContDiffOn.exists_contDiffOn_extension`):
a map `C¹` on `P`, which near `z` is the closed half-space `{ℓ ≤ c}` with `z` on its boundary,
agrees on `P` near `z` with a map `C¹` on a neighbourhood of `z`, whose derivative at `z` is the
derivative of `h` within `P`. -/
lemma exists_contDiffOn_eqOn_of_eventuallyEq_halfSpace {P : Set E} {z : E}
    {ℓ : E →L[ℝ] ℝ} {c : ℝ} (hℓ : ℓ ≠ 0) (hz : P =ᶠ[𝓝 z] {y | ℓ y ≤ c}) (hzc : ℓ z = c)
    {h : E → F} (hh : ContDiffOn ℝ 1 h P) {L : E →L[ℝ] F} (hd : HasFDerivWithinAt h L P z) :
    ∃ V ∈ 𝓝 z, ∃ H : E → F, ContDiffOn ℝ 1 H V ∧ EqOn H h (P ∩ V) ∧ HasFDerivAt H L z := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hz.mem_iff
  have hf : ContDiffOn ℝ (1 : ℕ) (fun y ↦ h (y + z)) ({y | ∀ j : Fin 1, 0 ≤ (-ℓ) y} ∩ ball 0 r) :=
    hh.comp ((contDiff_id.add contDiff_const).contDiffOn) fun y hy ↦ (hball (y + z) (by
      simpa [mem_ball, dist_eq_norm] using hy.2)).2 (by
        simpa [map_add, hzc, ← sub_nonneg] using hy.1 0)
  obtain ⟨V₀, hV₀, G, hG, hGf⟩ := hf.exists_contDiffOn_extension isOpen_ball (x₀ := 0)
    ⟨fun _ ↦ by simp, mem_ball_self hr⟩
  have hcz : Continuous fun y : E ↦ y - z := continuous_id.sub continuous_const
  have hVz : (fun y ↦ y - z) ⁻¹' V₀ ∈ 𝓝 z := hcz.continuousAt.preimage_mem_nhds (by simpa using hV₀)
  have hHV : ContDiffOn ℝ 1 (fun y ↦ G (y - z)) ((fun y ↦ y - z) ⁻¹' V₀) :=
    hG.comp ((contDiff_id.sub contDiff_const).contDiffOn) fun y hy ↦ hy
  have heq : EqOn (fun y ↦ G (y - z)) h (P ∩ ((fun y ↦ y - z) ⁻¹' V₀ ∩ ball z r)) :=
    fun y hy ↦ by
      refine (hGf ⟨fun _ ↦ ?_, hy.2.1⟩).trans ?_
      · simpa [map_sub, hzc] using (hball y hy.2.2).1 hy.1
      · simp
  have hzP : z ∈ P := (hball z (mem_ball_self hr)).2 hzc.le
  have hVn : (fun y ↦ y - z) ⁻¹' V₀ ∩ ball z r ∈ 𝓝 z := inter_mem hVz (ball_mem_nhds z hr)
  have hHd : HasFDerivAt (fun y ↦ G (y - z)) (fderiv ℝ (fun y ↦ G (y - z)) z) z :=
    ((hHV.contDiffAt hVz).differentiableAt one_ne_zero).hasFDerivAt
  have hD' : HasFDerivWithinAt h (fderiv ℝ (fun y ↦ G (y - z)) z) P z :=
    hHd.hasFDerivWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2
      (Filter.mem_of_superset hVn fun y hy hyP ↦ (heq ⟨hyP, hy⟩).symm))
      (heq ⟨hzP, mem_of_mem_nhds hVn⟩).symm
  refine ⟨_, hVn, fun y ↦ G (y - z), hHV.mono inter_subset_left, heq, ?_⟩
  rw [(uniqueDiffWithinAt_of_eventuallyEq_halfSpace hℓ hz hzc.le).eq hd hD']
  exact hHd

/-- The image of a half-space germ is straightened by a local inverse: if `P` is near `z` the
closed half-space `{ℓ ≤ c}` with `z` on its boundary, and `h`, `C¹` on `P` with invertible
derivative `L` within `P` at `z`, is injective on `P` with `invFunOn h P` continuous within
`h '' P` at `h z`, a map `φ`, `C¹` and injective near `h z` with derivative `L⁻¹` there and
`φ (h z) = z`, carries the germ of `h '' P` at `h z` onto that of `{ℓ ≤ c}` at `z`. -/
lemma exists_map_nhdsWithin_image_eq_halfSpace [CompleteSpace E] {P : Set E} {z : E}
    {ℓ : E →L[ℝ] ℝ} {c : ℝ} (hℓ : ℓ ≠ 0) (hz : P =ᶠ[𝓝 z] {y | ℓ y ≤ c}) (hzc : ℓ z = c)
    {h : E → F} (hh : ContDiffOn ℝ 1 h P) {L : E ≃L[ℝ] F}
    (hd : HasFDerivWithinAt h (L : E →L[ℝ] F) P z) (hi : InjOn h P)
    (hhe : ContinuousWithinAt (invFunOn h P) (h '' P) (h z)) :
    ∃ U ∈ 𝓝 (h z), ∃ φ : F → E, ContDiffOn ℝ 1 φ U ∧ InjOn φ U ∧
      HasFDerivAt φ (L.symm : F →L[ℝ] E) (h z) ∧ φ (h z) = z ∧
      map φ (𝓝[h '' P] (h z)) = 𝓝[{y | ℓ y ≤ c}] z := by
  obtain ⟨V, hV, H, hHV, hHeq, hHd⟩ :=
    exists_contDiffOn_eqOn_of_eventuallyEq_halfSpace hℓ hz hzc hh hd
  have hzP : z ∈ P := (hz.mem_iff.self_of_nhds).2 hzc.le
  have hHz : H z = h z := hHeq ⟨hzP, mem_of_mem_nhds hV⟩
  have hHc : ContDiffAt ℝ 1 H z := hHV.contDiffAt hV
  have hs : HasStrictFDerivAt H (L : E →L[ℝ] F) z := hHc.hasStrictFDerivAt hHd one_ne_zero
  set Φ := hs.toOpenPartialHomeomorph H with hΦ
  set φ := ContDiffAt.localInverse hHc hHd one_ne_zero with hφdef
  have hφc : ∀ᶠ y in 𝓝 (H z), ContDiffAt ℝ 1 φ y :=
    (ContDiffAt.to_localInverse hHc hHd one_ne_zero).eventually (by simp)
  rw [← hHz]
  refine ⟨Φ.target ∩ {y | ContDiffAt ℝ 1 φ y},
    inter_mem (Φ.open_target.mem_nhds hs.image_mem_toOpenPartialHomeomorph_target) hφc,
    φ, fun y (hy : y ∈ Φ.target ∧ ContDiffAt ℝ 1 φ y) ↦ hy.2.contDiffWithinAt,
    Φ.symm.injOn.mono inter_subset_left,
    hs.to_localInverse.hasFDerivAt, ContDiffAt.localInverse_apply_image hHc hHd one_ne_zero, ?_⟩
  rw [hHz]
  rw [nhdsWithin_image_eq_map_of_continuousWithinAt_invFunOn hzP hi
    (hh.continuousOn.continuousWithinAt hzP) hhe, map_map,
    ← nhdsWithin_eq_iff_eventuallyEqSet.2 hz]
  refine (map_congr (eventually_nhdsWithin_iff.2 ?_)).trans map_id
  filter_upwards [hV, Φ.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source] with y hyV hyΦ
    hyP
  rw [comp_apply, ← hHeq ⟨hyP, hyV⟩]
  exact Φ.left_inv hyΦ

/-- Outward directions at the image of a flat boundary point: under the hypotheses of
`exists_map_nhdsWithin_image_eq_halfSpace`, a direction `u` whose nearby rays from `h z` leave
`h '' P` has `ℓ (L⁻¹ u) > 0`. -/
lemma pos_of_eventually_notMem_image [CompleteSpace E] {P : Set E} {z : E}
    {ℓ : E →L[ℝ] ℝ} {c : ℝ} (hℓ : ℓ ≠ 0) (hz : P =ᶠ[𝓝 z] {y | ℓ y ≤ c}) (hzc : ℓ z = c)
    {h : E → F} (hh : ContDiffOn ℝ 1 h P) {L : E ≃L[ℝ] F}
    (hd : HasFDerivWithinAt h (L : E →L[ℝ] F) P z) (hi : InjOn h P)
    (hhe : ContinuousWithinAt (invFunOn h P) (h '' P) (h z)) {u : F}
    (hu : ∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), h z + t • v ∉ h '' P) : 0 < ℓ (L.symm u) := by
  obtain ⟨U, hU, φ, hφ, hφi, hφd, hφz, hmap⟩ :=
    exists_map_nhdsWithin_image_eq_halfSpace hℓ hz hzc hh hd hi hhe
  have hpre : h '' P =ᶠ[𝓝 (h z)] φ ⁻¹' {y | ℓ y ≤ c} :=
    hφi.eventuallyEq_preimage_of_map_nhdsWithin_eq hU hφd.continuousAt (by rw [hφz]; exact hmap)
  by_contra hle
  obtain ⟨w, hw⟩ : ∃ w, ℓ w ≠ 0 := not_forall.1 fun h0 ↦ hℓ (ContinuousLinearMap.ext h0)
  have hw1 : ℓ ((ℓ w)⁻¹ • w) = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  have hline : Tendsto (fun s : ℝ ↦ u - s • L ((ℓ w)⁻¹ • w)) (𝓝[>] 0) (𝓝 u) := by
    simpa using ((by fun_prop : Continuous fun s : ℝ ↦ u - s • L ((ℓ w)⁻¹ • w)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  obtain ⟨s, hsu, hs⟩ := (hline.eventually hu |>.and self_mem_nhdsWithin).exists
  set v := u - s • L ((ℓ w)⁻¹ • w)
  have hv : ℓ (L.symm v) < 0 := by
    simp only [v, map_sub, map_smul, ContinuousLinearEquiv.symm_apply_apply, hw1, smul_eq_mul,
      mul_one]
    linarith [not_lt.1 hle, (hs : (0 : ℝ) < s)]
  have ha : HasDerivAt (fun t : ℝ ↦ h z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (h z)
  have hg : HasDerivAt (fun t : ℝ ↦ ℓ (φ (h z + t • v))) (ℓ (L.symm v)) 0 :=
    ℓ.hasFDerivAt.comp_hasDerivAt 0 (hφd.comp_hasDerivAt_of_eq 0 ha (by simp))
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), ℓ (φ (h z + t • v)) < c := by
    filter_upwards [hg.tendsto_slope_zero_right.eventually (gt_mem_nhds hv),
      self_mem_nhdsWithin] with t ht htpos
    simp only [zero_add, zero_smul, add_zero, hφz, hzc, smul_eq_mul] at ht
    exact lt_of_not_ge fun hge ↦
      (not_lt.2 (mul_nonneg (inv_pos.2 (htpos : (0 : ℝ) < t)).le (sub_nonneg.2 hge))) ht
  have hray : Tendsto (fun t : ℝ ↦ h z + t • v) (𝓝[>] 0) (𝓝 (h z)) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ ↦ h z + t • v).tendsto 0).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((hsu.and hneg).and (hray.eventually hpre.mem_iff)).exists
  exact ht1 (ht3.2 (le_of_lt ht2))

end Image
