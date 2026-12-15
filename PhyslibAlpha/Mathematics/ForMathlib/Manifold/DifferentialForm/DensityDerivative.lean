/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.DensityPositivity
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.VolumeDensity

/-!
# Differentiating the density integral under a parameter

This file proves that `Manifold.densityIntegral` is homogeneous and differentiates it along a real
parameter: for a family `ρ s` of densities with dominated increments and a pointwise derivative
`ρ'` at `s₀`, `d/ds ∫ ρ s = ∫ ρ'` at `s₀`.

## i. Overview

It also proves that continuous functions of compact
support are integrable against the volume density of a continuous field of bilinear forms.

* `Module.Density.deriv`: the derivative of a one-parameter family of densities, a density.

**Implementation notes**

The proofs go through dominated convergence for the density integral
(`Manifold.densityIntegrable_and_tendsto_densityIntegral`) along every sequence tending to `s₀`.
The domination is asked at every point and frame, not almost everywhere.

## ii. Key results

* `Manifold.densityIntegral_const_smul`: `∫ c • ρ = c • ∫ ρ`.
* `Manifold.apply_eq_abs_det_smul_apply_finBasis`,
  `Manifold.exists_forall_apply_eq_smul_chartDensity`: a density is read on
  any frame from the model basis, and from the chart frame in any chart, with a factor independent
  of the density.
* `Manifold.densityIntegrable_mul_volumeDensity`: on a Hausdorff manifold, a function of compact
  support is integrable against the volume density of a field of bilinear forms, both continuous
  at the points of the support.
* `Manifold.DensityIntegrable.of_norm_le`: a density measurable in every chart and dominated by an
  integrable one is integrable.
* `Manifold.densityIntegrable_and_hasDerivAt_densityIntegral`: differentiation under the density
  integral, for densities `ρ s` integrable near `s₀` with `‖ρ s - ρ s₀‖ ≤ C |s - s₀| ‖ρ₀‖`, `ρ₀`
  integrable, and a pointwise derivative off a chart-null set;
  `Manifold.densityIntegrable_and_hasDerivAt_densityIntegral_of_aestronglyMeasurable` asks instead
  measurability in every chart near `s₀` and integrability at `s₀`, as Mathlib's
  `hasDerivAt_integral_of_dominated_loc_of_lip`.

## iii. Table of contents

- A. Differentiating the density integral under a parameter
- B. Homogeneity
- C. Reading a density on the model basis
- D. Continuous functions against a volume density
- E. Integrability under domination
- F. Differentiation under the integral

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.DensityPositivity`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.VolumeDensity`
-/

/-!
## A. Differentiating the density integral under a parameter
-/

open Set MeasureTheory Module Function Filter
open scoped Manifold Topology

public section

section Family

variable {K 𝕜 V W ι : Type*} [CommRing K] [NontriviallyNormedField 𝕜] {χ : MulChar K 𝕜}
  [AddCommGroup V] [Module K V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The derivative at `s₀` of a one-parameter family of densities, read frame by frame: a density,
since `d/ds` commutes with the scaling by `χ (det L)` (`deriv_fun_const_smul_field`). Where a
frame reading is not differentiable it is `0`, as `deriv`. -/
@[expose] noncomputable def Module.Density.deriv (ρ : 𝕜 → Module.Density χ V W ι) (s₀ : 𝕜) :
    Module.Density χ V W ι where
  toFun b := _root_.deriv (fun s ↦ ρ s b) s₀
  map_comp' L b := by
    simp only [Module.Density.map_comp]
    exact deriv_fun_const_smul_field _ _
  map_eq_zero_of_not_basis' b hb := by
    simp only [Module.Density.map_eq_zero_of_not_basis _ hb, deriv_const]

@[simp]
lemma Module.Density.deriv_apply (ρ : 𝕜 → Module.Density χ V W ι) (s₀ : 𝕜) (b : ι → V) :
    Module.Density.deriv ρ s₀ b = _root_.deriv (fun s ↦ ρ s b) s₀ :=
  rfl

end Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} [Fact (finrank ℝ E = n)]

/-!
## B. Homogeneity
-/

/-- A scalar multiple of an integrable density is integrable: the same chart partition serves. -/
lemma Manifold.DensityIntegrable.const_smul
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ) (c : ℝ) : Manifold.DensityIntegrable I (c • ρ) := by
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := hi
  refine ⟨(s, P), hP.mono I (N := ∅) (fun x hx ↦ Or.inl fun h ↦ hx (by simp [h]))
      (fun _ ↦ by simp), fun x hx ↦ (hint x hx).smul c, ?_⟩
  refine (hsum.mul_left ‖c‖).congr fun x ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y ↦ (norm_smul c (Manifold.chartDensity I ρ x y)).symm)

/-- The density integral is homogeneous: `∫ c • ρ = c • ∫ ρ` for a density.
Off integrability both sides vanish. -/
lemma Manifold.densityIntegral_const_smul
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} (c : ℝ) :
    Manifold.densityIntegral I (c • ρ) = c • Manifold.densityIntegral I ρ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_smul, Manifold.densityIntegral_zero]
  by_cases hi : Manifold.DensityIntegrable I ρ
  · obtain ⟨⟨s, P⟩, hP, -, -⟩ := id hi
    have hPc : Manifold.IsChartPartition I s P {x | (c • ρ) x ≠ 0} :=
      hP.mono I (N := ∅) (fun x hx ↦ Or.inl fun h ↦ hx (by simp [h])) (fun _ ↦ by simp)
    rw [Manifold.densityIntegral_eq_tsum I (hi.const_smul I c) hPc,
      Manifold.densityIntegral_eq_tsum I hi hP, ← tsum_const_smul'']
    refine tsum_congr fun x ↦ ?_
    rw [← integral_smul]
    rfl
  · have hci : ¬Manifold.DensityIntegrable I (c • ρ) := fun h ↦ hi (by
      simpa [smul_smul, inv_mul_cancel₀ hc] using h.const_smul I c⁻¹)
    rw [Manifold.densityIntegral, Manifold.densityIntegral, dite_eq_right hi, dite_eq_right hci,
      smul_zero]

/-!
## C. Reading a density on the model basis
-/

omit [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M] in
/-- A density reads `ρ x b = |det L| • ρ x e` for the linear map `L` sending the model basis `e` to
the frame `b`. -/
lemma Manifold.apply_eq_abs_det_smul_apply_finBasis
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} (x : M)
    (b : Fin n → TangentSpace I x) :
    ρ x b = |(LinearMap.toContinuousLinearMap
        ((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).constr ℝ b)).det| •
      ρ x (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) := by
  have hb : ⇑(LinearMap.toContinuousLinearMap
      ((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).constr ℝ b)) ∘
        ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) = b :=
    funext fun i ↦ by simp
  exact (congrArg (ρ x) hb).symm.trans ((ρ x).map_comp_continuousLinearMap _ _)

omit [MeasurableSpace E] [BorelSpace E] in
/-- At a point `x` of the chart at `x₀`, every frame `b` is `L ∘ c` for the chart frame `c`, so
`ρ x b` is `|det L|` times the chart density of `ρ` at the chart image of `x`, for every density,
with `L` depending only on `x` and `b`. -/
lemma Manifold.exists_forall_apply_eq_smul_chartDensity {x₀ x : M}
    (hx : x ∈ (extChartAt I x₀).source) (b : Fin n → TangentSpace I x) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n),
      ρ x b = r • Manifold.chartDensity I ρ x₀ (extChartAt I x₀ x) := by
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  set T := tangentCoordChange I x₀ x x
  set T' := tangentCoordChange I x x₀ x
  set B : E →L[ℝ] E := LinearMap.toContinuousLinearMap (e.constr ℝ b)
  have hTT : ∀ v, T' (T v) = v := fun v ↦
    (tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩).trans
      (tangentCoordChange_self hx)
  have hb : ⇑(B.comp T') ∘ (⇑T ∘ ⇑e) = b := funext fun i ↦ by
    simp only [B, comp_apply, ContinuousLinearMap.comp_apply, hTT,
      LinearMap.coe_toContinuousLinearMap']
    exact e.constr_basis ℝ b i
  refine ⟨|(B.comp T').det|, abs_nonneg _, fun ρ ↦ ?_⟩
  have h1 : ρ x b = |(B.comp T').det| • ρ x (⇑T ∘ ⇑e) :=
    (congrArg (ρ x) hb).symm.trans ((ρ x).map_comp_continuousLinearMap _ _)
  rw [h1]
  unfold Manifold.chartDensity
  rw [(extChartAt I x₀).left_inv hx]

/-!
## D. Continuous functions against a volume density
-/

omit [MeasurableSpace E] [BorelSpace E] in
/-- A function continuous at `x` against the volume density of a field of forms continuous at
`x` has chart density continuous at the centre of the chart at `x`. -/
lemma Manifold.continuousWithinAt_chartDensity_mul_volumeDensity {f : M → ℝ}
    {g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hf : ContinuousAt f x)
    (hg : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun y ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g y)) x) :
    ContinuousWithinAt (Manifold.chartDensity I
      (fun y ↦ f y • Manifold.volumeDensity (n := n) I g y) x) (range I)
      (extChartAt I x x) := by
  have hs : ContinuousWithinAt (extChartAt I x).symm (range I) (extChartAt I x x) :=
    ((continuousOn_extChartAt_symm x).continuousWithinAt (mem_extChartAt_target x)
      ).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x)
  have hf' : ContinuousWithinAt (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) :=
    ContinuousAt.comp_continuousWithinAt (by rwa [extChartAt_to_inv]) hs
  exact hf'.mul (Manifold.continuousWithinAt_chartDensity_volumeDensity I hg)

/-- On a Hausdorff manifold, a function vanishing off a compact `K` and continuous at its points
is integrable against the volume density of a field of bilinear forms continuous at the points
of `K`. -/
lemma Manifold.densityIntegrable_mul_volumeDensity [T2Space M] {f : M → ℝ}
    {g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {K : Set M} (hK : IsCompact K) (hfK : ∀ x ∉ K, f x = 0) (hf : ∀ x ∈ K, ContinuousAt f x)
    (hg : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun y ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g y)) x) :
    Manifold.DensityIntegrable I (fun y ↦ f y • Manifold.volumeDensity (n := n) I g y) :=
  Manifold.densityIntegrable_of_continuousWithinAt I hK
    (fun x hx ↦ by rw [hfK x hx]; exact zero_smul ℝ _)
    fun x hx ↦ Manifold.continuousWithinAt_chartDensity_mul_volumeDensity I (hf x hx) (hg x hx)

/-!
## E. Integrability under domination
-/

omit [NormedSpace ℝ W] in
/-- A density measurable in every chart and dominated by an integrable one is integrable, on the
chart partition of the dominating density. -/
lemma Manifold.DensityIntegrable.of_norm_le [Module ℝ W]
    {ρ ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hρ₀ : Manifold.DensityIntegrable I ρ₀)
    (hm : ∀ x₀, AEStronglyMeasurable (Manifold.chartDensity I ρ x₀)
      ((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar.restrict
        (extChartAt I x₀).target))
    {C : ℝ} (hdom : ∀ x b, ‖ρ x b‖ ≤ C * ‖ρ₀ x b‖) : Manifold.DensityIntegrable I ρ := by
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := hρ₀
  have hz : ∀ x, ρ₀ x = 0 → ∀ b, ρ x b = 0 := fun x hx b ↦
    norm_le_zero_iff.1 ((hdom x b).trans (by rw [hx]; simp))
  have hint' : ∀ x ∈ s, IntegrableOn (Manifold.chartDensity I ρ x)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x)
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := fun x hx ↦
    Integrable.mono' ((hint x hx).norm.const_mul C)
      ((hm x).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      (Eventually.of_forall fun _ ↦ hdom _ _)
  refine ⟨(s, P), hP.mono I (fun x hx ↦ Or.inl fun h0 ↦ hx (Module.Density.ext (hz x h0))) (N := ∅)
    (fun _ ↦ by simp), hint', Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (hsum.mul_left C)⟩
  rw [← integral_const_mul]
  exact integral_mono_ae (hint' x x.2).norm ((hint x x.2).norm.const_mul C)
    (Eventually.of_forall fun _ ↦ hdom _ _)

/-!
## F. Differentiation under the integral
-/

/-- Under the hypotheses of `Manifold.densityIntegrable_and_hasDerivAt_densityIntegral`, `ρ'` is
integrable and, along every sequence tending to `s₀` from either side, the slopes of `∫ ρ s` tend
to `∫ ρ'`: the slopes are densities dominated by `C ‖ρ₀‖` that converge to `ρ'`. -/
lemma Manifold.densityIntegrable_and_tendsto_slope_densityIntegral
    {ρ : ℝ → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {ρ' ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {s₀ : ℝ}
    (hi : ∀ᶠ s in 𝓝 s₀, Manifold.DensityIntegrable I (ρ s))
    (hρ₀ : Manifold.DensityIntegrable I ρ₀) {C : ℝ}
    (hdom : ∀ᶠ s in 𝓝 s₀, ∀ x b, ‖ρ s x b - ρ s₀ x b‖ ≤ C * |s - s₀| * ‖ρ₀ x b‖)
    {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (hderiv : ∀ x ∉ N, ∀ b, HasDerivAt (fun s ↦ ρ s x b) (ρ' x b) s₀)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[≠] s₀)) :
    Manifold.DensityIntegrable I ρ' ∧
      Tendsto (fun m ↦ slope (fun s ↦ Manifold.densityIntegral I (ρ s)) s₀ (u m)) atTop
        (𝓝 (Manifold.densityIntegral I ρ')) := by
  set q : ℝ → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n) :=
    fun s ↦ (s - s₀)⁻¹ • (ρ s - ρ s₀)
  have hi₀ : Manifold.DensityIntegrable I (ρ s₀) := hi.self_of_nhds
  -- On the good set: the slope of the integral is the integral of the slope density.
  set S : Set ℝ := {s | Manifold.DensityIntegrable I (ρ s) ∧
    ∀ x b, ‖ρ s x b - ρ s₀ x b‖ ≤ C * |s - s₀| * ‖ρ₀ x b‖} ∩ {s₀}ᶜ
  have hS : S ∈ 𝓝[≠] s₀ := by
    simp only [S]
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (hi.and hdom)
  have hqi : ∀ s ∈ S, Manifold.DensityIntegrable I (q s) := fun s hs ↦
    ((Manifold.densityIntegrable_sub_and_densityIntegral_sub I hs.1.1 hi₀).1).const_smul I _
  have hqint : ∀ s ∈ S, Manifold.densityIntegral I (q s) =
      slope (fun s ↦ Manifold.densityIntegral I (ρ s)) s₀ s := fun s hs ↦ by
    rw [slope_def_module, Manifold.densityIntegral_const_smul I,
      (Manifold.densityIntegrable_sub_and_densityIntegral_sub I hs.1.1 hi₀).2]
  have hqb : ∀ s ∈ S, ∀ x b, ‖q s x b‖ ≤ C * ‖ρ₀ x b‖ := fun s hs x b ↦ by
    simp only [q, Pi.smul_apply, Pi.sub_apply, Module.Density.smul_apply,
      Module.Density.sub_apply, norm_smul, norm_inv, Real.norm_eq_abs]
    rw [inv_mul_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hs.2))]
    linarith [hs.1.2 x b, mul_comm C |s - s₀|, mul_assoc (|s - s₀|) C ‖ρ₀ x b‖,
      mul_assoc C |s - s₀| ‖ρ₀ x b‖]
  -- Along the sequence, from the index where it enters the good set.
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hu.eventually hS)
  set v : ℕ → ℝ := fun m ↦ u (m + m₀)
  have hv : ∀ m, v m ∈ S := fun m ↦ hm₀ _ (Nat.le_add_left _ _)
  have hvt : Tendsto v atTop (𝓝[≠] s₀) := (tendsto_add_atTop_iff_nat m₀).2 hu
  obtain ⟨hint, hlim⟩ := Manifold.densityIntegrable_and_tendsto_densityIntegral I
    (ρ := fun m ↦ q (v m)) (fun m ↦ hqi _ (hv m)) hρ₀
    (fun m ↦ hqb _ (hv m)) hN fun x hx b ↦
      ((hasDerivAt_iff_tendsto_slope.1 (hderiv x hx b)).comp hvt).congr fun m ↦ by
        simp [q, slope_def_module, Module.Density.smul_apply, Module.Density.sub_apply]
  exact ⟨hint, (tendsto_add_atTop_iff_nat m₀).1 (hlim.congr fun m ↦ hqint _ (hv m))⟩

/-- Differentiation under the density integral: densities `ρ s`, integrable
for `s` near `s₀`, whose increments are dominated, `‖ρ s - ρ s₀‖ ≤ C |s - s₀| ‖ρ₀‖` with `ρ₀`
integrable, and which have pointwise derivative `ρ'` at `s₀` off a chart-null set, have an
integrable derivative density, and `d/ds ∫ ρ s = ∫ ρ'` at `s₀`. -/
lemma Manifold.densityIntegrable_and_hasDerivAt_densityIntegral
    {ρ : ℝ → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {ρ' ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {s₀ : ℝ}
    (hi : ∀ᶠ s in 𝓝 s₀, Manifold.DensityIntegrable I (ρ s))
    (hρ₀ : Manifold.DensityIntegrable I ρ₀) {C : ℝ}
    (hdom : ∀ᶠ s in 𝓝 s₀, ∀ x b, ‖ρ s x b - ρ s₀ x b‖ ≤ C * |s - s₀| * ‖ρ₀ x b‖)
    {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (hderiv : ∀ x ∉ N, ∀ b, HasDerivAt (fun s ↦ ρ s x b) (ρ' x b) s₀) :
    Manifold.DensityIntegrable I ρ' ∧
      HasDerivAt (fun s ↦ Manifold.densityIntegral I (ρ s))
        (Manifold.densityIntegral I ρ') s₀ := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[≠] s₀)
  exact ⟨(Manifold.densityIntegrable_and_tendsto_slope_densityIntegral I hi hρ₀ hdom hN
    hderiv hu).1, hasDerivAt_iff_tendsto_slope.2 (tendsto_iff_seq_tendsto.2 fun _ hu ↦
      (Manifold.densityIntegrable_and_tendsto_slope_densityIntegral I hi hρ₀ hdom hN
        hderiv hu).2)⟩

/-- Differentiation under the density integral, as
`Manifold.densityIntegrable_and_hasDerivAt_densityIntegral` with integrability of `ρ s` near `s₀`
weakened to measurability in every chart near `s₀` and integrability at `s₀`, the hypotheses of
`hasDerivAt_integral_of_dominated_loc_of_lip`: the domination makes `ρ s - ρ s₀` integrable. -/
lemma Manifold.densityIntegrable_and_hasDerivAt_densityIntegral_of_aestronglyMeasurable
    {ρ : ℝ → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {ρ' ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {s₀ : ℝ}
    (hm : ∀ᶠ s in 𝓝 s₀, ∀ x₀, AEStronglyMeasurable (Manifold.chartDensity I (ρ s) x₀)
      ((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar.restrict
        (extChartAt I x₀).target))
    (hi₀ : Manifold.DensityIntegrable I (ρ s₀)) (hρ₀ : Manifold.DensityIntegrable I ρ₀) {C : ℝ}
    (hdom : ∀ᶠ s in 𝓝 s₀, ∀ x b, ‖ρ s x b - ρ s₀ x b‖ ≤ C * |s - s₀| * ‖ρ₀ x b‖)
    {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (hderiv : ∀ x ∉ N, ∀ b, HasDerivAt (fun s ↦ ρ s x b) (ρ' x b) s₀) :
    Manifold.DensityIntegrable I ρ' ∧
      HasDerivAt (fun s ↦ Manifold.densityIntegral I (ρ s))
        (Manifold.densityIntegral I ρ') s₀ :=
  Manifold.densityIntegrable_and_hasDerivAt_densityIntegral I
    ((hm.and hdom).mono fun s hs ↦ by
      rw [← sub_add_cancel (ρ s) (ρ s₀)]
      exact (Manifold.densityIntegrable_add_and_densityIntegral_add I
        (hρ₀.of_norm_le I (ρ := ρ s - ρ s₀) (fun x₀ ↦ (hs.1 x₀).sub (hm.self_of_nhds x₀))
          hs.2) hi₀).1)
    hρ₀ hdom hN hderiv
