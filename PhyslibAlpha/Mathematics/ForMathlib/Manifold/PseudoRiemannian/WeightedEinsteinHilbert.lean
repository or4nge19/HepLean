/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EinsteinHilbert
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.ScalarCurvatureAdjoint

/-!
# The first variation of the weighted Einstein–Hilbert integral

Let `g` be a `C²` pseudo-Riemannian metric of any signature on a boundaryless `C³` manifold `M` of
dimension `k + 1`, `Λ` a constant, `φ` a `C²` weight with no support condition, and `dvol` the
volume density `Manifold.volumeDensity`.

## i. Overview

Along `gₛ = g + s h` and `φₛ = φ + s ψ`, with `h` a
symmetric `C²` field of bilinear forms and `ψ` a continuous function, both vanishing off a compact
set, we prove
`d/ds ∫ (φₛ (scal_{gₛ} - 2Λ) dvol_{gₛ} - φ (scal_g - 2Λ) dvol_g) = ∫ ψ (scal - 2Λ) dvol_g
  - ∫ ⟨h, φ G + (Δ φ + Λ φ) g - Hess φ⟩_g dvol_g` at `s = 0`,
with `G` the Einstein tensor and no condition on `φ` or `g` at infinity; the same formula is the
variation of `∫ φₛ (scal_{gₛ} - 2Λ) dvol_{gₛ}` when `φ (scal - 2Λ) dvol_g` is integrable. For
`φ = 1`, `ψ = 0` and `Λ = 0` it is Hilbert's variation
(`IsPseudoLeviCivitaConnection.hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity`). In
dimension two `G = 0`, and the operator is the dilaton operator of Jackiw–Teitelboim gravity.

The file also proves the first variations of the relative volume and of a relative
inverse-metric Lagrangian, which need only continuous data and hold on manifolds with corners,
and a criterion for differentiating a density integral under the integral sign from chart bounds.

**Implementation notes**

As for Hilbert's variation, the chart readout of the integrand has increments `O(|s|) √|det G|`
near `(0, z₀)`, which lets the derivative pass under the density integral; Green's formula for
the linearized scalar curvature
(`densityIntegrable_and_densityIntegral_mul_divergence_sub_laplacian_mul_volumeDensity`) then moves
the two derivatives onto `φ`, `∫ φ (div div h - Δ tr_g h) = ∫ ⟨h, Hess φ - (Δ φ) g⟩`. The
relative volume and Lagrangian variations ask no derivative of the metric or of `h` and no
boundarylessness: their chart readouts are `C¹` functions of `s` and of continuous coefficients.

## ii. Key results

* `PseudoRiemannian.densityIntegrable_and_hasDerivAt_densityIntegral_of_chartDensity_sub_le`:
  `d/ds ∫ ρ s = ∫ ρ'` at `s = 0` for densities `ρ s` equal to `ρ 0` off a compact set, from chart
  bounds `O(|s|)` on the increments, on manifolds with corners;
  `densityIntegrable_and_hasDerivAt_densityIntegral_of_contDiffAt_chartDensity` for `C¹` chart
  readouts.
* `PseudoRiemannian.contDiffAt_chartDensity_mul_volumeDensity_family`: the chart readout of
  `f_p dvol_{g p}` is `C^m` in `(p, z)` when those of `f_p` and `g p` are.
* `PseudoRiemannian.hasDerivAt_densityIntegral_sub_inverse_flatEquiv_add_smul_mul_volumeDensity`:
  the first variation of a relative inverse-metric Lagrangian,
  `d/ds ∫ ((½ (g + s h)⁻¹(α, α) + c) dvol_{g + s h} - (½ ⟪♯α, ♯α⟫ + c) dvol_g)
  = -½ ∫ ⟨h, α ⊗ α - (½ ⟪♯α, ♯α⟫ + c) g⟩_g dvol_g` at `s = 0`.
* `PseudoRiemannian.hasDerivAt_densityIntegral_sub_mul_volumeDensity_add_smul`: the first
  variation of the relative weighted volume, `d/ds ∫ f (dvol_{g + s h} - dvol_g) = ∫ ½ f tr_g h
  dvol_g`; `hasDerivAt_densityIntegral_mul_volumeDensity_add_smul` for `∫ f dvol_{g + s h}` when
  `f dvol_g` is integrable.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.continuous_scalarCurvature`: the scalar
  curvature of a `C³` metric is continuous.

In the namespace `CovariantDerivative.IsPseudoLeviCivitaConnection`:

* `hasDerivAt_densityIntegral_sub_add_mul_mul_scalarCurvature_sub_mul_volumeDensity_of_two`: the
  first variation of the relative weighted integral.
* `hasDerivAt_densityIntegral_add_mul_mul_scalarCurvature_sub_mul_volumeDensity_of_two`,
  `hasDerivAt_densityIntegral_add_mul_mul_scalarCurvature_sub_mul_volumeDensity`: the first
  variation of the weighted integral itself, when it is integrable (`C²` and `C³`).

## iii. Table of contents

- A. The volume and the cosmological integrand in a chart
- B. The first variation of an inverse-metric Lagrangian
- C. The weighted volume

## iv. References

* D. Hilbert, *Die Grundlagen der Physik (Erste Mitteilung)*, Göttinger Nachrichten (1915).
-/

open Bundle Set Filter Module PseudoInnerProductSpace ContinuousLinearMap CovariantDerivative
open scoped Manifold Topology ContDiff

public section

namespace PseudoRiemannian

/-!
## A. The volume and the cosmological integrand in a chart
-/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The chart volume of a linear family is `C¹`: for fields of forms `G`, `H` of class `C¹` at
`z₁` and `G z₁ + s₁ H z₁` invertible, `(s, z) ↦ √|det (G + s H)(z)|` (Gram determinant on any
basis `e`) is `C¹` at `(s₁, z₁)`. -/
lemma contDiffAt_sqrt_abs_det_add_smul {G Hf : E → E →L[ℝ] E →L[ℝ] ℝ} {s₁ : ℝ} {z₁ : E}
    (hG : ContDiffAt ℝ 1 G z₁) (hH : ContDiffAt ℝ 1 Hf z₁)
    (hinv : (G z₁ + s₁ • Hf z₁).IsInvertible) {n : ℕ} (e : Basis (Fin n) ℝ E) :
    ContDiffAt ℝ 1 (fun p : ℝ × E ↦
      √|(Matrix.of fun i j ↦ (G p.2 + p.1 • Hf p.2) (e i) (e j)).det|) (s₁, z₁) := by
  have hGp := contDiffAt_add_smul_family (s₁ := s₁) hG hH
  have hd : ContDiffAt ℝ 1 (fun p : ℝ × E ↦
      (Matrix.of fun i j ↦ (G p.2 + p.1 • Hf p.2) (e i) (e j)).det) (s₁, z₁) := by
    rw [← contDiffWithinAt_univ]
    exact ContDiffWithinAt.matrix_det fun i j ↦ ((hGp.clm_apply
      contDiffAt_const).clm_apply contDiffAt_const).contDiffWithinAt
  have hd0 : (Matrix.of fun i j ↦ (G z₁ + s₁ • Hf z₁) (e i) (e j)).det ≠ 0 :=
    (ContinuousLinearMap.det_gram_ne_zero_iff e).2 hinv
  have h2 := (hd.norm ℝ hd0).sqrt (norm_ne_zero_iff.2 hd0)
  simp only [Real.norm_eq_abs] at h2
  exact h2

/-- The cosmological Einstein–Hilbert integrand of a linear family in a chart is `C¹`: for
fields of forms `G`, `H` of class `C³` on an open set `U`, `G z₁ + s₁ H z₁` invertible and a
constant `c`, `(s, z) ↦ (scal(G + s H)(z) - c) · √|det (G + s H)(z)|` is `C¹` at `(s₁, z₁)`. -/
lemma contDiffAt_scalarCurvatureInChart_sub_mul_sqrt_abs_det_add_smul
    {G Hf : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ 3 G U)
    (hH : ContDiffOn ℝ 3 Hf U) {s₁ : ℝ} {z₁ : E} (hz₁ : z₁ ∈ U)
    (hinv : (G z₁ + s₁ • Hf z₁).IsInvertible) (c : ℝ) {n : ℕ} (e : Basis (Fin n) ℝ E) :
    ContDiffAt ℝ 1 (fun p : ℝ × E ↦
      (scalarCurvatureInChart (fun z ↦ G z + p.1 • Hf z) p.2 - c) *
        √|(Matrix.of fun i j ↦ (G p.2 + p.1 • Hf p.2) (e i) (e j)).det|) (s₁, z₁) := by
  have h1 := contDiffAt_scalarCurvatureInChart_mul_sqrt_abs_det_add_smul hU hG hH hz₁ hinv e
  have h2 := contDiffAt_sqrt_abs_det_add_smul (((hG.contDiffAt (hU.mem_nhds hz₁)).of_le
    (by norm_num))) ((hH.contDiffAt (hU.mem_nhds hz₁)).of_le (by norm_num)) hinv e
  refine (h1.sub (h2.const_smul c)).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
  simp only [smul_eq_mul]
  ring

/-- Metric traces of families are smooth in coordinates: for families of forms `G`, `A` of
class `C^m` at `y₀` with `G y₀` invertible, `tr (G⁻¹ A)` and `tr (G⁻¹ A G⁻¹ Aᵀ)` (the readouts of
`tr_g h` and `|h|²_g`, `metricTrace_eq_trace_inChart`, `metricNormSq_eq_trace_inChart`) are `C^m`
at `y₀`: inversion is smooth on invertible maps. -/
lemma contDiffAt_trace_inverse_comp_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G A : P → E →L[ℝ] E →L[ℝ] ℝ} {y₀ : P} {m : ℕ∞ω} (hG : ContDiffAt ℝ m G y₀)
    (hA : ContDiffAt ℝ m A y₀) (hinv : (G y₀).IsInvertible) :
    ContDiffAt ℝ m (fun y ↦ LinearMap.trace ℝ E (((G y).inverse).comp (A y)).toLinearMap) y₀ ∧
      ContDiffAt ℝ m (fun y ↦ LinearMap.trace ℝ E
        ((((G y).inverse).comp (A y)).comp (((G y).inverse).comp (A y).flip)).toLinearMap) y₀ := by
  set traceCLM' : (E →L[ℝ] E) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ)
  have hI := hinv.contDiffAt_map_inverse.comp y₀ hG
  have hB : ContDiffAt ℝ m (fun y ↦ ((G y).inverse).comp (A y)) y₀ := hI.clm_comp hA
  have hAf : ContDiffAt ℝ m (fun y ↦ (A y).flip) y₀ := by
    rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro w
    rw [contDiffWithinAt_clm_apply]
    intro v
    simpa only [ContinuousLinearMap.flip_apply] using
      ((hA.clm_apply contDiffAt_const).clm_apply contDiffAt_const).contDiffWithinAt
  exact ⟨traceCLM'.contDiff.contDiffAt.comp y₀ hB,
    traceCLM'.contDiff.contDiffAt.comp y₀ (hB.clm_comp (hI.clm_comp hAf))⟩

/-- Bilinear forms on the model space. -/
local notation "𝔅" => E →L[ℝ] E →L[ℝ] ℝ

/-- The scalar-field density is `C¹` in the coefficients: for `G₀` invertible,
`(s, G, H, K, c) ↦ (½ tr ((G + s H)⁻¹ ∘ K) + c) √|det (G + s H)|` is `C¹` at `(0, G₀, H₀, K₀, c₀)`:
inversion is smooth at invertible maps, and `|det|` is smooth away from `0`. -/
lemma contDiffAt_trace_inverse_add_smul_comp_mul_sqrt_abs_det {n : ℕ} (e : Basis (Fin n) ℝ E)
    {q₀ : 𝔅 × 𝔅 × 𝔅 × ℝ} (hinv : q₀.1.IsInvertible) :
    ContDiffAt ℝ 1 (fun p : ℝ × (𝔅 × 𝔅 × 𝔅 × ℝ) ↦
      (2⁻¹ * LinearMap.trace ℝ E (((p.2.1 + p.1 • p.2.2.1).inverse).comp p.2.2.2.1).toLinearMap +
        p.2.2.2.2) * √|(Matrix.of fun i j ↦ (p.2.1 + p.1 • p.2.2.1) (e i) (e j)).det|) (0, q₀) := by
  have hG : ContDiffAt ℝ 1 (fun p : ℝ × (𝔅 × 𝔅 × 𝔅 × ℝ) ↦ p.2.1 + p.1 • p.2.2.1) (0, q₀) :=
    contDiffAt_add_smul_family (G := fun q : 𝔅 × 𝔅 × 𝔅 × ℝ ↦ q.1)
      (Hf := fun q : 𝔅 × 𝔅 × 𝔅 × ℝ ↦ q.2.1) contDiffAt_fst (contDiffAt_fst.comp _ contDiffAt_snd)
  have h00 : q₀.1 + (0 : ℝ) • q₀.2.1 = q₀.1 := by
    ext v w
    simp
  have hinv0 : (q₀.1 + (0 : ℝ) • q₀.2.1).IsInvertible := by rwa [h00]
  have htr := (contDiffAt_trace_inverse_comp_family hG (A := fun p ↦ p.2.2.2.1)
    (by fun_prop) hinv0).1
  have hd : ContDiffAt ℝ 1 (fun p : ℝ × (𝔅 × 𝔅 × 𝔅 × ℝ) ↦
      (Matrix.of fun i j ↦ (p.2.1 + p.1 • p.2.2.1) (e i) (e j)).det) (0, q₀) := by
    rw [← contDiffWithinAt_univ]
    exact ContDiffWithinAt.matrix_det fun i j ↦
      ((hG.clm_apply contDiffAt_const).clm_apply contDiffAt_const).contDiffWithinAt
  have hd0 : (Matrix.of fun i j ↦ (q₀.1 + (0 : ℝ) • q₀.2.1) (e i) (e j)).det ≠ 0 :=
    (ContinuousLinearMap.det_gram_ne_zero_iff e).2 hinv0
  have h2 := (hd.norm ℝ hd0).sqrt (norm_ne_zero_iff.2 hd0)
  simp only [Real.norm_eq_abs] at h2
  exact ((htr.const_smul (2⁻¹ : ℝ)).add (contDiffAt_snd.snd.snd.snd)).mul h2

end Chart

section VolumeChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The volume density of a field of forms in a chart: on the chart target its chart density
is `√|det g_c|`, `g_c = formInChart x₀ g` on the model basis; no symmetry or nondegeneracy. -/
lemma chartDensity_volumeDensity_eq_formInChart {n : ℕ} [Fact (finrank ℝ E = n)]
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    Manifold.chartDensity I (Manifold.volumeDensity (n := n) I g) x₀ z =
      √|(Matrix.of fun i j ↦ formInChart x₀ g z
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) j)).det| := by
  have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa using (extChartAt I x₀).map_target hz
  have h := formInChart_apply (h := g) hy
  rw [(extChartAt I x₀).right_inv hz] at h
  simp only [Manifold.chartDensity, Manifold.volumeDensity_apply, h,
    TangentBundle.symmL_trivializationAt_eq_core hy]
  rfl

end VolumeChart

section ChartFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : ℕ} [Fact (finrank ℝ E = n)]

/-- Weighted volume densities of families have smooth chart readouts: for fields of forms
`g p` and weights `f p` whose readouts in the chart at `x₀` are `G (p, ·)` and `F (p, ·)` near
`(p₀, φ x₀)`, with `G`, `F` of class `C^m` there and `G (p₀, φ x₀)` invertible, the chart density
of `f p dvol_{g p}`, `F (p, z) √|det G (p, z)|`, is `C^m` in `(p, z)` at `(p₀, φ x₀)`. -/
lemma contDiffAt_chartDensity_mul_volumeDensity_family [I.Boundaryless] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (g : P → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (f : P → M → ℝ)
    {G : P × E → E →L[ℝ] E →L[ℝ] ℝ} {F : P × E → ℝ} {p₀ : P} {x₀ : M} {m : ℕ∞ω}
    (hG : ContDiffAt ℝ m G (p₀, extChartAt I x₀ x₀))
    (hinv : (G (p₀, extChartAt I x₀ x₀)).IsInvertible)
    (hF : ContDiffAt ℝ m F (p₀, extChartAt I x₀ x₀))
    (hgG : ∀ᶠ y in 𝓝 (p₀, extChartAt I x₀ x₀), formInChart x₀ (g y.1) y.2 = G y)
    (hfF : ∀ᶠ y in 𝓝 (p₀, extChartAt I x₀ x₀), f y.1 ((extChartAt I x₀).symm y.2) = F y) :
    ContDiffAt ℝ m (fun y : P × E ↦ Manifold.chartDensity I
      (fun x ↦ f y.1 x • Manifold.volumeDensity (n := n) I (g y.1) x) x₀ y.2)
      (p₀, extChartAt I x₀ x₀) := by
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  have hd : ContDiffAt ℝ m (fun y ↦ (Matrix.of fun i j ↦ G y (e i) (e j)).det)
      (p₀, extChartAt I x₀ x₀) := by
    rw [← contDiffWithinAt_univ]
    exact ContDiffWithinAt.matrix_det fun i j ↦
      ((hG.clm_apply contDiffAt_const).clm_apply contDiffAt_const).contDiffWithinAt
  have hd0 : (Matrix.of fun i j ↦ G (p₀, extChartAt I x₀ x₀) (e i) (e j)).det ≠ 0 :=
    (ContinuousLinearMap.det_gram_ne_zero_iff e).2 hinv
  have h2 := (hd.norm ℝ hd0).sqrt (norm_ne_zero_iff.2 hd0)
  simp only [Real.norm_eq_abs] at h2
  have hT : ∀ᶠ y : P × E in 𝓝 (p₀, extChartAt I x₀ x₀), y.2 ∈ (extChartAt I x₀).target :=
    continuousAt_snd.preimage_mem_nhds
      ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
  refine (hF.mul h2).congr_of_eventuallyEq ?_
  filter_upwards [hT, hgG, hfF] with y hy hyG hyF
  change f y.1 _ * Manifold.chartDensity I (Manifold.volumeDensity (n := n) I (g y.1)) x₀ y.2 = _
  rw [chartDensity_volumeDensity_eq_formInChart _ hy, hyG, hyF]

end ChartFamily

section DensityFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  {n : ℕ} [Fact (finrank ℝ E = n)]

/-- The volume density of the metric instance. -/
local notation "dvol" => Manifold.volumeDensity (n := n) I
  (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] in
/-- Chart bounds on increments give volume bounds: if the readouts in the chart at `x₀` of
densities `ρ s` have increments `O(|s|)` near `(0, φ x₀)` (within the model
range), then `‖ρ s - ρ 0‖ ≤ C |s| dvol_g` near `x₀` for `s` near `0`, the volume density being
that of a continuous metric `g`. -/
lemma exists_mem_nhds_norm_sub_le_mul_volumeDensity
    {ρ : ℝ → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n)} {x₀ : M} {C : ℝ}
    (hC : ∀ᶠ p : ℝ × E in 𝓝 0 ×ˢ 𝓝[range I] (extChartAt I x₀ x₀),
      ‖Manifold.chartDensity I (ρ p.1) x₀ p.2 - Manifold.chartDensity I (ρ 0) x₀ p.2‖ ≤
        C * |p.1|) :
    ∃ C' : ℝ, ∃ V ∈ 𝓝 x₀, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ V, ∀ b,
      ‖ρ s x b - ρ 0 x b‖ ≤ C' * |s| * dvol x b := by
  set D : E → ℝ := Manifold.chartDensity I dvol x₀ with hD
  have hD0 : 0 < D (extChartAt I x₀ x₀) := by
    rw [hD, chartDensity_volumeDensity_eq_formInChart _ (mem_extChartAt_target x₀)]
    exact Real.sqrt_pos.2 (abs_pos.2 ((ContinuousLinearMap.det_gram_ne_zero_iff _).2
      (isInvertible_metricInChart (I := I) (mem_extChartAt_target x₀))))
  have hDc : ContinuousAt (fun x ↦ D (extChartAt I x₀ x)) x₀ :=
    ((Manifold.continuousWithinAt_chartDensity_volumeDensity (n := n) I
      (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt).comp
      (continuousAt_extChartAt x₀).continuousWithinAt
      (fun x hx ↦ extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hx))
      ).continuousAt (extChartAt_source_mem_nhds x₀)
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := Filter.eventually_prod_iff.1 hC
  refine ⟨2 * C / D (extChartAt I x₀ x₀),
    ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' {z | pb z}) ∩
      {x | D (extChartAt I x₀ x₀) / 2 < D (extChartAt I x₀ x)},
    inter_mem (inter_mem (extChartAt_source_mem_nhds x₀)
      (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (mem_extChartAt_source x₀) hpb))
      (hDc.eventually (eventually_gt_nhds (half_lt_self hD0))), ?_⟩
  filter_upwards [hpa] with s hs x hx b
  obtain ⟨⟨hxs, hxb⟩, hxD⟩ := hx
  rw [Set.mem_ofPred_eq] at hxD
  obtain ⟨r, hr0, hr⟩ := Manifold.exists_forall_apply_eq_smul_chartDensity I (W := ℝ) hxs b
  rw [hr (ρ s), hr (ρ 0), hr dvol,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg hr0]
  calc r * ‖Manifold.chartDensity I (ρ s) x₀ (extChartAt I x₀ x) -
        Manifold.chartDensity I (ρ 0) x₀ (extChartAt I x₀ x)‖
      ≤ r * (C * |s|) := mul_le_mul_of_nonneg_left (hP hs hxb) hr0
    _ ≤ r * (C * |s|) * (2 / D (extChartAt I x₀ x₀) * D (extChartAt I x₀ x)) :=
        le_mul_of_one_le_right (mul_nonneg hr0 ((norm_nonneg _).trans (hP hs hxb)))
          (by rw [div_mul_eq_mul_div, le_div_iff₀ hD0]; linarith)
    _ = 2 * C / D (extChartAt I x₀ x₀) * |s| * (r * D (extChartAt I x₀ x)) := by ring

/-- Differentiation under the density integral from chart bounds: densities `ρ s`,
equal to `ρ 0` off a compact `K`, with `ρ 0` integrable, chart-continuous at the
points of `K` for `s` near `0`, whose readouts in the chart at each `x₀ ∈ K` have increments
`O(|s|)` near `(0, φ x₀)` within the model range, and with pointwise derivative `ρ'`, have an
integrable `ρ'` and `d/ds ∫ ρ s = ∫ ρ'` at `s = 0`. A continuous metric supplies the dominating
density and compactness the uniform constant
(`Manifold.densityIntegrable_and_hasDerivAt_densityIntegral`). No differentiability of the
readouts in the chart coordinate is asked, and the manifold may have corners. -/
lemma densityIntegrable_and_hasDerivAt_densityIntegral_of_chartDensity_sub_le
    {ρ : ℝ → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n)}
    {K : Set M} (hK : IsCompact K) (hoff : ∀ s, ∀ x ∉ K, ρ s x = ρ 0 x)
    (hi : Manifold.DensityIntegrable I (ρ 0))
    (hc : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ K,
      ContinuousWithinAt (Manifold.chartDensity I (ρ s) x) (range I) (extChartAt I x x))
    (hC : ∀ x₀ ∈ K, ∃ C : ℝ, ∀ᶠ p : ℝ × E in 𝓝 0 ×ˢ 𝓝[range I] (extChartAt I x₀ x₀),
      ‖Manifold.chartDensity I (ρ p.1) x₀ p.2 - Manifold.chartDensity I (ρ 0) x₀ p.2‖ ≤
        C * |p.1|)
    {ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n)}
    (hderiv : ∀ x b, HasDerivAt (fun s ↦ ρ s x b) (ρ' x b) 0) :
    Manifold.DensityIntegrable I ρ' ∧
      HasDerivAt (fun s ↦ Manifold.densityIntegral I (ρ s)) (Manifold.densityIntegral I ρ') 0 := by
  -- Integrability near `0`: the increments are compactly supported and chart-continuous.
  have hi' : ∀ᶠ s in 𝓝 (0 : ℝ), Manifold.DensityIntegrable I (ρ s) := by
    filter_upwards [hc] with s hs
    rw [← add_sub_cancel (ρ 0) (ρ s)]
    exact (Manifold.densityIntegrable_add_and_densityIntegral_add I hi
      (Manifold.densityIntegrable_of_continuousWithinAt I (ρ := ρ s - ρ 0) hK
        (fun x hx ↦ by rw [Pi.sub_apply, hoff s x hx, sub_self])
        fun x hx ↦ (hs x hx).sub (hc.self_of_nhds x hx))).1
  -- Compactness: one constant, and a dominating density `χ dvol_g`, `χ = 1` on `K`.
  choose! C V hV hCV using fun x₀ hx₀ ↦
    exists_mem_nhds_norm_sub_le_mul_volumeDensity (hC x₀ hx₀).choose_spec
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover V hV
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨χ, hχK, -, hχc, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  have hρ₀ : Manifold.DensityIntegrable I (fun x ↦ χ x • dvol x) :=
    Manifold.densityIntegrable_mul_volumeDensity I hχc.isCompact
      (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx) (fun _ _ ↦ χ.continuous.continuousAt)
      fun _ _ ↦ (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  have hρ₀K : ∀ x ∈ K, ∀ b, ‖χ x * dvol x b‖ = dvol x b := fun x hx b ↦ by
    rw [hχK hx, Pi.one_apply, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Manifold.volumeDensity_nonneg I _ x b)]
  have hCt : ∀ x₀ ∈ t, C x₀ ≤ ∑ x₀ ∈ t, |C x₀| := fun x₀ hx₀ ↦
    (le_abs_self _).trans (Finset.single_le_sum (f := fun x₀ ↦ |C x₀|)
      (fun _ _ ↦ abs_nonneg _) hx₀)
  have hC0 : 0 ≤ ∑ x₀ ∈ t, |C x₀| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hdom : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x b,
      ‖ρ s x b - ρ 0 x b‖ ≤ (∑ x₀ ∈ t, |C x₀|) * |s - 0| * ‖χ x * dvol x b‖ := by
    filter_upwards [(t.eventually_all).2 fun x₀ hx₀ ↦ hCV x₀ (htK x₀ hx₀)] with s hs x b
    rw [sub_zero]
    by_cases hx : x ∈ K
    · obtain ⟨x₀, hx₀t, hxV⟩ := mem_iUnion₂.1 (hcover hx)
      rw [hρ₀K x hx b]
      exact (hs x₀ hx₀t x hxV b).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hCt x₀ hx₀t) (abs_nonneg _))
        (Manifold.volumeDensity_nonneg I _ x b))
    · rw [hoff s x hx, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hC0 (abs_nonneg _)) (norm_nonneg _)
  exact Manifold.densityIntegrable_and_hasDerivAt_densityIntegral I hi' hρ₀ hdom
    (N := ∅) (fun _ ↦ by simp) fun x _ b ↦ hderiv x b

/-- Differentiation under the density integral for `C¹` chart readouts: densities `ρ s`,
equal to `ρ 0` off a compact `K`, with `ρ 0` integrable, chart-continuous at the
points of `K` for `s` near `0`, and whose chart readouts `(s, z) ↦ chartDensity (ρ s) x₀ z` are
`C¹` at `(0, φ x₀)` for every `x₀ ∈ K`, have an integrable pointwise derivative and
`d/ds ∫ ρ s = ∫ ∂ₛ ρ s` at `s = 0`: the readout increments are `O(|s|)`
(`ContDiffAt.exists_eventually_norm_comp_sub_le`), and
`densityIntegrable_and_hasDerivAt_densityIntegral_of_chartDensity_sub_le` applies. -/
lemma densityIntegrable_and_hasDerivAt_densityIntegral_of_contDiffAt_chartDensity
    {ρ : ℝ → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n)}
    {K : Set M} (hK : IsCompact K) (hoff : ∀ s, ∀ x ∉ K, ρ s x = ρ 0 x)
    (hi : Manifold.DensityIntegrable I (ρ 0))
    (hc : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ K,
      ContinuousWithinAt (Manifold.chartDensity I (ρ s) x) (range I) (extChartAt I x x))
    (hC : ∀ x₀ ∈ K, ContDiffAt ℝ 1 (fun p : ℝ × E ↦ Manifold.chartDensity I (ρ p.1) x₀ p.2)
      (0, extChartAt I x₀ x₀)) :
    Manifold.DensityIntegrable I (fun x ↦ Module.Density.deriv (fun s ↦ ρ s x) 0) ∧
      HasDerivAt (fun s ↦ Manifold.densityIntegral I (ρ s))
        (Manifold.densityIntegral I fun x ↦ Module.Density.deriv (fun s ↦ ρ s x) 0) 0 := by
  have hdiff (x : M) (b : Fin n → TangentSpace I x) :
      DifferentiableAt ℝ (fun s ↦ ρ s x b) 0 := by
    by_cases hx : x ∈ K
    · obtain ⟨r, -, hr⟩ := Manifold.exists_forall_apply_eq_smul_chartDensity I (W := ℝ)
        (mem_extChartAt_source (I := I) x) b
      rw [funext fun s ↦ hr (ρ s)]
      exact (((hC x hx).differentiableAt one_ne_zero).comp (0 : ℝ)
        (by fun_prop : DifferentiableAt ℝ (fun s : ℝ ↦ ((s, extChartAt I x x) : ℝ × E)) 0)
        ).const_smul r
    · rw [funext fun s ↦ DFunLike.congr_fun (hoff s x hx) b]
      exact differentiableAt_const _
  exact densityIntegrable_and_hasDerivAt_densityIntegral_of_chartDensity_sub_le hK hoff hi hc
    (fun x₀ hx₀ ↦ (hC x₀ hx₀).exists_eventually_norm_comp_sub_le
      (tendsto_id'.2 nhdsWithin_le_nhds))
    fun x b ↦ (hdiff x b).hasDerivAt

end DensityFamily

/-!
## B. The first variation of an inverse-metric Lagrangian
-/

section LagrangianDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- Local notation for a covector field, seen as a section of `T*M`. -/
local notation "TC% " α => fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (α y)

/-- The inverse of a perturbed metric on a continuous covector field is continuous, near
`s = 0`: for continuous `h` and `α`, `y ↦ α ((g + s h)⁻¹ α)` is continuous at `y` for `(s, y)` near
`(0, x₀)`. In the chart at `x₀` it is `tr ((G + s h_c)⁻¹ ∘ (α ⊗ α)_c)`, and `G + s h_c` stays
invertible. -/
lemma eventually_continuousAt_apply_inverse_flatEquiv_add_smul
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% h))
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 0 (TC% α))
    (x₀ : M) :
    ∀ᶠ p : ℝ × M in 𝓝 (0, x₀), ContinuousAt
      (fun y ↦ α y ((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + p.1 • h y).inverse (α y))) p.2 := by
  have : IsManifold I (0 + 1) M := by rw [zero_add]; infer_instance
  have hG : ContinuousOn (metricInChart I x₀) (extChartAt I x₀).target :=
    (contDiffOn_metricInChart (n := 0) x₀).continuousOn
  have hH : ContinuousOn (formInChart x₀ h) (extChartAt I x₀).target :=
    (contDiffOn_formInChart (n := 0) hh.contMDiffOn).continuousOn
  have hK : ContinuousOn (formInChart x₀ fun y ↦ (α y).smulRight (α y))
      (extChartAt I x₀).target :=
    (contDiffOn_formInChart (n := 0) fun y _ ↦
      ((hα y).smulRight_bundle (hα y)).contMDiffWithinAt).continuousOn
  have hc (F : E → E →L[ℝ] E →L[ℝ] ℝ) (hF : ContinuousOn F (extChartAt I x₀).target) :
      ContinuousAt (fun y ↦ F (extChartAt I x₀ y)) x₀ :=
    ((hF _ (mem_extChartAt_target x₀)).comp (continuousAt_extChartAt x₀).continuousWithinAt
      (extChartAt I x₀).mapsTo).continuousAt (extChartAt_source_mem_nhds x₀)
  have hadd (s₁ : ℝ) (q₁ : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)) :
      ContinuousAt (fun p : ℝ × ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)) ↦
        p.2.1 + p.1 • p.2.2) (s₁, q₁) :=
    (contDiffAt_add_smul_family (n := 0)
      (G := fun q : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) ↦ q.1) (Hf := fun q ↦ q.2)
      contDiffAt_fst contDiffAt_snd).continuousAt
  have hA := (hadd 0 (metricInChart I x₀ (extChartAt I x₀ x₀),
    formInChart x₀ h (extChartAt I x₀ x₀))).comp_of_eq (continuousAt_fst.prodMk
      (((hc _ hG).comp (x := ((0 : ℝ), x₀)) continuousAt_snd).prodMk
        ((hc _ hH).comp (x := ((0 : ℝ), x₀)) continuousAt_snd))) rfl
  dsimp only [Function.comp_def] at hA
  have hA0 : metricInChart I x₀ (extChartAt I x₀ x₀) +
      (0 : ℝ) • formInChart x₀ h (extChartAt I x₀ x₀) =
        metricInChart I x₀ (extChartAt I x₀ x₀) := by
    ext v w
    simp
  have hinv0 : (metricInChart I x₀ (extChartAt I x₀ x₀) +
      (0 : ℝ) • formInChart x₀ h (extChartAt I x₀ x₀)).IsInvertible := by
    rw [hA0]
    exact isInvertible_metricInChart (mem_extChartAt_target x₀)
  filter_upwards [hA.eventually hinv0.eventually_nhds_of_finiteDimensional,
    continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) x₀)] with p hp hps
  have hz : extChartAt I x₀ p.2 ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hps
  have hGH := (hadd p.1 (metricInChart I x₀ (extChartAt I x₀ p.2),
    formInChart x₀ h (extChartAt I x₀ p.2))).comp_continuousWithinAt_of_eq
      (continuousWithinAt_const.prodMk ((hG _ hz).prodMk (hH _ hz))) rfl
  dsimp only [Function.comp_def] at hGH
  have hF : ContinuousWithinAt (fun z ↦ LinearMap.trace ℝ E
      (((metricInChart I x₀ z + p.1 • formInChart x₀ h z).inverse).comp
        (formInChart x₀ (fun y ↦ (α y).smulRight (α y)) z)).toLinearMap)
      (extChartAt I x₀).target (extChartAt I x₀ p.2) :=
    continuous_trace.continuousAt.comp_continuousWithinAt
      ((hp.continuousAt_inverse_of_finiteDimensional.comp_continuousWithinAt_of_eq hGH
        rfl).clm_comp (hK _ hz))
  refine ((hF.comp (continuousAt_extChartAt' hps).continuousWithinAt (extChartAt I x₀).mapsTo
    ).continuousAt (extChartAt_source_mem_nhds' hps)).congr ?_
  filter_upwards [extChartAt_source_mem_nhds' hps] with y hy
  rw [Function.comp_apply, ← formInChart_flatEquiv_add_smul]
  exact (apply_inverse_apply_eq_trace_inChart _ α (by simpa using hy)).symm

variable {n : ℕ} [Fact (finrank ℝ E = n)]

omit [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)] in
/-- The scalar-field Lagrangian density in a chart: on the chart target, the readout of
`(½ (g + s h)⁻¹(α, α) + c) dvol_{g + s h}` is
`(½ tr ((G + s h_c)⁻¹ ∘ (α ⊗ α)_c) + c) √|det (G + s h_c)|` on the model basis. -/
lemma chartDensity_inverse_flatEquiv_add_smul_mul_volumeDensity
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (c : M → ℝ) (s : ℝ) {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    Manifold.chartDensity I (fun x ↦ (2⁻¹ *
      α x ((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse (α x)) + c x) •
        Manifold.volumeDensity (n := n) I
          (fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x) x₀ z =
      (2⁻¹ * LinearMap.trace ℝ E (((metricInChart I x₀ z + s • formInChart x₀ h z).inverse).comp
          (formInChart x₀ (fun y ↦ (α y).smulRight (α y)) z)).toLinearMap +
        c ((extChartAt I x₀).symm z)) *
        √|(Matrix.of fun i j ↦ (metricInChart I x₀ z + s • formInChart x₀ h z)
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) j)).det| := by
  have h1 := apply_inverse_apply_eq_trace_inChart
    (fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) α (x := (extChartAt I x₀).symm z)
    (by simpa using (extChartAt I x₀).map_target hz)
  rw [(extChartAt I x₀).right_inv hz, formInChart_flatEquiv_add_smul] at h1
  have h2 := chartDensity_volumeDensity_eq_formInChart (n := n) (fun y ↦
    ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm : TangentSpace I y →L[ℝ]
      TangentSpace I y →L[ℝ] ℝ) + s • h y) hz
  rw [formInChart_flatEquiv_add_smul] at h2
  unfold Manifold.chartDensity at h2 ⊢
  beta_reduce
  rw [Module.Density.smul_apply, smul_eq_mul, h2, h1]

/-- Chart increments of the scalar-field Lagrangian density are `O(|s|)`: for continuous
`h`, `α`, `c` and a continuous metric, the readouts in the chart at `x₀` of
`(½ (g + s h)⁻¹(α, α) + c) dvol_{g + s h}` move by at most `C |s|` near `(0, φ x₀)`. The readout
is a `C¹` function of `s` and of the continuous coefficients `(G, h_c, (α ⊗ α)_c, c)`
(`contDiffAt_trace_inverse_add_smul_comp_mul_sqrt_abs_det`). -/
lemma exists_eventually_norm_chartDensity_inverse_flatEquiv_add_smul_sub_le
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% h))
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 0 (TC% α))
    {c : M → ℝ} (hc : Continuous c) (x₀ : M) :
    ∃ C : ℝ, ∀ᶠ p : ℝ × E in 𝓝 0 ×ˢ 𝓝[range I] (extChartAt I x₀ x₀),
      ‖Manifold.chartDensity I (fun x ↦ (2⁻¹ *
        α x ((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + p.1 • h x).inverse (α x)) + c x) •
          Manifold.volumeDensity (n := n) I
            (fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
            TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + p.1 • h y) x) x₀ p.2 -
        Manifold.chartDensity I (fun x ↦ (2⁻¹ *
          α x ((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + (0 : ℝ) • h x).inverse (α x)) + c x) •
          Manifold.volumeDensity (n := n) I
            (fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
            TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + (0 : ℝ) • h y) x) x₀ p.2‖ ≤
        C * |p.1| := by
  have : IsManifold I (0 + 1) M := by rw [zero_add]; infer_instance
  have ht : (extChartAt I x₀).target ∈ 𝓝[range I] (extChartAt I x₀ x₀) :=
    extChartAt_target_mem_nhdsWithin x₀
  have hz₀ : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
  have hu : ContinuousWithinAt (fun z ↦ (metricInChart I x₀ z, formInChart x₀ h z,
      formInChart x₀ (fun y ↦ (α y).smulRight (α y)) z, c ((extChartAt I x₀).symm z)))
      (range I) (extChartAt I x₀ x₀) :=
    (((contDiffOn_metricInChart (n := 0) x₀).continuousOn _ hz₀).mono_of_mem_nhdsWithin ht).prodMk
      ((((contDiffOn_formInChart (n := 0) hh.contMDiffOn).continuousOn _ hz₀).mono_of_mem_nhdsWithin
        ht).prodMk ((((contDiffOn_formInChart (n := 0) fun y _ ↦
          ((hα y).smulRight_bundle (hα y)).contMDiffWithinAt).continuousOn _ hz₀
          ).mono_of_mem_nhdsWithin ht).prodMk
            (hc.continuousAt.comp (continuousAt_extChartAt_symm x₀)).continuousWithinAt))
  obtain ⟨C, hC⟩ := ContDiffAt.exists_eventually_norm_comp_sub_le
    (contDiffAt_trace_inverse_add_smul_comp_mul_sqrt_abs_det
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) (isInvertible_metricInChart hz₀)) hu
  refine ⟨C, ?_⟩
  filter_upwards [hC, prod_mem_prod univ_mem ht] with p hp hpt
  rw [chartDensity_inverse_flatEquiv_add_smul_mul_volumeDensity h α c _ hpt.2,
    chartDensity_inverse_flatEquiv_add_smul_mul_volumeDensity h α c _ hpt.2]
  exact hp

/-- The volume density of the metric instance. -/
local notation "dvol" => Manifold.volumeDensity (n := n) I
  (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))

omit [IsManifold I 1 M] [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)] in
/-- The first variation of the scalar-field Lagrangian density at a point, on every frame:
`d/ds (½ (g + s h)⁻¹(α, α) + c) dvol_{g + s h} = -½ ⟨h, α ⊗ α - (½ ⟪♯α, ♯α⟫ + c) g⟩_g dvol_g` at
`s = 0` (`hasDerivAt_inverse_flatEquiv_add_smul_mul_sqrt_abs_det_gram` on the model basis, and
the `|det|` law of the volume density). -/
lemma hasDerivAt_inverse_flatEquiv_add_smul_mul_volumeDensity
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (c : M → ℝ) (x : M) (b : Fin n → E) :
    HasDerivAt (fun s : ℝ ↦ (2⁻¹ * α x
      ((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse (α x)) + c x) *
        Manifold.volumeDensity (n := n) I
          (fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x b)
      (-(2⁻¹ * metricInner (h x) ((α x).smulRight (α x) -
          ((pseudoInner ℝ (sharpL (TangentSpace I x) (α x)) (sharpL (TangentSpace I x) (α x)) / 2 +
            c x) • PseudoInnerProductSpace.pseudoInnerSL :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) * dvol x b)) 0 := by
  let e : Basis (Fin n) ℝ (TangentSpace I x) := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  have hv (g : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :
      Manifold.volumeDensity (n := n) I g x b =
        |(LinearMap.toContinuousLinearMap
          ((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).constr ℝ b)).det| *
          √|(Matrix.of fun i j ↦ g x (e i) (e j)).det| :=
    (Manifold.apply_eq_abs_det_smul_apply_finBasis I (ρ := Manifold.volumeDensity (n := n) I g) x
      b).trans (congrArg (_ • ·) (Manifold.volumeDensity_apply I g x ⇑e))
  have hgram : √|(Matrix.of fun i j ↦ pseudoInner ℝ (e i) (e j) : Matrix (Fin n) (Fin n) ℝ).det| =
      √|(Matrix.of fun i j ↦ (PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (e i) (e j)).det| := by
    congr 3
  refine (((hasDerivAt_inverse_flatEquiv_add_smul_mul_sqrt_abs_det_gram e (h x) (α x)
    (c x)).const_mul |(LinearMap.toContinuousLinearMap
      ((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).constr ℝ b)).det|).congr_deriv
      ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  · rw [hv, ← hgram]
    ring
  · beta_reduce
    rw [hv]
    ring

variable [T2Space M] [MeasurableSpace E] [BorelSpace E]

/-- The first variation of a relative inverse-metric Lagrangian, in every dimension and
signature, on manifolds with corners, with no integrability at infinity: for a continuous metric
`g`, a continuous covector field `α`, a continuous function `c` and a continuous field of forms `h`
vanishing off a compact set, `d/ds ∫ ((½ (g + s h)⁻¹(α, α) + c) dvol_{g + s h} -
(½ ⟪♯α, ♯α⟫ + c) dvol_g) = -½ ∫ ⟨h, α ⊗ α - (½ ⟪♯α, ♯α⟫ + c) g⟩_g dvol_g` at `s = 0`. The
integrand moves only on the compact set, by `O(|s|) dvol_g`
(`exists_eventually_norm_chartDensity_inverse_flatEquiv_add_smul_sub_le`); differentiation under
the integral (`densityIntegrable_and_hasDerivAt_densityIntegral_of_chartDensity_sub_le`) reduces
it to the pointwise variation (`hasDerivAt_inverse_flatEquiv_add_smul_mul_volumeDensity`). With
`α = 0` it is the variation of the relative weighted volume
(`hasDerivAt_densityIntegral_sub_mul_volumeDensity_add_smul`), with `α = dφ`, `c = V(φ)` that of
the scalar-field action (`hasDerivAt_scalarFieldAction`). -/
lemma hasDerivAt_densityIntegral_sub_inverse_flatEquiv_add_smul_mul_volumeDensity
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% h))
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 0 (TC% α))
    {c : M → ℝ} (hc : Continuous c) :
    HasDerivAt (fun s : ℝ ↦ Manifold.densityIntegral I (fun x ↦
        (2⁻¹ * α x ((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse (α x)) + c x) •
            Manifold.volumeDensity (n := n) I
              (fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
              TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x -
          (2⁻¹ * pseudoInner ℝ (sharpL (TangentSpace I x) (α x)) (sharpL (TangentSpace I x) (α x)) +
            c x) • dvol x))
      (-(2⁻¹ * Manifold.densityIntegral I (fun x ↦ (metricInner (h x) ((α x).smulRight (α x) -
        ((pseudoInner ℝ (sharpL (TangentSpace I x) (α x)) (sharpL (TangentSpace I x) (α x)) / 2 +
          c x) • PseudoInnerProductSpace.pseudoInnerSL :
            TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) • dvol x))) 0 := by
  have hsα : ContMDiff I I.tangent 0 (T% fun y ↦ sharpL (TangentSpace I y) (α y)) :=
    fun x ↦ (hα x).sharpL_bundle
  have hbg : Continuous fun x ↦
      2⁻¹ * pseudoInner ℝ (sharpL (TangentSpace I x) (α x)) (sharpL (TangentSpace I x) (α x)) +
        c x :=
    (continuous_const.mul (hsα.pseudoInner_bundle hsα).continuous).add hc
  have hsec (s : ℝ) : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (TB% fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) :=
    ((contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).add_section
      (hh.const_smul_section (a := s))).congr fun y ↦ by
        simp only [coe_flatEquiv, Pi.add_apply, Pi.smul_apply]
  have hgK : ∀ x ∉ K, ∀ s : ℝ, ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x =
      (PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :=
    fun x hx s ↦ by
      rw [hhK x hx]
      ext a d
      rw [add_apply, add_apply, smul_apply, zero_apply, smul_apply, zero_apply, smul_eq_mul,
        mul_zero, add_zero]
  set ρ : ℝ → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n) := fun s x ↦
    (2⁻¹ * α x ((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse (α x)) + c x) •
        Manifold.volumeDensity (n := n) I
          (fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x -
      (2⁻¹ * pseudoInner ℝ (sharpL (TangentSpace I x) (α x)) (sharpL (TangentSpace I x) (α x)) +
        c x) • dvol x with hρ
  set ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n) := fun x ↦
    -((2⁻¹ * metricInner (h x) ((α x).smulRight (α x) -
        ((pseudoInner ℝ (sharpL (TangentSpace I x) (α x)) (sharpL (TangentSpace I x) (α x)) / 2 +
          c x) •
          PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
            • dvol x) with hρ'
  have hoff : ∀ s, ∀ x ∉ K, ρ s x = ρ 0 x := fun s x hx ↦ by
    simp only [hρ, Manifold.volumeDensity, hgK x hx]
  have hρ0 : ρ 0 = 0 := by
    funext x
    simp only [hρ, flatEquiv_add_zero_smul, inverse_flatEquiv]
    simp only [coe_flatEquiv, pseudoInner_sharpL_left, sub_self, Pi.zero_apply]
  have hi : Manifold.DensityIntegrable I (ρ 0) := by
    rw [hρ0]
    exact Manifold.densityIntegrable_zero I
  have hq : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ K, ContinuousAt (fun y ↦ α y
      ((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm : TangentSpace I y →L[ℝ]
        TangentSpace I y →L[ℝ] ℝ) +
        s • h y).inverse (α y))) y :=
    hK.eventually_forall_of_forall_eventually fun x₀ _ ↦
      eventually_continuousAt_apply_inverse_flatEquiv_add_smul hh hα x₀
  have hcs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ K,
      ContinuousWithinAt (Manifold.chartDensity I (ρ s) x) (range I) (extChartAt I x x) :=
    hq.mono fun s hs x hx ↦
      (Manifold.continuousWithinAt_chartDensity_mul_volumeDensity I
        ((continuousAt_const.mul (hs x hx)).add hc.continuousAt) (hsec s x)).sub
        (Manifold.continuousWithinAt_chartDensity_mul_volumeDensity I hbg.continuousAt
          (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt)
  have hC : ∀ x₀ ∈ K, ∃ C : ℝ, ∀ᶠ p : ℝ × E in 𝓝 0 ×ˢ 𝓝[range I] (extChartAt I x₀ x₀),
      ‖Manifold.chartDensity I (ρ p.1) x₀ p.2 - Manifold.chartDensity I (ρ 0) x₀ p.2‖ ≤
        C * |p.1| := fun x₀ _ ↦
    (exists_eventually_norm_chartDensity_inverse_flatEquiv_add_smul_sub_le hh hα hc x₀).imp
      fun C hC ↦ hC.mono fun p hp ↦
        (le_of_eq (congrArg norm (sub_sub_sub_cancel_right _ _ _))).trans hp
  obtain ⟨-, hD⟩ := densityIntegrable_and_hasDerivAt_densityIntegral_of_chartDensity_sub_le
    hK hoff hi hcs hC (ρ' := ρ') fun x b ↦
      (hasDerivAt_inverse_flatEquiv_add_smul_mul_volumeDensity h α c x b).sub_const _
  refine hD.congr_deriv ?_
  rw [← neg_mul, ← smul_eq_mul (-2⁻¹ : ℝ) (Manifold.densityIntegral I _),
    ← Manifold.densityIntegral_const_smul I]
  congr 1
  funext x
  ext b
  simp only [hρ', Pi.smul_apply, Module.Density.neg_apply, Module.Density.smul_apply, smul_eq_mul]
  ring

end LagrangianDensity

/-!
## C. The weighted volume
-/

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]

local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- The first variation of the relative weighted volume, in every signature, with no
orientation and no integrability of `f dvol_g`, on manifolds with corners: for a continuous metric
`g`, a continuous weight `f` and a continuous field of forms `h` vanishing off a compact set,
`d/ds ∫ f (dvol_{g + s h} - dvol_g) = ∫ ½ f tr_g h dvol_g` at `s = 0`. The case `α = 0` of
`hasDerivAt_densityIntegral_sub_inverse_flatEquiv_add_smul_mul_volumeDensity`: the pointwise
derivative is Jacobi's formula (`hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul`). No symmetry of
`h` is used. -/
lemma hasDerivAt_densityIntegral_sub_mul_volumeDensity_add_smul
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% h))
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0) {f : M → ℝ} (hf : Continuous f) :
    HasDerivAt (fun s : ℝ ↦ Manifold.densityIntegral I (fun x ↦ f x •
        Manifold.volumeDensity (n := k + 1) I
          (fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x - f x •
        Manifold.volumeDensity (n := k + 1) I
          (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
          x))
      (Manifold.densityIntegral I (fun x ↦ (2⁻¹ * f x * metricTrace (h x)) •
        Manifold.volumeDensity (n := k + 1) I
          (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
          x)) 0 := by
  have H := hasDerivAt_densityIntegral_sub_inverse_flatEquiv_add_smul_mul_volumeDensity
    (n := k + 1) hh hK hhK (contMDiff_zeroSection ℝ fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) hf
  have hz (x : M) : metricInner (h x) ((0 : TangentSpace I x →L[ℝ] ℝ).smulRight
      (0 : TangentSpace I x →L[ℝ] ℝ)) = 0 := by
    simp
  refine (H.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · beta_reduce
    congr 1
    funext x
    rw [zero_apply, map_zero, pseudoInner_zero_left, mul_zero, zero_add]
  · rw [← neg_mul, ← smul_eq_mul (-2⁻¹ : ℝ) (Manifold.densityIntegral I _),
      ← Manifold.densityIntegral_const_smul I]
    congr 1
    funext x
    simp only [Pi.smul_apply, smul_smul]
    congr 1
    rw [metricInner_sub_right, metricInner_smul_right, metricInner_pseudoInnerSL, hz, map_zero,
      pseudoInner_zero_left]
    ring

/-- The first variation of the weighted volume, in every signature and with no orientation:
for a continuous metric `g`, a continuous weight `f` with `f dvol_g` integrable and a continuous
field of forms `h` vanishing off a compact set, `d/ds ∫ f dvol_{g + s h} = ∫ ½ f tr_g h dvol_g` at
`s = 0`: the relative variation (`hasDerivAt_densityIntegral_sub_mul_volumeDensity_add_smul`) plus
the constant `∫ f dvol_g`, the increments being integrable
(`Manifold.densityIntegrable_mul_volumeDensity_sub_mul_volumeDensity`). No symmetry of `h` is used.
-/
lemma hasDerivAt_densityIntegral_mul_volumeDensity_add_smul
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% h))
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0) {f : M → ℝ} (hf : Continuous f)
    (hint : Manifold.DensityIntegrable I (fun x ↦ f x •
      Manifold.volumeDensity (n := k + 1) I (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
        x)) :
    HasDerivAt (fun s : ℝ ↦ Manifold.densityIntegral I (fun x ↦ f x •
        Manifold.volumeDensity (n := k + 1) I
          (fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x))
      (Manifold.densityIntegral I (fun x ↦ (2⁻¹ * f x * metricTrace (h x)) •
        Manifold.volumeDensity (n := k + 1) I
          (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
          x)) 0 := by
  refine ((hasDerivAt_densityIntegral_sub_mul_volumeDensity_add_smul hh hK hhK hf).add_const
    (Manifold.densityIntegral I (fun x ↦ f x • Manifold.volumeDensity (n := k + 1) I
      (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  have hi := Manifold.densityIntegrable_mul_volumeDensity_sub_mul_volumeDensity (k := k) (f := f)
    (f' := f) (g := fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
    (g' := fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) hK
    (fun _ _ ↦ rfl) (fun x hx ↦ by
      ext a b
      simp only [hhK x hx, add_apply, smul_apply, zero_apply, smul_zero, add_zero,
        coe_flatEquiv_apply]
      exact (real_pseudoInnerSL_apply a b).symm)
    (fun _ _ ↦ hf.continuousAt) (fun _ _ ↦ hf.continuousAt)
    (fun x _ ↦ (((contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).add_section
      (hh.const_smul_section (a := s))).congr fun y ↦ by
        simp only [coe_flatEquiv, Pi.add_apply, Pi.smul_apply]) x)
    fun _ _ ↦ (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  rw [← (Manifold.densityIntegrable_add_and_densityIntegral_add I hi hint).2]
  congr 1
  funext x
  simp only [Pi.add_apply, sub_add_cancel]

end Volume

end PseudoRiemannian

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

section IntegralTwo

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]
  {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- The linearized scalar curvature and its formal adjoint are adjoint for the metric
density. Compact support of the variation suffices, with no decay required of the weight.
The metric regularity supplies continuity of Ricci and the divergence theorem. -/
lemma densityIntegral_linearizedScalarCurvature
    (hcov : cov.IsPseudoLeviCivitaConnection) {K : Set M} (hK : IsCompact K)
    (hhK : ∀ x ∉ K, h x = 0)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) :
    let vol := Manifold.volumeDensity (n := k + 1) I
      (fun y : M ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
    let lhs := fun x ↦ (φ x * cov.linearizedScalarCurvature h x) • vol x
    let rhs := fun x ↦ metricInner (h x) (cov.scalarCurvatureAdjoint φ x) • vol x
    Manifold.DensityIntegrable I lhs ∧ Manifold.DensityIntegrable I rhs ∧
      Manifold.densityIntegral I lhs = Manifold.densityIntegral I rhs := by
  let vol := Manifold.volumeDensity (n := k + 1) I
    (fun y : M ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
  have hA : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0 (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
      (((sharpL (TangentSpace I y)).comp (h y)).comp
        ((sharpL (TangentSpace I y)).comp (cov.ricci y)))) univ := by
    refine contMDiffOn_hom_section_of_apply (m := 0) isOpen_univ fun s _ _ σ hσ ↦ ?_
    have hr := (hcov.contMDiff_ricci_of_two.contMDiffOn.clm_bundle_apply hσ).sharpL_bundle
    exact (((hh.of_le zero_le).contMDiffOn.clm_bundle_apply hr).sharpL_bundle)
  have hc : Continuous (fun y ↦ metricInner (h y) (cov.ricci y)) := by
    simp_rw [fun y ↦ metricInner_eq_trace_sharpL (h y)
      (k := cov.ricci y) ⟨hcov.isPseudoMetricCompatible.ricci_symm hcov.torsion y⟩]
    exact (contMDiffOn_univ.mp hA.trace_bundle).continuous
  have hRic : Manifold.DensityIntegrable I
      (fun x ↦ (φ x * metricInner (h x) (cov.ricci x)) • vol x) := by
    refine Manifold.densityIntegrable_mul_volumeDensity I hK (fun x hx ↦ ?_)
      (fun _ _ ↦ (hφ.continuous.mul hc).continuousAt)
      fun _ _ ↦ (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
    rw [hhK x hx, metricInner_zero_left, mul_zero]
  have hL := hcov.densityIntegrable_mul_divergence_sub_laplacian_mul_volumeDensity
    (k := k) hK hhK hh hφ.continuous
  obtain ⟨hR, he⟩ :=
    hcov.densityIntegrable_and_densityIntegral_mul_divergence_sub_laplacian_mul_volumeDensity
      (k := k) hK hhK hh hφ
  obtain ⟨hl, el⟩ := Manifold.densityIntegrable_sub_and_densityIntegral_sub I hL hRic
  obtain ⟨hr, er⟩ := Manifold.densityIntegrable_sub_and_densityIntegral_sub I hR hRic
  have eqL : (fun x ↦ (φ x * cov.linearizedScalarCurvature h x) • vol x) =
      (fun x ↦ (φ x *
        (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
          cov.divergence (gradient I (fun y ↦ metricTrace (h y))) x)) • vol x) -
      (fun x ↦ (φ x * metricInner (h x) (cov.ricci x)) • vol x) := by
    funext x
    ext b
    simp only [Pi.sub_apply, linearizedScalarCurvature, Module.Density.smul_apply,
      Module.Density.sub_apply, smul_eq_mul]
    ring
  have eqR : (fun x ↦ metricInner (h x) (cov.scalarCurvatureAdjoint φ x) • vol x) =
      (fun x ↦ (metricInner (h x) (cov.hessian (trivial I M ℝ) φ x) -
        cov.divergence (gradient I φ) x * metricTrace (h x)) • vol x) -
      (fun x ↦ (φ x * metricInner (h x) (cov.ricci x)) • vol x) := by
    funext x
    ext b
    simp only [Pi.sub_apply, metricInner_scalarCurvatureAdjoint, Module.Density.smul_apply,
      Module.Density.sub_apply, smul_eq_mul,
      hcov.divergence_gradient_eq_laplacian (hφ x).mdifferentiableAt_gradient]
    ring
  rw [he] at el
  exact ⟨eqL.symm ▸ hl, eqR.symm ▸ hr, (congrArg (Manifold.densityIntegral I) eqL).trans
    (el.trans (er.symm.trans (congrArg (Manifold.densityIntegral I) eqR.symm)))⟩

/-- The first variation of the relative weighted Einstein–Hilbert action, in every signature,
with no orientation of `M` and no integrability of the action of `g`: for a `C²` metric `g` on a
boundaryless `C³` manifold, a constant `Λ`, a `C²` weight `φ`, a symmetric `C²` field of forms
`h` and a continuous `ψ`, both vanishing off a compact set, and metrics `gₛ = g + s h` for `s` near
`0` with Levi-Civita connections `∇ˢ`,
`d/ds ∫ ((φ + s ψ)(scal_{gₛ} - 2Λ) dvol_{gₛ} - φ (scal_g - 2Λ) dvol_g) = ∫ ψ (scal - 2Λ) dvol_g
  - ∫ ⟨h, φ G + (Δ φ + Λ φ) g - Hess φ⟩_g dvol_g` at `s = 0`, `G` the Einstein tensor. The
integrand vanishes off the compact set, so it is integrable whatever `φ` and `g` do at infinity.
The pointwise variation is `ψ (scal - 2Λ) + φ (-⟨G, h⟩ + div div h - Δ tr_g h) - Λ φ tr_g h`
(`hasDerivAt_scalarCurvature_mul_volumeDensity`, `hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul`);
differentiation under the integral is dominated as for Hilbert's variation, and Green's formula
(`densityIntegrable_and_densityIntegral_mul_divergence_sub_laplacian_mul_volumeDensity`) moves the
divergences onto `φ`. -/
lemma hasDerivAt_densityIntegral_sub_add_mul_mul_scalarCurvature_sub_mul_volumeDensity_of_two
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h))
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hψ : Continuous ψ)
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0) (hψK : ∀ x ∉ K, ψ x = 0) (Λ : ℝ)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
      ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦ ((φ x + s * ψ x) *
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ)) •
          Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x -
        (φ x * (cov.scalarCurvature x - 2 * Λ)) • Manifold.volumeDensity (n := k + 1) I (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x))
      (Manifold.densityIntegral I (fun x ↦ (ψ x * (cov.scalarCurvature x - 2 * Λ)) •
          Manifold.volumeDensity (n := k + 1) I (fun y ↦
            PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x) -
        Manifold.densityIntegral I (fun x ↦ metricInner (h x) (φ x • cov.einsteinTensor x +
            (((cov.divergence (gradient I φ) x + Λ * φ x) • PseudoInnerProductSpace.pseudoInnerSL :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) -
              cov.hessian (trivial I M ℝ) φ x)) •
          Manifold.volumeDensity (n := k + 1) I (fun y ↦
            PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x)) 0 := by
  classical
  -- `h` is symmetric: `g + s h` is, for some `s ≠ 0`.
  have hsymm : ∀ x a b, h x a b = h x b a := by
    have hgs' : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ x, (gs s).pseudoInner x =
        ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
          TangentSpace I x →L[ℝ] ℝ) +
          s • h x :=
      nhdsWithin_le_nhds hgs
    obtain ⟨s, hs, hs0⟩ := (hgs'.and self_mem_nhdsWithin).exists
    intro x a b
    have h1 := (gs s).symm x a b
    rw [hs x] at h1
    simp only [add_apply, smul_apply, coe_flatEquiv_apply, smul_eq_mul,
      real_pseudoInner_comm b a] at h1
    exact mul_left_cancel₀ hs0 (by linarith)
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1) with he
  set g₀ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y) with hg₀
  set vol : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) :=
    Manifold.volumeDensity (n := k + 1) I g₀ with hvol
  set ρ : ℝ → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) := fun s x ↦
    ((φ x + s * ψ x) *
      ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ)) •
      Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x with hρ_def
  set S₀ : Set ℝ := {s | (∀ x, (gs s).pseudoInner x =
    ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x) ∧
    (letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection)} with hS₀_def
  have hS₀ : S₀ ∈ 𝓝 (0 : ℝ) := hgs.and hcovs
  have h0S : (0 : ℝ) ∈ S₀ := mem_of_mem_nhds hS₀
  -- At `s = 0` the metric is `g` and the scalar curvature is that of `∇`.
  have hflat0 (y : M) : ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + (0 : ℝ) • h y = g₀ y := by
    ext a b
    simp only [add_apply, smul_apply, zero_smul, add_zero, coe_flatEquiv_apply, hg₀]
    exact (real_pseudoInnerSL_apply a b).symm
  have hmet0 : (gs 0).pseudoInner = g₀ := funext fun y ↦ by rw [h0S.1 y, hflat0]
  have hscal0 (x : M) :
      (letI := (gs 0).toPseudoInnerProductSpace; (covs 0).scalarCurvature x) =
        cov.scalarCurvature x := by
    have hz := mem_extChartAt_target (I := I) x
    have hy : (extChartAt I x).symm (extChartAt I x x) ∈ (chartAt H x).source := by
      simp
    have h1 : (letI := (gs 0).toPseudoInnerProductSpace; (covs 0).scalarCurvature x) =
        scalarCurvatureInChart (formInChart x (gs 0).pseudoInner) (extChartAt I x x) := by
      let _ := (gs 0).toPseudoInnerProductSpace
      have h := scalarCurvature_eq_scalarCurvatureInChart h0S.2 hy
      rw [extChartAt_to_inv] at h
      exact h
    have h2 := scalarCurvature_eq_scalarCurvatureInChart hcov hy
    rw [extChartAt_to_inv] at h2
    rw [h1, h2, hmet0]
    rfl
  have hρ0 : ρ 0 = fun x ↦ (φ x * (cov.scalarCurvature x - 2 * Λ)) • vol x := by
    funext x
    simp only [hρ_def, zero_mul, add_zero, hscal0, hmet0, hvol]
  -- The family in charts.
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have hG3 (x₀ : M) : ContDiffOn ℝ 2 (formInChart x₀ g₀) (extChartAt I x₀).target :=
    contDiffOn_metricInChart (n := 2) x₀
  have hH3 (x₀ : M) : ContDiffOn ℝ 2 (formInChart x₀ h) (extChartAt I x₀).target :=
    contDiffOn_formInChart hh.contMDiffOn
  have hform (s : ℝ) (hs : s ∈ S₀) (x₀ : M) (w : E) : formInChart x₀ (gs s).pseudoInner w =
      formInChart x₀ g₀ w + s • formInChart x₀ h w := by
    rw [show (gs s).pseudoInner = fun y ↦ g₀ y + s • h y from
      funext fun y ↦ by rw [hs.1 y, coe_flatEquiv], formInChart_add]
    congr 1
    exact formInChart_smul (fun _ ↦ s) h w
  have hinvS (s : ℝ) (hs : s ∈ S₀) (x₀ : M) (z : E) (hz : z ∈ (extChartAt I x₀).target) :
      (formInChart x₀ g₀ z + s • formInChart x₀ h z).IsInvertible := by
    rw [← hform s hs x₀ z]
    let _ := (gs s).toPseudoInnerProductSpace
    exact isInvertible_metricInChart (I := I) hz
  -- The weighted integrand in a chart.
  set F : M → ℝ × E → ℝ := fun x₀ p ↦
    (scalarCurvatureInChart (fun w ↦ formInChart x₀ g₀ w + p.1 • formInChart x₀ h w) p.2 -
      2 * Λ) * √|(Matrix.of fun i j ↦
        (formInChart x₀ g₀ p.2 + p.1 • formInChart x₀ h p.2) (e i) (e j)).det| with hF_def
  have hread (s : ℝ) (hs : s ∈ S₀) (x₀ : M) (z : E) (hz : z ∈ (extChartAt I x₀).target) :
      Manifold.chartDensity I (ρ s) x₀ z = (φ ((extChartAt I x₀).symm z) +
        s * ψ ((extChartAt I x₀).symm z)) * F x₀ (s, z) := by
    have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
      simpa using (extChartAt I x₀).map_target hz
    have h1 : (letI := (gs s).toPseudoInnerProductSpace;
        (covs s).scalarCurvature ((extChartAt I x₀).symm z)) =
          scalarCurvatureInChart (formInChart x₀ (gs s).pseudoInner) z := by
      let _ := (gs s).toPseudoInnerProductSpace
      rw [scalarCurvature_eq_scalarCurvatureInChart hs.2 hy, (extChartAt I x₀).right_inv hz]
      rfl
    have h2 : Manifold.chartDensity I (Manifold.volumeDensity (n := k +
      1) I (gs s).pseudoInner) x₀ z =
        √|(Matrix.of fun i j ↦ formInChart x₀ (gs s).pseudoInner z (e i) (e j)).det| := by
      let _ := (gs s).toPseudoInnerProductSpace
      exact chartDensity_volumeDensity_pseudoInnerSL hz
    have h3 : Manifold.chartDensity I (ρ s) x₀ z = (φ ((extChartAt I x₀).symm z) +
        s * ψ ((extChartAt I x₀).symm z)) * ((letI := (gs s).toPseudoInnerProductSpace;
          (covs s).scalarCurvature ((extChartAt I x₀).symm z)) - 2 * Λ) *
        Manifold.chartDensity I (Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner) x₀ z :=
      rfl
    rw [h3, h1, h2, mul_assoc, show formInChart x₀ (gs s).pseudoInner =
      fun w ↦ formInChart x₀ g₀ w + s • formInChart x₀ h w from funext (hform s hs x₀)]
  have hvolread (x₀ : M) (z : E) (hz : z ∈ (extChartAt I x₀).target) :
      Manifold.chartDensity I vol x₀ z =
        √|(Matrix.of fun i j ↦ formInChart x₀ g₀ z (e i) (e j)).det| :=
    chartDensity_volumeDensity_pseudoInnerSL hz
  have hFc (s : ℝ) (hs : s ∈ S₀) (x₀ : M) :
      ContinuousAt (fun z ↦ F x₀ (s, z)) (extChartAt I x₀ x₀) := by
    have hz₀ := mem_extChartAt_target (I := I) x₀
    have hO := (isOpen_extChartAt_target (I := I) x₀).mem_nhds hz₀
    have hGp := contDiffAt_add_smul_family (s₁ := s) ((hG3 x₀).contDiffAt hO)
      ((hH3 x₀).contDiffAt hO)
    have hsc := (continuousAt_scalarCurvatureInChart_family hGp
      (hinvS s hs x₀ _ hz₀)).comp
        (x := extChartAt I x₀ x₀) (continuous_const.prodMk continuous_id).continuousAt
    have hGz : ContDiffAt ℝ 0 (fun z ↦ formInChart x₀ g₀ z + s • formInChart x₀ h z)
        (extChartAt I x₀ x₀) := by
      have h0 := (hGp.of_le (show (0 : ℕ∞ω) ≤ 2 by norm_num)).comp (extChartAt I x₀ x₀)
        ((contDiffAt_const (c := s)).prodMk contDiffAt_id)
      exact h0
    have hd : ContinuousAt (fun z ↦
        (Matrix.of fun i j ↦ (formInChart x₀ g₀ z + s • formInChart x₀ h z) (e i) (e j)).det)
        (extChartAt I x₀ x₀) := by
      rw [← continuousWithinAt_univ]
      exact (ContDiffWithinAt.matrix_det (n := 0) fun i j ↦ ((hGz.clm_apply
          contDiffAt_const).clm_apply contDiffAt_const |>.contDiffWithinAt)).continuousWithinAt
    exact (hsc.sub continuousAt_const).mul
      ((Real.continuous_sqrt.comp continuous_abs).continuousAt.comp hd)
  have hΦc (f : M → ℝ) (hf : Continuous f) (x₀ : M) :
      ContinuousAt (fun z ↦ f ((extChartAt I x₀).symm z)) (extChartAt I x₀ x₀) :=
    hf.continuousAt.comp (continuousAt_extChartAt_symm x₀)
  -- Off the compact set the integrands do not move.
  have hoff (s : ℝ) (hs : s ∈ S₀) (x : M) (hx : x ∉ K) (b : Fin (k + 1) → E) :
      ρ s x b = ρ 0 x b := by
    obtain ⟨r, -, hr⟩ := Manifold.exists_forall_apply_eq_smul_chartDensity I (W := ℝ)
      (mem_extChartAt_source x) b
    have hz := mem_extChartAt_target (I := I) x
    rw [hr (ρ s), hr (ρ 0), hread s hs x _ hz, hread 0 h0S x _ hz,
      extChartAt_to_inv, hψK x hx, mul_zero, mul_zero]
    have hmem : (extChartAt I x).symm ⁻¹' Kᶜ ∈ 𝓝 (extChartAt I x x) :=
      (continuousAt_extChartAt_symm x).preimage_mem_nhds
        (by rw [extChartAt_to_inv]; exact hK.isClosed.isOpen_compl.mem_nhds hx)
    have hH0 : ∀ᶠ w in 𝓝 (extChartAt I x x), formInChart x h w = 0 := by
      filter_upwards [hmem] with w hw
      simp only [formInChart, hhK _ hw, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
    have hc (c : ℝ) (w : E) (hw : formInChart x h w = 0) :
        formInChart x g₀ w + c • formInChart x h w = formInChart x g₀ w := by
      rw [hw]
      ext a b'
      simp
    have hFs (c : ℝ) : F x (c, extChartAt I x x) = F x (0, extChartAt I x x) := by
      simp only [hF_def]
      rw [scalarCurvatureInChart_congr (g₂ := formInChart x g₀) (hH0.mono fun w hw ↦ hc c w hw),
        scalarCurvatureInChart_congr (g₂ := formInChart x g₀) (hH0.mono fun w hw ↦ hc 0 w hw),
        hc c _ hH0.self_of_nhds, hc 0 _ hH0.self_of_nhds]
    rw [hFs s]
  -- The increments are integrable: compactly supported and chart-continuous.
  have hF1 (s : ℝ) (hs : s ∈ S₀) (x : M) : ContinuousAt (fun z ↦ (φ ((extChartAt I x).symm z) +
      s * ψ ((extChartAt I x).symm z)) * F x (s, z)) (extChartAt I x x) :=
    ((hΦc φ hφ.continuous x).add (continuousAt_const.mul (hΦc ψ hψ x))).mul
      (hFc s hs x)
  have hdint (s : ℝ) (hs : s ∈ S₀) : Manifold.DensityIntegrable I (ρ s - ρ 0) := by
    refine Manifold.densityIntegrable_of_continuousWithinAt I hK
      (fun x hx ↦ by
        rw [Pi.sub_apply, sub_eq_zero]
        exact Module.Density.ext (hoff s hs x hx)) fun x _ ↦ ?_
    refine ((hF1 s hs x).sub (hF1 0 h0S x)).continuousWithinAt.congr_of_eventuallyEq_of_mem ?_
      (mem_range_self _)
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
    change Manifold.chartDensity I (ρ s) x z - Manifold.chartDensity I (ρ 0) x z = _
    rw [hread s hs x z hz, hread 0 h0S x z hz]
    rfl
  have hi : ∀ᶠ s in 𝓝 (0 : ℝ), Manifold.DensityIntegrable I (fun x ↦ ρ s x - ρ 0 x) :=
    Filter.mem_of_superset hS₀ hdint
  -- The increments are `O(|s|)` near each point of the compact set, uniformly.
  have hloc : ∀ x₀ ∈ K, ∃ C : ℝ, ∃ V ∈ 𝓝 x₀, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ V, ∀ b,
      ‖ρ s x b - ρ 0 x b‖ ≤ C * |s| * vol x b := by
    intro x₀ _
    have hz₀ := mem_extChartAt_target (I := I) x₀
    have hd0 : (Matrix.of fun i j ↦ formInChart x₀ g₀ (extChartAt I x₀ x₀) (e i) (e j)).det ≠ 0 :=
      (ContinuousLinearMap.det_gram_ne_zero_iff e).2 (isInvertible_metricInChart (I := I) hz₀)
    have hdet : ContinuousAt (fun z ↦ (Matrix.of fun i j ↦ formInChart x₀ g₀ z (e i) (e j)).det)
        (extChartAt I x₀ x₀) := by
      rw [← continuousWithinAt_univ]
      exact (ContDiffWithinAt.matrix_det (n := 0) fun i j ↦ (((((hG3 x₀).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz₀)).of_le (by norm_num)).clm_apply
          contDiffAt_const).clm_apply contDiffAt_const).contDiffWithinAt).continuousWithinAt
    obtain ⟨C, hC⟩ := exists_eventually_abs_add_mul_mul_scalarCurvatureInChart_sub_le
      (isOpen_extChartAt_target x₀) (hG3 x₀) (hH3 x₀) hz₀
      (isInvertible_metricInChart (I := I) hz₀) (2 * Λ) (hΦc φ hφ.continuous x₀) (hΦc ψ hψ x₀) e
    rw [nhds_prod_eq] at hC
    obtain ⟨pa, hpa, pb, hpb, hP⟩ := Filter.eventually_prod_iff.1 hC
    refine ⟨C, (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' {z | pb z},
      inter_mem (extChartAt_source_mem_nhds x₀)
        ((continuousAt_extChartAt x₀).preimage_mem_nhds hpb), ?_⟩
    filter_upwards [hpa, hS₀] with s hsa hs x hx b
    obtain ⟨r, hr0, hr⟩ := Manifold.exists_forall_apply_eq_smul_chartDensity I (W := ℝ) hx.1 b
    have hz : extChartAt I x₀ x ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hx.1
    have hb := hP hsa hx.2
    rw [hr (ρ s), hr (ρ 0), hr vol,
      hread s hs x₀ _ hz, hread 0 h0S x₀ _ hz, hvolread x₀ _ hz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr0]
    calc r * |_| ≤ r * (C * |s| * √|(Matrix.of fun i j ↦
          formInChart x₀ g₀ (extChartAt I x₀ x) (e i) (e j)).det|) :=
          mul_le_mul_of_nonneg_left hb hr0
      _ = _ := by ring
  -- Compactness: one constant, and a dominating density `χ dvol_g`, `χ = 1` on `K`.
  choose! C V hV hCV using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover V hV
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨χ, hχK, -, hχc, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  set ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) := fun x ↦ χ x • vol x
  have hρ₀ : Manifold.DensityIntegrable I ρ₀ :=
    Manifold.densityIntegrable_mul_volumeDensity I hχc.isCompact
      (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx) (fun _ _ ↦ χ.continuous.continuousAt)
      fun _ _ ↦ (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  have hdom : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x b, ‖ρ s x b - ρ 0 x b - (ρ 0 x b - ρ 0 x b)‖ ≤
      (∑ x₀ ∈ t, |C x₀|) * |s - 0| * ‖ρ₀ x b‖ := by
    filter_upwards [(t.eventually_all).2 fun x₀ hx₀ ↦ hCV x₀ (htK x₀ hx₀), hS₀] with s hs hsS x b
    have hv : 0 ≤ vol x b := Manifold.volumeDensity_nonneg I g₀ x b
    have hC0 : 0 ≤ ∑ x₀ ∈ t, |C x₀| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [sub_self, sub_zero, sub_zero]
    by_cases hx : x ∈ K
    · obtain ⟨x₀, hx₀t, hxV⟩ := mem_iUnion₂.1 (hcover hx)
      have hρ₀x : ‖ρ₀ x b‖ = vol x b := by
        simp only [ρ₀, hχK hx, Pi.one_apply, one_smul, Real.norm_eq_abs, abs_of_nonneg hv]
      rw [hρ₀x]
      refine (hs x₀ hx₀t x hxV b).trans ?_
      have hCt : C x₀ ≤ ∑ x₀ ∈ t, |C x₀| :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun x₀ ↦ |C x₀|)
          (fun _ _ ↦ abs_nonneg _) hx₀t)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCt (abs_nonneg _)) hv
    · rw [hoff s hsS x hx b, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hC0 (abs_nonneg _)) (norm_nonneg _)
  -- The pointwise derivative.
  have hsc (s : ℝ) (hs : s ∈ S₀) (x : M) :
      (letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) =
        LinearMap.trace ℝ (TangentSpace I x)
          (((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse) ∘L
            (covs s).ricci x).toLinearMap := by
    rw [(gs s).scalarCurvature_eq_trace_inverse_comp_ricci, hs.1 x]
  have hcovs' (x : M) : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, (covs s).torsion y = 0 ∧
      (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
        (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0 := by
    filter_upwards [hS₀] with s hs
    refine Eventually.of_forall fun y ↦ ?_
    rw [show (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
        TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) = fun z ↦ (gs s).pseudoInner z
      from funext fun z ↦ (hs.1 z).symm]
    let _ := (gs s).toPseudoInnerProductSpace
    have : IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
      IsContMDiffPseudoRiemannianBundle.of_le (n := 2) (by norm_num)
    exact ⟨congrFun hs.2.torsion y, hs.2.isPseudoMetricCompatible.homBundle_pseudoInnerSL y⟩
  set ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) := fun x ↦
    (ψ x * (cov.scalarCurvature x - 2 * Λ) + φ x * (-metricInner (h x) (cov.einsteinTensor x) +
      (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
        cov.divergence (gradient I (fun y ↦ metricTrace (h y))) x))
          - Λ * φ x * metricTrace (h x)) • vol x
    with hρ'_def
  have hflat0' : (fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + (0 : ℝ) • h y) = g₀ := funext hflat0
  have hderiv (x : M) (b : Fin (k + 1) → E) : HasDerivAt (fun s ↦ ρ s x b) (ρ' x b) 0 := by
    have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    let eT : Basis (Fin (k + 1)) ℝ (TangentSpace I x) := e
    have he := hcov.hasDerivAt_scalarCurvature_mul_volumeDensity (covs := covs)
      (Eventually.of_forall fun y ↦ (hh y).of_le (by norm_num))
      (Eventually.of_forall fun y ↦ hsymm y) (hcovs' x) eT
    have hv := hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul eT (h x)
    set T : ℝ → ℝ := fun s ↦ LinearMap.trace ℝ (TangentSpace I x)
        (((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
          TangentSpace I x →L[ℝ] ℝ) +
          s • h x).inverse) ∘L (covs s).ricci x).toLinearMap *
        Manifold.volumeDensity (n := k + 1) I
          (fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x eT with hT
    set W : ℝ → ℝ := fun s ↦ √|(Matrix.of fun i j ↦
      (((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x) (eT i) (eT j)).det| with hW
    have hvole : √|(Matrix.of fun i j ↦ pseudoInner ℝ (eT i) (eT j) :
        Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).det| = vol x eT := by
      simp only [hvol, hg₀]
      rw [Manifold.volumeDensity_apply]
      congr 3
    have hW0 : W 0 = vol x eT := by
      simp only [hW, hvol]
      rw [← hflat0', Manifold.volumeDensity_apply]
    have hT0 : T 0 = cov.scalarCurvature x * vol x eT := by
      simp only [hT]
      rw [← hsc 0 h0S x, hscal0, hflat0']
    have hev : (fun s ↦ ρ s x eT) =ᶠ[𝓝 (0 : ℝ)] fun s ↦
        (φ x + s * ψ x) * (T s - 2 * Λ * W s) := by
      filter_upwards [hS₀] with s hs
      change (φ x + s * ψ x) *
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) *
          Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x eT = _
      rw [hsc s hs x, show (gs s).pseudoInner =
        fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y from funext hs.1]
      simp only [hT, hW]
      rw [Manifold.volumeDensity_apply]
      ring
    have hd := ((((hasDerivAt_id' (0 : ℝ)).mul_const (ψ x)).const_add (φ x)).mul
      (he.sub (hv.const_mul (2 * Λ)))).congr_of_eventuallyEq hev
    have hde : HasDerivAt (fun s ↦ ρ s x eT) (ρ' x eT) 0 := by
      refine hd.congr_deriv ?_
      simp only [hρ'_def, Pi.sub_apply, Module.Density.smul_apply, smul_eq_mul]
      rw [hT0, hW0, hvole]
      ring
    have hb (s : ℝ) := Manifold.apply_eq_abs_det_smul_apply_finBasis I (ρ := ρ s) x b
    rw [funext hb, Manifold.apply_eq_abs_det_smul_apply_finBasis I (ρ := ρ') x b]
    simp only [smul_eq_mul]
    exact hde.const_mul _
  obtain ⟨hρ'i, hD⟩ := Manifold.densityIntegrable_and_hasDerivAt_densityIntegral I
    (ρ := fun s x ↦ ρ s x - ρ 0 x) hi hρ₀ hdom (N := ∅) (fun _ ↦ by simp)
    fun x _ b ↦ (hderiv x b).sub_const _
  -- Green's formula moves the divergences onto `φ`.
  have hh2 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) := hh
  set Lφ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) := fun x ↦ (φ x *
    (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
      cov.divergence (gradient I (fun y ↦ metricTrace (h y))) x)) • vol x with hLφ
  set Rφ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) := fun x ↦
    (metricInner (h x) (cov.hessian (trivial I M ℝ) φ x) -
      cov.divergence (gradient I φ) x * metricTrace (h x)) • vol x with hRφ
  have hLi : Manifold.DensityIntegrable I Lφ :=
    densityIntegrable_mul_divergence_sub_laplacian_mul_volumeDensity hcov hK hhK hh2 hφ.continuous
  obtain ⟨hRi, hLR⟩ :=
    densityIntegrable_and_densityIntegral_mul_divergence_sub_laplacian_mul_volumeDensity
      (k := k) hcov hK hhK hh2 hφ
  set Q₁ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) := fun x ↦
    (ψ x * (cov.scalarCurvature x - 2 * Λ)) • vol x with hQ₁
  set Q₂ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) := fun x ↦
    metricInner (h x) (φ x • cov.einsteinTensor x +
      (((cov.divergence (gradient I φ) x + Λ * φ x) • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) -
        cov.hessian (trivial I M ℝ) φ x)) • vol x with hQ₂
  have hQ₁i : Manifold.DensityIntegrable I Q₁ :=
    Manifold.densityIntegrable_mul_volumeDensity I hK (fun x hx ↦ by rw [hψK x hx, zero_mul])
      (fun x _ ↦ (hψ.mul ((continuous_scalarCurvature_of_two hcov).sub
        continuous_const)).continuousAt)
      fun _ _ ↦ (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  have hLRi := Manifold.densityIntegrable_sub_and_densityIntegral_sub I hLi hRi
  rw [hLR, sub_self] at hLRi
  have hρ'Q := Manifold.densityIntegrable_sub_and_densityIntegral_sub I hρ'i hLRi.1
  rw [hLRi.2, sub_zero] at hρ'Q
  have hkey : ρ' - (Lφ - Rφ) = Q₁ - Q₂ := by
    funext x
    ext b
    simp only [Pi.sub_apply, hρ'_def, hLφ, hRφ, hQ₁, hQ₂, Module.Density.sub_apply,
      Module.Density.smul_apply, smul_eq_mul]
    rw [metricInner_add_right, metricInner_sub_right, metricInner_smul_right,
      metricInner_smul_right, metricInner_pseudoInnerSL]
    ring
  rw [hkey] at hρ'Q
  have hQ₂i := Manifold.densityIntegrable_sub_and_densityIntegral_sub I hQ₁i hρ'Q.1
  rw [sub_sub_cancel] at hQ₂i
  have hQ := Manifold.densityIntegrable_sub_and_densityIntegral_sub I hQ₁i hQ₂i.1
  rw [hρ0] at hD
  refine hD.congr_deriv ?_
  rw [← hρ'Q.2, hQ.2]

/-- The first variation of the weighted Einstein–Hilbert action, in every signature and with
no orientation of `M`: for a `C²` metric `g` on a boundaryless `C³` manifold, a constant `Λ`, a
`C²` weight `φ` with `φ (scal - 2Λ) dvol_g` integrable, a symmetric `C²` field of forms `h` and a
continuous `ψ`, both vanishing off a compact set, and metrics `gₛ = g + s h` for `s` near `0` with
Levi-Civita connections `∇ˢ`,
`d/ds ∫ (φ + s ψ)(scal_{gₛ} - 2Λ) dvol_{gₛ} = ∫ ψ (scal - 2Λ) dvol_g
  - ∫ ⟨h, φ G + (Δ φ + Λ φ) g - Hess φ⟩_g dvol_g` at `s = 0`, `G` the Einstein tensor: the
relative variation
(`hasDerivAt_densityIntegral_sub_add_mul_mul_scalarCurvature_sub_mul_volumeDensity_of_two`) plus
the constant `∫ φ (scal - 2Λ) dvol_g`, the increments being integrable
(`Manifold.densityIntegrable_mul_volumeDensity_sub_mul_volumeDensity`). -/
lemma hasDerivAt_densityIntegral_add_mul_mul_scalarCurvature_sub_mul_volumeDensity_of_two
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h))
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hψ : Continuous ψ)
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0) (hψK : ∀ x ∉ K, ψ x = 0) (Λ : ℝ)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
      ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection)
    (hint : Manifold.DensityIntegrable I (fun x ↦ (φ x * (cov.scalarCurvature x - 2 * Λ)) •
      Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x)) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦ ((φ x + s * ψ x) *
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ)) •
          Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x))
      (Manifold.densityIntegral I (fun x ↦ (ψ x * (cov.scalarCurvature x - 2 * Λ)) •
          Manifold.volumeDensity (n := k + 1) I (fun y ↦
            PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x) -
        Manifold.densityIntegral I (fun x ↦ metricInner (h x) (φ x • cov.einsteinTensor x +
            (((cov.divergence (gradient I φ) x + Λ * φ x) • PseudoInnerProductSpace.pseudoInnerSL :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) -
              cov.hessian (trivial I M ℝ) φ x)) •
          Manifold.volumeDensity (n := k + 1) I (fun y ↦
            PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x)) 0 := by
  refine ((hasDerivAt_densityIntegral_sub_add_mul_mul_scalarCurvature_sub_mul_volumeDensity_of_two
    (k := k) hcov hh hφ hψ hK hhK hψK Λ gs hgs covs hcovs).add_const
    (Manifold.densityIntegral I (fun x ↦ (φ x * (cov.scalarCurvature x - 2 * Λ)) •
      Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x))
    ).congr_of_eventuallyEq ?_
  filter_upwards [hgs, hcovs] with s hs hcs
  have hgK (x : M) (hx : x ∉ K) : (gs s).pseudoInner x = PseudoInnerProductSpace.pseudoInnerSL := by
    ext a b
    simp only [hs x, hhK x hx, add_apply, smul_apply, zero_apply, smul_zero, add_zero,
      coe_flatEquiv_apply]
    exact (real_pseudoInnerSL_apply a b).symm
  have hi := Manifold.densityIntegrable_mul_volumeDensity_sub_mul_volumeDensity (k := k)
    (f := fun x ↦ φ x * (cov.scalarCurvature x - 2 * Λ))
    (f' := fun x ↦ (φ x + s * ψ x) *
      ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ))
    (g := fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
    (g' := (gs s).pseudoInner) hK
    (fun x hx ↦ by
      rw [hψK x hx, mul_zero, add_zero, hcov.scalarCurvature_eq_of_eventuallyEq
        ⟨(gs s).pseudoInner, (gs s).symm, (gs s).nondegenerate, (gs s).contMDiff.of_le one_le_two⟩
        hcs (Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hx) hgK)])
    hgK
    (fun _ _ ↦ ((hφ.continuous.add (continuous_const.mul hψ)).mul
      ((letI := (gs s).toPseudoInnerProductSpace
        continuous_scalarCurvature_of_two hcs).sub continuous_const)).continuousAt)
    (fun _ _ ↦ (hφ.continuous.mul ((continuous_scalarCurvature_of_two hcov).sub
      continuous_const)).continuousAt)
    (fun x _ ↦ ((gs s).contMDiff x).of_le zero_le_two)
    fun _ _ ↦ (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  rw [← (Manifold.densityIntegrable_add_and_densityIntegral_add I hi hint).2]
  congr 1
  funext x
  simp only [Pi.add_apply, sub_add_cancel]

end IntegralTwo

section Integral

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 3 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]
  {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [Fact (finrank ℝ E = k + 1)] in
/-- The scalar curvature of a `C³` metric is continuous: it is the trace of the `C¹` Ricci
tensor of the `C²` Levi-Civita connection (`contMDiff_ricci`, `contMDiffOn_metricTrace`). -/
lemma continuous_scalarCurvature (hcov : cov.IsPseudoLeviCivitaConnection) :
    Continuous cov.scalarCurvature := by
  have : IsManifold I (2 + 2) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (2 + 1) E (TangentSpace I : M → Type _) := by
    norm_num; infer_instance
  have : ContMDiffCovariantDerivative cov 2 := hcov.contMDiffCovariantDerivative
  have hS : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ metricTrace (cov.ricci x)) := by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_metricTrace isOpen_univ cov.contMDiff_ricci.contMDiffOn
  exact hS.continuous

/-- The first variation of the weighted Einstein–Hilbert action, in every signature and with
no orientation of `M`: for a `C³` metric `g` on a smooth boundaryless manifold, a constant `Λ`, a
`C²` weight `φ` with `φ (scal - 2Λ) dvol_g` integrable, a symmetric `C³` field of forms `h` and a
continuous `ψ`, both vanishing off a compact set, and metrics `gₛ = g + s h` for `s` near `0` with
Levi-Civita connections `∇ˢ`,
`d/ds ∫ (φ + s ψ)(scal_{gₛ} - 2Λ) dvol_{gₛ} = ∫ ψ (scal - 2Λ) dvol_g
  - ∫ ⟨h, φ G + (Δ φ + Λ φ) g - Hess φ⟩_g dvol_g` at `s = 0`, `G` the Einstein tensor. The
pointwise variation is `ψ (scal - 2Λ) + φ (-⟨G, h⟩ + div div h - Δ tr_g h) - Λ φ tr_g h`
(`hasDerivAt_scalarCurvature_mul_volumeDensity`, `hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul`);
differentiation under the integral is dominated as for Hilbert's variation, and Green's formula
(`densityIntegrable_and_densityIntegral_mul_divergence_sub_laplacian_mul_volumeDensity`) moves the
divergences onto `φ`. -/
lemma hasDerivAt_densityIntegral_add_mul_mul_scalarCurvature_sub_mul_volumeDensity
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 3 (TB% h))
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hψ : Continuous ψ)
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0) (hψK : ∀ x ∉ K, ψ x = 0) (Λ : ℝ)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric I 3 E (TangentSpace I : M → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
      ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection)
    (hint : Manifold.DensityIntegrable I (fun x ↦ (φ x * (cov.scalarCurvature x - 2 * Λ)) •
      Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x)) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦ ((φ x + s * ψ x) *
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ)) •
          Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x))
      (Manifold.densityIntegral I (fun x ↦ (ψ x * (cov.scalarCurvature x - 2 * Λ)) •
          Manifold.volumeDensity (n := k + 1) I (fun y ↦
            PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x) -
        Manifold.densityIntegral I (fun x ↦ metricInner (h x) (φ x • cov.einsteinTensor x +
            (((cov.divergence (gradient I φ) x + Λ * φ x) • PseudoInnerProductSpace.pseudoInnerSL :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) -
              cov.hessian (trivial I M ℝ) φ x)) •
          Manifold.volumeDensity (n := k + 1) I (fun y ↦
            PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x)) 0 := by
  have : IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 3) (by norm_num)
  have h :=
    hasDerivAt_densityIntegral_add_mul_mul_scalarCurvature_sub_mul_volumeDensity_of_two hcov
      (hh.of_le (by norm_num)) hφ hψ hK hhK hψK Λ (fun s ↦ ⟨(gs s).pseudoInner, (gs s).symm,
      (gs s).nondegenerate, (gs s).contMDiff.of_le (by norm_num)⟩) hgs covs hcovs hint
  exact h

end Integral

end CovariantDerivative.IsPseudoLeviCivitaConnection
