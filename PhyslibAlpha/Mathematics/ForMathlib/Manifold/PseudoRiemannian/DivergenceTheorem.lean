/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.DivergenceChart
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.DivergenceChart

/-!
# The divergence theorem on a pseudo-Riemannian manifold

Let `M` be a pseudo-Riemannian manifold without boundary, of dimension `k + 1` and any signature,
whose metric `g` is a `C¹` field of nondegenerate forms.

## i. Overview

Its volume density
`μ_g = Manifold.volumeDensity I g` is `b ↦ √|det g(bᵢ, bⱼ)|` on tangent frames (O'Neill,
Lemma 7.19) and needs no orientation of `M`. The Levi-Civita divergence `div X = tr ∇X`
(`CovariantDerivative.divergence`) is the divergence of this density, `d̃ (i_X μ_g) = div X • μ_g`
(O'Neill, Lemma 7.21), and the Stokes formula for twisted forms integrates it:
`∫_M div X dvol_g = 0` for a `C¹` field `X` of compact support, and over a region `A` the
integral of `div X` is the flux of `X` through the regular boundary of `A`.

**Implementation notes**

Both integral formulas assume `BoundarylessManifold I M`. Each point lies in the interior
of its chart target, where
`fderivWithin _ (range I)` is `fderiv`.

## ii. Key results

* `PseudoRiemannian.chartDensity_volumeDensity_pseudoInnerSL`: on the chart target, the chart
  density of `μ_g` is `√|det G|`, with `G = metricInChart I x₀` on the model basis.
* `PseudoRiemannian.sqrt_abs_det_metricInChart_eq_abs_det_mul_chartDensity`: on any frame `b`,
  `√|det G_b| = |det_e b| · m`, so the constant cancels in `D m / m`.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.orientedDensity_divergence_volumeDensity`:
  `d̃ (i_X μ_g) = div X • μ_g` at every point where `X` is differentiable, for every orientation
  field.
* `IsPseudoLeviCivitaConnection.densityIntegral_divergence_mul_volumeDensity_eq_zero`:
  the **divergence theorem** `∫_M div X dvol_g = 0`, for a `C¹` field `X` vanishing off a compact
  set.
* `IsPseudoLeviCivitaConnection.densityIntegral_divergence_mul_volumeDensity_eq_flux`:
  the **divergence theorem** on a region `A`: `∫_A div X dvol_g` is the flux of `X` through the
  regular boundary of `A`, read along any admissible parametrization.

## iii. Table of contents

- A. The divergence theorem on a pseudo-Riemannian manifold

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), the divergence after Definition 3.47, Lemmas 7.19 and 7.21, and Exercise 7.5.
* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 11.3.4 (the
  Stokes formula for twisted forms).
-/

/-!
## A. The divergence theorem on a pseudo-Riemannian manifold
-/

open Bundle Set Filter Module PseudoRiemannian ContinuousAlternatingMap
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

public section

namespace PseudoRiemannian

variable [IsManifold I 1 M] {n : ℕ} [Fact (finrank ℝ E = n)] {x₀ : M} {z : E}

/-- The chart density of the volume density is `√|det G|`, `G` the metric in the chart on the
model basis: both read `⟪∂ᵢ, ∂ⱼ⟫` at `φ⁻¹ z`, the coordinate vectors being carried by the tangent
coordinate change (`TangentBundle.symmL_trivializationAt_eq_core`). -/
lemma chartDensity_volumeDensity_pseudoInnerSL (hz : z ∈ (extChartAt I x₀).target) :
    Manifold.chartDensity I (Manifold.volumeDensity (n := n) I fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x₀ z =
      √|(Matrix.of fun i j ↦ metricInChart I x₀ z
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) j)).det| := by
  have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa using (extChartAt I x₀).map_target hz
  simp only [Manifold.chartDensity, Manifold.volumeDensity_apply,
    metricInChart_apply_of_mem_target hz,
    TangentBundle.symmL_trivializationAt_eq_core hy]
  congr 3

/-- The Gram law in the chart: on any frame `b` of the model space, `√|det G_b|` is the chart
density of the volume density times `|det_e b|`, `e` the model basis (`G_b = Pᵀ G_e P`). -/
lemma sqrt_abs_det_metricInChart_eq_abs_det_mul_chartDensity
    (hz : z ∈ (extChartAt I x₀).target) (b : Fin n → E) :
    √|(Matrix.of fun i j ↦ metricInChart I x₀ z (b i) (b j)).det| =
      |(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).det b| *
        Manifold.chartDensity I (Manifold.volumeDensity (n := n) I fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x₀ z := by
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  have hG : LinearMap.toMatrix₂ e e (metricInChart I x₀ z).toLinearMap₁₂ =
      Matrix.of fun i j ↦ metricInChart I x₀ z (e i) (e j) := by
    ext i j
    simp
  rw [chartDensity_volumeDensity_pseudoInnerSL hz]
  refine (congrArg (fun t : ℝ ↦ √|t|) (LinearMap.det_of_apply_eq
    (metricInChart I x₀ z).toLinearMap₁₂ e e b b)).trans ?_
  rw [hG, mul_right_comm, abs_mul, Real.sqrt_mul (abs_nonneg _), abs_mul_self,
    Real.sqrt_mul_self_eq_abs]

end PseudoRiemannian

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

variable [BoundarylessManifold I M] [IsManifold I 2 M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {k : ℕ} [Fact (finrank ℝ E = k + 1)] {X : Π x : M, TangentSpace I x}

/-- The Levi-Civita divergence is the divergence of the volume density (O'Neill, Lemma 7.21),
in every signature: `d̃ (i_X μ_g) = div X • μ_g` at a point where `X` is differentiable, for every
orientation field `o`. In the chart at `x` the formula `(D m (X̂) + tr (D X̂) m) / m` of
`DifferentialForm.orientedDensity_divergence_eq_div_smul` is `tr (D X̂) + D m (X̂) / m` with
`m = √|det G|`
(`chartDensity_volumeDensity_pseudoInnerSL`), which is `div X`
(`divergence_eq_trace_fderiv_add_fderiv_sqrt_div`); `m ≠ 0` since `g` is nondegenerate. -/
lemma orientedDensity_divergence_volumeDensity (hcov : cov.IsPseudoLeviCivitaConnection)
    (o : M → Orientation ℝ E (Fin (k + 1))) {x : M} (hX : MDiffAt (T% X) x) :
    DifferentialForm.orientedDensity I o (fun y ↦ DifferentialForm.twistedExtDeriv I
        (fun y o' ↦ curryLeft (E := E) (F := ℝ) (DifferentialForm.ofDensity I
          (Manifold.volumeDensity (n := k + 1) I fun y ↦
            PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) y o') (X y))
          y (o y)) x =
      cov.divergence X x • Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x := by
  set g : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦
    PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)
  have hnd : ∀ v : TangentSpace I x, (∀ w, g x v w = 0) → v = 0 := fun v hv ↦
    PseudoInnerProductSpace.pseudoInner_nondegenerate v hv
  have hμd := (Manifold.contDiffWithinAt_chartDensity_volumeDensity (n := k + 1) I
    (contMDiff_pseudoInnerSL I 1 E (TangentSpace I : M → Type _)).contMDiffAt hnd
    ).differentiableWithinAt one_ne_zero
  have hμx : Manifold.volumeDensity (n := k + 1) I g x e ≠ 0 :=
    (Manifold.volumeDensity_ne_zero_iff I g x e).2 ⟨e.linearIndependent, hnd⟩
  rw [DifferentialForm.orientedDensity_divergence_eq_div_smul I o hμd hX hμx]
  congr 1
  have hev : Manifold.chartDensity I (Manifold.volumeDensity (n := k + 1) I g) x
      =ᶠ[𝓝 (extChartAt I x x)]
        fun z ↦ √|(Matrix.of fun i j ↦ metricInChart I x z (e i) (e j)).det| :=
    eventually_of_mem ((BoundarylessManifold.isOpen_extChartAt_target (J := I) x).mem_nhds
      (mem_extChartAt_target x)) fun _ hz ↦
      chartDensity_volumeDensity_pseudoInnerSL hz
  have hμe : Manifold.volumeDensity (n := k + 1) I g x e =
      √|(Matrix.of fun i j ↦ metricInChart I x (extChartAt I x x) (e i) (e j)).det| :=
    (Manifold.chartDensity_extChartAt_self I _ x).symm.trans hev.eq_of_nhds
  rw [hμe] at hμx
  have hr : range I ∈ 𝓝 (extChartAt I x x) := by
    exact range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint
  have hD : fderivWithin ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (X ·)
      (range I)) (range I) (extChartAt I x x) = fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I
        (extChartAt I x).symm (X ·) (range I)) (extChartAt I x x) :=
    fderivWithin_of_mem_nhds hr
  rw [fderivWithin_of_mem_nhds hr, hD, hev.fderiv_eq, hev.eq_of_nhds, hμe,
    hcov.divergence_eq_trace_fderiv_add_fderiv_sqrt_div e (mem_chart_source H x) hX]
  field_simp
  rw [smul_eq_mul]
  ring

variable [T2Space M] [MeasurableSpace E] [BorelSpace E]

/-- The **divergence theorem**, in every signature and with no orientation of `M`:
`∫_M div X dvol_g = 0` for a Levi-Civita connection and a field `X` of class `C¹` vanishing off a
compact set. It is `Manifold.densityIntegral_smul_volumeDensity_eq_zero_of_divergence`, an
instance of the Stokes formula (Bourbaki, *Variétés* 11.3.4), with its `hdiv` discharged by
`orientedDensity_divergence_volumeDensity`: `X` is differentiable on `K` and zero near any point
off the closed set `K`. -/
lemma densityIntegral_divergence_mul_volumeDensity_eq_zero
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {K : Set M} (hK : IsCompact K) (hXK : ∀ x ∉ K, X x = 0)
    (hX : ∀ x ∈ K, CMDiffAt 1 (T% X) x) :
    Manifold.densityIntegral I (fun x ↦ cov.divergence X x •
      Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x) = 0 := by
  have hXd (x : M) : MDiffAt (T% X) x := by
    by_cases hx : x ∈ K
    · exact (hX x hx).mdifferentiableAt one_ne_zero
    · refine (mdifferentiableAt_zeroSection ℝ (TangentSpace I : M → Type _)
        ).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [hXK y hy]
      rfl
  exact Manifold.densityIntegral_smul_volumeDensity_eq_zero_of_divergence I hK hXK hX
    (fun _ _ ↦ (contMDiff_pseudoInnerSL I 1 E (TangentSpace I : M → Type _)).contMDiffAt)
    (fun _ _ v hv ↦ PseudoInnerProductSpace.pseudoInner_nondegenerate v hv)
    (fun _ ↦ (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).orientation)
    (funext fun x ↦ hcov.orientedDensity_divergence_volumeDensity _ (hXd x))

open Classical in
/-- The **divergence theorem** on a region, in every signature and with no orientation of `M`:
for a Levi-Civita connection, a field `X` of class `C¹` on `A ∩ K` vanishing off the closed set
`K`, and a region `A` with `A ∩ K` compact, `∫_A div X dvol_g` is the flux of `X` through the
regular boundary of `A`, read along any admissible parametrization `f : M₀ → M` with outward
orientation map `ĩ` (the hypotheses `hA … hbi` of
`DifferentialForm.densityIntegral_divergence_eq_flux`, an instance of Bourbaki, *Variétés*
11.3.4). -/
lemma densityIntegral_divergence_mul_volumeDensity_eq_flux
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    [IsManifold I₀ 1 M₀] [Fact (finrank ℝ E₀ = k)]
    (hcov : cov.IsPseudoLeviCivitaConnection) {A K Z : Set M} (hK : IsClosed K)
    (hXK : ∀ x ∉ K, X x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, MeasureTheory.Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hX : ∀ x ∈ A ∩ K, CMDiffAt 1 (T% X) x)
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    (hcover : ∀ x₀ : M, MeasureTheory.Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₀).source)) = 0)
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, MeasureTheory.Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    (o₀ : M₀ → Orientation ℝ E₀ (Fin k))
    (hbi : Manifold.DensityIntegrable I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ curryLeft (E := E) (F := ℝ)
        (DifferentialForm.ofDensity I (Manifold.volumeDensity (n := k + 1) I fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x (ĩ y (o₀ y)))
        (X x)) y)) :
    Manifold.densityIntegral I (fun x ↦ if x ∈ A then cov.divergence X x •
      Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x else 0) =
      Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ curryLeft (E := E) (F := ℝ)
          (DifferentialForm.ofDensity I (Manifold.volumeDensity (n := k + 1) I fun y ↦
            PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x (ĩ y (o₀ y)))
          (X x)) y) := by
  have hXd (x : M) (hx : x ∈ A) : MDiffAt (T% X) x := by
    by_cases hxK : x ∈ K
    · exact (hX x ⟨hx, hxK⟩).mdifferentiableAt one_ne_zero
    · refine (mdifferentiableAt_zeroSection ℝ (TangentSpace I : M → Type _)
        ).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
      rw [hXK y hy]
      rfl
  exact DifferentialForm.densityIntegral_smul_eq_flux_of_divergence I hK hXK hA hc hZ hX
    (fun _ _ ↦ Manifold.contDiffWithinAt_chartDensity_volumeDensity I
      (contMDiff_pseudoInnerSL I 1 E (TangentSpace I : M → Type _)).contMDiffAt
      fun v hv ↦ PseudoInnerProductSpace.pseudoInner_nondegenerate v hv)
    hf hfi hfr hcover hout
    (fun _ ↦ (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).orientation) o₀ hbi
    fun x hx ↦ hcov.orientedDensity_divergence_volumeDensity _ (hXd x hx)

end CovariantDerivative.IsPseudoLeviCivitaConnection
