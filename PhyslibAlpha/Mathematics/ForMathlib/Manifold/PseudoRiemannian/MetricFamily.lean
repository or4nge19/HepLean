/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LeviCivitaVariation
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-!
# Families of metrics: locality and continuity of curvature

Two smooth metrics that agree near `x` have Levi-Civita connections that agree at `x` on
differentiable fields, and equal scalar curvatures at `x`.

## i. Overview

For a family `p ↦ g p` of metrics
indexed by a normed space, whose readouts in the chart at `x₀` are `G (p, ·)` for a jointly
regular `G`, the scalar curvature `scal_{g p}(x)` is continuous in `(p, x)` when `G` is `C²`; so
are `|h_p(x)|²_{g p}` for a family of forms `h_p` with continuous readout, and
`⟪♯ div h_p, ♯ div h_p⟫_{g p}(x)` for `C¹` readouts. On a compact manifold the tube lemma
(`IsCompact.eventually_forall_of_forall_eventually`) then turns a strict inequality at `p₀`
everywhere into one for all `p` near `p₀`, uniformly in `x`.

**Implementation notes**

A family is a function into `ContMDiffPseudoRiemannianMetric`, each value installed as the metric
with `toPseudoInnerProductSpace`; its readout `formInChart x₀ (g p).pseudoInner` is the metric in
the chart, `metricInChart`. Every quantity is computed in the chart, where joint continuity is a
statement about the Christoffel symbols of a jointly regular family of matrices, and the scalar
curvature depends only on the germ of the metric (`PseudoRiemannian.scalarCurvatureInChart_congr`).

## ii. Key results

* `PseudoRiemannian.pseudoLeviCivitaConnection_congr_of_eventuallyEq`: Levi-Civita connections of
  metrics agreeing near `x` agree at `x`.
* `PseudoRiemannian.scalarCurvature_congr_of_eventuallyEq`: so do their scalar curvatures.
* `PseudoRiemannian.continuousAt_scalarCurvature_family`: the scalar curvature of a `C²` family
  is continuous in `(p, x)`.
* `PseudoRiemannian.continuousAt_metricNormSq_family`: `|h_p|²_{g p}` is continuous in `(p, x)`.
* `PseudoRiemannian.continuousAt_inner_sharpL_divergenceBilin_family`: `|div h_p|²_{g p}` is
  continuous in `(p, x)` for a `C¹` family.
* `PseudoRiemannian.continuousAt_perturbation`: for linear perturbations `g₀ + Σ qᵢ hᵢ` and the
  trace-free part `S` of `Σ pᵢ hᵢ`, the scalar curvature, `|S|²` and `|div S|²` are continuous
  in `((q, p), x)`.

## iii. Table of contents

- A. Locality
- B. Continuity in families
- C. Linear perturbations

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LeviCivitaVariation`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth`
-/

public section

open Bundle Set Filter CovariantDerivative PseudoInnerProductSpace
open scoped ContDiff Topology Manifold

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-!
## A. Locality
-/

/-- Locality of the Levi-Civita connection: if two smooth metrics agree near `x`, their
Levi-Civita connections agree at `x` on every field differentiable at `x`. -/
lemma pseudoLeviCivitaConnection_congr_of_eventuallyEq
    {g₁ g₂ : ContMDiffPseudoRiemannianMetric I ∞ E (TangentSpace I : M → Type _)} {x : M}
    (h : ∀ᶠ y in 𝓝 x, g₁.pseudoInner y = g₂.pseudoInner y) {σ : Π x : M, TangentSpace I x}
    (hσ : MDiffAt (T% σ) x) :
    (letI := g₁.toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M σ x) =
      (letI := g₂.toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M σ x) := by
  have hT :
      (letI := g₁.toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M).torsion x = 0 := by
    let _ := g₁.toPseudoInnerProductSpace
    rw [(isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I).torsion]
    rfl
  have hpar : (letI := g₁.toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M).homBundle
      ((letI := g₁.toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M).homBundle
        (trivial I M ℝ)) g₁.pseudoInner x = 0 := by
    let _ := g₁.toPseudoInnerProductSpace
    exact (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I).isPseudoMetricCompatible
      |>.homBundle_pseudoInnerSL x
  let _ := g₂.toPseudoInnerProductSpace
  exact (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I
    |>.apply_eq_of_eventuallyEq hT h hpar hσ).symm

/-- Locality of the scalar curvature: if two smooth metrics agree near `x`, their scalar
curvatures agree at `x`. -/
lemma scalarCurvature_congr_of_eventuallyEq [I.Boundaryless] [T2Space M]
    {g₁ g₂ : ContMDiffPseudoRiemannianMetric I ∞ E (TangentSpace I : M → Type _)} {x : M}
    (h : ∀ᶠ y in 𝓝 x, g₁.pseudoInner y = g₂.pseudoInner y) :
    (letI := g₁.toPseudoInnerProductSpace; (pseudoLeviCivitaConnection I M).scalarCurvature x) =
      (letI := g₂.toPseudoInnerProductSpace;
        (pseudoLeviCivitaConnection I M).scalarCurvature x) := by
  have hx : x ∈ (chartAt H x).source := mem_chart_source H x
  have hev : formInChart x g₁.pseudoInner =ᶠ[𝓝 (extChartAt I x x)]
      formInChart x g₂.pseudoInner := by
    have hmem : (extChartAt I x).symm ⁻¹' {y | g₁.pseudoInner y = g₂.pseudoInner y} ∈
        𝓝 (extChartAt I x x) := by
      refine (continuousAt_extChartAt_symm x).preimage_mem_nhds ?_
      rwa [extChartAt_to_inv x]
    filter_upwards [hmem] with z hz
    simp only [formInChart, Set.mem_preimage] at hz ⊢
    rw [hz]
  have e1 := (letI := g₁.toPseudoInnerProductSpace
    scalarCurvature_eq_scalarCurvatureInChart (x₀ := x)
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) hx)
  have e2 := (letI := g₂.toPseudoInnerProductSpace
    scalarCurvature_eq_scalarCurvatureInChart (x₀ := x)
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) hx)
  rw [e1, e2]
  exact scalarCurvatureInChart_congr hev

/-!
## B. Continuity in families
-/

/-- The metric square of forms is continuous in families: if the readouts of `g p` and `h p`
in the chart at `x₀` are `G (p, ·)` and `Hh (p, ·)` for `p` near `p₀`, both continuous at
`(p₀, φ x₀)`, then `(p, x) ↦ |h_p(x)|²_{g p}` is continuous at `(p₀, x₀)`. -/
lemma continuousAt_metricNormSq_family {P : Type*} [TopologicalSpace P]
    (g : P → ContMDiffPseudoRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (h : P → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {G Hh : P × E → E →L[ℝ] E →L[ℝ] ℝ} {p₀ : P} {x₀ : M}
    (hG : ContinuousAt G (p₀, extChartAt I x₀ x₀)) (hH : ContinuousAt Hh (p₀, extChartAt I x₀ x₀))
    (hgG : ∀ᶠ p in 𝓝 p₀, EqOn (formInChart x₀ (g p).pseudoInner) (fun z ↦ G (p, z))
      (extChartAt I x₀).target)
    (hhH : ∀ᶠ p in 𝓝 p₀, EqOn (formInChart x₀ (h p)) (fun z ↦ Hh (p, z))
      (extChartAt I x₀).target) :
    ContinuousAt (fun px : P × M ↦ letI := (g px.1).toPseudoInnerProductSpace
      metricNormSq (h px.1 px.2)) (p₀, x₀) := by
  set traceCLM' : (E →L[ℝ] E) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ)
  have hz₀ : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
  have hinv : (G (p₀, extChartAt I x₀ x₀)).IsInvertible := by
    let _ := (g p₀).toPseudoInnerProductSpace
    have h := hgG.self_of_nhds hz₀
    dsimp only at h
    rw [← h]
    exact isInvertible_metricInChart (I := I) hz₀
  have hc : ContinuousAt (fun px : P × M ↦ (px.1, extChartAt I x₀ px.2)) (p₀, x₀) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt (I := I) x₀).comp (f := Prod.snd)
      (x := (p₀, x₀)) continuousAt_snd)
  have hI : ContinuousAt (fun y ↦ (G y).inverse) (p₀, extChartAt I x₀ x₀) :=
    (hinv.contDiffAt_map_inverse (n := 0)).continuousAt.comp hG
  have hA : ContinuousAt (fun y ↦ ((G y).inverse).comp (Hh y)) (p₀, extChartAt I x₀ x₀) :=
    hI.clm_comp hH
  have hHf : ContinuousAt (fun y ↦ (Hh y).flip) (p₀, extChartAt I x₀ x₀) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.continuousAt.comp hH
  have h1 := ContinuousAt.comp (x := (p₀, x₀))
    (g := fun y ↦ traceCLM' ((((G y).inverse).comp (Hh y)).comp (((G y).inverse).comp
      (Hh y).flip)))
    (traceCLM'.continuous.continuousAt.comp (hA.clm_comp (hI.clm_comp hHf))) hc
  refine h1.congr ?_
  have hsrc : ∀ᶠ px : P × M in 𝓝 (p₀, x₀), px.2 ∈ (chartAt H x₀).source :=
    continuousAt_snd.preimage_mem_nhds
      ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
  filter_upwards [hsrc, continuousAt_fst.eventually hgG, continuousAt_fst.eventually hhH]
    with px hx hp hq
  let _ := (g px.1).toPseudoInnerProductSpace
  have hz : extChartAt I x₀ px.2 ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by simpa using hx)
  simp only [Function.comp_apply]
  rw [metricNormSq_eq_trace_inChart hx]
  have e1 : metricInChart I x₀ (extChartAt I x₀ px.2) = G (px.1, extChartAt I x₀ px.2) := hp hz
  rw [e1, hq hz]
  rfl

/-- The scalar curvature is continuous in smooth families: if the readouts of `g p` in the chart
at `x₀` are `G (p, ·)` for `p` near `p₀`, with `G` of class `C²` at `(p₀, φ x₀)`, then
`(p, x) ↦ scal_{g p}(x)` is continuous at `(p₀, x₀)`. -/
lemma continuousAt_scalarCurvature_family [I.Boundaryless] [T2Space M]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (g : P → ContMDiffPseudoRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {G : P × E → E →L[ℝ] E →L[ℝ] ℝ} {p₀ : P} {x₀ : M}
    (hG : ContDiffAt ℝ 2 G (p₀, extChartAt I x₀ x₀))
    (hgG : ∀ᶠ p in 𝓝 p₀, EqOn (formInChart x₀ (g p).pseudoInner) (fun z ↦ G (p, z))
      (extChartAt I x₀).target) :
    ContinuousAt (fun px : P × M ↦ letI := (g px.1).toPseudoInnerProductSpace
      (pseudoLeviCivitaConnection I M).scalarCurvature px.2) (p₀, x₀) := by
  have hz₀ : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
  have hinv : (G (p₀, extChartAt I x₀ x₀)).IsInvertible := by
    let _ := (g p₀).toPseudoInnerProductSpace
    have h := hgG.self_of_nhds hz₀
    dsimp only at h
    rw [← h]
    exact isInvertible_metricInChart (I := I) hz₀
  have hc : ContinuousAt (fun px : P × M ↦ (px.1, extChartAt I x₀ px.2)) (p₀, x₀) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt (I := I) x₀).comp (f := Prod.snd)
      (x := (p₀, x₀)) continuousAt_snd)
  have h1 := ContinuousAt.comp (x := (p₀, x₀))
    (g := fun p : P × E ↦ scalarCurvatureInChart (fun z ↦ G (p.1, z)) p.2)
    (continuousAt_scalarCurvatureInChart_family hG hinv) hc
  refine h1.congr ?_
  have hsrc : ∀ᶠ px : P × M in 𝓝 (p₀, x₀), px.2 ∈ (chartAt H x₀).source :=
    continuousAt_snd.preimage_mem_nhds
      ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
  filter_upwards [hsrc, continuousAt_fst.eventually hgG] with px hx hp
  let _ := (g px.1).toPseudoInnerProductSpace
  have hz : extChartAt I x₀ px.2 ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by simpa using hx)
  simp only [Function.comp_apply]
  rw [scalarCurvature_eq_scalarCurvatureInChart
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) hx]
  exact (scalarCurvatureInChart_congr
    (Filter.eventuallyEq_of_mem ((isOpen_extChartAt_target x₀).mem_nhds hz) hp)).symm

/-- The divergence is continuous in families: if the readouts of `g p` and `h p` in the chart
at `x₀` are `G (p, ·)` and `Hh (p, ·)` for `p` near `p₀`, both of class `C¹` at `(p₀, φ x₀)`, and
`h_p` is differentiable at `x` for `(p, x)` near `(p₀, x₀)`, then
`(p, x) ↦ ⟪♯ div h_p, ♯ div h_p⟫_{g p}(x)` is continuous at `(p₀, x₀)`. -/
lemma continuousAt_inner_sharpL_divergenceBilin_family [I.Boundaryless]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (g : P → ContMDiffPseudoRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (h : P → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {G Hh : P × E → E →L[ℝ] E →L[ℝ] ℝ} {p₀ : P} {x₀ : M}
    (hG : ContDiffAt ℝ 1 G (p₀, extChartAt I x₀ x₀))
    (hH : ContDiffAt ℝ 1 Hh (p₀, extChartAt I x₀ x₀))
    (hgG : ∀ᶠ p in 𝓝 p₀, EqOn (formInChart x₀ (g p).pseudoInner) (fun z ↦ G (p, z))
      (extChartAt I x₀).target)
    (hhH : ∀ᶠ p in 𝓝 p₀, EqOn (formInChart x₀ (h p)) (fun z ↦ Hh (p, z))
      (extChartAt I x₀).target)
    (hh : ∀ᶠ px : P × M in 𝓝 (p₀, x₀), MDiffAt (TB% (h px.1)) px.2) :
    ContinuousAt (fun px : P × M ↦ letI := (g px.1).toPseudoInnerProductSpace
      pseudoInner ℝ (sharpL (TangentSpace I px.2)
          ((pseudoLeviCivitaConnection I M).divergenceBilin (h px.1) px.2))
        (sharpL (TangentSpace I px.2)
          ((pseudoLeviCivitaConnection I M).divergenceBilin (h px.1) px.2))) (p₀, x₀) := by
  have hz₀ : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
  have hinv : (G (p₀, extChartAt I x₀ x₀)).IsInvertible := by
    let _ := (g p₀).toPseudoInnerProductSpace
    have h := hgG.self_of_nhds hz₀
    dsimp only at h
    rw [← h]
    exact isInvertible_metricInChart (I := I) hz₀
  have hc : ContinuousAt (fun px : P × M ↦ (px.1, extChartAt I x₀ px.2)) (p₀, x₀) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt (I := I) x₀).comp (f := Prod.snd)
      (x := (p₀, x₀)) continuousAt_snd)
  have hD : ContinuousAt (fun y : P × E ↦
      divergenceInChart (fun z ↦ G (y.1, z)) (fun z ↦ Hh (y.1, z)) y.2)
      (p₀, extChartAt I x₀ x₀) :=
    (contDiffAt_divergenceInChart_family hG hH hinv).continuousAt
  have hI : ContinuousAt (fun y ↦ (G y).inverse) (p₀, extChartAt I x₀ x₀) :=
    (hinv.contDiffAt_map_inverse (n := 0)).continuousAt.comp hG.continuousAt
  have h2 : ContinuousAt (fun y : P × E ↦ (G y).inverse
      (divergenceInChart (fun z ↦ G (y.1, z)) (fun z ↦ Hh (y.1, z)) y.2))
      (p₀, extChartAt I x₀ x₀) := hI.clm_apply hD
  have h3 : ContinuousAt (fun y : P × E ↦
      divergenceInChart (fun z ↦ G (y.1, z)) (fun z ↦ Hh (y.1, z)) y.2 ((G y).inverse
      (divergenceInChart (fun z ↦ G (y.1, z)) (fun z ↦ Hh (y.1, z)) y.2)))
      (p₀, extChartAt I x₀ x₀) := hD.clm_apply h2
  have h1 := h3.comp (x := (p₀, x₀)) hc
  refine h1.congr ?_
  have hsrc : ∀ᶠ px : P × M in 𝓝 (p₀, x₀), px.2 ∈ (chartAt H x₀).source :=
    continuousAt_snd.preimage_mem_nhds
      ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
  have hH1 : ∀ᶠ px : P × M in 𝓝 (p₀, x₀), ContDiffAt ℝ 1 Hh (px.1, extChartAt I x₀ px.2) :=
    hc.eventually (hH.eventually (by simp))
  filter_upwards [hsrc, continuousAt_fst.eventually hgG, continuousAt_fst.eventually hhH, hh, hH1]
    with px hx hp hq hhx hHx
  let _ := (g px.1).toPseudoInnerProductSpace
  set e := trivializationAt E (TangentSpace I) x₀
  have hz : extChartAt I x₀ px.2 ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by simpa using hx)
  have hT : (extChartAt I x₀).target ∈ 𝓝 (extChartAt I x₀ px.2) :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hGe : metricInChart I x₀ =ᶠ[𝓝 (extChartAt I x₀ px.2)] fun z ↦ G (px.1, z) :=
    Filter.eventuallyEq_of_mem hT hp
  have hHe : formInChart x₀ (h px.1) =ᶠ[𝓝 (extChartAt I x₀ px.2)] fun z ↦ Hh (px.1, z) :=
    Filter.eventuallyEq_of_mem hT hq
  have hdiff : DifferentiableAt ℝ (formInChart x₀ (h px.1)) (extChartAt I x₀ px.2) := by
    have hι : ContDiff ℝ ω (fun z : E ↦ (px.1, z)) := contDiff_const.prodMk contDiff_id
    have h2 : DifferentiableAt ℝ (fun z ↦ Hh (px.1, z)) (extChartAt I x₀ px.2) :=
      (ContDiffAt.comp (g := Hh) (f := fun z : E ↦ (px.1, z)) (extChartAt I x₀ px.2) hHx
        (hι.contDiffAt.of_le le_top)).differentiableAt one_ne_zero
    exact h2.congr_of_eventuallyEq hHe
  have hom : ((pseudoLeviCivitaConnection I M).divergenceBilin (h px.1) px.2).comp
    (e.symmL ℝ px.2) =
      divergenceInChart (fun z ↦ G (px.1, z)) (fun z ↦ Hh (px.1, z)) (extChartAt I x₀ px.2) := by
    ext v
    rw [ContinuousLinearMap.comp_apply,
      divergenceBilin_symmL_eq_divergenceInChart
        (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I)
        hx hhx hdiff, divergenceInChart_congr hGe hHe]
  simp only [Function.comp_apply]
  have e1 : metricInChart I x₀ (extChartAt I x₀ px.2) = G (px.1, extChartAt I x₀ px.2) := hp hz
  rw [inner_sharpL_self_eq_inChart hx, hom, e1]

/-!
## C. Linear perturbations
-/

/-- Curvature and trace-free parts of linear perturbations vary continuously: for metrics `g q`
equal to `g₀ + Σ qᵢ hᵢ` for `q` near `q₀`, with smooth `hᵢ`, and fields `S (q, p)` equal to
`h_p - (tr_{g q} h_p / c) g q` with `h_p = Σ pᵢ hᵢ` (the trace-free part of `h_p` for
`c = dim M`), the scalar curvature of `g q`, `|S (q, p)|²_{g q}` and
`⟪♯ div S (q, p), ♯ div S (q, p)⟫_{g q}` are continuous in `((q, p), x)` at `((q₀, p₀), x₀)`. -/
lemma continuousAt_perturbation [I.Boundaryless] [T2Space M] {ι : Type*} [Fintype ι]
    (g₀ : ContMDiffPseudoRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (h : ι → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hh : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (TB% h i))
    (g : (ι → ℝ) → ContMDiffPseudoRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {q₀ : ι → ℝ} (hg : ∀ᶠ q in 𝓝 q₀, ∀ x, (g q).pseudoInner x = g₀.pseudoInner x + ∑ i, q i • h i x)
    (S : (ι → ℝ) × (ι → ℝ) → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (c : ℝ)
    (hS : ∀ qp x, letI := (g qp.1).toPseudoInnerProductSpace
      S qp x = ∑ i, qp.2 i • h i x -
        ((metricTrace (∑ i, qp.2 i • h i x) / c) • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))
    (hSd : ∀ qp x, MDiffAt (TB% S qp) x) (p₀ : ι → ℝ) (x₀ : M) :
    ContinuousAt (fun y : ((ι → ℝ) × (ι → ℝ)) × M ↦ letI := (g y.1.1).toPseudoInnerProductSpace
      (pseudoLeviCivitaConnection I M).scalarCurvature y.2) ((q₀, p₀), x₀) ∧
    ContinuousAt (fun y : ((ι → ℝ) × (ι → ℝ)) × M ↦ letI := (g y.1.1).toPseudoInnerProductSpace
      metricNormSq (S y.1 y.2)) ((q₀, p₀), x₀) ∧
    ContinuousAt (fun y : ((ι → ℝ) × (ι → ℝ)) × M ↦ letI := (g y.1.1).toPseudoInnerProductSpace
      pseudoInner ℝ (sharpL (TangentSpace I y.2)
        ((pseudoLeviCivitaConnection I M).divergenceBilin (S y.1) y.2))
        (sharpL (TangentSpace I y.2)
          ((pseudoLeviCivitaConnection I M).divergenceBilin (S y.1) y.2))) ((q₀, p₀), x₀) := by
  have : IsManifold I (∞ + 1) M := by
    rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]
    infer_instance
  have hT : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  have hz₀ : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
  have hG₀ : ContDiffOn ℝ ∞ (formInChart x₀ g₀.pseudoInner) (extChartAt I x₀).target :=
    contDiffOn_formInChart g₀.contMDiff.contMDiffOn
  have hHi (i : ι) : ContDiffOn ℝ ∞ (formInChart x₀ (h i)) (extChartAt I x₀).target :=
    contDiffOn_formInChart (hh i).contMDiffOn
  have hc1 (i : ι) : ContDiff ℝ ∞ (fun qp : (ι → ℝ) × (ι → ℝ) ↦ qp.1 i) :=
    (contDiff_apply ℝ (fun _ ↦ ℝ) i).comp contDiff_fst
  have hc2 (i : ι) : ContDiff ℝ ∞ (fun qp : (ι → ℝ) × (ι → ℝ) ↦ qp.2 i) :=
    (contDiff_apply ℝ (fun _ ↦ ℝ) i).comp contDiff_snd
  obtain ⟨Gp, hGp_def⟩ : ∃ Gp : ((ι → ℝ) × (ι → ℝ)) × E → E →L[ℝ] E →L[ℝ] ℝ,
      Gp = fun y ↦ formInChart x₀ g₀.pseudoInner y.2 + ∑ i, y.1.1 i • formInChart x₀ (h i) y.2 :=
    ⟨_, rfl⟩
  obtain ⟨Ap, hAp_def⟩ : ∃ Ap : ((ι → ℝ) × (ι → ℝ)) × E → E →L[ℝ] E →L[ℝ] ℝ,
      Ap = fun y ↦ ∑ i, y.1.2 i • formInChart x₀ (h i) y.2 := ⟨_, rfl⟩
  obtain ⟨Hp, hHp_def⟩ : ∃ Hp : ((ι → ℝ) × (ι → ℝ)) × E → E →L[ℝ] E →L[ℝ] ℝ,
      Hp = fun y ↦ Ap y -
        (LinearMap.trace ℝ E (((Gp y).inverse).comp (Ap y)).toLinearMap / c) • Gp y := ⟨_, rfl⟩
  have hGp : ContDiffAt ℝ ∞ Gp ((q₀, p₀), extChartAt I x₀ x₀) := by
    rw [hGp_def]
    exact (ContDiffAt.comp (g := formInChart x₀ g₀.pseudoInner) (f := Prod.snd)
      ((q₀, p₀), extChartAt I x₀ x₀) (hG₀.contDiffAt (hT.mem_nhds hz₀)) contDiffAt_snd).add
      (contDiffAt_sum_smul_family hT hHi hc1 hz₀)
  have hAp : ContDiffAt ℝ ∞ Ap ((q₀, p₀), extChartAt I x₀ x₀) := by
    rw [hAp_def]
    exact contDiffAt_sum_smul_family hT hHi hc2 hz₀
  have hgG : ∀ᶠ qp in 𝓝 (q₀, p₀), EqOn (formInChart x₀ (g qp.1).pseudoInner)
      (fun z ↦ Gp (qp, z)) (extChartAt I x₀).target := by
    filter_upwards [continuousAt_fst.eventually hg] with qp hq z _
    have hfun : (g qp.1).pseudoInner = fun x ↦ g₀.pseudoInner x + ∑ i, qp.1 i • h i x := funext hq
    rw [hfun, formInChart_add_sum_smul, hGp_def]
  have hinv : (Gp ((q₀, p₀), extChartAt I x₀ x₀)).IsInvertible := by
    let _ := (g q₀).toPseudoInnerProductSpace
    have e : metricInChart I x₀ (extChartAt I x₀ x₀) = Gp ((q₀, p₀), extChartAt I x₀ x₀) :=
      hgG.self_of_nhds hz₀
    rw [← e]
    exact isInvertible_metricInChart (I := I) hz₀
  have hHp : ContDiffAt ℝ ∞ Hp ((q₀, p₀), extChartAt I x₀ x₀) := by
    rw [hHp_def]
    exact contDiffAt_sub_trace_smul_family hGp hAp hinv c
  have hhH : ∀ᶠ qp in 𝓝 (q₀, p₀), EqOn (formInChart x₀ (S qp)) (fun z ↦ Hp (qp, z))
      (extChartAt I x₀).target := by
    filter_upwards [hgG] with qp hG z hz
    let _ := (g qp.1).toPseudoInnerProductSpace
    have hx : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
      simpa using (extChartAt I x₀).map_target hz
    have hSfun : S qp = fun x ↦ (∑ i, qp.2 i • h i x) -
        ((metricTrace (∑ i, qp.2 i • h i x) / c) • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := funext (hS qp)
    have htr := metricTrace_eq_trace_inChart (h := fun x ↦ ∑ i, qp.2 i • h i x) hx
    rw [(extChartAt I x₀).right_inv hz] at htr
    have hGz : metricInChart I x₀ z = Gp (qp, z) := hG hz
    have hAz : formInChart x₀ (fun x ↦ ∑ i, qp.2 i • h i x) z = Ap (qp, z) := by
      rw [formInChart_sum_smul, hAp_def]
    rw [hSfun, formInChart_sub,
      formInChart_smul (fun x ↦ metricTrace (∑ i, qp.2 i • h i x) / c),
      ← metricInChart_eq_formInChart, htr, hGz, hAz, hHp_def]
  have h2 : (2 : ℕ∞ω) ≤ ∞ := by simp
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by simp
  refine ⟨?_, ?_, ?_⟩
  · exact continuousAt_scalarCurvature_family (fun qp : (ι → ℝ) × (ι → ℝ) ↦ g qp.1)
      (hGp.of_le h2) hgG
  · exact continuousAt_metricNormSq_family (fun qp : (ι → ℝ) × (ι → ℝ) ↦ g qp.1) S
      hGp.continuousAt hHp.continuousAt hgG hhH
  · exact continuousAt_inner_sharpL_divergenceBilin_family
      (fun qp : (ι → ℝ) × (ι → ℝ) ↦ g qp.1) S (hGp.of_le h1) (hHp.of_le h1) hgG hhH
      (Eventually.of_forall fun y ↦ hSd y.1 y.2)

end PseudoRiemannian
