/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Basic
import PhyslibAlpha.Mathematics.ForMathlib.ContinuousLinearMap

/-!
# Pseudo-Riemannian metrics in a chart

The coordinate expression of a metric tensor on a manifold with corners.

## i. Overview

The tangent bundle trivialization reads any field of bilinear forms in a coordinate frame.
On the target of an extended chart the metric remains symmetric and nondegenerate. Its
regularity is that of the section whenever the tangent bundle atlas has the same regularity.

## ii. Key results

- `PseudoRiemannian.pseudoInner_eq_metricInChart` evaluates the metric on tangent vectors.
- `PseudoRiemannian.isInvertible_metricInChart` identifies vectors with covectors.
- `PseudoRiemannian.contDiffOn_metricInChart` gives regularity up to the chart boundary.

## iii. Table of contents

- A. Bilinear forms in a tangent frame
- B. Reading the metric in a tangent frame

## iv. References

- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Chapter 3.
  [ref: oneill_1983_semi_riemannian]

-/

@[expose] public section

open Bundle FiberBundle Set Filter NormedSpace ContinuousLinearMap PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace PseudoRiemannian

variable [IsManifold I 1 M]

/-!

## A. Bilinear forms in a tangent frame

-/

/-- The field at the inverse chart image of `z`, read in the tangent frame of this chart. -/
noncomputable def formInChart (x₀ : M)
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
    (fun x ↦ TangentSpace I x →L[ℝ] ℝ) x₀ ((extChartAt I x₀).symm z) x₀ ((extChartAt I x₀).symm z)
    (h ((extChartAt I x₀).symm z))

/-- A bilinear form field in the chart is just the readout of a section of the
iterated Hom bundle. A `C^n` section has `C^n` components in a `C^n` tangent bundle atlas. -/
lemma contDiffOn_formInChart_of_contMDiffVectorBundle {n : ℕ∞ω} [IsManifold I n M]
    [ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I] {x₀ : M}
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (h y))
        (chartAt H x₀).source) :
    ContDiffOn ℝ n (formInChart x₀ h) (extChartAt I x₀).target := by
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := toNormedSpace
  have : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) :=
    fun _ ↦ inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))
  let e := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀
  have he : (chartAt H x₀).source ⊆ e.baseSet := by simp [e]
  have hr := (e.contMDiffOn_section_iff (s := h) (chartAt H x₀).open_source he).mp hh
  rw [← contMDiffOn_iff_contDiffOn]
  exact hr.comp (contMDiffOn_extChartAt_symm x₀) (fun z hz ↦ by
    simpa using (extChartAt I x₀).map_target hz)

/-!

## B. Reading the metric in a tangent frame

-/

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

variable (I) in
/-- The metric in the tangent frame of the chart centred at `x₀`. -/
noncomputable def metricInChart (x₀ : M) : E → E →L[ℝ] E →L[ℝ] ℝ :=
  formInChart x₀ (fun x ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I x))

variable {x₀ x : M}

/-- The metric components at a chart point are the pairings of the coordinate vectors. -/
lemma metricInChart_apply (hx : x ∈ (chartAt H x₀).source) (v w : E) :
    metricInChart I x₀ (extChartAt I x₀ x) v w =
      pseudoInner ℝ ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x w) := by
  have hx' : (extChartAt I x₀).symm (extChartAt I x₀ x) = x :=
    (extChartAt I x₀).left_inv (by rwa [extChartAt_source])
  have hxT : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  rw [metricInChart, formInChart, hx', inCoordinates_apply_eq₂ hxT hxT (by simp)]
  simp [Trivialization.symmL_apply _ hxT]
  exact PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) (E := TangentSpace I x) _ _

/-- The pairing of two tangent vectors is the metric components
applied to their chart readouts. -/
lemma pseudoInner_eq_metricInChart (hx : x ∈ (chartAt H x₀).source) (u v : TangentSpace I x) :
    pseudoInner ℝ u v = metricInChart I x₀ (extChartAt I x₀ x)
      ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x u)
      ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v) := by
  have hxT : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  rw [metricInChart_apply hx, Trivialization.symmL_continuousLinearMapAt _ hxT,
    Trivialization.symmL_continuousLinearMapAt _ hxT]

/-- On the chart target, every point is the chart image of a point of the chart source. -/
lemma metricInChart_apply_of_mem_target {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (v w : E) :
    metricInChart I x₀ z v w =
      pseudoInner ℝ ((trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm z) v)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm z) w) := by
  have hzs : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa using (extChartAt I x₀).map_target hz
  conv_lhs => rw [← (extChartAt I x₀).right_inv hz]
  exact metricInChart_apply hzs v w

/-- The metric components are symmetric on the chart target. -/
lemma metricInChart_comm {z : E} (hz : z ∈ (extChartAt I x₀).target) (v w : E) :
    metricInChart I x₀ z v w = metricInChart I x₀ z w v := by
  rw [metricInChart_apply_of_mem_target hz, metricInChart_apply_of_mem_target hz,
    real_pseudoInner_comm]

/-- In finite dimension the metric components give an isomorphism of `E` onto its dual
at every point of the chart target. -/
lemma isInvertible_metricInChart [FiniteDimensional ℝ E] {z : E}
    (hz : z ∈ (extChartAt I x₀).target) : (metricInChart I x₀ z).IsInvertible := by
  have hzT : (extChartAt I x₀).symm z ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa using (extChartAt I x₀).map_target hz
  refine (ContinuousLinearMap.isInvertible_iff_nondegenerate _).mpr fun v hv ↦ ?_
  have h0 : (trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm z) v = 0 :=
    PseudoInnerProductSpace.pseudoInner_nondegenerate (𝕜 := ℝ) _ fun u ↦ by
      have h := hv ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ
        ((extChartAt I x₀).symm z) u)
      rwa [metricInChart_apply_of_mem_target hz,
        Trivialization.symmL_continuousLinearMapAt _ hzT] at h
  rw [← Trivialization.continuousLinearMapAt_symmL (R := ℝ) _ hzT v, h0, map_zero]

/-- Coordinate regularity of the metric from base and tangent bundle regularity of
the same order, in arbitrary dimension. -/
lemma contDiffOn_metricInChart_of_contMDiffVectorBundle
    {n : ℕ∞ω} [IsManifold I n M] [ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I]
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] (x₀ : M) :
    ContDiffOn ℝ n (metricInChart I x₀) (extChartAt I x₀).target :=
  contDiffOn_formInChart_of_contMDiffVectorBundle
    (contMDiff_pseudoInnerSL I n E (TangentSpace I : M → Type _)).contMDiffOn

/-- A `C^n` metric has `C^n` components on the chart target. -/
lemma contDiffOn_metricInChart {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] (x₀ : M) :
    ContDiffOn ℝ n (metricInChart I x₀) (extChartAt I x₀).target := by
  have : IsManifold I n M := .of_le (n := n + 1) le_self_add
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact contDiffOn_metricInChart_of_contMDiffVectorBundle x₀

end PseudoRiemannian
