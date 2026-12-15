/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricTrace
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoAdjoint

/-!
# Metric traces on a nondegenerate hyperplane

Let `L : U → W` be an isometric embedding of pseudo-inner product spaces whose image is the
orthogonal complement of a non-null vector `n`, as the tangent space of a hypersurface sits in the
ambient space.

## i. Overview

A bilinear form `h` of `W` restricts to `h (L ·, L ·)` on `U`, and the two metric
traces differ by the normal term: `tr_U h (L ·, L ·) = tr_W h - h(n, n) / ⟪n, n⟫`. The raised
restriction is `L^† (♯ h) L`, so this is the trace splitting
`PseudoInnerProductSpace.trace_eq_trace_adjoint_comp_add` read on bilinear forms. No positivity
is used. The metric trace of `⟪A ·, ·⟫` is the trace of `A`.

## ii. Key results

* `PseudoInnerProductSpace.metricTrace_pseudoInnerSL_comp`: `tr_g ⟪A ·, ·⟫ = tr A`.
* `PseudoInnerProductSpace.sharpL_eq_adjoint_sharpL`: the raised restriction is `L^† (♯ h) L`.
* `PseudoInnerProductSpace.metricTrace_eq_sub_of_isometry`: the metric trace of a restriction to a
  nondegenerate hyperplane, `tr_U h (L ·, L ·) = tr_W h - h(n, n) / ⟪n, n⟫`.

## iii. Table of contents

- A. Metric traces on a nondegenerate hyperplane

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapters 2 and 4.
-/

/-!
## A. Metric traces on a nondegenerate hyperplane
-/

public section

open Module

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

/-- The metric trace of `⟪A ·, ·⟫` is the trace of `A`: raising the second slot gives back
`A`. -/
lemma metricTrace_pseudoInnerSL_comp (A : V →L[ℝ] V) :
    metricTrace ((pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) ∘L A) = LinearMap.trace ℝ V A := by
  have h : ((sharpL V).comp ((pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) ∘L A)).toLinearMap = A := by
    ext v
    exact sharpL_pseudoInnerSL (A v)
  rw [metricTrace_eq_trace_sharpL, h]

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  [IsTopologicalAddGroup U] [ContinuousSMul ℝ U] [T2Space U] [FiniteDimensional ℝ U]
  [PseudoInnerProductSpace ℝ U]

/-- The raised restriction of a bilinear form is `L^† (♯ h) L`: for `k = h (L ·, L ·)`,
`♯ (k u) = L^† (♯ (h (L u)))`. -/
lemma sharpL_eq_adjoint_sharpL {L : U →L[ℝ] V} {h : V →L[ℝ] V →L[ℝ] ℝ}
    {k : U →L[ℝ] U →L[ℝ] ℝ} (hk : ∀ u v, k u v = h (L u) (L v)) (u : U) :
    sharpL U (k u) = adjoint L (sharpL V (h (L u))) := by
  rw [adjoint_apply, pseudoInnerSL_sharpL]
  congr 1
  ext v
  exact hk u v

/-- The metric trace of a restriction to a nondegenerate hyperplane: if `L : U → V` is
isometric with image `n^⊥`, `⟪n, n⟫ ≠ 0`, the restriction `k = h (L ·, L ·)` has
`tr_U k = tr_V h - h(n, n) / ⟪n, n⟫`. -/
lemma metricTrace_eq_sub_of_isometry {L : U →L[ℝ] V}
    (hL : ∀ u v, pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v) {n : V} (hn : ∀ u,
      pseudoInner ℝ n (L u) = 0)
    (hnn : pseudoInner ℝ n n ≠ 0) (hdim : finrank ℝ V = finrank ℝ U + 1) {h : V →L[ℝ] V →L[ℝ] ℝ}
    {k : U →L[ℝ] U →L[ℝ] ℝ} (hk : ∀ u v, k u v = h (L u) (L v)) :
    metricTrace k = metricTrace h - h n n / pseudoInner ℝ n n := by
  have key := trace_eq_trace_adjoint_comp_add hL hn hnn hdim ((sharpL V).comp h).toLinearMap
  have hc : ((sharpL U).comp k).toLinearMap =
      (adjoint L).toLinearMap ∘ₗ ((sharpL V).comp h).toLinearMap ∘ₗ L.toLinearMap := by
    ext u
    exact sharpL_eq_adjoint_sharpL hk u
  rw [metricTrace_eq_trace_sharpL, metricTrace_eq_trace_sharpL, hc]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
    pseudoInner_sharpL_left] at key ⊢
  linarith

end PseudoInnerProductSpace
