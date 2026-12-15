/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart.ReducedRicciFamily

/-!
# Uniform estimates for the first-order part of the reduced Ricci operator

On a compact set `K` of invertible metric values, the first-order part
`Q = reducedRicciFirstOrder` of the reduced Ricci operator obeys
`‖Q(G, P) − Q(G, R)‖ ≤ C (‖P‖ + ‖R‖) ‖P − R‖` and
`‖Q(G, P) − Q(H, R)‖ ≤ C ((‖P‖ + ‖R‖) ‖P − R‖ + ‖G − H‖ ‖R‖²)`, for all first derivatives `P`,
`R`.

## i. Overview

Both follow from the analyticity of `Q` at invertible `G` and its homogeneity of degree two
in `P`.

## ii. Key results

* `PseudoRiemannian.exists_norm_reducedRicciFirstOrder_sub_le`: the estimate at a common metric
  value.
* `PseudoRiemannian.exists_norm_reducedRicciFirstOrder_sub_le_of_metrics`: the estimate when both
  the metric value and its first derivative vary.

## iii. Table of contents

- A. Uniform estimates for the first-order part of the reduced Ricci operator

## iv. References

* The first-order operator `reducedRicciFirstOrder` in `CurvatureInChart.ReducedRicciFamily`.
-/

/-!
## A. Uniform estimates for the first-order part of the reduced Ricci operator
-/

public section

open ContinuousLinearMap Filter Set
open scoped Topology ContDiff

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Form" => E →L[ℝ] E →L[ℝ] ℝ

/-- Uniform control of the first-order part of reduced Ricci at a common metric value, for arbitrary
first derivatives and metric values in a compact subset of the invertible locus. -/
lemma exists_norm_reducedRicciFirstOrder_sub_le {K : Set Form} (hK : IsCompact K)
    (hi : ∀ G ∈ K, G.IsInvertible) : ∃ C : ℝ, 0 ≤ C ∧ ∀ G ∈ K, ∀ P R : E →L[ℝ] Form,
      ‖reducedRicciFirstOrder G P - reducedRicciFirstOrder G R‖ ≤
        C * (‖P‖ + ‖R‖) * ‖P - R‖ :=
  hK.exists_norm_sub_le_of_quadratic_lines (𝕜 := ℝ)
    (q := fun p ↦ reducedRicciFirstOrder p.1 p.2)
    (fun G h ↦ (analyticAt_reducedRicciFirstOrder 0 (hi G h)).contDiffAt)
    (fun G _ P ↦ Eventually.of_forall (reducedRicciFirstOrder_smul G P))

/-- A comparison estimate allowing both the metric and its first derivative to vary.
The compact metric set may be disconnected. The estimate is global in both derivative
arguments. -/
lemma exists_norm_reducedRicciFirstOrder_sub_le_of_metrics {K : Set Form} (hK : IsCompact K)
    (hi : ∀ G ∈ K, G.IsInvertible) : ∃ C : ℝ, 0 ≤ C ∧ ∀ G ∈ K, ∀ H ∈ K, ∀ P R : E →L[ℝ] Form,
      ‖reducedRicciFirstOrder G P - reducedRicciFirstOrder H R‖ ≤
        C * ((‖P‖ + ‖R‖) * ‖P - R‖ + ‖G - H‖ * ‖R‖ ^ 2) :=
  hK.exists_norm_sub_le_add_of_quadratic_lines (𝕂 := ℝ)
    (q := fun p ↦ reducedRicciFirstOrder p.1 p.2)
    (fun G h ↦ (analyticAt_reducedRicciFirstOrder 0 (hi G h)).contDiffAt)
    (fun G _ P ↦ Eventually.of_forall (reducedRicciFirstOrder_smul G P))

end PseudoRiemannian
