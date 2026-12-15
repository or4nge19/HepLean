/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Lipschitz continuity of convolution

Convolution against an integrable function multiplies a Lipschitz constant by its `L¹` norm and
the norm of the continuous bilinear pairing (`LipschitzWith.convolution_right`).

## i. Overview

The measure is
arbitrary, and the convolution is assumed to exist at every point.

## ii. Key results

* `LipschitzWith.convolution_right`

## iii. Table of contents

- A. Lipschitz continuity of convolution

## iv. References

* `Mathlib.Analysis.Convolution`
* `Mathlib.Topology.MetricSpace.Lipschitz`
-/

/-!
## A. Lipschitz continuity of convolution
-/

@[expose] public section

open MeasureTheory ContinuousLinearMap
open scoped Convolution NNReal

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup G] [MeasurableSpace G]
  [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- Convolution preserves a Lipschitz bound, scaled by the pairing norm and the `L¹` norm of the
left factor. -/
lemma LipschitzWith.convolution_right {g : G → E'} {K : ℝ≥0}
    (hg : LipschitzWith K g) (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {μ : Measure G}
    (hf : Integrable f μ) (hfg : ConvolutionExists f g L μ) :
    LipschitzWith (‖L‖₊ * K * (∫ t, ‖f t‖ ∂μ).toNNReal) (f ⋆[L, μ] g) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, convolution, convolution, ← integral_sub (hfg x) (hfg y)]
  calc
    ‖∫ t, L (f t) (g (x - t)) - L (f t) (g (y - t)) ∂μ‖
        ≤ ∫ t, ‖L‖ * ‖f t‖ * ((K : ℝ) * dist x y) ∂μ :=
      norm_integral_le_of_norm_le ((hf.norm.const_mul _).mul_const _) (by
        filter_upwards with t
        rw [← map_sub]
        exact (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left
          (by simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using
            hg.dist_le_mul (x - t) (y - t)) (mul_nonneg (norm_nonneg L) (norm_nonneg (f t)))))
    _ = (‖L‖₊ * K * (∫ t, ‖f t‖ ∂μ).toNNReal : ℝ≥0) * dist x y := by
      rw [integral_mul_const, integral_const_mul]
      simp only [NNReal.coe_mul, coe_nnNorm,
        Real.coe_toNNReal _ (integral_nonneg fun t ↦ norm_nonneg (f t))]
      ring
