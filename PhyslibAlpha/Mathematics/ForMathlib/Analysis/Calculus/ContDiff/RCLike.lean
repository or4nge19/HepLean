/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Mixed

/-!
# Strict differentiability at the regularity `minSmoothness 𝕜 1`

A map `C^n` at `x` with `minSmoothness 𝕜 1 ≤ n` is strictly differentiable at `x`, over any
nontrivially normed field: over `ℝ` or `ℂ` through Mathlib's `C¹` form, elsewhere through
analyticity.

## i. Overview

A real map `C¹` within a convex set `s`, whose derivative within `s` at `x` is
antilipschitz, is antilipschitz near `x` within `s`, corners included.

**Implementation notes**

Off `RCLike`, `minSmoothness 𝕜 1` is `ω`, because the `C¹` proof is the mean value inequality.

## ii. Key results

* `ContDiffAt.hasStrictFDerivAt_of_minSmoothness`: strict differentiability over any nontrivially
  normed field; Mathlib's `ContDiffAt.hasStrictFDerivAt_fderiv` asks `RCLike`.
* `ContDiffWithinAt.exists_antilipschitzWith`: the injective companion of
  `ContDiffWithinAt.exists_lipschitzOnWith`; the derivative need not be invertible.

## iii. Table of contents

- A. Strict differentiability at the regularity `minSmoothness 𝕜 1`

## iv. References

* `Mathlib.Analysis.Calculus.ContDiff.RCLike`
* `Mathlib.Analysis.Calculus.FDeriv.Analytic`
* `Mathlib.Analysis.Calculus.FDeriv.Symmetric`
-/

/-!
## A. Strict differentiability at the regularity `minSmoothness 𝕜 1`
-/

@[expose] public section

open Set Filter Metric
open scoped ContDiff NNReal Topology

/-- A map `C^n` at `x`, `minSmoothness 𝕜 1 ≤ n`, is strictly differentiable at `x`, over any
nontrivially normed field. -/
lemma ContDiffAt.hasStrictFDerivAt_of_minSmoothness {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : E → F} {x : E} {n : ℕ∞ω} (hf : ContDiffAt 𝕜 n f x)
    (hn : minSmoothness 𝕜 1 ≤ n) : HasStrictFDerivAt f (fderiv 𝕜 f x) x := by
  by_cases hRC : IsRCLikeNormedField 𝕜
  · let _ := IsRCLikeNormedField.rclike 𝕜
    rw [minSmoothness_of_isRCLikeNormedField] at hn
    exact hf.hasStrictFDerivAt_fderiv (one_pos.trans_le hn).ne'
  · rw [minSmoothness_of_not_isRCLikeNormedField hRC] at hn
    exact (hf.of_le hn).analyticAt.hasStrictFDerivAt

/-- A map `C¹` within a convex set `s` at `x ∈ s`, with an antilipschitz derivative within `s` at
`x` where `s` has unique derivatives, is antilipschitz near `x` within `s`. -/
lemma ContDiffWithinAt.exists_antilipschitzWith {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E} {x : E}
    (hf : ContDiffWithinAt ℝ 1 f s x) (hs : Convex ℝ s) (hx : x ∈ s)
    (hu : UniqueDiffWithinAt ℝ s x) {f' : E →L[ℝ] F} (hf' : HasFDerivWithinAt f f' s x)
    {K : ℝ≥0} (hK : AntilipschitzWith K f') :
    ∃ K' : ℝ≥0, ∃ t ∈ 𝓝[s] x, AntilipschitzWith K' (t.domRestrict f) := by
  rcases hf 1 le_rfl with ⟨u, hsu, p, hp⟩
  rcases Metric.mem_nhdsWithin_iff.mp hsu with ⟨ε, ε0, hε⟩
  have hεs : ball x ε ∩ s ⊆ u := fun y hy ↦ hε ⟨hy.1, mem_insert_of_mem _ hy.2⟩
  have hder : ∀ y ∈ ball x ε ∩ s, HasFDerivWithinAt f
      (continuousMultilinearCurryFin1 ℝ E F (p y 1)) (ball x ε ∩ s) y := fun y hy ↦
    (hp.hasFDerivWithinAt one_ne_zero (hεs hy)).mono hεs
  have hcont : ContinuousWithinAt (fun y ↦ continuousMultilinearCurryFin1 ℝ E F (p y 1))
      (ball x ε ∩ s) x :=
    (continuousMultilinearCurryFin1 ℝ E F).continuousAt.comp_continuousWithinAt
      ((hp.cont 1 le_rfl x (hεs ⟨mem_ball_self ε0, hx⟩)).mono hεs)
  have heq : continuousMultilinearCurryFin1 ℝ E F (p x 1) = f' := by
    rw [inter_comm] at hder
    exact (hu.inter (ball_mem_nhds x ε0)).eq (hder x ⟨hx, mem_ball_self ε0⟩)
      (hf'.mono inter_subset_left)
  have hK1 : AntilipschitzWith (K + 1) f' := AntilipschitzWith.of_le_mul_dist fun a b ↦
    (hK.le_mul_dist a b).trans (by gcongr; exact le_add_of_nonneg_right zero_le_one)
  set c : ℝ≥0 := (K + 1)⁻¹ / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcK : c < (K + 1)⁻¹ := half_lt_self (by positivity)
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhdsWithin_iff.1 ((hcont.eventually
    (ball_mem_nhds _ (NNReal.coe_pos.2 hc0))).filter_mono le_rfl)
  have hT : ∀ y ∈ s ∩ (ball x δ ∩ ball x ε), y ∈ ball x ε ∩ s ∧
      ‖continuousMultilinearCurryFin1 ℝ E F (p y 1) - f'‖ ≤ c := fun y hy ↦
    ⟨⟨hy.2.2, hy.1⟩, by
      rw [← heq]
      exact (mem_ball_iff_norm.1 (hδ ⟨hy.2.1, hy.2.2, hy.1⟩)).le⟩
  have happ : ApproximatesLinearOn f f' (s ∩ (ball x δ ∩ ball x ε)) c := fun a ha b hb ↦
    (hs.inter ((convex_ball x δ).inter (convex_ball x ε))
      ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun y hy ↦ (hder y (hT y hy).1).mono fun z hz ↦ (hT z hz).1) (fun y hy ↦ (hT y hy).2)
      hb ha
  exact ⟨((K + 1)⁻¹ - c)⁻¹, _, inter_mem_nhdsWithin s
    (inter_mem (ball_mem_nhds x δ0) (ball_mem_nhds x ε0)), by
      convert! (hK1.domRestrict _).add_lipschitzWith happ.lipschitzWith_sub hcK
      simp⟩
