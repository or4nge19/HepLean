/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The angle from a point of the round sphere

On the unit sphere of an inner product space, with its round metric
(`PseudoRiemannian.sphere.metric`), consider the angle `x ↦ arccos ⟪e, x⟫` from a unit vector `e`.

## i. Overview

Since `arccos` is differentiable exactly off `±1` (`Real.differentiableAt_arccos`), this file
works with the damped angles `ζ_c = arccos (c ⟪e, ·⟫)`, `|c| < 1`: they are smooth everywhere,
and their differentials have norm at most one for the round metric, `(dζ_c w)² ≤ ⟪w, w⟫`.

## ii. Key results

* `PseudoRiemannian.contMDiff_arccos_inner_sphere`: the damped angle is smooth.
* `PseudoRiemannian.mvfderiv_arccos_inner_sphere_sq_le`: its differential is bounded,
  `(dζ_c w)² ≤ ⟪w, w⟫`.

## iii. Table of contents

- A. The angle from a point of the round sphere

## iv. References

* `Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv`
-/

/-!
## A. The angle from a point of the round sphere
-/

public section

open Set Function Real
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (Module.finrank ℝ V = n + 1)]

/-- The damped angle `x ↦ arccos (c ⟪e, x⟫)` from a unit vector `e` is smooth on the unit sphere
for `|c| < 1`. -/
lemma contMDiff_arccos_inner_sphere (e : V) (he : ‖e‖ = 1) {c : ℝ} (hc : |c| < 1) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞
      (fun x : Metric.sphere (0 : V) 1 ↦ arccos (c * inner ℝ e (x : V))) := by
  intro x
  have hu : |c * inner ℝ e (x : V)| < 1 := by
    rw [abs_mul]
    have h1 : |inner ℝ e (x : V)| ≤ 1 := by
      have := abs_real_inner_le_norm e (x : V)
      rwa [he, norm_eq_of_mem_sphere x, one_mul] at this
    calc |c| * |inner ℝ e (x : V)| ≤ |c| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
      _ < 1 := by rw [mul_one]; exact hc
  have hG : ContDiffAt ℝ ∞ (fun y : V ↦ arccos (c * inner ℝ e y)) (x : V) := by
    have h1 : c * inner ℝ e (x : V) ≠ -1 := by
      intro h; rw [h] at hu; norm_num at hu
    have h2 : c * inner ℝ e (x : V) ≠ 1 := by
      intro h; rw [h] at hu; norm_num at hu
    have hlin : ContDiff ℝ ∞ (fun y : V ↦ c * inner ℝ e y) :=
      contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)
    exact ContDiffAt.comp (g := arccos) (f := fun y : V ↦ c * inner ℝ e y) (x : V)
      (Real.contDiffAt_arccos h1 h2) hlin.contDiffAt
  exact hG.contMDiffAt.comp x contMDiff_coe_sphere.contMDiffAt

/-- The differential of the damped angle has norm at most one for the round metric:
`(dζ w)² ≤ ⟪w, w⟫` for `ζ = arccos (c ⟪e, ·⟫)`, `|c| < 1`. With `ξ = dι w ⊥ x`,
`⟪e, ξ⟫² ≤ (1 - ⟪e, x⟫²) ‖ξ‖²` and `c² (1 - u²) ≤ 1 - c² u²`. -/
lemma mvfderiv_arccos_inner_sphere_sq_le (e : V) (he : ‖e‖ = 1) {c : ℝ} (hc : |c| < 1)
    (x : Metric.sphere (0 : V) 1) (w : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun x : Metric.sphere (0 : V) 1 ↦ arccos (c * inner ℝ e (x : V))) x w ^ 2 ≤
      pseudoInner ℝ w w := by
  set u := inner ℝ e (x : V) with hu_def
  set w' := mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : V) 1 → V) x w with hw'_def
  have hx1 : ‖(x : V)‖ = 1 := norm_eq_of_mem_sphere x
  have hu1 : |u| ≤ 1 := by
    have := abs_real_inner_le_norm e (x : V)
    rwa [he, hx1, one_mul] at this
  have hcu : |c * u| < 1 := by
    rw [abs_mul]
    calc |c| * |u| ≤ |c| * 1 := mul_le_mul_of_nonneg_left hu1 (abs_nonneg c)
      _ < 1 := by rw [mul_one]; exact hc
  have hperp : inner ℝ (x : V) w' = 0 :=
    (isQuadricImmersion_coe_sphere (V := V) (n := n)).inner_mvfderiv x w
  have hinner : pseudoInner ℝ w w = inner ℝ w' w' :=
    (isQuadricImmersion_coe_sphere (V := V) (n := n)).inner_metric x w w
  -- the derivative
  have hlin : ContDiff ℝ ∞ (fun y : V ↦ c * inner ℝ e y) :=
    contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)
  have hLs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞
      (fun x : Metric.sphere (0 : V) 1 ↦ c * inner ℝ e (x : V)) :=
    hlin.contMDiff.comp contMDiff_coe_sphere
  have hL : MDiffAt (fun x : Metric.sphere (0 : V) 1 ↦ c * inner ℝ e (x : V)) x :=
    (hLs x).mdifferentiableAt (by simp)
  have hdL : mvfderiv (𝓡 n) (fun x : Metric.sphere (0 : V) 1 ↦ c * inner ℝ e (x : V)) x w =
      c * inner ℝ e w' := by
    have h := mvfderiv_comp_apply (g := fun y : V ↦ c * inner ℝ e y)
      (f := ((↑) : Metric.sphere (0 : V) 1 → V)) x
      (hlin.contMDiff.mdifferentiableAt (by simp) (x := (x : V)))
      ((contMDiff_coe_sphere (n := n) (m := ∞)).mdifferentiableAt (by simp)) w
    rw [show (fun y : V ↦ c * inner ℝ e y) ∘ ((↑) : Metric.sphere (0 : V) 1 → V) =
      fun x : Metric.sphere (0 : V) 1 ↦ c * inner ℝ e (x : V) from rfl] at h
    rw [h, mvfderiv_eq_fderiv]
    have hf : HasFDerivAt (fun y : V ↦ c * inner ℝ e y) (c • innerSL ℝ e) (x : V) :=
      (innerSL ℝ e).hasFDerivAt.const_mul c
    rw [hf.fderiv]
    rfl
  have harc : DifferentiableAt ℝ arccos (c * u) := by
    refine Real.differentiableAt_arccos.mpr ⟨?_, ?_⟩ <;> intro h <;> rw [h] at hcu <;>
      norm_num at hcu
  rw [mvfderiv_comp_apply_eq_deriv_mul (g := arccos)
    (f := fun x : Metric.sphere (0 : V) 1 ↦ c * inner ℝ e (x : V)) harc hL w, hdL,
    Real.deriv_arccos]
  -- the bound
  have hsq : (c * u) ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (c * u)]
  have hpos : 0 < 1 - (c * u) ^ 2 := by linarith
  have hcs : inner ℝ e w' ^ 2 ≤ (1 - u ^ 2) * inner ℝ w' w' := by
    have h1 : inner ℝ e w' = inner ℝ (e - u • (x : V)) w' := by
      rw [inner_sub_left, inner_smul_left, hperp, mul_zero, sub_zero]
    have h2 : ‖e - u • (x : V)‖ ^ 2 = 1 - u ^ 2 := by
      rw [@norm_sub_sq_real, he, norm_smul, hx1, inner_smul_right, ← hu_def,
        Real.norm_eq_abs, mul_one, sq_abs]
      ring
    rw [h1, real_inner_self_eq_norm_sq w', ← h2]
    have := abs_real_inner_le_norm (e - u • (x : V)) w'
    rw [← sq_abs]
    calc |inner ℝ (e - u • (x : V)) w'| ^ 2 ≤ (‖e - u • (x : V)‖ * ‖w'‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = ‖e - u • (x : V)‖ ^ 2 * ‖w'‖ ^ 2 := by ring
  have hc2 : c ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg c]
  have hww : 0 ≤ inner ℝ w' w' := real_inner_self_nonneg
  have key : (c * inner ℝ e w') ^ 2 ≤ (1 - (c * u) ^ 2) * inner ℝ w' w' := by
    nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg c),
      mul_le_mul_of_nonneg_right hc2 hww, sq_nonneg u]
  have hderiv : (-(1 / √(1 - (c * u) ^ 2)) * (c * inner ℝ e w')) ^ 2 =
      (c * inner ℝ e w') ^ 2 / (1 - (c * u) ^ 2) := by
    rw [mul_pow, neg_sq, div_pow, one_pow, Real.sq_sqrt hpos.le]
    ring
  rw [hinner, hderiv, div_le_iff₀ hpos]
  linarith [key]

end PseudoRiemannian
