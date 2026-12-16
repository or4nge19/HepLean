/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The Leibniz rule for the Laplacian

Mathlib's Laplacian `Δ` is additive and compatible with scalars and with continuous linear maps on
the values.

## i. Overview

This file proves the product rule `Δ (f g) = f Δg + 2 ⟪∇f, ∇g⟫ + g Δf` for scalar
functions twice differentiable at a point.

## ii. Key results

* `ContDiffAt.laplacian_fun_mul`: the **Leibniz rule** for `Δ`.

## iii. Table of contents

- A. The Leibniz rule for the Laplacian

## iv. References

* `ContDiffAt.laplacian_fun_mul` is adapted from `TauCetiProject/TauCeti` at `a65dead`,
  `TauCeti/Analysis/InnerProductSpace/Laplacian/Basic.lean`.
* `Mathlib.Analysis.Calculus.Gradient.Basic`
* `Mathlib.Analysis.InnerProductSpace.Calculus`
* `Mathlib.Analysis.InnerProductSpace.Laplacian`
-/

/-!
## A. The Leibniz rule for the Laplacian
-/

public section

open InnerProductSpace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open Filter Gradient Topology in
/-- **The Leibniz rule for the Laplacian.** For scalar functions twice differentiable at `x`,
`Δ (f g) = f Δg + 2 ⟪∇f, ∇g⟫ + g Δf` at `x`. -/
lemma ContDiffAt.laplacian_fun_mul {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y * g y) x = f x * Δ g x + 2 * ⟪∇ f x, ∇ g x⟫_ℝ + g x * Δ f x := by
  have hfd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hgd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hfg : fderiv ℝ (fun y ↦ f y * g y) =ᶠ[𝓝 x]
      fun y ↦ f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    filter_upwards [hfd, hgd] with y hfy hgy
    exact fderiv_mul hfy hgy
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- Each diagonal Hessian entry of the product, by differentiating the product rule once more.
  have hterm : ∀ v, iteratedFDeriv ℝ 2 (fun y ↦ f y * g y) x ![v, v] =
      f x * iteratedFDeriv ℝ 2 g x ![v, v] + 2 * (fderiv ℝ f x v * fderiv ℝ g x v) +
        g x * iteratedFDeriv ℝ 2 f x ![v, v] := by
    intro v
    have h1 : DifferentiableAt ℝ (fun y ↦ f y • fderiv ℝ g y) x := hfd.self_of_nhds.smul hg'
    have h2 : DifferentiableAt ℝ (fun y ↦ g y • fderiv ℝ f y) x := hgd.self_of_nhds.smul hf'
    rw [iteratedFDeriv_two_apply, hfg.fderiv_eq, fderiv_fun_add h1 h2,
      fderiv_fun_smul hfd.self_of_nhds hg', fderiv_fun_smul hgd.self_of_nhds hf',
      iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  set b := stdOrthonormalBasis ℝ E
  -- The mixed first-order terms assemble into the inner product of the gradients.
  have hgrad : ⟪∇ f x, ∇ g x⟫_ℝ = ∑ i, fderiv ℝ f x (b i) * fderiv ℝ g x (b i) := by
    rw [← b.sum_inner_mul_inner (∇ f x) (∇ g x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_left, real_inner_comm, inner_gradient_left]
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) x,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f b) x,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis g b) x, hgrad]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

end
