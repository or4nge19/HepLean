/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.RingTheory.MvPolynomial.Harmonic
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.MvPolynomial
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Laplacian of spherical harmonics

This file identifies the Euclidean Laplacian of a polynomial function on `EuclideanSpace ℝ ι`
with the polynomial Laplacian `MvPolynomial.laplacian`, and computes the Laplacian of the
`0`-homogeneous extension `y ↦ p (y / ‖y‖)` of a harmonic homogeneous polynomial `p` of degree
`ℓ` in `n = card ι` variables: away from the origin it is `−ℓ (ℓ + n − 2) ‖y‖⁻² p (y / ‖y‖)`.

## i. Overview

The Laplace–Beltrami operator of the unit sphere acts on a function as the Euclidean Laplacian
of its `0`-homogeneous extension, restricted to the sphere, so this is the eigenvalue equation
`−Δ_{Sⁿ⁻¹} Y = ℓ (ℓ + n − 2) Y` of spherical harmonics; no Laplace–Beltrami operator is defined
here, and the statements use the extension.

## ii. Key results

* `MvPolynomial.hasStrictFDerivAt_eval_ofLp`, `MvPolynomial.contDiff_eval_ofLp`: polynomial
  functions on `EuclideanSpace 𝕜 ι` are smooth, with derivative `∑ᵢ (∂ᵢ p)(x) • projᵢ`.
* `MvPolynomial.laplacian_eval_ofLp`: `Δ (y ↦ p y) = (y ↦ (Δ p) y)`.
* `MvPolynomial.laplacian_comp_normalize`: the eigenvalue equation of spherical harmonics.

## iii. Table of contents

- A. The Laplacian of spherical harmonics

## iv. References

* `Mathlib.Analysis.InnerProductSpace.PiL2`
-/

/-!
## A. The Laplacian of spherical harmonics
-/

open InnerProductSpace Laplacian

public section

namespace MvPolynomial

variable {ι : Type*} [Fintype ι]

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The derivative of a polynomial function on `EuclideanSpace 𝕜 ι` is given by the formal
partial derivatives (`MvPolynomial.hasStrictFDerivAt_eval` through `EuclideanSpace.equiv`). -/
lemma hasStrictFDerivAt_eval_ofLp (p : MvPolynomial ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    HasStrictFDerivAt (fun y : EuclideanSpace 𝕜 ι => eval (⇑y) p)
      (∑ i, eval (⇑x) (pderiv i p) • EuclideanSpace.proj (𝕜 := 𝕜) i) x := by
  refine ((hasStrictFDerivAt_eval p (⇑x)).comp x
    (EuclideanSpace.equiv ι 𝕜).hasStrictFDerivAt).congr_fderiv ?_
  ext v
  simp

/-- Polynomial functions on `EuclideanSpace 𝕜 ι` are smooth. -/
lemma contDiff_eval_ofLp (p : MvPolynomial ι 𝕜) {n : WithTop ℕ∞} :
    ContDiff 𝕜 n fun y : EuclideanSpace 𝕜 ι => eval (⇑y) p :=
  (contDiff_eval p).comp (EuclideanSpace.equiv ι 𝕜).contDiff

end RCLike

/-- The polynomial Laplacian computes the Laplacian of the polynomial function:
`Δ (y ↦ p y) = (y ↦ (Δ p) y)` on `EuclideanSpace ℝ ι`. Expand `Δ` in the standard orthonormal
basis; the Hessian of `y ↦ p y` is the matrix of `∂ⱼ ∂ᵢ p`. -/
lemma laplacian_eval_ofLp (p : MvPolynomial ι ℝ) :
    Δ (fun y : EuclideanSpace ℝ ι => eval (⇑y) p) =
      fun y : EuclideanSpace ℝ ι => eval (⇑y) (laplacian ι ℝ p) := by
  classical
  ext x
  have hD : HasFDerivAt (fun y : EuclideanSpace ℝ ι => ∑ k, eval (⇑y) (pderiv k p) •
      (EuclideanSpace.proj (𝕜 := ℝ) k))
      (∑ k, (∑ m, eval (⇑x) (pderiv m (pderiv k p)) • EuclideanSpace.proj (𝕜 := ℝ) m).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) k)) x :=
    HasFDerivAt.fun_sum fun k _ =>
      (hasStrictFDerivAt_eval_ofLp (pderiv k p) x).hasFDerivAt.smul_const
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) k)
  have hf : fderiv ℝ (fun y : EuclideanSpace ℝ ι => eval (⇑y) p) =
      fun y : EuclideanSpace ℝ ι => ∑ k, eval (⇑y) (pderiv k p) • EuclideanSpace.proj (𝕜 := ℝ) k :=
    funext fun y => (hasStrictFDerivAt_eval_ofLp p y).hasFDerivAt.fderiv
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun ι ℝ),
    laplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, hf, hD.fderiv]
  simp [PiLp.single_apply]

open Filter Gradient Topology in
/-- Spherical harmonics are eigenfunctions of the spherical Laplacian: for `p` harmonic and
homogeneous of degree `ℓ` in `n = card ι` variables, its `0`-homogeneous extension
`y ↦ p (y / ‖y‖)` has Euclidean Laplacian `−ℓ (ℓ + n − 2) / ‖x‖² · p (x / ‖x‖)` at `x ≠ 0`. -/
lemma laplacian_comp_normalize {ℓ : ℕ} {p : MvPolynomial ι ℝ}
    (hp : p ∈ harmonicSubmodule ι ℝ ℓ) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    Δ (fun y : EuclideanSpace ℝ ι => eval (⇑(‖y‖⁻¹ • y)) p) x =
      -((ℓ : ℝ) * (ℓ + Fintype.card ι - 2) / ‖x‖ ^ 2) * eval (⇑(‖x‖⁻¹ • x)) p := by
  obtain ⟨hh, hΔ⟩ := mem_harmonicSubmodule.1 hp
  have hscale : ∀ y : EuclideanSpace ℝ ι,
      eval (⇑(‖y‖⁻¹ • y)) p = ‖y‖ ^ (-(ℓ : ℝ)) * eval (⇑y) p := by
    intro y
    rw [WithLp.ofLp_smul, hh.eval_smul, Real.rpow_neg (norm_nonneg y), Real.rpow_natCast,
      inv_pow]
  have hf : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι => ‖y‖ ^ (-(ℓ : ℝ))) x :=
    (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  have hg : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι => eval (⇑y) p) x :=
    (contDiff_eval_ofLp p).contDiffAt
  -- Euler's identity for the polynomial function
  have heuler : fderiv ℝ (fun y : EuclideanSpace ℝ ι => eval (⇑y) p) x x = ℓ * eval (⇑x) p := by
    rw [(hasStrictFDerivAt_eval_ofLp p x).hasFDerivAt.fderiv]
    have h := congrArg (eval (⇑x)) hh.sum_X_mul_pderiv
    simp only [map_sum, map_mul, eval_X, nsmul_eq_mul] at h
    simpa [mul_comm] using h
  have hgrad : ⟪∇ (fun y : EuclideanSpace ℝ ι => ‖y‖ ^ (-(ℓ : ℝ))) x,
      ∇ (fun y : EuclideanSpace ℝ ι => eval (⇑y) p) x⟫_ℝ =
        -ℓ * ‖x‖ ^ (-(ℓ : ℝ) - 2) * (ℓ * eval (⇑x) p) := by
    rw [inner_gradient_left, fderiv_norm_rpow_of_ne _ hx, smul_apply,
      innerSL_apply_apply, real_inner_comm, inner_gradient_left, heuler, smul_eq_mul]
  rw [show (fun y : EuclideanSpace ℝ ι => eval (⇑(‖y‖⁻¹ • y)) p) = _ from funext hscale,
    hf.laplacian_fun_mul hg,
    laplacian_norm_rpow_of_ne _ hx, laplacian_eval_ofLp, hΔ, hgrad, hscale,
    finrank_euclideanSpace]
  simp only [map_zero, mul_zero, zero_add]
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [Real.rpow_sub hr, Real.rpow_two]
  field_simp
  ring

end MvPolynomial

end
