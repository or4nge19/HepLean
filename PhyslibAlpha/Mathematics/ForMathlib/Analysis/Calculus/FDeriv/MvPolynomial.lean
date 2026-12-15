/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Derivatives of polynomial functions

Mathlib differentiates univariate polynomial functions (`Polynomial.hasStrictDerivAt`) and
knows that multivariate ones are analytic (`AnalyticAt.aeval_mvPolynomial`), but does not
identify the Fréchet derivative of `x ↦ eval x p` with the formal partial derivatives.

## i. Overview

This file
does so on `σ → 𝕜` for finite `σ`.

## ii. Key results

* `MvPolynomial.hasStrictFDerivAt_eval`: the derivative of `x ↦ eval x p` at `x` is
  `∑ᵢ (∂ᵢ p)(x) • projᵢ`.
* `MvPolynomial.contDiff_eval`: polynomial functions are smooth.

## iii. Table of contents

- A. Derivatives of polynomial functions

## iv. References

* `Mathlib.Algebra.MvPolynomial.PDeriv`
* `Mathlib.Analysis.Calculus.FDeriv.Mul`
* `Mathlib.Analysis.Calculus.FDeriv.Pi`
-/

/-!
## A. Derivatives of polynomial functions
-/

public section

namespace MvPolynomial

variable {𝕜 σ : Type*} [NontriviallyNormedField 𝕜] [Fintype σ]

/-- The derivative of a polynomial function is given by the formal partial derivatives:
induction through `p * Xⱼ`, where the product rule produces `p(x) • projⱼ`, the `i = j` term of
`∂ᵢ (p * Xⱼ) = ∂ᵢ p * Xⱼ + p * δᵢⱼ`. -/
lemma hasStrictFDerivAt_eval (p : MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    HasStrictFDerivAt (fun x => eval x p)
      (∑ i, eval x (pderiv i p) • ContinuousLinearMap.proj i : (σ → 𝕜) →L[𝕜] 𝕜) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    refine (hasStrictFDerivAt_const (𝕜 := 𝕜) (E := σ → 𝕜) a x).congr_fderiv ?_
    ext v
    simp
  | add p q hp hq =>
    simp only [map_add]
    refine (hp.add hq).congr_fderiv ?_
    ext v
    simp [add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, eval_X]
    refine (hp.mul (hasStrictFDerivAt_apply j x)).congr_fderiv ?_
    ext v
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    simp only [apply_ite (eval x), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    exact congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => by ring)

/-- Polynomial functions are smooth. -/
lemma contDiff_eval (p : MvPolynomial σ 𝕜) {n : WithTop ℕ∞} :
    ContDiff 𝕜 n fun x : σ → 𝕜 => eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p j hp => simpa using hp.mul (contDiff_apply 𝕜 (fun _ ↦ 𝕜) j)

end MvPolynomial

end
