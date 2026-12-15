/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The chain rule for partial derivatives of polynomials

Mathlib has the chain rule for `MvPolynomial.pderiv` only along renamings
(`MvPolynomial.pderiv_rename`).

## i. Overview

This file proves it for an arbitrary substitution `aeval g`, the
formal counterpart of `∂ₖ (p ∘ g) = ∑ᵢ (∂ᵢ p ∘ g) ∂ₖ gᵢ`.

## ii. Key results

* `MvPolynomial.pderiv_aeval`: `∂ₖ (aeval g p) = ∑ᵢ aeval g (∂ᵢ p) * ∂ₖ (g i)`.

## iii. Table of contents

- A. The chain rule for partial derivatives of polynomials

## iv. References

* `Mathlib.Algebra.MvPolynomial.PDeriv`
-/

/-!
## A. The chain rule for partial derivatives of polynomials
-/

public section

namespace MvPolynomial

variable {σ τ R : Type*} [CommSemiring R]

/-- **Chain rule** for the substitution `aeval g`: induction through `p * Xⱼ`, where the Leibniz
rule produces the extra term `aeval g p * ∂ₖ (g j)`, which is the `i = j` term of
`∂ᵢ (p * Xⱼ) = ∂ᵢ p * Xⱼ + p * δᵢⱼ`. -/
lemma pderiv_aeval [Fintype σ] (g : σ → MvPolynomial τ R) (k : τ) (p : MvPolynomial σ R) :
    pderiv k (aeval g p) = ∑ i, aeval g (pderiv i p) * pderiv k (g i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h : ∀ i, pderiv i (p * X j) = pderiv i p * X j + if i = j then p else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one, ite_true]
        ring
      · simp [pderiv_X_of_ne (Ne.symm hij), hij, mul_comm]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp_rw [h, map_add, map_mul, aeval_X, add_mul]
    rw [Finset.sum_add_distrib, add_comm]
    simp only [apply_ite, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.mul_sum]
    exact congrArg₂ _ (Finset.sum_congr rfl fun i _ => by ring) rfl

end MvPolynomial

end
