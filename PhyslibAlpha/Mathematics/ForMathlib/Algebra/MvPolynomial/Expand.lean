/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand

/-!
# Image of polynomial expansion

## i. Overview

Membership in the image of expansion is divisibility of the exponents on the support.

## ii. Key results

* `mem_range_expand_iff`

## iii. Table of contents

- A. Image of polynomial expansion

## iv. References

* `Mathlib.Algebra.MvPolynomial.Expand`
-/

/-!
## A. Image of polynomial expansion
-/

@[expose] public section

namespace MvPolynomial

variable {R σ : Type*} [CommSemiring R]

/-- `f` lies in the range of `expand p` iff `p` divides every exponent in the support of `f`. -/
lemma mem_range_expand_iff (p : ℕ) (f : MvPolynomial σ R) :
    f ∈ Set.range (expand p) ↔ ∀ m ∈ f.support, ∀ i, p ∣ m i := by
  classical
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨g, rfl⟩ m hm i
    by_contra hpm
    exact mem_support_iff.1 hm (coeff_expand_of_not_dvd g hpm)
  · rw [as_sum f]
    exact Subalgebra.sum_mem (expand (R := R) (σ := σ) p).range fun m hm =>
      (AlgHom.mem_range _).2 ⟨monomial (Finsupp.mapRange (· / p) (Nat.zero_div p) m) (f.coeff m),
        by
          rw [expand_monomial]
          congr 2
          ext i
          rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
            Nat.mul_div_cancel' (h m hm i)]⟩

end MvPolynomial
