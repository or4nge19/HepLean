/-
Copyright (c) 2026 OpenAI, Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Matteo Cipollina
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Dimension of the space of homogeneous polynomials

The space `Pₙ = homogeneousSubmodule σ R n` of homogeneous polynomials of degree `n` in
`d = card σ` variables has dimension the number `C(d + n − 1, n)` of monomials of degree `n`.

## i. Overview

**Implementation notes**

`Pₙ` is the span of the monomials of degree `n`
(`MvPolynomial.homogeneousSubmodule_eq_finsupp_supported`), which `Finset.finsuppAntidiag` counts.

## ii. Key results

* `MvPolynomial.instFiniteHomogeneousSubmodule`: `Pₙ` is a finite module for finite `σ`.
* `MvPolynomial.finrank_homogeneousSubmodule`: `dim Pₙ = C(d + n − 1, n)`, over any commutative
  semiring with the strong rank condition.

## iii. Table of contents

- A. Dimension of the space of homogeneous polynomials

## iv. References

* Adapted from `homogeneous_finrank` in OpenAI's `openai/math` at `fd4aeeb2`,
  `lean/OAI/Geometry/HarmonicGrowth/Angular.lean`.
* `Mathlib.RingTheory.MvPolynomial.Homogeneous`
* `Mathlib.LinearAlgebra.Dimension.Constructions`
* `Mathlib.Algebra.Order.Antidiag.FinsuppEquiv`
-/

/-!
## A. Dimension of the space of homogeneous polynomials
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- `Pₙ` is spanned by the finitely many monomials of degree `n` (`homogeneousSubmodule_fg`). -/
instance instFiniteHomogeneousSubmodule [Finite σ] (n : ℕ) :
    Module.Finite R (homogeneousSubmodule σ R n) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg σ R n)

/-- Dimension of `Pₙ`: `C(d + n − 1, n)` with `d = card σ`, the number of exponent vectors
`σ →₀ ℕ` of total degree `n` (stars and bars). With `d = 0` it is `1` at `n = 0` (the
constants) and `0` otherwise. -/
lemma finrank_homogeneousSubmodule [Fintype σ] [StrongRankCondition R] (n : ℕ) :
    Module.finrank R (homogeneousSubmodule σ R n) = (Fintype.card σ + n - 1).choose n := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  have he : {d : σ →₀ ℕ | d.degree = n} =
      (↑((Finset.univ : Finset σ).finsuppAntidiag n) : Set (σ →₀ ℕ)) := by
    ext d
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [he, (AddMonoidAlgebra.supportedEquivFinsupp (R := R) (S := R)
    (↑((Finset.univ : Finset σ).finsuppAntidiag n) : Set (σ →₀ ℕ))).finrank_eq,
    Module.finrank_finsupp_self]
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ]

end MvPolynomial

end
