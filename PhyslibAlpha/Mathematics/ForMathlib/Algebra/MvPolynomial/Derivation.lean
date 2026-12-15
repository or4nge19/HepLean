/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Derivations on coefficients of multivariate polynomials

Extend a derivation on the coefficient ring by killing the variables.

## i. Overview

Every derivation
splits as the sum of this extension and one determined by its values on the variables.

## ii. Key results

* `MvPolynomial.monomial_smul_eq_monomial_one_smul`
* `mvMapCoeffs_compDer_C`
* `coeff_mvMapCoeffs_compDer`
* `mvMapCoeffs_compDer_eq_zero_iff`

## iii. Table of contents

- A. Derivations on coefficients of multivariate polynomials

## iv. References

* `Mathlib.Algebra.MvPolynomial.Derivation`
-/

/-!
## A. Derivations on coefficients of multivariate polynomials
-/

@[expose] public section

open MvPolynomial

/-- In a module over `MvPolynomial σ K` compatible with `K`, the coefficient of a monomial acts
through `K`. -/
lemma MvPolynomial.monomial_smul_eq_monomial_one_smul {K N σ : Type*} [CommSemiring K]
    [AddCommMonoid N] [Module K N] [Module (MvPolynomial σ K) N]
    [IsScalarTower K (MvPolynomial σ K) N] (m : σ →₀ ℕ) (a : K) (x : N) :
    monomial m a • x = monomial m (1 : K) • a • x := by
  rw [← mul_one a, ← smul_eq_mul, ← smul_monomial, smul_assoc, smul_comm, smul_eq_mul, mul_one]

namespace Derivation

variable {R K N σ : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K] [AddCommMonoid N]
  [Module K N] [Module R N] [Module (MvPolynomial σ K) N]
  [IsScalarTower K (MvPolynomial σ K) N] [SMulCommClass (MvPolynomial σ K) R N]

/-- The coefficient-wise extension of `d` as a linear map; use `Derivation.mvMapCoeffs`. -/
noncomputable def mvMapCoeffsₗ (d : Derivation R K N) : MvPolynomial σ K →ₗ[R] N :=
  Finsupp.lsum R (fun m : σ →₀ ℕ =>
    DistribSMul.toLinearMap R N (monomial m (1 : K)) ∘ₗ d.toLinearMap)
    ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

omit [IsScalarTower K (MvPolynomial σ K) N] in
/-- On a monomial the linear extension differentiates only its coefficient. -/
lemma mvMapCoeffsₗ_monomial (d : Derivation R K N) (m : σ →₀ ℕ) (a : K) :
    mvMapCoeffsₗ d (monomial m a) = monomial m (1 : K) • d a :=
  sum_monomial_eq <| by simp

/-- The linear extension satisfies the Leibniz rule. -/
lemma mvMapCoeffsₗ_mul (d : Derivation R K N) (p q : MvPolynomial σ K) :
    mvMapCoeffsₗ d (p * q) = p • mvMapCoeffsₗ d q + q • mvMapCoeffsₗ d p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    induction q using MvPolynomial.induction_on' with
    | monomial n b =>
      rw [monomial_mul_monomial, mvMapCoeffsₗ_monomial, mvMapCoeffsₗ_monomial,
          mvMapCoeffsₗ_monomial,
        d.leibniz, smul_add, monomial_smul_eq_monomial_one_smul m a,
        monomial_smul_eq_monomial_one_smul n b, smul_comm a (monomial n (1 : K)),
        smul_comm b (monomial m (1 : K)), smul_smul, smul_smul, monomial_mul_monomial,
        monomial_mul_monomial,
        one_mul, add_comm n m]
    | add q₁ q₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, smul_add, add_smul]; abel
  | add p₁ p₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, smul_add, add_smul]; abel

/-- The coefficient-wise extension of an `R`-derivation `d : K → N` to `MvPolynomial σ K`:
`∑ₘ aₘ Xᵐ ↦ ∑ₘ Xᵐ • d aₘ`. -/
noncomputable def mvMapCoeffs (d : Derivation R K N) : Derivation R (MvPolynomial σ K) N where
  toLinearMap := mvMapCoeffsₗ d
  map_one_eq_zero' := by
    rw [MvPolynomial.one_def, mvMapCoeffsₗ_monomial, d.map_one_eq_zero, smul_zero]
  leibniz' := mvMapCoeffsₗ_mul d

/-- Differentiating a monomial acts on its coefficient. -/
lemma mvMapCoeffs_monomial (d : Derivation R K N) (m : σ →₀ ℕ) (a : K) :
    d.mvMapCoeffs (monomial m a) = monomial m (1 : K) • d a :=
  mvMapCoeffsₗ_monomial d m a

/-- The extension agrees with the derivation on constants. -/
@[simp]
lemma mvMapCoeffs_C (d : Derivation R K N) (a : K) :
    d.mvMapCoeffs (C a : MvPolynomial σ K) = d a := by
  rw [C_apply, mvMapCoeffs_monomial, ← C_apply, C_1, one_smul]

/-- The coefficient derivation annihilates each variable. -/
@[simp]
lemma mvMapCoeffs_X (d : Derivation R K N) (i : σ) :
    d.mvMapCoeffs (X i : MvPolynomial σ K) = 0 := by
  rw [X, mvMapCoeffs_monomial, d.map_one_eq_zero, smul_zero]

end Derivation

namespace MvPolynomial

variable {R K N σ : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K] [AddCommMonoid N]
  [Module (MvPolynomial σ K) N] [Module R N]

/-- An `R`-derivation of `MvPolynomial σ K` is determined by its values on the constants and on
the variables. -/
lemma derivation_ext_of_C_X {D₁ D₂ : Derivation R (MvPolynomial σ K) N}
    (hC : ∀ a, D₁ (C a) = D₂ (C a)) (hX : ∀ i, D₁ (X i) = D₂ (X i)) : D₁ = D₂ := by
  refine Derivation.ext fun p => ?_
  induction p using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [Derivation.leibniz, Derivation.leibniz, hp, hX]

/-- Every `R`-derivation of `MvPolynomial σ K` is the coefficient-wise extension of its restriction
to `K` plus the `K`-derivation with its values on the variables. -/
lemma derivation_apply_eq_mvMapCoeffs_add_mkDerivation [Module K N]
    [IsScalarTower K (MvPolynomial σ K) N] [SMulCommClass (MvPolynomial σ K) R N]
    (D : Derivation R (MvPolynomial σ K) N) (p : MvPolynomial σ K) :
    D p = (D.compAlgebraMap K).mvMapCoeffs p + mkDerivation K (fun i => D (X i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [Derivation.mvMapCoeffs_C, derivation_C, add_zero, Derivation.compAlgebraMap_apply,
      algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, add_add_add_comm]
  | mul_X p i hp =>
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, hp, Derivation.mvMapCoeffs_X,
      mkDerivation_X, smul_zero, zero_add, smul_add]
    abel

/-- The coefficient-wise extension of a derivation `d` of `K` to `MvPolynomial σ K` moves the
constants by `d`. -/
@[simp]
lemma mvMapCoeffs_compDer_C (d : Derivation R K K) (a : K) :
    ((Algebra.linearMap K (MvPolynomial σ K)).compDer d).mvMapCoeffs (C a : MvPolynomial σ K) =
      C (d a) :=
  Derivation.mvMapCoeffs_C _ a

/-- The coefficient-wise extension of a derivation `d` of `K` moves each coefficient by `d`. -/
lemma coeff_mvMapCoeffs_compDer (d : Derivation R K K) (m : σ →₀ ℕ) (p : MvPolynomial σ K) :
    (((Algebra.linearMap K (MvPolynomial σ K)).compDer d).mvMapCoeffs p).coeff m =
      d (p.coeff m) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial n a =>
    simp [Derivation.mvMapCoeffs_monomial, coeff_monomial, Derivation.coe_comp, apply_ite d,
      mul_comm (monomial n (1 : K)), coeff_C_mul]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, map_add]

/-- The coefficient-wise extension of `d` kills `p` exactly when `d` kills every coefficient. -/
lemma mvMapCoeffs_compDer_eq_zero_iff (d : Derivation R K K) (p : MvPolynomial σ K) :
    ((Algebra.linearMap K (MvPolynomial σ K)).compDer d).mvMapCoeffs p = 0 ↔
      ∀ m, d (p.coeff m) = 0 := by
  simp only [MvPolynomial.ext_iff, coeff_mvMapCoeffs_compDer, AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply]

end MvPolynomial
