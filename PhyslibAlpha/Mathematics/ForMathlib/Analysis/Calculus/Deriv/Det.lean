/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Jacobi's formula for the derivative of a determinant

If every entry of a square matrix `A(s)` has a derivative at `s₀`, with derivative matrix `A'`, then

`d/ds det A(s) = tr (adj A(s₀) · A')`

at `s₀`, and `= det A(s₀) · tr (A(s₀)⁻¹ A')` when `A(s₀)` is invertible.

## i. Overview

The proof differentiates
the Leibniz expansion of the determinant term by term; each term of the result is the determinant
with one column replaced by the corresponding column of `A'`, which Cramer's rule identifies with
an entry of `adj A · A'`. No invertibility is needed for the adjugate form.

## ii. Key results

* `Matrix.hasDerivAt_det`: **Jacobi's formula** `d/ds det A = tr (adj A · A')`.
* `Matrix.hasDerivAt_det_of_isUnit`: `d/ds det A = det A · tr (A⁻¹ A')`.

## iii. Table of contents

- A. Jacobi's formula for the derivative of a determinant

## iv. References

* `Mathlib.Analysis.Calculus.Deriv.Mul`
* `Mathlib.Analysis.Calculus.Deriv.Add`
* `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`
-/

/-!
## A. Jacobi's formula for the derivative of a determinant
-/

public section

open Equiv

namespace Matrix

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
  {A : 𝕜 → Matrix n n 𝕜} {A' : Matrix n n 𝕜} {s₀ : 𝕜}

/-- **Jacobi's formula**: if every entry of `A(s)` has a derivative at `s₀`, then
`d/ds det A(s) = tr (adj A(s₀) · A')` at `s₀`. No invertibility is assumed. -/
lemma hasDerivAt_det (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) s₀) :
    HasDerivAt (fun s ↦ (A s).det) ((A s₀).adjugate * A').trace s₀ := by
  have hdet : (fun s ↦ (A s).det) =
      fun s ↦ ∑ σ : Perm n, (Perm.sign σ : 𝕜) * ∏ i, A s (σ i) i :=
    funext fun s ↦ det_apply' (A s)
  rw [hdet]
  have hterm (σ : Perm n) : HasDerivAt (fun s ↦ (Perm.sign σ : 𝕜) * ∏ i, A s (σ i) i)
      ((Perm.sign σ : 𝕜) * ∑ i, (∏ j ∈ Finset.univ.erase i, A s₀ (σ j) j) * A' (σ i) i) s₀ := by
    have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i s ↦ A s (σ i) i)
      (f' := fun i ↦ A' (σ i) i) fun i _ ↦ hA (σ i) i
    simp only [smul_eq_mul] at h
    exact h.const_mul _
  refine (HasDerivAt.fun_sum fun σ _ ↦ hterm σ).congr_deriv ?_
  -- Each column replacement is a determinant, identified by Cramer's rule.
  have hcol (i : n) : ((A s₀).adjugate * A') i i =
      ∑ σ : Perm n, (Perm.sign σ : 𝕜) *
        ((∏ j ∈ Finset.univ.erase i, A s₀ (σ j) j) * A' (σ i) i) := by
    have hc : ((A s₀).adjugate * A') i i = cramer (A s₀) (fun k ↦ A' k i) i := by
      rw [cramer_eq_adjugate_mulVec, Matrix.mul_apply, mulVec, dotProduct]
    rw [hc, cramer_apply, det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [updateCol_self, mul_comm (A' (σ i) i)]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [updateCol_ne (Finset.ne_of_mem_erase hj)]
  simp only [trace, diag_apply, hcol, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Jacobi's formula at an invertible matrix**: `d/ds det A(s) = det A(s₀) · tr (A(s₀)⁻¹ A')`. -/
lemma hasDerivAt_det_of_isUnit (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) s₀)
    (hdet : IsUnit (A s₀).det) :
    HasDerivAt (fun s ↦ (A s).det) ((A s₀).det * ((A s₀)⁻¹ * A').trace) s₀ := by
  refine (hasDerivAt_det hA).congr_deriv ?_
  rw [nonsing_inv_apply _ hdet, smul_mul_assoc, trace_smul, smul_eq_mul, ← mul_assoc,
    IsUnit.mul_val_inv, one_mul]

end Matrix
