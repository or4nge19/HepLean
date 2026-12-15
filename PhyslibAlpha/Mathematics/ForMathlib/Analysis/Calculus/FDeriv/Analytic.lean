/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Multilinear.Symmetrize

/-!
# Differentiation on the diagonal

## i. Overview

For a symmetric multilinear map, all terms of the derivative along the diagonal agree.

## ii. Key results

* `hasFDerivAt_diagonal`
* `linearDeriv_diagonal_apply_of_symmetric`
* `hasFDerivAt_factorialInv_smul_diagonal`

## iii. Table of contents

- A. Differentiation on the diagonal

## iv. References

* `Mathlib.Analysis.Calculus.FDeriv.Analytic`
-/

/-!
## A. Differentiation on the diagonal
-/

@[expose] public section

open scoped Nat

namespace ContinuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of the diagonal restriction `h ↦ m (h, …, h)`. -/
lemma hasFDerivAt_diagonal {j : ℕ} (m : ContinuousMultilinearMap 𝕜 (fun _ : Fin j => E) F)
    (h₀ : E) :
    HasFDerivAt (fun h : E => m (fun _ => h))
      ((m.linearDeriv (fun _ => h₀)).comp
        (ContinuousLinearMap.pi (fun _ : Fin j => ContinuousLinearMap.id 𝕜 E))) h₀ :=
  (m.hasFDerivAt (fun _ => h₀)).comp h₀
    (ContinuousLinearMap.pi (fun _ : Fin j => ContinuousLinearMap.id 𝕜 E)).hasFDerivAt

/-- For a symmetric map the `j + 1` slot-derivative terms along the diagonal agree. -/
lemma linearDeriv_diagonal_apply_of_symmetric {j : ℕ}
    (m : ContinuousMultilinearMap 𝕜 (fun _ : Fin (j + 1) => E) F) (hsymm : m.IsSymmetric)
    (h₀ w : E) :
    m.linearDeriv (fun _ => h₀) (fun _ => w) =
      (j + 1 : ℕ) • m (Function.update (fun _ => h₀) (Fin.last j) w) := by
  rw [linearDeriv_apply]
  have hterm (i : Fin (j + 1)) : m (Function.update (fun _ : Fin (j + 1) => h₀) i w) =
      m (Function.update (fun _ : Fin (j + 1) => h₀) (Fin.last j) w) := by
    rw [← hsymm.apply_comp (Equiv.swap i (Fin.last j))
      (Function.update (fun _ : Fin (j + 1) => h₀) (Fin.last j) w)]
    congr 1
    funext k
    rcases eq_or_ne k i with rfl | hki
    · rw [Function.update_self, Equiv.swap_apply_left, Function.update_self]
    · rcases eq_or_ne k (Fin.last j) with rfl | hkl
      · rw [Equiv.swap_apply_right, Function.update_of_ne hki,
          Function.update_of_ne (Ne.symm hki)]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkl,
          Function.update_of_ne hki, Function.update_of_ne hkl]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]

/-- The derivative of a normalized symmetric monomial is its right curry, with one lower
factorial. -/
lemma hasFDerivAt_factorialInv_smul_diagonal [CharZero 𝕜] {j : ℕ} (m : E [×j + 1]→L[𝕜] F)
    (hsymm : m.IsSymmetric) (h₀ : E) :
    HasFDerivAt
      (fun h : E => ((j + 1)! : 𝕜)⁻¹ • m (fun _ => h))
      ((j ! : 𝕜)⁻¹ • m.curryRight (fun _ => h₀)) h₀ := by
  have hfac : ((j + 1)! : 𝕜)⁻¹ * ((j + 1 : ℕ) : 𝕜) = (j ! : 𝕜)⁻¹ := by
    rw [Nat.factorial_succ, mul_comm (j + 1) (j !)]
    push_cast
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero j), mul_one]
  refine ((m.hasFDerivAt_diagonal h₀).const_smul (((j + 1)! : 𝕜)⁻¹)).congr_fderiv ?_
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_pi',
    ContinuousLinearMap.coe_id', id_eq]
  rw [m.linearDeriv_diagonal_apply_of_symmetric hsymm h₀ w, ← Nat.cast_smul_eq_nsmul 𝕜,
    smul_smul, hfac, curryRight_apply]
  congr 2
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

end ContinuousMultilinearMap
