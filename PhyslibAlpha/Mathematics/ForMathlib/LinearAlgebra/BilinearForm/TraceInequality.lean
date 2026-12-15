/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Matrix.Optical
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The trace inequality for a self-adjoint endomorphism of a positive real form

Let `g` be a symmetric positive definite bilinear form on a real vector space `V` of finite
dimension `n`, and `A` an endomorphism of `V` self-adjoint for `g`.

## i. Overview

Then
`(trace A)² / n ≤ trace (A²)`, with equality exactly when `A = (trace A / n) • 1`
(`LinearMap.BilinForm.trace_sq_div_le_trace_pow_two`).

**Implementation notes**

The form and the endomorphism are algebraic data; the inner product defined by `g` and an
orthonormal eigenbasis of `A` enter only the proof. In dimension zero both sides vanish, since
`x / 0 = 0`, and the equality criterion still holds.

## ii. Key results

* `trace_sq_div_le_trace_pow_two`

## iii. Table of contents

- A. The trace inequality for a self-adjoint endomorphism of a positive real form

## iv. References

* `Mathlib.Analysis.InnerProductSpace.Spectrum`
* `Mathlib.LinearAlgebra.QuadraticForm.Basic`
-/

/-!
## A. The trace inequality for a self-adjoint endomorphism of a positive real form
-/

public section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The squared trace divided by dimension bounds the trace of the square. Equality detects
exactly scalar endomorphisms. The form supplies its own positive inner product. -/
lemma trace_sq_div_le_trace_pow_two {g : LinearMap.BilinForm ℝ V} (hs : g.IsSymm)
    (hp : g.toQuadraticMap.PosDef) {A : Module.End ℝ V} (hA : g.IsSelfAdjoint A) :
    (LinearMap.trace ℝ V A) ^ 2 / Module.finrank ℝ V ≤ LinearMap.trace ℝ V (A ^ 2) ∧
      ((LinearMap.trace ℝ V A) ^ 2 / Module.finrank ℝ V = LinearMap.trace ℝ V (A ^ 2) ↔
        A = (LinearMap.trace ℝ V A / Module.finrank ℝ V) • 1) := by
  classical
  let core : InnerProductSpace.Core ℝ V := {
    inner := fun x y ↦ g x y
    conj_inner_symm := fun x y ↦ hs.eq y x
    re_inner_nonneg := fun x ↦ hp.nonneg x
    add_left := fun x y z ↦ by simp
    smul_left := fun x y c ↦ by simp
    definite := hp.anisotropic }
  let _ : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ core
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ V)
  have h : A.IsSymmetric := hA
  let b := (h.eigenvectorBasis rfl).toBasis
  let M := A.toMatrix b b
  have hM : M.IsSymm := by
    rw [show M = _ from h.toMatrix_eigenvectorBasis rfl]
    exact Matrix.isSymm_diagonal _
  have ht := Matrix.trace_sq_eq_trace_sq_div_add M
  have hn := hM.traceFreePart_sq_nonneg_eq_zero_iff
  have hA₁ := LinearMap.trace_eq_matrix_trace ℝ b A
  have hA₂ := LinearMap.trace_eq_matrix_trace ℝ b (A ^ 2)
  rw [← LinearMap.toMatrix_pow] at hA₂
  change LinearMap.trace ℝ V A = M.trace at hA₁
  change LinearMap.trace ℝ V (A ^ 2) = (M ^ 2).trace at hA₂
  simp only [Fintype.card_fin] at ht
  rw [hA₁, hA₂]
  refine ⟨by linarith only [ht, hn.1], ?_⟩
  have hm : M.traceFreePart = 0 ↔ A = (M.trace / Module.finrank ℝ V) • 1 := by
    rw [Matrix.traceFreePart, sub_eq_zero]
    simpa only [map_smul, LinearMap.toMatrix_one, Fintype.card_fin] using
      ((LinearMap.toMatrix b b).injective.eq_iff (a := A)
        (b := (M.trace / Module.finrank ℝ V) • 1))
  rw [← hm, ← hn.2]
  constructor <;> intro he <;> linarith only [ht, he]

end LinearMap.BilinForm
