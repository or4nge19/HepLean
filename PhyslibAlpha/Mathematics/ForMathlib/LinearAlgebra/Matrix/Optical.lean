/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-!
# Traces of a quotient block and the trace-free part of a matrix

An endomorphism that kills a line and takes values in a hyperplane containing the line has the
same first and second traces as the map it induces on the hyperplane modulo the line.

## i. Overview

In an
adapted basis, indexed by `Option (Option ι)` with `none` spanning the line and `some none`
transverse to the hyperplane, the induced map is the submatrix on the indices `some (some i)`.
For a real square matrix of size `n`, the trace of `B ^ 2` is `(trace B)² / n` plus the trace of
the square of the trace-free part, and the latter is a sum of squares when `B` is symmetric.

* `Matrix.screenBlock`: the submatrix on the indices `some (some i)`.
* `Matrix.traceFreePart`: `B - (trace B / n) • 1`.

**Implementation notes**

The quotient of the hyperplane by the line is the screen space of the geometry of null
hypersurfaces, hence the name `Matrix.screenBlock`. The statements include `n = 0`, through the
convention `x / 0 = 0`.

## ii. Key results

* `Matrix.trace_eq_trace_screenBlock`, `Matrix.trace_sq_eq_trace_screenBlock_sq`: `B` and `B ^ 2`
  have the traces of the block and of its square.
* `Matrix.trace_sq_eq_trace_sq_div_add`: `trace (B ^ 2) = (trace B)² / n + trace (B₀ ^ 2)` for the
  trace-free part `B₀`.
* `Matrix.IsSymm.traceFreePart_sq_nonneg_eq_zero_iff`: for symmetric `B`, `trace (B₀ ^ 2) ≥ 0`,
  with equality exactly when `B₀ = 0`.
* `Matrix.trace_sq_eq_selfAdjointPart_sub_skewAdjointPart`: `trace (B ^ 2)` is the difference of
  the squared Frobenius norms of the symmetric and antisymmetric parts of `B`.

## iii. Table of contents

- A. Traces of a quotient block and the trace-free part of a matrix

## iv. References

* `Mathlib.LinearAlgebra.Matrix.Trace`
* `Mathlib.LinearAlgebra.Matrix.Symmetric`
* `Mathlib.LinearAlgebra.Matrix.PosDef`
-/

/-!
## A. Traces of a quotient block and the trace-free part of a matrix
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix induced on the hyperplane modulo its distinguished line in adapted coordinates.
The first coordinate spans the line; the second is transverse to the hyperplane. -/
@[expose] def screenBlock {R : Type*} (B : Matrix (Option (Option ι)) (Option (Option ι)) R) :
    Matrix ι ι R :=
  B.submatrix (fun i ↦ some (some i)) (fun i ↦ some (some i))

omit [DecidableEq ι] in
/-- The two discarded diagonal entries vanish. -/
lemma trace_eq_trace_screenBlock {R : Type*} [AddCommMonoid R]
    (B : Matrix (Option (Option ι)) (Option (Option ι)) R)
    (hc : B none none = 0) (hr : B (some none) (some none) = 0) :
    B.trace = B.screenBlock.trace := by
  simp [trace, Fintype.sum_option, hc, hr, screenBlock]

/-- For a matrix killing the line and taking values in the hyperplane, `B ^ 2` has the trace of
the square of its quotient block. -/
lemma trace_sq_eq_trace_screenBlock_sq {R : Type*} [Semiring R]
    (B : Matrix (Option (Option ι)) (Option (Option ι)) R)
    (hc : ∀ i, B i none = 0) (hr : ∀ j, B (some none) j = 0) :
    (B ^ 2).trace = (B.screenBlock ^ 2).trace := by
  simp [sq, trace, Matrix.mul_apply, Fintype.sum_option, hc, hr, screenBlock]

/-- The trace-free part in dimension `card ι`, including the empty matrix. -/
@[expose] noncomputable def traceFreePart (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  B - (B.trace / Fintype.card ι) • 1

/-- The trace of `B ^ 2` is `(trace B)² / n` plus the trace of the square of the trace-free
part, in every size `n`. -/
lemma trace_sq_eq_trace_sq_div_add (B : Matrix ι ι ℝ) :
    (B ^ 2).trace = B.trace ^ 2 / Fintype.card ι + (B.traceFreePart ^ 2).trace := by
  by_cases h : Fintype.card ι = 0
  · simp [h, traceFreePart]
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast h
    simp only [traceFreePart, sq, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, trace_sub, trace_smul, smul_eq_mul, trace_one]
    field_simp
    ring

/-- For a symmetric matrix, the trace of the square of the trace-free part is nonnegative, and
vanishes exactly when the trace-free part does. -/
lemma IsSymm.traceFreePart_sq_nonneg_eq_zero_iff {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    0 ≤ (B.traceFreePart ^ 2).trace ∧
      ((B.traceFreePart ^ 2).trace = 0 ↔ B.traceFreePart = 0) := by
  have hS : B.traceFreePart.IsSymm := hB.sub (isSymm_one.smul _)
  have hT : B.traceFreePart.conjTranspose = B.traceFreePart := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.eq
  rw [sq]
  simpa only [hT] using And.intro
    (posSemidef_conjTranspose_mul_self B.traceFreePart).trace_nonneg
    (trace_conjTranspose_mul_self_eq_zero_iff (A := B.traceFreePart))

/-- The trace of the square of a real matrix is the difference of the squared Frobenius norms of
its self-adjoint and skew-adjoint parts. -/
lemma trace_sq_eq_selfAdjointPart_sub_skewAdjointPart (B : Matrix ι ι ℝ) :
    let S : Matrix ι ι ℝ := selfAdjointPart ℝ B
    let W : Matrix ι ι ℝ := skewAdjointPart ℝ B
    (B ^ 2).trace = (Sᵀ * S).trace - (Wᵀ * W).trace := by
  intro S W
  simp only [sq, trace, diag_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [S, W, selfAdjointPart_apply_coe, skewAdjointPart_apply_coe, star_eq_conjTranspose]
  ring

/-- A scalar matrix is its own trace part: its trace-free part vanishes. -/
lemma traceFreePart_smul_one (c : ℝ) : traceFreePart (c • (1 : Matrix ι ι ℝ)) = 0 := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact Subsingleton.elim _ _
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [traceFreePart, trace_smul, trace_one, smul_eq_mul, mul_div_assoc, div_self hn, mul_one,
      sub_self]

end Matrix
