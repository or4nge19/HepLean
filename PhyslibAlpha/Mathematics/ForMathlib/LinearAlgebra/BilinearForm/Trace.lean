/-
Copyright (c) 2026 Myeongjin Kang. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
The PhyslibAlpha port is released under Apache 2.0 as described in LICENSE.
The original MIT notice and permission terms follow.
Authors: Myeongjin Kang, Matteo Cipollina

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Trace

/-!
# Trace of skew-adjoint endomorphisms

An endomorphism `f` of a finite-dimensional vector space, skew-adjoint for a nondegenerate
bilinear form `B`, is conjugate through `LinearMap.BilinForm.toDual` to the negative of its dual
transpose.

## i. Overview

Hence `trace f = -trace f`, and the trace vanishes when `2 ≠ 0`
(`LinearMap.IsSkewAdjoint.trace_eq_zero`). The form need not be symmetric, and the scalars form
any field.

## ii. Key results

* `trace_eq_zero`

## iii. Table of contents

- A. Trace of skew-adjoint endomorphisms

## iv. References

* `Mathlib.LinearAlgebra.BilinearForm.Properties`
* `Mathlib.LinearAlgebra.Trace`
-/

/-!
## A. Trace of skew-adjoint endomorphisms
-/

public section

namespace LinearMap.IsSkewAdjoint

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V} {f : V →ₗ[K] V}

/-- Skew-adjoint endomorphisms have zero trace for any nondegenerate form
outside characteristic two. -/
lemma trace_eq_zero (hf : B.IsSkewAdjoint f) (hB : B.Nondegenerate) (h2 : (2 : K) ≠ 0) :
    LinearMap.trace K V f = 0 := by
  let e := B.toDual hB
  have hconj : e.toLinearMap ∘ₗ f =
      -((Module.Dual.transpose (R := K) f) ∘ₗ e.toLinearMap) := by
    ext v w
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, Module.Dual.transpose_apply,
      LinearEquiv.coe_coe]
    change B (f v) w = -B v (f w)
    simpa using hf v w
  have hneg : f = -(e.symm.conj (Module.Dual.transpose (R := K) f)) := by
    ext v
    have h := congrArg (fun L : V →ₗ[K] Module.Dual K V ↦ e.symm (L v)) hconj
    simpa [LinearEquiv.conj_apply] using h
  have htr := congrArg (LinearMap.trace K V) hneg
  rw [map_neg, LinearMap.trace_conj', LinearMap.trace_transpose'] at htr
  have hzero : (2 : K) * LinearMap.trace K V f = 0 := by
    simpa only [two_mul] using eq_neg_iff_add_eq_zero.mp htr
  exact (mul_eq_zero.mp hzero).resolve_left h2

end LinearMap.IsSkewAdjoint
