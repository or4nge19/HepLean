/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Orientation

/-!
# Frame signs of nondegenerate frames square to one

The frame sign `Orientation.frameSign` takes values in `{-1, 0, 1}`, so a frame sign that does
not vanish squares to `1` (`Orientation.frameSign_mul_self_of_ne_zero`).

## i. Overview

In particular the frame
sign of a basis squares to `1` against every orientation
(`Orientation.frameSign_mul_frameSign_basis`): it is `± 1`
(`Orientation.abs_frameSign_basis`).

## ii. Key results

* `frameSign_mul_self_of_ne_zero`
* `frameSign_mul_frameSign_basis`
* `abs_frameSign_basis`
* `abs_frameSign_of_linearIndependent`

## iii. Table of contents

- A. Frame signs of nondegenerate frames square to one

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Orientation`
-/

/-!
## A. Frame signs of nondegenerate frames square to one
-/

@[expose] public section

namespace Orientation

variable {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup E]
  [Module K E] {ι : Type*}

/-- A nonvanishing frame sign squares to `1`. -/
lemma frameSign_mul_self_of_ne_zero (o : Orientation K E ι) {v : ι → E}
    (hv : o.frameSign v ≠ 0) : o.frameSign v * o.frameSign v = 1 := by
  rw [Orientation.frameSign, ← SignType.coe_mul, ← sign_mul,
    sign_pos (mul_self_pos.2 fun h ↦ hv (by rw [Orientation.frameSign, h, sign_zero,
      SignType.coe_zero])), SignType.coe_one]

/-- The frame sign of a basis squares to `1`, against every orientation. -/
lemma frameSign_mul_frameSign_basis [Fintype ι] (o : Orientation K E ι)
    (e : Module.Basis ι K E) :
    o.frameSign e * o.frameSign e = 1 :=
  o.frameSign_mul_self_of_ne_zero (o.frameSign_ne_zero e)

/-- The frame sign of a basis is `± 1`, against every orientation. -/
lemma abs_frameSign_basis [Fintype ι] (o : Orientation K E ι) (e : Module.Basis ι K E) :
    |o.frameSign e| = 1 :=
  (mul_self_eq_one_iff.1 (o.frameSign_mul_frameSign_basis e)).elim
    (fun h ↦ by rw [h, abs_one]) fun h ↦ by rw [h, abs_neg, abs_one]

/-- The frame sign of a frame that is a basis is `± 1`, against every orientation. -/
lemma abs_frameSign_of_linearIndependent [Fintype ι] (o : Orientation K E ι) {v : ι → E}
    (hli : LinearIndependent K v) (hsp : Submodule.span K (Set.range v) = ⊤) :
    |o.frameSign v| = 1 := by
  rw [← Module.Basis.coe_mk hli hsp.ge]
  exact o.abs_frameSign_basis _

end Orientation
