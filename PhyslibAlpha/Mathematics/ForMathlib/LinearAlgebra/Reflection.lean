/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The determinant of a reflection

The pre-reflection `y ↦ y - f y • x` of a finite free module has determinant `1 - f x`, by the
matrix determinant lemma (the Weinstein–Aronszajn identity `det (1 - A B) = det (1 - B A)` with
`B A` a `1 × 1` matrix).

## i. Overview

In particular a reflection, `f x = 2`, has determinant `-1`, over every
commutative ring.

## ii. Key results

* `Module.det_preReflection`: `det (y ↦ y - f y • x) = 1 - f x`.
* `Module.det_reflection`, `Module.linearEquiv_det_reflection`: a reflection has determinant `-1`.

Mathlib computes the determinant of the orthogonal reflection of an inner product space
(`Submodule.det_reflection`); this is the determinant of `Module.reflection`, with no inner
product and over any commutative ring.

## iii. Table of contents

- A. The determinant of a reflection

## iv. References

* `Mathlib.LinearAlgebra.Reflection`
* `Mathlib.LinearAlgebra.Determinant`
* `Mathlib.LinearAlgebra.Matrix.SchurComplement`
-/

/-!
## A. The determinant of a reflection
-/

@[expose] public section

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] {x : M} {f : Dual R M}

/-- The determinant of the pre-reflection `y ↦ y - f y • x` is `1 - f x`. -/
lemma det_preReflection (x : M) (f : Dual R M) :
    LinearMap.det (preReflection x f) = 1 - f x := by
  classical
  let b := Module.Free.chooseBasis R M
  rw [← LinearMap.det_toMatrix b, preReflection, map_sub, LinearMap.toMatrix_id,
    LinearMap.toMatrix_smulRight, Matrix.vecMulVec_eq Unit, Matrix.det_one_sub_mul_comm,
    Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.replicateRow_mul_replicateCol_apply]
  congr 1
  conv_rhs => rw [← b.sum_repr x]
  rw [dotProduct, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, Function.comp_apply, mul_comm]

/-- A reflection has determinant `-1`. -/
lemma det_reflection (h : f x = 2) : LinearMap.det (reflection h : M →ₗ[R] M) = -1 :=
  (det_preReflection x f).trans (by rw [h]; norm_num)

/-- A reflection has determinant `-1`, as a unit. -/
lemma linearEquiv_det_reflection (h : f x = 2) : LinearEquiv.det (reflection h) = -1 :=
  Units.ext (by rw [LinearEquiv.coe_det, det_reflection h, Units.val_neg, Units.val_one])

end Module
