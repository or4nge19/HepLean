/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-!
# Congruence of matrices and quadratic forms

An invertible change of coordinates induces an isometry of quadratic forms.

## i. Overview

The same basis change acts on both slots of a bilinear form. No symmetry or
nondegeneracy of the form is needed.

## ii. Key results

- `Matrix.quadraticForm_equivalent_of_congruence` gives the isometry over a commutative ring.

## iii. Table of contents

- A. Congruent matrices

## iv. References

- Mathlib, `LinearAlgebra.Matrix.BilinearForm`.

-/

@[expose] public section

/-!

## A. Congruent matrices

-/

open scoped Matrix in
/-- An invertible change of basis `P` makes the quadratic forms of `Pᵀ * g * P` and `g`
equivalent. -/
lemma Matrix.quadraticForm_equivalent_of_congruence {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (g P : Matrix ι ι R) (hP : IsUnit P) :
    (Pᵀ * g * P).toBilin'.toQuadraticMap.Equivalent g.toBilin'.toQuadraticMap := by
  let e := P.toLinearEquiv' hP.nonempty_invertible.some
  refine ⟨⟨e, fun x ↦ ?_⟩⟩
  rw [← Matrix.toBilin'_comp]
  rfl
