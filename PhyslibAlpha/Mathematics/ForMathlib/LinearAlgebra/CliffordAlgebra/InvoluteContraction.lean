/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Contraction and the grade involution

Contraction anticommutes with the involution.

## i. Overview

On the exterior algebra it satisfies the
anticommutation relation with left multiplication by a vector.

## ii. Key results

* `contractLeft_involute`
* `contractLeft_ι_mul_add_ι_mul_contractLeft`
* `ι_mul_contractLeft_ι_mul`

## iii. Table of contents

- A. Contraction and the grade involution

## iv. References

* `Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation`
* `Mathlib.LinearAlgebra.CliffordAlgebra.Contraction`
* `Mathlib.LinearAlgebra.CliffordAlgebra.Fold`
-/

/-!
## A. Contraction and the grade involution
-/

@[expose] public section

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- **Contraction is odd**: it anticommutes with the grade involution. -/
lemma contractLeft_involute (d : Module.Dual R M) (x : CliffordAlgebra Q) :
    contractLeft d (involute x) = -involute (contractLeft d x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, contractLeft_algebraMap, map_zero, neg_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]
  | ι_mul x m hx =>
    rw [map_mul, involute_ι, neg_mul, map_neg, contractLeft_ι_mul, hx, contractLeft_ι_mul,
      map_sub, map_smul, map_mul, involute_ι]
    simp only [mul_neg, neg_mul, sub_neg_eq_add, neg_add_rev]

end CliffordAlgebra

namespace ExteriorAlgebra

open CliffordAlgebra (contractLeft contractLeft_ι_mul)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **The canonical anticommutation relation** of wedge and contraction:
`φ⌋(ι m ∧ x) + ι m ∧ φ⌋x = φ m • x`. -/
lemma contractLeft_ι_mul_add_ι_mul_contractLeft (φ : Module.Dual R M) (m : M)
    (x : ExteriorAlgebra R M) :
    contractLeft (Q := 0) φ (ι R m * x) + ι R m * contractLeft (Q := 0) φ x = φ m • x :=
  (congrArg (· + _) (contractLeft_ι_mul _ _ _)).trans (sub_add_cancel _ _)

/-- The number operator `ι m ∧ φ⌋·` commutes with the wedge by `ι m'` when `φ m' = 0`. -/
lemma ι_mul_contractLeft_ι_mul {φ : Module.Dual R M} {m m' : M} (h : φ m' = 0)
    (x : ExteriorAlgebra R M) :
    ι R m * contractLeft (Q := 0) φ (ι R m' * x) =
      ι R m' * (ι R m * contractLeft (Q := 0) φ x) := by
  rw [contractLeft_ι_mul, h, zero_smul, zero_sub, mul_neg, ← mul_assoc, ← mul_assoc,
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap m m'), neg_mul, neg_neg]

end ExteriorAlgebra
