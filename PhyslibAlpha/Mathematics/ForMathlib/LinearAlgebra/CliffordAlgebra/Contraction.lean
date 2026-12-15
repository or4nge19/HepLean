/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Contraction is a twisted derivation

Mathlib's `CliffordAlgebra.contractLeft_ι_mul` computes the contraction `d⌋(v x)` of a product with
a vector on the left.

## i. Overview

This file extends it to every product: `d⌋(a b) = (d⌋a) b + â (d⌋b)`, with
`â` the grade involution (`CliffordAlgebra.contractLeft_mul`). On the exterior algebra, where the
grade involution is `(-1)^k` in degree `k`, it is the graded Leibniz rule of the interior product.
Beats Mathlib (the vector case only) by the rule for every product and every quadratic form.

## ii. Key results

* `CliffordAlgebra.contractLeft_mul`: contraction by a linear form is an `involute`-twisted
  derivation, for every quadratic form.

## iii. Table of contents

- A. Contraction is a twisted derivation

## iv. References

* D. Grinberg, *The Clifford algebra and the Chevalley map: a computational approach* (2016),
  Theorem 6 (the case of a vector on the left, Mathlib's `contractLeft_ι_mul`).
* N. Bourbaki, *Algebra I*, Chapter III, §11, no. 9 (inner products on the exterior algebra are
  antiderivations).
-/

/-!
## A. Contraction is a twisted derivation
-/

@[expose] public section

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- **Contraction is an `involute`-twisted derivation**: `d⌋(a b) = (d⌋a) b + â (d⌋b)`. -/
lemma contractLeft_mul (d : Module.Dual R M) (a b : CliffordAlgebra Q) :
    contractLeft d (a * b) = contractLeft d a * b + involute a * contractLeft d b := by
  induction a using CliffordAlgebra.left_induction generalizing b with
  | algebraMap r =>
    rw [contractLeft_algebraMap_mul, contractLeft_algebraMap, zero_mul, zero_add,
      AlgHom.commutes]
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, map_add, add_mul, add_mul]; abel
  | ι_mul a v ha =>
    rw [mul_assoc, contractLeft_ι_mul, ha, contractLeft_ι_mul, map_mul, involute_ι, sub_mul,
      smul_mul_assoc]
    simp only [mul_add, neg_mul, mul_assoc]
    abel

end CliffordAlgebra
