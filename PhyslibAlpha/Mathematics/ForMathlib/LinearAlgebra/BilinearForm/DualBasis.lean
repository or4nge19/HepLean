/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Contraction against the dual basis of a nondegenerate bilinear form

## i. Overview

For a nondegenerate bilinear form `B` and a bilinear map `Φ`, the sum `∑ᵢ Φ bᵢ bⁱ` over a basis `b`
and its `B`-dual basis `bⁱ = B.dualBasis hB b i` does not depend on the basis
(`LinearMap.BilinForm.sum_apply_dualBasis_eq`): it is the contraction of `Φ` by `B⁻¹`.

## ii. Key results

* `dualBasis_eq_sum_repr_smul_dualBasis`
* `sum_apply_dualBasis_eq`

## iii. Table of contents

- A. Contraction against the dual basis of a nondegenerate bilinear form

## iv. References

* `Mathlib.LinearAlgebra.BilinearForm.Properties`
-/

/-!
## A. Contraction against the dual basis of a nondegenerate bilinear form
-/

@[expose] public section

namespace LinearMap.BilinForm

open Module

variable {K V N ι κ : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup N]
  [Module K N] {B : LinearMap.BilinForm K V} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The `B`-dual basis of `c` in the `B`-dual basis of `b`: `cʲ = ∑ᵢ (c.repr bᵢ)ⱼ bⁱ`. -/
lemma dualBasis_eq_sum_repr_smul_dualBasis (hB : B.Nondegenerate) (b : Basis ι K V)
    (c : Basis κ K V) (j : κ) :
    B.dualBasis hB c j = ∑ i, c.repr (b i) j • B.dualBasis hB b i := by
  conv_lhs => rw [← (B.dualBasis hB b).sum_repr (B.dualBasis hB c j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualBasis_repr_apply]
  congr 1
  conv_lhs => rw [← c.sum_repr (b i)]
  rw [map_sum]
  simp [apply_dualBasis_left]

/-- **The contraction by `B⁻¹` does not depend on the basis**: `∑ᵢ Φ bᵢ bⁱ = ∑ⱼ Φ cⱼ cʲ`. -/
lemma sum_apply_dualBasis_eq (hB : B.Nondegenerate) (Φ : V →ₗ[K] V →ₗ[K] N)
    (b : Basis ι K V) (c : Basis κ K V) :
    ∑ i, Φ (b i) (B.dualBasis hB b i) = ∑ j, Φ (c j) (B.dualBasis hB c j) := by
  simp_rw [dualBasis_eq_sum_repr_smul_dualBasis hB b c, map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← c.sum_repr (b i)]
  rw [map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply]

end LinearMap.BilinForm
