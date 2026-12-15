/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Continuous coordinate forms

## i. Overview

The dual coordinates of a finite-dimensional basis are continuous over a complete field.

## ii. Key results

* `coordL`
* `coordL_apply_of_ne`
* `coordL_apply_eq_ite`
* `sum_coordL_smul`

## iii. Table of contents

- A. Continuous coordinate forms

## iv. References

* `Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible`
* `Mathlib.Topology.Algebra.Module.FiniteDimension`
-/

/-!
## A. Continuous coordinate forms
-/

@[expose] public section

namespace Module.Basis

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [CompleteSpace 𝕜] [T2Space E] [FiniteDimensional 𝕜 E] {ι : Type*}

/-- The `i`-th coordinate form of a basis of a finite-dimensional space over a complete field, as
a continuous linear map: the coframe `dx^i` dual to `b`. -/
noncomputable def coordL (b : Basis ι 𝕜 E) (i : ι) : E →L[𝕜] 𝕜 :=
  LinearMap.toContinuousLinearMap (b.coord i)

/-- The underlying linear map is the basis coordinate. -/
@[simp, norm_cast]
lemma coe_coordL (b : Basis ι 𝕜 E) (i : ι) : (b.coordL i : E →ₗ[𝕜] 𝕜) = b.coord i :=
  rfl

/-- The coordinate form evaluates to the corresponding coefficient. -/
@[simp]
lemma coordL_apply (b : Basis ι 𝕜 E) (i : ι) (x : E) : b.coordL i x = b.repr x i := by
  rw [coordL, LinearMap.coe_toContinuousLinearMap', coord_apply]

/-- A coordinate form takes the value one on its own basis vector. -/
lemma coordL_self (b : Basis ι 𝕜 E) (i : ι) : b.coordL i (b i) = 1 := by
  rw [coordL_apply, repr_self, Finsupp.single_eq_same]

/-- A coordinate form vanishes on the other basis vectors. -/
lemma coordL_apply_of_ne (b : Basis ι 𝕜 E) {i j : ι} (h : i ≠ j) : b.coordL j (b i) = 0 := by
  rw [coordL_apply, repr_self, Finsupp.single_eq_of_ne' h]

/-- The coordinates of a basis vector are Kronecker deltas. -/
lemma coordL_apply_eq_ite (b : Basis ι 𝕜 E) (i j : ι) [Decidable (i = j)] :
    b.coordL j (b i) = if i = j then 1 else 0 := by
  rw [coordL_apply, repr_self_apply]

/-- Every vector is the sum of its coordinates times the basis. -/
lemma sum_coordL_smul [Fintype ι] (b : Basis ι 𝕜 E) (x : E) :
    ∑ i, b.coordL i x • b i = x := by
  simp only [coordL_apply]
  exact b.sum_repr x

end Module.Basis
