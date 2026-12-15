/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The Gram matrix of two families under a bilinear map

For a bilinear map `B : M₁ →ₗ[R] M₂ →ₗ[R] R` and any two families `v`, `w` (not bases), the
matrix `B (v i) (w j)` is `(b₁.toMatrix v)ᵀ * toMatrix₂ b₁ b₂ B * b₂.toMatrix w` for any bases
`b₁`, `b₂` (`LinearMap.of_apply_eq_transpose_toMatrix_mul_toMatrix₂_mul`); Mathlib's
`LinearMap.toMatrix₂_mul_basis_toMatrix` is the case of two bases.

## i. Overview

For families indexed like the
bases, its determinant is `b₁.det v * det (toMatrix₂ b₁ b₂ B) * b₂.det w`
(`LinearMap.det_of_apply_eq`), and precomposing the families by linear maps `f`, `g` multiplies
it by `det f * det g` (`LinearMap.det_of_apply_comp`). No symmetry, nondegeneracy or field is
asked: any commutative ring with finite bases.

## ii. Key results

* `of_apply_eq_transpose_toMatrix_mul_toMatrix₂_mul`
* `det_of_apply_eq`
* `det_of_apply_comp`

## iii. Table of contents

- A. The Gram matrix of two families under a bilinear map

## iv. References

* `Mathlib.LinearAlgebra.Determinant`
* `Mathlib.LinearAlgebra.Matrix.SesquilinearForm`
-/

/-!
## A. The Gram matrix of two families under a bilinear map
-/

@[expose] public section

open Module
open scoped Matrix

namespace LinearMap

variable {R M₁ M₂ ι κ α β : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Gram matrix of two families under a bilinear map is `Pᵀ G Q`, with `G` the matrix of
the map in two bases and `P`, `Q` the coordinates of the families in them. -/
lemma of_apply_eq_transpose_toMatrix_mul_toMatrix₂_mul (B : M₁ →ₗ[R] M₂ →ₗ[R] R)
    (b₁ : Basis ι R M₁) (b₂ : Basis κ R M₂) (v : α → M₁) (w : β → M₂) :
    Matrix.of (fun i j ↦ B (v i) (w j)) =
      (b₁.toMatrix v)ᵀ * toMatrix₂ b₁ b₂ B * b₂.toMatrix w := by
  ext i j
  rw [Matrix.of_apply]
  conv_lhs => rw [← b₁.sum_repr (v i), ← b₂.sum_repr (w j)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, toMatrix₂_apply, Basis.toMatrix_apply,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The Gram determinant of two families is `det v * det G * det w`, the determinants of the
families taken in the bases in which `G` is the matrix of the bilinear map. -/
lemma det_of_apply_eq (B : M₁ →ₗ[R] M₂ →ₗ[R] R) (b₁ : Basis ι R M₁) (b₂ : Basis ι R M₂)
    (v : ι → M₁) (w : ι → M₂) :
    (Matrix.of fun i j ↦ B (v i) (w j)).det = b₁.det v * (toMatrix₂ b₁ b₂ B).det * b₂.det w := by
  rw [of_apply_eq_transpose_toMatrix_mul_toMatrix₂_mul B b₁ b₂, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, ← Basis.det_apply, ← Basis.det_apply]

/-- The `det` law of the Gram determinant: moving the two families by linear maps `f` and `g`
multiplies it by `det f * det g`. The bases only witness finiteness. -/
lemma det_of_apply_comp (B : M₁ →ₗ[R] M₂ →ₗ[R] R) (b₁ : Basis ι R M₁) (b₂ : Basis ι R M₂)
    (f : M₁ →ₗ[R] M₁) (g : M₂ →ₗ[R] M₂) (v : ι → M₁) (w : ι → M₂) :
    (Matrix.of fun i j ↦ B (f (v i)) (g (w j))).det =
      f.det * g.det * (Matrix.of fun i j ↦ B (v i) (w j)).det := by
  refine (det_of_apply_eq B b₁ b₂ (f ∘ v) (g ∘ w)).trans ?_
  rw [Basis.det_comp, Basis.det_comp, det_of_apply_eq B b₁ b₂ v w]
  ring

end LinearMap
