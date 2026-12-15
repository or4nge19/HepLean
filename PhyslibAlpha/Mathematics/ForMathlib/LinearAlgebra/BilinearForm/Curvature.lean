/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module

/-!
# Algebraic curvature in dimension two

Let `B` be a nondegenerate symmetric bilinear form on a two-dimensional vector space `V` over a
field in which `2` is invertible.

## i. Overview

A trilinear map `R` that is alternating in its first two
arguments and whose endomorphisms `R u v` are skew-adjoint for `B` is a multiple of the
constant-curvature operator: `R u v w = κ • (B v w • u - B u w • v)` for some scalar `κ`
(`LinearMap.BilinForm.exists_eq_constant_curvature_of_finrank_eq_two`). Over `ℝ` the form may
have any signature; no norm or positivity is used.

**Conventions**

With the sign `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]` used in this library, which is minus
O'Neill's (Lemma 3.35), `κ • (B v w • u - B u w • v)` is the curvature of constant sectional
curvature `κ`; in O'Neill's sign it is `R_{uv} w = κ (B w u • v - B w v • u)` (Corollary 3.43).

## ii. Key results

* `exists_eq_constant_curvature_of_finrank_eq_two`

## iii. Table of contents

- A. Algebraic curvature in dimension two

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press,
  1983, Lemma 3.35 and Corollary 3.43.
-/

/-!
## A. Algebraic curvature in dimension two
-/

public section

open Module

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]

/-- In dimension two, alternation of the direction slots and skew-adjointness of each
curvature endomorphism force the constant-curvature formula over any field of characteristic
different from two. -/
lemma exists_eq_constant_curvature_of_finrank_eq_two
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hdim : Module.finrank K V = 2) (R : V →ₗ[K] V →ₗ[K] V →ₗ[K] V)
    (hR : ∀ u, R u u = 0)
    (hskew : ∀ u v w z, B (R u v w) z = -B w (R u v z)) :
    ∃ κ : K, ∀ u v w, R u v w = κ • (B v w • u - B u w • v) := by
  classical
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by rw [hdim]; decide)
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin 2) K V, B.IsOrthoᵢ b := by
    have hh := exists_orthogonal_basis (B := B) (isSymm_iff.mp hB)
    rw [hdim] at hh
    exact hh
  have h00 : B (b 0) (b 0) ≠ 0 :=
    hb.not_isOrtho_basis_self_of_separatingLeft hnd.1 0
  have h11 : B (b 1) (b 1) ≠ 0 :=
    hb.not_isOrtho_basis_self_of_separatingLeft hnd.1 1
  have h01 : B (b 0) (b 1) = 0 := hb (by decide : (0 : Fin 2) ≠ 1)
  have h10 : B (b 1) (b 0) = 0 := hb (by decide : (1 : Fin 2) ≠ 0)
  let C : V →ₗ[K] V →ₗ[K] V →ₗ[K] V :=
    LinearMap.mk₂ K (fun u v ↦ (B v).smulRight u - (B u).smulRight v)
      (by intro u u' v; ext w; simp; module)
      (by intro c u v; ext w; simp; module)
      (by intro u v v'; ext w; simp; module)
      (by intro c u v; ext w; simp; module)
  have hC (u v w : V) : C u v w = B v w • u - B u w • v := rfl
  have hswap (u v : V) : R v u = -(R u v) := by
    have h := hR (u + v)
    simp only [map_add, LinearMap.add_apply, hR, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hdiag (w : V) : B (R (b 0) (b 1) w) w = 0 := by
    have h := hskew (b 0) (b 1) w w
    rw [← hB.eq (R (b 0) (b 1) w) w] at h
    exact (mul_eq_zero.mp (show (2 : K) * B (R (b 0) (b 1) w) w = 0 by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp h)).resolve_left (Invertible.ne_zero (2 : K))
  have hcross : B (R (b 0) (b 1) (b 0)) (b 1) =
      -B (R (b 0) (b 1) (b 1)) (b 0) := by
    rw [hskew, hB.eq (b 0)]
  let κ := B (R (b 0) (b 1) (b 1)) (b 0) / (B (b 1) (b 1) * B (b 0) (b 0))
  have hA : R (b 0) (b 1) = κ • C (b 0) (b 1) := by
    apply b.ext
    intro i
    apply (B.toDual hnd).injective
    apply b.ext
    intro j
    change B (R (b 0) (b 1) (b i)) (b j) = B (κ • C (b 0) (b 1) (b i)) (b j)
    fin_cases i <;> fin_cases j <;>
      simp [hC, h01, h10, hdiag, hcross, κ] <;> field_simp [h00, h11]
  have hRC : R = κ • C := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    fin_cases i <;> fin_cases j
    · ext w
      simp [hR, hC]
    · exact hA
    · change R (b 1) (b 0) = κ • C (b 1) (b 0)
      rw [hswap, hA]
      ext w
      simp [hC]
      module
    · ext w
      simp [hR, hC]
  refine ⟨κ, fun u v w ↦ ?_⟩
  rw [hRC]
  rfl

end LinearMap.BilinForm
