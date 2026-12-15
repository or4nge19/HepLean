/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.AlgebraicCurvature

/-!
# Naturality of curvature contractions

Ricci commutes with transport by a linear equivalence over any commutative ring.

## i. Overview

For a nondegenerate form over a field, contraction, Schouten and the Weyl projection
commute with transport as well. The last two are unchanged by rescaling the form,
including in the exceptional characteristics where the decomposition fails.

## ii. Key results

* `ricci_congr`
* `contraction_congr`
* `schouten_congr`
* `weyl_congr`

## iii. Table of contents

- A. Naturality of curvature contractions

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.AlgebraicCurvature`
-/

/-!
## A. Naturality of curvature contractions
-/

public section

open Module

namespace LinearMap

/-- Ricci is natural under linear equivalences, without a metric or a rank assumption. -/
lemma ricci_congr {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W) {T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V}
    {U : W →ₗ[R] W →ₗ[R] W →ₗ[R] W} (h : ∀ x y z, U (e x) (e y) (e z) = e (T x y z)) :
    ricci U = BilinForm.congr e (ricci T) := by
  ext y z
  obtain ⟨y, rfl⟩ := e.surjective y
  obtain ⟨z, rfl⟩ := e.surjective z
  rw [BilinForm.congr_apply, e.symm_apply_apply, e.symm_apply_apply, ricci_apply, ricci_apply,
    ← trace_conj' ((T.flip y).flip z) e]
  congr 1
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  simp [LinearEquiv.conj_apply, h]

namespace BilinForm

variable {K V W N : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [AddCommGroup N] [Module K N] {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
  {c : K} (hc : c ≠ 0)

/-- Multiplication by a unit preserves nondegeneracy in both slots. -/
lemma Nondegenerate.smul (h : B.Nondegenerate) (hc : c ≠ 0) : (c • B).Nondegenerate :=
  ⟨fun x hx ↦ h.1 x fun y ↦ (mul_eq_zero.mp (hx y)).resolve_left hc,
    fun y hy ↦ h.2 y fun x ↦ (mul_eq_zero.mp (hy x)).resolve_left hc⟩

variable [FiniteDimensional K V]

/-- Inverse contraction has weight minus one, including for vector-valued maps. -/
lemma contraction_smul (Φ : V →ₗ[K] V →ₗ[K] N) :
    (c • B).contraction (hB.smul hc) Φ = c⁻¹ • B.contraction hB Φ := by
  let b := finBasis K V
  rw [contraction_eq_sum _ _ b, contraction_eq_sum _ _ b, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_smul]
  apply congrArg (Φ (b i))
  refine ((c • B).toDual (hB.smul hc)).injective (b.ext fun j ↦ ?_)
  rw [toDual_def, toDual_def, apply_dualBasis_left]
  simp [apply_dualBasis_left, hc]

/-- Schouten is unchanged by rescaling the background bilinear form. -/
lemma schouten_smul : (c • B).schouten (hB.smul hc) = B.schouten hB := by
  ext T x y
  simp only [schouten_apply, scalarCurvature_apply, contraction_smul hB hc,
    LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
  simp only [div_eq_mul_inv]
  field_simp

/-- Raising the last index cancels the scale of the metric factor. -/
lemma kulkarniNomizu_smul_self :
    (c • B).kulkarniNomizu (hB.smul hc) (c • B) = B.kulkarniNomizu hB B := by
  ext A x y z
  refine ((c • B).toDual (hB.smul hc)).injective ?_
  ext w
  rw [toDual_def, toDual_def, apply_kulkarniNomizu_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul, apply_kulkarniNomizu_apply]
  ring

/-- The Weyl projection on mixed tensors is independent of the scale. -/
lemma weyl_smul : (c • B).weyl (hB.smul hc) = B.weyl hB := by
  apply LinearMap.ext
  intro T
  rw [weyl_apply, weyl_apply, schouten_smul hB hc, kulkarniNomizu_smul_self hB hc]

variable [FiniteDimensional K W] (e : V ≃ₗ[K] W)

/-- Transporting both slots preserves contraction by the inverse bilinear form. -/
lemma contraction_congr {Φ : V →ₗ[K] V →ₗ[K] N} {Ψ : W →ₗ[K] W →ₗ[K] N}
    (h : ∀ x y, Ψ (e x) (e y) = Φ x y) :
    (congr e B).contraction (hB.congr e) Ψ = B.contraction hB Φ := by
  let b := finBasis K V
  rw [contraction_eq_sum _ _ (b.map e), contraction_eq_sum _ _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Basis.map_apply, ← h]
  apply congrArg (Ψ (e (b i)))
  refine ((congr e B).toDual (hB.congr e)).injective ((b.map e).ext fun j ↦ ?_)
  rw [toDual_def, toDual_def, apply_dualBasis_left]
  simp [apply_dualBasis_left]

variable {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V} {U : W →ₗ[K] W →ₗ[K] W →ₗ[K] W}

/-- Transport of the Schouten tensor by a linear equivalence. -/
lemma schouten_congr (h : ∀ x y z, U (e x) (e y) (e z) = e (T x y z)) :
    (congr e B).schouten (hB.congr e) U = congr e (B.schouten hB T) := by
  rw [schouten_apply, schouten_apply, scalarCurvature_apply, scalarCurvature_apply,
    ricci_congr e h, contraction_congr hB e (Φ := ricci T) (by simp), e.finrank_eq]
  ext x y
  rfl

/-- Transport of the mixed Weyl tensor by a linear equivalence. -/
lemma weyl_congr (h : ∀ x y z, U (e x) (e y) (e z) = e (T x y z)) (x y z : V) :
    (congr e B).weyl (hB.congr e) U (e x) (e y) (e z) = e (B.weyl hB T x y z) := by
  rw [weyl_apply, weyl_apply, schouten_congr hB e h]
  simp only [LinearMap.sub_apply, h, map_sub]
  congr 1
  refine ((congr e B).toDual (hB.congr e)).injective ?_
  ext w
  obtain ⟨w, rfl⟩ := e.surjective w
  rw [toDual_def, toDual_def, apply_kulkarniNomizu_apply]
  simp only [congr_apply, e.symm_apply_apply, apply_kulkarniNomizu_apply]

end BilinForm
end LinearMap
