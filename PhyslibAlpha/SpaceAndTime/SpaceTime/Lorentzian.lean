/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.Geometry.Lorentzian
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct

/-!
# Minkowski spacetime is Lorentzian

The Minkowski product makes `d + 1`-dimensional spacetime a Lorentzian manifold.

## i. Overview

`Lorentz.Vector.minkowskiProduct` is a continuous symmetric nondegenerate bilinear form on
`Lorentz.Vector d`, the type underlying `SpaceTime d`, so it is a pseudo-inner product. In the
`(+, -, …, -)` convention of `minkowskiProduct`, the form is positive definite on the time axis
and negative definite on the spatial vectors, so its coindex is `1` and its index is `d`. With
this constant metric on its tangent spaces, Minkowski spacetime is a smooth Lorentzian manifold.

The Minkowski pseudo-inner product is a definition and not an instance: `Lorentz.Vector d` already
carries the Euclidean inner product `Lorentz.Vector.innerProductSpace`, and with it a pseudo-inner
product of index `0`. Introduce the Minkowski one with `letI` where it is meant.

## ii. Key results

- `Lorentz.Vector.minkowskiPseudoInner` : the Minkowski product as a pseudo-inner product.
- `Lorentz.Vector.index_minkowskiPseudoInner` and `Lorentz.Vector.coindex_minkowskiPseudoInner` :
  the index is `d` and the coindex is `1`.
- `minkowskiMatrix.signature` : the Minkowski matrix has one positive and `d` negative directions.
- `Lorentz.Vector.isLorentzian_minkowskiPseudoInner` : Minkowski spacetime is a Lorentzian
  manifold.

## iii. Table of contents

- A. The Minkowski pseudo-inner product
- B. The signature of the Minkowski product
- C. Minkowski spacetime as a Lorentzian manifold

## iv. References

- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 3, Minkowski space after Definition 2, in the opposite sign convention.
  [ref: oneill_1983_semi_riemannian]

-/

@[expose] public section

open Module PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace Lorentz.Vector

variable {d : ℕ}

/-!

## A. The Minkowski pseudo-inner product

-/

/-- The Minkowski product as a pseudo-inner product on `Vector d`. It is a definition and not an
instance, since `Vector d` already carries the Euclidean inner product. -/
noncomputable abbrev minkowskiPseudoInner (d : ℕ) : PseudoInnerProductSpace ℝ (Vector d) where
  pseudoInnerSL := minkowskiProduct
  pseudoInner_conj_symm p q := minkowskiProduct_symm q p
  pseudoInner_nondegenerate p h := (minkowskiProduct_eq_zero_forall_iff p).mp h

lemma pseudoInner_minkowskiPseudoInner (p q : Vector d) :
    (letI := minkowskiPseudoInner d; pseudoInner ℝ p q) = ⟪p, q⟫ₘ :=
  rfl

/-!

## B. The signature of the Minkowski product

-/

lemma finrank_eq : finrank ℝ (Vector d) = 1 + d := by
  rw [finrank_eq_card_basis (basis (d := d))]
  simp

/-- The time axis, on which the Minkowski product is positive definite. -/
noncomputable def timeAxis (d : ℕ) : Submodule ℝ (Vector d) :=
  Submodule.span ℝ {basis (Sum.inl 0)}

/-- The vectors with vanishing time component, on which the Minkowski product is negative
definite. -/
noncomputable def spatial (d : ℕ) : Submodule ℝ (Vector d) :=
  LinearMap.ker (temporalCLM d).toLinearMap

lemma mem_spatial_iff {v : Vector d} : v ∈ spatial d ↔ v.timeComponent = 0 := by
  simp [spatial, temporalCLM_apply_eq_timeComponent]

lemma minkowskiProduct_basis_inl_self :
    ⟪basis (d := d) (Sum.inl 0), basis (d := d) (Sum.inl 0)⟫ₘ = (1 : ℝ) := by
  rw [minkowskiProduct_toCoord]
  simp [basis_apply]

/-- The Minkowski product is negative definite on `spatial d`. -/
lemma minkowskiProduct_self_neg_of_mem_spatial {v : Vector d} (hv : v ∈ spatial d)
    (h0 : v ≠ 0) : ⟪v, v⟫ₘ < 0 := by
  have ht := mem_spatial_iff.mp hv
  have hs : v.spatialPart ≠ 0 := fun h ↦ h0 (eq_zero_of_timeComponent_of_spatialPart ht h)
  rw [minkowskiProduct_self_eq_sq_sub, ht, zero_pow (by decide : 2 ≠ 0), zero_sub]
  exact neg_lt_zero.mpr (pow_pos (norm_pos_iff.mpr hs) _)

/-- The Minkowski product is positive definite on `timeAxis d`. -/
lemma minkowskiProduct_self_pos_of_mem_timeAxis {w : Vector d} (hw : w ∈ timeAxis d)
    (h0 : w ≠ 0) : 0 < ⟪w, w⟫ₘ := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hc : c ≠ 0 := by
    rintro rfl
    exact h0 (by simp)
  rw [minkowskiProduct_smul_self, minkowskiProduct_basis_inl_self, mul_one]
  exact sq_pos_of_ne_zero hc

lemma finrank_timeAxis : finrank ℝ (timeAxis d) = 1 :=
  finrank_span_singleton (basis.ne_zero (Sum.inl 0))

lemma finrank_spatial : finrank ℝ (spatial d) = d := by
  have hsurj : LinearMap.range (temporalCLM d).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr fun c ↦ ⟨c • basis (Sum.inl 0), by simp⟩
  have h := LinearMap.finrank_range_add_finrank_ker (temporalCLM d).toLinearMap
  rw [hsurj, finrank_top, finrank_self, finrank_eq] at h
  rw [spatial]
  omega

lemma finrank_spatial_add_finrank_timeAxis :
    finrank ℝ (spatial d) + finrank ℝ (timeAxis d) = finrank ℝ (Vector d) := by
  rw [finrank_spatial, finrank_timeAxis, finrank_eq, add_comm]

/-- **The Minkowski signature.** In the `(+, -, …, -)` convention the index is the spatial
dimension `d`. -/
lemma index_minkowskiPseudoInner (d : ℕ) :
    (letI := minkowskiPseudoInner d; index (Vector d)) = d := by
  let _ := minkowskiPseudoInner d
  rw [index_eq_of_negDef_of_posDef (V := spatial d) (W := timeAxis d)
    (fun v hv h0 ↦ minkowskiProduct_self_neg_of_mem_spatial hv h0)
    (fun w hw h0 ↦ minkowskiProduct_self_pos_of_mem_timeAxis hw h0)
    finrank_spatial_add_finrank_timeAxis, finrank_spatial]

/-- The time axis is a positive definite subspace of maximal dimension. -/
lemma coindex_minkowskiPseudoInner (d : ℕ) :
    (letI := minkowskiPseudoInner d; coindex (Vector d)) = 1 := by
  let _ := minkowskiPseudoInner d
  rw [coindex_eq_of_negDef_of_posDef (V := spatial d) (W := timeAxis d)
    (fun v hv h0 ↦ minkowskiProduct_self_neg_of_mem_spatial hv h0)
    (fun w hw h0 ↦ minkowskiProduct_self_pos_of_mem_timeAxis hw h0)
    finrank_spatial_add_finrank_timeAxis, finrank_timeAxis]

/-- In coordinates, the quadratic form of the Minkowski product is that of the Minkowski
matrix. -/
lemma minkowskiPseudoInner_equivalent_matrix (d : ℕ) :
    (letI := minkowskiPseudoInner d; toQuadraticForm (Vector d)).Equivalent
      (@minkowskiMatrix d).toBilin'.toQuadraticMap := by
  refine ⟨⟨(equivPi d).toLinearEquiv, fun v ↦ ?_⟩⟩
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, toQuadraticForm_apply,
    pseudoInner_minkowskiPseudoInner]
  rw [minkowskiProduct_toCoord_minkowskiMatrix, Matrix.toBilin'_apply', minkowskiMatrix.as_diagonal]
  simp [dotProduct, Matrix.mulVec_diagonal, mul_comm]

/-- The Minkowski matrix in dimension `1 + d` has one positive and `d` negative directions. -/
lemma _root_.minkowskiMatrix.signature (d : ℕ) :
    sigPos (@minkowskiMatrix d).toBilin'.toQuadraticMap = 1 ∧
      sigNeg (@minkowskiMatrix d).toBilin'.toQuadraticMap = d := by
  rw [← (minkowskiPseudoInner_equivalent_matrix d).sigPos_eq,
    ← (minkowskiPseudoInner_equivalent_matrix d).sigNeg_eq]
  exact ⟨coindex_minkowskiPseudoInner d, index_minkowskiPseudoInner d⟩

/-!

## C. Minkowski spacetime as a Lorentzian manifold

-/

/-- The Minkowski metric on the tangent spaces of `Vector d`, modelled on itself. Like
`minkowskiPseudoInner`, it is a definition and not an instance. -/
noncomputable abbrev tangentMinkowskiPseudoInner (d : ℕ) (x : Vector d) :
    PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Vector d) x) :=
  letI := minkowskiPseudoInner d
  TangentSpace.pseudoInnerProductSpace x

/-- **Minkowski spacetime is a smooth pseudo-Riemannian manifold**, with constant metric. -/
lemma isContMDiffPseudoRiemannianBundle_minkowski (d : ℕ) (n : ℕ∞ω) :
    letI := tangentMinkowskiPseudoInner d
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, Vector d) n (Vector d)
      (TangentSpace 𝓘(ℝ, Vector d) : Vector d → Type _) :=
  letI := minkowskiPseudoInner d
  isContMDiffPseudoRiemannianBundle_self n

/-- **Minkowski spacetime is a Lorentzian manifold**: its metric has coindex `1` at every
point. -/
lemma isLorentzian_minkowskiPseudoInner (d : ℕ) :
    letI := tangentMinkowskiPseudoInner d
    PseudoRiemannian.IsLorentzian 𝓘(ℝ, Vector d) (Vector d) :=
  letI := tangentMinkowskiPseudoInner d
  ⟨fun _ ↦ coindex_minkowskiPseudoInner d⟩

end Lorentz.Vector
