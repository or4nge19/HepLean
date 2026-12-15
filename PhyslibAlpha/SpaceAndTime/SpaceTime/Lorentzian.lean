/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EinsteinLeviCivita
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.IndefiniteDiagonal
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct

/-!
# Minkowski spacetime is Lorentzian

The Minkowski product makes `d + 1`-dimensional spacetime a Lorentzian manifold.

## i. Overview

`Lorentz.Vector.minkowskiProduct` is a continuous symmetric nondegenerate bilinear form on
`Lorentz.Vector d`, the type underlying `SpaceTime d`, so it is a pseudo-inner product.
The coordinate equivalence identifies its quadratic form with the one defined by
`minkowskiMatrix`. Since this is Mathlib's indefinite diagonal on `Fin 1 ⊕ Fin d`, the general
signature theorem gives coindex `1` and index `d`, including when `d = 0`.

Use `letI := minkowskiPseudoInner d` to select this metric locally. The Euclidean inner
product on `Lorentz.Vector d` continues to determine its norm and topology.

## ii. Key results

- `Lorentz.Vector.minkowskiPseudoInner` : the Minkowski product as a pseudo-inner product.
- `Lorentz.Vector.index_minkowskiPseudoInner` and `Lorentz.Vector.coindex_minkowskiPseudoInner` :
  the index is `d` and the coindex is `1`.
- `minkowskiMatrix.signature` : the Minkowski matrix has one positive and `d` negative directions.
- `Lorentz.Vector.isLorentzian_minkowskiPseudoInner` : Minkowski spacetime is a Lorentzian
  manifold.
- `Lorentz.Vector.satisfiesEinstein_minkowski_iff` characterizes the cosmological constant
  in vacuum.

## iii. Table of contents

- A. The Minkowski pseudo-inner product
- B. The signature of the Minkowski product
- C. Minkowski spacetime as a Lorentzian manifold
- D. The vacuum Einstein equation

## iv. References

- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 3, Minkowski space after Definition 2, in the opposite sign convention.
  [ref: oneill_1983_semi_riemannian]

-/

@[expose] public section

open PseudoInnerProductSpace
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
  have h := coindex_ofIndefiniteDiagonal_and_index_ofIndefiniteDiagonal (Fin 1) (Fin d)
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-- The spatial dimension is the negative index of the Minkowski product. -/
lemma index_minkowskiPseudoInner (d : ℕ) :
    (letI := minkowskiPseudoInner d; index (Vector d)) = d :=
  (minkowskiPseudoInner_equivalent_matrix d).sigNeg_eq.trans (minkowskiMatrix.signature d).2

/-- The time direction gives the unique positive direction in the signature. -/
lemma coindex_minkowskiPseudoInner (d : ℕ) :
    (letI := minkowskiPseudoInner d; coindex (Vector d)) = 1 :=
  (minkowskiPseudoInner_equivalent_matrix d).sigPos_eq.trans (minkowskiMatrix.signature d).1

/-!

## C. Minkowski spacetime as a Lorentzian manifold

-/

/-- The Minkowski metric on the tangent spaces of `Vector d`, modelled on itself. Like
`minkowskiPseudoInner`, it is a definition and not an instance. -/
noncomputable abbrev tangentMinkowskiPseudoInner (d : ℕ) (x : Vector d) :
    PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Vector d) x) :=
  letI := minkowskiPseudoInner d
  PseudoRiemannian.tangentPseudoInnerProductSpace (Vector d) x

/-- **Minkowski spacetime is a smooth pseudo-Riemannian manifold**, with constant metric. -/
lemma isContMDiffPseudoRiemannianBundle_minkowski (d : ℕ) (n : ℕ∞ω) :
    letI := tangentMinkowskiPseudoInner d
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, Vector d) n (Vector d)
      (TangentSpace 𝓘(ℝ, Vector d) : Vector d → Type _) :=
  letI := minkowskiPseudoInner d
  isContMDiffPseudoRiemannianBundle_self (V := Vector d) n

/-- **Minkowski spacetime is a Lorentzian manifold**: its metric has coindex `1` at every
point. -/
lemma isLorentzian_minkowskiPseudoInner (d : ℕ) :
    letI := tangentMinkowskiPseudoInner d
    PseudoRiemannian.IsLorentzian 𝓘(ℝ, Vector d) (Vector d) :=
  letI := minkowskiPseudoInner d
  PseudoRiemannian.isLorentzian_vectorSpace (Vector d) (coindex_minkowskiPseudoInner d)

/-!
## D. The vacuum Einstein equation
-/

/-- In every spatial dimension the Minkowski metric solves the vacuum Einstein equation
exactly when the cosmological constant vanishes. The time basis vector gives the converse
even in spatial dimension zero. -/
lemma satisfiesEinstein_minkowski_iff (d : ℕ) (Λ κ : ℝ) :
    letI := tangentMinkowskiPseudoInner d
    PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, Vector d) (Vector d) Λ κ 0 ↔ Λ = 0 := by
  let _ := minkowskiPseudoInner d
  let _ : Nontrivial (Vector d) := ⟨⟨_, _, basis.ne_zero (Sum.inl 0)⟩⟩
  constructor
  · intro h
    by_contra hΛ
    exact PseudoRiemannian.not_satisfiesEinstein_vectorSpace (Vector d) hΛ h
  · rintro rfl
    exact PseudoRiemannian.satisfiesEinstein_vectorSpace (Vector d) κ

end Lorentz.Vector
