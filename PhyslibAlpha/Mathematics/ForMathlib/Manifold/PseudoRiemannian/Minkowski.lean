/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.ProdDiff
public import PhyslibAlpha.Mathematics.Geometry.Lorentzian

/-!
# Vector spaces as pseudo-Riemannian manifolds, and Minkowski spacetime

A vector space carrying a pseudo-inner product is a pseudo-Riemannian manifold over itself, with
the constant metric `PseudoRiemannian.pseudoRiemannianMetricVectorSpace`.

## i. Overview

Its index and coindex
at every point are those of the form, so it is Lorentzian exactly when that coindex is `1`.

Applied to `PseudoInnerProductSpace.prodDiff ℝ F`, the form `t t' - ⟪x, x'⟫` on `ℝ × F`, this
gives Minkowski spacetime over an arbitrary finite-dimensional inner product space `F`, of
signature `(+, -, …, -)`; `F := EuclideanSpace ℝ (Fin 3)` gives four-dimensional Minkowski
spacetime. These are the witnesses that `PseudoRiemannian.IsLorentzian` is inhabited.

* `PseudoRiemannian.tangentPseudoInnerProductSpace V`: the fibrewise pseudo-inner products of the
  constant metric on the tangent spaces of `V`.

## ii. Key results

* `PseudoRiemannian.index_vectorSpace`, `PseudoRiemannian.coindex_vectorSpace`: the index and
  coindex of the constant metric are those of the form.
* `PseudoRiemannian.isLorentzian_vectorSpace`: a form of coindex `1` makes the vector space
  Lorentzian.
* `PseudoRiemannian.isLorentzian_prodDiff`: Minkowski spacetime `ℝ × F` is Lorentzian.

## iii. Table of contents

- A. Vector spaces as pseudo-Riemannian manifolds, and Minkowski spacetime

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.ProdDiff`
* `PhyslibAlpha.Mathematics.Geometry.Lorentzian`
-/

/-!
## A. Vector spaces as pseudo-Riemannian manifolds, and Minkowski spacetime
-/

@[expose] public section

open Bundle PseudoInnerProductSpace
open scoped Manifold Bundle ContDiff

namespace PseudoRiemannian

section VectorSpace

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]

/-- The fibrewise structure induced on the tangent spaces of `V` by the constant metric. -/
noncomputable abbrev tangentPseudoInnerProductSpace :
    ∀ x : V, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x) :=
  (pseudoRiemannianMetricVectorSpace V).toPseudoInnerProductSpace

attribute [local instance] tangentPseudoInnerProductSpace

/-- The tangent spaces of `V` carry exactly the form of `V`, so the index of the constant metric is
the index of the form. -/
lemma index_vectorSpace (x : V) : index 𝓘(ℝ, V) x = PseudoInnerProductSpace.index V := rfl

/-- The coindex of the constant metric is the coindex of the form. -/
lemma coindex_vectorSpace (x : V) : coindex 𝓘(ℝ, V) x = PseudoInnerProductSpace.coindex V := rfl

/-- A vector space whose pseudo-inner product has coindex one is a Lorentzian manifold. -/
lemma isLorentzian_vectorSpace (h : PseudoInnerProductSpace.coindex V = 1) :
    IsLorentzian 𝓘(ℝ, V) V :=
  ⟨fun x ↦ (coindex_vectorSpace V x).trans h⟩

end VectorSpace

section Minkowski

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

/-- Minkowski spacetime is a Lorentzian manifold.

The underlying vector space is `ℝ × F` with the form `t t' - ⟪x, x'⟫`, whose coindex is
`Module.finrank ℝ ℝ = 1` by `PseudoInnerProductSpace.coindex_prodDiff`. Taking
`F := EuclideanSpace ℝ (Fin 3)` gives four-dimensional spacetime. -/
lemma isLorentzian_prodDiff : IsLorentzian 𝓘(ℝ, ℝ × F) (ℝ × F) :=
  isLorentzian_vectorSpace (ℝ × F) (by rw [coindex_prodDiff]; simp)

end Minkowski

end PseudoRiemannian
