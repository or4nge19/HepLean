/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Basic

/-!
# Lorentzian metrics

A Lorentzian metric has exactly one positive direction at every point: signature `(+, -, …, -)`.

## i. Overview

Physlib uses the signature `(+, -, …, -)` of `Lorentz.Vector.minkowskiProduct`, in which timelike
vectors have positive square. A pseudo-Riemannian metric is therefore Lorentzian when its coindex,
the number of positive directions, is `1` at every point. In the opposite "mostly plus" convention
of O'Neill, the same spacetime carries the negated metric, whose index is `1`; the two are
exchanged by `PseudoInnerProductSpace.index_neg`. O'Neill also asks for dimension at least `2`;
the class does not, so in dimension `1` every positive definite metric is Lorentzian. Coindex `1`
forces the model space to be finite-dimensional, and since the coindex is locally constant, on a
connected manifold it suffices to check it at one point.

## ii. Key results

- `PseudoRiemannian.IsLorentzian I M` : the metric has coindex `1` everywhere.
- `PseudoRiemannian.finiteDimensional_of_isLorentzian` : the model of a Lorentzian manifold is
  finite-dimensional.
- `PseudoRiemannian.index_add_one_eq_finrank` : a Lorentzian metric has `finrank ℝ E - 1`
  negative directions.
- `PseudoRiemannian.isLorentzian_of_coindex_eq_one` : on a preconnected manifold, being Lorentzian
  can be checked at a single point.

## iii. Table of contents

- A. Lorentzian signature

## iv. References

- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 3, after Definition 2, for Lorentz manifolds in the opposite sign convention.
  [ref: oneill_1983_semi_riemannian]

-/

@[expose] public section

/-!

## A. Lorentzian signature

-/

open Module
open scoped Manifold ContDiff

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

variable (I M) in
/-- A pseudo-Riemannian metric is *Lorentzian* if it has exactly one positive direction at every
point, the signature `(+, -, …, -)` of Physlib's Minkowski product. -/
class IsLorentzian : Prop where
  coindex_eq_one (x : M) : coindex I x = 1

@[simp]
lemma coindex_eq_one [IsLorentzian I M] (x : M) : coindex I x = 1 :=
  IsLorentzian.coindex_eq_one x

/-- The model of a Lorentzian manifold is finite-dimensional, since an infinite-dimensional
space has coindex `0`. -/
lemma finiteDimensional_of_isLorentzian [IsLorentzian I M] (x : M) : FiniteDimensional ℝ E :=
  PseudoInnerProductSpace.finiteDimensional_of_coindex_pos (E := TangentSpace I x)
    (Nat.one_pos.trans_eq (coindex_eq_one (I := I) x).symm)

/-- A Lorentzian metric has `finrank ℝ E - 1` negative directions. -/
lemma index_add_one_eq_finrank [IsLorentzian I M] (x : M) : index I x + 1 = finrank ℝ E := by
  rw [← coindex_add_index_eq_finrank (I := I) x, coindex_eq_one, add_comm]

/-- On a preconnected manifold, a `C^n` pseudo-Riemannian metric is Lorentzian as soon as it has
coindex `1` at one point. -/
lemma isLorentzian_of_coindex_eq_one [IsManifold I 1 M] (n : ℕ∞ω)
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] [PreconnectedSpace M]
    {x₀ : M} (h : coindex I x₀ = 1) : IsLorentzian I M :=
  ⟨fun x ↦ (coindex_eq_of_preconnectedSpace n x x₀).trans h⟩

end PseudoRiemannian
