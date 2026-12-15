/-
Copyright (c) 2025 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Lemmas
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Basic

/-!
# Pseudo-Riemannian metrics as data

A metric on the tangent bundle fixes the pairings used at all points of a manifold.

## i. Overview

A `C^n` pseudo-Riemannian metric on `M` is a `Bundle.ContMDiffPseudoRiemannianMetric` on its
tangent bundle, `PseudoRiemannianMetric I n M`; it produces the instances that theorems are stated
with. A vector space with a pseudo-inner product carries the constant metric. The index of a
metric is constant along preconnected sets, and a Riemannian metric has index `0`.

* `PseudoRiemannianMetric I n M`: a `C^n` metric on `M` as data.
* `PseudoRiemannian.pseudoRiemannianMetricVectorSpace V`: the constant metric on a vector space
  carrying a pseudo-inner product.

## ii. Key results

* `PseudoRiemannian.index_eq_of_isPreconnected`, `index_eq_of_mem_connectedComponent`: the index
  is constant along preconnected sets and connected components.
* `PseudoRiemannian.index_eq_zero_of_riemannianBundle`: a Riemannian metric has index `0`.

## iii. Table of contents

- A. Metrics on the tangent bundle
- B. A vector space with a pseudo-inner product is a pseudo-Riemannian manifold
- C. Riemannian manifolds are the index-zero case

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definitions 3.1 and 3.2.
-/

/-!
## A. Metrics on the tangent bundle
-/

@[expose] public section

open Bundle Module
open scoped Manifold Bundle Topology ContDiff

/-- A `C^n` pseudo-Riemannian metric on `M`: the tangent-bundle case of
`Bundle.ContMDiffPseudoRiemannianMetric`. Use it to produce the instances that theorems are
stated with. -/
abbrev PseudoRiemannianMetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (n : ℕ∞ω)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] :=
  Bundle.ContMDiffPseudoRiemannianMetric (IB := I) (n := n) (F := E)
    (E := fun x : M ↦ TangentSpace I x)

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] [IsManifold I 1 M]

omit [IsManifold I 1 M] in
/-- The index at `x` is the index of the tangent space, `QuadraticForm.sigNeg` of its quadratic
form (`PseudoInnerProductSpace.index_def`). -/
lemma index_def (x : M) : index I x = PseudoInnerProductSpace.index (TangentSpace I x) :=
  rfl

omit [IsManifold I 1 M] in
/-- The coindex at `x` is the coindex of the tangent space, `QuadraticForm.sigPos` of its quadratic
form (`PseudoInnerProductSpace.coindex_def`). -/
lemma coindex_def (x : M) : coindex I x = PseudoInnerProductSpace.coindex (TangentSpace I x) :=
  rfl

/-- The index is constant on preconnected subsets of the manifold. -/
lemma index_eq_of_isPreconnected (n : ℕ∞ω)
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] {s : Set M}
    (hs : IsPreconnected s) {x y : M} (hx : x ∈ s) (hy : y ∈ s) : index I x = index I y :=
  (isLocallyConstant_index (I := I) n).apply_eq_of_isPreconnected hs hx hy

/-- The index is constant along connected components. -/
lemma index_eq_of_mem_connectedComponent (n : ℕ∞ω)
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] {x y : M}
    (hy : y ∈ connectedComponent x) : index I y = index I x :=
  index_eq_of_isPreconnected n isConnected_connectedComponent.isPreconnected hy
    mem_connectedComponent

/-!
## B. A vector space with a pseudo-inner product is a pseudo-Riemannian manifold

This is the pseudo-Riemannian analogue of `riemannianMetricVectorSpace`, and the source of the
concrete examples: applied to `PseudoInnerProductSpace.prodDiff` it produces Minkowski spacetime.
-/

section VectorSpace

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]

/-- The constant pseudo-Riemannian metric on a vector space carrying a pseudo-inner product, given
by that form on each tangent space. -/
noncomputable def pseudoRiemannianMetricVectorSpace :
    Bundle.ContMDiffPseudoRiemannianMetric 𝓘(ℝ, V) ω V (fun (x : V) ↦ TangentSpace% x) where
  pseudoInner _ := PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V)
  symm _ v w := PseudoInnerProductSpace.pseudoInner_conj_symm (𝕜 := ℝ) (E := V) w v
  nondegenerate _ v hv := PseudoInnerProductSpace.pseudoInner_nondegenerate (𝕜 := ℝ) (E := V) v hv
  contMDiff x₀ := by
    -- In the identity chart the form reads as itself, so the section is constant.
    refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, contMDiffAt_const
      (M' := V →L[ℝ] V →L[ℝ] ℝ) (c := PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V))
      |>.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)⟩
    ext v w
    rw [inCoordinates_apply_eq₂ (by trivial) (by trivial) (by trivial),
      ← Trivialization.symmL_apply (R := ℝ) _ (by trivial),
      ← Trivialization.symmL_apply (R := ℝ) _ (by trivial), TangentBundle.symmL_model_space]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    rfl

end VectorSpace

/-!
## C. Riemannian manifolds are the index-zero case
-/

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

omit [IsManifold I 1 M] in
/-- A Riemannian metric has index `0` at every point: Riemannian geometry is the index-zero case.
The fibrewise form is the one supplied by `RiemannianBundle`, through
`InnerProductSpace.toPseudoInnerProductSpace`, so no adapter is involved.

The Riemannian case needs no class of its own: it is
`[RiemannianBundle (TangentSpace I : M → Type _)]`. -/
@[simp]
lemma index_eq_zero_of_riemannianBundle (x : M) : index I x = 0 :=
  PseudoInnerProductSpace.index_eq_zero_of_innerProductSpace (TangentSpace I x)

end Riemannian

end PseudoRiemannian
