/-
Copyright (c) 2025 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian

/-!
# Pseudo-Riemannian manifolds

A pseudo-Riemannian metric on a manifold is a pseudo-Riemannian structure on its tangent bundle,
and its index is constant on connected components.

## i. Overview

A pseudo-Riemannian metric on `M` is a family of pseudo-inner products on the tangent spaces,
`[∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]`, which is `C^n` in the sense of
`IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)`. Mathlib's
`RiemannianBundle` with `IsContMDiffRiemannianBundle` is the positive definite case. The index
and the coindex of the metric at a point are those of the tangent space there, and they are
constant on a preconnected manifold. A normed space with a pseudo-inner product, modelled on
itself, is a pseudo-Riemannian manifold with constant metric.

O'Neill requires a metric tensor to have constant index. Here the constancy of the index on a
preconnected manifold is a theorem, for a `C^n` metric with any `n`, on a manifold with corners
whose model may be infinite-dimensional.

## ii. Key results

- `PseudoRiemannian.index I x` and `PseudoRiemannian.coindex I x` : the numbers of negative and
  positive directions of the metric at `x`.
- `PseudoRiemannian.coindex_add_index_eq_finrank` : they add up to the dimension.
- `PseudoRiemannian.isLocallyConstant_index` and `PseudoRiemannian.isLocallyConstant_coindex` :
  both are locally constant.
- `PseudoRiemannian.index_eq_of_preconnectedSpace` : the index is constant on a preconnected
  manifold.
- `isContMDiffPseudoRiemannianBundle_self` : a normed space with a pseudo-inner product is a
  pseudo-Riemannian manifold.
- `TopologicalSpace.Opens.contMDiffAt_bilinearForm_iff` : on an open subset of a normed space, a
  field of bilinear forms is `C^n` at a point exactly when its coordinate expression is.

## iii. Table of contents

- A. The signature of a pseudo-Riemannian metric
- B. Normed spaces and their open subsets

## iv. References

- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 3, Definitions 1 and 2.

-/

@[expose] public section

open Bundle Module
open scoped Manifold ContDiff

/-!

## A. The signature of a pseudo-Riemannian metric

-/

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

variable (I) in
/-- The index of the metric at `x`: the largest dimension of a subspace of the tangent space on
which the metric is negative definite. It is `0` if the model is infinite-dimensional. -/
noncomputable def index (x : M) : ℕ := PseudoInnerProductSpace.index (TangentSpace I x)

variable (I) in
/-- The coindex of the metric at `x`: the largest dimension of a subspace of the tangent space on
which the metric is positive definite. It is `0` if the model is infinite-dimensional. -/
noncomputable def coindex (x : M) : ℕ := PseudoInnerProductSpace.coindex (TangentSpace I x)

lemma coindex_add_index_eq_finrank (x : M) : coindex I x + index I x = finrank ℝ E :=
  PseudoInnerProductSpace.coindex_add_index_eq_finrank (TangentSpace I x)

variable [IsManifold I 1 M]

/-- **The index is locally constant**: no constancy of the signature is assumed. -/
lemma isLocallyConstant_index (n : ℕ∞ω)
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] :
    IsLocallyConstant (index I : M → ℕ) :=
  Bundle.isLocallyConstant_index I n E (fun x : M ↦ TangentSpace I x)

/-- The coindex is locally constant. -/
lemma isLocallyConstant_coindex (n : ℕ∞ω)
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] :
    IsLocallyConstant (coindex I : M → ℕ) := by
  convert (isLocallyConstant_index (I := I) (M := M) n).comp (finrank ℝ E - ·) using 1
  funext x
  have h := coindex_add_index_eq_finrank (I := I) x
  simp only [Function.comp_apply]
  omega

/-- On a preconnected manifold the index is the same at every point. -/
lemma index_eq_of_preconnectedSpace (n : ℕ∞ω)
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] [PreconnectedSpace M]
    (x y : M) : index I x = index I y :=
  (isLocallyConstant_index n).apply_eq_of_preconnectedSpace x y

/-- On a preconnected manifold the coindex is the same at every point. -/
lemma coindex_eq_of_preconnectedSpace (n : ℕ∞ω)
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] [PreconnectedSpace M]
    (x y : M) : coindex I x = coindex I y :=
  (isLocallyConstant_coindex n).apply_eq_of_preconnectedSpace x y

end PseudoRiemannian

/-!

## B. Normed spaces and their open subsets

-/

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The tangent spaces of a normed space with a pseudo-inner product, modelled on itself, carry
that pseudo-inner product. It is not an instance: on a normed space which also carries an inner
product, it would compete with the Riemannian metric. -/
abbrev TangentSpace.pseudoInnerProductSpace [PseudoInnerProductSpace ℝ V] (x : V) :
    PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x) :=
  inferInstanceAs (PseudoInnerProductSpace ℝ V)

/-- **A normed space with a pseudo-inner product is a pseudo-Riemannian manifold**, with constant
metric. -/
lemma isContMDiffPseudoRiemannianBundle_self [PseudoInnerProductSpace ℝ V] (n : ℕ∞ω) :
    letI := TangentSpace.pseudoInnerProductSpace (V := V)
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) n V (TangentSpace 𝓘(ℝ, V) : V → Type _) := by
  let _ := TangentSpace.pseudoInnerProductSpace (V := V)
  refine ⟨fun _ ↦ PseudoInnerProductSpace.pseudoInnerSL, fun x ↦ ?_, fun _ _ _ ↦ rfl⟩
  simp only [contMDiffAt_section_iff]
  convert! contMDiffAt_const (c := (PseudoInnerProductSpace.pseudoInnerSL :
    V →L[ℝ] V →L[ℝ] ℝ))
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  rfl

namespace TopologicalSpace.Opens

variable {U : Opens V}

/-- On an open subset of a normed space, a field of bilinear forms on the tangent spaces is `C^n`
at a point exactly when its coordinate expression is. -/
lemma contMDiffAt_bilinearForm_iff {n : ℕ∞ω} {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x₀ : U} :
    ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) n
      (fun x : U ↦ TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
        (E := fun x : U ↦ TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ)
        x (g x)) x₀ ↔ ContDiffAt ℝ n g x₀ := by
  have hinv (x : U) (v : V) : (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).symm x v = v := by
    rw [← Trivialization.symmL_apply (R := ℝ) _ (mem_chart_source V x),
      TangentBundle.symmL_trivializationAt_eq_core (b₀ := x₀) (b := x) (mem_chart_source V x)]
    exact (tangentBundleCore 𝓘(ℝ, V) U).coordChange_self _ _ (mem_chart_source V x) v
  have hread (x : U) (b : TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ) :
      ContinuousLinearMap.inCoordinates V (TangentSpace 𝓘(ℝ, V)) (V →L[ℝ] ℝ)
        (fun y ↦ TangentSpace 𝓘(ℝ, V) y →L[ℝ] ℝ) x₀ x x₀ x b = b := by
    ext v w
    rw [inCoordinates_apply_eq₂ (mem_chart_source V x) (mem_chart_source V x) (by trivial)]
    simp [hinv]
    rfl
  refine (contMDiffAt_hom_bundle _).trans ((and_iff_right contMDiffAt_id).trans ?_)
  rw [Iff.of_eq (congrArg (ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) n · x₀)
    (funext fun x ↦ hread x (g x)))]
  exact contMDiffAt_subtype_iff.trans contMDiffAt_iff_contDiffAt

end TopologicalSpace.Opens

end NormedSpace
