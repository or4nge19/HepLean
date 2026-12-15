/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IsManifold.Basic

/-!
# The tangent bundle of a `C³` and of a `C⁴` manifold

The tangent bundle of a `C^{n+1}` manifold is a `C^n` vector bundle
(`TangentBundle.contMDiffVectorBundle`).

## i. Overview

This file registers the cases `n = 2` and `n = 3` as
instances, so that a theorem stated on a `C³` or a `C⁴` manifold needs no separate hypothesis on
its tangent bundle. It also shows that the tangent trivialization at a point is the identity on the
fibre over that point, that the tangent trivializations of a normed space are the identity, and
how a field of bilinear forms on the tangent bundle reads in the trivialization at a point.

## ii. Key results

* `TangentBundle.instContMDiffVectorBundleTwo`: the tangent bundle of a `C³` manifold is `C²`.
* `TangentBundle.instContMDiffVectorBundleThree`: the tangent bundle of a `C⁴` manifold is `C³`.
* `TangentBundle.continuousLinearMapAt_trivializationAt_self`,
  `TangentBundle.symmL_trivializationAt_self`: read at its own centre, the tangent trivialization
  is the identity.
* `TangentBundle.bilin_trivializationAt_apply`,
  `ContMDiffAt.contDiffWithinAt_bilin_trivializationAt`: a field of bilinear forms read in the
  trivialization at `x` is the form on the vectors carried by the tangent coordinate change, and a
  `C^k` field reads `C^k` there.

## iii. Table of contents

- A. The tangent bundle of a `C³` and of a `C⁴` manifold

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 1 (the tangent bundle).
-/

/-!
## A. The tangent bundle of a `C³` and of a `C⁴` manifold
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TangentBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent bundle of a `C³` manifold is a `C²` vector bundle. -/
instance instContMDiffVectorBundleTwo [h : IsManifold I 3 M] :
    ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I := by
  have : IsManifold I (2 + 1) M := h
  exact TangentBundle.contMDiffVectorBundle

/-- The tangent bundle of a `C⁴` manifold is a `C³` vector bundle. -/
instance instContMDiffVectorBundleThree [h : IsManifold I 4 M] :
    ContMDiffVectorBundle 3 E (TangentSpace I : M → Type _) I := by
  have : IsManifold I (3 + 1) M := h
  exact TangentBundle.contMDiffVectorBundle


section Self

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Read at its own centre, the tangent trivialization is the identity. -/
lemma continuousLinearMapAt_trivializationAt_self (b : M) :
    (trivializationAt E (TangentSpace I) b).continuousLinearMapAt 𝕜 b =
      ContinuousLinearMap.id 𝕜 E :=
  ContinuousLinearMap.ext fun v => by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source H b)]
    exact tangentCoordChange_self (I := I) (x := b) (z := b) (v := v) (mem_extChartAt_source b)

/-- Read at its own centre, the inverse tangent trivialization is the identity. -/
lemma symmL_trivializationAt_self (b : M) :
    (trivializationAt E (TangentSpace I) b).symmL 𝕜 b = ContinuousLinearMap.id 𝕜 E :=
  ContinuousLinearMap.ext fun v => by
    rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H b)]
    exact tangentCoordChange_self (I := I) (x := b) (z := b) (v := v) (mem_extChartAt_source b)

/-- Read at its own centre, the inverse tangent trivialization fixes every vector. -/
lemma symm_trivializationAt_self (b : M) (w : E) :
    (trivializationAt E (TangentSpace I) b).symm b w = w := by
  rw [← Trivialization.symmL_apply (R := 𝕜) _ (mem_baseSet_trivializationAt E (TangentSpace I) b),
    symmL_trivializationAt_self]
  rfl

/-- Read at its own centre, the tangent trivialization returns the vector itself. -/
lemma trivializationAt_self_snd (v : TangentBundle I M) :
    (trivializationAt E (TangentSpace I) v.proj v).2 = v.2 := by
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _
    (mem_baseSet_trivializationAt E (TangentSpace I) v.proj),
    continuousLinearMapAt_trivializationAt_self]
  rfl

end Self

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- On a model space the inverse tangent trivialization is the identity of the fibre. -/
lemma symmL_model_space_id (b b' : F) :
    (trivializationAt F (TangentSpace 𝓘(𝕜, F)) b).symmL 𝕜 b' =
      ContinuousLinearMap.id 𝕜 (TangentSpace 𝓘(𝕜, F) b') :=
  TangentBundle.symmL_model_space b b'

/-- On a model space the tangent trivialization is the identity of the fibre. -/
lemma continuousLinearMapAt_model_space_id (b b' : F) :
    (trivializationAt F (TangentSpace 𝓘(𝕜, F)) b).continuousLinearMapAt 𝕜 b' =
      ContinuousLinearMap.id 𝕜 (TangentSpace 𝓘(𝕜, F) b') :=
  TangentBundle.continuousLinearMapAt_model_space b b'

end TangentBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Every trivialization of the tangent bundle of the tangent bundle of a normed space `F` reads a
tangent vector as itself. -/
lemma snd_trivializationAt_tangentBundle_model_space_apply (p₀ p : TangentBundle 𝓘(𝕜, F) F)
    (u : F × F) :
    (trivializationAt (F × F) (TangentSpace (𝓘(𝕜, F).prod 𝓘(𝕜, F))) p₀ ⟨p, u⟩).2 = u := by
  simp only [TangentBundle.trivializationAt_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, tangentBundle_model_space_coe_chartAt,
    tangentBundle_model_space_coe_chartAt_symm, modelWithCorners_prod_coe,
    modelWithCornersSelf_coe, modelWithCorners_prod_coe_symm, modelWithCornersSelf_coe_symm,
    Prod.map_id, Set.range_id, fderivWithin_univ]
  exact DFunLike.congr_fun (fderiv_id (𝕜 := 𝕜) (E := F × F)) u

section BilinearForm

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A field of bilinear forms on `TM`, read at `y` in the trivialization at `x`, is the form at
`y` on the vectors carried from the chart at `x` by the tangent coordinate change. -/
lemma TangentBundle.bilin_trivializationAt_apply {x y : M} (hy : y ∈ (chartAt H x).source)
    (φ : TangentSpace I y →L[𝕜] TangentSpace I y →L[𝕜] 𝕜) (u w : E) :
    (trivializationAt (E →L[𝕜] E →L[𝕜] 𝕜)
      (fun y ↦ TangentSpace I y →L[𝕜] TangentSpace I y →L[𝕜] 𝕜) x ⟨y, φ⟩).2 u w =
      φ (tangentCoordChange I x y y u) (tangentCoordChange I x y y w) := by
  rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ hy hy (mem_univ _),
    ← Trivialization.symmL_apply (R := 𝕜) (trivializationAt E (TangentSpace I) x) hy,
    ← Trivialization.symmL_apply (R := 𝕜) (trivializationAt E (TangentSpace I) x) hy,
    TangentBundle.symmL_trivializationAt_eq_core hy,
    Trivialization.coe_linearMapAt_of_mem _ (mem_univ _)]
  rfl

/-- A `C^k` field of bilinear forms reads `C^k` in its chart, at the chart centre. -/
lemma ContMDiffAt.contDiffWithinAt_bilin_trivializationAt {k : WithTop ℕ∞}
    {φ : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜} {x : M}
    (hφ : ContMDiffAt I (I.prod 𝓘(𝕜, E →L[𝕜] E →L[𝕜] 𝕜)) k
      (fun y ↦ TotalSpace.mk' (E →L[𝕜] E →L[𝕜] 𝕜) y (φ y)) x) :
    ContDiffWithinAt 𝕜 k (fun z ↦ (trivializationAt (E →L[𝕜] E →L[𝕜] 𝕜)
      (fun y ↦ TangentSpace I y →L[𝕜] TangentSpace I y →L[𝕜] 𝕜) x
        ⟨(extChartAt I x).symm z, φ ((extChartAt I x).symm z)⟩).2) (range I)
      (extChartAt I x x) := by
  simpa [extChartAt_model_space_eq_id, chartAt_self_eq, Function.comp_def] using
    (contMDiffAt_iff.1 ((contMDiffAt_section_iff x).1 hφ)).2

end BilinearForm
