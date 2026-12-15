/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Trivialization
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Regularity of the flat connection in a frame

On a `C^{n+1}` vector bundle, the flat covariant derivative of a trivialization `e` in the atlas
is `C^n` on every open subset of the base set of `e`: it loses one derivative, as the derivative
of the coordinates does, and reading the result in the trivialization at another point
introduces a coordinate change of the same regularity.

## i. Overview

No locality argument or
finite-dimensionality of the base is needed.

## ii. Key results

* `Bundle.Trivialization.contMDiffCovariantDerivativeOn_flatCovariantDerivative`: the flat
  covariant derivative of `e` is `C^n` on the base set of `e`.

## iii. Table of contents

- A. Regularity of the flat connection in a frame

## iv. References

* `Mathlib.Geometry.Manifold.ContMDiffMFDeriv`
* `Mathlib.Geometry.Manifold.VectorBundle.Hom`
-/

/-!
## A. Regularity of the flat connection in a frame
-/

public section

open Bundle Function Set NormedSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

namespace Bundle.Trivialization

variable {n : ℕ∞ω} (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
  [IsManifold I 1 M] [ContMDiffVectorBundle (n + 1) F V I]

/-- The flat covariant derivative of `e` is `C^n` on any open subset of `e.baseSet`. -/
lemma contMDiffCovariantDerivativeOn_flatCovariantDerivative_of_subset
    {t : Set M} (htopen : IsOpen t) (hsub : t ⊆ e.baseSet) :
    ContMDiffCovariantDerivativeOn F n (e.flatCovariantDerivative I) t where
  contMDiff {σ} hσ := by
    have : ContMDiffVectorBundle n F V I :=
      ContMDiffVectorBundle.of_le (n := n + 1) le_self_add
    have hτ : ContMDiffOn I 𝓘(𝕜, F) (n + 1)
        (fun y ↦ e.continuousLinearMapAt 𝕜 y (σ y)) t :=
      ((e.contMDiffOn_section_iff htopen hsub).1 hσ).congr
        fun x hx ↦ e.continuousLinearMapAt_apply_of_mem 𝕜 (hsub hx) (σ x)
    intro x₀ hx₀
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hA : ContMDiffAt I 𝓘(𝕜, F →L[𝕜] F) n
        (fun x ↦ (e.coordChangeL 𝕜 (trivializationAt F V x₀) x : F →L[𝕜] F)) x₀ :=
      (contMDiffOn_coordChangeL e (trivializationAt F V x₀)).contMDiffAt
        ((e.open_baseSet.inter (trivializationAt F V x₀).open_baseSet).mem_nhds
          ⟨hsub hx₀, FiberBundle.mem_baseSet_trivializationAt F V x₀⟩)
    have hB : ContMDiffAt I 𝓘(𝕜, E →L[𝕜] F) n
        (inTangentCoordinates I 𝓘(𝕜, F) id (fun y ↦ e.continuousLinearMapAt 𝕜 y (σ y))
          (fun x ↦ mfderiv I 𝓘(𝕜, F) (fun y ↦ e.continuousLinearMapAt 𝕜 y (σ y)) x) x₀) x₀ :=
      ContMDiffAt.mfderiv_const (hτ.contMDiffAt (htopen.mem_nhds hx₀)) le_rfl
    refine (hA.clm_comp hB).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds (hsub hx₀),
      (trivializationAt F V x₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt F V x₀)] with x hx hx'
    ext v
    simp only [ContinuousLinearMap.inCoordinates, inTangentCoordinates, flatCovariantDerivative,
      mvfderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
      TangentBundle.continuousLinearMapAt_model_space, e.symmL_apply hx,
      ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace, id_eq]
    rw [e.coordChangeL_apply (trivializationAt F V x₀) ⟨hx, hx'⟩,
      (trivializationAt F V x₀).continuousLinearMapAt_apply_of_mem 𝕜 hx']
    rfl

/-- The flat covariant derivative of `e` is `C^n` on `e.baseSet`. -/
lemma contMDiffCovariantDerivativeOn_flatCovariantDerivative :
    ContMDiffCovariantDerivativeOn F n (e.flatCovariantDerivative I) e.baseSet :=
  contMDiffCovariantDerivativeOn_flatCovariantDerivative_of_subset e e.open_baseSet subset_rfl

end Bundle.Trivialization
