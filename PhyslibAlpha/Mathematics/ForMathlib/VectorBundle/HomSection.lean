/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Operations on sections of homomorphism bundles

Evaluation, identities and composition of smooth bundle morphisms are smooth.

## i. Overview

Evaluation also acts on the total space of the source bundle.

## ii. Key results

* `clmApply`
* `clmComp`
* `clmComp_apply`
* `Bundle.Trivialization.contMDiffAt_comp_continuousLinearMapAt`

## iii. Table of contents

- A. Operations on sections of homomorphism bundles

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection`
* `Mathlib.Geometry.Manifold.VectorBundle.Hom`
-/

/-!
## A. Operations on sections of homomorphism bundles
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω}
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x : M, TopologicalSpace (V x)] [FiberBundle F V]

namespace ContMDiffSection

section Hom

variable {F' F'' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup F''] [NormedSpace 𝕜 F'']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
  {U : M → Type*} [TopologicalSpace (TotalSpace F'' U)] [∀ x, TopologicalSpace (U x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  [∀ x, AddCommGroup (U x)] [∀ x, Module 𝕜 (U x)] [FiberBundle F'' U] [VectorBundle 𝕜 F'' U]
  [∀ x, IsTopologicalAddGroup (U x)] [∀ x, ContinuousSMul 𝕜 (U x)]

/-- A `C^n` bundle morphism `A : V → W` over `id_M` applied to a `C^n` section of `V`:
`x ↦ A x (σ x)`. -/
noncomputable def clmApply (A : Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯) (σ : Cₛ^n⟮I; F, V⟯) :
    Cₛ^n⟮I; F', W⟯ :=
  ⟨fun x => A x (σ x), fun x => (A.contMDiff x).clm_bundle_apply (σ.contMDiff x)⟩

/-- Evaluation of a bundle morphism on a section is fibrewise. -/
@[simp] lemma clmApply_apply (A : Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯)
    (σ : Cₛ^n⟮I; F, V⟯) (x : M) : clmApply A σ x = A x (σ x) :=
  rfl

/-- **A `C^n` bundle morphism over `id_M` is a `C^n` map of total spaces**, `v ↦ A v`. -/
lemma contMDiff_totalSpace_apply (A : Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯) :
    ContMDiff (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F')) n
      (fun v : TotalSpace F V ↦ TotalSpace.mk' F' v.proj (A v.proj v.2)) := fun v ↦
  ((A.contMDiff v.proj).comp v (contMDiff_proj V v)).clm_bundle_apply contMDiffAt_id

section Id

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]

/-- The identity bundle morphism `V → V`, as a `C^n` section of the hom-bundle: read in the frame
at `x₀` it is the identity near `x₀`. -/
noncomputable def clmId : Cₛ^n⟮I; F →L[𝕜] F, fun x => V x →L[𝕜] V x⟯ :=
  ⟨fun x => ContinuousLinearMap.id 𝕜 (V x), fun x₀ => by
    refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
    refine (contMDiffAt_const (c := ContinuousLinearMap.id 𝕜 F)).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x₀)] with x hx
    exact ContinuousLinearMap.ext fun v =>
      (trivializationAt F V x₀).continuousLinearMapAt_symmL hx v⟩

/-- The identity section acts by the identity on each fibre. -/
@[simp] lemma clmId_apply (x : M) :
    (clmId (I := I) (F := F) (V := V) (n := n)) x = ContinuousLinearMap.id 𝕜 (V x) :=
  rfl

end Id

/-- Composition of `C^n` bundle morphisms over `id_M`: `x ↦ A x ∘L B x`. -/
noncomputable def clmComp (A : Cₛ^n⟮I; F' →L[𝕜] F'', fun x => W x →L[𝕜] U x⟯)
    (B : Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯) :
    Cₛ^n⟮I; F →L[𝕜] F'', fun x => V x →L[𝕜] U x⟯ :=
  ⟨fun x => (A x).comp (B x), fun x₀ => by
    refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
    have hA := ((contMDiffAt_hom_bundle _).1 (A.contMDiff x₀)).2
    have hB := ((contMDiffAt_hom_bundle _).1 (B.contMDiff x₀)).2
    refine (hA.clm_comp hB).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt F' W x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F' W x₀)] with x hx
    exact ContinuousLinearMap.ext fun v => congrArg
      ((trivializationAt F'' U x₀).continuousLinearMapAt 𝕜 x ∘ A x)
      ((trivializationAt F' W x₀).symmL_continuousLinearMapAt (R := 𝕜) hx _).symm⟩

/-- Composition of sections of homomorphism bundles is fibrewise. -/
@[simp] lemma clmComp_apply (A : Cₛ^n⟮I; F' →L[𝕜] F'', fun x => W x →L[𝕜] U x⟯)
    (B : Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯) (x : M) :
    clmComp A B x = (A x).comp (B x) :=
  rfl

end Hom

end ContMDiffSection

section ContinuousLinearMapAt

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- **A frame followed by a fixed functional is a `C^n` dual section**: for a trivialization `e` in
the atlas and `L : F →L[𝕜] F'`, the section `m ↦ L ∘ e_m` of `Hom(V, F')` is `C^n` on `e.baseSet`.
In the frame at `x` it is `L` after a coordinate change. This is the dual of Mathlib's
`Bundle.Trivialization.contMDiffAt_symmL`. -/
lemma Bundle.Trivialization.contMDiffAt_comp_continuousLinearMapAt
    [ContMDiffVectorBundle n F V I] (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (L : F →L[𝕜] F') {x : M} (hx : x ∈ e.baseSet) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] F')) n
      (fun m ↦ TotalSpace.mk' (F →L[𝕜] F') (E := fun m ↦ V m →L[𝕜] Trivial M F' m) m
        (L.comp (e.continuousLinearMapAt 𝕜 m))) x := by
  have hx' : x ∈ (trivializationAt F V x).baseSet := mem_baseSet_trivializationAt F V x
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  refine ((contMDiffAt_const (c := L)).clm_comp
    (contMDiffAt_coordChangeL (IB := I) (n := n) hx' hx)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx,
    (trivializationAt F V x).open_baseSet.mem_nhds hx'] with m hm hm'
  ext v
  simp [ContinuousLinearMap.inCoordinates, coordChangeL_apply' _ e ⟨hm', hm⟩,
    coe_linearMapAt_of_mem _ hm, (trivializationAt F V x).symmL_apply hm',
    (trivializationAt F V x).mk_symm hm']

end ContinuousLinearMapAt
