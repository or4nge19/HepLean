/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Copyright (c) 2023 Floris van Doorn, Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Floris van Doorn, Heather Macbeth
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Constructions

/-!
# Regularity and differentiation of sections of a pullback bundle

Sections of a pullback bundle can be differentiated using their lifts to the original bundle.

## i. Overview

A section of the pullback `f *ᵖ V` is `C^n`, or differentiable, at a point exactly when its lift
into `V` is, provided the base map is `C^n`, or differentiable, at that point. This gives the
composition of a section of `V` with the base map as a section of `f *ᵖ V`, and the chain rule for
their preferred fibre coordinates. The base map need only be continuous; its differentiability
hypotheses are local.

* `ContMDiffSection.pullback`: a `C^n` section of `V` composed with a `C^p` map, `n ≤ p`, as a
  `C^n` section of the pullback bundle.

**Implementation notes**

The instance `ContMDiffVectorBundle.pullback` takes the base map as a bundled `C^n` map;
`ContMDiffVectorBundle.pullback_of_contMDiff` takes it in any continuous map class, with its
regularity as a hypothesis.

## ii. Key results

* `ContMDiffVectorBundle.pullback_of_contMDiff`: the pullback of a `C^n` vector bundle along a
  `C^n` map is a `C^n` vector bundle.
* `contMDiffAt_section_pullback_iff`, `mdifferentiableAt_section_pullback_iff`: a section of the
  pullback is `C^n`, or differentiable, exactly when its lift is.
* `mvfderiv_pullback_section_trivializationAt`: the chain rule in the preferred coordinates.

## iii. Table of contents

- A. Regularity and differentiation of sections of a pullback bundle

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection`
* `Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable`
* `Mathlib.Geometry.Manifold.VectorBundle.Pullback`
-/

/-!
## A. Regularity and differentiation of sections of a pullback bundle
-/

public section

open Bundle
open scoped Manifold ContDiff

section PullbackRegularity

variable {𝕜 B B' : Type*} {F : Type*} {V : B → Type*} {n : ℕ∞ω}
  [NontriviallyNormedField 𝕜] [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners 𝕜 EB' HB'}
  [TopologicalSpace B'] [ChartedSpace HB' B'] [FiberBundle F V]
  [VectorBundle 𝕜 F V] [ContMDiffVectorBundle n F V IB]
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B] {f : K}

/-- The pullback of a `C^n` vector bundle along a map of any continuous map class is a `C^n`
vector bundle as soon as the map is `C^n`. -/
lemma ContMDiffVectorBundle.pullback_of_contMDiff (hf : ContMDiff IB' IB n f) :
    ContMDiffVectorBundle n F ((f : B' → B) *ᵖ V) IB' where
  contMDiffOn_coordChangeL := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    refine ((contMDiffOn_coordChangeL e e').comp hf.contMDiffOn fun b hb ↦ hb).congr ?_
    rintro b (hb : f b ∈ e.baseSet ∩ e'.baseSet)
    ext v
    change ((e.pullback f).coordChangeL 𝕜 (e'.pullback f) b) v =
      (e.coordChangeL 𝕜 e' (f b)) v
    rw [e.coordChangeL_apply e' hb, (e.pullback f).coordChangeL_apply' _]
    exacts [rfl, hb]

end PullbackRegularity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y : M', TopologicalSpace (V y)] [∀ y : M', Nonempty (V y)] [FiberBundle F V]
  {K : Type*} [FunLike K M M'] [ContinuousMapClass K M M']
  {n : ℕ∞ω} {f : K} {s : Set M} {x : M}

/-- A section of a pullback bundle is `C^n` within a set iff its lift into the original bundle is.
-/
lemma contMDiffWithinAt_section_pullback_iff
    {σ : Π y : M, ((f : M → M') *ᵖ V) y} (hf : ContMDiffWithinAt I I' n f s x) :
    ContMDiffWithinAt I (I.prod 𝓘(𝕜, F)) n
      (fun y ↦ TotalSpace.mk' F y (σ y)) s x ↔
    ContMDiffWithinAt I (I'.prod 𝓘(𝕜, F)) n
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) s x := by
  rw [Bundle.contMDiffWithinAt_section_iff, Bundle.contMDiffWithinAt_totalSpace_iff]
  exact ⟨fun h ↦ ⟨hf, h⟩, fun h ↦ h.2⟩

/-- A section of a pullback bundle is `C^n` at a point iff its lift into the original bundle is. -/
lemma contMDiffAt_section_pullback_iff
    {σ : Π y : M, ((f : M → M') *ᵖ V) y} (hf : ContMDiffAt I I' n f x) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F y (σ y)) x ↔
      ContMDiffAt I (I'.prod 𝓘(𝕜, F)) n
        (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) x := by
  rw [Bundle.contMDiffAt_section_iff, Bundle.contMDiffAt_totalSpace_iff]
  exact ⟨fun h ↦ ⟨hf, h⟩, fun h ↦ h.2⟩

/-- A section of a pullback bundle is differentiable within a set iff its lift into the original
bundle is, boundary points included. -/
lemma mdifferentiableWithinAt_section_pullback_iff
    {σ : Π y : M, ((f : M → M') *ᵖ V) y} (hf : MDifferentiableWithinAt I I' f s x) :
    MDifferentiableWithinAt I (I.prod 𝓘(𝕜, F))
      (fun y ↦ TotalSpace.mk' F y (σ y)) s x ↔
    MDifferentiableWithinAt I (I'.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) s x := by
  rw [mdifferentiableWithinAt_section, mdifferentiableWithinAt_totalSpace]
  exact ⟨fun h ↦ ⟨hf, h⟩, fun h ↦ h.2⟩

/-- A section of a pullback bundle is differentiable at a point iff its lift is. -/
lemma mdifferentiableAt_section_pullback_iff
    {σ : Π y : M, ((f : M → M') *ᵖ V) y} (hf : MDifferentiableAt I I' f x) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x ↔
      MDifferentiableAt I (I'.prod 𝓘(𝕜, F))
        (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) x := by
  rw [mdifferentiableAt_section, mdifferentiableAt_totalSpace]
  exact ⟨fun h ↦ ⟨hf, h⟩, fun h ↦ h.2⟩

/-- Composition with the base map gives a `C^n` section of the pullback bundle. -/
lemma ContMDiffAt.pullback_section {σ : Π y : M', V y}
    (hσ : ContMDiffAt I' (I'.prod 𝓘(𝕜, F)) n
      (fun y ↦ TotalSpace.mk' F y (σ y)) (f x)) (hf : ContMDiffAt I I' n f x) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n
      (fun y ↦ (⟨y, σ (f y)⟩ : TotalSpace F ((f : M → M') *ᵖ V))) x :=
  (contMDiffAt_section_pullback_iff hf).mpr (hσ.comp x hf)

/-- Composition with the base map gives a differentiable section of its pullback bundle. -/
lemma MDifferentiableAt.pullback_section {σ : Π y : M', V y}
    (hσ : MDifferentiableAt I' (I'.prod 𝓘(𝕜, F))
      (fun y ↦ TotalSpace.mk' F y (σ y)) (f x)) (hf : MDifferentiableAt I I' f x) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨y, σ (f y)⟩ : TotalSpace F ((f : M → M') *ᵖ V))) x :=
  (mdifferentiableAt_section_pullback_iff hf).mpr (hσ.comp x hf)

namespace ContMDiffSection

/-- A `C^n` section composed with a `C^p` base map, `n ≤ p`, as a `C^n` section of the pullback
bundle. -/
@[expose] noncomputable def pullback {p : ℕ∞ω} (hnp : n ≤ p)
    (f : C^p⟮I, M; I', M'⟯) (σ : Cₛ^n⟮I'; F, V⟯) :
    Cₛ^n⟮I; F, (f : M → M') *ᵖ V⟯ where
  toFun x := σ (f x)
  contMDiff_toFun x := (σ.contMDiff (f x)).pullback_section ((f.contMDiff x).of_le hnp)

@[simp] lemma pullback_apply {p : ℕ∞ω} (hnp : n ≤ p) (f : C^p⟮I, M; I', M'⟯)
    (σ : Cₛ^n⟮I'; F, V⟯) (x : M) : pullback hnp f σ x = σ (f x) := rfl

end ContMDiffSection

/-- The chain rule in preferred bundle coordinates: the derivative of the fibre coordinate of a
pulled-back section is that of the section composed with the tangent map of the base map. -/
lemma mvfderiv_pullback_section_trivializationAt {σ : Π y : M', V y}
    (hσ : MDifferentiableAt I' (I'.prod 𝓘(𝕜, F))
      (fun y ↦ TotalSpace.mk' F y (σ y)) (f x)) (hf : MDifferentiableAt I I' f x) :
    mvfderiv I (fun y ↦ (trivializationAt F ((f : M → M') *ᵖ V) x
      ⟨y, σ (f y)⟩).2) x =
    (mvfderiv I' (fun y ↦ (trivializationAt F V (f x) ⟨y, σ y⟩).2) (f x)).comp
      (mfderiv I I' f x) :=
  mvfderiv_comp x ((mdifferentiableAt_section I' σ).mp hσ) hf
