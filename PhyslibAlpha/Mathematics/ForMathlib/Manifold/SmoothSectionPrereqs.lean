/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Topology.VectorBundle.Constructions
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.ContMDiffSection

/-!
# Sections of a trivial bundle

A `C^n` map `f : M → F` into a normed space is a `C^n` section of the trivial bundle `M × F`, and
conversely.

## i. Overview

Precomposition with a `C^n` map of the base and postcomposition with a continuous
linear map of the fibres act on these sections, linearly.

* `trivialContMDiffSection`: a `C^n` map as a `C^n` section of the trivial bundle.
* `trivialContMDiffSectionPrecomp`, `trivialContMDiffSectionPrecompLinearMap`: precomposition
  with a `C^n` map of the base, as a map and as a linear map.
* `trivialContMDiffSectionPostcomp`, `trivialContMDiffSectionPostcompLinearMap`: postcomposition
  with a continuous linear map of the fibres, as a map and as a linear map.

## ii. Key results

* `ContMDiffSection.contMDiff_trivial`: a `C^n` section of a trivial bundle is a `C^n` map.

## iii. Table of contents

- A. Sections of a trivial bundle

## iv. References

* `Mathlib.Geometry.Manifold.ContMDiff.Constructions`
* `Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection`
* `Mathlib.Topology.VectorBundle.Constructions`
-/

/-!
## A. Sections of a trivial bundle
-/

@[expose] public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

/-- A `C^n` map `f : M → F`, as a `C^n` section of the trivial bundle `M × F`. -/
noncomputable def trivialContMDiffSection
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} (f : M → F) (hf : ContMDiff I 𝓘(𝕜, F) n f) :
    ContMDiffSection I F n (Bundle.Trivial M F) := by
  exact ⟨f, by
    intro x
    rw [(trivializationAt F (Bundle.Trivial M F) x).contMDiffAt_section_iff
      (IB := I) (n := n) (s := fun y ↦ (f y : Bundle.Trivial M F y))
      (x₀ := x) (mem_baseSet_trivializationAt F (Bundle.Trivial M F) x)]
    simpa using hf x⟩

@[simp] lemma trivialContMDiffSection_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} (f : M → F) (hf : ContMDiff I 𝓘(𝕜, F) n f) (x : M) :
    trivialContMDiffSection f hf x = f x :=
  rfl

/-- The underlying map of a `C^n` section of the trivial bundle `M × F` is `C^n`. -/
lemma ContMDiffSection.contMDiff_trivial
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω}
    (σ : ContMDiffSection I F n (Bundle.Trivial M F)) :
    ContMDiff I 𝓘(𝕜, F) n (fun x => (σ x : F)) := by
  intro x
  simpa using ((trivializationAt F (Bundle.Trivial M F) x).contMDiffAt_section_iff
    (IB := I) (n := n) (s := fun y ↦ (σ y : Bundle.Trivial M F y))
    (x₀ := x) (mem_baseSet_trivializationAt F (Bundle.Trivial M F) x)).mp (σ.contMDiff x)

/--
The precomposition of a `C^n` section of a trivial bundle with a `C^n` map of the base.
-/
noncomputable def trivialContMDiffSectionPrecomp
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} (f : M → M') (hf : ContMDiff I I' n f)
    (σ : ContMDiffSection I' F n (Bundle.Trivial M' F)) :
    ContMDiffSection I F n (Bundle.Trivial M F) :=
  trivialContMDiffSection
    (fun x : M => σ (f x))
    ((ContMDiffSection.contMDiff_trivial
      (𝕜 := 𝕜) (E := E') (H := H') (I := I') (M := M') (F := F) σ).comp hf)

@[simp] lemma trivialContMDiffSectionPrecomp_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} (f : M → M') (hf : ContMDiff I I' n f)
    (σ : ContMDiffSection I' F n (Bundle.Trivial M' F)) (x : M) :
    trivialContMDiffSectionPrecomp
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        (E' := E') (H' := H') (I' := I') (M' := M') f hf σ x =
      σ (f x) :=
  rfl

/--
Precomposition with a `C^n` map of the base, as a linear map on `C^n` sections of trivial bundles.
-/
noncomputable def trivialContMDiffSectionPrecompLinearMap
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} (f : M → M') (hf : ContMDiff I I' n f) :
    ContMDiffSection I' F n (Bundle.Trivial M' F) →ₗ[𝕜]
      ContMDiffSection I F n (Bundle.Trivial M F) where
  toFun := trivialContMDiffSectionPrecomp
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    (E' := E') (H' := H') (I' := I') (M' := M') f hf
  map_add' := by
    intro σ τ
    ext x
    simp [trivialContMDiffSectionPrecomp]
  map_smul' := by
    intro c σ
    ext x
    simp [trivialContMDiffSectionPrecomp]

@[simp] lemma trivialContMDiffSectionPrecompLinearMap_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} (f : M → M') (hf : ContMDiff I I' n f)
    (σ : ContMDiffSection I' F n (Bundle.Trivial M' F)) (x : M) :
    trivialContMDiffSectionPrecompLinearMap
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        (E' := E') (H' := H') (I' := I') (M' := M') f hf σ x =
      σ (f x) :=
  rfl

/--
The postcomposition of a `C^n` section of a trivial bundle with a continuous linear map of the
fibres.
-/
noncomputable def trivialContMDiffSectionPostcomp
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {n : ℕ∞ω} (L : F →L[𝕜] G)
    (σ : ContMDiffSection I F n (Bundle.Trivial M F)) :
    ContMDiffSection I G n (Bundle.Trivial M G) :=
  trivialContMDiffSection
    (fun x : M => L (σ x))
    (L.contMDiff.comp
      (ContMDiffSection.contMDiff_trivial
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) (F := F) σ))

@[simp] lemma trivialContMDiffSectionPostcomp_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {n : ℕ∞ω} (L : F →L[𝕜] G)
    (σ : ContMDiffSection I F n (Bundle.Trivial M F)) (x : M) :
    trivialContMDiffSectionPostcomp
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) (L := L) σ x =
      L (σ x) :=
  rfl

/--
Postcomposition with a continuous linear map of the fibres, as a linear map on `C^n` sections of
trivial bundles.
-/
noncomputable def trivialContMDiffSectionPostcompLinearMap
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {n : ℕ∞ω} (L : F →L[𝕜] G) :
    ContMDiffSection I F n (Bundle.Trivial M F) →ₗ[𝕜]
      ContMDiffSection I G n (Bundle.Trivial M G) where
  toFun := trivialContMDiffSectionPostcomp
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) L
  map_add' := by
    intro σ τ
    ext x
    simp [trivialContMDiffSectionPostcomp]
  map_smul' := by
    intro c σ
    ext x
    simp [trivialContMDiffSectionPostcomp]

@[simp] lemma trivialContMDiffSectionPostcompLinearMap_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {n : ℕ∞ω} (L : F →L[𝕜] G)
    (σ : ContMDiffSection I F n (Bundle.Trivial M F)) (x : M) :
    trivialContMDiffSectionPostcompLinearMap
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) (L := L) σ x =
      L (σ x) :=
  rfl
