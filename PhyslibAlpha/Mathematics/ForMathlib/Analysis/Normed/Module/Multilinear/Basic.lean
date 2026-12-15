/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Isometric post-composition of continuous multilinear maps

Post-composition with a linear isometry is a linear isometry of spaces of continuous multilinear
maps, and post-composition with the inclusion of a submodule undoes corestriction.

## i. Overview

* `LinearIsometry.compContinuousMultilinearMapₗᵢ`: post-composition with a linear isometry, as a
  linear isometry of continuous multilinear maps.
* `Submodule.subtypeL_compContinuousMultilinearMap_codRestrict`: the inclusion undoes
  corestriction.

## ii. Key results

* `LinearIsometry.compContinuousMultilinearMapₗᵢ`
* `Submodule.subtypeL_compContinuousMultilinearMap_codRestrict`

## iii. Table of contents

- A. Isometric post-composition of continuous multilinear maps

## iv. References

* `Mathlib.Analysis.Normed.Module.Multilinear.Basic`
-/

/-!
## A. Isometric post-composition of continuous multilinear maps
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {ι : Type*} {M : ι → Type*} [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace 𝕜 (M i)]

/-- Post-composing a continuous multilinear map with a linear isometry is a linear isometry. -/
@[simps]
def LinearIsometry.compContinuousMultilinearMapₗᵢ [Fintype ι] (g : F →ₗᵢ[𝕜] G) :
    ContinuousMultilinearMap 𝕜 M F →ₗᵢ[𝕜] ContinuousMultilinearMap 𝕜 M G where
  toFun := g.toContinuousLinearMap.compContinuousMultilinearMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  norm_map' := g.norm_compContinuousMultilinearMap

/-- Post-composition with the inclusion of a submodule undoes corestriction. -/
@[simp]
lemma Submodule.subtypeL_compContinuousMultilinearMap_codRestrict (S : Submodule 𝕜 F)
    (q : ContinuousMultilinearMap 𝕜 M F) (h : ∀ v, q v ∈ S) :
    S.subtypeL.compContinuousMultilinearMap (q.codRestrict S h) = q := by
  ext; rfl
