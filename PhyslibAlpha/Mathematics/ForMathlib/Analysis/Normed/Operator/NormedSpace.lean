/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# The range of post-composition with an isometric embedding

## i. Overview

`LinearIsometry.range_postcomp` identifies the range of `LinearIsometry.postcomp e` with the
operators valued in the range of `e`, and `LinearIsometry.isClosed_range_postcomp` makes it closed
when that range is.

## ii. Key results

* `LinearIsometry.range_postcomp`
* `LinearIsometry.isClosed_range_postcomp`

## iii. Table of contents

- A. The range of post-composition with an isometric embedding

## iv. References

* `Mathlib.Analysis.Normed.Operator.NormedSpace`
-/

/-!
## A. The range of post-composition with an isometric embedding
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- The range of post-composition is the set of operators taking values in the range. -/
lemma LinearIsometry.range_postcomp (e : Y →ₗᵢ[𝕜] Z) :
    Set.range (e.postcomp : (X →L[𝕜] Y) →ₗᵢ[𝕜] (X →L[𝕜] Z)) =
      {T : X →L[𝕜] Z | ∀ x, T x ∈ LinearMap.range e.toLinearMap} := by
  ext T
  refine ⟨?_, fun hT ↦ ⟨e.equivRange.symm.toLinearIsometry.toContinuousLinearMap.comp
    (T.codRestrict _ hT), ?_⟩⟩
  · rintro ⟨T, rfl⟩ x
    exact ⟨T x, rfl⟩
  · ext x
    exact congrArg Subtype.val (e.equivRange.apply_symm_apply ⟨T x, hT x⟩)

/-- Post-composition with an isometric embedding of closed range has closed range. -/
lemma LinearIsometry.isClosed_range_postcomp (e : Y →ₗᵢ[𝕜] Z)
    (he : IsClosed (Set.range e)) :
    IsClosed (Set.range (e.postcomp : (X →L[𝕜] Y) →ₗᵢ[𝕜] (X →L[𝕜] Z))) := by
  rw [e.range_postcomp, Set.ofPred_forall]
  exact isClosed_iInter fun x ↦ he.preimage (ContinuousLinearMap.apply 𝕜 Z x).continuous
