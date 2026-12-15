/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Completeness and the Riesz map

A real or complex inner product space is complete exactly when its Riesz map
`InnerProductSpace.toDualMap` is surjective, that is when every continuous linear functional is
represented by the inner product.

## i. Overview

For a Hilbert space the map is surjective by Mathlib's
`InnerProductSpace.toDual`; that surjectivity forces completeness is proved here.

## ii. Key results

* `InnerProductSpace.surjective_toDualMap_iff_completeSpace`: the Riesz map is surjective iff the
  space is complete.
* `Submodule.surjective_toDualMap_iff_isClosed`: in a Hilbert space, the Riesz map of a subspace
  is surjective iff the subspace is closed.

## iii. Table of contents

- A. Completeness and the Riesz map

## iv. References

* `Mathlib.Analysis.InnerProductSpace.Dual`
-/

/-!
## A. Completeness and the Riesz map
-/

public section

open InnerProductSpace

/-- A real or complex inner product represents every continuous functional precisely when the
space is complete. Surjectivity identifies the space isometrically with its complete dual. -/
lemma InnerProductSpace.surjective_toDualMap_iff_completeSpace (𝕜 E : Type*)
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    Function.Surjective (toDualMap 𝕜 E) ↔ CompleteSpace E := by
  constructor
  · intro h
    exact (LinearIsometryEquiv.ofSurjective (toDualMap 𝕜 E) h).toIsometryEquiv.completeSpace_iff.2
      inferInstance
  · intro h
    exact (toDual 𝕜 E).surjective

/-- In a Hilbert space, precisely the closed subspaces represent every continuous functional
by their inherited inner product. -/
lemma Submodule.surjective_toDualMap_iff_isClosed (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (V : Submodule 𝕜 H) :
    Function.Surjective (toDualMap 𝕜 V) ↔ IsClosed (V : Set H) := by
  exact (surjective_toDualMap_iff_completeSpace 𝕜 V).trans
    ((completeSpace_coe_iff_isComplete (s := (V : Set H))).trans
      ⟨IsComplete.isClosed, IsClosed.isComplete⟩)
