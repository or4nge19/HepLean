/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Regularity instances for vector bundles

A `C⁴` vector bundle is `C³`, and a `C³` vector bundle is `C²`.

## i. Overview

These instances continue the
instance lowering a `C²` vector bundle to `C¹`, as `instIsManifoldThreeOfFour` does for manifolds,
so that a statement about a `C²` or a `C³` bundle applies to a more regular bundle with no further
hypothesis. The order-one instance identifies the natural number cast with the numeral.

## ii. Key results

Instance search lowers the differentiability of a bundle from order four to three, three to two and
two to one.

## iii. Table of contents

- A. Regularity instances for vector bundles

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.Basic`
-/

/-!
## A. Regularity instances for vector bundles
-/

public section

open scoped ContDiff

/-- A bundle of class `C¹` also has order one expressed as a natural number cast. -/
instance {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
    {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    [VectorBundle 𝕜 F E] [h : ContMDiffVectorBundle 1 F E IB] :
    ContMDiffVectorBundle ((1 : ℕ) : ℕ∞ω) F E IB :=
  h

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- A `C³` vector bundle is `C²`. -/
instance instContMDiffVectorBundleTwoOfThree [ContMDiffVectorBundle 3 F E IB] :
    ContMDiffVectorBundle 2 F E IB :=
  ContMDiffVectorBundle.of_le (n := 3) (by norm_cast)

/-- A `C⁴` vector bundle is `C³`. -/
instance instContMDiffVectorBundleThreeOfFour [ContMDiffVectorBundle 4 F E IB] :
    ContMDiffVectorBundle 3 F E IB :=
  ContMDiffVectorBundle.of_le (n := 4) (by norm_cast)
