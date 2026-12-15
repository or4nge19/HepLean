/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# Lowering the regularity of maps

## i. Overview

A bundled map of class `C^n` may be read at any lower order, without changing its values.

## ii. Key results

* `ofLe`
* `coe_ofLe`
* `ofLe_apply`
* `ofLe_self`

## iii. Table of contents

- A. Lowering the regularity of maps

## iv. References

* `Mathlib.Geometry.Manifold.ContMDiffMap`
-/

/-!
## A. Lowering the regularity of maps
-/

@[expose] public section

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {m n : ℕ∞ω}

namespace ContMDiffMap

/-- A `C^n` map read as a `C^m` map, for `m ≤ n`. -/
def ofLe (h : m ≤ n) (f : C^n⟮I, M; I', M'⟯) : C^m⟮I, M; I', M'⟯ :=
  ⟨f, f.contMDiff.of_le h⟩

/-- Lowering the regularity preserves the underlying function. -/
@[simp] lemma coe_ofLe (h : m ≤ n) (f : C^n⟮I, M; I', M'⟯) : ⇑(ofLe h f) = ⇑f := rfl

/-- Lowering the regularity preserves every value. -/
@[simp] lemma ofLe_apply (h : m ≤ n) (f : C^n⟮I, M; I', M'⟯) (x : M) : ofLe h f x = f x := rfl

/-- Lowering a map to its own regularity is the identity. -/
@[simp] lemma ofLe_self (h : n ≤ n) (f : C^n⟮I, M; I', M'⟯) : ofLe h f = f :=
  ContMDiffMap.ext fun _ ↦ rfl

end ContMDiffMap
