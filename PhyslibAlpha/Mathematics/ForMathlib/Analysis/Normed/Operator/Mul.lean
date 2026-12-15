/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Bilinear forms on the scalar line

## i. Overview

A continuous bilinear form `B` on a normed field `𝕜`, over itself, is the multiple `B 1 1` of
the multiplication (`ContinuousLinearMap.apply_apply_eq_mul_mul_apply_one_one`), and it is
invertible as a map `𝕜 →L[𝕜] (𝕜 →L[𝕜] 𝕜)` only if `B 1 1 ≠ 0`
(`ContinuousLinearMap.IsInvertible.apply_one_one_ne_zero`).

## ii. Key results

* `apply_apply_eq_mul_mul_apply_one_one`
* `IsInvertible.apply_one_one_ne_zero`

## iii. Table of contents

- A. Bilinear forms on the scalar line

## iv. References

* `Mathlib.Analysis.Normed.Operator.Mul`
* `Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible`
-/

/-!
## A. Bilinear forms on the scalar line
-/

public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- A bilinear form on the scalar line is determined by its value at `(1, 1)`. -/
lemma apply_apply_eq_mul_mul_apply_one_one (B : 𝕜 →L[𝕜] 𝕜 →L[𝕜] 𝕜) (a b : 𝕜) :
    B a b = a * b * B 1 1 := by
  calc B a b = B (a • (1 : 𝕜)) (b • (1 : 𝕜)) := by simp
       _ = _ := by rw [B.map_smul, smul_apply, (B 1).map_smul]; simp [mul_assoc]

/-- An invertible bilinear form on the scalar line is nonzero at `(1, 1)`. -/
lemma IsInvertible.apply_one_one_ne_zero {G : 𝕜 →L[𝕜] 𝕜 →L[𝕜] 𝕜} (hi : G.IsInvertible) :
    G 1 1 ≠ 0 := by
  intro hz
  have h : G 1 = G 0 := by
    apply ContinuousLinearMap.ext
    intro b
    simp [apply_apply_eq_mul_mul_apply_one_one G 1 b, hz]
  exact one_ne_zero (hi.injective h)

end ContinuousLinearMap
