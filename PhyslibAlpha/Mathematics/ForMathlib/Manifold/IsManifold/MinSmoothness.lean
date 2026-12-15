/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Manifold regularity at the minimum smoothness order

## i. Overview

These instances record facts about smoothness exponents for instance search: the numeral `1`
against the cast `((1 : ℕ) : ℕ∞ω)`, sums of exponents at most `∞`, `∞` and `ω` being nonzero,
and `minSmoothness 𝕜 n`, which is `n` over `ℝ` or `ℂ`.

## ii. Key results

Instance search handles nonzero smoothness exponents and addition below smooth order.

## iii. Table of contents

- A. Manifold regularity at the minimum smoothness order

## iv. References

* `Mathlib.Analysis.Calculus.FDeriv.Symmetric`
* `Mathlib.Analysis.LocallyConvex.WithSeminorms`
* `Mathlib.Geometry.Manifold.IsManifold.Basic`
-/

/-!
## A. Manifold regularity at the minimum smoothness order
-/

public section
open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

instance [h : IsManifold I 1 M] : IsManifold I ((1 : ℕ) : ℕ∞ω) M := h

/-- Exponents at most `∞` are closed under addition, so `C^∞` objects are `C^(a + b)` objects. -/
instance {a b : ℕ∞ω} [ha : ENat.LEInfty a] [hb : ENat.LEInfty b] : ENat.LEInfty (a + b) :=
  ⟨by
    obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.1 (ha.out.trans_lt (WithTop.coe_lt_top _)).ne
    obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.1 (hb.out.trans_lt (WithTop.coe_lt_top _)).ne
    exact_mod_cast le_top⟩

/-- `∞` is a nonzero smoothness exponent. -/
instance WithTop.instNeZeroInfty : NeZero (∞ : ℕ∞ω) := ⟨by simp⟩

/-- `ω` is a nonzero smoothness exponent. -/
instance WithTop.instNeZeroOmega : NeZero (ω : ℕ∞ω) := ⟨by simp⟩

/-- Over `ℝ` or `ℂ`, `minSmoothness 𝕜 n` is `n`, so a `C^n` manifold is a `C^{minSmoothness 𝕜 n}`
one. -/
instance (priority := 100) IsManifold.minSmoothness_of_isRCLikeNormedField
    [IsRCLikeNormedField 𝕜] {n : ℕ∞ω} [IsManifold I n M] : IsManifold I (minSmoothness 𝕜 n) M :=
  .of_le _root_.minSmoothness_of_isRCLikeNormedField.le

/-- One `C^{minSmoothness 𝕜 ∞}` hypothesis feeds every order below `∞`. -/
instance (priority := 100) IsManifold.minSmoothness_of_minSmoothness_infty {a : ℕ∞ω}
    [ENat.LEInfty a] [IsManifold I (minSmoothness 𝕜 ∞) M] : IsManifold I (minSmoothness 𝕜 a) M :=
  .of_le (minSmoothness_monotone ENat.LEInfty.out)
