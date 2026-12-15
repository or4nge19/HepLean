/-
Copyright (c) 2025 Patrick Massot. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Michael Rothgang, Heather Macbeth, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# The difference of two covariant derivatives is tensorial

At every point of `s`, the difference of two covariant derivatives on `s` is tensorial in the
section (`IsCovariantDerivativeOn.tensorialAt_sub`), over any nontrivially normed field and for
any model fibre, so it can feed any tensoriality criterion.

## i. Overview

**Implementation notes**

This is the fact behind `IsCovariantDerivativeOn.difference`, which assumes
`[CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]` only to turn it into a one-form.

## ii. Key results

* `IsCovariantDerivativeOn.tensorialAt_sub`

## iii. Table of contents

- A. The difference of two covariant derivatives is tensorial

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic`
-/

/-!
## A. The difference of two covariant derivatives is tensorial
-/

public section

open Bundle
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V]

/-- The difference of two covariant derivatives on `s` is tensorial at every point of `s`. -/
lemma IsCovariantDerivativeOn.tensorialAt_sub
    {cov cov' : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)} {s : Set M}
    (hcov : IsCovariantDerivativeOn F cov s) (hcov' : IsCovariantDerivativeOn F cov' s)
    {x : M} (hx : x ∈ s) : TensorialAt I F (fun σ => cov σ x - cov' σ x) x where
  smul hf hσ := by
    rw [hcov.leibniz hσ hf hx, hcov'.leibniz hσ hf hx, smul_sub]
    abel
  add hσ hσ' := by
    rw [hcov.add hσ hσ' hx, hcov'.add hσ hσ' hx]
    abel
