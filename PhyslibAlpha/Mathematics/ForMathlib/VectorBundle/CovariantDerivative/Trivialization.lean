/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# The flat covariant derivative of a bundle trivialization

The flat covariant derivative of a trivialization `e` differentiates the coordinates of a section
in `e` and transports the result back into the fibre.

## i. Overview

For a `C¹` bundle it is a covariant
derivative on the base set of `e`; the flat derivative of the trivialization at `x` is a
covariant derivative at `x` with no smoothness of the bundle. No finite-dimensionality or
completeness hypothesis is used.

* `Bundle.Trivialization.flatCovariantDerivative`: the flat covariant derivative of a
  trivialization.

## ii. Key results

* `Bundle.Trivialization.isCovariantDerivativeOn_flatCovariantDerivative`: it is a covariant
  derivative on the base set.
* `Bundle.Trivialization.isCovariantDerivativeOn_flatCovariantDerivative_trivializationAt`: the
  flat derivative of the trivialization at `x` is a covariant derivative at `x`.

## iii. Table of contents

- A. The flat covariant derivative of a bundle trivialization

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic`
-/

/-!
## A. The flat covariant derivative of a bundle trivialization
-/

public noncomputable section

open Bundle Function Set NormedSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V]

namespace Bundle.Trivialization

variable [VectorBundle 𝕜 F V]

variable (I) in
/-- The *flat covariant derivative* of a trivialization `e`: differentiate the coordinates of a
section in `e`, then transport the result back into the fibre. -/
@[expose]
def flatCovariantDerivative (e : Trivialization F (π F V)) [e.IsLinear 𝕜]
    (σ : Π x : M, V x) (x : M) : TangentSpace I x →L[𝕜] V x :=
  e.symmL 𝕜 x ∘L mvfderiv I (fun y ↦ e.continuousLinearMapAt 𝕜 y (σ y)) x

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- The coordinates of a section in the trivialization at `x` are differentiable at `x` when the
section is, with no smoothness of the bundle. -/
lemma mdifferentiableAt_continuousLinearMapAt_trivializationAt {σ : Π x : M, V x} {x : M}
    (hσ : MDiffAt (T% σ) x) :
    MDiffAt (fun y ↦ (trivializationAt F V x).continuousLinearMapAt 𝕜 y (σ y)) x :=
  ((mdifferentiableAt_section I σ).1 hσ).congr_of_eventuallyEq (by
    filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt F V x)] with y hy
    exact (trivializationAt F V x).continuousLinearMapAt_apply_of_mem 𝕜 hy (σ y))

/-- The flat derivative of `e` is a covariant derivative on any `s ⊆ e.baseSet` on which the
coordinates in `e` of a section differentiable at a point are differentiable there. -/
lemma isCovariantDerivativeOn_flatCovariantDerivative_of (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] {s : Set M} (hs : s ⊆ e.baseSet)
    (he : ∀ {σ : Π x : M, V x} {x : M}, x ∈ s → MDiffAt (T% σ) x →
      MDiffAt (fun y ↦ e.continuousLinearMapAt 𝕜 y (σ y)) x) :
    IsCovariantDerivativeOn F (e.flatCovariantDerivative I) s where
  add {σ σ' x} hσ hσ' hx := by
    have key : (fun y ↦ e.continuousLinearMapAt 𝕜 y ((σ + σ') y))
        = (fun y ↦ e.continuousLinearMapAt 𝕜 y (σ y))
          + fun y ↦ e.continuousLinearMapAt 𝕜 y (σ' y) := by
      funext y; simp [map_add]
    simp only [flatCovariantDerivative, key, mvfderiv_add (he hx hσ) (he hx hσ')]
    ext v
    simp
  leibniz {σ g x} hσ hg hx := by
    have key : (fun y ↦ e.continuousLinearMapAt 𝕜 y ((g • σ) y))
        = g • fun y ↦ e.continuousLinearMapAt 𝕜 y (σ y) := by
      funext y; simp [map_smul]
    simp only [flatCovariantDerivative, key, mvfderiv_smul hg (he hx hσ)]
    ext v
    simp [map_smul, e.symmL_continuousLinearMapAt (hs hx),
      -Bundle.Trivialization.symmL_apply, -Bundle.Trivialization.continuousLinearMapAt_apply]

/-- The flat derivative of the trivialization at `x` is a covariant derivative at `x`, with no
smoothness of the bundle. -/
lemma isCovariantDerivativeOn_flatCovariantDerivative_trivializationAt (x : M) :
    IsCovariantDerivativeOn F ((trivializationAt F V x).flatCovariantDerivative I) {x} :=
  isCovariantDerivativeOn_flatCovariantDerivative_of _
    (singleton_subset_iff.2 (FiberBundle.mem_baseSet_trivializationAt F V x)) fun hx hσ => by
      obtain rfl := hx
      exact mdifferentiableAt_continuousLinearMapAt_trivializationAt hσ

section MDifferentiable

variable (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
  [ContMDiffVectorBundle 1 F V I]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- On the base set of `e`, the coordinates in `e` of a differentiable section are
differentiable. -/
lemma mdifferentiableAt_continuousLinearMapAt_section {σ : Π x : M, V x} {x : M}
    (hx : x ∈ e.baseSet) (hσ : MDiffAt (T% σ) x) :
    MDiffAt (fun y ↦ e.continuousLinearMapAt 𝕜 y (σ y)) x := by
  refine ((mdifferentiableAt_section_iff (E := V) I e σ hx).1 hσ).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact e.continuousLinearMapAt_apply_of_mem 𝕜 hy (σ y)

/-- The flat covariant derivative of a trivialization `e` is a covariant derivative on
`e.baseSet`. -/
lemma isCovariantDerivativeOn_flatCovariantDerivative :
    IsCovariantDerivativeOn F (e.flatCovariantDerivative I) e.baseSet :=
  e.isCovariantDerivativeOn_flatCovariantDerivative_of subset_rfl fun hx hσ =>
    e.mdifferentiableAt_continuousLinearMapAt_section hx hσ

end MDifferentiable

end Bundle.Trivialization
