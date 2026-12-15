/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Trivialization

/-!
# Local connection forms

The local connection form of a connection `∇` on `V` in a trivialization `e` is the difference
between `∇` and the flat covariant derivative of `e` on its base set, a one-form with values in
the endomorphisms of `V`.

## i. Overview

On a section differentiable at a point of the base set it is `∇σ`
minus the derivative of the coordinates of `σ` in `e`, so `∇` is that derivative plus the form.

* `CovariantDerivative.localConnectionForm`: the local connection form in a trivialization.

**Implementation notes**

The complete scalar field and the finite-dimensional model fibre are the hypotheses of
`IsCovariantDerivativeOn.difference`; the base may be infinite-dimensional.

## ii. Key results

* `CovariantDerivative.localConnectionForm_apply`: the form on a differentiable section.
* `CovariantDerivative.eq_flatCovariantDerivative_add_localConnectionForm`: `∇` is the flat
  derivative of `e` plus the local connection form.

## iii. Table of contents

- A. Local connection forms

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Trivialization`
-/

/-!
## A. Local connection forms
-/

public noncomputable section

open Bundle Function Set
open scoped Manifold Topology

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I]
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)}

variable (I) in
/-- The *local connection form* of `∇` in a trivialization `e`: the difference between `∇` and
the flat covariant derivative of `e` on its base set, as a one-form valued in the endomorphisms
of `V`. It is `0` off `e.baseSet`. -/
@[expose]
def localConnectionForm (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (hcov : IsCovariantDerivativeOn F cov e.baseSet) (x : M) :
    V x →L[𝕜] TangentSpace I x →L[𝕜] V x :=
  hcov.difference (e.isCovariantDerivativeOn_flatCovariantDerivative (I := I)) x

/-- On a section differentiable at `x ∈ e.baseSet`, the local connection form is `∇σ` minus the
flat derivative of `e`. -/
@[simp]
lemma localConnectionForm_apply (e : Trivialization F (π F V)) [e.IsLinear 𝕜]
    [MemTrivializationAtlas e] (hcov : IsCovariantDerivativeOn F cov e.baseSet)
    {x : M} (hx : x ∈ e.baseSet := by trivial) {σ : Π x, V x} (hσ : MDiffAt (T% σ) x) :
    localConnectionForm I e hcov x (σ x) = cov σ x - e.flatCovariantDerivative I σ x :=
  IsCovariantDerivativeOn.difference_apply _ _ hx hσ

/-- On `e.baseSet`, a connection is the flat derivative of `e` plus the local connection
form. -/
lemma eq_flatCovariantDerivative_add_localConnectionForm
    (e : Trivialization F (π F V)) [e.IsLinear 𝕜] [MemTrivializationAtlas e]
    (hcov : IsCovariantDerivativeOn F cov e.baseSet)
    {x : M} (hx : x ∈ e.baseSet) {σ : Π x, V x} (hσ : MDiffAt (T% σ) x) :
    cov σ x = e.flatCovariantDerivative I σ x + localConnectionForm I e hcov x (σ x) := by
  rw [localConnectionForm_apply e hcov hx hσ]
  abel

/-- The local connection form vanishes on the value of a section differentiable at
`x ∈ e.baseSet` exactly when `∇` agrees there with the flat derivative of `e`. -/
lemma localConnectionForm_apply_eq_zero_iff (e : Trivialization F (π F V)) [e.IsLinear 𝕜]
    [MemTrivializationAtlas e] (hcov : IsCovariantDerivativeOn F cov e.baseSet)
    {x : M} (hx : x ∈ e.baseSet := by trivial) {σ : Π x, V x} (hσ : MDiffAt (T% σ) x) :
    localConnectionForm I e hcov x (σ x) = 0 ↔ cov σ x = e.flatCovariantDerivative I σ x := by
  rw [localConnectionForm_apply e hcov hx hσ, sub_eq_zero]

/-- The local connection form of the flat covariant derivative of `e`, in `e`, vanishes on
`e.baseSet`. -/
lemma localConnectionForm_flatCovariantDerivative (e : Trivialization F (π F V)) [e.IsLinear 𝕜]
    [MemTrivializationAtlas e] {x : M} (hx : x ∈ e.baseSet := by trivial)
    {σ : Π x, V x} (hσ : MDiffAt (T% σ) x) :
    localConnectionForm I e (e.isCovariantDerivativeOn_flatCovariantDerivative (I := I))
      x (σ x) = 0 := by
  rw [localConnectionForm_apply e _ hx hσ, sub_self]

end CovariantDerivative
