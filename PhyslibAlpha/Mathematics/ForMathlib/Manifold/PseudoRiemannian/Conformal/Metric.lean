/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Rescale
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Flat
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Variable rescalings of a bundle metric

`PseudoRiemannian.rescaleBy` multiplies each fibre metric by a nonzero real number.

## i. Overview

The scale and the metric need only have the desired order of differentiability.
`PseudoRiemannian.IsConformal` is the equivalence relation given by positive scales.

## ii. Key results

* `rescaleBy`
* `IsConformal.symm`
* `IsConformal.trans`
* `isConformal_rescaleBy`

## iii. Table of contents

- A. Variable rescalings of a bundle metric

## iv. References

* `Mathlib.Geometry.Manifold.Algebra.LieGroup`
* `Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection`
-/

/-!
## A. Variable rescalings of a bundle metric
-/

public section

open Bundle PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)]

section

variable [∀ x, PseudoInnerProductSpace ℝ (V x)] {f : M → ℝ} (hf : ∀ x, f x ≠ 0)

variable (V) in
/-- The fibre metrics multiplied by a nowhere-zero function. -/
@[expose, reducible] noncomputable def rescaleBy (f : M → ℝ) (hf : ∀ x, f x ≠ 0) :
    ∀ x, PseudoInnerProductSpace ℝ (V x) :=
  fun x ↦ letI : NeZero (f x) := ⟨hf x⟩
          rescale (f x)

omit [TopologicalSpace M] in
/-- Pairing for a variable scale. -/
lemma pseudoInner_rescaleBy {x : M} (u v : V x) :
    (letI := rescaleBy V f hf; pseudoInner ℝ u v) = f x * pseudoInner ℝ u v :=
  rfl

variable [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffPseudoRiemannianBundle I n F V]

variable (V) in
/-- A nowhere-zero `Cⁿ` multiple of a `Cⁿ` bundle metric is a `Cⁿ` bundle metric. -/
lemma isContMDiffPseudoRiemannianBundle_rescaleBy (h : ContMDiff I 𝓘(ℝ) n f) :
    letI := rescaleBy V f hf
    IsContMDiffPseudoRiemannianBundle I n F V := by
  have hs := h.smul_section (contMDiff_pseudoInnerSL I n F V)
  let _ := rescaleBy V f hf
  exact ⟨_, hs, fun _ _ _ ↦ rfl⟩

end

variable (I n) in
/-- Two metrics are conformal at order `n` if a positive `Cⁿ` function relates them. -/
def IsConformal (g g' : ∀ x, PseudoInnerProductSpace ℝ (V x)) : Prop :=
  ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) n f ∧ (∀ x, 0 < f x) ∧
    ∀ (x : M) (u v : V x), (g' x).pseudoInnerSL u v = f x * (g x).pseudoInnerSL u v

variable {g g' g'' : ∀ x, PseudoInnerProductSpace ℝ (V x)}

/-- The constant scale one gives reflexivity. -/
@[refl] lemma IsConformal.refl (g : ∀ x, PseudoInnerProductSpace ℝ (V x)) :
    IsConformal I n g g :=
  ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ one_pos, fun _ _ _ ↦ (one_mul _).symm⟩

/-- Reciprocal scales reverse a conformal change. -/
@[symm] lemma IsConformal.symm (h : IsConformal I n g g') : IsConformal I n g' g := by
  obtain ⟨f, hf, hp, e⟩ := h
  exact ⟨_, hf.inv₀ (fun x ↦ (hp x).ne'), fun x ↦ inv_pos.mpr (hp x),
    fun x u v ↦ by rw [e, inv_mul_cancel_left₀ (hp x).ne']⟩

/-- Positive scales compose by multiplication. -/
lemma IsConformal.trans (h : IsConformal I n g g') (h' : IsConformal I n g' g'') :
    IsConformal I n g g'' := by
  obtain ⟨f, hf, hp, e⟩ := h
  obtain ⟨k, hk, hq, d⟩ := h'
  exact ⟨fun y ↦ k y * f y, hk.smul hf, fun x ↦ mul_pos (hq x) (hp x),
    fun x u v ↦ by rw [d, e, mul_assoc]⟩

/-- A positive rescaling belongs to the conformal class of the original metric. -/
lemma isConformal_rescaleBy [g : ∀ x, PseudoInnerProductSpace ℝ (V x)] {f : M → ℝ}
    (h : ContMDiff I 𝓘(ℝ) n f) (hp : ∀ x, 0 < f x) :
    IsConformal I n g (rescaleBy V f (fun x ↦ (hp x).ne')) :=
  ⟨f, h, hp, fun _ _ _ ↦ rfl⟩

end PseudoRiemannian
