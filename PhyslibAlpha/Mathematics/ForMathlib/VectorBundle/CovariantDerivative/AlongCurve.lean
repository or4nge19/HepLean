/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurveWithin
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Covariant differentiation along a curve

A section of `V` along a curve `γ : 𝕜 → M` is a section of the pullback bundle `γ *ᵖ V`.

## i. Overview

Its
covariant derivative along `γ` is its covariant derivative within `univ`, as Mathlib's `fderiv` is
`fderivWithin` on `univ`, so the two are one operator and `covDerivAlong γ` is the simp normal form
of `covDerivWithin γ univ`. It is additive, satisfies the Leibniz rule, depends only on the germ of
the section, and on a section of `V` restricted to `γ` it is the covariant derivative in the
direction of the velocity, for curves of no prescribed regularity. Along a `C¹` curve it is the
pullback connection evaluated on the unit tangent vector of the parameter line.

* `CovariantDerivative.covDerivAlong`: the covariant derivative of a section along a curve.

## ii. Key results

* `CovariantDerivative.covDerivWithin_univ`: covariant differentiation within `univ` is
  `covDerivAlong`, so `CovariantDerivative.covDerivWithin_of_mem_nhds` reads it on neighbourhoods.
* `CovariantDerivative.covDerivAlong_eq_pullback`: along a `C¹` curve, the pullback connection.
* `CovariantDerivative.covDerivAlong_smul`: the Leibniz rule.
* `CovariantDerivative.covDerivAlong_congr_of_eventuallyEq`: locality.
* `CovariantDerivative.covDerivAlong_apply_section`: a restricted section is differentiated in
  the velocity direction.

## iii. Table of contents

- A. Covariant differentiation along a curve

## iv. References

* `Mathlib.Analysis.Calculus.Deriv.Basic`
-/

/-!
## A. Covariant differentiation along a curve
-/

public section

open Bundle Set Filter NormedSpace
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- The covariant derivative of a section along a curve: its covariant derivative within
`univ`. -/
@[expose] noncomputable def covDerivAlong (cov : CovariantDerivative I F V) (γ : 𝕜 → M)
    (σ : Π t : 𝕜, (γ *ᵖ V) t) (t : 𝕜) : (γ *ᵖ V) t :=
  cov.covDerivWithin γ univ σ t

variable (cov : CovariantDerivative I F V) (γ : 𝕜 → M) {σ τ : Π t : 𝕜, (γ *ᵖ V) t} {t : 𝕜}

/-- Covariant differentiation within `univ` is covariant differentiation along the curve. -/
@[simp] lemma covDerivWithin_univ : cov.covDerivWithin γ univ = cov.covDerivAlong γ :=
  rfl

@[simp] lemma covDerivAlong_zero : cov.covDerivAlong γ (0 : Π t : 𝕜, (γ *ᵖ V) t) = 0 :=
  funext fun _ ↦ cov.covDerivWithin_zero

/-- Covariant differentiation along a curve is additive on sections differentiable at `t`. -/
lemma covDerivAlong_add
    (hσ : MDifferentiableAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F)) (fun u ↦ (⟨γ u, σ u⟩ : TotalSpace F V)) t)
    (hτ : MDifferentiableAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F)) (fun u ↦ (⟨γ u, τ u⟩ : TotalSpace F V)) t) :
    cov.covDerivAlong γ (σ + τ) t = cov.covDerivAlong γ σ t + cov.covDerivAlong γ τ t :=
  cov.covDerivWithin_add uniqueDiffWithinAt_univ hσ.mdifferentiableWithinAt
    hτ.mdifferentiableWithinAt

/-- Constant scalars commute with covariant differentiation along a curve. -/
lemma covDerivAlong_const_smul (c : 𝕜)
    (hσ : MDifferentiableAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F)) (fun u ↦ (⟨γ u, σ u⟩ : TotalSpace F V)) t) :
    cov.covDerivAlong γ (c • σ) t = c • cov.covDerivAlong γ σ t :=
  cov.covDerivWithin_const_smul c uniqueDiffWithinAt_univ hσ.mdifferentiableWithinAt

/-- Negation commutes with covariant differentiation along a curve. -/
lemma covDerivAlong_neg
    (hσ : MDifferentiableAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F)) (fun u ↦ (⟨γ u, σ u⟩ : TotalSpace F V)) t) :
    cov.covDerivAlong γ (-σ) t = -cov.covDerivAlong γ σ t := by
  simpa only [neg_one_smul] using cov.covDerivAlong_const_smul γ (-1) hσ

/-- Subtraction commutes with covariant differentiation along a curve. -/
lemma covDerivAlong_sub
    (hσ : MDifferentiableAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F)) (fun u ↦ (⟨γ u, σ u⟩ : TotalSpace F V)) t)
    (hτ : MDifferentiableAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F)) (fun u ↦ (⟨γ u, τ u⟩ : TotalSpace F V)) t) :
    cov.covDerivAlong γ (σ - τ) t = cov.covDerivAlong γ σ t - cov.covDerivAlong γ τ t := by
  have h := cov.covDerivAlong_add γ (σ := σ - τ) (τ := τ) (mdifferentiableWithinAt_univ.mp
    (hσ.mdifferentiableWithinAt.sub_section_along hτ.mdifferentiableWithinAt)) hτ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- **The Leibniz rule along a curve**: a scalar coefficient contributes its ordinary derivative. -/
lemma covDerivAlong_smul {a : 𝕜 → 𝕜}
    (hσ : MDifferentiableAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F)) (fun u ↦ (⟨γ u, σ u⟩ : TotalSpace F V)) t)
    (ha : DifferentiableAt 𝕜 a t) :
    cov.covDerivAlong γ (a • σ) t = a t • cov.covDerivAlong γ σ t + deriv a t • σ t := by
  rw [← derivWithin_univ]
  exact cov.covDerivWithin_smul uniqueDiffWithinAt_univ hσ.mdifferentiableWithinAt
    ha.differentiableWithinAt

/-- Covariant differentiation along a curve depends only on the germ of the section, with no
differentiability. -/
lemma covDerivAlong_congr_of_eventuallyEq (hστ : ∀ᶠ u in 𝓝 t, σ u = τ u) :
    cov.covDerivAlong γ σ t = cov.covDerivAlong γ τ t :=
  cov.covDerivWithin_congr_of_eventuallyEq (by rwa [nhdsWithin_univ]) hστ.self_of_nhds

section FiniteRank

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I]

/-- A section of `V` restricted to a curve differentiable at `t` is differentiated in the velocity
direction. -/
lemma covDerivAlong_apply_section {σ : Π x : M, V x}
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (T% σ) (γ t))
    (hγ : MDifferentiableAt 𝓘(𝕜) I γ t) :
    cov.covDerivAlong γ (fun u ↦ σ (γ u)) t =
      cov σ (γ t) (mfderiv 𝓘(𝕜) I γ t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)) := by
  rw [← covDerivWithin_univ, cov.covDerivWithin_comp uniqueDiffWithinAt_univ
    hγ.mdifferentiableWithinAt hσ, velocityWithin_univ]
  rfl

/-- Along a `C¹` curve, covariant differentiation is the pullback connection evaluated on the unit
tangent vector of the parameter line. -/
lemma covDerivAlong_eq_pullback (γ : C^1⟮𝓘(𝕜), 𝕜; I, M⟯) :
    cov.covDerivAlong γ =
      fun σ t ↦ (cov.pullback γ) σ t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1) := by
  funext σ t
  unfold covDerivAlong covDerivWithin
  rw [cov.pullbackWithin_eq_pullback γ univ_mem σ]
  rfl

end FiniteRank

end CovariantDerivative
