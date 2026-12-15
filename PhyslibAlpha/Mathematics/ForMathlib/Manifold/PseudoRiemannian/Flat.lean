/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Minkowski
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.TrivialTangent
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivita

/-!
# The Levi-Civita connection of a constant nondegenerate form

On a finite-dimensional vector space `V` with a pseudo-inner product of any signature, the flat
connection `CovariantDerivative.trivialTangent ℝ V` of the tangent bundle preserves the constant
metric and has zero torsion, so it is a Levi-Civita connection.

## i. Overview

By uniqueness
(`CovariantDerivative.IsPseudoLeviCivitaConnection.uniqueness`) every Levi-Civita connection of `V`
agrees with it on differentiable fields.

## ii. Key results

* `PseudoRiemannian.isPseudoMetricCompatible_trivialTangent`: the flat connection preserves the
  metric.
* `PseudoRiemannian.isPseudoLeviCivitaConnection_trivialTangent`: it is a Levi-Civita connection.

## iii. Table of contents

- A. The Levi-Civita connection of a constant nondegenerate form

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Minkowski`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.TrivialTangent`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivita`
-/

/-!
## A. The Levi-Civita connection of a constant nondegenerate form
-/

public noncomputable section

open Bundle NormedSpace CovariantDerivative
open scoped Manifold ContDiff

namespace PseudoRiemannian

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [PseudoInnerProductSpace ℝ V]

attribute [local instance] tangentPseudoInnerProductSpace

/-- The flat tangent connection preserves a constant form of arbitrary signature. -/
lemma isPseudoMetricCompatible_trivialTangent :
    (trivialTangent ℝ V).IsPseudoMetricCompatible := by
  rw [isPseudoMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  have hread {Y : ∀ y : V, TangentSpace 𝓘(ℝ, V) y}
      (hY : MDifferentiableAt 𝓘(ℝ, V) (𝓘(ℝ, V)).tangent (T% Y) x) :
      DifferentiableAt ℝ (fun y ↦ fromTangentSpace (𝕜 := ℝ) y (Y y)) x := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    exact ((contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ, V) (n := 1)).mdifferentiableAt
      one_ne_zero).comp x hY
  have h := ((PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V)).hasFDerivAt.comp x
    (hread hσ).hasFDerivAt).clm_apply (hread hτ).hasFDerivAt
  change mvfderiv 𝓘(ℝ, V) (fun y ↦ pseudoInner ℝ (σ y) (τ y)) x (X x) =
    pseudoInner ℝ (trivialTangent ℝ V σ x (X x)) (τ x) +
      pseudoInner ℝ (σ x) (trivialTangent ℝ V τ x (X x))
  rw [trivialTangent_apply (𝕜 := ℝ) (E := V) σ x (X x),
    trivialTangent_apply (𝕜 := ℝ) (E := V) τ x (X x)]
  rw [mvfderiv_eq_fderiv]
  change fderiv ℝ (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V)
    (fromTangentSpace (𝕜 := ℝ) y (σ y)) (fromTangentSpace (𝕜 := ℝ) y (τ y))) x
      (fromTangentSpace (𝕜 := ℝ) x (X x)) = _
  have heval := congrArg (fun L : V →L[ℝ] ℝ ↦ L (fromTangentSpace (𝕜 := ℝ) x (X x)))
    h.fderiv
  exact heval.trans (add_comm _ _)

/-- The flat tangent connection is Levi-Civita for every constant nondegenerate form. -/
@[simp]
lemma isPseudoLeviCivitaConnection_trivialTangent :
    (trivialTangent ℝ V).IsPseudoLeviCivitaConnection :=
  ⟨isPseudoMetricCompatible_trivialTangent, torsion_trivialTangent_eq_zero⟩

end PseudoRiemannian
