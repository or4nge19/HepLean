/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Tensor
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Trivial
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.TrivialTangent

/-!
# Flatness of a vector space

The flat connection on the tangent bundle of a real vector space is the trivial connection read
through the canonical identification of tangent spaces.

## i. Overview

Its curvature tensor therefore vanishes,
by the symmetry of second derivatives.

## ii. Key results

* `CovariantDerivative.trivialTangent_apply_eq_mvfderiv`: the flat connection is ordinary
  differentiation.
* `CovariantDerivative.curvature_trivialTangent`: its commutator vanishes on regular germs.
* `CovariantDerivative.curvatureTensor_trivialTangent`: its curvature tensor vanishes.

## iii. Table of contents

- A. Flatness of a vector space

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (flat semi-Euclidean spaces).
-/

/-!
## A. Flatness of a vector space
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The flat connection of a vector space is ordinary differentiation of the section. -/
lemma trivialTangent_apply_eq_mvfderiv (σ : Π x : V, TangentSpace 𝓘(ℝ, V) x) (x : V)
    (v : TangentSpace 𝓘(ℝ, V) x) :
    trivialTangent ℝ V σ x v =
      mvfderiv 𝓘(ℝ, V) (fun y ↦ NormedSpace.fromTangentSpace y (σ y)) x v := by
  rw [trivialTangent_apply, mvfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℝ V] in
/-- The flat connection of a vector space has zero commutator on regular germs. -/
lemma curvature_trivialTangent {X Y σ : Π x : V, TangentSpace 𝓘(ℝ, V) x} {x : V}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hσ : CMDiffAt 2 (T% σ) x) :
    (trivialTangent ℝ V).curvature X Y σ x = 0 := by
  have hf : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) 2
      (fun y ↦ NormedSpace.fromTangentSpace y (σ y)) x := by
    have h := (contMDiffAt_section_iff x).1 hσ
    simp only [trivializationAt_model_space_apply] at h
    exact h
  have h := curvature_trivial (f := fun y ↦ NormedSpace.fromTangentSpace y (σ y)) hf hX hY
  simp only [curvature_apply, trivial_apply] at h
  rw [curvature_apply, trivialTangent_apply_eq_mvfderiv _ x (X x),
    trivialTangent_apply_eq_mvfderiv _ x (Y x), trivialTangent_apply_eq_mvfderiv _ x]
  simp only [trivialTangent_apply_eq_mvfderiv]
  exact h

/-- A vector space is flat: its flat connection has zero curvature tensor. -/
lemma curvatureTensor_trivialTangent (x : V) : (trivialTangent ℝ V).curvatureTensor x = 0 :=
  ((trivialTangent ℝ V).curvatureTensor_eq_zero_iff x).2 fun _ _ _ hX hY hσ ↦
    curvature_trivialTangent hX hY hσ

end CovariantDerivative
