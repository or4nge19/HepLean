/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivita

/-!
# Metric connections of a Riemannian bundle

A Riemannian bundle is a pseudo-Riemannian bundle with the same pairing
(`IsContMDiffRiemannianBundle.toIsContMDiffPseudoRiemannianBundle`).

## i. Overview

Mathlib's metric
compatibility tensor, metric compatibility, Levi-Civita predicate and Levi-Civita connection are
then the pseudo-Riemannian ones, so every statement about the latter applies to Mathlib's.

## ii. Key results

* `CovariantDerivative.derivMetricTensor_eq_derivPseudoMetricTensor`: the compatibility tensors
  agree.
* `CovariantDerivative.isMetricCompatible_iff_isPseudoMetricCompatible`: so do the compatibility
  predicates.
* `CovariantDerivative.isLeviCivitaConnection_iff_isPseudoLeviCivitaConnection`: so do the
  Levi-Civita predicates.
* `CovariantDerivative.pseudoLeviCivitaConnection_apply_eq_leviCivitaConnection`: the two
  Levi-Civita connections agree on differentiable fields.

## iii. Table of contents

- A. Metric connections of a Riemannian bundle

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita`
-/

/-!
## A. Metric connections of a Riemannian bundle
-/

public section

open Bundle
open scoped Manifold

namespace CovariantDerivative

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V]
  (cov : CovariantDerivative I F V)

/-- Mathlib's metric compatibility tensor of a Riemannian bundle is the pseudo-Riemannian one. -/
lemma derivMetricTensor_eq_derivPseudoMetricTensor :
    cov.derivMetricTensor = cov.derivPseudoMetricTensor := by
  funext x
  ext σ τ X
  rw [derivMetricTensor_apply_eq_extend, derivPseudoMetricTensor_apply_eq_extend]
  simp only [pseudoInner_eq_inner]

/-- Mathlib's metric compatibility on a Riemannian bundle is the pseudo-Riemannian one. -/
lemma isMetricCompatible_iff_isPseudoMetricCompatible [IsManifold I 1 M] :
    cov.IsMetricCompatible ↔ cov.IsPseudoMetricCompatible := by
  rw [isMetricCompatible_iff, isPseudoMetricCompatible_iff]
  simp only [pseudoInner_eq_inner]

end Metric

section LeviCivita

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Mathlib's Levi-Civita connections of a Riemannian metric are its pseudo-Riemannian ones. -/
lemma isLeviCivitaConnection_iff_isPseudoLeviCivitaConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    cov.IsLeviCivitaConnection ↔ cov.IsPseudoLeviCivitaConnection := by
  refine ⟨fun h ↦ ⟨?_, h.torsion⟩, fun h ↦ ⟨?_, h.torsion⟩⟩
  · exact (isPseudoMetricCompatible_iff _).2 ((isMetricCompatible_iff _).1 h.isMetricCompatible)
  · exact (isMetricCompatible_iff _).2
      ((isPseudoMetricCompatible_iff _).1 h.isPseudoMetricCompatible)

/-- On fields differentiable at the point, the Levi-Civita connection of a Riemannian metric
constructed here is Mathlib's. -/
lemma pseudoLeviCivitaConnection_apply_eq_leviCivitaConnection
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (X₀ : TangentSpace I x) :
    pseudoLeviCivitaConnection I M Y x X₀ = leviCivitaConnection I M Y x X₀ :=
  (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)).uniqueness I
    ((isLeviCivitaConnection_iff_isPseudoLeviCivitaConnection I _).1
      (isLeviCivitaConnection_leviCivitaConnection I)) hY X₀

end LeviCivita

end CovariantDerivative
