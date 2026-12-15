/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Difference

/-!
# Uniqueness of a torsion-free metric connection

A torsion-free connection on the tangent bundle that is compatible with a fibrewise
nondegenerate symmetric form is unique on differentiable vector fields.

## i. Overview

Positivity plays no role,
so this covers every signature; `CovariantDerivative.IsPseudoLeviCivitaConnection.uniqueness` is its
pointwise form.

The difference of two connections is a tensor (`CovariantDerivative.difference`); equal
torsions make it symmetric, metric compatibility makes it antisymmetric against the form, and
`PseudoInnerProductSpace.eq_zero_of_symm_of_antisymm` forces it to vanish. Existence, at the same
generality, is `CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection`.

**Implementation notes**

O'Neill's Theorem 3.11 is stated for a smooth metric; uniqueness here needs only a `C¹` metric on
a `C²` manifold.

## ii. Key results

* `CovariantDerivative.eq_of_isPseudoMetricCompatible_of_torsion_eq_zero`: two torsion-free metric
  connections agree on differentiable vector fields.

## iii. Table of contents

- A. Uniqueness of a torsion-free metric connection

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Theorem 3.11.
-/

/-!
## A. Uniqueness of a torsion-free metric connection
-/

@[expose] public section

open Bundle NormedSpace PseudoInnerProductSpace Set FiberBundle
open scoped Manifold ContDiff

noncomputable section

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

namespace CovariantDerivative

section General

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}

omit [IsManifold I 2 M] in
/-- Two metric connections have a difference tensor that is antisymmetric against the form. -/
lemma IsPseudoMetricCompatible.pseudoInner_difference (hm : cov.IsPseudoMetricCompatible)
    (hm' : cov'.IsPseudoMetricCompatible) {x : M} (u v w : TangentSpace I x) :
    pseudoInner ℝ (cov.difference cov' x u v) w = -pseudoInner ℝ (cov.difference cov' x w v) u := by
  have hu := mdifferentiableAt_extend I E u
  have hw := mdifferentiableAt_extend I E w
  have h := hm.mvfderiv_inner_eq (extend E v) hu hw
  have h' := hm'.mvfderiv_inner_eq (extend E v) hu hw
  simp only [extend_apply_self] at h h'
  rw [h'] at h
  have hu' := cov.difference_apply_eq_extend cov' u
  have hw' := cov.difference_apply_eq_extend cov' w
  have key : pseudoInner ℝ (cov.difference cov' x u v) w +
      pseudoInner ℝ u (cov.difference cov' x w v) = 0 := by
    simp only [hu', hw', sub_apply, pseudoInner_sub_left,
      pseudoInner_sub_right]
    linarith
  rw [real_pseudoInner_comm (cov.difference cov' x w v) u] at key
  linarith

/-- Compatible connections with the same torsion at a point agree there on every
differentiable field. No value of either torsion away from the point is used. -/
lemma eq_of_isPseudoMetricCompatible_of_torsion_eq
    (hm : cov.IsPseudoMetricCompatible) (hm' : cov'.IsPseudoMetricCompatible)
    {x : M} (ht : cov.torsion x = cov'.torsion x)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) :
    cov Y x = cov' Y x := by
  have hzero : ∀ u v : TangentSpace I x, cov.difference cov' x u v = 0 :=
    eq_zero_of_symm_of_antisymm (fun u v ↦ difference_comm_of_torsion_eq ht v u)
      (hm.pseudoInner_difference hm')
  have hYzero : cov.difference cov' x (Y x) = 0 := by
    ext v
    exact hzero (Y x) v
  rw [cov.difference_apply cov' hY] at hYzero
  exact sub_eq_zero.mp hYzero

/-- Uniqueness of the Levi-Civita connection: two torsion-free connections on the tangent bundle
that are compatible with the metric agree on differentiable vector fields, in every signature. -/
lemma eq_of_isPseudoMetricCompatible_of_torsion_eq_zero
    (hm : cov.IsPseudoMetricCompatible) (hm' : cov'.IsPseudoMetricCompatible)
    (ht : cov.torsion = 0) (ht' : cov'.torsion = 0)
    {x : M} {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) :
    cov Y x = cov' Y x :=
  eq_of_isPseudoMetricCompatible_of_torsion_eq hm hm' (by rw [ht, ht']) hY

end General

end CovariantDerivative
