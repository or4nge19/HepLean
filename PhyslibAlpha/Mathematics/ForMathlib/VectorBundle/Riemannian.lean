/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Analysis.Real.Sqrt

/-!
# Conformal changes of bundle metrics

`Bundle.ContMDiffRiemannianMetric.rescale` multiplies a metric by a positive function
of the same regularity.

## i. Overview

Dilation identifies the two unit balls even in infinite rank.

## ii. Key results

* `rescale`

## iii. Table of contents

- A. Conformal changes of bundle metrics

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection`
* `Mathlib.Geometry.Manifold.VectorBundle.Hom`
* `Mathlib.Geometry.Manifold.VectorBundle.Riemannian`
-/

/-!
## A. Conformal changes of bundle metrics
-/

@[expose] public noncomputable section

open Bornology
open scoped Manifold ContDiff

namespace Bundle.ContMDiffRiemannianMetric

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- Multiply the inner product in each fibre by a positive `Cⁿ` function on the base. -/
def rescale (g : ContMDiffRiemannianMetric IB n F E) {c : B → ℝ}
    (hc : ContMDiff IB 𝓘(ℝ) n c) (hp : ∀ b, 0 < c b) :
    ContMDiffRiemannianMetric IB n F E where
  inner b := c b • g.inner b
  symm b v w := congrArg (c b * ·) (g.symm b v w)
  pos b v hv := mul_pos (hp b) (g.pos b v hv)
  isVonNBounded b := by
    refine IsVonNBounded.subset ?_ ((g.isVonNBounded b).image
      ((√(c b))⁻¹ • ContinuousLinearMap.id ℝ (E b)))
    intro v hv
    refine ⟨√(c b) • v, ?_, inv_smul_smul₀ (Real.sqrt_pos.mpr (hp b)).ne' v⟩
    rw [Set.mem_ofPred_eq, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Real.mul_self_sqrt (hp b).le]
    exact hv
  contMDiff := fun b ↦ (hc b).smul_section (g.contMDiff b)

end Bundle.ContMDiffRiemannianMetric
