/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Trivial

/-!
# Flatness of the trivial connection

Ordinary differentiation of maps into a real normed space, the trivial connection, has zero
curvature on `C²` germs (`CovariantDerivative.curvature_trivial`), by the derivation identity
for the Lie bracket.

## i. Overview

Manifolds with corners and infinite-dimensional models and targets are
allowed.

## ii. Key results

* `curvature_trivial`

## iii. Table of contents

- A. Flatness of the trivial connection

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Basic`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Trivial`
-/

/-!
## A. Flatness of the trivial connection
-/

public noncomputable section

open Bundle
open scoped Manifold ContDiff Topology


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : M → F} {x : M} {X Y : Π y : M, TangentSpace I y}

namespace CovariantDerivative

/-- The trivial connection is flat on `C²` function germs, for any real normed target.
This includes manifolds with boundary and does not require finite dimension. -/
lemma curvature_trivial (hf : CMDiffAt 2 f x)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (trivial I M F).curvature X Y f x = 0 := by
  simp only [curvature_apply, trivial_apply]
  rw [VectorField.mvfderiv_mlieBracket hf hX hY]
  abel


end CovariantDerivative
