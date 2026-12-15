/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# The completion of an ultrametric space is ultrametric

The strong triangle inequality is a closed condition and the distance of
`UniformSpace.Completion X` extends that of `X`, so it passes to the completion; it passes back
because `X → Completion X` preserves distances.

## i. Overview

`X` is a pseudometric space, so this covers the
completion of a seminormed group, whose norm is `dist · 0`. This is the metric counterpart of
the uniform statement `IsUltraUniformity.completion_iff`.

## ii. Key results

* `IsUltrametricDist.completion`: the completion of an ultrametric space is ultrametric.
* `IsUltrametricDist.completion_iff`: a pseudometric space is ultrametric iff its completion is.

## iii. Table of contents

- A. The completion of an ultrametric space is ultrametric

## iv. References

* `Mathlib.Topology.MetricSpace.Completion`
* `Mathlib.Topology.MetricSpace.Ultra.Basic`
-/

/-!
## A. The completion of an ultrametric space is ultrametric
-/

@[expose] public section

open UniformSpace

variable {X : Type*} [PseudoMetricSpace X]

namespace IsUltrametricDist

/-- The strong triangle inequality is closed, and holds on the dense image of `X`. -/
instance completion [IsUltrametricDist X] : IsUltrametricDist (Completion X) where
  dist_triangle_max x y z := by
    induction x, y, z using Completion.induction_on₃ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a b c => simpa only [Completion.dist_eq] using dist_triangle_max a b c

/-- A pseudometric space is ultrametric exactly when its completion is. -/
@[simp]
lemma completion_iff : IsUltrametricDist (Completion X) ↔ IsUltrametricDist X :=
  ⟨fun _ ↦ ⟨fun a b c ↦ by
    simpa only [Completion.dist_eq] using dist_triangle_max (a : Completion X) b c⟩,
    fun _ ↦ inferInstance⟩

end IsUltrametricDist
