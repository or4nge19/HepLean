/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Hessian
public import PhyslibAlpha.SpaceAndTime.SpaceTime.MinkowskiDalembertian

/-!

# The Minkowski d'Alembertian of a scalar field

The wave operator `□φ = η^{μν} ∂_μ ∂_ν φ` of flat spacetime, in the time-positive convention.

## i. Overview

In flat spacetime the wave operator is the contraction of the inverse Minkowski metric with the
matrix of second partial derivatives of the field, `□φ = η^{μν} ∂_μ ∂_ν φ`. It is the operator that
appears in the massless Klein-Gordon equation and, in Nordström's scalar theory of gravity, on the
right-hand side of the field equation `R = -6 □φ / φ³` obtained from the conformal metric `φ² η`.

Physlib's `minkowskiMatrix` has time entry `+1` and spatial entries `-1`. Hence the
coordinate operator is `∂₀² - ∇²`, the negative of `SpaceTime.minkowskiDalembertian`.
Since `x⁰ = ct`, this is `c⁻²∂ₜ² - ∇²` in physical time.

## ii. Key results

- `minkowskiDalembertian_def` identifies the signed wave operator with the metric contraction.
- `minkowskiDalembertian_eq_covariantDalembertian` : the flat wave operator is the invariant
  contraction `g^{μν} ∇_μ∇_ν φ` of a constant metric, so a formula stated with the covariant
  contraction specializes to the flat one

## iii. Table of contents

- A. The wave operator
  - A.1. Definition
  - A.2. Component form

## iv. References

* R. M. Wald, *General Relativity* (1984), App. D. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13.
  [ref: mtw_1973_gravitation]

-/

@[expose] public section

namespace GeneralRelativity

namespace CoordinateMetric

open scoped SpaceTime

/-!

## A. The wave operator

The d'Alembertian contracts the inverse Minkowski metric against the second partial derivatives of
the field.

-/

/-!

### A.1. Definition

The time coordinate has positive square for `CoordinateMetric.minkowski`.

-/

/-- The wave operator for the signature `(+, -, …, -)` of `CoordinateMetric.minkowski`. -/
noncomputable def minkowskiDalembertian {d : ℕ} (φ : SpaceTime d → ℝ) (x : SpaceTime d) : ℝ :=
  -SpaceTime.minkowskiDalembertian φ x

/-!

### A.2. Component form

Only the diagonal of the inverse metric contributes. Separating the time index from the
spatial indices recovers the time derivative and the spatial Laplacian.

-/

/-- Contraction of the second partial derivatives in the coordinate metric convention. -/
lemma minkowskiDalembertian_def {d : ℕ} (φ : SpaceTime d → ℝ) (x : SpaceTime d) :
    minkowskiDalembertian φ x =
      ∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        (CoordinateMetric.minkowski d).ginvComp x μ ν * ∂_ μ (fun y => ∂_ ν φ y) x := by
  have hη (i j : Fin 1 ⊕ Fin d) :
      (CoordinateMetric.minkowski d).ginvComp x i j = minkowskiMatrix i j := by
    simp [ginvComp, minkowski, const, ofInvLeft,
      realLorentzTensor.contrMetric_repr_apply_eq_minkowskiMatrix]
  simp only [hη]
  refine Eq.trans (b := ∑ i : Fin 1 ⊕ Fin d,
    minkowskiMatrix i i * ∂_ i (∂_ i φ) x) ?_ ?_
  · rw [Fintype.sum_sum_type]
    simp [minkowskiDalembertian, SpaceTime.minkowskiDalembertian,
      SpaceTime.spatialLaplacian, minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj ↦ by rw [minkowskiMatrix.off_diag_zero hj.symm, zero_mul])]

/-- The flat d'Alembertian is the covariant one of the Minkowski metric: the flat metric is
constant, so its connection vanishes and the covariant Hessian is the matrix of second partial
derivatives. -/
lemma minkowskiDalembertian_eq_covariantDalembertian {d : ℕ} (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) :
    minkowskiDalembertian φ x = (CoordinateMetric.minkowski d).covariantDalembertian φ x := by
  rw [minkowskiDalembertian_def,
    CoordinateMetric.covariantDalembertian_const _ φ x (Filter.Eventually.of_forall fun _ => rfl)]

end CoordinateMetric

end GeneralRelativity
