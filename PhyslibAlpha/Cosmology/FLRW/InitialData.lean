/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Constraints

/-!
# Closed FLRW initial data

The initial data of a closed (`k = +1`) Friedmann–Lemaître–Robertson–Walker cosmology with
cosmological constant `Λ` and dust are the round three-sphere of radius `a`, `γ̄ = a² h_{S³}`,
with extrinsic curvature `K_ij = K₀ γ̄_ij / 3`, `K₀ = -3H₀`, that is `K = -H₀ γ̄`, homogeneous
normal energy density `ρ₀` and no momentum density. They satisfy the Einstein constraint equations
exactly when `H₀² = Λ / 3 - a⁻² + 8πG ρ₀ / 3`.

## i. Overview

The three-sphere is Mathlib's unit sphere of `EuclideanSpace ℝ (Fin 4)` with the metric induced
by `p ↦ a • p`, and the theorem holds for every Levi-Civita connection of that metric, for
instance `pseudoLeviCivitaConnection`. It is the case `n = 3`, `c = a²`, `k = -H₀`, `κ = 8πG` of
`PseudoRiemannian.IsQuadricImmersion.satisfiesConstraints_smul_pseudoInnerSL_iff`: the scalar
curvature is `6 / a²`, `|K|² = 3H₀²` and `(tr K)² = 9H₀²`, and the momentum constraint holds because
`K` is a constant multiple of the parallel metric.

These are the background data of a deformation: its compactly supported
transverse-traceless tensors are `FLRW/TransverseTraceless.lean`, the deformed constraint data
with positive timelike dust are `FLRW/DeformedData.lean`, and their gravitational symplectic form
is `FLRW/SymplecticForm.lean`. The spacetime developing the background data and the causal past of
its central observer are `FLRW/Spacetime.lean`; that it induces these data on its slice `t = t₀`
is `FLRW/InitialSlice.lean`.

## ii. Key results

* `PseudoRiemannian.FLRW.closedFLRW_initialData_iff`: closed FLRW data satisfy the constraint
  equations iff `H₀² = Λ / 3 - a⁻² + 8πG ρ₀ / 3`.

## iii. Table of contents

- A. Closed FLRW initial data

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press (1984).
-/

/-!
## A. Closed FLRW initial data
-/

public section

open Bundle CovariantDerivative PseudoRiemannian
open scoped Manifold EuclideanSpace Real

namespace PseudoRiemannian.FLRW

/-- Closed FLRW initial data: the round three-sphere of radius `a`, with
`K = -H₀ γ̄` (that is `K_ij = K₀ γ̄_ij / 3`, `K₀ = -3H₀`), energy density `ρ₀` and no momentum
density, satisfies the Einstein constraint equations with cosmological constant `Λ` and coupling
`8πG` iff `H₀² = Λ / 3 - a⁻² + 8πG ρ₀ / 3`. -/
lemma closedFLRW_initialData_iff {a : ℝ} (ha : a ≠ 0) (Λ G H₀ ρ₀ : ℝ) :
    letI := (isQuadricImmersion_smul_coe_sphere (V := EuclideanSpace ℝ (Fin 4)) (n := 3) ha)
      |>.metric |>.toPseudoInnerProductSpace
    (SatisfiesConstraints (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (fun x ↦ ((-H₀) • PseudoInnerProductSpace.pseudoInnerSL :
            TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ))
          Λ (8 * π * G) (fun _ ↦ ρ₀) 0 ↔
        H₀ ^ 2 = Λ / 3 - (a ^ 2)⁻¹ + 8 * π * G * ρ₀ / 3) := by
  let h := isQuadricImmersion_smul_coe_sphere (V := EuclideanSpace ℝ (Fin 4)) (n := 3) ha
  let _ := h.metric.toPseudoInnerProductSpace
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  rw [h.satisfiesConstraints_smul_pseudoInnerSL_iff h.isIsometricImmersion_metric,
    finrank_euclideanSpace_fin]
  constructor
  · intro H
    linear_combination H / 6
  · intro H
    linear_combination 6 * H

end PseudoRiemannian.FLRW
