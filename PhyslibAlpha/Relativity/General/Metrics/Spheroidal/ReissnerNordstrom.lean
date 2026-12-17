/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.ReissnerNordstrom
public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.EinsteinCurv
public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.KretschmannValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The Reissner–Nordström profile in the spheroidal family

## i. Overview

Here the radial function `f(ξ) = 1 - 2M/ξ + Q²/ξ²` is inserted in the spheroidal
metric family with angular coefficients `a²(sinh²ξ + sin²η)` and `a² sinh²ξ sin²η`.
The name refers to the profile alone. The angular coefficients affect curvature
even when both parameters vanish, as the null contraction in `Spheroidal.Vacuum` shows.

The derivatives of the profile exist away from `ξ = 0`. The regular chart also
excludes the zeros of `ξ² - 2Mξ + Q²`. The off-diagonal Ricci and Einstein components
vanish except possibly for the two orders of the radial-polar pair.

## ii. Key results

- `SpheroidalMetric.reissnerNordstrom` : the profile `f(r) = 1 - 2M/r + Q²/r²` as a member of the
  chart.
- `reissnerNordstromFn_deriv` : `f' = 2M/r² - 2Q²/r³` away from `r = 0`.
- `reissnerNordstromFn_deriv_deriv` : `f'' = -4M/r³ + 6Q²/r⁴` away from `r = 0`.
- `reissnerNordstromFn_deriv_differentiableAt` : `f'` is differentiable away from
  `r = 0`.
- `reissnerNordstromFn_contDiffAt` : `f` is `C²` away from `r = 0`.
- `SpheroidalMetric.reissnerNordstrom_ricciComp_eq_zero` : `Ric_{σν} = 0` off the pair `(ξ, η)`.
- `SpheroidalMetric.reissnerNordstrom_einsteinComp_eq_zero` : `G_{σν} = 0` off the pair `(ξ, η)`.
- `SpheroidalMetric.reissnerNordstrom_kretschmann` : the value of the Kretschmann scalar for the
  profile.
- `SpheroidalMetric.reissnerNordstrom_einstein_*` : the components of the Einstein tensor for the
  profile.

## iii. Table of contents

- A. The metric
- B. Derivatives of the radial metric function
- C. The off-diagonal components
- D. The Kretschmann and Einstein values of the profile

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 31 (Sec. 31.2).
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=168). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime


namespace Metrics.Spheroidal

namespace SpheroidalMetric

/-!

## A. The metric

The charge enters through `Q²/r²`, so the profile agrees with Schwarzschild exactly when `Q = 0`.

-/

/-- The Reissner–Nordström profile `f(r) = 1 - 2M/r + Q²/r²` as static spheroidal metric: the
chart metric with radial metric function the profile. -/
noncomputable def reissnerNordstrom (a M Q : ℝ) : SpheroidalMetric where
  a := a

  metricFn r := 1 - 2 * M / r + Q ^ 2 / r ^ 2

/-!

## B. Derivatives of the radial metric function

The profile is the shared function `reissnerNordstromFn`, so its derivative and the
differentiability of `f` and of `f'` are the statements proved once for the whole family; the chart
only has to note which profile it carries.

-/

/-!

## C. The off-diagonal components

The vanishing holds off the pair `(ξ, η)` for every profile, so the Reissner–Nordström case needs
nothing beyond the differentiability of Section B.

-/

/-- The off-diagonal Ricci components for the Reissner–Nordström profile vanish off the pair
`(ξ, η)`. -/
lemma reissnerNordstrom_ricciComp_eq_zero (a M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom a M Q).regular) (hr : radialCoord x ≠ 0)
    {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν)
    (hξη : ¬(σ = Sum.inr 0 ∧ ν = Sum.inr 1)) (hηξ : ¬(σ = Sum.inr 1 ∧ ν = Sum.inr 0)) :
    (reissnerNordstrom a M Q).toCoordinateMetric.ricciComp x σ ν = 0 :=
  ricciComp_eq_zero_of_ne (reissnerNordstrom a M Q) x hx
    (reissnerNordstromFn_differentiableAt M Q hr).continuousAt
    (reissnerNordstromFn_eventually_differentiableAt M Q hr)
    (reissnerNordstromFn_differentiableAt M Q hr)
    (reissnerNordstromFn_deriv_differentiableAt M Q hr) hσν hξη hηξ

/-- The off-diagonal Einstein components for the Reissner–Nordström profile vanish off the pair
`(ξ, η)`. -/
lemma reissnerNordstrom_einsteinComp_eq_zero (a M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom a M Q).regular) (hr : radialCoord x ≠ 0)
    {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν)
    (hξη : ¬(σ = Sum.inr 0 ∧ ν = Sum.inr 1)) (hηξ : ¬(σ = Sum.inr 1 ∧ ν = Sum.inr 0)) :
    (reissnerNordstrom a M Q).toCoordinateMetric.einsteinComp x σ ν = 0 :=
  einsteinComp_eq_zero_of_ne (reissnerNordstrom a M Q) x hx
    (reissnerNordstromFn_differentiableAt M Q hr).continuousAt
    (reissnerNordstromFn_eventually_differentiableAt M Q hr)
    (reissnerNordstromFn_differentiableAt M Q hr)
    (reissnerNordstromFn_deriv_differentiableAt M Q hr) hσν hξη hηξ

/-!

## D. The Kretschmann and Einstein values of the profile

The values of `KretschmannValue` and `EinsteinCurv` are stated for an arbitrary profile;
replacing `f`, its first derivative and its second derivative leaves expressions in `M`,
`Q` and the coordinates only.

-/

/-- The Kretschmann scalar of the Reissner–Nordström profile, written without any
`deriv`. -/
lemma reissnerNordstrom_kretschmann (a M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom a M Q).regular) (hr : radialCoord x ≠ 0) :
    kretschmann (reissnerNordstrom a M Q) x =
    4 * (((reissnerNordstrom a M Q).ginvComp x (Sum.inl 0 : Fin 1 ⊕ Fin 3) (Sum.inl 0 : Fin 1 ⊕ Fin
      3) * (reissnerNordstrom a M Q).ginvComp x (Sum.inr 0 : Fin 1 ⊕ Fin 3) (Sum.inr 0 : Fin 1 ⊕ Fin
      3) * ((-4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4) / 2)) ^ 2
      + ((reissnerNordstrom a M Q).ginvComp x (Sum.inl 0 : Fin 1 ⊕ Fin 3) (Sum.inl 0 : Fin 1 ⊕ Fin
      3) * (reissnerNordstrom a M Q).ginvComp x (Sum.inr 1 : Fin 1 ⊕ Fin 3) (Sum.inr 1 : Fin 1 ⊕ Fin
      3) * ((reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x) * (2 * M / radialCoord x ^ 2
      - 2 * Q ^ 2 / radialCoord x ^ 3) * (reissnerNordstrom a M Q).metricFn (radialCoord x)
      * Real.sinh (radialCoord x) / 2)) ^ 2 + ((reissnerNordstrom a M Q).ginvComp x (Sum.inl 0 : Fin
      1 ⊕ Fin 3) (Sum.inl 0 : Fin 1 ⊕ Fin 3) * (reissnerNordstrom a M Q).ginvComp x (Sum.inr 2 : Fin
      1 ⊕ Fin 3) (Sum.inr 2 : Fin 1 ⊕ Fin 3) * ((reissnerNordstrom a M Q).a ^ 2 * Real.cosh
      (radialCoord x) * (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      * (reissnerNordstrom a M Q).metricFn (radialCoord x) * Real.sinh (radialCoord x) * Real.sin
      (polarAngle x) ^ 2 / 2)) ^ 2 + ((reissnerNordstrom a M Q).ginvComp x (Sum.inr 0 : Fin 1 ⊕ Fin
      3) (Sum.inr 0 : Fin 1 ⊕ Fin 3) * (reissnerNordstrom a M Q).ginvComp x (Sum.inr 1 : Fin 1 ⊕ Fin
      3) (Sum.inr 1 : Fin 1 ⊕ Fin 3) * (-((reissnerNordstrom a M Q).metricFn (radialCoord x)
      * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 2
      * Real.sinh (radialCoord x) ^ 2) - (reissnerNordstrom a M Q).metricFn (radialCoord x)
      * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 2
      * Real.cosh (radialCoord x) ^ 2 + (reissnerNordstrom a M Q).metricFn (radialCoord x)
      * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 4
      * Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 * ((reissnerNordstrom a M
      Q).scale x)⁻¹ + (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M
      Q).metricFn (radialCoord x))⁻¹ ^ 2 * (reissnerNordstrom a M Q).a ^ 2 * (2 * M / radialCoord x
      ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)
      * (1 / 2) - ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom a M
      Q).a ^ 2 * (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * Real.sinh
      (radialCoord x) * Real.cosh (radialCoord x))) ^ 2 + ((reissnerNordstrom a M Q).ginvComp x
      (Sum.inr 0 : Fin 1 ⊕ Fin 3) (Sum.inr 0 : Fin 1 ⊕ Fin 3) * (reissnerNordstrom a M Q).ginvComp x
      (Sum.inr 2 : Fin 1 ⊕ Fin 3) (Sum.inr 2 : Fin 1 ⊕ Fin 3) * (-((reissnerNordstrom a M
      Q).metricFn (radialCoord x) * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹
      * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x)
      ^ 2) - (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M
      Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x)
      ^ 2 * Real.sin (polarAngle x) ^ 2 + (reissnerNordstrom a M Q).metricFn (radialCoord x)
      * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 4
      * Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 4
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ + (reissnerNordstrom a M Q).metricFn (radialCoord
      x) * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ ^ 2 * (reissnerNordstrom a M Q).a
      ^ 2 * (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * Real.sinh (radialCoord x)
      * Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2 * (1 / 2) - ((reissnerNordstrom a M
      Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 2 * (2 * M / radialCoord x ^ 2
      - 2 * Q ^ 2 / radialCoord x ^ 3) * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)
      * Real.sin (polarAngle x) ^ 2)) ^ 2 + ((reissnerNordstrom a M Q).ginvComp x (Sum.inr 1 : Fin 1
      ⊕ Fin 3) (Sum.inr 1 : Fin 1 ⊕ Fin 3) * (reissnerNordstrom a M Q).ginvComp x (Sum.inr 2 : Fin 1
      ⊕ Fin 3) (Sum.inr 2 : Fin 1 ⊕ Fin 3) * ((reissnerNordstrom a M Q).scale x * (reissnerNordstrom
      a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cos (polarAngle x) ^ 2 * Real.sin
      (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 - (reissnerNordstrom a M
      Q).scale x * (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.sin
      (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ * Real.cosh (radialCoord x) ^ 2
      * (reissnerNordstrom a M Q).metricFn (radialCoord x) + (reissnerNordstrom a M Q).scale x
      * (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 4 * Real.cos (polarAngle x)
      ^ 2 * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ - (reissnerNordstrom a M Q).scale x ^ 2
      * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.cos (polarAngle x)
      ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 + (reissnerNordstrom a M Q).scale x ^ 2
      * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x)
      ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2)) ^ 2) + 8 * ((reissnerNordstrom a M
      Q).ginvComp x (Sum.inr 0 : Fin 1 ⊕ Fin 3) (Sum.inr 0 : Fin 1 ⊕ Fin 3) * (reissnerNordstrom a M
      Q).ginvComp x (Sum.inr 1 : Fin 1 ⊕ Fin 3) (Sum.inr 1 : Fin 1 ⊕ Fin 3) * ((reissnerNordstrom a
      M Q).ginvComp x (Sum.inr 2 : Fin 1 ⊕ Fin 3) (Sum.inr 2 : Fin 1 ⊕ Fin 3)) ^ 2
      * (-((reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)
      * Real.sin (polarAngle x) ^ 3 * Real.cos (polarAngle x) / (reissnerNordstrom a M Q).scale x))
      ^ 2) := by
  have h₁ : deriv (reissnerNordstrom a M Q).metricFn (radialCoord x) =
      2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3 :=
    reissnerNordstromFn_deriv M Q hr
  have h₂ : deriv (deriv (reissnerNordstrom a M Q).metricFn) (radialCoord x) =
      -4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4 :=
    reissnerNordstromFn_deriv_deriv M Q hr
  conv_lhs => rw [kretschmann_value (reissnerNordstrom a M Q) x hx
    (reissnerNordstromFn_differentiableAt M Q hr).continuousAt
    (reissnerNordstromFn_eventually_differentiableAt M Q hr)
    (reissnerNordstromFn_differentiableAt M Q hr)
    (reissnerNordstromFn_deriv_differentiableAt M Q hr)
    (reissnerNordstromFn_contDiffAt M Q hr)]
  simp only [h₁, h₂]

/-- The time-time component of the Einstein tensor of the
Reissner–Nordström profile, written without any `deriv`. -/
lemma reissnerNordstrom_einstein_tt (a M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom a M Q).regular) (hr : radialCoord x ≠ 0) :
    (reissnerNordstrom a M Q).toCoordinateMetric.einsteinComp x (Sum.inl 0) (Sum.inl 0) =
    (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * (reissnerNordstrom a M Q).metricFn
      (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) * Real.cosh
      (radialCoord x) * ((reissnerNordstrom a M Q).scale x)⁻¹ * ((reissnerNordstrom a M Q).metricFn
      (radialCoord x))⁻¹ * (-1 / 2) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      * (reissnerNordstrom a M Q).metricFn (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).a ^ 2
      * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * ((reissnerNordstrom a M Q).metricFn
      (radialCoord x))⁻¹ * (-1 / 2) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      ^ 2 * (1 / 2) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) ^ 2
      * (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M Q).metricFn
      (radialCoord x))⁻¹ * (-3 / 4) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x) ^ 2 * ((reissnerNordstrom a M
      Q).metricFn (radialCoord x))⁻¹ ^ 2 * (1 / 4) + (reissnerNordstrom a M Q).metricFn (radialCoord
      x) * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * (reissnerNordstrom a M
      Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 * Real.sin (polarAngle x) ^ 2
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * (1 / 2) + (reissnerNordstrom a M Q).metricFn
      (radialCoord x) * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2
      * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 * (-1 / 2)
      + (reissnerNordstrom a M Q).metricFn (radialCoord x) * (reissnerNordstrom a M Q).a ^ 2
      * Real.sinh (radialCoord x) ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ * Real.sin (polarAngle
      x) ^ 2 * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M Q).axialScale x)⁻¹
      ^ 2 * (1 / 2) + (reissnerNordstrom a M Q).metricFn (radialCoord x) * (reissnerNordstrom a M
      Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹
      * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2
      * Real.cos (polarAngle x) ^ 2 * (-1 / 2) + (reissnerNordstrom a M Q).metricFn (radialCoord x)
      * (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 2 * ((reissnerNordstrom a M
      Q).scale x)⁻¹ ^ 2 * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹
      * Real.cos (polarAngle x) ^ 2 + (reissnerNordstrom a M Q).metricFn (radialCoord x)
      * (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 4 * ((reissnerNordstrom a M
      Q).scale x)⁻¹ * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2
      * Real.cos (polarAngle x) ^ 2 + (reissnerNordstrom a M Q).metricFn (radialCoord x) * (-4 * M
      / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4) * (1 / 2) + (reissnerNordstrom a M
      Q).metricFn (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x)
      ^ 2 * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 * (-1 / 2)
      + (reissnerNordstrom a M Q).metricFn (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).a ^ 2
      * Real.sinh (radialCoord x) ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ * (-1 / 2)
      + (reissnerNordstrom a M Q).metricFn (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).a ^ 2
      * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (reissnerNordstrom a M
      Q).axialScale x * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * (-1 / 2)
      + (reissnerNordstrom a M Q).metricFn (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).a ^ 2
      * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a M
      Q).axialScale x)⁻¹ * (-1 / 2) + (reissnerNordstrom a M Q).metricFn (radialCoord x) ^ 2
      * (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x) ^ 2 * (reissnerNordstrom a M
      Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 * (-1 / 2) + (reissnerNordstrom a M
      Q).metricFn (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x)
      ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ * (-1 / 2) + (reissnerNordstrom a M Q).metricFn
      (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x) ^ 2
      * Real.sin (polarAngle x) ^ 2 * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a
      M Q).axialScale x)⁻¹ ^ 2 * (-1 / 2) + (reissnerNordstrom a M Q).metricFn (radialCoord x) ^ 2
      * (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x)
      ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * (-1 / 2) - (reissnerNordstrom a M
      Q).metricFn (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x)
      ^ 2 * Real.cosh (radialCoord x) ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ * Real.sin
      (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ + (reissnerNordstrom a M
      Q).metricFn (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x)
      ^ 2 * Real.cosh (radialCoord x) ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2
      + (reissnerNordstrom a M Q).metricFn (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).a ^ 4
      * Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 4
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 + (reissnerNordstrom a M Q).metricFn
      (radialCoord x) ^ 2 * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (-4 * M
      / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4) * (-1 / 4) + (reissnerNordstrom a M
      Q).metricFn (radialCoord x) ^ 3 * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ ^ 2
      * (-4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4) * (-1 / 4) := by
  have h₁ : deriv (reissnerNordstrom a M Q).metricFn (radialCoord x) =
      2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3 :=
    reissnerNordstromFn_deriv M Q hr
  have h₂ : deriv (deriv (reissnerNordstrom a M Q).metricFn) (radialCoord x) =
      -4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4 :=
    reissnerNordstromFn_deriv_deriv M Q hr
  conv_lhs => rw [einstein_tt (reissnerNordstrom a M Q) x hx
    (reissnerNordstromFn_differentiableAt M Q hr).continuousAt
    (reissnerNordstromFn_eventually_differentiableAt M Q hr)
    (reissnerNordstromFn_differentiableAt M Q hr)
    (reissnerNordstromFn_deriv_differentiableAt M Q hr)]
  simp only [h₁, h₂]

/-- The `ξξ` component of the Einstein tensor of the
Reissner–Nordström profile, written without any `deriv`. -/
lemma reissnerNordstrom_einstein_xixi (a M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom a M Q).regular) (hr : radialCoord x ≠ 0) :
    (reissnerNordstrom a M Q).toCoordinateMetric.einsteinComp x (Sum.inr 0) (Sum.inr 0) =
    (-4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4) * (reissnerNordstrom a M
      Q).metricFn (radialCoord x) * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ ^ 2 * (-1
      / 4) + (-4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4) * (reissnerNordstrom a M
      Q).metricFn (radialCoord x) ^ 2 * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ ^ 3
      * (1 / 4) + (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M
      Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x)
      ^ 2 * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 * (1 / 2)
      + (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M Q).metricFn
      (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x) ^ 2
      * ((reissnerNordstrom a M Q).scale x)⁻¹ * (1 / 2) + (reissnerNordstrom a M Q).metricFn
      (radialCoord x) * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom
      a M Q).a ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2
      * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * (1
      / 2) + (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M
      Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x)
      ^ 2 * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * (1 / 2)
      + (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M Q).metricFn
      (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2
      * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 * (1 / 2)
      + (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M Q).metricFn
      (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2
      * ((reissnerNordstrom a M Q).scale x)⁻¹ * (1 / 2) + (reissnerNordstrom a M Q).metricFn
      (radialCoord x) * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom
      a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2
      * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * (1
      / 2) + (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M
      Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x)
      ^ 2 * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * (1 / 2)
      + (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M Q).metricFn
      (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 4 * Real.cosh (radialCoord x) ^ 2
      * Real.sinh (radialCoord x) ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ * Real.sin (polarAngle
      x) ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ - (reissnerNordstrom a M Q).metricFn
      (radialCoord x) * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom
      a M Q).a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2
      * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 - (reissnerNordstrom a M Q).metricFn (radialCoord
      x) * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 4
      * Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 4
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 + (reissnerNordstrom a M Q).metricFn
      (radialCoord x) * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ ^ 2 * (2 * M
      / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * (reissnerNordstrom a M Q).a ^ 2
      * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) * ((reissnerNordstrom a M Q).scale
      x)⁻¹ * (1 / 2) + (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M
      Q).metricFn (radialCoord x))⁻¹ ^ 2 * (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x
      ^ 3) * (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x)
      * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * (1 / 2)
      + (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M Q).metricFn
      (radialCoord x))⁻¹ ^ 3 * (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) ^ 2 * (-1
      / 4) + ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a
      ^ 2 * Real.sinh (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom
      a M Q).scale x)⁻¹ ^ 2 * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).axialScale
      x)⁻¹ * (-1 / 2) + ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom
      a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).scale x
      * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹
      * Real.cos (polarAngle x) ^ 2 * (1 / 2) + ((reissnerNordstrom a M Q).metricFn (radialCoord
      x))⁻¹ * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * ((reissnerNordstrom
      a M Q).scale x)⁻¹ * Real.sin (polarAngle x) ^ 2 * (reissnerNordstrom a M Q).axialScale x
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * (-1 / 2) + ((reissnerNordstrom a M
      Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x)
      ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ * (reissnerNordstrom a M Q).axialScale x
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 * (1 / 2)
      - ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 4
      * Real.sinh (radialCoord x) ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 * Real.sin
      (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2
      - ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom a M Q).a ^ 4
      * Real.sinh (radialCoord x) ^ 4 * ((reissnerNordstrom a M Q).scale x)⁻¹ * Real.sin (polarAngle
      x) ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2
      + ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ ^ 2 * (2 * M / radialCoord x ^ 2 - 2
      * Q ^ 2 / radialCoord x ^ 3) ^ 2 * (1 / 4) - (reissnerNordstrom a M Q).a ^ 2 * Real.cosh
      (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom a M Q).scale
      x)⁻¹ ^ 2 - (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin
      (polarAngle x) ^ 2 * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M
      Q).axialScale x)⁻¹ ^ 2 - (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2
      * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2
      - (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x)
      ^ 2 * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2
      + (reissnerNordstrom a M Q).a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x)
      ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 + (reissnerNordstrom a M Q).a ^ 4 * Real.cosh
      (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 4
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 := by
  have h₁ : deriv (reissnerNordstrom a M Q).metricFn (radialCoord x) =
      2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3 :=
    reissnerNordstromFn_deriv M Q hr
  have h₂ : deriv (deriv (reissnerNordstrom a M Q).metricFn) (radialCoord x) =
      -4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4 :=
    reissnerNordstromFn_deriv_deriv M Q hr
  conv_lhs => rw [einstein_xixi (reissnerNordstrom a M Q) x hx
    (reissnerNordstromFn_differentiableAt M Q hr).continuousAt
    (reissnerNordstromFn_eventually_differentiableAt M Q hr)
    (reissnerNordstromFn_differentiableAt M Q hr)
    (reissnerNordstromFn_deriv_differentiableAt M Q hr)]
  simp only [h₁, h₂]

/-- The `ηη` component of the Einstein tensor of the
Reissner–Nordström profile, written without any `deriv`. -/
lemma reissnerNordstrom_einstein_etaeta (a M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom a M Q).regular) (hr : radialCoord x ≠ 0) :
    (reissnerNordstrom a M Q).toCoordinateMetric.einsteinComp x (Sum.inr 1) (Sum.inr 1) =
    -((2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * (reissnerNordstrom a M Q).a ^ 2
      * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) + (2 * M / radialCoord x ^ 2 - 2 * Q
      ^ 2 / radialCoord x ^ 3) * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x)
      * Real.cosh (radialCoord x) * (reissnerNordstrom a M Q).metricFn (radialCoord x)
      * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹
      * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (1 / 2) + (2 * M / radialCoord x
      ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh
      (radialCoord x) * Real.cosh (radialCoord x) * (reissnerNordstrom a M Q).metricFn (radialCoord
      x) * (reissnerNordstrom a M Q).scale x * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a M
      Q).axialScale x)⁻¹ * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (1 / 2) + (2 * M
      / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * (reissnerNordstrom a M Q).a ^ 2
      * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * (reissnerNordstrom a M Q).scale x
      * ((reissnerNordstrom a M Q).scale x)⁻¹ * (1 / 2) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2
      / radialCoord x ^ 3) * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) * Real.cosh
      (radialCoord x) * (reissnerNordstrom a M Q).scale x * Real.sin (polarAngle x) ^ 2
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * (1 / 2) + (2 * M / radialCoord x ^ 2 - 2 * Q
      ^ 2 / radialCoord x ^ 3) ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x)
      * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹
      ^ 2 * (-1 / 4) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) ^ 2
      * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹
      * (1 / 4) - (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2
      * (reissnerNordstrom a M Q).metricFn (radialCoord x) + (reissnerNordstrom a M Q).a ^ 2
      * Real.sinh (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x)
      * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹ * (1 / 2)
      + (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * (reissnerNordstrom a M
      Q).metricFn (radialCoord x) * (reissnerNordstrom a M Q).scale x * Real.sin (polarAngle x) ^ 2
      * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * (1
      / 2) + (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * (reissnerNordstrom a
      M Q).metricFn (radialCoord x) * (reissnerNordstrom a M Q).scale x * Real.sin (polarAngle x)
      ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * (1 / 2) + (reissnerNordstrom a M Q).a ^ 2
      * Real.sinh (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x)
      * (reissnerNordstrom a M Q).scale x ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 * (1 / 2)
      + (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * (reissnerNordstrom a M
      Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹ * Real.sin (polarAngle x) ^ 2
      * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2
      * (-1 / 2) + (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2
      * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹
      * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2
      * Real.cos (polarAngle x) ^ 2 * (1 / 2) + (reissnerNordstrom a M Q).a ^ 2 * Real.sinh
      (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).scale x ^ 2 * ((reissnerNordstrom a M Q).scale
      x)⁻¹ ^ 2 * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * (-1 / 2)
      + (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * (reissnerNordstrom a M
      Q).scale x ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 * ((reissnerNordstrom a M
      Q).axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 * (1 / 2) + (reissnerNordstrom a M Q).a ^ 2
      * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (reissnerNordstrom a M
      Q).axialScale x * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 - (reissnerNordstrom a M Q).a
      ^ 2 * Real.sinh (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).axialScale x
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2
      - (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x) ^ 2 * (reissnerNordstrom a M
      Q).metricFn (radialCoord x) + (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x) ^ 2
      * (reissnerNordstrom a M Q).metricFn (radialCoord x) * (reissnerNordstrom a M Q).scale x
      * ((reissnerNordstrom a M Q).scale x)⁻¹ * (1 / 2) + (reissnerNordstrom a M Q).a ^ 2
      * Real.cosh (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x)
      * (reissnerNordstrom a M Q).scale x * Real.sin (polarAngle x) ^ 2 * (reissnerNordstrom a M
      Q).axialScale x * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * (1 / 2)
      + (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x) ^ 2 * (reissnerNordstrom a M
      Q).metricFn (radialCoord x) * (reissnerNordstrom a M Q).scale x * Real.sin (polarAngle x) ^ 2
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * (1 / 2) + (reissnerNordstrom a M Q).a ^ 2
      * Real.cosh (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x)
      * (reissnerNordstrom a M Q).scale x ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 * (1 / 2)
      + (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x)
      ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x) * (reissnerNordstrom a M Q).scale x
      * ((reissnerNordstrom a M Q).scale x)⁻¹ * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a
      M Q).axialScale x)⁻¹ - (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 2
      * Real.cosh (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x)
      * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2
      - (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x)
      ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x) * (reissnerNordstrom a M Q).scale x
      * Real.sin (polarAngle x) ^ 4 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2
      + (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x)
      ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M Q).scale
      x)⁻¹ - (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cosh
      (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x) * Real.sin
      (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ - (reissnerNordstrom a M Q).a
      ^ 4 * Real.sinh (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom
      a M Q).scale x)⁻¹ ^ 2 * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).axialScale
      x)⁻¹ * Real.cos (polarAngle x) ^ 2 + (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord
      x) ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ * Real.sin (polarAngle x) ^ 2
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2
      - (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 4 * (reissnerNordstrom a M
      Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹ * Real.sin (polarAngle x) ^ 2
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2
      + (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 4 * Real.sin (polarAngle x)
      ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2
      + (reissnerNordstrom a M Q).metricFn (radialCoord x) * (reissnerNordstrom a M Q).scale x
      * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ * (-4 * M / radialCoord x ^ 3 + 6 * Q
      ^ 2 / radialCoord x ^ 4) * (1 / 4) + (reissnerNordstrom a M Q).metricFn (radialCoord x) ^ 2
      * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹
      ^ 2 * (-4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4) * (1 / 4) := by
  have h₁ : deriv (reissnerNordstrom a M Q).metricFn (radialCoord x) =
      2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3 :=
    reissnerNordstromFn_deriv M Q hr
  have h₂ : deriv (deriv (reissnerNordstrom a M Q).metricFn) (radialCoord x) =
      -4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4 :=
    reissnerNordstromFn_deriv_deriv M Q hr
  conv_lhs => rw [einstein_etaeta (reissnerNordstrom a M Q) x hx
    (reissnerNordstromFn_differentiableAt M Q hr).continuousAt
    (reissnerNordstromFn_eventually_differentiableAt M Q hr)
    (reissnerNordstromFn_differentiableAt M Q hr)
    (reissnerNordstromFn_deriv_differentiableAt M Q hr)]
  simp only [h₁, h₂]

/-- The `φφ` component of the Einstein tensor of the
Reissner–Nordström profile, written without any `deriv`. -/
lemma reissnerNordstrom_einstein_phiphi (a M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom a M Q).regular) (hr : radialCoord x ≠ 0) :
    (reissnerNordstrom a M Q).toCoordinateMetric.einsteinComp x (Sum.inr 2) (Sum.inr 2) =
    -((2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * (reissnerNordstrom a M Q).a ^ 2
      * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2) + (2
      * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * (reissnerNordstrom a M Q).a ^ 2
      * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2
      * (reissnerNordstrom a M Q).metricFn (radialCoord x) * (reissnerNordstrom a M Q).axialScale x
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * ((reissnerNordstrom a M Q).metricFn
      (radialCoord x))⁻¹ * (1 / 2) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)
      * Real.sin (polarAngle x) ^ 2 * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a
      M Q).axialScale x)⁻¹ * (1 / 2) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)
      * (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M Q).scale x)⁻¹
      * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M Q).metricFn (radialCoord
      x))⁻¹ * (1 / 2) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      * (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)
      * ((reissnerNordstrom a M Q).scale x)⁻¹ * (reissnerNordstrom a M Q).axialScale x * (1 / 2)
      + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) ^ 2 * (reissnerNordstrom a M
      Q).metricFn (radialCoord x) * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M
      Q).metricFn (radialCoord x))⁻¹ ^ 2 * (-1 / 4) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2
      / radialCoord x ^ 3) ^ 2 * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M
      Q).metricFn (radialCoord x))⁻¹ * (1 / 4) - (reissnerNordstrom a M Q).a ^ 2 * Real.sinh
      (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (reissnerNordstrom a M Q).metricFn
      (radialCoord x) + (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin
      (polarAngle x) ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x) * (reissnerNordstrom a
      M Q).axialScale x * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * (1 / 2) + (reissnerNordstrom
      a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2
      * (reissnerNordstrom a M Q).metricFn (radialCoord x) * (reissnerNordstrom a M Q).axialScale x
      ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * (1 / 2) + (reissnerNordstrom a M Q).a
      ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (reissnerNordstrom a M
      Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 + (reissnerNordstrom a M Q).a ^ 2
      * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (reissnerNordstrom a M
      Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 * (reissnerNordstrom a M Q).axialScale
      x * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * (-1 / 2) + (reissnerNordstrom a M Q).a ^ 2
      * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a M
      Q).scale x)⁻¹ * (reissnerNordstrom a M Q).axialScale x ^ 2 * ((reissnerNordstrom a M
      Q).axialScale x)⁻¹ ^ 2 * (-1 / 2) + (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord
      x) ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x) * (reissnerNordstrom a M Q).scale
      x * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 * (reissnerNordstrom a M Q).axialScale x * (1
      / 2) + (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2 * (reissnerNordstrom a
      M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M Q).scale x)⁻¹ * (reissnerNordstrom a M
      Q).axialScale x * (1 / 2) + (reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) ^ 2
      * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2
      * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M Q).axialScale x)⁻¹
      * Real.cos (polarAngle x) ^ 2 * (1 / 2) - (reissnerNordstrom a M Q).a ^ 2 * Real.sinh
      (radialCoord x) ^ 2 * (reissnerNordstrom a M Q).scale x * ((reissnerNordstrom a M Q).scale
      x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 + (reissnerNordstrom a M Q).a ^ 2 * Real.sinh
      (radialCoord x) ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ * (reissnerNordstrom a M
      Q).axialScale x ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x)
      ^ 2 * (1 / 2) - (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin
      (polarAngle x) ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x) + (reissnerNordstrom a
      M Q).a ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (reissnerNordstrom
      a M Q).metricFn (radialCoord x) * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom
      a M Q).axialScale x)⁻¹ * (1 / 2) + (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x)
      ^ 2 * Real.sin (polarAngle x) ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x)
      * (reissnerNordstrom a M Q).axialScale x ^ 2 * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2
      * (1 / 2) + (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x) ^ 2
      * (reissnerNordstrom a M Q).metricFn (radialCoord x) * (reissnerNordstrom a M Q).scale x
      * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 * (reissnerNordstrom a M Q).axialScale x * (1 / 2)
      + (reissnerNordstrom a M Q).a ^ 2 * Real.cosh (radialCoord x) ^ 2 * (reissnerNordstrom a M
      Q).metricFn (radialCoord x) * ((reissnerNordstrom a M Q).scale x)⁻¹ * (reissnerNordstrom a M
      Q).axialScale x * (1 / 2) - (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 2
      * Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (reissnerNordstrom a M
      Q).metricFn (radialCoord x) * ((reissnerNordstrom a M Q).scale x)⁻¹ + (reissnerNordstrom a M
      Q).a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin
      (polarAngle x) ^ 2 * (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom
      a M Q).scale x)⁻¹ * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M
      Q).axialScale x)⁻¹ - (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 2
      * Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 4 * (reissnerNordstrom a M
      Q).metricFn (radialCoord x) * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M
      Q).axialScale x)⁻¹ ^ 2 + (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 2
      * Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 4 * (reissnerNordstrom a M
      Q).metricFn (radialCoord x) * ((reissnerNordstrom a M Q).axialScale x)⁻¹ - (reissnerNordstrom
      a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2
      * (reissnerNordstrom a M Q).metricFn (radialCoord x) * ((reissnerNordstrom a M Q).scale x)⁻¹
      ^ 2 * (reissnerNordstrom a M Q).axialScale x - (reissnerNordstrom a M Q).a ^ 4 * Real.sinh
      (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2
      * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M Q).axialScale x)⁻¹
      * Real.cos (polarAngle x) ^ 2 + (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x)
      ^ 2 * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ ^ 2 * Real.cos
      (polarAngle x) ^ 2 - (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 4
      * Real.sin (polarAngle x) ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ * (reissnerNordstrom a M
      Q).axialScale x * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2
      + (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 4 * Real.sin (polarAngle x)
      ^ 2 * ((reissnerNordstrom a M Q).scale x)⁻¹ * ((reissnerNordstrom a M Q).axialScale x)⁻¹
      * Real.cos (polarAngle x) ^ 2 + (reissnerNordstrom a M Q).metricFn (radialCoord x)
      * (reissnerNordstrom a M Q).axialScale x * ((reissnerNordstrom a M Q).metricFn (radialCoord
      x))⁻¹ * (-4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4) * (1 / 4)
      + (reissnerNordstrom a M Q).metricFn (radialCoord x) ^ 2 * (reissnerNordstrom a M
      Q).axialScale x * ((reissnerNordstrom a M Q).metricFn (radialCoord x))⁻¹ ^ 2 * (-4 * M
      / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4) * (1 / 4) := by
  have h₁ : deriv (reissnerNordstrom a M Q).metricFn (radialCoord x) =
      2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3 :=
    reissnerNordstromFn_deriv M Q hr
  have h₂ : deriv (deriv (reissnerNordstrom a M Q).metricFn) (radialCoord x) =
      -4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4 :=
    reissnerNordstromFn_deriv_deriv M Q hr
  conv_lhs => rw [einstein_phiphi (reissnerNordstrom a M Q) x hx
    (reissnerNordstromFn_differentiableAt M Q hr).continuousAt
    (reissnerNordstromFn_eventually_differentiableAt M Q hr)
    (reissnerNordstromFn_differentiableAt M Q hr)
    (reissnerNordstromFn_deriv_differentiableAt M Q hr)]
  simp only [h₁, h₂]

/-- The `ξη` component of the Einstein tensor of the
Reissner–Nordström profile, written without any `deriv`. -/
lemma reissnerNordstrom_einstein_xieta (a M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom a M Q).regular) (hr : radialCoord x ≠ 0) :
    (reissnerNordstrom a M Q).toCoordinateMetric.einsteinComp x (Sum.inr 0) (Sum.inr 1) =
    -((reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)
      * Real.sin (polarAngle x) * Real.cos (polarAngle x) * (reissnerNordstrom a M Q).axialScale x
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * 2) + (reissnerNordstrom a M Q).a ^ 4
      * Real.sinh (radialCoord x) ^ 3 * Real.cosh (radialCoord x) * Real.sin (polarAngle x)
      * Real.cos (polarAngle x) * ((reissnerNordstrom a M Q).axialScale x)⁻¹ * ((reissnerNordstrom a
      M Q).scale x)⁻¹ + (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 3 * Real.cosh
      (radialCoord x) * Real.sin (polarAngle x) ^ 3 * Real.cos (polarAngle x) * ((reissnerNordstrom
      a M Q).axialScale x)⁻¹ ^ 2 := by
  conv_lhs => rw [einstein_xieta (reissnerNordstrom a M Q) x hx
    (reissnerNordstromFn_differentiableAt M Q hr).continuousAt
    (reissnerNordstromFn_eventually_differentiableAt M Q hr)
    (reissnerNordstromFn_differentiableAt M Q hr)
    (reissnerNordstromFn_deriv_differentiableAt M Q hr)]

/-- The `ηξ` component of the Einstein tensor of the
Reissner–Nordström profile, written without any `deriv`. -/
lemma reissnerNordstrom_einstein_etaxi (a M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom a M Q).regular) (hr : radialCoord x ≠ 0) :
    (reissnerNordstrom a M Q).toCoordinateMetric.einsteinComp x (Sum.inr 1) (Sum.inr 0) =
    -((reissnerNordstrom a M Q).a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)
      * Real.sin (polarAngle x) * Real.cos (polarAngle x) * (reissnerNordstrom a M Q).axialScale x
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 * 2) + (reissnerNordstrom a M Q).a ^ 4
      * Real.sinh (radialCoord x) ^ 3 * Real.cosh (radialCoord x) * Real.sin (polarAngle x)
      * Real.cos (polarAngle x) * ((reissnerNordstrom a M Q).scale x)⁻¹ * ((reissnerNordstrom a M
      Q).axialScale x)⁻¹ + (reissnerNordstrom a M Q).a ^ 4 * Real.sinh (radialCoord x) ^ 3
      * Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 3 * Real.cos (polarAngle x)
      * ((reissnerNordstrom a M Q).axialScale x)⁻¹ ^ 2 := by
  conv_lhs => rw [einstein_etaxi (reissnerNordstrom a M Q) x hx
    (reissnerNordstromFn_differentiableAt M Q hr).continuousAt
    (reissnerNordstromFn_eventually_differentiableAt M Q hr)
    (reissnerNordstromFn_differentiableAt M Q hr)]

end SpheroidalMetric

end Metrics.Spheroidal

end GeneralRelativity
