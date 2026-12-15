/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Relativity.General.SdS.Lapse
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart.StaticSpherical

/-!
# The Schwarzschild–de Sitter chart solves the vacuum equations

In the chart `(t, r, θ, φ)`, the static spherical form `-F dt² + F⁻¹ dr² + r² dΩ²` with the
Schwarzschild–de Sitter lapse `F = SdS.lapse m Λ` has Ricci tensor `Λ g` at every point where it
is nondegenerate, all sixteen components, for every mass `m` and cosmological constant `Λ`: the
lapse solves `r F' + F = 1 - Λ r²` and `r F'' + 2F' = -2Λ r`
(`PseudoRiemannian.ricciInChart_staticSphericalForm_eq_smul_iff`).

## i. Overview

At `Λ = 0` this is the
Schwarzschild chart, Ricci flat.

## ii. Key results

* `PseudoRiemannian.SdS.ricciInChart_staticSphericalForm_lapse`: `Ric = Λ g` in the chart, wherever
  `r ≠ 0`, `F(r) ≠ 0` and `sin θ ≠ 0`.

## iii. Table of contents

- A. The Schwarzschild–de Sitter chart solves the vacuum equations

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 13 (`Λ = 0`).
-/

/-!
## A. The Schwarzschild–de Sitter chart solves the vacuum equations
-/

open Filter
open scoped Topology

namespace PseudoRiemannian.SdS

public section

/-- **The Schwarzschild–de Sitter chart is a vacuum with cosmological constant `Λ`**: the static
spherical form with lapse `1 - 2m/r - Λ r²/3` has `Ric = Λ g` at every point where it is
nondegenerate, for every `m` and `Λ`, all sixteen components. Beyond O'Neill's Schwarzschild
computation (Chapter 13, `Λ = 0`, `r > 2m`): every `Λ`, both sides of each horizon, and negative
`r`, where the lapse is still smooth. Each hypothesis is forced, the readout of `Ric` being `0` at
a degenerate point while `Λ g` is not (`m = 0`, `Λ = 3`): `r ≠ 0` by
`StaticSphericalWitness.ricciInChart_lapse_origin_ne`, `F(r) ≠ 0` by
`StaticSphericalWitness.ricciInChart_lapse_horizon_ne` and `sin θ ≠ 0` by
`StaticSphericalWitness.ricciInChart_lapse_axis_ne`. -/
lemma ricciInChart_staticSphericalForm_lapse (m Λ : ℝ) {z : SpacetimeChart}
    (hr : z (.inr 0) ≠ 0) (hf : lapse m Λ (z (.inr 0)) ≠ 0) (hθ : Real.sin (z (.inr 1)) ≠ 0) :
    ricciInChart (staticSphericalForm (lapse m Λ)) z =
      Λ • staticSphericalForm (lapse m Λ) z := by
  have hd : ∀ᶠ s in 𝓝 (z (.inr 0)), DifferentiableAt ℝ (lapse m Λ) s := by
    filter_upwards [eventually_ne_nhds hr] with s hs
    exact (hasDerivAt_lapse m Λ hs).differentiableAt
  have hf' := (hasDerivAt_deriv_lapse m Λ hr).differentiableAt
  rw [ricciInChart_staticSphericalForm_eq_smul_iff hr hf hθ hd hf',
    (hasDerivAt_deriv_lapse m Λ hr).deriv, (hasDerivAt_lapse m Λ hr).deriv, lapse]
  constructor <;> field_simp <;> ring

end

end PseudoRiemannian.SdS
