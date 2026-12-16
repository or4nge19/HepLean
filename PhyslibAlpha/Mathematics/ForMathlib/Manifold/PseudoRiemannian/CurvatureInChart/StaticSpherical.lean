/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The static spherically symmetric form in coordinates

In the chart `(t, r, θ, φ)` of spacetime, indexed by `Fin 1 ⊕ Fin 3`, the static spherically
symmetric form is `-f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin² θ dφ²` (`staticSphericalForm`).

## i. Overview

This
file computes its Christoffel symbols, the derivative of the Christoffel symbols, the components
`R^ρ_{σμν}` of its Riemann tensor and its Ricci tensor, all through the library's coordinate
readouts `christoffel`, `riemannInChartLM` and `ricciInChart`: no second chart calculus is
introduced. The Ricci tensor is `Λ g` exactly when `r f' + f = 1 - Λ r²` and
`r f'' + 2 f' = -2 Λ r` (`ricciInChart_staticSphericalForm_eq_smul_iff`), the vacuum equations
whose solutions are the Kottler lapses `1 - 2m/r - Λ r²/3`.

The Christoffel symbols vanish exactly where the form is degenerate (`r = 0`, `f(r) = 0` or
`sin θ = 0`) or `f` is not differentiable (`christoffel_staticSphericalForm_ne_zero_iff`), and then
so do their derivative and the curvature (`riemannComponent_staticSphericalForm_eq_zero`). Each
component therefore asks only the regular-point hypotheses at which its formula does not vanish;
`R^θ_{ttθ}` and `R^φ_{ttφ}`, whose derivative terms read identically vanishing symbols, ask only
`sin θ ≠ 0`. Elsewhere the readout `riemannInChartLM` uses the Fréchet derivative of the whole
Christoffel map, so `f` differentiable near `r` and `f'` differentiable at `r` enter also the
components without `f''`. Every hypothesis asked is forced; the docstring of each component
names its countermodels (`StaticSphericalWitness`).

* `PseudoRiemannian.SpacetimeChart`: the coordinates `Fin 1 ⊕ Fin 3 → ℝ`, with `t = inl 0`,
  `r = inr 0`, `θ = inr 1`, `φ = inr 2`.
* `PseudoRiemannian.staticSphericalForm f`: the field of forms
  `diag(-f(r), f(r)⁻¹, r², r² sin² θ)`.
* `PseudoRiemannian.riemannComponent g z ρ σ μ ν`: the component
  `R^ρ_{σμν} = dx^ρ (R(∂_μ, ∂_ν) ∂_σ)` of `riemannInChartLM g z`, on coordinates `ι → ℝ`.

## ii. Key results

* `PseudoRiemannian.christoffel_staticSphericalForm`: the Christoffel symbols.
* `PseudoRiemannian.fderiv_christoffel_staticSphericalForm`: their derivative.
* `PseudoRiemannian.christoffel_staticSphericalForm_ne_zero_iff`,
  `PseudoRiemannian.riemannComponent_staticSphericalForm_eq_zero`,
  `PseudoRiemannian.ricciInChart_staticSphericalForm_eq_zero`: at degenerate points and where `f` is
  not differentiable the symbols, the curvature and the Ricci tensor read `0`.
* `PseudoRiemannian.riemannComponent_ttrtr`, `riemannComponent_rttr`,
  `riemannComponent_rthetathetar`, `riemannComponent_rphiphir`, `riemannComponent_thetattheta`,
  `riemannComponent_phittphi`, `riemannComponent_thetaphithetaphi`: seven components of the
  Riemann tensor.
* `PseudoRiemannian.riemannComponent_swap`, `ricciInChart_single_single`: the components are
  antisymmetric in the last two indices, and the Ricci tensor is their contraction
  `R_{σν} = R^μ_{σμν}`.
* `PseudoRiemannian.ricciInChart_staticSphericalForm`: the Ricci tensor,
  `R_tt = (f/2)(f'' + 2f'/r)`, `R_rr = -(f'' + 2f'/r)/(2f)`, `R_θθ = 1 - f - r f'` and
  `R_φφ = sin² θ R_θθ`, the rest zero.
* `PseudoRiemannian.ricciInChart_staticSphericalForm_eq_smul_iff`: **the vacuum equations with a
  cosmological constant**: `Ric = Λ g` iff `r f' + f = 1 - Λ r²` and `r f'' + 2 f' = -2Λ r`.

## iii. Table of contents

- A. The static spherically symmetric form in coordinates

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Lemma 3.38 (curvature in coordinates) and Chapter 13 (the static spherical
  form, there with `Λ = 0`).
-/

/-!
## A. The static spherically symmetric form in coordinates
-/

open Filter
open scoped Topology

namespace PseudoRiemannian

@[expose] public section

/-- The spacetime chart `(t, r, θ, φ)`, indexed by `Fin 1 ⊕ Fin 3`: `t = inl 0`, `r = inr 0`,
`θ = inr 1`, `φ = inr 2`. -/
abbrev SpacetimeChart : Type := Fin 1 ⊕ Fin 3 → ℝ

/-- The static spherically symmetric form `-f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin² θ dφ²`,
a field of continuous bilinear forms on the spacetime chart. -/
noncomputable def staticSphericalForm (f : ℝ → ℝ) (z : SpacetimeChart) :
    SpacetimeChart →L[ℝ] SpacetimeChart →L[ℝ] ℝ :=
  let P (i : Fin 1 ⊕ Fin 3) : SpacetimeChart →L[ℝ] ℝ := ContinuousLinearMap.proj i
  (-f (z (.inr 0))) • (P (.inl 0)).smulRight (P (.inl 0)) +
    (f (z (.inr 0)))⁻¹ • (P (.inr 0)).smulRight (P (.inr 0)) +
    (z (.inr 0) ^ 2) • (P (.inr 1)).smulRight (P (.inr 1)) +
    (z (.inr 0) ^ 2 * Real.sin (z (.inr 1)) ^ 2) • (P (.inr 2)).smulRight (P (.inr 2))

/-- The component `R^ρ_{σμν} = dx^ρ (R(∂_μ, ∂_ν) ∂_σ)` of the coordinate Riemann tensor of a field
of forms on the coordinates `ι → ℝ`, in the index order of Misner–Thorne–Wheeler. -/
noncomputable def riemannComponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) (z : ι → ℝ) (ρ σ μ ν : ι) : ℝ :=
  riemannInChartLM g z (Pi.single ν 1) (Pi.single σ 1) (Pi.single μ 1) ρ

end

public section

local notation "𝐭" => (Sum.inl 0 : Fin 1 ⊕ Fin 3)
local notation "𝐫" => (Sum.inr 0 : Fin 1 ⊕ Fin 3)
local notation "𝛉" => (Sum.inr 1 : Fin 1 ⊕ Fin 3)
local notation "𝛗" => (Sum.inr 2 : Fin 1 ⊕ Fin 3)

section Form

variable (f : ℝ → ℝ)

lemma staticSphericalForm_apply (z u v : SpacetimeChart) :
    staticSphericalForm f z u v = -f (z 𝐫) * (u 𝐭 * v 𝐭) + (f (z 𝐫))⁻¹ * (u 𝐫 * v 𝐫) +
      z 𝐫 ^ 2 * (u 𝛉 * v 𝛉) + z 𝐫 ^ 2 * Real.sin (z 𝛉) ^ 2 * (u 𝛗 * v 𝛗) := by
  simp [staticSphericalForm]

/-- The static spherical form is symmetric. -/
lemma staticSphericalForm_comm (z u v : SpacetimeChart) :
    staticSphericalForm f z u v = staticSphericalForm f z v u := by
  rw [staticSphericalForm_apply, staticSphericalForm_apply]
  ring

/-- The static spherical form is nondegenerate where `r ≠ 0`, `f(r) ≠ 0` and `sin θ ≠ 0`. -/
lemma isInvertible_staticSphericalForm {z : SpacetimeChart} (hr : z 𝐫 ≠ 0)
    (hf : f (z 𝐫) ≠ 0) (hθ : Real.sin (z 𝛉) ≠ 0) : (staticSphericalForm f z).IsInvertible := by
  refine isInvertible_of_nondegenerate fun v hv ↦ ?_
  have ht := hv (Pi.single 𝐭 1)
  have hr' := hv (Pi.single 𝐫 1)
  have hθ' := hv (Pi.single 𝛉 1)
  have hφ := hv (Pi.single 𝛗 1)
  simp [staticSphericalForm_apply, hr, hf, hθ] at ht hr' hθ' hφ
  funext i
  rcases i with i | i <;> fin_cases i <;> simp_all

/-- The derivative of the static spherical form, where `f` is differentiable and nonzero. -/
lemma fderiv_staticSphericalForm_apply {y : SpacetimeChart} (hfd : DifferentiableAt ℝ f (y 𝐫))
    (hf : f (y 𝐫) ≠ 0) (h u v : SpacetimeChart) :
    fderiv ℝ (staticSphericalForm f) y h u v =
      h 𝐫 * (-(deriv f (y 𝐫) * (u 𝐭 * v 𝐭)) - deriv f (y 𝐫) / f (y 𝐫) ^ 2 * (u 𝐫 * v 𝐫) +
        2 * y 𝐫 * (u 𝛉 * v 𝛉) + 2 * y 𝐫 * Real.sin (y 𝛉) ^ 2 * (u 𝛗 * v 𝛗)) +
      h 𝛉 * (2 * y 𝐫 ^ 2 * Real.sin (y 𝛉) * Real.cos (y 𝛉) * (u 𝛗 * v 𝛗)) := by
  have hd : DifferentiableAt ℝ (staticSphericalForm f) y := by
    refine differentiableAt_clm_apply_iff.mpr fun u ↦ differentiableAt_clm_apply_iff.mpr
      fun v ↦ ?_
    simp only [staticSphericalForm_apply]
    fun_prop (disch := assumption)
  have pr := hasFDerivAt_apply (𝕜 := ℝ) 𝐫 y
  have pθ := hasFDerivAt_apply (𝕜 := ℝ) 𝛉 y
  have hF := ((((hfd.hasDerivAt.comp_hasFDerivAt y pr).neg.mul_const (u 𝐭 * v 𝐭)).add
    (((hfd.hasDerivAt.inv hf).comp_hasFDerivAt y pr).mul_const (u 𝐫 * v 𝐫))).add
    (((hasDerivAt_pow 2 (y 𝐫)).comp_hasFDerivAt y pr).mul_const (u 𝛉 * v 𝛉))).add
    ((((hasDerivAt_pow 2 (y 𝐫)).comp_hasFDerivAt y pr).mul
      (((Real.hasDerivAt_sin (y 𝛉)).pow 2).comp_hasFDerivAt y pθ)).mul_const (u 𝛗 * v 𝛗))
  have he : (fun y ↦ staticSphericalForm f y u v) = fun y : SpacetimeChart ↦
      -f (y 𝐫) * (u 𝐭 * v 𝐭) + (f (y 𝐫))⁻¹ * (u 𝐫 * v 𝐫) + y 𝐫 ^ 2 * (u 𝛉 * v 𝛉) +
        y 𝐫 ^ 2 * Real.sin (y 𝛉) ^ 2 * (u 𝛗 * v 𝛗) :=
    funext fun y ↦ staticSphericalForm_apply f y u v
  rw [fderiv_apply₂ hd, he, HasFDerivAt.fderiv (f := fun y : SpacetimeChart ↦
    -f (y 𝐫) * (u 𝐭 * v 𝐭) + (f (y 𝐫))⁻¹ * (u 𝐫 * v 𝐫) + y 𝐫 ^ 2 * (u 𝛉 * v 𝛉) +
      y 𝐫 ^ 2 * Real.sin (y 𝛉) ^ 2 * (u 𝛗 * v 𝛗)) hF]
  simp only [Fin.isValue, smul_neg, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
    Function.comp_apply, Pi.pow_apply, smul_add, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp
  ring

/-- The Christoffel symbols of the static spherical form where it is nondegenerate and `f` is
differentiable: `Γ^t_{tr} = f'/2f`, `Γ^r_{tt} = f f'/2`, `Γ^r_{rr} = -f'/2f`, `Γ^r_{θθ} = -r f`,
`Γ^r_{φφ} = -r f sin² θ`, `Γ^θ_{rθ} = Γ^φ_{rφ} = 1/r`, `Γ^θ_{φφ} = -sin θ cos θ`,
`Γ^φ_{θφ} = cos θ / sin θ`. -/
lemma christoffel_staticSphericalForm {y : SpacetimeChart} (hr : y 𝐫 ≠ 0) (hf : f (y 𝐫) ≠ 0)
    (hθ : Real.sin (y 𝛉) ≠ 0) (hfd : DifferentiableAt ℝ f (y 𝐫)) (u v : SpacetimeChart) :
    christoffel (staticSphericalForm f) y u v = Sum.elim
      (fun _ ↦ deriv f (y 𝐫) / (2 * f (y 𝐫)) * (u 𝐭 * v 𝐫 + u 𝐫 * v 𝐭))
      ![f (y 𝐫) * deriv f (y 𝐫) / 2 * (u 𝐭 * v 𝐭) - deriv f (y 𝐫) / (2 * f (y 𝐫)) * (u 𝐫 * v 𝐫) -
          y 𝐫 * f (y 𝐫) * (u 𝛉 * v 𝛉) - y 𝐫 * f (y 𝐫) * Real.sin (y 𝛉) ^ 2 * (u 𝛗 * v 𝛗),
        (u 𝐫 * v 𝛉 + u 𝛉 * v 𝐫) / y 𝐫 - Real.sin (y 𝛉) * Real.cos (y 𝛉) * (u 𝛗 * v 𝛗),
        (u 𝐫 * v 𝛗 + u 𝛗 * v 𝐫) / y 𝐫 +
          Real.cos (y 𝛉) / Real.sin (y 𝛉) * (u 𝛉 * v 𝛗 + u 𝛗 * v 𝛉)] := by
  have hinv := isInvertible_staticSphericalForm f hr hf hθ
  refine hinv.injective (ContinuousLinearMap.ext fun w ↦ ?_)
  rw [apply_christoffel hinv, fderiv_staticSphericalForm_apply f hfd hf,
    fderiv_staticSphericalForm_apply f hfd hf, fderiv_staticSphericalForm_apply f hfd hf,
    staticSphericalForm_apply]
  simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Sum.elim_inl, neg_mul, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

end Form

section Component

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ)
  (z : ι → ℝ)

lemma riemannComponent_def (ρ σ μ ν : ι) :
    riemannComponent g z ρ σ μ ν =
      riemannInChartLM g z (Pi.single ν 1) (Pi.single σ 1) (Pi.single μ 1) ρ :=
  rfl

/-- The components are antisymmetric in the last two indices: `R^ρ_{σνμ} = -R^ρ_{σμν}`. -/
lemma riemannComponent_swap (ρ σ μ ν : ι) :
    riemannComponent g z ρ σ ν μ = -riemannComponent g z ρ σ μ ν := by
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
    Pi.add_apply]
  ring

/-- **The Ricci tensor is the contraction `R_{σν} = R^μ_{σμν}`** of the components. -/
lemma ricciInChart_single_single (σ ν : ι) :
    ricciInChart g z (Pi.single ν 1) (Pi.single σ 1) = ∑ μ, riemannComponent g z μ σ μ ν := by
  rw [ricciInChart_apply, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι), Matrix.trace]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  rfl

end Component

section Point

variable {f : ℝ → ℝ} {z : SpacetimeChart} (hr : z 𝐫 ≠ 0) (hf : f (z 𝐫) ≠ 0)
  (hθ : Real.sin (z 𝛉) ≠ 0) (hd : ∀ᶠ s in 𝓝 (z 𝐫), DifferentiableAt ℝ f s)
include hr hf hθ hd

/-- Near a point where the static spherical form is nondegenerate and `f` is differentiable
nearby, the Christoffel symbols are those of `christoffel_staticSphericalForm`. -/
lemma eventually_christoffel_staticSphericalForm (u v : SpacetimeChart) :
    (fun y ↦ christoffel (staticSphericalForm f) y u v) =ᶠ[𝓝 z] fun y ↦ Sum.elim
      (fun _ ↦ deriv f (y 𝐫) / (2 * f (y 𝐫)) * (u 𝐭 * v 𝐫 + u 𝐫 * v 𝐭))
      ![f (y 𝐫) * deriv f (y 𝐫) / 2 * (u 𝐭 * v 𝐭) - deriv f (y 𝐫) / (2 * f (y 𝐫)) * (u 𝐫 * v 𝐫) -
          y 𝐫 * f (y 𝐫) * (u 𝛉 * v 𝛉) - y 𝐫 * f (y 𝐫) * Real.sin (y 𝛉) ^ 2 * (u 𝛗 * v 𝛗),
        (u 𝐫 * v 𝛉 + u 𝛉 * v 𝐫) / y 𝐫 - Real.sin (y 𝛉) * Real.cos (y 𝛉) * (u 𝛗 * v 𝛗),
        (u 𝐫 * v 𝛗 + u 𝛗 * v 𝐫) / y 𝐫 +
          Real.cos (y 𝛉) / Real.sin (y 𝛉) * (u 𝛉 * v 𝛗 + u 𝛗 * v 𝛉)] := by
  have hcr : ContinuousAt (fun y : SpacetimeChart ↦ y 𝐫) z := (continuous_apply _).continuousAt
  have hcθ : ContinuousAt (fun y : SpacetimeChart ↦ y 𝛉) z := (continuous_apply _).continuousAt
  filter_upwards [hcr.eventually_ne hr,
    (ContinuousAt.comp (f := fun y : SpacetimeChart ↦ y 𝐫) hd.self_of_nhds.continuousAt
      hcr).eventually_ne hf,
    (Real.continuous_sin.continuousAt.comp hcθ).eventually_ne hθ, hcr.tendsto.eventually hd]
    with y h1 h2 h3 h4
  exact christoffel_staticSphericalForm f h1 h2 h3 h4 u v

variable (hf' : DifferentiableAt ℝ (deriv f) (z 𝐫))
include hf'

/-- The Christoffel map of the static spherical form is differentiable at `z`. -/
lemma differentiableAt_christoffel_staticSphericalForm :
    DifferentiableAt ℝ (christoffel (staticSphericalForm f)) z := by
  have hfd : DifferentiableAt ℝ f (z 𝐫) := hd.self_of_nhds
  have h2f : 2 * f (z 𝐫) ≠ 0 := mul_ne_zero two_ne_zero hf
  refine differentiableAt_clm_apply_iff.mpr fun u ↦ differentiableAt_clm_apply_iff.mpr fun v ↦ ?_
  refine DifferentiableAt.congr_of_eventuallyEq ?_
    (eventually_christoffel_staticSphericalForm hr hf hθ hd u v)
  refine differentiableAt_pi.mpr fun i ↦ ?_
  rcases i with i | i <;> fin_cases i <;> simp <;> fun_prop (disch := assumption)

/-- The derivative of the Christoffel symbols of the static spherical form at `z`. -/
lemma fderiv_christoffel_staticSphericalForm (h u v : SpacetimeChart) :
    fderiv ℝ (christoffel (staticSphericalForm f)) z h u v = Sum.elim
      (fun _ ↦ h 𝐫 * ((deriv (deriv f) (z 𝐫) * f (z 𝐫) - deriv f (z 𝐫) ^ 2) /
        (2 * f (z 𝐫) ^ 2)) * (u 𝐭 * v 𝐫 + u 𝐫 * v 𝐭))
      ![h 𝐫 * ((deriv f (z 𝐫) ^ 2 + f (z 𝐫) * deriv (deriv f) (z 𝐫)) / 2 * (u 𝐭 * v 𝐭) -
            (deriv (deriv f) (z 𝐫) * f (z 𝐫) - deriv f (z 𝐫) ^ 2) / (2 * f (z 𝐫) ^ 2) *
              (u 𝐫 * v 𝐫) -
            (f (z 𝐫) + z 𝐫 * deriv f (z 𝐫)) * (u 𝛉 * v 𝛉) -
            (f (z 𝐫) + z 𝐫 * deriv f (z 𝐫)) * Real.sin (z 𝛉) ^ 2 * (u 𝛗 * v 𝛗)) -
          h 𝛉 * (2 * z 𝐫 * f (z 𝐫) * Real.sin (z 𝛉) * Real.cos (z 𝛉) * (u 𝛗 * v 𝛗)),
        -(h 𝐫 * ((u 𝐫 * v 𝛉 + u 𝛉 * v 𝐫) / z 𝐫 ^ 2)) -
          h 𝛉 * ((Real.cos (z 𝛉) ^ 2 - Real.sin (z 𝛉) ^ 2) * (u 𝛗 * v 𝛗)),
        -(h 𝐫 * ((u 𝐫 * v 𝛗 + u 𝛗 * v 𝐫) / z 𝐫 ^ 2)) -
          h 𝛉 * ((u 𝛉 * v 𝛗 + u 𝛗 * v 𝛉) / Real.sin (z 𝛉) ^ 2)] := by
  have hfd : DifferentiableAt ℝ f (z 𝐫) := hd.self_of_nhds
  have h2f : 2 * f (z 𝐫) ≠ 0 := mul_ne_zero two_ne_zero hf
  have pr := hasFDerivAt_apply (𝕜 := ℝ) 𝐫 z
  have pθ := hasFDerivAt_apply (𝕜 := ℝ) 𝛉 z
  have hA : HasDerivAt (fun x : ℝ ↦ deriv f x / (2 * f x))
      ((deriv (deriv f) (z 𝐫) * (2 * f (z 𝐫)) - deriv f (z 𝐫) * (2 * deriv f (z 𝐫))) /
        (2 * f (z 𝐫)) ^ 2) (z 𝐫) :=
    hf'.hasDerivAt.div (hfd.hasDerivAt.const_mul 2) h2f
  rw [fderiv_apply₂ (differentiableAt_christoffel_staticSphericalForm hr hf hθ hd hf'),
    (eventually_christoffel_staticSphericalForm hr hf hθ hd u v).fderiv_eq, fderiv_pi]
  swap
  · intro i
    rcases i with i | i <;> fin_cases i <;> simp <;> fun_prop (disch := assumption)
  funext i
  rw [ContinuousLinearMap.pi_apply]
  rcases i with i | i <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.isValue, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.mk_one, Fin.reduceFinMk]
  · rw [HasFDerivAt.fderiv (f := fun y : SpacetimeChart ↦
      deriv f (y 𝐫) / (2 * f (y 𝐫)) * (u 𝐭 * v 𝐫 + u 𝐫 * v 𝐭))
      ((hA.comp_hasFDerivAt z pr).mul_const _)]
    simp only [Fin.isValue, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    field_simp
  · rw [HasFDerivAt.fderiv (f := fun y : SpacetimeChart ↦
      f (y 𝐫) * deriv f (y 𝐫) / 2 * (u 𝐭 * v 𝐭) - deriv f (y 𝐫) / (2 * f (y 𝐫)) * (u 𝐫 * v 𝐫) -
        y 𝐫 * f (y 𝐫) * (u 𝛉 * v 𝛉) - y 𝐫 * f (y 𝐫) * Real.sin (y 𝛉) ^ 2 * (u 𝛗 * v 𝛗))
      ((((((hfd.hasDerivAt.mul hf'.hasDerivAt).div_const 2).comp_hasFDerivAt z pr).mul_const _).sub
        ((hA.comp_hasFDerivAt z pr).mul_const _)).sub
        ((((hasDerivAt_id (z 𝐫)).mul hfd.hasDerivAt).comp_hasFDerivAt z pr).mul_const _) |>.sub
        (((((hasDerivAt_id (z 𝐫)).mul hfd.hasDerivAt).comp_hasFDerivAt z pr).mul
          (((Real.hasDerivAt_sin (z 𝛉)).pow 2).comp_hasFDerivAt z pθ)).mul_const _))]
    simp only [Fin.isValue, one_mul, id_eq, Function.comp_apply, Pi.mul_apply, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, Pi.pow_apply, smul_add, sub_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, add_apply]
    field_simp
    ring
  · have hF := (((hasDerivAt_const (z 𝐫) (u 𝐫 * v 𝛉 + u 𝛉 * v 𝐫)).div (hasDerivAt_id (z 𝐫))
      hr).comp_hasFDerivAt z pr).sub
      ((((Real.hasDerivAt_sin (z 𝛉)).mul (Real.hasDerivAt_cos (z 𝛉))).comp_hasFDerivAt z
        pθ).mul_const (u 𝛗 * v 𝛗))
    rw [HasFDerivAt.fderiv (f := fun y : SpacetimeChart ↦
      (u 𝐫 * v 𝛉 + u 𝛉 * v 𝐫) / y 𝐫 - Real.sin (y 𝛉) * Real.cos (y 𝛉) * (u 𝛗 * v 𝛗)) hF]
    simp only [Fin.isValue, id_eq, zero_mul, mul_one, zero_sub, neg_add_rev, mul_neg, sub_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    field_simp
    ring
  · have hF := (((hasDerivAt_const (z 𝐫) (u 𝐫 * v 𝛗 + u 𝛗 * v 𝐫)).div (hasDerivAt_id (z 𝐫))
      hr).comp_hasFDerivAt z pr).add
      ((((Real.hasDerivAt_cos (z 𝛉)).div (Real.hasDerivAt_sin (z 𝛉)) hθ).comp_hasFDerivAt z
        pθ).mul_const (u 𝛉 * v 𝛗 + u 𝛗 * v 𝛉))
    rw [HasFDerivAt.fderiv (f := fun y : SpacetimeChart ↦
      (u 𝐫 * v 𝛗 + u 𝛗 * v 𝐫) / y 𝐫 +
        Real.cos (y 𝛉) / Real.sin (y 𝛉) * (u 𝛉 * v 𝛗 + u 𝛗 * v 𝛉)) hF]
    simp only [Fin.isValue, id_eq, zero_mul, mul_one, zero_sub, neg_add_rev, neg_mul, add_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    field_simp
    ring_nf
    simp only [Real.cos_sq']
    ring

end Point

section Degenerate

variable (f : ℝ → ℝ)

/-- The static spherical form is nondegenerate exactly where `r ≠ 0`, `f(r) ≠ 0` and
`sin θ ≠ 0`. -/
lemma isInvertible_staticSphericalForm_iff {z : SpacetimeChart} :
    (staticSphericalForm f z).IsInvertible ↔
      z 𝐫 ≠ 0 ∧ f (z 𝐫) ≠ 0 ∧ Real.sin (z 𝛉) ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ isInvertible_staticSphericalForm f h.1 h.2.1 h.2.2⟩
  have key (i : Fin 1 ⊕ Fin 3) :
      staticSphericalForm f z (Pi.single i 1) ≠ staticSphericalForm f z 0 :=
    fun he ↦ by simpa using congrFun (h.injective he) i
  refine ⟨fun hr ↦ key 𝛉 ?_, fun hf ↦ key 𝐭 ?_, fun hθ ↦ key 𝛗 ?_⟩
  · ext w
    simp [staticSphericalForm_apply, hr]
  · ext w
    simp [staticSphericalForm_apply, hf]
  · ext w
    simp [staticSphericalForm_apply, hθ]

/-- The static spherical form is differentiable at `z` only if `f` is at `r`: its `tt` entry
is `-f(r)`. -/
lemma differentiableAt_of_differentiableAt_staticSphericalForm {z : SpacetimeChart}
    (h : DifferentiableAt ℝ (staticSphericalForm f) z) : DifferentiableAt ℝ f (z 𝐫) := by
  let γ : ℝ → SpacetimeChart := fun s ↦ z + (s - z 𝐫) • Pi.single 𝐫 1
  have hγ : γ (z 𝐫) = z := by simp [γ]
  have hd : DifferentiableAt ℝ (fun s ↦ staticSphericalForm f (γ s) (Pi.single 𝐭 1)
      (Pi.single 𝐭 1)) (z 𝐫) :=
    ((DifferentiableAt.comp (g := staticSphericalForm f) (z 𝐫) (by rw [hγ]; exact h)
      (by fun_prop)).clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  refine hd.neg.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  simp [γ, staticSphericalForm_apply]

/-- **The Christoffel symbols of the static spherical form are nonzero exactly where it is
nondegenerate and `f` is differentiable**; elsewhere `(g z)⁻¹` or `∂g` is the junk value `0`. -/
lemma christoffel_staticSphericalForm_ne_zero_iff {y : SpacetimeChart} :
    christoffel (staticSphericalForm f) y ≠ 0 ↔
      y 𝐫 ≠ 0 ∧ f (y 𝐫) ≠ 0 ∧ Real.sin (y 𝛉) ≠ 0 ∧ DifferentiableAt ℝ f (y 𝐫) := by
  refine ⟨fun h ↦ ?_, fun ⟨hr, hf, hθ, hd⟩ h ↦ ?_⟩
  · by_cases hi : (staticSphericalForm f y).IsInvertible
    · obtain ⟨hr, hf, hθ⟩ := (isInvertible_staticSphericalForm_iff f).1 hi
      refine ⟨hr, hf, hθ, Classical.byContradiction fun hd ↦ h ?_⟩
      exact christoffel_eq_zero_of_fderiv_eq_zero (fderiv_zero_of_not_differentiableAt
        fun hg ↦ hd (differentiableAt_of_differentiableAt_staticSphericalForm f hg))
    · exact (h (ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
        rw [christoffel_apply, ContinuousLinearMap.inverse_of_not_isInvertible hi]
        simp)).elim
  · have h1 := congrArg (fun Γ : SpacetimeChart →L[ℝ] SpacetimeChart →L[ℝ] SpacetimeChart ↦
      Γ (Pi.single 𝐫 1) (Pi.single 𝛉 1) 𝛉) h
    simp [christoffel_staticSphericalForm f hr hf hθ hd, hr] at h1

/-- A component of the Christoffel symbols that vanishes identically has vanishing derivative,
whether or not the Christoffel map is differentiable. -/
lemma fderiv_christoffel_apply_eq_zero {g : SpacetimeChart → SpacetimeChart →L[ℝ]
    SpacetimeChart →L[ℝ] ℝ} {a b : SpacetimeChart} {i : Fin 1 ⊕ Fin 3}
    (h : ∀ y, christoffel g y a b i = 0) (z v : SpacetimeChart) :
    fderiv ℝ (christoffel g) z v a b i = 0 := by
  by_cases hd : DifferentiableAt ℝ (christoffel g) z
  · have hab : DifferentiableAt ℝ (fun y ↦ christoffel g y a b) z :=
      (hd.clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const b)
    have h0 : (fun y ↦ christoffel g y a b i) = fun _ ↦ 0 := funext h
    rw [fderiv_christoffel_apply hd, fderiv_pi (differentiableAt_pi.1 hab),
      ContinuousLinearMap.pi_apply, h0]
    simp
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- **Where the Christoffel symbols of the static spherical form vanish, so does their
derivative.** Nearby, `Γ^θ_{rθ}` is either `0` or `1/r`, which stays away from `0`, so the
symbols vanish near the point or are not continuous there. -/
lemma fderiv_christoffel_staticSphericalForm_eq_zero {z : SpacetimeChart}
    (h : christoffel (staticSphericalForm f) z = 0) :
    fderiv ℝ (christoffel (staticSphericalForm f)) z = 0 := by
  by_cases hd : DifferentiableAt ℝ (christoffel (staticSphericalForm f)) z
  swap
  · exact fderiv_zero_of_not_differentiableAt hd
  have hT : ContinuousAt (fun y ↦ |christoffel (staticSphericalForm f) y (Pi.single 𝐫 1)
      (Pi.single 𝛉 1) 𝛉|) z :=
    continuous_abs.continuousAt.comp ((continuous_apply 𝛉).continuousAt.comp
      ((hd.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const))
  have h1 : ∀ᶠ y in 𝓝 z, |christoffel (staticSphericalForm f) y (Pi.single 𝐫 1)
      (Pi.single 𝛉 1) 𝛉| < (|z 𝐫| + 1)⁻¹ :=
    hT.eventually_lt continuousAt_const (by
      simp only [h, zero_apply, Pi.zero_apply, abs_zero]
      positivity)
  have h2 : ∀ᶠ y in 𝓝 z, |y 𝐫| < |z 𝐫| + 1 :=
    (continuous_abs.comp (continuous_apply 𝐫)).continuousAt.eventually_lt continuousAt_const
      (lt_add_one _)
  have he : christoffel (staticSphericalForm f) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [h1, h2] with y hy1 hy2
    by_contra hy
    obtain ⟨hr, hf, hθ, hdy⟩ := (christoffel_staticSphericalForm_ne_zero_iff f).1 hy
    have h3 : |y 𝐫|⁻¹ < (|z 𝐫| + 1)⁻¹ := by
      simpa [christoffel_staticSphericalForm f hr hf hθ hdy] using hy1
    exact lt_asymm hy2 ((inv_lt_inv₀ (abs_pos.2 hr) (by positivity)).1 h3)
  rw [he.fderiv_eq]
  simp

/-- Where the Christoffel symbols of the static spherical form vanish, its curvature does. -/
lemma riemannInChartLM_staticSphericalForm_eq_zero {z : SpacetimeChart}
    (h : christoffel (staticSphericalForm f) z = 0) (v w : SpacetimeChart) :
    riemannInChartLM (staticSphericalForm f) z v w = 0 := by
  ext u i
  simp [riemannInChartLM, h, fderiv_christoffel_staticSphericalForm_eq_zero f h]

/-- At a degenerate point of the static spherical form, or where `f` is not differentiable, the
components of the curvature read `0`. -/
lemma riemannComponent_staticSphericalForm_eq_zero {z : SpacetimeChart}
    (h : christoffel (staticSphericalForm f) z = 0) (ρ σ μ ν : Fin 1 ⊕ Fin 3) :
    riemannComponent (staticSphericalForm f) z ρ σ μ ν = 0 := by
  simp [riemannComponent, riemannInChartLM_staticSphericalForm_eq_zero f h]

/-- At a degenerate point of the static spherical form, or where `f` is not differentiable, the
Ricci tensor reads `0`. -/
lemma ricciInChart_staticSphericalForm_eq_zero {z : SpacetimeChart}
    (h : christoffel (staticSphericalForm f) z = 0) :
    ricciInChart (staticSphericalForm f) z = 0 := by
  ext v w
  simp [ricciInChart_apply, riemannInChartLM_staticSphericalForm_eq_zero f h]

/-- The Christoffel symbols vanish where `r = 0`, `f(r) = 0` or `sin θ = 0`, or where `f` is not
differentiable at `r`. -/
lemma christoffel_staticSphericalForm_eq_zero {z : SpacetimeChart}
    (h : z 𝐫 = 0 ∨ f (z 𝐫) = 0 ∨ Real.sin (z 𝛉) = 0 ∨ ¬ DifferentiableAt ℝ f (z 𝐫)) :
    christoffel (staticSphericalForm f) z = 0 := by
  by_contra hz
  obtain ⟨hr, hf, hθ, hd⟩ := (christoffel_staticSphericalForm_ne_zero_iff f).1 hz
  rcases h with h | h | h | h
  exacts [hr h, hf h, hθ h, h hd]

end Degenerate

section Table

variable {f : ℝ → ℝ} {z : SpacetimeChart} (hr : z 𝐫 ≠ 0) (hf : f (z 𝐫) ≠ 0)
  (hθ : Real.sin (z 𝛉) ≠ 0) (hd : ∀ᶠ s in 𝓝 (z 𝐫), DifferentiableAt ℝ f s)
  (hf' : DifferentiableAt ℝ (deriv f) (z 𝐫))

include hr hθ hd hf' in
/-- `R^t_{rtr} = -f''/(2f)`, also at `f(r) = 0`, where both sides are `0`. The other hypotheses
are forced: `r ≠ 0` by `StaticSphericalWitness.riemannComponent_ttrtr_origin_ne`, `sin θ ≠ 0` by
`StaticSphericalWitness.riemannComponent_ttrtr_z₀_ne`, `f` differentiable near `r` by
`StaticSphericalWitness.riemannComponent_ttrtr_jump_ne` and `f'` differentiable at `r` by
`StaticSphericalWitness.riemannComponent_ttrtr_kink_ne`. -/
lemma riemannComponent_ttrtr :
    riemannComponent (staticSphericalForm f) z 𝐭 𝐫 𝐭 𝐫 =
      -deriv (deriv f) (z 𝐫) / (2 * f (z 𝐫)) := by
  by_cases hf : f (z 𝐫) = 0
  · rw [riemannComponent_staticSphericalForm_eq_zero f
      (christoffel_staticSphericalForm_eq_zero f (.inr (.inl hf))), hf]
    simp
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_christoffel_staticSphericalForm hr hf hθ hd hf',
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, ne_eq, reduceCtorEq,
    not_false_eq_true, Pi.single_eq_of_ne, zero_mul, Pi.single_eq_same, mul_one, mul_zero, add_zero,
    zero_sub, Sum.inr.injEq, one_ne_zero, sub_zero, Fin.reduceEq, mul_neg, neg_zero, sub_self,
    zero_div, one_mul, Sum.elim_inr, Matrix.cons_val_zero, Sum.elim_inl, Matrix.cons_val_one,
    Matrix.cons_val, zero_add, Pi.sub_apply, Pi.add_apply]
  field_simp
  ring

include hr hθ hd hf' in
/-- `R^r_{ttr} = -f f''/2`, also at `f(r) = 0`, where both sides are `0`. The other hypotheses
are forced: `r ≠ 0` by `StaticSphericalWitness.riemannComponent_rttr_origin_ne`, `sin θ ≠ 0` by
`StaticSphericalWitness.riemannComponent_rttr_z₀_ne`, `f` differentiable near `r` by
`StaticSphericalWitness.riemannComponent_rttr_jump_ne` and `f'` differentiable at `r` by
`StaticSphericalWitness.riemannComponent_rttr_kink_ne`. -/
lemma riemannComponent_rttr :
    riemannComponent (staticSphericalForm f) z 𝐫 𝐭 𝐭 𝐫 =
      -(f (z 𝐫) * deriv (deriv f) (z 𝐫)) / 2 := by
  by_cases hf : f (z 𝐫) = 0
  · rw [riemannComponent_staticSphericalForm_eq_zero f
      (christoffel_staticSphericalForm_eq_zero f (.inr (.inl hf))), hf]
    simp
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_christoffel_staticSphericalForm hr hf hθ hd hf',
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, ne_eq, reduceCtorEq,
    not_false_eq_true, Pi.single_eq_of_ne, zero_mul, mul_zero, Pi.single_eq_same, mul_one, zero_add,
    sub_self, Sum.inr.injEq, one_ne_zero, Fin.reduceEq, add_zero, zero_div, neg_zero, one_mul,
    sub_zero, Sum.elim_inr, Matrix.cons_val_zero, Sum.elim_inl, Matrix.cons_val_one,
    Matrix.cons_val, zero_sub, Pi.sub_apply, Pi.add_apply, sub_neg_eq_add]
  field_simp
  ring

include hf hθ hd hf' in
/-- `R^r_{θθr} = r f'/2`, also at `r = 0`, where both sides are `0`. The other hypotheses are
forced: `f(r) ≠ 0` by `StaticSphericalWitness.riemannComponent_rthetathetar_horizon_ne`,
`sin θ ≠ 0` by `StaticSphericalWitness.riemannComponent_rthetathetar_z₀_ne`, `f` differentiable
near `r` by `StaticSphericalWitness.riemannComponent_rthetathetar_rat_ne` and `f'`
differentiable at `r` by `StaticSphericalWitness.riemannComponent_rthetathetar_ne`. -/
lemma riemannComponent_rthetathetar :
    riemannComponent (staticSphericalForm f) z 𝐫 𝛉 𝛉 𝐫 = z 𝐫 * deriv f (z 𝐫) / 2 := by
  by_cases hr : z 𝐫 = 0
  · rw [riemannComponent_staticSphericalForm_eq_zero f
      (christoffel_staticSphericalForm_eq_zero f (.inl hr)), hr]
    simp
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_christoffel_staticSphericalForm hr hf hθ hd hf',
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, ne_eq, Sum.inr.injEq, zero_ne_one,
    not_false_eq_true, Pi.single_eq_of_ne, zero_mul, reduceCtorEq, mul_zero, Pi.single_eq_same,
    add_zero, sub_self, one_ne_zero, mul_one, Fin.reduceEq, one_div, neg_zero, zero_div, one_mul,
    zero_sub, neg_add_rev, sub_zero, Sum.elim_inr, Matrix.cons_val_zero, Sum.elim_inl,
    Matrix.cons_val_one, Matrix.cons_val, mul_neg, sub_neg_eq_add, zero_add, Pi.sub_apply,
    Pi.add_apply, neg_neg]
  field_simp
  ring

include hf hd hf' in
/-- `R^r_{φφr} = r f' sin² θ/2`, also at `r = 0` and at `sin θ = 0`, where both sides are `0`.
The other hypotheses are forced: `f(r) ≠ 0` by
`StaticSphericalWitness.riemannComponent_rphiphir_horizon_ne`, `f` differentiable near `r` by
`StaticSphericalWitness.riemannComponent_rphiphir_rat_ne` and `f'` differentiable at `r` by
`StaticSphericalWitness.riemannComponent_rphiphir_ne`. -/
lemma riemannComponent_rphiphir :
    riemannComponent (staticSphericalForm f) z 𝐫 𝛗 𝛗 𝐫 =
      z 𝐫 * deriv f (z 𝐫) * Real.sin (z 𝛉) ^ 2 / 2 := by
  by_cases hr : z 𝐫 = 0
  · rw [riemannComponent_staticSphericalForm_eq_zero f
      (christoffel_staticSphericalForm_eq_zero f (.inl hr)), hr]
    simp
  by_cases hθ : Real.sin (z 𝛉) = 0
  · rw [riemannComponent_staticSphericalForm_eq_zero f
      (christoffel_staticSphericalForm_eq_zero f (.inr (.inr (.inl hθ)))), hθ]
    simp
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_christoffel_staticSphericalForm hr hf hθ hd hf',
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, ne_eq, Sum.inr.injEq, Fin.reduceEq,
    not_false_eq_true, Pi.single_eq_of_ne, zero_mul, reduceCtorEq, mul_zero, Pi.single_eq_same,
    add_zero, sub_self, one_ne_zero, mul_one, zero_div, neg_zero, one_div, one_mul, zero_sub,
    mul_neg, sub_zero, Sum.elim_inr, Matrix.cons_val_zero, Sum.elim_inl, Matrix.cons_val_one,
    Matrix.cons_val, sub_neg_eq_add, zero_add, Pi.sub_apply, Pi.add_apply]
  field_simp
  ring

/-- The symbols `Γ^ρ(e_a, e_t)` with `ρ ∈ {θ, φ}`, `a ∈ {t, ρ}` of the static spherical form vanish
at every point, degenerate or not. -/
lemma christoffel_staticSphericalForm_apply_single_t {y : SpacetimeChart}
    {a ρ : Fin 1 ⊕ Fin 3} (hρ : ρ = 𝛉 ∨ ρ = 𝛗) (ha : a = 𝐭 ∨ a = ρ) :
    christoffel (staticSphericalForm f) y (Pi.single a 1) (Pi.single 𝐭 1) ρ = 0 := by
  by_cases hy : christoffel (staticSphericalForm f) y = 0
  · simp [hy]
  obtain ⟨h1, h2, h3, h4⟩ := (christoffel_staticSphericalForm_ne_zero_iff f).1 hy
  rcases hρ with rfl | rfl <;> rcases ha with rfl | rfl <;>
    simp [christoffel_staticSphericalForm f h1 h2 h3 h4]

include hθ in
/-- **`R^θ_{ttθ} = -f f'/(2r)` asks only `sin θ ≠ 0`**, forced by
`StaticSphericalWitness.riemannComponent_thetattheta_z₀_ne`. Its derivative terms read the symbols
`Γ^θ_{θt}` and `Γ^θ_{tt}`, which vanish identically, so no regularity of `f` or `f'` enters, and
where `r = 0`, `f(r) = 0` or `f` is not differentiable both sides are `0`. -/
lemma riemannComponent_thetattheta :
    riemannComponent (staticSphericalForm f) z 𝛉 𝐭 𝐭 𝛉 =
      -(f (z 𝐫) * deriv f (z 𝐫)) / (2 * z 𝐫) := by
  by_cases hz : christoffel (staticSphericalForm f) z = 0
  · rw [riemannComponent_staticSphericalForm_eq_zero f hz]
    by_cases hr : z 𝐫 = 0
    · simp [hr]
    by_cases hf : f (z 𝐫) = 0
    · simp [hf]
    by_cases hd : DifferentiableAt ℝ f (z 𝐫)
    · exact absurd hz ((christoffel_staticSphericalForm_ne_zero_iff f).2 ⟨hr, hf, hθ, hd⟩)
    · simp [deriv_zero_of_not_differentiableAt hd]
  obtain ⟨hr, hf, -, hd⟩ := (christoffel_staticSphericalForm_ne_zero_iff f).1 hz
  have e1 := fderiv_christoffel_apply_eq_zero (fun y ↦
    christoffel_staticSphericalForm_apply_single_t (f := f) (y := y) (.inl rfl) (.inr rfl)) z
    (Pi.single 𝐭 1)
  have e2 := fderiv_christoffel_apply_eq_zero (fun y ↦
    christoffel_staticSphericalForm_apply_single_t (f := f) (y := y) (.inl rfl) (.inl rfl)) z
    (Pi.single 𝛉 1)
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Pi.sub_apply, e1, e2, christoffel_staticSphericalForm f hr hf hθ hd]
  simp only [sub_self, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.single_eq_same, ne_eq,
    reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, Sum.inr.injEq, zero_ne_one,
    mul_one, add_zero, Fin.reduceEq, zero_div, Sum.elim_inr, Matrix.cons_val_zero, Sum.elim_inl,
    Matrix.cons_val_one, Matrix.cons_val, sub_zero, zero_mul, one_mul, zero_add, zero_sub]
  field_simp

include hθ in
/-- **`R^φ_{ttφ} = -f f'/(2r)` asks only `sin θ ≠ 0`**, forced by
`StaticSphericalWitness.riemannComponent_phittphi_z₀_ne`. Its derivative terms read the symbols
`Γ^φ_{φt}` and `Γ^φ_{tt}`, which vanish identically, so no regularity of `f` or `f'` enters, and
where `r = 0`, `f(r) = 0` or `f` is not differentiable both sides are `0`. -/
lemma riemannComponent_phittphi :
    riemannComponent (staticSphericalForm f) z 𝛗 𝐭 𝐭 𝛗 =
      -(f (z 𝐫) * deriv f (z 𝐫)) / (2 * z 𝐫) := by
  by_cases hz : christoffel (staticSphericalForm f) z = 0
  · rw [riemannComponent_staticSphericalForm_eq_zero f hz]
    by_cases hr : z 𝐫 = 0
    · simp [hr]
    by_cases hf : f (z 𝐫) = 0
    · simp [hf]
    by_cases hd : DifferentiableAt ℝ f (z 𝐫)
    · exact absurd hz ((christoffel_staticSphericalForm_ne_zero_iff f).2 ⟨hr, hf, hθ, hd⟩)
    · simp [deriv_zero_of_not_differentiableAt hd]
  obtain ⟨hr, hf, -, hd⟩ := (christoffel_staticSphericalForm_ne_zero_iff f).1 hz
  have e1 := fderiv_christoffel_apply_eq_zero (fun y ↦
    christoffel_staticSphericalForm_apply_single_t (f := f) (y := y) (.inr rfl) (.inr rfl)) z
    (Pi.single 𝐭 1)
  have e2 := fderiv_christoffel_apply_eq_zero (fun y ↦
    christoffel_staticSphericalForm_apply_single_t (f := f) (y := y) (.inr rfl) (.inl rfl)) z
    (Pi.single 𝛗 1)
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Pi.sub_apply, e1, e2, christoffel_staticSphericalForm f hr hf hθ hd]
  simp only [sub_self, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.single_eq_same, ne_eq,
    reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, Sum.inr.injEq, Fin.reduceEq,
    mul_one, add_zero, zero_div, Sum.elim_inr, Matrix.cons_val_zero, Sum.elim_inl,
    Matrix.cons_val_one, Matrix.cons_val, sub_zero, zero_mul, one_mul, zero_add, zero_sub]
  field_simp

include hr hf hd hf' in
/-- `R^θ_{φθφ} = (1 - f) sin² θ`, also at `sin θ = 0`, where both sides are `0`. The other
hypotheses are forced: `r ≠ 0` by
`StaticSphericalWitness.riemannComponent_thetaphithetaphi_origin_ne`, `f(r) ≠ 0` by
`StaticSphericalWitness.riemannComponent_thetaphithetaphi_horizon_ne`, `f` differentiable near
`r` by `StaticSphericalWitness.riemannComponent_thetaphithetaphi_jump_ne` and `f'`
differentiable at `r` by `StaticSphericalWitness.riemannComponent_thetaphithetaphi_ne`. -/
lemma riemannComponent_thetaphithetaphi :
    riemannComponent (staticSphericalForm f) z 𝛉 𝛗 𝛉 𝛗 =
      (1 - f (z 𝐫)) * Real.sin (z 𝛉) ^ 2 := by
  by_cases hθ : Real.sin (z 𝛉) = 0
  · rw [riemannComponent_staticSphericalForm_eq_zero f
      (christoffel_staticSphericalForm_eq_zero f (.inr (.inr (.inl hθ)))), hθ]
    simp
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_christoffel_staticSphericalForm hr hf hθ hd hf',
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, ne_eq, Sum.inr.injEq, zero_ne_one,
    not_false_eq_true, Pi.single_eq_of_ne, zero_mul, reduceCtorEq, Fin.reduceEq, mul_zero, add_zero,
    sub_self, Pi.single_eq_same, mul_one, zero_sub, mul_neg, neg_zero, one_mul, zero_div, neg_sub,
    one_div, Sum.elim_inr, Matrix.cons_val_zero, Sum.elim_inl, Matrix.cons_val_one, sub_neg_eq_add,
    zero_add, Matrix.cons_val, sub_zero, Pi.sub_apply, Pi.add_apply]
  field_simp
  ring

include hr hf hθ hd hf'

/-- The Ricci tensor of the static spherical form: `R_tt = (f/2)(f'' + 2f'/r)`,
`R_rr = -(f'' + 2f'/r)/(2f)`, `R_θθ = 1 - f - r f'`, `R_φφ = sin² θ R_θθ`, and the off-diagonal
components vanish. -/
lemma ricciInChart_staticSphericalForm (v w : SpacetimeChart) :
    ricciInChart (staticSphericalForm f) z v w =
      f (z 𝐫) / 2 * (deriv (deriv f) (z 𝐫) + 2 * deriv f (z 𝐫) / z 𝐫) * (v 𝐭 * w 𝐭) -
        (deriv (deriv f) (z 𝐫) + 2 * deriv f (z 𝐫) / z 𝐫) / (2 * f (z 𝐫)) * (v 𝐫 * w 𝐫) +
        (1 - f (z 𝐫) - z 𝐫 * deriv f (z 𝐫)) *
          (v 𝛉 * w 𝛉 + Real.sin (z 𝛉) ^ 2 * (v 𝛗 * w 𝛗)) := by
  rw [ricciInChart_apply, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 1 ⊕ Fin 3)),
    Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three, riemannInChartLM,
    LinearMap.coe_mk, AddHom.coe_mk, fderiv_christoffel_staticSphericalForm hr hf hθ hd hf',
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, ne_eq, reduceCtorEq,
    not_false_eq_true, Pi.single_eq_of_ne, zero_mul, sub_self, neg_zero, Pi.single_eq_same, one_mul,
    add_zero, mul_zero, sub_zero, zero_div, Sum.elim_inr, Matrix.cons_val_zero, Sum.elim_inl,
    Matrix.cons_val_one, Matrix.cons_val, zero_add, Pi.sub_apply, Pi.add_apply, zero_sub,
    Sum.inr.injEq, one_ne_zero, Fin.reduceEq, mul_neg, sub_neg_eq_add, zero_ne_one, neg_sub]
  field_simp
  ring_nf
  simp only [Real.cos_sq']
  ring

/-- **The vacuum equations with a cosmological constant.** The static spherical form has
`Ric = Λ g` at a regular point exactly when `r f' + f = 1 - Λ r²` and `r f'' + 2 f' = -2Λ r`.
Beyond O'Neill's derivation of Schwarzschild (Chapter 13, `Λ = 0`, a smooth `f`): an equivalence,
pointwise, with `Λ`, for `f` differentiable near `r` with `f'` differentiable at `r`. -/
lemma ricciInChart_staticSphericalForm_eq_smul_iff (Λ : ℝ) :
    ricciInChart (staticSphericalForm f) z = Λ • staticSphericalForm f z ↔
      z 𝐫 * deriv f (z 𝐫) + f (z 𝐫) = 1 - Λ * z 𝐫 ^ 2 ∧
        z 𝐫 * deriv (deriv f) (z 𝐫) + 2 * deriv f (z 𝐫) = -(2 * Λ * z 𝐫) := by
  have hR := ricciInChart_staticSphericalForm hr hf hθ hd hf'
  have hrX : z 𝐫 * (deriv (deriv f) (z 𝐫) + 2 * deriv f (z 𝐫) / z 𝐫) =
      z 𝐫 * deriv (deriv f) (z 𝐫) + 2 * deriv f (z 𝐫) := by
    field_simp
  constructor
  · intro h
    have h1 := congrArg (fun B : SpacetimeChart →L[ℝ] SpacetimeChart →L[ℝ] ℝ ↦
      B (Pi.single 𝛉 1) (Pi.single 𝛉 1)) h
    have h2 := congrArg (fun B : SpacetimeChart →L[ℝ] SpacetimeChart →L[ℝ] ℝ ↦
      B (Pi.single 𝐭 1) (Pi.single 𝐭 1)) h
    simp only [hR, smul_apply, staticSphericalForm_apply] at h1 h2
    simp at h1 h2
    have hX : deriv (deriv f) (z 𝐫) + 2 * deriv f (z 𝐫) / z 𝐫 = -(2 * Λ) :=
      mul_left_cancel₀ hf (by linarith)
    refine ⟨by linarith, ?_⟩
    rw [← hrX, hX]
    ring
  · rintro ⟨h1, h2⟩
    have hX : deriv (deriv f) (z 𝐫) + 2 * deriv f (z 𝐫) / z 𝐫 = -(2 * Λ) := by
      refine mul_left_cancel₀ hr ?_
      rw [hrX, h2]
      ring
    have hY : 1 - f (z 𝐫) - z 𝐫 * deriv f (z 𝐫) = Λ * z 𝐫 ^ 2 := by linarith
    ext v w
    rw [hR, hX, hY, smul_apply, smul_apply,
      staticSphericalForm_apply, smul_eq_mul]
    field_simp
    ring

end Table

end

end PseudoRiemannian
