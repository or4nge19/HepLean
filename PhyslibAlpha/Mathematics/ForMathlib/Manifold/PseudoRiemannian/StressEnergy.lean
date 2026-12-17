/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.LocallyConstant
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.Scalar
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Einstein
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hessian
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian.Function
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.VectorValued

/-!
# Stress-energy tensors of perfect fluids, dust and scalar fields

A stress-energy tensor is a field of continuous bilinear forms, of the same type as `ricci` and
`einsteinTensor`, so `PseudoRiemannian.SatisfiesEinstein I M Λ κ T` applies to it directly.

## i. Overview

This
file defines

* a perfect fluid `T = (ρ + p) U♭ ⊗ U♭ + p g`, with energy density `ρ`, pressure `p`, velocity
  `U` and `U♭ = ⟪U, ·⟫`;
* dust, the pressureless fluid `T = ρ U♭ ⊗ U♭`;
* a scalar field `T = dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g` with potential `V`,

and computes their divergences. For a metric connection
`div T = ((ρ + p) ∇_U U + grad p + U(p) U)♭ + (U(ρ) + (ρ + p) div U) U♭` for a perfect fluid, so
`div T = 0` splits into the energy equation `U(ρ) + (ρ + p) div U = 0` and the relativistic Euler
equation `(ρ + p) ∇_U U = -(grad p + U(p) U)`; conserved dust has `div (ρ U) = 0` and moves on
geodesics where `ρ ≠ 0`. A scalar field has
`div T = (div grad φ - V'(φ)) dφ - dφ(Torsion(∇φ, ·))`. Where the contraction vanishes,
conservation is equivalent to Klein–Gordon or `dφ = 0`. For the Levi-Civita connection the
contraction vanishes and `div grad φ = □φ`. Every solution of Einstein's equation with
`κ ≠ 0` has divergence-free `T`, so these equations of motion hold for its solutions.

* `PseudoRiemannian.perfectFluid`: `T = (ρ + p) U♭ ⊗ U♭ + p g` (O'Neill, Definition 12.4).
* `PseudoRiemannian.dust`: `T = ρ U♭ ⊗ U♭` (O'Neill, p. 351, without his `ρ > 0`).
* `PseudoRiemannian.scalarFieldStress`: `T = dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g`.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`.

The formulas are those of O'Neill's mostly-plus signature `(-, +, …, +)`, index one, with unit
velocity `⟪U, U⟫ = -1`, so that the comoving observer measures `T(U, U) = ρ`; a metric that is
Lorentzian in the sense of `PseudoRiemannian.IsLorentzian`, coindex one, enters them as `-g`
(`PseudoRiemannian.negMetric`). No statement assumes the index: every identity holds for any
nondegenerate metric and any field `U` with `⟪U, U⟫ = -1`.
`CovariantDerivative.divergenceBilin` contracts the derivative with the second slot, and
`□ = PseudoRiemannian.laplacian` is `div grad` (O'Neill, Definition 3.50), the d'Alembertian
of a Lorentzian metric.

**Implementation notes**

The pointwise formulas use differentiability of `ρ`, `p`, `U` and of `V` at `φ x`, and two
derivatives of `φ` at the point. At a critical point the scalar conservation law vanishes
identically. For a continuous metric connection with vanishing torsion contraction,
conservation recovers the field equation throughout every nonconstant component.
For any continuous metric connection the balance law includes the torsion term.

## ii. Key results

* `PseudoRiemannian.perfectFluid_apply_self`, `perfectFluid_apply_of_inner_eq_zero`,
  `metricTrace_perfectFluid`, `metricTrace_scalarFieldStress`: `T(U, U) = ρ`, isotropic pressure,
  `tr_g T = (n - 1) p - ρ` and `(1 - n / 2) ⟪∇φ, ∇φ⟫ - n V(φ)`.
* `CovariantDerivative.IsPseudoMetricCompatible.divergenceBilin_perfectFluid`,
  `divergenceBilin_perfectFluid_eq_zero_iff`: the energy and relativistic Euler equations
  (O'Neill, Proposition 12.5).
* `CovariantDerivative.IsPseudoMetricCompatible.divergenceBilin_dust_eq_zero_iff`,
  `cov_self_eq_zero_of_divergenceBilin_dust_eq_zero`: dust moves on geodesics.
* `CovariantDerivative.IsPseudoMetricCompatible.divergenceBilin_scalarFieldStress`,
  `divergenceBilin_scalarFieldStress_eq_zero`, `divergenceBilin_scalarFieldStress_eq_zero_iff`:
  `div T = (div grad φ - V'(φ)) dφ` when `dφ(Torsion(∇φ, ·))` vanishes. The exact correction
  for every metric connection is in `divergenceBilin_scalarFieldStress_sub_torsion`.
* `IsPseudoMetricCompatible.kleinGordon_iff_divergenceBilin_scalarFieldStress` gives
  the balance law with torsion. When the contraction vanishes,
  `kleinGordon_iff_divergenceBilin_scalarFieldStress_eq_zero` recovers the field equation
  from conservation and a test of `V'` on each constant component.
* `PseudoRiemannian.SatisfiesEinstein.energy_and_euler_of_perfectFluid`,
  `continuity_and_geodesic_of_dust`, `cov_self_eq_zero_of_dust`,
  `kleinGordon_of_scalarFieldStress`: the equations of motion of Einstein's equation.

## iii. Table of contents

- A. Stress-energy tensors of perfect fluids, dust and scalar fields

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 12.
* Robert M. Wald, *General Relativity*, University of Chicago Press (1984).
* Stephen W. Hawking and George F. R. Ellis, *The Large Scale Structure of Space-Time*,
  Cambridge University Press (1973).
-/

/-!
## A. Stress-energy tensors of perfect fluids, dust and scalar fields
-/

public section

open Bundle FiberBundle Filter
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

@[expose] public section

/-- The _stress-energy tensor of a perfect fluid_ `T = (ρ + p) U♭ ⊗ U♭ + p g` (O'Neill,
Definition 12.4), with energy density `ρ`, pressure `p` and velocity `U`, where `U♭ = ⟪U, ·⟫`. For
a unit timelike `U` (`⟪U, U⟫ = -1`) it gives `T(U, U) = ρ`. -/
noncomputable def perfectFluid (ρ p : M → ℝ) (U : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ρ x + p x) • (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (U x)).smulRight
      (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (U x)) +
    (p x • PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

/-- _Dust_: the pressureless perfect fluid `T = ρ U♭ ⊗ U♭`. -/
noncomputable def dust (ρ : M → ℝ) (U : Π x : M, TangentSpace I x) :
    Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  perfectFluid ρ 0 U

variable [FiniteDimensional ℝ E] (I) in
/-- The _stress-energy tensor of a scalar field_ `φ` with potential `V`:
`T = dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g`. In this library's signature (timelike means `⟪v, v⟫ > 0`)
the energy density on a unit timelike `n` is `½ (dφ n)² + ½ |dφ|²_⊥ - V(φ)`, so `V` is minus the
physical potential energy: the dominant energy condition `scalarFieldStress_nonneg` asks `V ≤ 0`. -/
noncomputable def scalarFieldStress (φ : M → ℝ) (V : ℝ → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (mvfderiv I φ x).smulRight (mvfderiv I φ x) -
    ((pseudoInner ℝ (gradient I φ x) (gradient I φ x) / 2 + V (φ x)) •
      PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

end

section PerfectFluid

variable {ρ p : M → ℝ} {U : Π x : M, TangentSpace I x} {x : M}

/-- Evaluation: `T(u, v) = (ρ + p) ⟪U, u⟫ ⟪U, v⟫ + p ⟪u, v⟫`. -/
@[simp]
lemma perfectFluid_apply (u v : TangentSpace I x) :
    perfectFluid ρ p U x u v =
      (ρ x + p x) * (pseudoInner ℝ (U x) u * pseudoInner ℝ (U x) v) + p x * pseudoInner ℝ u v := by
  have h := PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) u v
  simp only [perfectFluid, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, PseudoInnerProductSpace.pseudoInnerSL_apply]
  rw [← h]

/-- A perfect fluid is a symmetric bilinear form. -/
lemma perfectFluid_apply_comm (u v : TangentSpace I x) :
    perfectFluid ρ p U x u v = perfectFluid ρ p U x v u := by
  rw [perfectFluid_apply, perfectFluid_apply, real_pseudoInner_comm v u]
  ring

/-- The comoving observer measures the energy density: `T(U, U) = ρ` for unit timelike
`U`. -/
lemma perfectFluid_apply_self (hU : pseudoInner ℝ (U x) (U x) = -1) :
    perfectFluid ρ p U x (U x) (U x) = ρ x := by
  rw [perfectFluid_apply, hU]
  ring

/-- The pressure is isotropic in the rest frame: `T(u, ·) = p ⟪u, ·⟫` for `u ⟂ U`. -/
lemma perfectFluid_apply_of_inner_eq_zero {u : TangentSpace I x} (hu : pseudoInner ℝ (U x) u = 0)
    (v : TangentSpace I x) : perfectFluid ρ p U x u v = p x * pseudoInner ℝ u v := by
  rw [perfectFluid_apply, hu]
  ring

/-- The trace of a perfect fluid with unit timelike velocity is `(n - 1) p - ρ`; in
dimension four, `3p - ρ`. -/
lemma metricTrace_perfectFluid [FiniteDimensional ℝ E] (hU : pseudoInner ℝ (U x) (U x) = -1) :
    PseudoInnerProductSpace.metricTrace (perfectFluid ρ p U x) =
      ((Module.finrank ℝ E : ℝ) - 1) * p x - ρ x := by
  rw [perfectFluid, PseudoInnerProductSpace.metricTrace_add,
    PseudoInnerProductSpace.metricTrace_smul, PseudoInnerProductSpace.metricTrace_smul,
    PseudoInnerProductSpace.metricTrace_pseudoInnerSL,
      PseudoInnerProductSpace.metricTrace_smulRight,
    PseudoInnerProductSpace.sharpL_pseudoInnerSL, PseudoInnerProductSpace.pseudoInnerSL_apply, hU]
  change _ + _ * (Module.finrank ℝ E : ℝ) = _
  ring

/-- Evaluation: `T(u, v) = ρ ⟪U, u⟫ ⟪U, v⟫`. -/
@[simp]
lemma dust_apply (u v : TangentSpace I x) :
    dust ρ U x u v = ρ x * (pseudoInner ℝ (U x) u * pseudoInner ℝ (U x) v) := by
  rw [dust, perfectFluid_apply]
  simp

end PerfectFluid

section ScalarField

variable [FiniteDimensional ℝ E] {φ : M → ℝ} {V : ℝ → ℝ} {x : M}

/-- Evaluation: `T(u, v) = dφ(u) dφ(v) - (½ ⟪∇φ, ∇φ⟫ + V(φ)) ⟪u, v⟫`. -/
@[simp]
lemma scalarFieldStress_apply (u v : TangentSpace I x) :
    scalarFieldStress I φ V x u v = mvfderiv I φ x u * mvfderiv I φ x v -
      (pseudoInner ℝ (gradient I φ x) (gradient I φ x) / 2 + V (φ x)) * pseudoInner ℝ u v := by
  have h := PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) u v
  simp only [scalarFieldStress, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  rw [← h]

/-- A scalar-field stress-energy tensor is a symmetric bilinear form. -/
lemma scalarFieldStress_apply_comm (u v : TangentSpace I x) :
    scalarFieldStress I φ V x u v = scalarFieldStress I φ V x v u := by
  rw [scalarFieldStress_apply, scalarFieldStress_apply, real_pseudoInner_comm v u]
  ring

/-- The trace of a scalar-field stress-energy tensor is `(1 - n / 2) ⟪∇φ, ∇φ⟫ - n V(φ)`. -/
lemma metricTrace_scalarFieldStress :
    PseudoInnerProductSpace.metricTrace (scalarFieldStress I φ V x) =
      (1 - (Module.finrank ℝ E : ℝ) / 2) * pseudoInner ℝ (gradient I φ x) (gradient I φ x) -
        (Module.finrank ℝ E : ℝ) * V (φ x) := by
  rw [scalarFieldStress, PseudoInnerProductSpace.metricTrace_sub,
    PseudoInnerProductSpace.metricTrace_smul, PseudoInnerProductSpace.metricTrace_pseudoInnerSL,
    PseudoInnerProductSpace.metricTrace_smulRight, ← gradient, inner_gradient_left]
  change _ - _ * (Module.finrank ℝ E : ℝ) = _
  ring

end ScalarField

end PseudoRiemannian

namespace CovariantDerivative

open PseudoRiemannian

section Conservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

section PerfectFluid

variable {ρ p : M → ℝ} {U : Π x : M, TangentSpace I x} {x : M}

/-- The divergence of a perfect fluid, for a metric connection in every signature:
`div T = ((ρ + p) ∇_U U + grad p + U(p) U)♭ + (U(ρ) + (ρ + p) div U) U♭`. No normalization of
`U` is used; for unit timelike `U` the two terms are the components along `U^⟂` and `U`. -/
lemma IsPseudoMetricCompatible.divergenceBilin_perfectFluid (hcov : cov.IsPseudoMetricCompatible)
    (hρ : MDiffAt ρ x) (hp : MDiffAt p x) (hU : MDiffAt (T% U) x) :
    cov.divergenceBilin (perfectFluid ρ p U) x =
      PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ)
          ((ρ x + p x) • cov U x (U x) + gradient I p x + mvfderiv I p x (U x) • U x) +
        (mvfderiv I ρ x (U x) + (ρ x + p x) * cov.divergence U x) •
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (U x) := by
  have hK := hU.pseudoInnerSL_bundle.smulRight_bundle hU.pseudoInnerSL_bundle
  have hρp : MDiffAt (ρ + p) x := hρ.add hp
  have hT : perfectFluid ρ p U = (ρ + p) • (fun y ↦
      (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (U y)).smulRight
        (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (U y))) +
      p • fun y ↦ (PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := rfl
  rw [hT, divergenceBilin_add (hρp.smul_section hK)
    (hp.smul_section (mdifferentiableAt_pseudoInnerSL x))]
  ext v
  have hg := hcov.divergenceBilin_smul_pseudoInnerSL hp
  have hpg : (fun y ↦ p y • PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
    TangentSpace I y)) =
      p • fun y ↦ (PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := rfl
  rw [hpg] at hg
  rw [add_apply, divergenceBilin_smul hρp hK, hcov.divergenceBilin_flat_smulRight_flat hU hU, hg]
  simp only [Pi.add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    add_apply, PseudoInnerProductSpace.pseudoInnerSL_apply, inner_gradient_right, mvfderiv_add hρ
      hp,
    pseudoInner_add_left, real_pseudoInner_smul_left,
    inner_gradient_left]
  ring

/-- Conservation of a perfect fluid is the energy equation and the relativistic Euler
equation (O'Neill, Proposition 12.5): for unit timelike `U`, `div T = 0` if and only if
`U(ρ) + (ρ + p) div U = 0` and `(ρ + p) ∇_U U = -(grad p + U(p) U)`, the pressure gradient
projected orthogonally to `U`. -/
lemma IsPseudoMetricCompatible.divergenceBilin_perfectFluid_eq_zero_iff
    (hcov : cov.IsPseudoMetricCompatible) (hρ : MDiffAt ρ x) (hp : MDiffAt p x)
    (hU : MDiffAt (T% U) x) (hUU : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (U y) (U y) = -1) :
    cov.divergenceBilin (perfectFluid ρ p U) x = 0 ↔
      mvfderiv I ρ x (U x) + (ρ x + p x) * cov.divergence U x = 0 ∧
        (ρ x + p x) • cov U x (U x) = -(gradient I p x + mvfderiv I p x (U x) • U x) := by
  have hU1 : pseudoInner ℝ (U x) (U x) = -1 := hUU.self_of_nhds
  have hacc := hcov.inner_cov_self_eq_zero hU hUU (U x)
  have hAU : pseudoInner ℝ ((ρ x + p x) • cov U x (U x) + gradient I p x +
      mvfderiv I p x (U x) • U x) (U x) = 0 := by
    simp only [pseudoInner_add_left,
      real_pseudoInner_smul_left, hacc, inner_gradient_left, hU1]
    ring
  rw [hcov.divergenceBilin_perfectFluid hρ hp hU]
  constructor
  · intro h
    have h1 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (U x)) h
    simp only [add_apply, smul_apply, smul_eq_mul, PseudoInnerProductSpace.pseudoInnerSL_apply, hAU,
      hU1, zero_apply] at h1
    have he : mvfderiv I ρ x (U x) + (ρ x + p x) * cov.divergence U x = 0 := by linarith
    refine ⟨he, ?_⟩
    rw [he, zero_smul, add_zero] at h
    have hA : (ρ x + p x) • cov U x (U x) + gradient I p x + mvfderiv I p x (U x) • U x = 0 :=
      PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ by
        simpa only [PseudoInnerProductSpace.pseudoInnerSL_apply, zero_apply] using
          congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L w) h
    rw [eq_neg_iff_add_eq_zero, ← add_assoc]
    exact hA
  · rintro ⟨he, hE⟩
    rw [he, zero_smul, add_zero, add_assoc, hE, neg_add_cancel, map_zero]

/-- Conservation of dust is conservation of mass and geodesic flow: for unit timelike `U`,
`div T = 0` if and only if `div (ρ U) = 0` and `ρ ∇_U U = 0`. -/
lemma IsPseudoMetricCompatible.divergenceBilin_dust_eq_zero_iff
    (hcov : cov.IsPseudoMetricCompatible)
    (hρ : MDiffAt ρ x) (hU : MDiffAt (T% U) x) (hUU : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (U y) (U y) = -1) :
    cov.divergenceBilin (dust ρ U) x = 0 ↔
      cov.divergence (ρ • U) x = 0 ∧ ρ x • cov U x (U x) = 0 := by
  rw [dust,
    hcov.divergenceBilin_perfectFluid_eq_zero_iff (p := 0) hρ mdifferentiableAt_const hU hUU,
    cov.divergence_smul hU hρ]
  simp only [Pi.zero_apply, add_zero, gradient_zero, mvfderiv_zero, zero_apply, zero_smul,
    neg_zero]
  rw [add_comm (mvfderiv I ρ x (U x))]

/-- Dust moves on geodesics where it has mass: a conserved dust has `∇_U U = 0` wherever
`ρ ≠ 0`. -/
lemma IsPseudoMetricCompatible.cov_self_eq_zero_of_divergenceBilin_dust_eq_zero
    (hcov : cov.IsPseudoMetricCompatible) (hρ : MDiffAt ρ x) (hU : MDiffAt (T% U) x)
    (hUU : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (U y) (U y) = -1)
    (h : cov.divergenceBilin (dust ρ U) x = 0) (hρ0 : ρ x ≠ 0) : cov U x (U x) = 0 :=
  (smul_eq_zero.1 ((hcov.divergenceBilin_dust_eq_zero_iff hρ hU hUU).1 h).2).resolve_left hρ0

end PerfectFluid

section ScalarField

variable [IsManifold I 2 M] {φ : M → ℝ} {V : ℝ → ℝ} {x : M}

/-- The torsion correction to the divergence of a scalar stress tensor is the
contraction of torsion with the gradient and the differential, in any signature.
It comes from the antisymmetric part of the Hessian. -/
lemma IsPseudoMetricCompatible.divergenceBilin_scalarFieldStress_sub_torsion
    (hcov : cov.IsPseudoMetricCompatible)
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (hV : DifferentiableAt ℝ V (φ x)) :
    cov.divergenceBilin (scalarFieldStress I φ V) x =
      (cov.divergence (gradient I φ) x - deriv V (φ x)) • mvfderiv I φ x -
        (mvfderiv I φ x).comp (cov.torsion x (gradient I φ x)) := by
  have hgrad := hφ.mdifferentiableAt_gradient
  have hdφ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (mvfderiv I φ y)) x :=
    (contMDiffAt_trivial (n := 1) hφ).mdifferentiableAt one_ne_zero
  have hK := hdφ.smulRight_bundle hdφ
  have hφ1 : MDiffAt φ x := hφ.mdifferentiableAt two_ne_zero
  have ha : MDiffAt (fun y ↦ pseudoInner ℝ (gradient I φ y) (gradient I φ y)) x :=
    hgrad.pseudoInner_bundle hgrad
  have hhalf : DifferentiableAt ℝ (fun t : ℝ ↦ t / 2)
      (pseudoInner ℝ (gradient I φ x) (gradient I φ x)) :=
    differentiableAt_id.div_const 2
  have ha2 : MDiffAt (fun y ↦ pseudoInner ℝ (gradient I φ y) (gradient I φ y) / 2) x :=
    DifferentiableAt.comp_mdifferentiableAt
      (f := fun y ↦ pseudoInner ℝ (gradient I φ y) (gradient I φ y)) hhalf ha
  have hVφ : MDiffAt (fun y ↦ V (φ y)) x := hV.comp_mdifferentiableAt hφ1
  set f : M → ℝ := fun y ↦ pseudoInner ℝ (gradient I φ y) (gradient I φ y) / 2 + V (φ y) with hfdef
  have hf : MDiffAt f x := ha2.add hVφ
  have hT : scalarFieldStress I φ V = (fun y ↦ (mvfderiv I φ y).smulRight (mvfderiv I φ y)) -
      f • fun y ↦ (PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := rfl
  have hdiv := hcov.divergenceBilin_smul_pseudoInnerSL hf
  have hfg : (fun y ↦ f y • PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
    TangentSpace I y)) =
      f • fun y ↦ (PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := rfl
  rw [hfg] at hdiv
  have hflat : (fun y ↦ (mvfderiv I φ y).smulRight (mvfderiv I φ y)) = fun y ↦
      (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (gradient I φ y)).smulRight
        (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (gradient I φ y)) := by
    funext y
    rw [pseudoInnerSL_gradient]
  rw [hT, divergenceBilin_sub hK (hf.smul_section (mdifferentiableAt_pseudoInnerSL x)), hdiv]
  ext v
  rw [sub_apply, hflat, hcov.divergenceBilin_flat_smulRight_flat hgrad hgrad]
  have hskew := cov.hessian_trivial_sub_hessian_trivial hφ (gradient I φ x) v
  rw [hcov.hessian_eq_inner_cov_gradient hφ, hcov.hessian_eq_inner_cov_gradient hφ] at hskew
  have hda := hcov.mvfderiv_inner_eq (fun _ ↦ v) hgrad hgrad
  beta_reduce at hda
  have h2 := mvfderiv_comp_apply_eq_deriv_mul (g := fun t : ℝ ↦ t / 2)
    (f := fun y ↦ pseudoInner ℝ (gradient I φ y) (gradient I φ y)) hhalf ha v
  beta_reduce at h2
  have hV2 := mvfderiv_comp_apply_eq_deriv_mul hV hφ1 v
  have hdf : mvfderiv I f x v =
      mvfderiv I (fun y ↦ pseudoInner ℝ (gradient I φ y) (gradient I φ y) / 2) x v +
      mvfderiv I (fun y ↦ V (φ y)) x v := by
    rw [hfdef, mvfderiv_fun_add ha2 hVφ, add_apply]
  have hd2 : deriv (fun t : ℝ ↦ t / 2)
      (pseudoInner ℝ (gradient I φ x) (gradient I φ x)) = 1 / 2 := by
    simp
  rw [hdf, h2, hV2, hda, hd2,
    real_pseudoInner_comm (cov (gradient I φ) x v) (gradient I φ x),
    sub_apply, ContinuousLinearMap.comp_apply, eq_add_of_sub_eq hskew,
    inner_gradient_left, smul_apply, smul_eq_mul]
  ring

/-- The usual scalar-field divergence formula needs only the indicated contraction
of torsion to vanish at the point. -/
lemma IsPseudoMetricCompatible.divergenceBilin_scalarFieldStress
    (hcov : cov.IsPseudoMetricCompatible)
    (ht : ∀ v, mvfderiv I φ x (cov.torsion x (gradient I φ x) v) = 0)
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (hV : DifferentiableAt ℝ V (φ x)) :
    cov.divergenceBilin (scalarFieldStress I φ V) x =
      (cov.divergence (gradient I φ) x - deriv V (φ x)) • mvfderiv I φ x := by
  rw [hcov.divergenceBilin_scalarFieldStress_sub_torsion hφ hV, sub_eq_self]
  ext v
  exact ht v

/-- Where the torsion contraction vanishes, `div grad φ = V'(φ)` gives `div T = 0`. -/
lemma IsPseudoMetricCompatible.divergenceBilin_scalarFieldStress_eq_zero
    (hcov : cov.IsPseudoMetricCompatible)
    (ht : ∀ v, mvfderiv I φ x (cov.torsion x (gradient I φ x) v) = 0)
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x)
    (hV : DifferentiableAt ℝ V (φ x)) (hKG : cov.divergence (gradient I φ) x = deriv V (φ x)) :
    cov.divergenceBilin (scalarFieldStress I φ V) x = 0 := by
  rw [hcov.divergenceBilin_scalarFieldStress ht hφ hV, hKG, sub_self, zero_smul]

/-- At each point where the torsion contraction vanishes, stress conservation
is equivalent to the Klein–Gordon equation or criticality of the scalar field.
For the zero field and the identity potential the stress tensor vanishes
while the two sides of the field equation are zero and one. -/
lemma IsPseudoMetricCompatible.divergenceBilin_scalarFieldStress_eq_zero_iff
    (hcov : cov.IsPseudoMetricCompatible)
    (ht : ∀ v, mvfderiv I φ x (cov.torsion x (gradient I φ x) v) = 0)
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x)
    (hV : DifferentiableAt ℝ V (φ x)) :
    cov.divergenceBilin (scalarFieldStress I φ V) x = 0 ↔
      cov.divergence (gradient I φ) x = deriv V (φ x) ∨ mvfderiv I φ x = 0 := by
  rw [hcov.divergenceBilin_scalarFieldStress ht hφ hV, smul_eq_zero, sub_eq_zero]

omit [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] [IsManifold I 2 M] in
private lemma divergence_gradient_eq_zero_of_eventuallyEq_const {c : ℝ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (h : φ =ᶠ[𝓝 x] fun _ ↦ c) : cov.divergence (gradient I φ) x = 0 := by
  apply cov.divergence_eq_zero_of_eventuallyEq_zero
  filter_upwards [h.eventuallyEq_nhds] with z hz
  exact gradient_eq_zero_iff.mpr (hz.mvfderiv_eq.trans (mvfderiv_const _))

/-- If the field equation fails under the stress balance law, the field is constant on
the entire connected component. The level set of `(φ, div grad φ)` through a failure
is closed by continuity and open by the scalar path estimate. -/
lemma IsPseudoMetricCompatible.eqOn_connectedComponent_of_not_kleinGordon
    (hcov : cov.IsPseudoMetricCompatible)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hV : ∀ y, DifferentiableAt ℝ V (φ y))
    (hc : Continuous (cov.divergence (gradient I φ)))
    (hT : ∀ y, cov.divergenceBilin (scalarFieldStress I φ V) y =
      -(mvfderiv I φ y).comp (cov.torsion y (gradient I φ y)))
    (hx : cov.divergence (gradient I φ) x ≠ deriv V (φ x)) :
    Set.EqOn φ (fun _ ↦ φ x) (connectedComponent x) := by
  let L := cov.divergence (gradient I φ)
  have hd (y : M) (hy : L y ≠ deriv V (φ y)) : mfderiv I 𝓘(ℝ) φ y = 0 := by
    have he := hT y
    rw [hcov.divergenceBilin_scalarFieldStress_sub_torsion (hφ y) (hV y), sub_eq_neg_self,
      smul_eq_zero, sub_eq_zero] at he
    exact mvfderiv_eq_zero_iff.mp (he.resolve_left hy)
  have hloc (y : M) (hy : L y ≠ deriv V (φ y)) : φ =ᶠ[𝓝 y] fun _ ↦ φ y :=
    eventuallyEq_of_mfderiv_eq_zero_of_deriv_ne
      (.of_forall (hφ.mdifferentiable two_ne_zero)) (.of_forall hV)
      hc.continuousAt (.of_forall hd) hy
  have hz : L x = 0 := divergence_gradient_eq_zero_of_eventuallyEq_const cov (hloc x hx)
  have hcl : IsClopen {y | L y = 0 ∧ φ y = φ x} := by
    refine ⟨(isClosed_eq hc continuous_const).inter
      (isClosed_eq hφ.continuous continuous_const), isOpen_iff_mem_nhds.mpr ?_⟩
    rintro y ⟨hy, hval⟩
    have he := hloc y (by rw [hy, hval, ← hz]; exact hx)
    filter_upwards [he.eventuallyEq_nhds] with z hzy
    exact ⟨divergence_gradient_eq_zero_of_eventuallyEq_const cov hzy,
      hzy.self_of_nhds.trans hval⟩
  have hs := isPreconnected_connectedComponent.subset_isClopen hcl
    ⟨x, mem_connectedComponent, hz, rfl⟩
  exact fun _ hy ↦ (hs hy).2

/-- For any continuous metric connection the scalar equation is equivalent to stress
balance with the torsion term and criticality of the potential on constant components.
Differentiability of the potential at attained values suffices. -/
lemma IsPseudoMetricCompatible.kleinGordon_iff_divergenceBilin_scalarFieldStress
    [ContMDiffCovariantDerivative cov 0] (hcov : cov.IsPseudoMetricCompatible)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hV : ∀ y, DifferentiableAt ℝ V (φ y)) :
    (∀ y, cov.divergence (gradient I φ) y = deriv V (φ y)) ↔
      (∀ y, cov.divergenceBilin (scalarFieldStress I φ V) y =
        -(mvfderiv I φ y).comp (cov.torsion y (gradient I φ y))) ∧
        ∀ y, Set.EqOn φ (fun _ ↦ φ y) (connectedComponent y) → HasDerivAt V 0 (φ y) := by
  have := I.locallyPathConnectedSpace
  have := ChartedSpace.locallyConnectedSpace H M
  have hzero (y : M) (hy : Set.EqOn φ (fun _ ↦ φ y) (connectedComponent y)) :
      cov.divergence (gradient I φ) y = 0 := by
    apply divergence_gradient_eq_zero_of_eventuallyEq_const (c := φ y)
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))]
      with z hz using hy hz
  constructor
  · intro h
    refine ⟨fun y ↦ ?_, fun y hy ↦
      (hV y).hasDerivAt.congr_deriv ((h y).symm.trans (hzero y hy))⟩
    rw [hcov.divergenceBilin_scalarFieldStress_sub_torsion (hφ y) (hV y), h y,
      sub_self, zero_smul, zero_sub]
  · rintro ⟨hT, hcrit⟩ y
    have : IsContMDiffPseudoRiemannianBundle I (0 + 1) E (TangentSpace I : M → Type _) := by
      rw [zero_add]; infer_instance
    have hc := contMDiff_zero_iff.mp (cov.contMDiff_divergence_gradient (n := 0) hφ)
    by_contra hn
    have hy := hcov.eqOn_connectedComponent_of_not_kleinGordon hφ hV hc hT hn
    exact hn ((hzero y hy).trans (hcrit y hy).deriv.symm)

/-- With vanishing torsion contraction only constant components require a separate
test beyond stress conservation. In particular this applies to Levi-Civita connections. -/
lemma IsPseudoMetricCompatible.kleinGordon_iff_divergenceBilin_scalarFieldStress_eq_zero
    [ContMDiffCovariantDerivative cov 0] (hcov : cov.IsPseudoMetricCompatible)
    (ht : ∀ y v, mvfderiv I φ y (cov.torsion y (gradient I φ y) v) = 0)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hV : ∀ y, DifferentiableAt ℝ V (φ y)) :
    (∀ y, cov.divergence (gradient I φ) y = deriv V (φ y)) ↔
      (∀ y, cov.divergenceBilin (scalarFieldStress I φ V) y = 0) ∧
        ∀ y, Set.EqOn φ (fun _ ↦ φ y) (connectedComponent y) → HasDerivAt V 0 (φ y) := by
  have hz (y : M) : (mvfderiv I φ y).comp (cov.torsion y (gradient I φ y)) = 0 := by
    ext v
    exact ht y v
  simpa only [hz, neg_zero] using hcov.kleinGordon_iff_divergenceBilin_scalarFieldStress hφ hV

end ScalarField

end Conservation

end CovariantDerivative

namespace PseudoRiemannian

open CovariantDerivative

section Einstein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 2]
  {Λ κ : ℝ} {x : M}

/-- Einstein's equation moves a perfect fluid by the relativistic Euler equations: a solution
with a perfect-fluid source and `κ ≠ 0` obeys the energy equation `U(ρ) + (ρ + p) div U = 0` and
the Euler equation `(ρ + p) ∇_U U = -(grad p + U(p) U)`. -/
lemma SatisfiesEinstein.energy_and_euler_of_perfectFluid {ρ p : M → ℝ}
    {U : Π x : M, TangentSpace I x} (h : SatisfiesEinstein I M Λ κ (perfectFluid ρ p U))
    (hκ : κ ≠ 0) (hρ : MDiffAt ρ x) (hp : MDiffAt p x) (hU : MDiffAt (T% U) x)
    (hUU : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (U y) (U y) = -1) :
    mvfderiv I ρ x (U x) + (ρ x + p x) * (pseudoLeviCivitaConnection I M).divergence U x = 0 ∧
      (ρ x + p x) • pseudoLeviCivitaConnection I M U x (U x) =
        -(gradient I p x + mvfderiv I p x (U x) • U x) :=
  ((isPseudoMetricCompatible_pseudoLeviCivitaConnection I).divergenceBilin_perfectFluid_eq_zero_iff
    hρ hp hU hUU).1 (h.divergenceBilin_eq_zero hκ x)

/-- Einstein's equation conserves dust mass and moves dust on geodesics: a solution with a
dust source and `κ ≠ 0` has `div (ρ U) = 0` and `ρ ∇_U U = 0`. -/
lemma SatisfiesEinstein.continuity_and_geodesic_of_dust {ρ : M → ℝ}
    {U : Π x : M, TangentSpace I x} (h : SatisfiesEinstein I M Λ κ (dust ρ U)) (hκ : κ ≠ 0)
    (hρ : MDiffAt ρ x) (hU : MDiffAt (T% U) x)
    (hUU : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (U y) (U y) = -1) :
    (pseudoLeviCivitaConnection I M).divergence (ρ • U) x = 0 ∧
      ρ x • pseudoLeviCivitaConnection I M U x (U x) = 0 :=
  ((isPseudoMetricCompatible_pseudoLeviCivitaConnection I).divergenceBilin_dust_eq_zero_iff
    hρ hU hUU).1 (h.divergenceBilin_eq_zero hκ x)

/-- Einstein's equation moves dust on geodesics where it has mass: `∇_U U = 0` where
`ρ ≠ 0`. -/
lemma SatisfiesEinstein.cov_self_eq_zero_of_dust {ρ : M → ℝ} {U : Π x : M, TangentSpace I x}
    (h : SatisfiesEinstein I M Λ κ (dust ρ U)) (hκ : κ ≠ 0) (hρ : MDiffAt ρ x)
    (hU : MDiffAt (T% U) x) (hUU : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (U y) (U y) = -1)
    (hρ0 : ρ x ≠ 0) : pseudoLeviCivitaConnection I M U x (U x) = 0 :=
  IsPseudoMetricCompatible.cov_self_eq_zero_of_divergenceBilin_dust_eq_zero
    (isPseudoMetricCompatible_pseudoLeviCivitaConnection I) hρ hU hUU
    (h.divergenceBilin_eq_zero hκ x) hρ0

/-- At nonzero coupling, Einstein's equation implies `□φ = V'(φ)` wherever `dφ ≠ 0`.
On flat space with the identity potential the zero field tests noncriticality.
At zero coupling a nonzero linear field has zero Laplacian and the same potential
has unit derivative. -/
lemma SatisfiesEinstein.kleinGordon_of_scalarFieldStress {φ : M → ℝ} {V : ℝ → ℝ}
    (h : SatisfiesEinstein I M Λ κ (scalarFieldStress I φ V)) (hκ : κ ≠ 0)
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (hV : DifferentiableAt ℝ V (φ x))
    (hdφ : mvfderiv I φ x ≠ 0) : laplacian I φ x = deriv V (φ x) :=
  ((IsPseudoMetricCompatible.divergenceBilin_scalarFieldStress_eq_zero_iff
    (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
    (fun v ↦ by simp [torsion_pseudoLeviCivitaConnection_eq_zero]) hφ hV).1
    (h.divergenceBilin_eq_zero hκ x)).resolve_right hdφ

end Einstein

end PseudoRiemannian
