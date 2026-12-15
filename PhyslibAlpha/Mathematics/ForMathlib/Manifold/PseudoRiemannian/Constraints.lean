/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricDivergence

/-!
# The Einstein constraint equations

Initial data for Einstein's equation are a manifold `Σ` with a metric `γ`, its Levi-Civita
connection `D`, and a field `K` of symmetric bilinear forms, the second fundamental form of `Σ`
in the spacetime to be developed.

## i. Overview

By the Gauss and Codazzi equations, Einstein's equation
`G + Λ g = κ T` restricts on `Σ` to the constraint equations

* `scal γ - |K|²_γ + (tr_γ K)² = 2Λ + 2κ ρ` (the Hamiltonian constraint),
* `div_γ K - d (tr_γ K) = κ j` (the momentum constraint),

where `ρ` and `j` are the energy and momentum densities measured by the unit normal and
`κ = 8πG` in physical units. This file states them directly on `(γ, K)`, for any nondegenerate
`γ`, read on its Levi-Civita connection; their derivation from Einstein's equation on a
hypersurface with a unit normal of square `-1` is
`PseudoRiemannian.IsUnitNormal.satisfiesConstraints`. For umbilic data `K = f γ` the constraint
functions are `scal + n (n - 1) f²` and `(1 - n) df`, so on a quadric
`⟪y, y⟫ = c` of dimension `n` with `K = k γ`, constant `ρ₀` and `j = 0`, the constraints reduce to
`n (n - 1) (c⁻¹ + k²) = 2Λ + 2κ ρ₀`; for the round three-sphere of radius `a` and `K = -H₀ γ`
this is the Friedmann equation `H₀² = Λ / 3 - a⁻² + κ ρ₀ / 3`.

* `PseudoRiemannian.hamiltonianConstraint I M K`: the function `scal - |K|² + (tr K)²`.
* `PseudoRiemannian.momentumConstraint I M K`: the one-form `div K - d (tr K)`.
* `PseudoRiemannian.SatisfiesConstraints I M K Λ κ ρ j`: the constraint equations with
  cosmological constant `Λ`, coupling `κ`, energy density `ρ` and momentum density `j`.

**Conventions**

`K(u, v) = ⟪S u, v⟫` with O'Neill's shape operator `S u = -D̄_u ν` for the future unit normal `ν`
(O'Neill, Definition 4.18 and Lemma 4.19), as in `CovariantDerivative.secondFundamentalForm`. This
is Misner–Thorne–Wheeler's `K_ij = -∇_i n_j`, the opposite of Wald's `K_ab = ∇_a n_b`: an
expanding FLRW slice has `K = -H γ`. The densities are `ρ = T(ν, ν)` and `j = -T(ν, dι ·)`. Only
the momentum constraint sees the sign of `K`, and reversing the normal changes the sign of both
`K` and `j`.

## ii. Key results

* `CovariantDerivative.IsPseudoMetricCompatible.divergenceBilin_sub_mvfderiv_metricTrace` and its
  umbilic and constant-mean-curvature forms: `div K - d (tr K) = div (K - (tr K) γ)` for every
  metric connection, with or without torsion, on a `C¹` manifold.
* `PseudoInnerProductSpace.metricTrace_sq_sub_metricNormSq_smul_pseudoInnerSL` and its `_add`
  form: the algebra of the Hamiltonian constraint, which reads no connection.
* `PseudoRiemannian.momentumConstraint_eq_divergenceBilin`: the momentum
  constraint function is `div (K - (tr K) γ)`.
* `PseudoRiemannian.hamiltonianConstraint_smul_pseudoInnerSL`,
  `PseudoRiemannian.momentumConstraint_smul_pseudoInnerSL`: umbilic data.
* `PseudoRiemannian.satisfiesConstraints_smul_pseudoInnerSL_iff`:
  constant umbilic data with constant density and no current satisfy the constraints iff
  `scal + n (n - 1) k² = 2Λ + 2κ ρ₀` everywhere.
* `PseudoRiemannian.hamiltonianConstraint_smul_pseudoInnerSL_add`,
  `PseudoRiemannian.momentumConstraint_smul_pseudoInnerSL_add`: constant mean curvature data
  `K = f γ + S`, `S` trace-free, have constraint functions `scal + n (n - 1) f² - |S|²` and `div S`.
* `PseudoRiemannian.satisfiesConstraints_smul_pseudoInnerSL_add_smul`:
  `K = f γ + p S` satisfies the constraints for
  `ρ = (scal + n (n - 1) f² - p² |S|² - 2Λ) / (2κ)` and `j = (p / κ) div S`.
* `PseudoRiemannian.contMDiff_sub_metricTrace_div_smul_pseudoInnerSL`: trace-free parts of smooth
  fields are smooth.
* `PseudoRiemannian.IsQuadricImmersion.satisfiesConstraints_smul_pseudoInnerSL_iff`: on a quadric of
  dimension `n` the constraints reduce to `n (n - 1) (c⁻¹ + k²) = 2Λ + 2κ ρ₀`.

## iii. Table of contents

- A. The Einstein constraint equations
- B. Quadrics

## iv. References

* Robert M. Wald, *General Relativity*, University of Chicago Press (1984).
* Yvonne Choquet-Bruhat, *General Relativity and the Einstein Equations*, Oxford University
  Press (2009).
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definition 4.18 and Lemma 4.19.
* Charles W. Misner, Kip S. Thorne and John A. Wheeler, *Gravitation*, Freeman (1973).
* Robert Bartnik and James Isenberg, *The constraint equations*, in *The Einstein Equations and
  the Large Scale Behavior of Gravitational Fields*, Birkhäuser (2004).
-/

/-!
## A. The Einstein constraint equations
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

section Momentum

open PseudoInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- For a metric connection, with or without torsion, `div K - d (tr K) = div (K - (tr K) γ)`:
the metric is parallel. This is the momentum constraint in the form `D^j (K_ij - K γ_ij)`. -/
lemma IsPseudoMetricCompatible.divergenceBilin_sub_mvfderiv_metricTrace
    (hcov : cov.IsPseudoMetricCompatible)
    {K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hK : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (K y)) x) :
    cov.divergenceBilin K x - mvfderiv I (fun y ↦ metricTrace (K y)) x =
      cov.divergenceBilin (fun y ↦ K y - (metricTrace (K y) • pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x := by
  have htr : MDiffAt (fun y ↦ metricTrace (K y)) x :=
    (mdifferentiableAt_sharpL_comp hK).trace_bundle
  rw [← hcov.divergenceBilin_smul_pseudoInnerSL htr]
  exact (divergenceBilin_sub hK
    (htr.smul_section (mdifferentiableAt_pseudoInnerSL (I := I) x))).symm

/-- For a metric connection, umbilic data `K = f γ` have `div K - d (tr K) = (1 - n) df`. -/
lemma IsPseudoMetricCompatible.divergenceBilin_smul_pseudoInnerSL_sub_mvfderiv_metricTrace
    (hcov : cov.IsPseudoMetricCompatible) {f : M → ℝ} {x : M} (hf : MDiffAt f x) :
    cov.divergenceBilin (fun y ↦ (f y • pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x -
      mvfderiv I (fun y ↦ metricTrace (f y • pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x =
      (1 - (Module.finrank ℝ E : ℝ)) • mvfderiv I f x := by
  have htr : (fun y ↦ metricTrace (f y • pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) =
      fun y ↦ f y * (Module.finrank ℝ E : ℝ) :=
    funext fun y ↦ metricTrace_smul_pseudoInnerSL (f y)
  rw [htr, mvfderiv_fun_mul hf mdifferentiableAt_const, mvfderiv_const, smul_zero, zero_add,
    sub_smul, one_smul]
  exact congrArg (· - _) (hcov.divergenceBilin_smul_pseudoInnerSL hf)

/-- For a metric connection, constant-mean-curvature data `K = f γ + S`, with `f` constant and
`S` trace-free near the point, have `div K - d (tr K) = div S`. -/
lemma IsPseudoMetricCompatible.divergenceBilin_smul_pseudoInnerSL_add_sub_mvfderiv_metricTrace
    (hcov : cov.IsPseudoMetricCompatible)
    (f : ℝ) {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hSd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (S y)) x)
    (hS : ∀ᶠ y in nhds x, metricTrace (S y) = 0) :
    cov.divergenceBilin (fun y ↦ (f • pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + S y) x -
      mvfderiv I (fun y ↦ metricTrace ((f • pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + S y)) x =
      cov.divergenceBilin S x := by
  set g : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ f • pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y) with hgdef
  have hg : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (g y)) x :=
    mdifferentiableAt_const.smul_section (mdifferentiableAt_pseudoInnerSL (I := I) x)
  have hfun : (fun y ↦ (f • pseudoInnerSL :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + S y) = g + S := rfl
  have htr : (fun y ↦ metricTrace ((f • pseudoInnerSL :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + S y)) =ᶠ[nhds x]
      fun _ ↦ f * Module.finrank ℝ E := by
    filter_upwards [hS] with y hy
    rw [metricTrace_add, metricTrace_smul_pseudoInnerSL, hy, add_zero]
    rfl
  have h0 : cov.divergenceBilin g x = 0 := by
    rw [hgdef, hcov.divergenceBilin_smul_pseudoInnerSL (f := fun _ ↦ f) mdifferentiableAt_const,
      mvfderiv_const]
  rw [htr.mvfderiv_eq, mvfderiv_const, hfun, divergenceBilin_add hg hSd, h0, zero_add, sub_zero]

/-- For a metric connection, `K = f γ + p S`, with `f`, `p` constant and `S` trace-free near the
point, has `div K - d (tr K) = κ ((p / κ) div S)` for every nonzero coupling `κ`: the momentum
constraint with the completed current. -/
lemma IsPseudoMetricCompatible.divergenceBilin_smul_add_smul_sub_mvfderiv_metricTrace
    (hcov : cov.IsPseudoMetricCompatible) {κ : ℝ} (hκ : κ ≠ 0) (f p : ℝ)
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hSd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (S y)) x)
    (hS : ∀ᶠ y in nhds x, metricTrace (S y) = 0) :
    cov.divergenceBilin (fun y ↦ (f • pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + p • S y) x -
      mvfderiv I (fun y ↦ metricTrace ((f • pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + p • S y)) x =
      κ • ((p / κ) • cov.divergenceBilin S x) := by
  have h := hcov.divergenceBilin_smul_pseudoInnerSL_add_sub_mvfderiv_metricTrace f (S := p • S)
    (mdifferentiableAt_const.smul_section hSd)
    (hS.mono fun y hy ↦ by rw [Pi.smul_apply, metricTrace_smul, hy, mul_zero])
  simp only [Pi.smul_apply] at h
  rw [h, divergenceBilin_const_smul p hSd, smul_smul, mul_div_cancel₀ p hκ]

end Momentum

end CovariantDerivative

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

/-- The Hamiltonian-constraint algebra of umbilic data: `(tr (a γ))² - |a γ|² = n (n - 1) a²`. -/
lemma metricTrace_sq_sub_metricNormSq_smul_pseudoInnerSL (a : ℝ) :
    metricTrace (a • (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ)) ^ 2 -
      metricNormSq (a • (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ)) =
      Module.finrank ℝ V * ((Module.finrank ℝ V : ℝ) - 1) * a ^ 2 := by
  rw [metricNormSq_smul_pseudoInnerSL, metricTrace_smul_pseudoInnerSL]
  ring

/-- The Hamiltonian-constraint algebra of constant-mean-curvature data with trace-free `S`:
`(tr (a γ + S))² - |a γ + S|² = n (n - 1) a² - |S|²`. -/
lemma metricTrace_sq_sub_metricNormSq_smul_pseudoInnerSL_add (a : ℝ)
    {S : V →L[ℝ] V →L[ℝ] ℝ} (hS : metricTrace S = 0) :
    metricTrace ((a • pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) + S) ^ 2 -
      metricNormSq ((a • pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) + S) =
      Module.finrank ℝ V * ((Module.finrank ℝ V : ℝ) - 1) * a ^ 2 - metricNormSq S := by
  rw [metricNormSq_smul_pseudoInnerSL_add, metricTrace_add, metricTrace_smul_pseudoInnerSL, hS]
  ring

/-- The Hamiltonian constraint of `K = a γ + p S`, `S` trace-free, holds with the completed energy
density, for every value `s` of the scalar curvature, every connection and every nonzero
coupling `κ`. -/
lemma sub_metricNormSq_add_metricTrace_sq_smul_pseudoInnerSL_add_smul (s : ℝ) {κ : ℝ}
    (hκ : κ ≠ 0) (a p Λ : ℝ) {S : V →L[ℝ] V →L[ℝ] ℝ} (hS : metricTrace S = 0) :
    s - metricNormSq ((a • pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) + p • S) +
      metricTrace ((a • pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) + p • S) ^ 2 =
      2 * Λ + 2 * κ * ((s + Module.finrank ℝ V * ((Module.finrank ℝ V : ℝ) - 1) * a ^ 2 -
        p ^ 2 * metricNormSq S - 2 * Λ) / (2 * κ)) := by
  have h := metricTrace_sq_sub_metricNormSq_smul_pseudoInnerSL_add a (S := p • S)
    (by rw [metricTrace_smul, hS, mul_zero])
  rw [metricNormSq_smul] at h
  field_simp
  linear_combination h

end PseudoInnerProductSpace

namespace PseudoRiemannian

open CovariantDerivative PseudoInnerProductSpace

section Momentum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

@[expose] public section

variable (I M) in
/-- The _momentum constraint function_ `div_γ K - d (tr_γ K)` of a field `K` of bilinear forms,
for the Levi-Civita connection of the metric `γ`: the left side of `D^j (K_ij - K γ_ij) = 8πG j_i`.
-/
noncomputable def momentumConstraint
    (K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  (pseudoLeviCivitaConnection I M).divergenceBilin K x - mvfderiv I (fun y ↦ metricTrace (K y)) x

end

/-- The momentum constraint is a divergence, `div K - d (tr K) = div (K - (tr K) γ)`, for the
Levi-Civita connection: the metric is parallel. This is the form `D^j (K_ij - K γ_ij)`. -/
lemma momentumConstraint_eq_divergenceBilin
    {K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hK : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (K y)) x) :
    momentumConstraint I M K x = (pseudoLeviCivitaConnection I M).divergenceBilin (fun y ↦ K y -
      (metricTrace (K y) • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x :=
  (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).divergenceBilin_sub_mvfderiv_metricTrace
    hK

/-- The momentum constraint of umbilic data `K = f γ` is `(1 - n) df`: umbilic data with no
current have locally constant mean curvature (`n ≠ 1`). -/
lemma momentumConstraint_smul_pseudoInnerSL
    {f : M → ℝ} {x : M} (hf : MDiffAt f x) :
    momentumConstraint I M
        (fun y ↦ (f y • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x =
      (1 - (Module.finrank ℝ E : ℝ)) • mvfderiv I f x :=
  (isPseudoMetricCompatible_pseudoLeviCivitaConnection I
    ).divergenceBilin_smul_pseudoInnerSL_sub_mvfderiv_metricTrace hf

/-- The momentum constraint of constant-mean-curvature data `K = f γ + S`, with `f` constant
and `S` trace-free near the point, is `div S`: the metric is parallel and the mean curvature `n f`
is constant. -/
lemma momentumConstraint_smul_pseudoInnerSL_add
    (f : ℝ) {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hSd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (S y)) x)
    (hS : ∀ᶠ y in nhds x, metricTrace (S y) = 0) :
    momentumConstraint I M
        (fun y ↦ (f • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + S y) x =
      (pseudoLeviCivitaConnection I M).divergenceBilin S x :=
  (isPseudoMetricCompatible_pseudoLeviCivitaConnection I
    ).divergenceBilin_smul_pseudoInnerSL_add_sub_mvfderiv_metricTrace f hSd hS

end Momentum

section Hamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]

@[expose] public section

variable (I M) in
/-- The _Hamiltonian constraint function_ `scal - |K|²_γ + (tr_γ K)²` of a field `K` of
bilinear forms, for the scalar curvature of the metric `γ`: the left side of
`R + K² - K_ij K^ij = 16πG ρ + 2Λ`. -/
noncomputable def hamiltonianConstraint
    (K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) : ℝ :=
  (pseudoLeviCivitaConnection I M).scalarCurvature x - metricNormSq (K x) + metricTrace (K x) ^ 2

variable (I M) in
/-- The _Einstein constraint equations_ for initial data `(γ, K)`, `γ` the metric, with
cosmological constant `Λ`, coupling `κ` (`κ = 8πG` in physical units), energy density `ρ` and
momentum density `j`: `scal - |K|² + (tr K)² = 2Λ + 2κ ρ` and `div K - d (tr K) = κ j`. -/
structure SatisfiesConstraints
    (K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (Λ κ : ℝ) (ρ : M → ℝ)
    (j : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- The Hamiltonian constraint `scal - |K|² + (tr K)² = 2Λ + 2κ ρ`. -/
  hamiltonian : ∀ x, hamiltonianConstraint I M K x = 2 * Λ + 2 * κ * ρ x
  /-- The momentum constraint `div K - d (tr K) = κ j`. -/
  momentum : ∀ x, momentumConstraint I M K x = κ • j x

end

/-- The Hamiltonian constraint of umbilic data `K = f γ` is `scal + n (n - 1) f²`: the
trace is `n f` and the square `n f²`. -/
lemma hamiltonianConstraint_smul_pseudoInnerSL (f : M → ℝ) (x : M) :
    hamiltonianConstraint I M
        (fun y ↦ (f y • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x =
      (pseudoLeviCivitaConnection I M).scalarCurvature x +
        Module.finrank ℝ E * ((Module.finrank ℝ E : ℝ) - 1) * f x ^ 2 := by
  have h := metricTrace_sq_sub_metricNormSq_smul_pseudoInnerSL (V := TangentSpace I x) (f x)
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = Module.finrank ℝ E := rfl
  rw [hdim] at h
  rw [hamiltonianConstraint]
  linear_combination h

/-- The Hamiltonian constraint of constant-mean-curvature data `K = f γ + S` with `S`
trace-free at the point is `scal + n (n - 1) f² - |S|²`: the cross term pairs `γ` with `S`. -/
lemma hamiltonianConstraint_smul_pseudoInnerSL_add (f : ℝ)
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hS : metricTrace (S x) = 0) :
    hamiltonianConstraint I M
        (fun y ↦ (f • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + S y) x =
      (pseudoLeviCivitaConnection I M).scalarCurvature x +
        Module.finrank ℝ E * ((Module.finrank ℝ E : ℝ) - 1) * f ^ 2 - metricNormSq (S x) := by
  have h := metricTrace_sq_sub_metricNormSq_smul_pseudoInnerSL_add (V := TangentSpace I x) f hS
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = Module.finrank ℝ E := rfl
  rw [hdim] at h
  rw [hamiltonianConstraint]
  linear_combination h

/-- Constant umbilic data: `K = k γ` with constant `k`, constant
energy density `ρ₀` and no current satisfy the constraint equations iff
`scal + n (n - 1) k² = 2Λ + 2κ ρ₀` everywhere; the momentum constraint holds identically. -/
lemma satisfiesConstraints_smul_pseudoInnerSL_iff
    (k Λ κ ρ₀ : ℝ) :
    SatisfiesConstraints I M
        (fun y ↦ (k • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) Λ κ
        (fun _ ↦ ρ₀) 0 ↔
      ∀ x, (pseudoLeviCivitaConnection I M).scalarCurvature x +
        Module.finrank ℝ E * ((Module.finrank ℝ E : ℝ) - 1) * k ^ 2 =
        2 * Λ + 2 * κ * ρ₀ := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [← h.hamiltonian x, hamiltonianConstraint_smul_pseudoInnerSL (fun _ ↦ k) x]
  · rw [hamiltonianConstraint_smul_pseudoInnerSL (fun _ ↦ k) x, h x]
  · rw [momentumConstraint_smul_pseudoInnerSL (I := I) (f := fun _ ↦ k) mdifferentiableAt_const,
      mvfderiv_const, smul_zero, Pi.zero_apply, smul_zero]

/-- Constraint completion of constant-mean-curvature data: for constants
`f`, `p` and a differentiable trace-free field `S`, the data `K = f γ + p S` (mean curvature `n f`,
trace-free part `p S`) satisfy the constraint equations for the energy and momentum
densities `ρ = (scal + n (n - 1) f² - p² |S|² - 2Λ) / (2κ)` and `j = (p / κ) div S`
(`hamiltonianConstraint_smul_pseudoInnerSL_add`,
`momentumConstraint_smul_pseudoInnerSL_add`). In dimension three with
`f = K₀ / 3` and `κ = 8πG` these are `ρ = (R - 2Λ + 2K₀² / 3 - p² |S|²) / (16πG)` and
`j_i = (p / 8πG) D^j S_ij`. -/
lemma satisfiesConstraints_smul_pseudoInnerSL_add_smul
    {κ : ℝ} (hκ : κ ≠ 0) (f p Λ : ℝ)
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hS : ∀ x, metricTrace (S x) = 0)
    (hSd : ∀ x, MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (S y)) x) :
    SatisfiesConstraints I M
      (fun x ↦ (f • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + p • S x) Λ κ
      (fun x ↦ ((pseudoLeviCivitaConnection I M).scalarCurvature x +
        Module.finrank ℝ E * ((Module.finrank ℝ E : ℝ) - 1) * f ^ 2 -
        p ^ 2 * metricNormSq (S x) - 2 * Λ) / (2 * κ))
      (fun x ↦ (p / κ) • (pseudoLeviCivitaConnection I M).divergenceBilin S x) := by
  refine ⟨fun x ↦ ?_, fun x ↦ (isPseudoMetricCompatible_pseudoLeviCivitaConnection I
    ).divergenceBilin_smul_add_smul_sub_mvfderiv_metricTrace hκ f p (hSd x)
      (Filter.Eventually.of_forall hS)⟩
  have h := sub_metricNormSq_add_metricTrace_sq_smul_pseudoInnerSL_add_smul (V := TangentSpace I x)
    ((pseudoLeviCivitaConnection I M).scalarCurvature x) hκ f p Λ (hS x)
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = Module.finrank ℝ E := rfl
  rw [hdim] at h
  exact h

end Hamiltonian

section TraceFree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- Trace-free parts of smooth fields are smooth: for a `C^n` metric and a `C^n` field `h` of
bilinear forms, `h - (tr_g h / c) g` is `C^n`. For `c = n` it is the trace-free part of `h`, the
`S` of `satisfiesConstraints_smul_pseudoInnerSL_add_smul`. -/
lemma contMDiff_sub_metricTrace_div_smul_pseudoInnerSL {n : ℕ∞ω}
    [ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I]
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] (c : ℝ)
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (fun y ↦ TotalSpace.mk'
      (E →L[ℝ] E →L[ℝ] ℝ) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y
      (h y))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (fun y ↦ TotalSpace.mk'
      (E →L[ℝ] E →L[ℝ] ℝ) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y
      (h y - ((metricTrace (h y) / c) • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ))) := by
  have htr : ContMDiff I 𝓘(ℝ) n (fun y ↦ metricTrace (h y) / c) :=
    (contMDiffOn_univ.mp (contMDiffOn_metricTrace isOpen_univ hh.contMDiffOn)).div_const c
  exact hh.sub_section (htr.smul_section (contMDiff_pseudoInnerSL I n E _))

end TraceFree

end PseudoRiemannian

/-!
## B. Quadrics
-/

namespace PseudoRiemannian.IsQuadricImmersion

open CovariantDerivative PseudoInnerProductSpace

attribute [local instance] tangentPseudoInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {n : ℕ∞ω} {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯} {c : ℝ}
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]

/-- Constant umbilic data on a quadric: on a nonempty quadric `⟪y, y⟫ = c` of dimension `n`,
isometrically immersed, with its Levi-Civita connection, `K = k γ`, constant energy density `ρ₀`
and no current satisfy the constraint equations iff `n (n - 1) (c⁻¹ + k²) = 2Λ + 2κ ρ₀`. -/
lemma satisfiesConstraints_smul_pseudoInnerSL_iff [Nonempty M]
    (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c) (k Λ κ ρ₀ : ℝ) :
    SatisfiesConstraints I M
        (fun y ↦ (k • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) Λ κ
        (fun _ ↦ ρ₀) 0 ↔
      Module.finrank ℝ E * ((Module.finrank ℝ E : ℝ) - 1) * (c⁻¹ + k ^ 2) =
        2 * Λ + 2 * κ * ρ₀ := by
  rw [PseudoRiemannian.satisfiesConstraints_smul_pseudoInnerSL_iff]
  have hs (x : M) :=
    h.scalarCurvature_eq hι (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) x
  refine ⟨fun H ↦ ?_, fun H x ↦ ?_⟩
  · obtain ⟨x⟩ := ‹Nonempty M›
    rw [← H x, hs x]
    ring
  · rw [hs x, ← H]
    ring

end PseudoRiemannian.IsQuadricImmersion
