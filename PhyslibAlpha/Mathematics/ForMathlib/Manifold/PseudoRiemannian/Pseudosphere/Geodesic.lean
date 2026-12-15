/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric.Geodesic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Pseudosphere
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Geodesic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Module

/-!
# Geodesics of pseudospheres

A curve `γ` in `pseudosphere V c = {⟪x, x⟫ = c}`, `c ≠ 0`, is a geodesic exactly when its ambient
acceleration is normal, `(ι ∘ γ)'' = -(⟪(ι ∘ γ)', (ι ∘ γ)'⟫ / c) ι ∘ γ`, the geodesic equation of a
quadric (O'Neill, Corollary 4.9 with Lemma 4.27).

## i. Overview

The plane sections through `0` solve it: for `x`
on the pseudosphere and `w ⊥ x`,
* `cos (a t) x + sin (a t) w` if `⟪w, w⟫ = c` (an ellipse; spacelike in de Sitter space),
* `cosh (a t) x + sinh (a t) w` if `⟪w, w⟫ = -c` (a branch of a hyperbola; timelike in de Sitter
  space),
* `x + t w` if `⟪w, w⟫ = 0` (a null line of `V`),
so every initial velocity is attained by a geodesic defined on all of `ℝ`, with values in the plane
spanned by its initial position and velocity: pseudospheres are geodesically complete. De Sitter
space is the pseudosphere of `c > 0` in O'Neill's signature `(-, +, …, +)` and of `c < 0` in the
signature `(+, -, …, -)`; in both the words spacelike and timelike above keep their meaning. By
uniqueness of geodesics (`CovariantDerivative.eqOn_of_acceleration_eq_zero`), every geodesic is a
plane section: on a connected parameter domain it stays in the plane spanned by its position and
velocity at any time. This is O'Neill's Proposition 4.28 in every signature and for both signs of
`c`. The causal character is that of `⟪w, w⟫ / c`; for `c < 0` the words spacelike and timelike
are exchanged, as O'Neill notes after 4.28.

## ii. Key results

* `PseudoRiemannian.pseudosphere.acceleration_eq_zero_iff`: the geodesic equation of a
  pseudosphere.
* `PseudoRiemannian.pseudosphere.acceleration_eq_zero_of_coe_eq`: a curve given by an ambient
  solution of it is a geodesic.
* `PseudoRiemannian.pseudosphere.acceleration_eq_zero_of_coe_eq_cos_sin`,
  `PseudoRiemannian.pseudosphere.acceleration_eq_zero_of_coe_eq_cosh_sinh`,
  `PseudoRiemannian.pseudosphere.acceleration_eq_zero_of_coe_eq_add_smul`: the plane geodesics,
  by causal type.
* `PseudoRiemannian.pseudosphere.velocity_eq_iff`: velocities of curves in a pseudosphere are
  read in `V`.
* `PseudoRiemannian.pseudosphere.exists_acceleration_eq_zero`: completeness, with every geodesic
  in a plane section.
* `PseudoRiemannian.pseudosphere.coe_mem_span_of_acceleration_eq_zero`: every geodesic is a plane
  section (O'Neill, Proposition 4.28).

## iii. Table of contents

- A. Geodesics of pseudospheres

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Corollary 4.9, Lemma 4.27 and Proposition 4.28.
-/

/-!
## A. Geodesics of pseudospheres
-/

public section

open Bundle Module Set NormedSpace CovariantDerivative
open scoped Manifold ContDiff Topology

/-- The pseudo-inner product, written as Mathlib writes a real inner product. -/
local notation "⟪" x ", " y "⟫" => pseudoInner ℝ x y

namespace PseudoRiemannian.pseudosphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  {c : ℝ} [NeZero c] {n : ℕ} [Fact (finrank ℝ V = n + 1)]
  {cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n) : pseudosphere V c → Type _)}

attribute [local instance] tangentPseudoInnerProductSpace

/-- The geodesic equation of a pseudosphere: for every Levi-Civita connection of the induced
metric, a curve has zero acceleration at `t` exactly when its ambient acceleration is normal,
`(ι ∘ γ)'' = -(⟪(ι ∘ γ)', (ι ∘ γ)'⟫ / c) ι ∘ γ`. -/
lemma acceleration_eq_zero_iff (hcov : cov.IsPseudoLeviCivitaConnection)
    (γ : C^1⟮𝓘(ℝ), ℝ; (𝓡 n), pseudosphere V c⟯) {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) (𝓡 n) 2 γ t) :
    cov.acceleration γ t = 0 ↔
      deriv (deriv fun u ↦ (γ u : V)) t =
        -(⟪deriv (fun u ↦ (γ u : V)) t, deriv (fun u ↦ (γ u : V)) t⟫ / c) • (γ t : V) :=
  isQuadricImmersion_coe_pseudosphere.acceleration_eq_zero_iff
    (ι := (⟨(↑), contMDiff_coe_pseudosphere⟩ : C^1⟮(𝓡 n), pseudosphere V c; 𝓘(ℝ, V), V⟯))
    isIsometricImmersion_coe_pseudosphere le_top hcov γ hγ

/-- A curve given by an ambient solution of the geodesic equation is a geodesic: if
`ι ∘ γ = σ` with `σ` of class `C²` and `σ'' = -(⟪σ', σ'⟫ / c) σ`, then `γ` has zero acceleration
everywhere. -/
lemma acceleration_eq_zero_of_coe_eq (hcov : cov.IsPseudoLeviCivitaConnection)
    (γ : C^1⟮𝓘(ℝ), ℝ; (𝓡 n), pseudosphere V c⟯) {σ : ℝ → V} (hγσ : ∀ u, (γ u : V) = σ u)
    (hσ : ContDiff ℝ 2 σ)
    (hode : ∀ u, deriv (deriv σ) u = -(⟪deriv σ u, deriv σ u⟫ / c) • σ u) (t : ℝ) :
    cov.acceleration γ t = 0 := by
  have hS (u : ℝ) : σ u ∈ pseudosphere V c := hγσ u ▸ (γ u).2
  have hγ' : (γ : ℝ → pseudosphere V c) = Set.codRestrict σ _ hS :=
    funext fun u ↦ Subtype.ext (hγσ u)
  have hγ2 : ContMDiff 𝓘(ℝ) (𝓡 n) 2 γ := by
    rw [hγ']
    exact ContMDiff.codRestrict_pseudosphere hσ.contMDiff hS
  have hfun : (fun u ↦ (γ u : V)) = σ := funext hγσ
  rw [acceleration_eq_zero_iff hcov γ (hγ2 t), hfun, hγσ t]
  exact hode t

omit [NeZero c] [Fact (finrank ℝ V = n + 1)] in
/-- The ellipse `cos θ x + sin θ w` lies on the pseudosphere of `c` when
`⟪x, x⟫ = ⟪w, w⟫ = c` and `w ⊥ x`. -/
lemma cos_smul_add_sin_smul_mem {x w : V} (hx : ⟪x, x⟫ = c) (hxw : ⟪x, w⟫ = 0)
    (hw : ⟪w, w⟫ = c) (θ : ℝ) : Real.cos θ • x + Real.sin θ • w ∈ pseudosphere V c := by
  have hwx : ⟪w, x⟫ = 0 := by rw [real_pseudoInner_comm]; exact hxw
  rw [mem_pseudosphere]
  simp only [pseudoInner_add_left, pseudoInner_add_right,
    real_pseudoInner_smul_left, pseudoInner_smul_right, hx,
    hxw, hwx, hw]
  linear_combination c * Real.cos_sq_add_sin_sq θ

omit [NeZero c] [Fact (finrank ℝ V = n + 1)] in
/-- The hyperbola `cosh θ x + sinh θ w` lies on the pseudosphere of `c` when `⟪x, x⟫ = c`,
`⟪w, w⟫ = -c` and `w ⊥ x`. -/
lemma cosh_smul_add_sinh_smul_mem {x w : V} (hx : ⟪x, x⟫ = c) (hxw : ⟪x, w⟫ = 0)
    (hw : ⟪w, w⟫ = -c) (θ : ℝ) : Real.cosh θ • x + Real.sinh θ • w ∈ pseudosphere V c := by
  have hwx : ⟪w, x⟫ = 0 := by rw [real_pseudoInner_comm]; exact hxw
  rw [mem_pseudosphere]
  simp only [pseudoInner_add_left, pseudoInner_add_right,
    real_pseudoInner_smul_left, pseudoInner_smul_right, hx,
    hxw, hwx, hw]
  linear_combination c * Real.cosh_sq_sub_sinh_sq θ

omit [NeZero c] [Fact (finrank ℝ V = n + 1)] in
/-- The line `x + s w` lies on the pseudosphere of `c` when `⟪x, x⟫ = c`, `w` is null and
`w ⊥ x`. -/
lemma add_smul_mem {x w : V} (hx : ⟪x, x⟫ = c) (hxw : ⟪x, w⟫ = 0) (hw : ⟪w, w⟫ = 0)
    (s : ℝ) : x + s • w ∈ pseudosphere V c := by
  have hwx : ⟪w, x⟫ = 0 := by rw [real_pseudoInner_comm]; exact hxw
  rw [mem_pseudosphere]
  simp only [pseudoInner_add_left, pseudoInner_add_right,
    real_pseudoInner_smul_left, pseudoInner_smul_right, hx,
    hxw, hwx, hw]
  ring

/-- Ellipses are geodesics (O'Neill, Proposition 4.28, case of a definite plane): through
`x` in the direction of `w ⊥ x` with `⟪w, w⟫ = c`, the curve
`u ↦ cos (a (u - t₀)) x + sin (a (u - t₀)) w` is a geodesic of the pseudosphere, of squared speed
`a² c`. In de Sitter space these are the spacelike geodesics. -/
lemma acceleration_eq_zero_of_coe_eq_cos_sin (hcov : cov.IsPseudoLeviCivitaConnection)
    (γ : C^1⟮𝓘(ℝ), ℝ; (𝓡 n), pseudosphere V c⟯) {x : pseudosphere V c} {w : V}
    (hxw : ⟪(x : V), w⟫ = 0) (hw : ⟪w, w⟫ = c) (a t₀ : ℝ)
    (hγ : ∀ u, (γ u : V) = Real.cos (a * (u - t₀)) • (x : V) + Real.sin (a * (u - t₀)) • w)
    (t : ℝ) : cov.acceleration γ t = 0 := by
  have hx : ⟪(x : V), x⟫ = c := x.2
  have hwx : ⟪w, (x : V)⟫ = 0 := by rw [real_pseudoInner_comm]; exact hxw
  have harg (u : ℝ) : HasDerivAt (fun u ↦ a * (u - t₀)) a u := by
    simpa using ((hasDerivAt_id u).sub_const t₀).const_mul a
  have hσ (u : ℝ) : HasDerivAt
      (fun u ↦ Real.cos (a * (u - t₀)) • (x : V) + Real.sin (a * (u - t₀)) • w)
      ((-Real.sin (a * (u - t₀)) * a) • (x : V) + (Real.cos (a * (u - t₀)) * a) • w) u :=
    (((Real.hasDerivAt_cos _).comp u (harg u)).smul_const (x : V)).add
      (((Real.hasDerivAt_sin _).comp u (harg u)).smul_const w)
  have hσ' (u : ℝ) : HasDerivAt
      (fun u ↦ (-Real.sin (a * (u - t₀)) * a) • (x : V) + (Real.cos (a * (u - t₀)) * a) • w)
      ((-(Real.cos (a * (u - t₀)) * a) * a) • (x : V) + (-Real.sin (a * (u - t₀)) * a * a) • w)
      u :=
    (((((Real.hasDerivAt_sin _).comp u (harg u)).neg).mul_const a).smul_const (x : V)).add
      ((((Real.hasDerivAt_cos _).comp u (harg u)).mul_const a).smul_const w)
  refine acceleration_eq_zero_of_coe_eq hcov γ hγ (by fun_prop) (fun u ↦ ?_) t
  rw [funext fun u ↦ (hσ u).deriv, (hσ' u).deriv]
  beta_reduce
  have hk : ⟪(-Real.sin (a * (u - t₀)) * a) • (x : V) + (Real.cos (a * (u - t₀)) * a) • w,
      (-Real.sin (a * (u - t₀)) * a) • (x : V) + (Real.cos (a * (u - t₀)) * a) • w⟫ =
      a ^ 2 * c := by
    simp only [pseudoInner_add_left, pseudoInner_add_right,
      real_pseudoInner_smul_left, pseudoInner_smul_right, hx,
      hxw, hwx, hw]
    linear_combination a ^ 2 * c * Real.sin_sq_add_cos_sq (a * (u - t₀))
  rw [hk, show a ^ 2 * c / c = a ^ 2 by field_simp [NeZero.ne c]]
  module

/-- Hyperbolas are geodesics (O'Neill, Proposition 4.28, case of an indefinite plane):
through `x` in the direction of `w ⊥ x` with `⟪w, w⟫ = -c`, the curve
`u ↦ cosh (a (u - t₀)) x + sinh (a (u - t₀)) w` is a geodesic of the pseudosphere, of squared
speed `-a² c`. In de Sitter space these are the timelike geodesics. -/
lemma acceleration_eq_zero_of_coe_eq_cosh_sinh (hcov : cov.IsPseudoLeviCivitaConnection)
    (γ : C^1⟮𝓘(ℝ), ℝ; (𝓡 n), pseudosphere V c⟯) {x : pseudosphere V c} {w : V}
    (hxw : ⟪(x : V), w⟫ = 0) (hw : ⟪w, w⟫ = -c) (a t₀ : ℝ)
    (hγ : ∀ u, (γ u : V) = Real.cosh (a * (u - t₀)) • (x : V) + Real.sinh (a * (u - t₀)) • w)
    (t : ℝ) : cov.acceleration γ t = 0 := by
  have hx : ⟪(x : V), x⟫ = c := x.2
  have hwx : ⟪w, (x : V)⟫ = 0 := by rw [real_pseudoInner_comm]; exact hxw
  have harg (u : ℝ) : HasDerivAt (fun u ↦ a * (u - t₀)) a u := by
    simpa using ((hasDerivAt_id u).sub_const t₀).const_mul a
  have hσ (u : ℝ) : HasDerivAt
      (fun u ↦ Real.cosh (a * (u - t₀)) • (x : V) + Real.sinh (a * (u - t₀)) • w)
      ((Real.sinh (a * (u - t₀)) * a) • (x : V) + (Real.cosh (a * (u - t₀)) * a) • w) u :=
    (((Real.hasDerivAt_cosh _).comp u (harg u)).smul_const (x : V)).add
      (((Real.hasDerivAt_sinh _).comp u (harg u)).smul_const w)
  have hσ' (u : ℝ) : HasDerivAt
      (fun u ↦ (Real.sinh (a * (u - t₀)) * a) • (x : V) + (Real.cosh (a * (u - t₀)) * a) • w)
      ((Real.cosh (a * (u - t₀)) * a * a) • (x : V) + (Real.sinh (a * (u - t₀)) * a * a) • w)
      u :=
    ((((Real.hasDerivAt_sinh _).comp u (harg u)).mul_const a).smul_const (x : V)).add
      ((((Real.hasDerivAt_cosh _).comp u (harg u)).mul_const a).smul_const w)
  refine acceleration_eq_zero_of_coe_eq hcov γ hγ (by fun_prop) (fun u ↦ ?_) t
  rw [funext fun u ↦ (hσ u).deriv, (hσ' u).deriv]
  beta_reduce
  have hk : ⟪(Real.sinh (a * (u - t₀)) * a) • (x : V) + (Real.cosh (a * (u - t₀)) * a) • w,
      (Real.sinh (a * (u - t₀)) * a) • (x : V) + (Real.cosh (a * (u - t₀)) * a) • w⟫ =
      -(a ^ 2 * c) := by
    simp only [pseudoInner_add_left, pseudoInner_add_right,
      real_pseudoInner_smul_left, pseudoInner_smul_right, hx,
      hxw, hwx, hw]
    linear_combination -(a ^ 2 * c) * Real.cosh_sq_sub_sinh_sq (a * (u - t₀))
  rw [hk, show -(-(a ^ 2 * c) / c) = a ^ 2 by field_simp [NeZero.ne c]]
  module

/-- Null lines are geodesics (O'Neill, Proposition 4.28, case of a degenerate plane): through
`x` in the direction of a null `w ⊥ x`, the line `u ↦ x + (u - t₀) w` lies on the pseudosphere
and is a geodesic. -/
lemma acceleration_eq_zero_of_coe_eq_add_smul (hcov : cov.IsPseudoLeviCivitaConnection)
    (γ : C^1⟮𝓘(ℝ), ℝ; (𝓡 n), pseudosphere V c⟯) {x : pseudosphere V c} {w : V}
    (hw : ⟪w, w⟫ = 0) (t₀ : ℝ) (hγ : ∀ u, (γ u : V) = (x : V) + (u - t₀) • w) (t : ℝ) :
    cov.acceleration γ t = 0 := by
  have hσ (u : ℝ) : HasDerivAt (fun u ↦ (x : V) + (u - t₀) • w) w u := by
    simpa using (((hasDerivAt_id u).sub_const t₀).smul_const w).const_add (x : V)
  have hd : deriv (fun u ↦ (x : V) + (u - t₀) • w) = fun _ ↦ w := funext fun u ↦ (hσ u).deriv
  refine acceleration_eq_zero_of_coe_eq hcov γ hγ (by fun_prop) (fun u ↦ ?_) t
  rw [hd, deriv_const, hw, zero_div, neg_zero, zero_smul]

/-- Velocities of curves in a pseudosphere are read in `V`: the velocity of `γ` at `t` is the
tangent vector `v` exactly when `γ t` is its foot and `(ι ∘ γ)'(t) = dι v`. -/
lemma velocity_eq_iff {γ : ℝ → pseudosphere V c} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 n) γ t) (v : TangentBundle (𝓡 n) (pseudosphere V c)) :
    velocity (𝓡 n) γ t = v ↔ γ t = v.proj ∧
      deriv (fun u ↦ (γ u : V)) t = mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) v.proj v.2 := by
  have hd : deriv (fun u ↦ (γ u : V)) t =
      mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) (γ t) (velocity (𝓡 n) γ t).2 :=
    IsQuadricImmersion.deriv_comp_eq_mvfderiv_velocity
      (ι := (⟨(↑), contMDiff_coe_pseudosphere⟩ : C^1⟮(𝓡 n), pseudosphere V c; 𝓘(ℝ, V), V⟯))
      ((contMDiff_coe_pseudosphere (m := 1) (γ t)).mdifferentiableAt one_ne_zero) hγ
  obtain ⟨x, w⟩ := v
  constructor
  · intro h
    rw [← h]
    exact ⟨rfl, hd⟩
  · rintro ⟨hx, hw⟩
    change γ t = x at hx
    subst hx
    have hinj := injective_mvfderiv_subtypeVal_pseudosphere (γ t) (hd.symm.trans hw)
    exact congrArg (TotalSpace.mk (γ t)) hinj

/-- Pseudospheres are geodesically complete, and their geodesics are plane sections (O'Neill,
Proposition 4.28): for every tangent vector `v` at `x` and every time `t₀` there is a smooth
curve defined on all of `ℝ`, of velocity `v` at `t₀` and zero acceleration everywhere, with values
in the plane spanned by `x` and `dι v`. It is an ellipse, a hyperbola or a null line according as
`⟪dι v, dι v⟫ / c` is positive, negative or zero. -/
lemma exists_acceleration_eq_zero (hcov : cov.IsPseudoLeviCivitaConnection)
    (v : TangentBundle (𝓡 n) (pseudosphere V c)) (t₀ : ℝ) :
    ∃ γ : C^1⟮𝓘(ℝ), ℝ; (𝓡 n), pseudosphere V c⟯, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ ∧
      velocity (𝓡 n) γ t₀ = v ∧ (∀ t, cov.acceleration γ t = 0) ∧
      ∀ t, (γ t : V) ∈ Submodule.span ℝ
        {(v.proj : V), mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) v.proj v.2} := by
  set x := v.proj
  set w₀ := mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) v.proj v.2
  have hx : ⟪(x : V), x⟫ = c := x.2
  have hxw : ⟪(x : V), w₀⟫ = 0 := inner_mvfderiv_coe_pseudosphere x v.2
  have hxs : (x : V) ∈ Submodule.span ℝ {(x : V), w₀} := Submodule.subset_span (by simp)
  have hws : w₀ ∈ Submodule.span ℝ {(x : V), w₀} := Submodule.subset_span (by simp)
  -- lift an ambient analytic curve on the pseudosphere through `x` with velocity `w₀` at `t₀`
  have key (σ : ℝ → V) (hσ : ContDiff ℝ ∞ σ) (hS : ∀ u, σ u ∈ pseudosphere V c)
      (h0 : σ t₀ = x) (h1 : deriv σ t₀ = w₀) (hspan : ∀ u, σ u ∈ Submodule.span ℝ {(x : V), w₀})
      (hacc : ∀ γ : C^1⟮𝓘(ℝ), ℝ; (𝓡 n), pseudosphere V c⟯, (∀ u, (γ u : V) = σ u) →
        ∀ t, cov.acceleration γ t = 0) :
      ∃ γ : C^1⟮𝓘(ℝ), ℝ; (𝓡 n), pseudosphere V c⟯, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ ∧
        velocity (𝓡 n) γ t₀ = v ∧ (∀ t, cov.acceleration γ t = 0) ∧
        ∀ t, (γ t : V) ∈ Submodule.span ℝ {(x : V), w₀} := by
    have hsm : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (Set.codRestrict σ _ hS) :=
      ContMDiff.codRestrict_pseudosphere hσ.contMDiff hS
    refine ⟨⟨Set.codRestrict σ _ hS, hsm.of_le (by norm_num)⟩, hsm, ?_, hacc _ fun _ ↦ rfl,
      fun u ↦ hspan u⟩
    exact (velocity_eq_iff ((hsm t₀).mdifferentiableAt (by simp)) v).mpr
      ⟨Subtype.ext h0, h1⟩
  rcases lt_trichotomy (⟪w₀, w₀⟫ / c) 0 with hk | hk | hk
  · -- a hyperbola
    set a := √(-(⟪w₀, w₀⟫ / c))
    have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hk)
    have ha2 : a ^ 2 = -(⟪w₀, w₀⟫ / c) := Real.sq_sqrt (neg_pos.mpr hk).le
    set w := a⁻¹ • w₀
    have hxw' : ⟪(x : V), w⟫ = 0 := by simp [w, hxw]
    have hww : ⟪w, w⟫ = -c := by
      simp only [w, real_pseudoInner_smul_left,
        pseudoInner_smul_right]
      field_simp [NeZero.ne c, ha.ne']
      rw [ha2]
      field_simp [NeZero.ne c]
    refine key (fun u ↦ Real.cosh (a * (u - t₀)) • (x : V) + Real.sinh (a * (u - t₀)) • w)
      (by fun_prop) (fun u ↦ cosh_smul_add_sinh_smul_mem hx hxw' hww _) (by simp) ?_ ?_
      fun γ hγ ↦ acceleration_eq_zero_of_coe_eq_cosh_sinh hcov γ hxw' hww a t₀ hγ
    · have harg : HasDerivAt (fun u ↦ a * (u - t₀)) a t₀ := by
        simpa using ((hasDerivAt_id t₀).sub_const t₀).const_mul a
      have hσ : HasDerivAt
          (fun u ↦ Real.cosh (a * (u - t₀)) • (x : V) + Real.sinh (a * (u - t₀)) • w)
          ((Real.sinh (a * (t₀ - t₀)) * a) • (x : V) + (Real.cosh (a * (t₀ - t₀)) * a) • w) t₀ :=
        (((Real.hasDerivAt_cosh _).comp t₀ harg).smul_const (x : V)).add
          (((Real.hasDerivAt_sinh _).comp t₀ harg).smul_const w)
      rw [hσ.deriv]
      simp [w, smul_smul, ha.ne']
    · intro u
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hxs)
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hws))
  · -- a null line
    have hww : ⟪w₀, w₀⟫ = 0 := by
      rcases div_eq_zero_iff.mp hk with h | h
      · exact h
      · exact absurd h (NeZero.ne c)
    refine key (fun u ↦ (x : V) + (u - t₀) • w₀) (by fun_prop)
      (fun u ↦ add_smul_mem hx hxw hww _) (by simp) ?_ ?_
      fun γ hγ ↦ acceleration_eq_zero_of_coe_eq_add_smul hcov γ hww t₀ hγ
    · simpa using ((((hasDerivAt_id t₀).sub_const t₀).smul_const w₀).const_add (x : V)).deriv
    · intro u
      exact Submodule.add_mem _ hxs (Submodule.smul_mem _ _ hws)
  · -- an ellipse
    set a := √(⟪w₀, w₀⟫ / c)
    have ha : 0 < a := Real.sqrt_pos.mpr hk
    have ha2 : a ^ 2 = ⟪w₀, w₀⟫ / c := Real.sq_sqrt hk.le
    set w := a⁻¹ • w₀
    have hxw' : ⟪(x : V), w⟫ = 0 := by simp [w, hxw]
    have hww : ⟪w, w⟫ = c := by
      simp only [w, real_pseudoInner_smul_left,
        pseudoInner_smul_right]
      field_simp [NeZero.ne c, ha.ne']
      rw [ha2]
      field_simp [NeZero.ne c]
    refine key (fun u ↦ Real.cos (a * (u - t₀)) • (x : V) + Real.sin (a * (u - t₀)) • w)
      (by fun_prop) (fun u ↦ cos_smul_add_sin_smul_mem hx hxw' hww _) (by simp) ?_ ?_
      fun γ hγ ↦ acceleration_eq_zero_of_coe_eq_cos_sin hcov γ hxw' hww a t₀ hγ
    · have harg : HasDerivAt (fun u ↦ a * (u - t₀)) a t₀ := by
        simpa using ((hasDerivAt_id t₀).sub_const t₀).const_mul a
      have hσ : HasDerivAt
          (fun u ↦ Real.cos (a * (u - t₀)) • (x : V) + Real.sin (a * (u - t₀)) • w)
          ((-Real.sin (a * (t₀ - t₀)) * a) • (x : V) + (Real.cos (a * (t₀ - t₀)) * a) • w) t₀ :=
        (((Real.hasDerivAt_cos _).comp t₀ harg).smul_const (x : V)).add
          (((Real.hasDerivAt_sin _).comp t₀ harg).smul_const w)
      rw [hσ.deriv]
      simp [w, smul_smul, ha.ne']
    · intro u
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hxs)
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hws))

variable [ContMDiffCovariantDerivative cov 1]

/-- Every geodesic of a pseudosphere is a plane section (O'Neill, Proposition 4.28): on a
connected open parameter domain, a curve of zero acceleration stays in the plane through `0`
spanned by its position `γ t₀` and its velocity `(ι ∘ γ)'(t₀)` at any time `t₀` of the domain. By
uniqueness it agrees there with the plane geodesic of `exists_acceleration_eq_zero`. -/
lemma coe_mem_span_of_acceleration_eq_zero (hcov : cov.IsPseudoLeviCivitaConnection)
    {γ : C^1⟮𝓘(ℝ), ℝ; (𝓡 n), pseudosphere V c⟯} {s : Set ℝ} (hs : IsOpen s)
    (hsc : IsPreconnected s) (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) (𝓡 n) 2 γ t)
    (ha : ∀ t ∈ s, cov.acceleration γ t = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s) :
    ∀ t ∈ s, (γ t : V) ∈
      Submodule.span ℝ {(γ t₀ : V), deriv (fun u ↦ (γ u : V)) t₀} := by
  obtain ⟨β, hβ, hβv, hβa, hβs⟩ := exists_acceleration_eq_zero hcov (velocity (𝓡 n) γ t₀) t₀
  have hd : mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) (velocity (𝓡 n) γ t₀).proj
      (velocity (𝓡 n) γ t₀).2 = deriv (fun u ↦ (γ u : V)) t₀ :=
    (IsQuadricImmersion.deriv_comp_eq_mvfderiv_velocity
      (ι := (⟨(↑), contMDiff_coe_pseudosphere⟩ : C^1⟮(𝓡 n), pseudosphere V c; 𝓘(ℝ, V), V⟯))
      ((contMDiff_coe_pseudosphere (m := 1) (γ t₀)).mdifferentiableAt one_ne_zero)
      (((hγ t₀ ht₀).mdifferentiableAt two_ne_zero))).symm
  have heq := cov.eqOn_of_acceleration_eq_zero hs hsc hγ (fun t _ ↦ (hβ t).of_le (by norm_num))
    ha (fun t _ ↦ hβa t) ht₀ hβv.symm
  intro t ht
  rw [heq ht]
  have := hβs t
  rwa [hd] at this

end PseudoRiemannian.pseudosphere
