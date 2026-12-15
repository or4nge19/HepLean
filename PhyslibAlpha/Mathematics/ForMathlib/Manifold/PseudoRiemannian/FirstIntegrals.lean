/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Acceleration
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricPullback
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Killing
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Energy and Killing momentum along curves

For a metric connection, the derivative of `⟪γ', γ'⟫` along a `C²` curve is twice its pairing
with the covariant acceleration.

## i. Overview

For a Killing field `X` and a torsion-free metric connection, the
derivative of `⟪X, γ'⟫` is the pairing of `X` with the acceleration. Hence both quantities are
constant on every preconnected open set of parameters on which the acceleration vanishes: along a
geodesic, `⟪γ', γ'⟫` and `⟪X, γ'⟫` are constant (O'Neill, Lemma 9.26 for the second). All
signatures are allowed, null velocities included.

## ii. Key results

* `PseudoRiemannian.deriv_inner_velocity`, `PseudoRiemannian.IsKilling.deriv_inner_velocity`: the
  derivatives of `⟪γ', γ'⟫` and of `⟪X, γ'⟫`.
* `PseudoRiemannian.inner_velocity_eq_of_acceleration_eq_zero`: `⟪γ', γ'⟫` is constant along a
  geodesic.
* `PseudoRiemannian.IsKilling.inner_velocity_eq_of_acceleration_eq_zero`: the **conservation
  lemma**, `⟪X, γ'⟫` is constant along a geodesic (O'Neill, Lemma 9.26).

## iii. Table of contents

- A. Energy and Killing momentum along curves

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Lemma 9.26.
-/

/-!
## A. Energy and Killing momentum along curves
-/

public section

open Bundle CovariantDerivative
open scoped Manifold ContDiff

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯} {t : ℝ}

/-- The derivative of the energy: `d/dt ⟪γ', γ'⟫ = 2 ⟪∇_t γ', γ'⟫` for a metric connection, in
every signature, stationary and null curves included. -/
lemma deriv_inner_velocity (hcov : cov.IsPseudoMetricCompatible)
    (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    deriv (fun u ↦ pseudoInner ℝ (velocity I γ u).2 (velocity I γ u).2) t =
      2 * pseudoInner ℝ (cov.acceleration γ t)
        (show TangentSpace I (γ t) from (velocity I γ t).2) := by
  have hv := (hγ.velocity_pullback (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
  have h := hcov.deriv_inner_covDerivAlong γ hv hv
  rw [← acceleration_eq_covDerivAlong] at h
  change deriv (fun u ↦ pseudoInner ℝ (velocity I γ u).2 (velocity I γ u).2) t =
    pseudoInner ℝ (cov.acceleration γ t) (show TangentSpace I (γ t) from (velocity I γ t).2) +
    pseudoInner ℝ (show TangentSpace I (γ t) from (velocity I γ t).2) (cov.acceleration γ t) at h
  rw [h, real_pseudoInner_comm _ (show TangentSpace I (γ t) from
    (velocity I γ t).2)]
  ring

/-- The derivative of the Killing momentum: `d/dt ⟪X, γ'⟫ = ⟪X, ∇_t γ'⟫` for a Killing field `X`
and a torsion-free metric connection. The Killing equation cancels the term `⟪∇_{γ'} X, γ'⟫`. -/
lemma IsKilling.deriv_inner_velocity {X : ∀ x : M, TangentSpace I x}
    (hX : IsKilling I X) (hcov : cov.IsPseudoMetricCompatible) (hT : cov.torsion = 0)
    (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    deriv (fun u ↦ pseudoInner ℝ (X (γ u))
      (show TangentSpace I (γ u) from (velocity I γ u).2)) t =
        pseudoInner ℝ (X (γ t)) (cov.acceleration γ t) := by
  have hv := (hγ.velocity_pullback (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
  have hXt := hX.mdifferentiable (γ t)
  have hXγ := hXt.pullback_section ((γ.contMDiff t).mdifferentiableAt one_ne_zero)
  have h := hcov.deriv_inner_covDerivAlong γ hXγ hv
  rw [cov.covDerivAlong_apply_section γ hXt ((γ.contMDiff t).mdifferentiableAt one_ne_zero),
    ← acceleration_eq_covDerivAlong] at h
  have hskew := ((isKilling_iff_cov hcov hT).mp hX).2 (γ t)
    (velocity I γ t).2 (velocity I γ t).2
  rw [real_pseudoInner_comm _ (show TangentSpace I (γ t) from
    (velocity I γ t).2)] at hskew
  have hz : pseudoInner ℝ (cov X (γ t) (velocity I γ t).2)
      (show TangentSpace I (γ t) from (velocity I γ t).2) = 0 := by linarith
  change deriv (fun u ↦ pseudoInner ℝ (X (γ u))
    (show TangentSpace I (γ u) from (velocity I γ u).2)) t =
      pseudoInner ℝ (cov X (γ t) (velocity I γ t).2)
        (show TangentSpace I (γ t) from (velocity I γ t).2) +
      pseudoInner ℝ (X (γ t)) (cov.acceleration γ t) at h
  simpa only [hz, zero_add] using h

/-- `⟪γ', γ'⟫` is constant on a preconnected open set of parameters on which the acceleration
vanishes, for a metric connection. -/
lemma inner_velocity_eq_of_acceleration_eq_zero (hcov : cov.IsPseudoMetricCompatible)
    {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s)
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 γ t)
    (ha : ∀ t ∈ s, cov.acceleration γ t = 0)
    {a b : ℝ} (haS : a ∈ s) (hbS : b ∈ s) :
    pseudoInner ℝ (velocity I γ a).2 (velocity I γ a).2 =
      pseudoInner ℝ (velocity I γ b).2 (velocity I γ b).2 := by
  refine hs.is_const_of_deriv_eq_zero (f := fun u ↦
    pseudoInner ℝ (velocity I γ u).2 (velocity I γ u).2) hsc ?_ ?_ haS hbS
  · intro t ht
    have hv := ((hγ t ht).velocity (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (hv.pseudoInner_bundle hv)).differentiableWithinAt
  · intro t ht
    rw [deriv_inner_velocity hcov (hγ t ht), ha t ht]
    change 2 * pseudoInner ℝ (0 : TangentSpace I (γ t))
      (show TangentSpace I (γ t) from (velocity I γ t).2) = 0
    exact (congrArg (fun r : ℝ ↦ 2 * r) (pseudoInner_zero_left
      (show TangentSpace I (γ t) from (velocity I γ t).2))).trans (mul_zero 2)

/-- The **conservation lemma** (O'Neill, Lemma 9.26): for a Killing field `X` and a torsion-free
metric connection, `⟪X, γ'⟫` is constant on a preconnected open set of parameters on which the
acceleration of `γ` vanishes. -/
lemma IsKilling.inner_velocity_eq_of_acceleration_eq_zero
    {X : ∀ x : M, TangentSpace I x} (hX : IsKilling I X)
    (hcov : cov.IsPseudoMetricCompatible) (hT : cov.torsion = 0)
    {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s)
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 γ t)
    (ha : ∀ t ∈ s, cov.acceleration γ t = 0)
    {a b : ℝ} (haS : a ∈ s) (hbS : b ∈ s) :
    pseudoInner ℝ (X (γ a)) (show TangentSpace I (γ a) from (velocity I γ a).2) =
      pseudoInner ℝ (X (γ b)) (show TangentSpace I (γ b) from (velocity I γ b).2) := by
  refine hs.is_const_of_deriv_eq_zero (f := fun u ↦ pseudoInner ℝ (X (γ u))
    (show TangentSpace I (γ u) from (velocity I γ u).2)) hsc ?_ ?_ haS hbS
  · intro t ht
    have hv := ((hγ t ht).velocity (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
    have hXt := (hX.mdifferentiable (γ t)).comp t
      ((γ.contMDiff t).mdifferentiableAt one_ne_zero)
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (hXt.pseudoInner_bundle hv)).differentiableWithinAt
  · intro t ht
    rw [hX.deriv_inner_velocity hcov hT (hγ t ht), ha t ht]
    simp

end PseudoRiemannian
