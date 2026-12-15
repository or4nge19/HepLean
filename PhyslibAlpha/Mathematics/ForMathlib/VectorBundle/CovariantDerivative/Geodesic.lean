/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Spray
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Acceleration
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Coordinates
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.InteriorBoundary
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Inward
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Maximal
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.FiberBundle.T2
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Geodesics of a connection

A geodesic of a connection `∇` on the tangent bundle is a curve whose velocity is an integral
curve of the geodesic spray (O'Neill, Proposition 3.28): within a parameter set `s`
(`CovariantDerivative.IsGeodesicOn`), which may be a closed or half-open interval along which the
curve meets the boundary or the corners of `M`, or on a neighbourhood of a parameter
(`CovariantDerivative.IsGeodesicAt`, the `isGeodAt` of Mathlib PR #36036). Equivalently the
velocity within `s` is differentiable within `s` and the acceleration within `s` vanishes, which is
O'Neill's definition of a geodesic, with no hypothesis on `s`. Integral curves of the spray are the
velocities of geodesics. Geodesics exist through every interior point of `M` with every initial
velocity, they are unique on every preconnected parameter set, closed ends and corners included,
and affine changes of parameter carry geodesics to geodesics.

## i. Overview

In a chart `φ = extChartAt I x₀` a `C²` curve defined on `ℝ` has zero acceleration exactly when its
chart representative solves `(φ ∘ γ)'' + Γ((φ ∘ γ)', (φ ∘ γ)') = 0`, for the connection
coefficients `Γ = cov.connectionCoeff x₀`. On a neighbourhood of a parameter such a curve is a
geodesic exactly where its acceleration vanishes. For a `C¹` connection on a `C³` boundaryless
Hausdorff manifold such curves exist near any parameter with any initial velocity and agree on
every open preconnected parameter set on which two of them share a velocity. For a Levi-Civita
connection `Γ` is given by the Christoffel symbols of the metric
(`CovariantDerivative.IsPseudoLeviCivitaConnection.acceleration_eq_zero_iff`), and the geodesic
first integrals are `PseudoRiemannian.inner_velocity_eq_of_acceleration_eq_zero` and
`PseudoRiemannian.IsKilling.inner_velocity_eq_of_acceleration_eq_zero`.

* `CovariantDerivative.IsGeodesicOn`: geodesics within a parameter set.
* `CovariantDerivative.IsGeodesicAt`: geodesics near a parameter.

**Implementation notes**

`CovariantDerivative.IsGeodesicOn` is Mathlib's `IsMIntegralCurveOn` for the velocity within `s`
and the spray, so it keeps that convention: at a parameter isolated in `s` every curve qualifies.
It restricts to subsets of unique differentiability (`CovariantDerivative.IsGeodesicOn.mono`), in
particular to subintervals. The object beats TauCeti's `IsGeodesicCurveOn` (Levi-Civita connection
of a Riemannian metric, `C²` curves on sets of unique differentiability) and Mathlib PR #36036's
`isGeodAt` (germs at a parameter) by being a geodesic of any connection on the tangent bundle,
within any parameter set, corners included; O'Neill's Proposition 3.28 then holds with no
hypothesis on `s`, any rank and a `C¹` manifold (O'Neill: smooth curves on open intervals,
Levi-Civita connections).

A `C¹` curve here is a `C¹` map defined on all of `ℝ`, as in `CovariantDerivative.acceleration`;
`CovariantDerivative.exists_acceleration_eq_zero` composes a solution of the geodesic system with a
smooth map that is the identity near the initial time (`Real.exists_contDiff_eqOn_id_mapsTo_Ioo`),
so the curve produced is `C²` on `ℝ` but a geodesic only on an interval around the initial time.

## ii. Key results

* `CovariantDerivative.isGeodesicOn_iff_accelerationWithin_eq_zero`: geodesics are the curves of
  zero acceleration (O'Neill, Proposition 3.28, within any parameter set).
* `IsMIntegralCurveOn.isGeodesicOn_proj`, `IsMIntegralCurveOn.velocityWithin_proj_eq`: an integral
  curve of the spray is the velocity of a geodesic (O'Neill, Proposition 3.28).
* `CovariantDerivative.isGeodesicOn_iff_forall_isGeodesicAt`,
  `CovariantDerivative.isGeodesicAt_iff`: geodesics within open sets and near parameters.
* `CovariantDerivative.IsGeodesicOn.mono`, `CovariantDerivative.IsGeodesicOn.congr`,
  `CovariantDerivative.IsGeodesicAt.congr_of_eventuallyEq`,
  `CovariantDerivative.isGeodesicOn_const`, `CovariantDerivative.isGeodesicOn_singleton`:
  restriction, congruence and the boundary cases.
* `CovariantDerivative.exists_isGeodesicAt`: geodesics exist through every interior point with
  every initial velocity (O'Neill, Lemma 3.22).
* `CovariantDerivative.exists_isGeodesicOn_Ico_of_isStrictlyInward`: on a polyhedral model range,
  every strictly inward vector is the initial velocity of a geodesic on some `[0, ε)`.
* `CovariantDerivative.IsGeodesicOn.eqOn`: two geodesics on a preconnected parameter set with the
  same velocity at one parameter agree, boundary and corners included (O'Neill, Lemma 3.23).
* `CovariantDerivative.IsGeodesicOn.comp_mul_add`, `IsMIntegralCurveOn.smul_comp_mul_add`: affine
  changes of parameter carry geodesics to geodesics (O'Neill, Lemma 3.26), and rescaled integral
  curves of the spray to integral curves; translation and reversal are
  `CovariantDerivative.IsGeodesicOn.comp_add` and `CovariantDerivative.IsGeodesicOn.comp_neg`.
* `CovariantDerivative.isGeodesicAt_iff_eventually_acceleration_eq_zero`,
  `CovariantDerivative.isGeodesicOn_iff_acceleration_eq_zero`: geodesics among curves on `ℝ` with
  differentiable velocity.
* `continuousLinearMapAt_velocityWithin`,
  `CovariantDerivative.continuousLinearMapAt_accelerationWithin`:
  the coordinate formulae within a set, including one-sided derivatives.
* `CovariantDerivative.velocity_acceleration_eq_iff`,
  `CovariantDerivative.exists_curve_velocity_acceleration`:
  coordinate description and realisation of the two-jet of a curve.
* `continuousLinearMapAt_velocity`, `CovariantDerivative.continuousLinearMapAt_acceleration`: the
  velocity and the acceleration in a chart.
* `CovariantDerivative.acceleration_eq_zero_iff`: the geodesic equation in a chart (O'Neill,
  Corollary 3.21).
* `CovariantDerivative.exists_acceleration_eq_zero`,
  `CovariantDerivative.eqOn_of_acceleration_eq_zero`: `C²` curves on `ℝ` of zero acceleration near
  a parameter exist and are unique, on a boundaryless manifold (O'Neill, Lemmas 3.22 and 3.23).
* `CovariantDerivative.acceleration_comp_affine`: the acceleration under an affine change of
  parameter.
* `CovariantDerivative.hasDerivAt_extChartAt_of_acceleration_eq_zero`,
  `CovariantDerivative.exists_acceleration_eq_zero_of_hasDerivAt`: zero acceleration and the spray
  in a chart.

## iii. Table of contents

- A. A smooth reparametrization that is the identity near `0`
- B. Geodesics as integral curves of the spray
- C. Velocity and acceleration in a chart
- D. Local existence
- E. Uniqueness
- F. Affine reparametrizations and constant curves
- G. Geodesics from solutions in a chart

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Corollary 3.21, Lemmas 3.22, 3.23 and 3.26, Proposition 3.28).
-/

open Bundle Set Filter Metric NormedSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology

/-!
## A. A smooth reparametrization that is the identity near `0`
-/

namespace Real

public section

/-- For `δ > 0` there is a smooth map of `ℝ` into `(-δ, δ)` that is the identity on
`[-δ / 2, δ / 2]`: `s ↦ s ψ(s)` for a bump function `ψ` that is `1` on `[-δ / 2, δ / 2]` and
supported in `(-3δ / 4, 3δ / 4)`. -/
lemma exists_contDiff_eqOn_id_mapsTo_Ioo {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ EqOn h id (Icc (-(δ / 2)) (δ / 2)) ∧
      ∀ s, h s ∈ Ioo (-δ) δ := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨δ / 2, 3 * δ / 4, by positivity, by linarith⟩
  refine ⟨fun s ↦ s * ψ s, contDiff_id.mul ψ.contDiff, fun s hs ↦ ?_, fun s ↦ ?_⟩
  · have hs' : s ∈ closedBall (0 : ℝ) ψ.rIn := by
      rw [Real.closedBall_eq_Icc]
      simpa using hs
    simp [ψ.one_of_mem_closedBall hs']
  · by_cases hs : s ∈ ball (0 : ℝ) ψ.rOut
    · rw [Real.ball_eq_Ioo] at hs
      have h0 := ψ.nonneg (x := s)
      have h1 := ψ.le_one (x := s)
      simp only [zero_sub, zero_add, ψ] at hs
      constructor <;> nlinarith [hs.1, hs.2]
    · have : ψ s = 0 := by
        rw [← Function.notMem_support, ψ.support_eq]
        exact hs
      simp [this, hδ]

end

end Real

/-!
## B. Geodesics as integral curves of the spray
-/

public section

/-- Integral curves of a vector field are local in the curve, near a parameter. -/
lemma IsMIntegralCurveAt.congr_of_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {γ γ' : ℝ → M} {v : (x : M) → TangentSpace I x}
    {t₀ : ℝ} (h : IsMIntegralCurveAt γ v t₀) (hγ : γ' =ᶠ[𝓝 t₀] γ) :
    IsMIntegralCurveAt γ' v t₀ := by
  obtain ⟨s, hs, h⟩ := isMIntegralCurveAt_iff.mp h
  obtain ⟨u, hu, heq⟩ := hγ.exists_mem
  exact isMIntegralCurveAt_iff.mpr
    ⟨s ∩ u, inter_mem hs hu, (h.mono inter_subset_left).congr fun _ ht ↦ heq ht.2⟩

/-- An affine map of the line has its slope as derivative within every set. -/
lemma hasMFDerivWithinAt_mul_add (a b : ℝ) (s : Set ℝ) (t : ℝ) :
    HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun t ↦ a * t + b) s t ((1 : ℝ →L[ℝ] ℝ).smulRight a) := by
  have hd : HasDerivAt (fun t ↦ a * t + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.mpr hd.hasDerivWithinAt.hasFDerivWithinAt

namespace CovariantDerivative

section IntegralCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- **Geodesics** within a parameter set `s` (O'Neill, Proposition 3.28): the velocity within `s`
is an integral curve of the geodesic spray within `s`. The set `s` may be a closed or half-open
interval, and the curve may meet the boundary and the corners of `M`. -/
@[expose] def IsGeodesicOn (γ : ℝ → M) (s : Set ℝ) : Prop :=
  IsMIntegralCurveOn (velocityWithin I γ s) cov.geodesicSpray s

/-- A geodesic near `t₀`: the velocity is an integral curve of the geodesic spray on a
neighbourhood of `t₀`. It is the `isGeodAt` of Mathlib PR #36036. -/
@[expose] def IsGeodesicAt (γ : ℝ → M) (t₀ : ℝ) : Prop :=
  IsMIntegralCurveAt (velocity I γ) cov.geodesicSpray t₀

variable {cov} {γ : ℝ → M} {s : Set ℝ} {t t₀ : ℝ}

/-- A geodesic within `s` is a curve whose velocity within `s` is an integral curve of the spray. -/
lemma isGeodesicOn_iff_isMIntegralCurveOn :
    cov.IsGeodesicOn γ s ↔ IsMIntegralCurveOn (velocityWithin I γ s) cov.geodesicSpray s :=
  Iff.rfl

/-- A geodesic near `t₀` is a curve whose velocity is an integral curve of the spray near `t₀`. -/
lemma isGeodesicAt_iff_isMIntegralCurveAt :
    cov.IsGeodesicAt γ t₀ ↔ IsMIntegralCurveAt (velocity I γ) cov.geodesicSpray t₀ :=
  Iff.rfl

/-- Every curve is a geodesic on the empty parameter set. -/
@[simp] lemma isGeodesicOn_empty : cov.IsGeodesicOn γ ∅ := fun _ ht ↦ ht.elim

/-- On a single parameter every curve is a geodesic, Mathlib's convention for integral curves. -/
@[simp] lemma isGeodesicOn_singleton : cov.IsGeodesicOn γ {t} :=
  isMIntegralCurveOn_singleton _ t

/-- A constant curve is a geodesic on every parameter set. -/
@[simp] lemma isGeodesicOn_const (p : M) : cov.IsGeodesicOn (fun _ ↦ p) s := by
  have hv : velocityWithin I (fun _ : ℝ ↦ p) s = fun _ ↦ ⟨p, 0⟩ :=
    funext (velocityWithin_const p s)
  rw [isGeodesicOn_iff_isMIntegralCurveOn, hv]
  exact (isMIntegralCurve_const (cov.geodesicSpray_zero p)).isMIntegralCurveOn s

/-- Geodesics on `s` depend only on the curve on `s`. -/
lemma IsGeodesicOn.congr (h : cov.IsGeodesicOn γ s) {γ' : ℝ → M} (hγ : EqOn γ' γ s) :
    cov.IsGeodesicOn γ' s :=
  IsMIntegralCurveOn.congr h fun _ ht ↦ velocityWithin_congr hγ (hγ ht)

/-- Being a geodesic on `s` depends only on the curve on `s`. -/
lemma isGeodesicOn_congr {γ' : ℝ → M} (hγ : EqOn γ' γ s) :
    cov.IsGeodesicOn γ' s ↔ cov.IsGeodesicOn γ s :=
  ⟨fun h ↦ h.congr hγ.symm, fun h ↦ h.congr hγ⟩

/-- The projection of an integral curve of the spray has derivative within `s` the curve itself. -/
lemma _root_.IsMIntegralCurveOn.hasMFDerivWithinAt_proj {c : ℝ → TangentBundle I M}
    (hc : IsMIntegralCurveOn c cov.geodesicSpray s) (ht : t ∈ s) :
    HasMFDerivWithinAt 𝓘(ℝ) I (fun u ↦ (c u).proj) s t ((1 : ℝ →L[ℝ] ℝ).smulRight (c t).2) :=
  ((Bundle.hasMFDerivAt_proj (IB := I) (c t)).comp_hasMFDerivWithinAt t (hc t ht)).congr_mfderiv
    (ContinuousLinearMap.ext_ring rfl)

/-- At a parameter where `s` has unique derivatives, an integral curve of the spray on `s` is the
velocity within `s` of its projection (O'Neill, Proposition 3.28). -/
lemma _root_.IsMIntegralCurveOn.velocityWithin_proj_eq {c : ℝ → TangentBundle I M}
    (hc : IsMIntegralCurveOn c cov.geodesicSpray s) (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t) :
    velocityWithin I (fun u ↦ (c u).proj) s t = c t := by
  have hd := (hc.hasMFDerivWithinAt_proj ht).mfderivWithin hs.uniqueMDiffWithinAt
  simp only [velocityWithin, hd]
  exact congrArg (TotalSpace.mk' E (c t).proj) (one_smul ℝ (c t).2)

/-- On a set of unique differentiability, the projection of an integral curve of the spray is a
geodesic (O'Neill, Proposition 3.28). -/
lemma _root_.IsMIntegralCurveOn.isGeodesicOn_proj {c : ℝ → TangentBundle I M}
    (hc : IsMIntegralCurveOn c cov.geodesicSpray s) (hs : UniqueDiffOn ℝ s) :
    cov.IsGeodesicOn (fun u ↦ (c u).proj) s :=
  hc.congr fun _ ht ↦ hc.velocityWithin_proj_eq ht (hs _ ht)

/-- A geodesic has its velocity within `s` as derivative within `s`. -/
lemma IsGeodesicOn.hasMFDerivWithinAt (h : cov.IsGeodesicOn γ s) (ht : t ∈ s) :
    HasMFDerivWithinAt 𝓘(ℝ) I γ s t ((1 : ℝ →L[ℝ] ℝ).smulRight (velocityWithin I γ s t).2) :=
  IsMIntegralCurveOn.hasMFDerivWithinAt_proj h ht

lemma IsGeodesicOn.mdifferentiableWithinAt (h : cov.IsGeodesicOn γ s) (ht : t ∈ s) :
    MDifferentiableWithinAt 𝓘(ℝ) I γ s t :=
  (h.hasMFDerivWithinAt ht).mdifferentiableWithinAt

/-- A geodesic on `s` is continuous on `s`. -/
lemma IsGeodesicOn.continuousOn (h : cov.IsGeodesicOn γ s) : ContinuousOn γ s :=
  fun _ ht ↦ (h.mdifferentiableWithinAt ht).continuousWithinAt

/-- A geodesic on `s` is a geodesic on every subset of unique differentiability, such as a
subinterval. -/
lemma IsGeodesicOn.mono {s' : Set ℝ} (h : cov.IsGeodesicOn γ s) (hs' : s' ⊆ s)
    (hu : UniqueDiffOn ℝ s') : cov.IsGeodesicOn γ s' :=
  (IsMIntegralCurveOn.mono h hs').congr fun _ ht ↦
    velocityWithin_subset hs' (hu _ ht) (h.mdifferentiableWithinAt (hs' ht))

/-- On an open set, geodesics are the curves whose velocity is an integral curve of the spray. -/
lemma isGeodesicOn_iff_isMIntegralCurveOn_velocity (hs : IsOpen s) :
    cov.IsGeodesicOn γ s ↔ IsMIntegralCurveOn (velocity I γ) cov.geodesicSpray s := by
  have heq : EqOn (velocityWithin I γ s) (velocity I γ) s := fun _ ht ↦
    velocityWithin_of_mem_nhds (hs.mem_nhds ht)
  exact ⟨fun h ↦ IsMIntegralCurveOn.congr h heq.symm, fun h ↦ IsMIntegralCurveOn.congr h heq⟩

/-- On an open set, a curve is a geodesic exactly when it is a geodesic near each parameter. -/
lemma isGeodesicOn_iff_forall_isGeodesicAt (hs : IsOpen s) :
    cov.IsGeodesicOn γ s ↔ ∀ t ∈ s, cov.IsGeodesicAt γ t :=
  (isGeodesicOn_iff_isMIntegralCurveOn_velocity hs).trans
    (isMIntegralCurveOn_iff_isMIntegralCurveAt hs)

/-- A curve is a geodesic near `t₀` exactly when it is a geodesic within a neighbourhood of `t₀`. -/
lemma isGeodesicAt_iff : cov.IsGeodesicAt γ t₀ ↔ ∃ s ∈ 𝓝 t₀, cov.IsGeodesicOn γ s := by
  constructor
  · intro h
    obtain ⟨s, hs, hc⟩ := isMIntegralCurveAt_iff.mp h
    exact ⟨interior s, interior_mem_nhds.mpr hs,
      (isGeodesicOn_iff_isMIntegralCurveOn_velocity isOpen_interior).mpr (hc.mono interior_subset)⟩
  · rintro ⟨s, hs, h⟩
    exact (isGeodesicOn_iff_forall_isGeodesicAt isOpen_interior).mp
      (h.mono interior_subset isOpen_interior.uniqueDiffOn) t₀ (mem_interior_iff_mem_nhds.mpr hs)

/-- A geodesic on a neighbourhood of `t₀` is a geodesic near `t₀`. -/
lemma IsGeodesicOn.isGeodesicAt (h : cov.IsGeodesicOn γ s) (hs : s ∈ 𝓝 t₀) :
    cov.IsGeodesicAt γ t₀ :=
  isGeodesicAt_iff.mpr ⟨s, hs, h⟩

/-- A constant curve is a geodesic near every parameter. -/
lemma isGeodesicAt_const (p : M) : cov.IsGeodesicAt (fun _ ↦ p) t₀ :=
  (isGeodesicOn_const (s := univ) p).isGeodesicAt univ_mem

/-- Geodesics near `t₀` depend only on the germ of the curve at `t₀`. -/
lemma IsGeodesicAt.congr_of_eventuallyEq (h : cov.IsGeodesicAt γ t₀) {γ' : ℝ → M}
    (hγ : γ' =ᶠ[𝓝 t₀] γ) : cov.IsGeodesicAt γ' t₀ := by
  obtain ⟨s, hs, hg⟩ := isGeodesicAt_iff.mp h
  obtain ⟨u, hu, heq⟩ := hγ.exists_mem
  refine isGeodesicAt_iff.mpr ⟨interior (s ∩ u), interior_mem_nhds.mpr (inter_mem hs hu), ?_⟩
  exact (hg.mono (interior_subset.trans inter_subset_left) isOpen_interior.uniqueDiffOn).congr
    fun _ ht ↦ heq (interior_subset ht).2

/-- **Geodesics are the curves of zero acceleration** (O'Neill, Proposition 3.28, within any
parameter set): a curve is a geodesic within `s` exactly when its velocity within `s` is
differentiable within `s` and its acceleration within `s` vanishes. Beats O'Neill (smooth curves on
open intervals, Levi-Civita connections) by holding within every parameter set, closed ends and
isolated parameters included, for every connection on the tangent bundle of a `C¹` manifold with
corners, in any rank. -/
lemma isGeodesicOn_iff_accelerationWithin_eq_zero :
    cov.IsGeodesicOn γ s ↔
      (∀ t ∈ s, MDifferentiableWithinAt 𝓘(ℝ) I.tangent (velocityWithin I γ s) s t) ∧
        ∀ t ∈ s, cov.accelerationWithin γ s t = 0 := by
  have key (t : ℝ) : HasMFDerivWithinAt 𝓘(ℝ) I.tangent (velocityWithin I γ s) s t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (cov.geodesicSpray (velocityWithin I γ s t))) ↔
      MDifferentiableWithinAt 𝓘(ℝ) I.tangent (velocityWithin I γ s) s t ∧
        cov.accelerationWithin γ s t = 0 := by
    by_cases hacc : AccPt t (𝓟 s)
    · exact cov.hasMFDerivWithinAt_velocityWithin_iff hacc.uniqueDiffWithinAt
    · exact iff_of_true (hasMFDerivWithinAt_of_not_accPt hacc _)
        ⟨mdifferentiableWithinAt_of_not_accPt hacc, cov.accelerationWithin_zero_of_not_accPt hacc⟩
  exact ⟨fun h ↦ ⟨fun t ht ↦ ((key t).mp (h t ht)).1, fun t ht ↦ ((key t).mp (h t ht)).2⟩,
    fun h t ht ↦ (key t).mpr ⟨h.1 t ht, h.2 t ht⟩⟩

/-- If `a t + b` is a limit point of `s`, then `t` is one of the preimage of `s`, for `a ≠ 0`. -/
lemma _root_.accPt_preimage_mul_add {a b t : ℝ} (ha : a ≠ 0) (h : AccPt (a * t + b) (𝓟 s)) :
    AccPt t (𝓟 ((fun u ↦ a * u + b) ⁻¹' s)) := by
  rw [accPt_iff_frequently] at h ⊢
  have hψ : Tendsto (fun y ↦ (y - b) / a) (𝓝 (a * t + b)) (𝓝 t) := by
    have hc : Continuous fun y : ℝ ↦ (y - b) / a := by fun_prop
    simpa [ha] using hc.tendsto (a * t + b)
  refine hψ.frequently (h.mono fun y hy ↦ ⟨?_, ?_⟩)
  · intro hyt
    exact hy.1 (by rw [← hyt]; field_simp; ring)
  · have hy' : a * ((y - b) / a) + b = y := by
      field_simp
      ring
    simp only [Set.mem_preimage]
    rw [hy']
    exact hy.2

/-- **Homogeneity of the spray along integral curves**: scaling the fibres by `a` and changing the
parameter by `t ↦ a t + b` carries an integral curve of the spray to an integral curve of the
spray, for every `a`, `a = 0` included, with no hypothesis on the connection or on `s`. -/
lemma _root_.IsMIntegralCurveOn.smul_comp_mul_add {c : ℝ → TangentBundle I M}
    (hc : IsMIntegralCurveOn c cov.geodesicSpray s) (a b : ℝ) :
    IsMIntegralCurveOn
      (fun t ↦ (⟨(c (a * t + b)).proj, a • (c (a * t + b)).2⟩ : TangentBundle I M))
      cov.geodesicSpray ((fun t ↦ a * t + b) ⁻¹' s) := fun t ht ↦ by
  have hm := (Bundle.hasMFDerivAt_smul_fibre (IB := I) a (c (a * t + b))).mdifferentiableAt
    |>.hasMFDerivAt
  have hcomp : (1 : ℝ →L[ℝ] ℝ).smulRight
      (cov.geodesicSpray ⟨(c (a * t + b)).proj, a • (c (a * t + b)).2⟩) =
      mfderiv I.tangent I.tangent
        (fun w : TangentBundle I M ↦ (⟨w.proj, a • w.2⟩ : TangentBundle I M)) (c (a * t + b)) ∘L
      ((1 : ℝ →L[ℝ] ℝ).smulRight (cov.geodesicSpray (c (a * t + b))) ∘L
        (1 : ℝ →L[ℝ] ℝ).smulRight a) := by
    ext1
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, one_smul, map_smul]
    exact cov.geodesicSpray_smul a _
  rw [hcomp]
  exact hm.comp_hasMFDerivWithinAt t
    (HasMFDerivWithinAt.comp t (hc (a * t + b) ht) (hasMFDerivWithinAt_mul_add a b _ t) subset_rfl)

/-- Along a geodesic, the velocity within the preimage of `s` of `t ↦ γ (a t + b)` is `a` times
the velocity within `s` of `γ` at `a t + b`. -/
lemma IsGeodesicOn.velocityWithin_comp_mul_add (h : cov.IsGeodesicOn γ s) (a b : ℝ)
    (ht : t ∈ (fun t ↦ a * t + b) ⁻¹' s) :
    velocityWithin I (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) t =
      ⟨γ (a * t + b), a • (velocityWithin I γ s (a * t + b)).2⟩ := by
  by_cases hacc : AccPt t (𝓟 ((fun t ↦ a * t + b) ⁻¹' s))
  · have hcomp : (1 : ℝ →L[ℝ] ℝ).smulRight (a • (velocityWithin I γ s (a * t + b)).2) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (velocityWithin I γ s (a * t + b)).2 ∘L
          (1 : ℝ →L[ℝ] ℝ).smulRight a := by
      ext1
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply, one_smul]
    have hX : HasMFDerivWithinAt 𝓘(ℝ) I (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (a • (velocityWithin I γ s (a * t + b)).2)) :=
      ((h.hasMFDerivWithinAt ht).comp t (hasMFDerivWithinAt_mul_add a b _ t)
        subset_rfl).congr_mfderiv hcomp.symm
    simp only [velocityWithin, hX.mfderivWithin hacc.uniqueDiffWithinAt.uniqueMDiffWithinAt]
    exact congrArg (TotalSpace.mk' E _) (one_smul ℝ _)
  · rw [velocityWithin_of_not_accPt hacc]
    rcases eq_or_ne a 0 with rfl | ha
    · exact congrArg (TotalSpace.mk' E _) (zero_smul ℝ _).symm
    · have hz : (velocityWithin I γ s (a * t + b)).2 = 0 := by
        rw [velocityWithin_of_not_accPt fun h' ↦ hacc (accPt_preimage_mul_add ha h')]
      exact congrArg (TotalSpace.mk' E _) (by rw [hz, smul_zero]; rfl)

/-- **Affine reparametrization** (O'Neill, Lemma 3.26): `t ↦ γ (a t + b)` is a geodesic on the
preimage of `s`, for every `a` and `b`, `a = 0` included. Beats O'Neill (open intervals) by holding
within every parameter set. -/
lemma IsGeodesicOn.comp_mul_add (h : cov.IsGeodesicOn γ s) (a b : ℝ) :
    cov.IsGeodesicOn (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) :=
  (IsMIntegralCurveOn.smul_comp_mul_add h a b).congr fun _ ht ↦
    h.velocityWithin_comp_mul_add a b ht

/-- Translating the parameter carries geodesics to geodesics. -/
lemma IsGeodesicOn.comp_add (h : cov.IsGeodesicOn γ s) (b : ℝ) :
    cov.IsGeodesicOn (fun t ↦ γ (t + b)) ((fun t ↦ t + b) ⁻¹' s) := by
  simpa only [one_mul] using h.comp_mul_add 1 b

/-- Reversing the parameter carries geodesics to geodesics. -/
lemma IsGeodesicOn.comp_neg (h : cov.IsGeodesicOn γ s) :
    cov.IsGeodesicOn (fun t ↦ γ (-t)) ((fun t ↦ -t) ⁻¹' s) := by
  simpa only [neg_one_mul, add_zero] using h.comp_mul_add (-1) 0

variable (cov) in
/-- A curve whose velocity is differentiable near `t₀` is a geodesic near `t₀` exactly when its
acceleration vanishes near `t₀`. -/
lemma isGeodesicAt_iff_eventually_acceleration_eq_zero (γ : ℝ → M) {t₀ : ℝ}
    (hγ : ∀ᶠ t in 𝓝 t₀, MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) t) :
    cov.IsGeodesicAt γ t₀ ↔ ∀ᶠ t in 𝓝 t₀, cov.acceleration γ t = 0 := by
  constructor
  · intro hg
    filter_upwards [IsMIntegralCurveAt.mfderiv hg, hγ] with t ht hdt
    exact (cov.mfderiv_velocity_eq_geodesicSpray_iff γ hdt).mp ht
  · intro ha
    filter_upwards [ha, hγ] with t hat hdt
    refine hdt.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    exact ((cov.mfderiv_velocity_eq_geodesicSpray_iff γ hdt).mpr hat).trans (one_smul ℝ _).symm

variable (cov) in
/-- On an open set, a curve whose velocity is differentiable there is a geodesic exactly when its
acceleration vanishes there. -/
lemma isGeodesicOn_iff_acceleration_eq_zero (γ : ℝ → M) {s : Set ℝ}
    (hs : IsOpen s) (hγ : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) t) :
    cov.IsGeodesicOn γ s ↔ ∀ t ∈ s, cov.acceleration γ t = 0 := by
  rw [isGeodesicOn_iff_forall_isGeodesicAt hs]
  constructor
  · intro h t ht
    exact ((cov.isGeodesicAt_iff_eventually_acceleration_eq_zero γ
      (eventually_of_mem (hs.mem_nhds ht) hγ)).mp (h t ht)).self_of_nhds
  · intro h t ht
    exact (cov.isGeodesicAt_iff_eventually_acceleration_eq_zero γ
      (eventually_of_mem (hs.mem_nhds ht) hγ)).mpr (eventually_of_mem (hs.mem_nhds ht) h)

variable (cov) in
/-- A curve with differentiable velocity is a geodesic on `ℝ` exactly when its acceleration
vanishes. -/
lemma isGeodesicOn_univ_iff_acceleration_eq_zero (γ : ℝ → M)
    (hγ : MDifferentiable 𝓘(ℝ) I.tangent (velocity I γ)) :
    cov.IsGeodesicOn γ univ ↔ ∀ t, cov.acceleration γ t = 0 := by
  rw [cov.isGeodesicOn_iff_acceleration_eq_zero γ isOpen_univ fun t _ ↦ hγ t]
  simp only [mem_univ, forall_const]

end IntegralCurve

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative cov 1]

/-- **Local existence of geodesics** (O'Neill, Lemma 3.22): through every interior point of `M`,
with every initial velocity, there is a geodesic near `t₀`, for a `C¹` connection on the tangent
bundle of a `C³` manifold with corners. Its restrictions to `[t₀, t₀ + ε)` and `(t₀ - ε, t₀]` are
geodesics on those intervals (`CovariantDerivative.IsGeodesicOn.mono`). Beats O'Neill (Levi-Civita
connections of smooth metrics on manifolds without boundary) by its connection, its regularity and
the boundary of `M`. -/
lemma exists_isGeodesicAt {v : TangentBundle I M} (hv : I.IsInteriorPoint v.proj) (t₀ : ℝ) :
    ∃ γ : ℝ → M, velocity I γ t₀ = v ∧ cov.IsGeodesicAt γ t₀ := by
  obtain ⟨c, hc0, hc⟩ := exists_isMIntegralCurveAt_of_contMDiffAt t₀
    (cov.contMDiff_geodesicSpray_one v) ((Bundle.isInteriorPoint_totalSpace_iff v).mpr hv)
  have hvel : velocity I (fun t ↦ (c t).proj) =ᶠ[𝓝 t₀] c := cov.velocity_proj_eventuallyEq hc
  exact ⟨fun t ↦ (c t).proj, hvel.self_of_nhds.trans hc0, hc.congr_of_eventuallyEq hvel⟩

/-- **Geodesics from strictly inward vectors** (O'Neill, Lemma 3.22, at the boundary): when the
model range is a polyhedral cone, such as the half-space or the quadrant, every vector pointing
strictly inward is the initial velocity within `[0, ε)` of a geodesic on `[0, ε)`, for a `C¹`
connection on the tangent bundle of a `C³` manifold. -/
lemma exists_isGeodesicOn_Ico_of_isStrictlyInward {ι : Type*} {s : Finset ι}
    {ℓ : ι → E →L[ℝ] ℝ} (hI : range I = {y | ∀ j ∈ s, 0 ≤ ℓ j y}) {v : TangentBundle I M}
    (hv : I.IsStrictlyInward v.proj v.2) :
    ∃ ε > 0, ∃ γ : ℝ → M, cov.IsGeodesicOn γ (Ico 0 ε) ∧ velocityWithin I γ (Ico 0 ε) 0 = v := by
  have hprod : range I.tangent = range I ×ˢ range 𝓘(ℝ, E) := ModelWithCorners.range_prod
  have hIT : range I.tangent =
      {p : E × E | ∀ j ∈ s, 0 ≤ (ℓ j ∘L ContinuousLinearMap.fst ℝ E E) p} := by
    rw [hprod, hI, ModelWithCorners.Boundaryless.range_eq_univ]
    ext p
    simp
  have hin : I.tangent.IsStrictlyInward v (cov.geodesicSpray v) := by
    rw [ModelWithCorners.isStrictlyInward_iff_of_range_eq hIT]
    intro j hj h0 hne
    have hℓ : ℓ j ≠ 0 := fun h ↦ hne (by rw [h, ContinuousLinearMap.zero_comp])
    have h0' : ℓ j (extChartAt I v.proj v.proj) = 0 := by
      simpa [extChartAt_coe, TangentBundle.coe_chartAt_fst] using h0
    exact hv.pos hI hj h0' hℓ
  obtain ⟨c, hc0, ε, hε, hc⟩ := exists_isMIntegralCurveOn_Ico_of_isStrictlyInward hIT
    (cov.contMDiff_geodesicSpray_one v) hin 0
  rw [zero_add] at hc
  have h0 : (0 : ℝ) ∈ Ico 0 ε := left_mem_Ico.mpr hε
  exact ⟨ε, hε, fun t ↦ (c t).proj, hc.isGeodesicOn_proj (uniqueDiffOn_Ico 0 ε),
    (hc.velocityWithin_proj_eq h0 (uniqueDiffOn_Ico 0 ε 0 h0)).trans hc0⟩

end Existence

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]
  {α β : ℝ → M} {s : Set ℝ} {a : ℝ}

/-- Two geodesics on a preconnected parameter set with the same velocity at one parameter have
the same velocity on the whole set. -/
lemma IsGeodesicOn.eqOn_velocityWithin (hα : cov.IsGeodesicOn α s) (hβ : cov.IsGeodesicOn β s)
    (hs : IsPreconnected s) (ha : a ∈ s) (hab : velocityWithin I α s a = velocityWithin I β s a) :
    EqOn (velocityWithin I α s) (velocityWithin I β s) s := by
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  exact isMIntegralCurveOn_eqOn_of_contMDiffAt hs ha
    (fun _ _ ↦ cov.contMDiff_geodesicSpray_one _) hα hβ hab

/-- **Uniqueness of geodesics** (O'Neill, Lemma 3.23): two geodesics on a preconnected parameter
set with the same velocity at one parameter agree on the whole set, for a `C¹` connection on the
tangent bundle of a Hausdorff `C³` manifold. The set may have closed ends and the geodesics may run
along the boundary and the corners of `M`. Beats O'Neill (open intervals, smooth Levi-Civita
connections, no boundary) by the parameter set, the connection, its regularity and the boundary. -/
lemma IsGeodesicOn.eqOn (hα : cov.IsGeodesicOn α s) (hβ : cov.IsGeodesicOn β s)
    (hs : IsPreconnected s) (ha : a ∈ s) (hab : velocityWithin I α s a = velocityWithin I β s a) :
    EqOn α β s := fun _ ht ↦ congrArg TotalSpace.proj (hα.eqOn_velocityWithin hβ hs ha hab ht)

end Uniqueness

end CovariantDerivative

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-!
## C. Velocity and acceleration in a chart
-/

public section

section
variable {γ : ℝ → M} {s : Set ℝ} {t : ℝ} {p : M}

omit [FiniteDimensional ℝ E] in
/-- Read the velocity within a parameter set in any chart containing the point. -/
lemma continuousLinearMapAt_velocityWithin [IsManifold I 1 M]
    (hp : γ t ∈ (chartAt H p).source) (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ s t)
    (hs : UniqueDiffWithinAt ℝ s t) :
    (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ t)
      (velocityWithin I γ s t).2 = derivWithin (extChartAt I p ∘ γ) s t := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hp]
  have h := velocityWithin_comp_left (mdifferentiableAt_extChartAt (I := I) hp) hγ hs
  rw [velocityWithin_model_space] at h
  exact h.symm

end

omit [FiniteDimensional ℝ E] in
/-- The velocity in a chart: its readout in the tangent frame at `x₀` is the derivative of the
chart representative of the curve. -/
lemma continuousLinearMapAt_velocity [IsManifold I 1 M] {γ : ℝ → M} {x₀ : M} {t : ℝ}
    (ht : γ t ∈ (chartAt H x₀).source) (hγ : MDiffAt γ t) :
    (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ (γ t) (velocity I γ t).2 =
      deriv (extChartAt I x₀ ∘ γ) t := by
  have h := continuousLinearMapAt_velocityWithin (I := I) ht
    hγ.mdifferentiableWithinAt uniqueDiffWithinAt_univ
  rw [velocityWithin_univ, derivWithin_univ] at h
  exact h

omit [FiniteDimensional ℝ E] in
/-- The coordinate velocity, carried back by the tangent frame, is the velocity. -/
lemma symmL_deriv_eq_velocity [IsManifold I 1 M] {γ : ℝ → M} {x₀ : M} {t : ℝ}
    (ht : γ t ∈ (chartAt H x₀).source) (hγ : MDiffAt γ t) :
    (trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t) (deriv (extChartAt I x₀ ∘ γ) t) =
      (velocity I γ t).2 :=
  (congrArg ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t))
    (continuousLinearMapAt_velocity ht hγ).symm).trans
      (Trivialization.symmL_continuousLinearMapAt _ (by simpa using ht) _)

omit [FiniteDimensional ℝ E] in
/-- The frame readout of the velocity, as a point of the tangent bundle, is the coordinate
velocity. -/
lemma trivializationAt_velocity_snd [IsManifold I 1 M] {γ : ℝ → M} {x₀ : M} {t : ℝ}
    (ht : γ t ∈ (chartAt H x₀).source) (hγ : MDiffAt γ t) :
    ((trivializationAt E (TangentSpace I) x₀) (velocity I γ t)).2 =
      deriv (extChartAt I x₀ ∘ γ) t :=
  ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt_apply_of_mem ℝ
    (by simpa using ht) _).symm.trans (continuousLinearMapAt_velocity ht hγ)

omit [FiniteDimensional ℝ E] in
/-- Velocity in a chart, as a point of the tangent bundle. -/
lemma velocity_eq_mk_symmL [IsManifold I 1 M] {γ : ℝ → M} {x₀ : M} {t : ℝ}
    (ht : γ t ∈ (chartAt H x₀).source) (hγ : MDiffAt γ t) :
    velocity I γ t = ⟨γ t, (trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t)
      (deriv (extChartAt I x₀ ∘ γ) t)⟩ := by
  rw [symmL_deriv_eq_velocity ht hγ]
  rfl

end

namespace CovariantDerivative

section Chart

variable [IsManifold I 2 M] (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

public section

section
variable {γ : ℝ → M} {s : Set ℝ} {t : ℝ} {p : M}

/-- The acceleration in any chart, including one-sided derivatives at the endpoints of
a closed interval. Only the germ within the parameter set needs two derivatives. -/
lemma continuousLinearMapAt_accelerationWithin
    (hp : γ t ∈ (chartAt H p).source) (hγ : ContMDiffWithinAt 𝓘(ℝ) I 2 γ s t)
    (ht : t ∈ s) (hs : UniqueDiffOn ℝ s) :
    let x := extChartAt I p ∘ γ
    let v := derivWithin x s
    (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ t)
      (cov.accelerationWithin γ s t) =
        derivWithin v s t + cov.connectionCoeff p (x t) (v t) (v t) := by
  let e := trivializationAt E (TangentSpace I) p
  have he : γ t ∈ e.baseSet := by simpa [e] using hp
  have hV := (hγ.velocityWithin (m := 1) (by norm_num) ht hs).mdifferentiableWithinAt one_ne_zero
  have h := cov.continuousLinearMapAt_pullbackWithin_eq_connectionCoeff hp he
    (σ := fun u ↦ (velocityWithin I γ s u).2) (hs t ht).uniqueMDiffWithinAt hV
    ((fromTangentSpace (𝕜 := ℝ) t).symm 1)
  have hc : ∀ᶠ u in 𝓝[s] t, ContMDiffWithinAt 𝓘(ℝ) I 2 γ s u := by
    simpa only [insert_eq_of_mem ht] using
      (contMDiffWithinAt_iff_contMDiffWithinAt_nhdsWithin (by simp)).mp hγ
  have hv : (fun u ↦ e.continuousLinearMapAt ℝ (γ u) (velocityWithin I γ s u).2)
      =ᶠ[𝓝[s] t] derivWithin (extChartAt I p ∘ γ) s := by
    filter_upwards [hc, self_mem_nhdsWithin, hγ.continuousWithinAt.preimage_mem_nhdsWithin
      ((chartAt H p).open_source.mem_nhds hp)] with u hu hu' hpu
    exact continuousLinearMapAt_velocityWithin hpu (hu.mdifferentiableWithinAt two_ne_zero)
      (hs u hu')
  rw [mvfderivWithin_eq_fderivWithin, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h
  dsimp only
  rw [← hv.derivWithin_eq_of_mem ht,
    ← continuousLinearMapAt_velocityWithin hp (hγ.mdifferentiableWithinAt two_ne_zero) (hs t ht)]
  exact h

/-- A pair of intrinsic initial data determines the same second jet in every chart.
The acceleration differs from the ordinary second derivative by the quadratic
connection term, without any symmetry requirement on the connection. -/
lemma velocity_acceleration_eq_iff {x₀ : M} (hp : p ∈ (chartAt H x₀).source)
    (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) (h : γ t = p) (v a : TangentSpace I p) :
    let x := extChartAt I x₀ ∘ γ
    let e := (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ p
    velocity I γ t = ⟨p, v⟩ ∧
        (⟨γ t, cov.accelerationWithin γ univ t⟩ : TangentBundle I M) = ⟨p, a⟩ ↔
      deriv x t = e v ∧
        deriv (deriv x) t = e a - cov.connectionCoeff x₀ (x t) (e v) (e v) := by
  subst p
  let e := trivializationAt E (TangentSpace I) x₀
  have he : γ t ∈ e.baseSet := by simpa [e] using hp
  have hi : Function.Injective (e.continuousLinearMapAt ℝ (γ t)) :=
    Function.LeftInverse.injective (e.symmL_continuousLinearMapAt (R := ℝ) he)
  have hv := continuousLinearMapAt_velocity hp (hγ.mdifferentiableAt two_ne_zero)
  have ha := cov.continuousLinearMapAt_accelerationWithin hp hγ.contMDiffWithinAt
    (mem_univ _) uniqueDiffOn_univ
  simp only [derivWithin_univ] at ha
  dsimp only
  constructor
  · rintro ⟨hv', ha'⟩
    have hu : (velocity I γ t).2 = v := TotalSpace.mk_inj.mp hv'
    rw [← hu, hv, ← TotalSpace.mk_inj.mp ha', ha, add_sub_cancel_right]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hv', ha'⟩
    refine ⟨?_, TotalSpace.mk_inj.mpr (hi ?_)⟩
    · exact congrArg (TotalSpace.mk (F := E) (γ t)) (hi (hv.trans hv'))
    · rw [ha, ha', hv', sub_add_cancel]

/-- At an interior point every pair of tangent vectors is realised as the initial
velocity and covariant acceleration of a curve through the point, `C²` at zero.
In the chart at the point the construction is locally a quadratic polynomial. -/
lemma exists_curve_velocity_acceleration (hp : I.IsInteriorPoint p)
    (v a : TangentSpace I p) :
    ∃ γ : ℝ → M, ContMDiffAt 𝓘(ℝ) I 2 γ 0 ∧ velocity I γ 0 = ⟨p, v⟩ ∧
      (⟨γ 0, cov.accelerationWithin γ univ 0⟩ : TangentBundle I M) = ⟨p, a⟩ := by
  let φ := extChartAt I p
  let e := trivializationAt E (TangentSpace I) p
  let u := e.continuousLinearMapAt ℝ p v
  let w := e.continuousLinearMapAt ℝ p a - cov.connectionCoeff p (φ p) u u
  let f (r : ℝ) := φ p + r • u + (r ^ 2 / 2) • w
  have hf : ContDiff ℝ 2 f := by unfold f; fun_prop
  have hf₀ : f 0 = φ p := by simp [f]
  have hf₁ : deriv f = fun r ↦ u + r • w := by
    funext r
    have hr : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) r r := by
      convert (hasDerivAt_pow 2 r).div_const 2 using 1
      norm_num
    simpa only [one_smul] using!
      ((((hasDerivAt_id' r).smul_const u).const_add (φ p)).add (hr.smul_const w)).deriv
  have hf₂ : deriv (deriv f) 0 = w := by
    rw [hf₁]
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add u).deriv
  let c := φ.symm ∘ f
  have ht : φ.target ∈ 𝓝 (f 0) := by
    rw [hf₀]
    exact mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hp)
  have hc : ContMDiffAt 𝓘(ℝ) I 2 c 0 :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := 2) p).contMDiffAt ht).comp 0
      (contMDiffAt_iff_contDiffAt.mpr hf.contDiffAt)
  have hx : c 0 = p := by
    unfold c
    rw [Function.comp_apply, hf₀, φ.left_inv]
    exact mem_extChartAt_source p
  have heq : φ ∘ c =ᶠ[𝓝 0] f := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds ht] with r hr
    exact φ.right_inv hr
  have hd : deriv (φ ∘ c) 0 = u := by rw [heq.deriv_eq, hf₁]; simp
  refine ⟨c, hc, (cov.velocity_acceleration_eq_iff (mem_chart_source H p) hc hx v a).mpr ?_⟩
  rw [heq.deriv.deriv_eq, hf₂, Function.comp_apply, hx]
  exact ⟨hd, rfl⟩

end

/-- The acceleration in a chart: its readout in the tangent frame at `x₀` is
`(φ ∘ γ)'' + Γ((φ ∘ γ)', (φ ∘ γ)')`, with `Γ` the connection coefficients of `cov` in the chart. -/
lemma continuousLinearMapAt_acceleration (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) {x₀ : M} {t : ℝ}
    (ht : γ t ∈ (chartAt H x₀).source) (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ (γ t)
        (cov.acceleration γ t) =
      deriv (deriv (extChartAt I x₀ ∘ γ)) t +
        cov.connectionCoeff x₀ (extChartAt I x₀ (γ t)) (deriv (extChartAt I x₀ ∘ γ) t)
          (deriv (extChartAt I x₀ ∘ γ) t) := by
  have h := cov.continuousLinearMapAt_accelerationWithin ht hγ.contMDiffWithinAt
    (mem_univ _) uniqueDiffOn_univ
  simp only [accelerationWithin_univ, derivWithin_univ, Function.comp_apply] at h
  exact h

/-- The geodesic equation in a chart (O'Neill, Corollary 3.21, here for any connection): a curve
has zero acceleration at `t` exactly when its chart representative solves `z'' + Γ(z', z') = 0`
there. -/
lemma acceleration_eq_zero_iff (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) {x₀ : M} {t : ℝ}
    (ht : γ t ∈ (chartAt H x₀).source) (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    cov.acceleration γ t = 0 ↔
      deriv (deriv (extChartAt I x₀ ∘ γ)) t +
        cov.connectionCoeff x₀ (extChartAt I x₀ (γ t)) (deriv (extChartAt I x₀ ∘ γ) t)
          (deriv (extChartAt I x₀ ∘ γ) t) = 0 := by
  have hT : γ t ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using ht
  rw [← cov.continuousLinearMapAt_acceleration γ ht hγ]
  refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  rw [← Trivialization.symmL_continuousLinearMapAt (R := ℝ) _ hT (cov.acceleration γ t), h,
    map_zero]

/-- A geodesic is an integral curve of the spray in a chart (O'Neill, Proposition 3.28, read in
a chart): where `γ` is `C²` with zero acceleration, its chart representative `z = φ ∘ γ` and chart
velocity `z'` have derivative `(z', -Γ(z)(z', z'))`. The converse is
`CovariantDerivative.exists_acceleration_eq_zero_of_hasDerivAt`. -/
lemma hasDerivAt_extChartAt_of_acceleration_eq_zero (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) {x₀ : M} {t : ℝ}
    (ht : γ t ∈ (chartAt H x₀).source) (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t)
    (ha : cov.acceleration γ t = 0) :
    HasDerivAt (fun u ↦ (extChartAt I x₀ (γ u), deriv (extChartAt I x₀ ∘ γ) u))
      (deriv (extChartAt I x₀ ∘ γ) t, -cov.connectionCoeff x₀ (extChartAt I x₀ (γ t))
        (deriv (extChartAt I x₀ ∘ γ) t) (deriv (extChartAt I x₀ ∘ γ) t)) t := by
  have hz : ContDiffAt ℝ 2 (extChartAt I x₀ ∘ γ) t :=
    contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_extChartAt (n := 2)).contMDiffAt
      ((chartAt H x₀).open_source.mem_nhds ht)).comp t hγ)
  have hdd : DifferentiableAt ℝ (deriv (extChartAt I x₀ ∘ γ)) t :=
    ((hz.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have heq := (cov.acceleration_eq_zero_iff γ ht hγ).mp ha
  refine (hz.differentiableAt two_ne_zero).hasDerivAt.prodMk ?_
  convert hdd.hasDerivAt using 1
  exact (eq_neg_of_add_eq_zero_left heq).symm

end

end Chart

/-!
## D. Local existence
-/

section Existence

variable [I.Boundaryless] [T2Space M] [IsManifold I 3 M]

public section

/-- Local existence of geodesics (O'Neill, Lemma 3.22): for a `C¹` connection on the tangent
bundle of a `C³` boundaryless manifold and every tangent vector `v`, there is a `C²` curve with
velocity `v` at `t₀` and zero acceleration on an interval around `t₀`. -/
lemma exists_acceleration_eq_zero (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1] (v : TangentBundle I M) (t₀ : ℝ) :
    ∃ γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯, ContMDiff 𝓘(ℝ) I 2 γ ∧ velocity I γ t₀ = v ∧
      ∃ ε > 0, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), cov.acceleration γ t = 0 := by
  obtain ⟨x, w⟩ := v
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num; infer_instance
  set eT := trivializationAt E (TangentSpace I) x
  set Γ := cov.connectionCoeff x
  have hopen : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  have hsrc (z : E) (hz : z ∈ (extChartAt I x).target) :
      (extChartAt I x).symm z ∈ (chartAt H x).source := by
    simpa using (extChartAt I x).map_target hz
  have hΓ : ContDiffOn ℝ 1 Γ (extChartAt I x).target :=
    (cov.contDiffOn_connectionCoeff (n := 1) (by norm_num) x).mono fun z hz ↦
      ⟨hz, by simpa [eT] using hsrc z hz⟩
  set z₀ := extChartAt I x x
  set w₀ := eT.continuousLinearMapAt ℝ x w
  have hz₀ : z₀ ∈ (extChartAt I x).target := mem_extChartAt_target x
  -- the geodesic system as a first-order system on `E × E`
  let f : E × E → E × E := fun p ↦ (p.2, -(Γ p.1 p.2 p.2))
  have hf : ContDiffAt ℝ 1 f (z₀, w₀) :=
    contDiffAt_snd.prodMk ((((hΓ.contDiffAt (hopen.mem_nhds hz₀)).comp (z₀, w₀)
      contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  -- shrink the interval so that the solution stays in the chart
  have hcont : ContinuousAt α t₀ := (hα t₀ ⟨by linarith, by linarith⟩).continuousAt
  have hev : ∀ᶠ t in 𝓝 t₀, (α t).1 ∈ (extChartAt I x).target ∧ t ∈ Ioo (t₀ - ε) (t₀ + ε) :=
    Filter.Eventually.and (show ∀ᶠ t in 𝓝 t₀, (α t).1 ∈ (extChartAt I x).target from
      hcont.fst.preimage_mem_nhds (hopen.mem_nhds (by rw [hα0]; exact hz₀)))
      (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set J := Ioo (t₀ - δ) (t₀ + δ)
  have hJ (t : ℝ) (ht : t ∈ J) : (α t).1 ∈ (extChartAt I x).target ∧ HasDerivAt α (f (α t)) t := by
    have h := hδs t (by rw [Real.ball_eq_Ioo]; exact ht)
    exact ⟨h.1, hα t h.2⟩
  set z : ℝ → E := fun t ↦ (α t).1
  set w' : ℝ → E := fun t ↦ (α t).2
  have hzd (t : ℝ) (ht : t ∈ J) : HasDerivAt z (w' t) t :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hJ t ht).2
  have hwd (t : ℝ) (ht : t ∈ J) : HasDerivAt w' (-(Γ (z t) (w' t) (w' t))) t :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hJ t ht).2
  have hzc : ContinuousOn z J := fun t ht ↦ (hzd t ht).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w' J := fun t ht ↦ (hwd t ht).continuousAt.continuousWithinAt
  have hw1 : ContDiffOn ℝ 1 w' J := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht ↦ (hwd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    refine ContinuousOn.congr ?_ fun t ht ↦ (hwd t ht).deriv
    exact (((hΓ.continuousOn.comp hzc fun t ht ↦ (hJ t ht).1).clm_apply hwc).clm_apply hwc).neg
  have hz2 : ContDiffOn ℝ 2 z J := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun t ht ↦ (hzd t ht).differentiableAt.differentiableWithinAt, by simp,
      hw1.congr fun t ht ↦ (hzd t ht).deriv⟩
  -- extend by a reparametrization that is the identity near `t₀`
  obtain ⟨h, hh, hhid, hhJ⟩ := Real.exists_contDiff_eqOn_id_mapsTo_Ioo hδ
  set ρ : ℝ → ℝ := fun t ↦ t₀ + h (t - t₀)
  have hρJ (t : ℝ) : ρ t ∈ J := by
    have := hhJ (t - t₀)
    exact ⟨by simp only [ρ]; linarith [this.1], by simp only [ρ]; linarith [this.2]⟩
  have hρ : ContDiff ℝ 2 ρ :=
    contDiff_const.add ((hh.of_le (by norm_cast)).comp (contDiff_id.sub contDiff_const))
  have hzρ : ContDiff ℝ 2 (z ∘ ρ) := hz2.comp_contDiff hρ hρJ
  have hzρT (t : ℝ) : (z ∘ ρ) t ∈ (extChartAt I x).target := (hJ _ (hρJ t)).1
  have hγ : ContMDiff 𝓘(ℝ) I 2 ((extChartAt I x).symm ∘ (z ∘ ρ)) :=
    (contMDiffOn_extChartAt_symm (n := 2) x).comp_contMDiff hzρ.contMDiff hzρT
  let γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯ := ⟨(extChartAt I x).symm ∘ (z ∘ ρ), hγ.of_le one_le_two⟩
  have hγs (t : ℝ) : γ t ∈ (chartAt H x).source := hsrc _ (hzρT t)
  -- near the interval `|t - t₀| < δ / 2`, the curve is the solution read through the chart
  have hloc (t : ℝ) (ht : t ∈ Ioo (t₀ - δ / 2) (t₀ + δ / 2)) :
      extChartAt I x ∘ γ =ᶠ[𝓝 t] z := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    have hρu : ρ u = u := by
      have := hhid (show u - t₀ ∈ Icc (-(δ / 2)) (δ / 2) from
        ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      simp only [ρ, this, id]
      ring
    change extChartAt I x ((extChartAt I x).symm (z (ρ u))) = z u
    rw [(extChartAt I x).right_inv (show z (ρ u) ∈ (extChartAt I x).target from hzρT u), hρu]
  have hJ' (t : ℝ) (ht : t ∈ Ioo (t₀ - δ / 2) (t₀ + δ / 2)) : t ∈ J :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd1 (t : ℝ) (ht : t ∈ Ioo (t₀ - δ / 2) (t₀ + δ / 2)) :
      deriv (extChartAt I x ∘ γ) t = w' t :=
    ((hloc t ht).deriv_eq).trans (hzd t (hJ' t ht)).deriv
  have hd2 (t : ℝ) (ht : t ∈ Ioo (t₀ - δ / 2) (t₀ + δ / 2)) :
      deriv (deriv (extChartAt I x ∘ γ)) t = -(Γ (z t) (w' t) (w' t)) := by
    have hdev : deriv (extChartAt I x ∘ γ) =ᶠ[𝓝 t] w' := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using hd1 u hu
    exact hdev.deriv_eq.trans (hwd t (hJ' t ht)).deriv
  have ht₀ : t₀ ∈ Ioo (t₀ - δ / 2) (t₀ + δ / 2) := ⟨by linarith, by linarith⟩
  refine ⟨γ, hγ, ?_, δ / 2, by positivity, fun t ht ↦ ?_⟩
  · have hρ0 : ρ t₀ = t₀ := by
      have := hhid (show (0 : ℝ) ∈ Icc (-(δ / 2)) (δ / 2) from ⟨by linarith, by linarith⟩)
      simp only [ρ, sub_self, this, id, add_zero]
    have hx : γ t₀ = x := by
      change (extChartAt I x).symm (z (ρ t₀)) = x
      rw [hρ0]
      simp only [z, hα0]
      exact (extChartAt I x).left_inv (mem_extChartAt_source x)
    rw [velocity_eq_mk_symmL (hγs t₀) ((hγ t₀).mdifferentiableAt two_ne_zero), hd1 t₀ ht₀]
    simp only [w', hα0]
    rw [hx, eT.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' x)]
  · have hzt : extChartAt I x (γ t) = z t := (hloc t ht).eq_of_nhds
    rw [cov.acceleration_eq_zero_iff γ (hγs t) (hγ t), hd2 t ht, hd1 t ht, hzt]
    exact neg_add_cancel _

end

end Existence

/-!
## E. Uniqueness
-/

section Uniqueness

variable [I.Boundaryless] [T2Space M] [IsManifold I 3 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative cov 1]

public section

/-- Local uniqueness of geodesics (O'Neill, Lemma 3.22): two curves that are `C²` with zero
acceleration near `t₀` and have the same velocity at `t₀` have the same velocity near `t₀`. -/
lemma velocity_eventuallyEq_of_acceleration_eq_zero {α β : C^1⟮𝓘(ℝ), ℝ; I, M⟯} {t₀ : ℝ}
    (hα : ∀ᶠ t in 𝓝 t₀, ContMDiffAt 𝓘(ℝ) I 2 α t ∧ cov.acceleration α t = 0)
    (hβ : ∀ᶠ t in 𝓝 t₀, ContMDiffAt 𝓘(ℝ) I 2 β t ∧ cov.acceleration β t = 0)
    (h : velocity I α t₀ = velocity I β t₀) :
    velocity I α =ᶠ[𝓝 t₀] velocity I β := by
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num; infer_instance
  set x := α t₀
  have hβx : β t₀ = x := (congrArg Bundle.TotalSpace.proj h).symm
  set Γ := cov.connectionCoeff x
  have hopen : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  have hΓ : ContDiffOn ℝ 1 Γ (extChartAt I x).target :=
    (cov.contDiffOn_connectionCoeff (n := 1) (by norm_num) x).mono fun z hz ↦
      ⟨hz, by simpa using (extChartAt I x).map_target hz⟩
  let f : E × E → E × E := fun p ↦ (p.2, -(Γ p.1 p.2 p.2))
  -- the first-order system satisfied by a geodesic in the chart
  have hsys (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) (hγ0 : γ t₀ = x)
      (hγ : ∀ᶠ t in 𝓝 t₀, ContMDiffAt 𝓘(ℝ) I 2 γ t ∧ cov.acceleration γ t = 0) :
      ∀ᶠ t in 𝓝 t₀, γ t ∈ (chartAt H x).source ∧
        HasDerivAt (fun u ↦ (extChartAt I x (γ u), deriv (extChartAt I x ∘ γ) u))
          (f (extChartAt I x (γ t), deriv (extChartAt I x ∘ γ) t)) t := by
    have hsrc : ∀ᶠ t in 𝓝 t₀, γ t ∈ (chartAt H x).source :=
      γ.contMDiff.continuous.continuousAt.preimage_mem_nhds
        ((chartAt H x).open_source.mem_nhds (by rw [hγ0]; exact mem_chart_source H x))
    filter_upwards [hsrc, hγ] with t ht htγ
    refine ⟨ht, ?_⟩
    have hz : ContDiffAt ℝ 2 (extChartAt I x ∘ γ) t :=
      contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_extChartAt (n := 2)).contMDiffAt
        ((chartAt H x).open_source.mem_nhds ht)).comp t htγ.1)
    have hdd : DifferentiableAt ℝ (deriv (extChartAt I x ∘ γ)) t :=
      ((hz.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        one_ne_zero
    have heq := (cov.acceleration_eq_zero_iff γ ht htγ.1).mp htγ.2
    refine (hz.differentiableAt two_ne_zero).hasDerivAt.prodMk ?_
    convert hdd.hasDerivAt using 1
    exact (eq_neg_of_add_eq_zero_left heq).symm
  obtain ⟨K, S, hS, hK⟩ := (show ContDiffAt ℝ 1 f
      (extChartAt I x x, deriv (extChartAt I x ∘ α) t₀) from
    contDiffAt_snd.prodMk ((((hΓ.contDiffAt (hopen.mem_nhds (mem_extChartAt_target x))).comp
      (extChartAt I x x, deriv (extChartAt I x ∘ α) t₀) contDiffAt_fst).clm_apply
        contDiffAt_snd).clm_apply contDiffAt_snd).neg).exists_lipschitzOnWith
  have hd0 : deriv (extChartAt I x ∘ α) t₀ = deriv (extChartAt I x ∘ β) t₀ := by
    have hαd := (α.contMDiff t₀).mdifferentiableAt one_ne_zero
    have hβd := (β.contMDiff t₀).mdifferentiableAt one_ne_zero
    rw [← trivializationAt_velocity_snd (γ := α) (mem_chart_source H x) hαd,
      ← trivializationAt_velocity_snd (γ := β) (hβx ▸ mem_chart_source H x) hβd, h]
  have hpα := hsys α rfl hα
  have hpβ := hsys β hβx hβ
  have hcα : ContinuousAt (fun u ↦ (extChartAt I x (α u), deriv (extChartAt I x ∘ α) u)) t₀ :=
    hpα.self_of_nhds.2.continuousAt
  have hcβ : ContinuousAt (fun u ↦ (extChartAt I x (β u), deriv (extChartAt I x ∘ β) u)) t₀ :=
    hpβ.self_of_nhds.2.continuousAt
  have hSα := hcα.preimage_mem_nhds hS
  have hSβ := hcβ.preimage_mem_nhds (by rw [hβx, ← hd0]; exact hS)
  have huniq := ODE_solution_unique_of_eventually (v := fun _ ↦ f) (s := fun _ ↦ S)
    (Filter.Eventually.of_forall fun _ ↦ hK)
    ((hpα.and hSα).mono fun t ht ↦ ⟨ht.1.2, ht.2⟩) ((hpβ.and hSβ).mono fun t ht ↦ ⟨ht.1.2, ht.2⟩)
    (by rw [hβx, hd0])
  filter_upwards [huniq, hpα, hpβ] with t ht hαt hβt
  have hz := congrArg Prod.fst ht
  have hd := congrArg Prod.snd ht
  simp only at hz hd
  have hαβ : α t = β t := (extChartAt I x).injOn (by rw [extChartAt_source]; exact hαt.1)
    (by rw [extChartAt_source]; exact hβt.1) hz
  rw [velocity_eq_mk_symmL hαt.1 ((α.contMDiff t).mdifferentiableAt one_ne_zero),
    velocity_eq_mk_symmL hβt.1 ((β.contMDiff t).mdifferentiableAt one_ne_zero), hd, hαβ]

/-- Uniqueness of geodesics (O'Neill, Lemma 3.23): two curves that are `C²` with zero
acceleration on an open preconnected parameter set, and have the same velocity at one parameter,
have the same velocity on the whole set. -/
lemma velocity_eqOn_of_acceleration_eq_zero {α β : C^1⟮𝓘(ℝ), ℝ; I, M⟯} {s : Set ℝ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (hα : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 α t)
    (hβ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 β t) (hαa : ∀ t ∈ s, cov.acceleration α t = 0)
    (hβa : ∀ t ∈ s, cov.acceleration β t = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (h : velocity I α t₀ = velocity I β t₀) :
    EqOn (velocity I α) (velocity I β) s := by
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have hloc (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 γ t)
      (hγa : ∀ t ∈ s, cov.acceleration γ t = 0) (t : ℝ) (ht : t ∈ s) :
      ∀ᶠ u in 𝓝 t, ContMDiffAt 𝓘(ℝ) I 2 γ u ∧ cov.acceleration γ u = 0 := by
    filter_upwards [hs.mem_nhds ht] with u hu using ⟨hγ u hu, hγa u hu⟩
  have hu : IsOpen {t | velocity I α =ᶠ[𝓝 t] velocity I β} := isOpen_setOfPred_eventually_nhds
  have hsub : s ⊆ {t | velocity I α =ᶠ[𝓝 t] velocity I β} := by
    refine hsc.subset_of_closure_inter_subset hu ⟨t₀, ht₀,
      cov.velocity_eventuallyEq_of_acceleration_eq_zero (hloc α hα hαa t₀ ht₀)
        (hloc β hβ hβa t₀ ht₀) h⟩ ?_
    rintro t ⟨htc, hts⟩
    refine cov.velocity_eventuallyEq_of_acceleration_eq_zero (hloc α hα hαa t hts)
      (hloc β hβ hβa t hts) ?_
    have hfreq : ∃ᶠ t' in 𝓝 t, velocity I α t' = velocity I β t' :=
      (mem_closure_iff_frequently.mp htc).mono fun t' ht' ↦ ht'.eq_of_nhds
    have hαβ : α t = β t := tendsto_nhds_unique_of_frequently_eq
      α.contMDiff.continuous.continuousAt β.contMDiff.continuous.continuousAt
      (hfreq.mono fun t' ht' ↦ congrArg Bundle.TotalSpace.proj ht')
    have hsrc (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) (hγ : γ t = α t) :
        ∀ᶠ t' in 𝓝 t, γ t' ∈ (chartAt H (α t)).source :=
      γ.contMDiff.continuous.continuousAt.preimage_mem_nhds
        ((chartAt H (α t)).open_source.mem_nhds (by rw [hγ]; exact mem_chart_source H (α t)))
    have hcont (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t)
        (hγx : γ t ∈ (chartAt H (α t)).source) :
        ContinuousAt (deriv (extChartAt I (α t) ∘ γ)) t := by
      have hz : ContDiffAt ℝ 2 (extChartAt I (α t) ∘ γ) t :=
        contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_extChartAt (n := 2)).contMDiffAt
          ((chartAt H (α t)).open_source.mem_nhds hγx)).comp t hγ)
      exact ((hz.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt
    have hαx : α t ∈ (chartAt H (α t)).source := mem_chart_source H (α t)
    have hβx : β t ∈ (chartAt H (α t)).source := hαβ ▸ hαx
    have hd : deriv (extChartAt I (α t) ∘ α) t = deriv (extChartAt I (α t) ∘ β) t :=
      tendsto_nhds_unique_of_frequently_eq (hcont α (hα t hts) hαx) (hcont β (hβ t hts) hβx)
        ((hfreq.and_eventually ((hsrc α rfl).and (hsrc β hαβ.symm))).mono
          fun t' ⟨hv, ha, hb⟩ ↦ by
            rw [← trivializationAt_velocity_snd (γ := α) ha
                ((α.contMDiff t').mdifferentiableAt one_ne_zero),
              ← trivializationAt_velocity_snd (γ := β) hb
                ((β.contMDiff t').mdifferentiableAt one_ne_zero), hv])
    rw [velocity_eq_mk_symmL hαx ((α.contMDiff t).mdifferentiableAt one_ne_zero),
      velocity_eq_mk_symmL hβx ((β.contMDiff t).mdifferentiableAt one_ne_zero), hd, hαβ]
  exact fun t ht ↦ (hsub ht).eq_of_nhds

/-- Two curves that are `C²` with zero acceleration on an open preconnected parameter set, and
have the same velocity at one parameter, coincide there (O'Neill, Lemma 3.23). -/
lemma eqOn_of_acceleration_eq_zero {α β : C^1⟮𝓘(ℝ), ℝ; I, M⟯} {s : Set ℝ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (hα : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 α t)
    (hβ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 β t) (hαa : ∀ t ∈ s, cov.acceleration α t = 0)
    (hβa : ∀ t ∈ s, cov.acceleration β t = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (h : velocity I α t₀ = velocity I β t₀) :
    EqOn α β s := fun _ ht ↦ congrArg Bundle.TotalSpace.proj
  (cov.velocity_eqOn_of_acceleration_eq_zero hs hsc hα hβ hαa hβa ht₀ h ht)

end

end Uniqueness

/-!
## F. Affine reparametrizations and constant curves
-/

section Affine

variable [IsManifold I 2 M] (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

public section

omit [FiniteDimensional ℝ E] in
/-- Acceleration under an affine parameter change `φ t = a t + b`: the acceleration of `γ ∘ φ` is
`a²` times that of `γ`, so affine reparametrizations of geodesics are geodesics (one direction of
O'Neill, Lemma 3.26). -/
lemma acceleration_comp_affine (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) (φ : C^1⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯)
    {a b : ℝ} (hφ : ∀ t, φ t = a * t + b) {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ (φ t)) :
    cov.acceleration (γ.comp φ) t = a ^ 2 • cov.acceleration γ (φ t) := by
  have hφf : (φ : ℝ → ℝ) = fun t ↦ a * t + b := funext hφ
  have hd : deriv (φ : ℝ → ℝ) = fun _ ↦ a := by
    rw [hφf]
    funext t
    exact (((hasDerivAt_id t).const_mul a).add_const b).deriv.trans (mul_one a)
  rw [cov.acceleration_comp γ φ hγ (by rw [hd]; exact differentiableAt_const _), hd,
    deriv_const', zero_smul, add_zero]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
lemma velocity_const (p : M) (t : ℝ) : velocity I (fun _ : ℝ ↦ p) t = ⟨p, 0⟩ := by
  simp only [velocity, mfderiv_const, zero_apply]

end

end Affine

/-!
## G. Geodesics from solutions in a chart
-/

section Chart

variable [T2Space M] [IsManifold I 3 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative cov 1]

public section

/-- A solution of the geodesic system in a chart is a geodesic: if `z' = w` and
`w' = -Γ(z)(w, w)` on `(-δ, δ)` in the chart at `x`, there is a `C²` curve on `ℝ`, a geodesic on
`(-δ / 2, δ / 2)`, that reads `z` in the chart with velocity `w` read in the frame at `x` there and
stays in the chart. It is `φ⁻¹ ∘ z` composed with a smooth reparametrization that is the identity
near `0`. -/
lemma exists_acceleration_eq_zero_of_hasDerivAt {x : M} {z w : ℝ → E} {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ t ∈ Ioo (-δ) δ, z t ∈ (extChartAt I x).target)
    (hzd : ∀ t ∈ Ioo (-δ) δ, HasDerivAt z (w t) t)
    (hwd : ∀ t ∈ Ioo (-δ) δ, HasDerivAt w (-cov.connectionCoeff x (z t) (w t) (w t)) t) :
    ∃ γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯, ContMDiff 𝓘(ℝ) I 2 γ ∧ (∀ t, γ t ∈ (chartAt H x).source) ∧
      ∀ t ∈ Ioo (-(δ / 2)) (δ / 2), cov.acceleration γ t = 0 ∧ extChartAt I x (γ t) = z t ∧
          velocity I γ t = ⟨γ t, (trivializationAt E (TangentSpace I) x).symmL ℝ (γ t) (w t)⟩ := by
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num; infer_instance
  set Γ := cov.connectionCoeff x
  set J := Ioo (-δ) δ
  have hsrc (y : E) (hy : y ∈ (extChartAt I x).target) :
      (extChartAt I x).symm y ∈ (chartAt H x).source := by
    simpa using (extChartAt I x).map_target hy
  have hΓ : ContinuousOn Γ (extChartAt I x).target :=
    ((cov.contDiffOn_connectionCoeff (n := 1) (by norm_num) x).mono fun y hy ↦
      ⟨hy, by simpa using hsrc y hy⟩).continuousOn
  have hzc : ContinuousOn z J := fun t ht ↦ (hzd t ht).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w J := fun t ht ↦ (hwd t ht).continuousAt.continuousWithinAt
  have hw1 : ContDiffOn ℝ 1 w J := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht ↦ (hwd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    refine ContinuousOn.congr ?_ fun t ht ↦ (hwd t ht).deriv
    exact (((hΓ.comp hzc fun t ht ↦ hz t ht).clm_apply hwc).clm_apply hwc).neg
  have hz2 : ContDiffOn ℝ 2 z J := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun t ht ↦ (hzd t ht).differentiableAt.differentiableWithinAt, by simp,
      hw1.congr fun t ht ↦ (hzd t ht).deriv⟩
  -- extend by a reparametrization that is the identity near `0`
  obtain ⟨h, hh, hhid, hhJ⟩ := Real.exists_contDiff_eqOn_id_mapsTo_Ioo hδ
  have hρ : ContDiff ℝ 2 h := hh.of_le (by norm_cast)
  have hzρ : ContDiff ℝ 2 (z ∘ h) := hz2.comp_contDiff hρ hhJ
  have hzρT (t : ℝ) : (z ∘ h) t ∈ (extChartAt I x).target := hz _ (hhJ t)
  have hγ : ContMDiff 𝓘(ℝ) I 2 ((extChartAt I x).symm ∘ (z ∘ h)) :=
    (contMDiffOn_extChartAt_symm (n := 2) x).comp_contMDiff hzρ.contMDiff hzρT
  let γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯ := ⟨(extChartAt I x).symm ∘ (z ∘ h), hγ.of_le one_le_two⟩
  have hγs (t : ℝ) : γ t ∈ (chartAt H x).source := hsrc _ (hzρT t)
  set K := Ioo (-(δ / 2)) (δ / 2)
  have hKJ (t : ℝ) (ht : t ∈ K) : t ∈ J := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- on `K` the curve is the solution read through the chart
  have hloc (t : ℝ) (ht : t ∈ K) : extChartAt I x ∘ γ =ᶠ[𝓝 t] z := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    have hhu : h u = u := hhid (show u ∈ Icc (-(δ / 2)) (δ / 2) from ⟨hu.1.le, hu.2.le⟩)
    change extChartAt I x ((extChartAt I x).symm (z (h u))) = z u
    rw [(extChartAt I x).right_inv (hz _ (hhJ u)), hhu]
  have hd1 (t : ℝ) (ht : t ∈ K) : deriv (extChartAt I x ∘ γ) t = w t :=
    ((hloc t ht).deriv_eq).trans (hzd t (hKJ t ht)).deriv
  have hd2 (t : ℝ) (ht : t ∈ K) :
      deriv (deriv (extChartAt I x ∘ γ)) t = -(Γ (z t) (w t) (w t)) := by
    have hdev : deriv (extChartAt I x ∘ γ) =ᶠ[𝓝 t] w := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using hd1 u hu
    exact hdev.deriv_eq.trans (hwd t (hKJ t ht)).deriv
  refine ⟨γ, hγ, hγs, fun t ht ↦ ⟨?_, (hloc t ht).eq_of_nhds, ?_⟩⟩
  · have hzt : extChartAt I x (γ t) = z t := (hloc t ht).eq_of_nhds
    rw [cov.acceleration_eq_zero_iff γ (hγs t) (hγ t), hd2 t ht, hd1 t ht, hzt]
    exact neg_add_cancel _
  · rw [velocity_eq_mk_symmL (hγs t) ((hγ t).mdifferentiableAt two_ne_zero), hd1 t ht]

end

end Chart


end CovariantDerivative
