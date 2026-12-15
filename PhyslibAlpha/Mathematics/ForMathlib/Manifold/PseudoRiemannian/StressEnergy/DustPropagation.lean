/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.StressEnergy.DustTransport
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve.Transport
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.HomSmooth

/-!
# Propagation of the differentiated Einstein–dust source equation

A candidate `R` for the reduced Ricci tensor and the prescribed dust source `S` have equal
covariant derivatives along the integral curves of the matter velocity, so one initial value
recovers the undifferentiated equation `R = S` on the whole worldline.

## i. Overview

This is the step of the
proof of Theorem 2.1 of Choquet-Bruhat and Friedrich that recovers their equation (2.7) from
(2.8) by an ODE along the integral curves of `u`.

**Implementation notes**

Differentiability is asked only on `interior s`, and continuity of `R`, `S` and the velocity on
all of `s` carries the equality to the endpoints. The conservation laws and the differentiated
equation are asked only almost everywhere, the mass density may vanish, and the parameter speed
may change sign.

## ii. Key results

* `CovariantDerivative.IsPseudoMetricCompatible.eq_dust_source_along`: equality to the dust source
  at one time propagates along any parametrization tangent to the matter velocity.
* `CovariantDerivative.IsPseudoMetricCompatible.eq_dust_source_of_isMIntegralCurveOn`: the same
  along an integral curve of the velocity, which may have a finite endpoint.

## iii. Table of contents

- A. Propagation of the differentiated Einstein–dust source equation

## iv. References

* Y. Choquet-Bruhat and H. Friedrich, *Motion of isolated bodies*, Class. Quantum Grav. 23
  (2006), 5941–5950, arXiv:gr-qc/0605096, §2.2, p. 6.
-/

/-!
## A. Propagation of the differentiated Einstein–dust source equation
-/

public section

open Bundle Filter Set NormedSpace PseudoRiemannian MeasureTheory
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 0]

local notation "metricTerm(" k ", " y ")" =>
  (k • PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)
local notation:max "D₂" A:max => CovariantDerivative.homBundle A
  (CovariantDerivative.homBundle A (CovariantDerivative.trivial I M ℝ))

/-- Equality to the dust source at one time propagates along any parametrization tangent
to the matter velocity. Conservation and the differentiated tensor equation are tested
almost everywhere in the interior. The mass density may vanish, and the parameter speed may
change sign. -/
lemma IsPseudoMetricCompatible.eq_dust_source_along (hcov : cov.IsPseudoMetricCompatible)
    {ρ : M → ℝ} {U : Π x : M, TangentSpace I x}
    {R S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {b c : ℝ}
    {γ : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s) {v : Π t, TangentSpace I (γ t)}
    (hv : ContinuousOn (fun t ↦ (⟨γ t, v t⟩ : TangentBundle I M)) s)
    (hγ : ∀ t ∈ interior s, HasMFDerivAt 𝓘(ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (v t)))
    (hvel : ∀ᵐ t, t ∈ interior s → ∃ r : ℝ, v t = r • U (γ t))
    (hcR : ContinuousOn ((TB% R) ∘ γ) s) (hcS : ContinuousOn ((TB% S) ∘ γ) s)
    (hR : ∀ t ∈ interior s, MDiffAt (TB% R) (γ t))
    (hS : ∀ t ∈ interior s, ∀ᶠ y in 𝓝 (γ t), S y = dust ρ U y + metricTerm(b * ρ y + c, y))
    (hρ : ∀ t ∈ interior s, MDiffAt ρ (γ t)) (hU : ∀ t ∈ interior s, MDiffAt (T% U) (γ t))
    (hm : ∀ᵐ t, t ∈ interior s → cov.divergence (ρ • U) (γ t) = 0)
    (ha : ∀ᵐ t, t ∈ interior s → ρ (γ t) • cov U (γ t) (U (γ t)) = 0)
    (hD : ∀ᵐ t, t ∈ interior s → D₂ cov R (γ t) (U (γ t)) =
      -cov.divergence U (γ t) • (S (γ t) - metricTerm(c, γ t)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hinit : R (γ t₀) = S (γ t₀)) :
    ∀ t ∈ s, R (γ t) = S (γ t) := by
  have : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I := by
    simpa using ‹ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I›
  have : IsManifold I (0 + 1) M := by simpa using ‹IsManifold I 1 M›
  have := cov.contMDiffCovariantDerivative_homBundle (n := 0) (trivial I M ℝ) (by norm_num)
  have := cov.contMDiffCovariantDerivative_homBundle (n := 0)
    (cov.homBundle (trivial I M ℝ)) (by norm_num)
  apply (D₂ cov).eqOn_comp_of_covariantDerivative_eq hs hv hγ hcR hcS hR
    (fun t ht ↦ mdifferentiableAt_of_dust_source (hS t ht) (hρ t ht) (hU t ht)) _ ht₀ hinit
  filter_upwards [hvel, hD, hm, ha] with t hvt hDt hmt hat ht
  obtain ⟨r, hr⟩ := hvt ht
  rw [hr, map_smul, map_smul, hDt ht,
    hcov.homBundle_of_dust_source (hS t ht) (hρ t ht) (hU t ht) (hmt ht) (hat ht)]

/-- Initial equality to the prescribed dust source recovers the undifferentiated equation
along a dust worldline. The integral curve may have a finite endpoint. -/
lemma IsPseudoMetricCompatible.eq_dust_source_of_isMIntegralCurveOn
    (hcov : cov.IsPseudoMetricCompatible)
    {ρ : M → ℝ} {U : Π x : M, TangentSpace I x}
    {R S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {b c : ℝ}
    {γ : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s) (hγ : IsMIntegralCurveOn γ U s)
    (hcU : ContinuousOn ((T% U) ∘ γ) s)
    (hcR : ContinuousOn ((TB% R) ∘ γ) s) (hcS : ContinuousOn ((TB% S) ∘ γ) s)
    (hR : ∀ t ∈ interior s, MDiffAt (TB% R) (γ t))
    (hS : ∀ t ∈ interior s, ∀ᶠ y in 𝓝 (γ t), S y = dust ρ U y + metricTerm(b * ρ y + c, y))
    (hρ : ∀ t ∈ interior s, MDiffAt ρ (γ t)) (hU : ∀ t ∈ interior s, MDiffAt (T% U) (γ t))
    (hm : ∀ᵐ t, t ∈ interior s → cov.divergence (ρ • U) (γ t) = 0)
    (ha : ∀ᵐ t, t ∈ interior s → ρ (γ t) • cov U (γ t) (U (γ t)) = 0)
    (hD : ∀ᵐ t, t ∈ interior s → D₂ cov R (γ t) (U (γ t)) =
      -cov.divergence U (γ t) • (S (γ t) - metricTerm(c, γ t)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hinit : R (γ t₀) = S (γ t₀)) :
    ∀ t ∈ s, R (γ t) = S (γ t) := by
  exact hcov.eq_dust_source_along hs hcU
    (fun _ ht ↦ (hγ.isMIntegralCurveAt (mem_interior_iff_mem_nhds.mp ht)).hasMFDerivAt)
    (.of_forall fun _ _ ↦ ⟨1, (one_smul _ _).symm⟩) hcR hcS hR hS hρ hU hm ha hD ht₀ hinit

end CovariantDerivative
