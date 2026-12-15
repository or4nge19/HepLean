/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Variation.ProperTime

/-!
# Timelike variations from derivatives of the signed squared speed

On a closed chart interval, the chart velocity and the second transverse derivative of
the squared speed are continuous at the central slice.

## i. Overview

The strict sign then persists uniformly.
`exists_timelike_variation_of_indexFormIntegrand_pos` applies this on each regular arc
and joins the variations with identical endpoint curves at the breaks.

## ii. Key results

* `eventually_isTimelikeCurveOn_of_chart`
* `exists_timelike_variation_of_indexFormIntegrand_pos`

## iii. Table of contents

- A. Timelike variations from derivatives of the signed squared speed

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Variation.ProperTime`
-/

/-!
## A. Timelike variations from derivatives of the signed squared speed
-/

public section

open Bundle Filter Set PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff

namespace PseudoRiemannian.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M} {a b : ℝ} {p : M}

/-- A future causal central arc with stationary zero squared speed and positive
second transverse derivative deforms to future timelike arcs on a common parameter
neighbourhood. Only the coordinate position, velocity and their first two transverse
derivatives must be jointly continuous at the central slice. -/
lemma eventually_isTimelikeCurveOn_of_chart
    (hab : a < b) {X U W : ℝ → ℝ → E × E}
    (hnear : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      (X r t).1 ∈ interior (extChartAt I p).target ∧
      HasDerivAt (fun u ↦ X u t) (U r t) r ∧ HasDerivAt (fun u ↦ U u t) (W r t) r)
    (hx : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffOn ℝ 1 (fun t ↦ (X r t).1) (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun z ↦ (X r z).1) (X r t).2 (Icc a b) t)
    (hreg : ∀ F ∈ ({X, U, W} : Set (ℝ → ℝ → E × E)),
      ∀ t ∈ Icc a b, ContinuousWithinAt (Function.uncurry F) (univ ×ˢ Icc a b) (0, t)) :
    let Y := fun r t ↦ (extChartAt I p).symm (X r t).1
    let f := fun t r ↦ metricInChart I p (X r t).1 (X r t).2 (X r t).2
    (∀ t ∈ Icc a b, (velocityWithin I (Y 0) (Icc a b) t).2 ∈ o.coneStructure.cone (Y 0 t)) →
    (∀ t ∈ Icc a b, f t 0 = 0 ∧ deriv (f t) 0 = 0 ∧ 0 < deriv (deriv (f t)) 0) →
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), o.coneStructure.IsTimelikeCurveOn (Y r) (Icc a b) := by
  intro Y f hv hp
  exact (eventually_lt_length_of_chart le_rfl hab hnear hx hreg hv hp).mono fun _ h ↦ h.1

end PseudoRiemannian.TimeOrientation

namespace PseudoRiemannian.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M} {a b : ℝ}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]
  {γ : ℝ → M} {V A : ∀ t, TangentSpace I (γ t)} {L R : ℝ → M}

/-- A piecewise future null curve admits a timelike variation with prescribed endpoint
curves if its signed squared speed is stationary and its corrected index density is positive
on every regular arc. Both one-sided velocities at a break are tested. -/
lemma exists_timelike_variation_of_indexFormIntegrand_pos
    (hcov : cov.IsPseudoLeviCivitaConnection) (hab : a < b)
    (hint : ∀ t ∈ Icc a b, I.IsInteriorPoint (γ t))
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) a b)
    (hA : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) a b)
    (hpos : ∀ c d, a ≤ c → c < d → d ≤ b →
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (Icc c d) →
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) (Icc c d) →
      ∀ t ∈ Icc c d, let T := (velocityWithin I γ (Icc c d) t).2
        T ∈ o.coneStructure.cone (γ t) ∧ pseudoInner ℝ T T = 0 ∧
        pseudoInner ℝ (cov.covDerivWithin γ (Icc c d) V t) T = 0 ∧
        0 < cov.indexFormIntegrand γ (Icc c d) V V t +
          pseudoInner ℝ (cov.covDerivWithin γ (Icc c d) A t) T)
    (hL : ContMDiffAt 𝓘(ℝ) I 2 L 0) (hR : ContMDiffAt 𝓘(ℝ) I 2 R 0)
    (hlv : velocity I L 0 = ⟨γ a, V a⟩) (hrv : velocity I R 0 = ⟨γ b, V b⟩)
    (hla : (⟨L 0, cov.accelerationWithin L univ 0⟩ : TangentBundle I M) = ⟨γ a, A a⟩)
    (hra : (⟨R 0, cov.accelerationWithin R univ 0⟩ : TangentBundle I M) = ⟨γ b, A b⟩) :
    ∃ Y : ℝ → ℝ → M,
      (∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) I 2 (fun r ↦ Y r t) 0 ∧
        velocity I (fun r ↦ Y r t) 0 = ⟨γ t, V t⟩ ∧
        (⟨Y 0 t, cov.accelerationWithin (fun r ↦ Y r t) univ 0⟩ : TangentBundle I M) =
          ⟨γ t, A t⟩) ∧
      ∀ᶠ r in 𝓝[≠] (0 : ℝ), Y r a = L r ∧ Y r b = R r ∧
        o.coneStructure.IsTimelikeCurveOn (Y r) (Icc a b) := by
  obtain ⟨Y, hY, he⟩ := exists_longer_variation_of_indexFormIntegrand_pos
    le_rfl hcov hab hint hV hA hpos hL hR hlv hrv hla hra
  exact ⟨Y, hY, he.mono fun _ hr ↦ ⟨hr.1, hr.2.1, hr.2.2.1⟩⟩

end PseudoRiemannian.TimeOrientation
