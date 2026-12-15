/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullScreen
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.StressEnergy
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.TraceInequality

/-!
# The null energy and null convergence conditions

A covariant two-tensor `B` is nonnegative on the null cone if `B(v, v) ≥ 0` for every null `v`:
for a stress-energy tensor this is the null energy condition, for the Ricci tensor the null
convergence condition.

## i. Overview

Adding a multiple of the metric does not change it, so Einstein's equation
`G + Λ g = κ T` on a null `v` reads `Ric(v, v) = κ T(v, v)`, with no scalar curvature and no
cosmological term, and for `κ > 0` the two conditions are equivalent, for every `Λ` and in every
dimension. A perfect fluid with timelike velocity satisfies the null energy condition iff
`ρ + p ≥ 0` (in coindex one, given a nonzero null vector), and a minimally coupled scalar field
satisfies it for every potential.
With the null Raychaudhuri equation on the screen this gives the Raychaudhuri inequality
`θ' ≤ -θ² / d` of a twist-free null geodesic congruence and the optical equation with a
perfect-fluid source.

* `PseudoInnerProductSpace.NonnegOnNullCone B`: `B(v, v) ≥ 0` for every null `v`.
* `PseudoRiemannian.NullConvergence I M` applies this condition to the Ricci tensor.

## ii. Key results

* `PseudoInnerProductSpace.nonnegOnNullCone_add_smul_metric_iff`: adding `c g` changes nothing.
* `PseudoRiemannian.nonnegOnNullCone_perfectFluid_iff`,
  `PseudoRiemannian.nonnegOnNullCone_perfectFluid_iff_of_timelike`: the null energy condition of
  a perfect fluid.
* `PseudoRiemannian.nonnegOnNullCone_scalarFieldStress`: the null energy condition of a scalar
  field.
* `CovariantDerivative.raychaudhuri_nullScreen_le`: the Raychaudhuri inequality under null
  convergence, with its equality case.
* `PseudoRiemannian.SatisfiesEinstein.ricci_null`,
  `PseudoRiemannian.SatisfiesEinstein.nullConvergence_iff_nullEnergy`: Einstein's equation on
  the null cone.
* `PseudoRiemannian.SatisfiesEinstein.raychaudhuri_perfectFluid`: the null optical equation
  with a perfect-fluid source.

## iii. Table of contents

- A. The null energy and null convergence conditions

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Definition 12.4 (perfect fluids).
* S. W. Hawking, G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University
  Press (1973).
-/

/-!
## A. The null energy and null convergence conditions
-/

public section

open Bundle FiberBundle Filter Module PseudoRiemannian
open scoped Manifold ContDiff Topology

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [PseudoInnerProductSpace ℝ V]

/-- Nonnegativity of a covariant two-tensor on the metric null cone. Applied to stress-energy
this is the null energy condition. Applied to Ricci this is the null convergence condition. -/
@[expose] def NonnegOnNullCone (B : V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  ∀ v : V, pseudoInner ℝ v v = 0 → 0 ≤ B v v

/-- Adding an arbitrary metric term preserves null nonnegativity in either direction. -/
lemma nonnegOnNullCone_add_smul_metric_iff (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) :
    let g : V →L[ℝ] V →L[ℝ] ℝ := pseudoInnerSL (𝕜 := ℝ)
    NonnegOnNullCone (B + c • g) ↔ NonnegOnNullCone B := by
  have eval (v : V) (hv : pseudoInner ℝ v v = 0) :
      (B v v + c * (pseudoInnerSL (𝕜 := ℝ) v v)) = B v v := by
    rw [(pseudoInnerSL_apply v v).trans hv, mul_zero, add_zero]
  exact ⟨fun h v hv ↦ (h v hv).trans_eq (eval v hv),
    fun h v hv ↦ (h v hv).trans_eq (eval v hv).symm⟩

end PseudoInnerProductSpace

namespace PseudoRiemannian

open PseudoInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] {x : M}

section
open CovariantDerivative (pseudoLeviCivitaConnection ContMDiffCovariantDerivative)

variable [FiniteDimensional ℝ E]
variable [T2Space M] [IsManifold I 2 M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]

variable (I M) in
/-- The *null convergence condition* of the metric: `Ric(v, v) ≥ 0` for every null `v`, Ricci
curvature being that of the Levi-Civita connection. -/
@[expose] def NullConvergence : Prop :=
  ∀ x : M, NonnegOnNullCone ((pseudoLeviCivitaConnection I M).ricci x)

lemma nullConvergence_iff : NullConvergence I M ↔
    ∀ x : M, NonnegOnNullCone ((pseudoLeviCivitaConnection I M).ricci x) :=
  Iff.rfl

/-- Under null convergence, `Ric(k, k) ≥ 0` for every null `k`. -/
lemma NullConvergence.ricci_nonneg (h : NullConvergence I M) {x : M}
    {k : TangentSpace I x} (hk : IsNull k) : 0 ≤ (pseudoLeviCivitaConnection I M).ricci x k k :=
  h x k hk.1

end

/-- A perfect fluid satisfies the null energy condition iff `ρ + p ≥ 0` or its velocity is
orthogonal to every null vector. -/
lemma nonnegOnNullCone_perfectFluid_iff {ρ p : M → ℝ} {U : Π x : M, TangentSpace I x} :
    NonnegOnNullCone (perfectFluid ρ p U x) ↔
      0 ≤ ρ x + p x
          ∨ ∀ v : TangentSpace I x, pseudoInner ℝ v v = 0 → pseudoInner ℝ (U x) v = 0 := by
  constructor
  · intro h
    by_cases hp : 0 ≤ ρ x + p x
    · exact Or.inl hp
    · refine Or.inr fun v hv ↦ ?_
      have ht := h v hv
      rw [perfectFluid_apply, hv, mul_zero, add_zero] at ht
      by_contra hn
      exact (mul_neg_of_neg_of_pos (lt_of_not_ge hp) (mul_self_pos.mpr hn)).not_ge ht
  · rintro (hp | ho) v hv
    · simpa only [perfectFluid_apply, hv, mul_zero, add_zero] using
        (mul_nonneg hp (mul_self_nonneg (pseudoInner ℝ (U x) v)))
    · simp [perfectFluid_apply, hv, ho v hv]

/-- In coindex one, given a nonzero null vector, a perfect fluid with timelike velocity satisfies
the null energy condition iff `ρ + p ≥ 0`. -/
lemma nonnegOnNullCone_perfectFluid_iff_of_timelike {ρ p : M → ℝ} {U : Π x : M, TangentSpace I x}
    (hind : coindex (TangentSpace I x) = 1) (hU : IsTimelike (U x))
    {l : TangentSpace I x} (hl : IsNull l) :
    NonnegOnNullCone (perfectFluid ρ p U x) ↔ 0 ≤ ρ x + p x := by
  rw [nonnegOnNullCone_perfectFluid_iff, or_iff_left]
  exact fun h ↦ IsTimelike.inner_ne_zero hind hU hl.isCausal (h l hl.1)

/-- A minimally coupled real scalar field obeys the null energy condition for every potential. -/
lemma nonnegOnNullCone_scalarFieldStress [FiniteDimensional ℝ E] (φ : M → ℝ) (V : ℝ → ℝ) :
    NonnegOnNullCone (scalarFieldStress I φ V x) := by
  intro v hv
  rw [scalarFieldStress_apply, hv, mul_zero, sub_zero]
  exact mul_self_nonneg _

end PseudoRiemannian

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] {Λ κ : ℝ} {x : M}

/-- On the negative definite Lorentzian screen a twist-free geodesic congruence obeys the
Raychaudhuri differential inequality. Equality at a point detects isotropic deformation
and vanishing null Ricci curvature there. At screen dimension `d = 0` both `θ² / d` and `θ / d`
are Lean's junk value `x / 0 = 0`; the statement then holds because `θ = 0`. -/
lemma raychaudhuri_nullScreen_le [IsContMDiffPseudoRiemannianBundle I 1 E
    (TangentSpace I : M → Type _)]
    {X : Π y : M, TangentSpace I y} (hm : cov.IsPseudoMetricCompatible) (ht : cov.torsion x = 0)
    (hX : CMDiffAt 2 (T% X) x) (hg : ∀ᶠ y in 𝓝 x, cov X y (X y) = 0)
    (hn : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (X y) (X y) = 0) (hx : X x ≠ 0)
    (hind : PseudoInnerProductSpace.coindex (TangentSpace I x) = 1)
    (hRic : 0 ≤ cov.ricci x (X x) (X x)) :
    let B := opticalEndomorphism hm (hX.mdifferentiableAt two_ne_zero) hn
      (hg.self_of_nhds ▸ Submodule.zero_mem _)
    let d : ℝ := Module.finrank ℝ (PseudoInnerProductSpace.NullScreen (X x))
    let θ := cov.divergence X x
    let θ' := mvfderiv I (cov.divergence X) x (X x)
    (PseudoInnerProductSpace.screenMetric (X x)).IsSelfAdjoint B →
      θ' ≤ -(θ ^ 2 / d) ∧
      (θ' = -(θ ^ 2 / d) ↔ B = (θ / d) • 1 ∧ cov.ricci x (X x) (X x) = 0) := by
  intro B d θ θ' hb
  have h := raychaudhuri_nullScreen hm ht hX hg hn
  have hp := PseudoInnerProductSpace.posDef_neg_screenMetric hind ⟨hn.self_of_nhds, hx⟩
  have hs := (PseudoInnerProductSpace.toBilinForm_isSymm.orthogonalQuotient (ℝ ∙ X x)).neg
  have hh := LinearMap.BilinForm.trace_sq_div_le_trace_pow_two hs hp
    fun v w ↦ congrArg Neg.neg (hb v w)
  change θ = LinearMap.trace ℝ _ B ∧ θ' = -LinearMap.trace ℝ _ (B ^ 2) - _ at h
  change (LinearMap.trace ℝ _ B) ^ 2 / d ≤ _ ∧
    ((LinearMap.trace ℝ _ B) ^ 2 / d = _ ↔ _) at hh
  rw [← h.1] at hh
  refine ⟨by linarith only [h.2, hh.1, hRic], ?_⟩
  rw [← hh.2]
  constructor
  · intro he
    exact ⟨by linarith only [h.2, he, hRic, hh.1], by linarith only [h.2, he, hh.1, hRic]⟩
  · rintro ⟨he, hr⟩
    linarith only [h.2, he, hr]

/-- On a null vector `v`, Einstein's equation `G + Λ g = κ T` at `x` reads
`Ric(v, v) = κ T(v, v)`, for every connection. -/
lemma ricci_null {T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (he : cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T)
    {v : TangentSpace I x} (hn : pseudoInner ℝ v v = 0) :
    cov.ricci x v v = κ * T v v := by
  have h := einsteinTensor_add_smul_eq_iff_apply.1 he v v
  rw [einsteinTensor_apply, hn] at h
  linear_combination h

/-- Nonnegative coupling carries the null energy condition to null convergence, at a point and
for every connection. -/
lemma nullConvergence_of_nullEnergy {T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (he : cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T) (hκ : 0 ≤ κ)
    (hT : PseudoInnerProductSpace.NonnegOnNullCone T) :
    PseudoInnerProductSpace.NonnegOnNullCone (cov.ricci x) := by
  intro v hv
  rw [ricci_null he hv]
  exact mul_nonneg hκ (hT v hv)

/-- For positive coupling, null convergence is the null energy condition, at a point and for every
connection, with unrestricted cosmological constant and dimension. -/
lemma nullConvergence_iff_nullEnergy {T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (he : cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T) (hκ : 0 < κ) :
    PseudoInnerProductSpace.NonnegOnNullCone (cov.ricci x) ↔
      PseudoInnerProductSpace.NonnegOnNullCone T := by
  refine ⟨fun h v hv ↦ ?_, nullConvergence_of_nullEnergy he hκ.le⟩
  have h' := h v hv
  rw [ricci_null he hv] at h'
  exact nonneg_of_mul_nonneg_right h' hκ

/-- Null Ricci curvature of a perfect fluid, at a point and for every connection. Pressure zero
gives the dust law. -/
lemma ricci_null_perfectFluid {ρ p : M → ℝ} {U : Π x : M, TangentSpace I x}
    (he : cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • perfectFluid ρ p U x)
    {v : TangentSpace I x} (hn : pseudoInner ℝ v v = 0) :
    cov.ricci x v v = κ * (ρ x + p x) * pseudoInner ℝ (U x) v ^ 2 := by
  rw [ricci_null he hn, perfectFluid_apply, hn]
  ring

/-- The null optical equation with a perfect-fluid source on the intrinsic quotient, for a metric
connection torsion-free at the point, with Einstein's equation at the point. -/
lemma raychaudhuri_perfectFluid
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    {ρ p : M → ℝ} {U X : Π x : M, TangentSpace I x}
    (he : cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • perfectFluid ρ p U x)
    (hm : cov.IsPseudoMetricCompatible) (ht : cov.torsion x = 0) (hX : CMDiffAt 2 (T% X) x)
    (hg : ∀ᶠ y in 𝓝 x, cov X y (X y) = 0) (hn : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (X y) (X y) = 0) :
    let B := opticalEndomorphism hm (hX.mdifferentiableAt two_ne_zero) hn
      (hg.self_of_nhds ▸ Submodule.zero_mem _)
    mvfderiv I (cov.divergence X) x (X x) = -LinearMap.trace ℝ _ (B ^ 2) -
      κ * (ρ x + p x) * pseudoInner ℝ (U x) (X x) ^ 2 := by
  rw [← ricci_null_perfectFluid he hn.self_of_nhds]
  exact (raychaudhuri_nullScreen hm ht hX hg hn).2

end CovariantDerivative

namespace PseudoRiemannian

open CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1] {Λ κ : ℝ} {x : M}

/-- On a null vector `v`, Einstein's equation reads `Ric(v, v) = κ T(v, v)`. -/
lemma SatisfiesEinstein.ricci_null
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (he : SatisfiesEinstein I M Λ κ T) {v : TangentSpace I x} (hn : pseudoInner ℝ v v = 0) :
    (pseudoLeviCivitaConnection I M).ricci x v v = κ * T x v v :=
  CovariantDerivative.ricci_null (he x) hn

/-- Nonnegative coupling carries the null energy condition to null convergence. -/
lemma SatisfiesEinstein.nullConvergence_of_nullEnergy
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (he : SatisfiesEinstein I M Λ κ T) (hκ : 0 ≤ κ)
    (hT : PseudoInnerProductSpace.NonnegOnNullCone (T x)) :
    PseudoInnerProductSpace.NonnegOnNullCone ((pseudoLeviCivitaConnection I M).ricci x) :=
  CovariantDerivative.nullConvergence_of_nullEnergy (he x) hκ hT

/-- For positive coupling, null convergence is the null energy condition, with unrestricted
cosmological constant and spacetime dimension. -/
lemma SatisfiesEinstein.nullConvergence_iff_nullEnergy
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (he : SatisfiesEinstein I M Λ κ T) (hκ : 0 < κ) :
    PseudoInnerProductSpace.NonnegOnNullCone ((pseudoLeviCivitaConnection I M).ricci x) ↔
      PseudoInnerProductSpace.NonnegOnNullCone (T x) :=
  CovariantDerivative.nullConvergence_iff_nullEnergy (he x) hκ

/-- Null Ricci curvature of a perfect fluid. Pressure zero gives the dust law. -/
lemma SatisfiesEinstein.ricci_null_perfectFluid {ρ p : M → ℝ} {U : Π x : M, TangentSpace I x}
    (he : SatisfiesEinstein I M Λ κ (perfectFluid ρ p U))
    {v : TangentSpace I x} (hn : pseudoInner ℝ v v = 0) :
    (pseudoLeviCivitaConnection I M).ricci x v v = κ * (ρ x + p x) * pseudoInner ℝ (U x) v ^ 2 :=
  CovariantDerivative.ricci_null_perfectFluid (he x) hn

/-- The null optical equation with a perfect-fluid source on the intrinsic quotient. -/
lemma SatisfiesEinstein.raychaudhuri_perfectFluid
    {ρ p : M → ℝ} {U X : Π x : M, TangentSpace I x}
    (he : SatisfiesEinstein I M Λ κ (perfectFluid ρ p U)) (hX : CMDiffAt 2 (T% X) x)
    (hg : ∀ᶠ y in 𝓝 x, pseudoLeviCivitaConnection I M X y (X y) = 0)
    (hn : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (X y) (X y) = 0) :
    let B := opticalEndomorphism (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
      (hX.mdifferentiableAt two_ne_zero) hn (hg.self_of_nhds ▸ Submodule.zero_mem _)
    mvfderiv I ((pseudoLeviCivitaConnection I M).divergence X) x (X x) =
      -LinearMap.trace ℝ _ (B ^ 2) - κ * (ρ x + p x) * pseudoInner ℝ (U x) (X x) ^ 2 :=
  CovariantDerivative.raychaudhuri_perfectFluid (he x)
    (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
    (congrFun (torsion_pseudoLeviCivitaConnection_eq_zero I) x) hX hg hn

end PseudoRiemannian
