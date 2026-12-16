/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Relativity.General.JT.Action.Variation

/-!
# The action principle of JT gravity

The de Sitter JT action is `I = (1/16πG) ∫ φ (R - 2) dvol_g + I_matter` ([CK], (4.59)).

## i. Overview

On a
boundaryless surface `M` of any signature, with the volume density of the metric
(`Manifold.volumeDensity`, no orientation), this file proves the action principle: the action is
stationary under every compactly supported variation of the metric and the dilaton exactly when
`R = 2` and `φ` solves the dilaton equation `(□φ + φ) g - Hess φ = 8πG T` ([CK], (4.60)). On
`dS₂`, where `R = 2` holds for every Levi-Civita connection, stationarity is the dilaton equation,
and on the null patch it is its three components in null coordinates.

* `PseudoRiemannian.JT.nullPatchOpens`: the null patch `u v < 1` of `dS₂` as an open
  submanifold.

**Conventions**

Symmetric forms pair by `⟨h, k⟩_g = h_{ab} k^{ab}` (`metricInner`), and a variation of the metric
is `δg_{ab} = h_{ab}`. The stress tensor `T` of the matter action is defined by
`δ I_matter = ½ ∫ ⟨δg, T⟩_g dvol_g`, that is `T_{ab} = -(2/√|g|) δ I_matter/δg^{ab}`, as in
[CK] (4.60). This is the hypothesis `hT`: the matter fields are on shell and do not couple to `φ`.

**Implementation notes**

In dimension two the Einstein tensor vanishes
(`IsPseudoMetricCompatible.einsteinTensor_eq_zero_of_finrank_eq_two`), so the metric variation of
`φ (R - 2) dvol_g` is the weighted Einstein–Hilbert variation at `Λ = 1`
(`hasDerivAt_densityIntegral_add_mul_mul_scalarCurvature_sub_mul_volumeDensity`), and two
fundamental lemmas (`eq_of_forall_densityIntegral_metricInner_mul_volumeDensity_eq`) recover the
field equations. Along each family of metrics the action and the relative action differ by a
constant. [CK] work in Lorentzian signature and fix the induced metric and the dilaton on timelike
boundaries (§4.3); here the surface has any signature, no boundary and no orientation, the
variations have compact support, and the metric need only be `C³` (`C²` in
`action_stationary_iff_of_two` and its companions).

## ii. Key results

* `hasDerivAt_densityIntegral_add_mul_mul_scalarCurvature_sub_two_mul_volumeDensity`: the first
  variation of the gravitational action along `(g + s h, φ + s ψ)` is
  `∫ ψ (R - 2) dvol_g - ∫ ⟨h, (□φ + φ) g - Hess φ⟩_g dvol_g`.
* `relativeAction_stationary_iff`: **the JT action principle**, for the relative action
  `(1/16πG) ∫ ((φ + s ψ)(R_{gₛ} - 2) dvol_{gₛ} - φ (R_g - 2) dvol_g) + I_matter`, which needs no
  integrability.
* `action_stationary_iff`: the same for `(1/16πG) ∫ φ (R - 2) dvol_g + I_matter`, when
  `φ (R - 2) dvol_g` is integrable.
* `action_stationary_dS2_iff`, `components_of_action_stationary_dS2`: on `dS₂` stationarity is the
  dilaton equation, and on the null patch it gives the component equations.
* `action_stationary_vacuum_dS2_iff`: without matter, the action on `dS₂` is stationary exactly at
  the vacuum dilatons `φ = η (Y, X)`, `Y` unique ([CK], (4.62)).
* `dilatonOperator_restrict`, `isSolutionOn_restrict_iff`: the dilaton equation of an open
  submanifold is that of the ambient surface.
* `action_stationary_nullPatch_iff`: on the null patch as an open submanifold of `dS₂`,
  stationarity under variations supported in the patch is the component equations.

Each of these has a version for a `C²` metric and `C²` variations on a `C³` surface
(`relativeAction_stationary_iff_of_two`, `action_stationary_iff_of_two`, …).

## iii. Table of contents

- A. On `dS₂`: stationarity is the dilaton equation, and its components on the null patch
- B. Open submanifolds: the dilaton equation restricts
- C. The action principle on the null patch of `dS₂`

## iv. References

* [CK] W. Cui, D. K. Kolchmeyer, *A de Sitter anti-scrambling algebra*, arXiv:2607.13665, §4.3.
-/

open Bundle Set Filter Module PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
  QuadraticMap
open scoped Manifold Topology ContDiff

namespace PseudoRiemannian.JT

/-!
## A. On `dS₂`: stationarity is the dilaton equation, and its components on the null patch
-/

section DeSitter

public section

/-- The model of `dS₂` is a plane: `EuclideanSpace ℝ (Fin 2)` has dimension `1 + 1`, the degree
of `Manifold.volumeDensity` on a surface. -/
scoped instance instFactFinrankEuclideanSpaceFinTwo :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {cov : CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
  (TangentSpace (𝓡 2) : dS₂ → Type _)} [ContMDiffCovariantDerivative cov 1]

/-- Local notation for a field of bilinear forms on `dS₂`. -/
local notation "TB₂% " h => fun y ↦ TotalSpace.mk'
  (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  (E := fun y : dS₂ ↦ TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ) y (h y)

/-- `R = 2` on `dS₂` for every Levi-Civita connection: the scalar curvature of a Levi-Civita
connection is read in a chart from the metric alone (`scalarCurvature_eq_scalarCurvatureInChart`),
so it is that of `pseudoLeviCivitaConnection`, which is `2` (`scalarCurvature_dS2`). -/
lemma scalarCurvature_eq_two_of_isPseudoLeviCivitaConnection
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (x : dS₂) : cov.scalarCurvature x = 2 := by
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin 2)) x
  rw [scalarCurvature_eq_scalarCurvatureInChart hcov hx, ← scalarCurvature_dS2 x,
    scalarCurvature_eq_scalarCurvatureInChart
      (CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (𝓡 2)) hx]

/-- **The JT action principle** on `dS₂` ([CK], (4.59)–(4.60)): for a `C²` dilaton, `G ≠ 0` and a
continuous symmetric stress tensor `T` defined by the matter action, the total action
`(1/16πG) ∫ φ (R - 2) dvol + I_matter` is stationary under every compactly supported variation
exactly when `φ` solves the dilaton equation `(□φ + φ) g - Hess φ = 8πG T` on all of `dS₂`
(`action_stationary_iff`; `R = 2` is a theorem, `scalarCurvature_dS2`, and the action density
`φ (R - 2) dvol` vanishes, so it is integrable). -/
lemma action_stationary_dS2_iff (hcov : cov.IsPseudoLeviCivitaConnection) {φ : dS₂ → ℝ}
    (hφ : ContMDiff (𝓡 2) 𝓘(ℝ) 2 φ) {G : ℝ} (hG : G ≠ 0)
    {T : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ}
    (hTc : ContMDiff (𝓡 2) ((𝓡 2).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 (TB₂% T))
    (hTs : ∀ x a b, T x a b = T x b a)
    (Imatter : (Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) → ℝ)
    (hT : ∀ h : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ,
      ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 3 (TB₂% h) →
      (∀ x a b, h x a b = h x b a) → ∀ K : Set dS₂, IsCompact K → (∀ x ∉ K, h x = 0) →
        HasDerivAt (fun s : ℝ ↦ Imatter fun x ↦
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x)
          (2⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦ metricInner (h x) (T x) •
            Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
              PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x)) 0) :
    (∀ (h : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) (ψ : dS₂ → ℝ)
      (K : Set dS₂), ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 3 (TB₂% h) →
      (∀ x a b, h x a b = h x b a) →
      Continuous ψ → IsCompact K → (∀ x ∉ K, h x = 0) → (∀ x ∉ K, ψ x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 2) 3 (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : dS₂ → Type _))
        (covs : ℝ → CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : dS₂ → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ (16 * Real.pi * G)⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦
            ((φ x + s * ψ x) *
              ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2)) •
              Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (gs s).pseudoInner x) +
          Imatter (gs s).pseudoInner) 0 0) ↔
      IsSolutionOn cov 1 (8 * Real.pi * G) T univ φ := by
  have hscal := scalarCurvature_eq_two_of_isPseudoLeviCivitaConnection hcov
  have hint : Manifold.DensityIntegrable (𝓡 2) (fun x ↦ (φ x * (cov.scalarCurvature x - 2)) •
      Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x) := by
    have h0 : (fun x ↦ (φ x * (cov.scalarCurvature x - 2)) •
        Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x) = 0 := by
      funext x
      rw [hscal x, sub_self, mul_zero]
      ext b
      simp
    rw [h0]
    exact Manifold.densityIntegrable_zero (𝓡 2)
  exact (action_stationary_iff hcov hφ hint hG hTc hTs Imatter hT).trans (and_iff_right hscal)

/-- Stationarity of the JT action on `dS₂` gives the components of the dilaton
equation on the null patch `uv < 1` (`action_stationary_dS2_iff`, `isSolutionOn_nullPatch_iff`):
with `Φ = φ ∘ X` in the null chart `ds² = -4 du dv/(1 - uv)²`, `κ = 8πG`,
`-∂²_u Φ + 2v/(1 - uv) ∂_u Φ = κ T_uu`, `-∂²_v Φ + 2u/(1 - uv) ∂_v Φ = κ T_vv` and
`∂_u ∂_v Φ - 2/(1 - uv)² Φ = κ T_uv`. The null patch is the half `X¹ > -1` of `dS₂`; the action
principle gives the dilaton equation on all of `dS₂`. -/
lemma components_of_action_stationary_dS2 (hcov : cov.IsPseudoLeviCivitaConnection) {φ : dS₂ → ℝ}
    (hφ : ContMDiff (𝓡 2) 𝓘(ℝ) 2 φ) {G : ℝ} (hG : G ≠ 0)
    {T : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ}
    (hTc : ContMDiff (𝓡 2) ((𝓡 2).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 (TB₂% T))
    (hTs : ∀ x a b, T x a b = T x b a)
    (Imatter : (Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) → ℝ)
    (hT : ∀ h : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ,
      ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 3 (TB₂% h) →
      (∀ x a b, h x a b = h x b a) → ∀ K : Set dS₂, IsCompact K → (∀ x ∉ K, h x = 0) →
        HasDerivAt (fun s : ℝ ↦ Imatter fun x ↦
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x)
          (2⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦ metricInner (h x) (T x) •
            Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
              PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x)) 0)
    (hst : ∀ (h : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ)
      (ψ : dS₂ → ℝ) (K : Set dS₂), ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 3 (TB₂% h) →
      (∀ x a b, h x a b = h x b a) →
      Continuous ψ → IsCompact K → (∀ x ∉ K, h x = 0) → (∀ x ∉ K, ψ x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 2) 3 (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : dS₂ → Type _))
        (covs : ℝ → CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : dS₂ → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ (16 * Real.pi * G)⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦
            ((φ x + s * ψ x) *
              ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2)) •
              Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (gs s).pseudoInner x) +
          Imatter (gs s).pseudoInner) 0 0)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ∀ p : nullDomain, φ (nullChart p) = Φ p) (p : nullDomain) :
    -fderiv ℝ (fderiv ℝ Φ) p (1, 0) (1, 0) +
        2 * p.1.2 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (1, 0) =
      8 * Real.pi * G * T (nullChart p) (nullFrame p (1, 0)) (nullFrame p (1, 0)) ∧
    -fderiv ℝ (fderiv ℝ Φ) p (0, 1) (0, 1) +
        2 * p.1.1 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (0, 1) =
      8 * Real.pi * G * T (nullChart p) (nullFrame p (0, 1)) (nullFrame p (0, 1)) ∧
    fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, 1) - 2 / (1 - p.1.1 * p.1.2) ^ 2 * Φ p =
      8 * Real.pi * G * T (nullChart p) (nullFrame p (1, 0)) (nullFrame p (0, 1)) := by
  have hsol := (action_stationary_dS2_iff hcov hφ hG hTc hTs Imatter hT).1 hst
  exact (isSolutionOn_nullPatch_iff hcov hTs hΦ fun x _ ↦ hφ x).1
    (fun x _ ↦ hsol x (mem_univ x)) p

/-- The source-free JT action on `dS₂` is stationary exactly at the vacuum dilatons
`φ = η (Y, X)`, `Y` unique ([CK], (4.62)): `action_stationary_dS2_iff` with
`I_matter = 0`, `T = 0`, and `isSolutionOn_univ_zero_iff`. -/
lemma action_stationary_vacuum_dS2_iff (hcov : cov.IsPseudoLeviCivitaConnection) {φ : dS₂ → ℝ}
    (hφ : ContMDiff (𝓡 2) 𝓘(ℝ) 2 φ) {G : ℝ} (hG : G ≠ 0) :
    (∀ (h : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) (ψ : dS₂ → ℝ)
      (K : Set dS₂), ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 3 (TB₂% h) →
      (∀ x a b, h x a b = h x b a) →
      Continuous ψ → IsCompact K → (∀ x ∉ K, h x = 0) → (∀ x ∉ K, ψ x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 2) 3 (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : dS₂ → Type _))
        (covs : ℝ → CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : dS₂ → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ (16 * Real.pi * G)⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦
            ((φ x + s * ψ x) *
              ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2)) •
              Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (gs s).pseudoInner x)) 0 0) ↔
      ∃! Y : Fin 3 → ℝ, ∀ x : dS₂, φ x = associated η Y x := by
  have hTc : ContMDiff (𝓡 2) ((𝓡 2).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0
      (TB₂% (0 : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ)) :=
    contMDiff_zeroSection ℝ
      (fun y : dS₂ ↦ TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ)
  have hT : ∀ h : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ,
      ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 3 (TB₂% h) →
      (∀ x a b, h x a b = h x b a) → ∀ K : Set dS₂, IsCompact K → (∀ x ∉ K, h x = 0) →
        HasDerivAt (fun s : ℝ ↦ (fun _ ↦ (0 : ℝ)) fun x ↦
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x)
          (2⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦ metricInner (h x)
            ((0 : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) x) •
            Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
              PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
                TangentSpace (𝓡 2) y)) x)) 0 := by
    intro h _ _ _ _ _
    have h00 : (fun x ↦ metricInner (h x)
        ((0 : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) x) •
        Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x) = 0 := by
      funext x
      ext b
      simp
    rw [h00, Manifold.densityIntegral_zero, mul_zero]
    exact hasDerivAt_const _ _
  have key := action_stationary_dS2_iff hcov hφ hG hTc (fun _ _ _ ↦ rfl) (fun _ ↦ 0) hT
  simp only [add_zero] at key
  exact key.trans ((isSolutionOn_univ_zero_iff hcov).trans (and_iff_right hφ))

/-- At the textbook regularity (`C²` variations, `action_stationary_iff_of_two`).
**The JT action principle** on `dS₂` ([CK], (4.59)–(4.60)): for a `C²` dilaton, `G ≠ 0` and a
continuous symmetric stress tensor `T` defined by the matter action, the total action
`(1/16πG) ∫ φ (R - 2) dvol + I_matter` is stationary under every compactly supported variation
exactly when `φ` solves the dilaton equation `(□φ + φ) g - Hess φ = 8πG T` on all of `dS₂`
(`action_stationary_iff_of_two`; `R = 2` is a theorem, `scalarCurvature_dS2`, and the action density
`φ (R - 2) dvol` vanishes, so it is integrable). -/
lemma action_stationary_dS2_iff_of_two (hcov : cov.IsPseudoLeviCivitaConnection) {φ : dS₂ → ℝ}
    (hφ : ContMDiff (𝓡 2) 𝓘(ℝ) 2 φ) {G : ℝ} (hG : G ≠ 0)
    {T : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ}
    (hTc : ContMDiff (𝓡 2) ((𝓡 2).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 (TB₂% T))
    (hTs : ∀ x a b, T x a b = T x b a)
    (Imatter : (Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) → ℝ)
    (hT : ∀ h : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ,
      ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 2 (TB₂% h) →
      (∀ x a b, h x a b = h x b a) → ∀ K : Set dS₂, IsCompact K → (∀ x ∉ K, h x = 0) →
        HasDerivAt (fun s : ℝ ↦ Imatter fun x ↦
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x)
          (2⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦ metricInner (h x) (T x) •
            Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
              PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x)) 0) :
    (∀ (h : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) (ψ : dS₂ → ℝ)
      (K : Set dS₂), ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 2 (TB₂% h) →
      (∀ x a b, h x a b = h x b a) →
      Continuous ψ → IsCompact K → (∀ x ∉ K, h x = 0) → (∀ x ∉ K, ψ x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 2) 2 (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : dS₂ → Type _))
        (covs : ℝ → CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : dS₂ → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ (16 * Real.pi * G)⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦
            ((φ x + s * ψ x) *
              ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2)) •
              Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (gs s).pseudoInner x) +
          Imatter (gs s).pseudoInner) 0 0) ↔
      IsSolutionOn cov 1 (8 * Real.pi * G) T univ φ := by
  have hscal := scalarCurvature_eq_two_of_isPseudoLeviCivitaConnection hcov
  have hint : Manifold.DensityIntegrable (𝓡 2) (fun x ↦ (φ x * (cov.scalarCurvature x - 2)) •
      Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x) := by
    have h0 : (fun x ↦ (φ x * (cov.scalarCurvature x - 2)) •
        Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x) = 0 := by
      funext x
      rw [hscal x, sub_self, mul_zero]
      ext b
      simp
    rw [h0]
    exact Manifold.densityIntegrable_zero (𝓡 2)
  exact (action_stationary_iff_of_two hcov hφ hint hG hTc hTs Imatter hT).trans
    (and_iff_right hscal)

/-- At the textbook regularity (`C²` variations, `action_stationary_iff_of_two`).
Stationarity of the JT action on `dS₂` gives the components of the dilaton
equation on the null patch `uv < 1` (`action_stationary_dS2_iff_of_two`,
`isSolutionOn_nullPatch_iff`): with `Φ = φ ∘ X` in the null chart `ds² = -4 du dv/(1 - uv)²`,
`κ = 8πG`, `-∂²_u Φ + 2v/(1 - uv) ∂_u Φ = κ T_uu`, `-∂²_v Φ + 2u/(1 - uv) ∂_v Φ = κ T_vv` and
`∂_u ∂_v Φ - 2/(1 - uv)² Φ = κ T_uv`. The null patch is the half `X¹ > -1` of `dS₂`; the action
principle gives the dilaton equation on all of `dS₂`. -/
lemma components_of_action_stationary_dS2_of_two (hcov : cov.IsPseudoLeviCivitaConnection)
    {φ : dS₂ → ℝ}
    (hφ : ContMDiff (𝓡 2) 𝓘(ℝ) 2 φ) {G : ℝ} (hG : G ≠ 0)
    {T : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ}
    (hTc : ContMDiff (𝓡 2) ((𝓡 2).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 (TB₂% T))
    (hTs : ∀ x a b, T x a b = T x b a)
    (Imatter : (Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) → ℝ)
    (hT : ∀ h : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ,
      ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 2 (TB₂% h) →
      (∀ x a b, h x a b = h x b a) → ∀ K : Set dS₂, IsCompact K → (∀ x ∉ K, h x = 0) →
        HasDerivAt (fun s : ℝ ↦ Imatter fun x ↦
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x)
          (2⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦ metricInner (h x) (T x) •
            Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
              PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x)) 0)
    (hst : ∀ (h : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ)
      (ψ : dS₂ → ℝ) (K : Set dS₂), ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 2 (TB₂% h) →
      (∀ x a b, h x a b = h x b a) →
      Continuous ψ → IsCompact K → (∀ x ∉ K, h x = 0) → (∀ x ∉ K, ψ x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 2) 2 (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : dS₂ → Type _))
        (covs : ℝ → CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : dS₂ → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ (16 * Real.pi * G)⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦
            ((φ x + s * ψ x) *
              ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2)) •
              Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (gs s).pseudoInner x) +
          Imatter (gs s).pseudoInner) 0 0)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ∀ p : nullDomain, φ (nullChart p) = Φ p) (p : nullDomain) :
    -fderiv ℝ (fderiv ℝ Φ) p (1, 0) (1, 0) +
        2 * p.1.2 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (1, 0) =
      8 * Real.pi * G * T (nullChart p) (nullFrame p (1, 0)) (nullFrame p (1, 0)) ∧
    -fderiv ℝ (fderiv ℝ Φ) p (0, 1) (0, 1) +
        2 * p.1.1 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (0, 1) =
      8 * Real.pi * G * T (nullChart p) (nullFrame p (0, 1)) (nullFrame p (0, 1)) ∧
    fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, 1) - 2 / (1 - p.1.1 * p.1.2) ^ 2 * Φ p =
      8 * Real.pi * G * T (nullChart p) (nullFrame p (1, 0)) (nullFrame p (0, 1)) := by
  have hsol := (action_stationary_dS2_iff_of_two hcov hφ hG hTc hTs Imatter hT).1 hst
  exact (isSolutionOn_nullPatch_iff hcov hTs hΦ fun x _ ↦ hφ x).1
    (fun x _ ↦ hsol x (mem_univ x)) p

/-- At the textbook regularity (`C²` variations, `action_stationary_iff_of_two`).
The source-free JT action on `dS₂` is stationary exactly at the vacuum dilatons
`φ = η (Y, X)`, `Y` unique ([CK], (4.62)): `action_stationary_dS2_iff_of_two` with
`I_matter = 0`, `T = 0`, and `isSolutionOn_univ_zero_iff`. -/
lemma action_stationary_vacuum_dS2_iff_of_two (hcov : cov.IsPseudoLeviCivitaConnection)
    {φ : dS₂ → ℝ}
    (hφ : ContMDiff (𝓡 2) 𝓘(ℝ) 2 φ) {G : ℝ} (hG : G ≠ 0) :
    (∀ (h : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) (ψ : dS₂ → ℝ)
      (K : Set dS₂), ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 2 (TB₂% h) →
      (∀ x a b, h x a b = h x b a) →
      Continuous ψ → IsCompact K → (∀ x ∉ K, h x = 0) → (∀ x ∉ K, ψ x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 2) 2 (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : dS₂ → Type _))
        (covs : ℝ → CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : dS₂ → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ (16 * Real.pi * G)⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦
            ((φ x + s * ψ x) *
              ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2)) •
              Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (gs s).pseudoInner x)) 0 0) ↔
      ∃! Y : Fin 3 → ℝ, ∀ x : dS₂, φ x = associated η Y x := by
  have hTc : ContMDiff (𝓡 2) ((𝓡 2).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0
      (TB₂% (0 : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ)) :=
    contMDiff_zeroSection ℝ
      (fun y : dS₂ ↦ TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ)
  have hT : ∀ h : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ,
      ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 2 (TB₂% h) →
      (∀ x a b, h x a b = h x b a) → ∀ K : Set dS₂, IsCompact K → (∀ x ∉ K, h x = 0) →
        HasDerivAt (fun s : ℝ ↦ (fun _ ↦ (0 : ℝ)) fun x ↦
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x)
          (2⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦ metricInner (h x)
            ((0 : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) x) •
            Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
              PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
                TangentSpace (𝓡 2) y)) x)) 0 := by
    intro h _ _ _ _ _
    have h00 : (fun x ↦ metricInner (h x)
        ((0 : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) x) •
        Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x) = 0 := by
      funext x
      ext b
      simp
    rw [h00, Manifold.densityIntegral_zero, mul_zero]
    exact hasDerivAt_const _ _
  have key := action_stationary_dS2_iff_of_two hcov hφ hG hTc (fun _ _ _ ↦ rfl) (fun _ ↦ 0) hT
  simp only [add_zero] at key
  exact key.trans ((isSolutionOn_univ_zero_iff hcov).trans (and_iff_right hφ))

end

end DeSitter

/-!
## B. Open submanifolds: the dilaton equation restricts
-/

section OpenSubmanifold

open TopologicalSpace TopologicalSpace.Opens
open scoped TopologicalSpace.Opens

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] {U : Opens M}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {covU : CovariantDerivative I E (TangentSpace I : U → Type _)}

omit [T2Space M] in
/-- The dilaton operator of an open submanifold is that of `M`: `D_U (φ|_U) = D_M φ` at
points of `U` where `φ` is `C²`, for Levi-Civita connections of `U` and `M`
(`IsPseudoLeviCivitaConnection.divergence_gradient_restrict`, `hessian_restrict`). -/
lemma dilatonOperator_restrict (hcovU : covU.IsPseudoLeviCivitaConnection)
    (hcov : cov.IsPseudoLeviCivitaConnection) {Λ : ℝ} {φ : M → ℝ} {x : U}
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (a b : TangentSpace I x) :
    dilatonOperator covU Λ (φ ∘ Subtype.val) x a b = dilatonOperator cov Λ φ x a b := by
  have hU : dilatonOperator covU Λ (φ ∘ Subtype.val) x a b =
      (covU.divergence (gradient I (φ ∘ Subtype.val)) x + Λ * φ x) * pseudoInner ℝ a b -
        covU.hessian (trivial I U ℝ) (φ ∘ Subtype.val) x a b := by
    simp only [dilatonOperator, sub_apply, smul_apply, smul_eq_mul,
      PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ), Function.comp_apply]
  have hM (a' b' : TangentSpace I (x : M)) : dilatonOperator cov Λ φ x a' b' =
      (cov.divergence (gradient I φ) x + Λ * φ x) * pseudoInner ℝ a' b' -
        cov.hessian (trivial I M ℝ) φ x a' b' := by
    simp only [dilatonOperator, sub_apply, smul_apply, smul_eq_mul,
      PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ)]
  rw [hU, hM a b, IsPseudoLeviCivitaConnection.divergence_gradient_restrict hcovU hcov hφ,
    IsPseudoLeviCivitaConnection.hessian_restrict hcovU hcov hφ a b]
  rfl

omit [T2Space M] in
/-- Solutions restrict to open submanifolds, and only there: `φ|_U` solves the dilaton
equation of `U` with source `T|_U` exactly when `φ` solves that of `M` on `U`
(`dilatonOperator_restrict`; `C²` is local, `contMDiffAt_subtype_iff`). -/
lemma isSolutionOn_restrict_iff (hcovU : covU.IsPseudoLeviCivitaConnection)
    (hcov : cov.IsPseudoLeviCivitaConnection) {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {φ : M → ℝ} :
    IsSolutionOn covU Λ κ (fun x : U ↦ T x) univ (φ ∘ Subtype.val) ↔
      IsSolutionOn cov Λ κ T U φ := by
  constructor
  · intro h y hy
    obtain ⟨h2, hD⟩ := h ⟨y, hy⟩ trivial
    have h2' : ContMDiffAt I 𝓘(ℝ) 2 φ y := contMDiffAt_subtype_iff.mp h2
    refine ⟨h2', ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ?_⟩
    exact (dilatonOperator_restrict hcovU hcov (x := ⟨y, hy⟩) h2' a b).symm.trans
      (DFunLike.congr_fun (DFunLike.congr_fun hD a) b)
  · intro h x _
    obtain ⟨h2, hD⟩ := h x x.2
    refine ⟨contMDiffAt_subtype_iff.mpr h2,
      ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ?_⟩
    exact (dilatonOperator_restrict hcovU hcov h2 a b).trans
      (DFunLike.congr_fun (DFunLike.congr_fun hD a) b)

end

end OpenSubmanifold

/-!
## C. The action principle on the null patch of `dS₂`
-/

section NullPatch

open TopologicalSpace TopologicalSpace.Opens
open scoped TopologicalSpace.Opens

@[expose] public section

/-- The null patch of `dS₂` as an open submanifold: the half `X¹ > -1`, the image of the
null chart (`exists_nullChart_eq`), with the restricted metric. -/
def nullPatchOpens : Opens dS₂ := ⟨nullPatch, isOpen_nullPatch⟩

end

public section

lemma mem_nullPatchOpens {x : dS₂} : x ∈ nullPatchOpens ↔ x ∈ nullPatch := Iff.rfl

variable {covU : CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
  (TangentSpace (𝓡 2) : nullPatchOpens → Type _)} [ContMDiffCovariantDerivative covU 1]

/-- Local notation for a field of bilinear forms on the null patch. -/
local notation "TBU% " h => fun y ↦ TotalSpace.mk'
  (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  (E := fun y : nullPatchOpens ↦ TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ) y
    (h y)

/-- `R = 2` on the null patch for every Levi-Civita connection of the restricted metric: the
scalar curvature of an open submanifold is that of `dS₂`
(`IsPseudoLeviCivitaConnection.scalarCurvature_restrict`,
`scalarCurvature_eq_two_of_isPseudoLeviCivitaConnection`). -/
lemma scalarCurvature_nullPatchOpens (hcovU : covU.IsPseudoLeviCivitaConnection)
    (x : nullPatchOpens) : covU.scalarCurvature x = 2 := by
  rw [IsPseudoLeviCivitaConnection.scalarCurvature_restrict hcovU
    (CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (𝓡 2)) x]
  exact scalarCurvature_eq_two_of_isPseudoLeviCivitaConnection
    (CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (𝓡 2)) x

/-- **The JT action principle** on the null patch: on the null
patch `u v < 1` of `dS₂` as an open submanifold, for a `C²` dilaton `φ`, `G ≠ 0` and a continuous
symmetric stress tensor `T` defined by the matter action, the total action
`(1/16πG) ∫ φ (R - 2) dvol + I_matter` is stationary under every variation compactly supported in
the patch exactly when, at every `(u, v)` with `u v < 1`, with `Φ = φ ∘ X` and `κ = 8πG`,
`-∂²_u Φ + 2v/(1 - uv) ∂_u Φ = κ T_uu`, `-∂²_v Φ + 2u/(1 - uv) ∂_v Φ = κ T_vv` and
`∂_u ∂_v Φ - 2/(1 - uv)² Φ = κ T_uv`. The action principle of the open submanifold
(`action_stationary_iff`, with `R = 2` by `scalarCurvature_nullPatchOpens`) is the dilaton
equation of the patch, which is that of `dS₂` on the patch (`isSolutionOn_restrict_iff`) and so
the component equations (`isSolutionOn_nullPatch_iff`). -/
lemma action_stationary_nullPatch_iff (hcovU : covU.IsPseudoLeviCivitaConnection)
    {φ : nullPatchOpens → ℝ} (hφ : ContMDiff (𝓡 2) 𝓘(ℝ) 2 φ) {G : ℝ} (hG : G ≠ 0)
    {T : Π x : nullPatchOpens, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ}
    (hTc : ContMDiff (𝓡 2) ((𝓡 2).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 (TBU% T))
    (hTs : ∀ x a b, T x a b = T x b a)
    (Imatter : (Π x : nullPatchOpens,
      TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) → ℝ)
    (hT : ∀ h : Π x : nullPatchOpens, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ,
      ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 3 (TBU% h) →
      (∀ x a b, h x a b = h x b a) → ∀ K : Set nullPatchOpens, IsCompact K →
        (∀ x ∉ K, h x = 0) →
        HasDerivAt (fun s : ℝ ↦ Imatter fun x ↦
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x)
          (2⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦ metricInner (h x) (T x) •
            Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
              PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x)) 0)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ∀ p : nullDomain, φ ⟨nullChart p, nullChart_mem_nullPatch p⟩ = Φ p) :
    (∀ (h : Π x : nullPatchOpens, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ)
      (ψ : nullPatchOpens → ℝ) (K : Set nullPatchOpens), ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 3 (TBU% h) →
      (∀ x a b, h x a b = h x b a) →
      Continuous ψ → IsCompact K → (∀ x ∉ K, h x = 0) → (∀ x ∉ K, ψ x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 2) 3 (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : nullPatchOpens → Type _))
        (covs : ℝ → CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : nullPatchOpens → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ (16 * Real.pi * G)⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦
            ((φ x + s * ψ x) *
              ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2)) •
              Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (gs s).pseudoInner x) +
          Imatter (gs s).pseudoInner) 0 0) ↔
      ∀ p : nullDomain,
        -fderiv ℝ (fderiv ℝ Φ) p (1, 0) (1, 0) +
            2 * p.1.2 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (1, 0) =
          8 * Real.pi * G * T ⟨nullChart p, nullChart_mem_nullPatch p⟩ (nullFrame p (1, 0))
            (nullFrame p (1, 0)) ∧
        -fderiv ℝ (fderiv ℝ Φ) p (0, 1) (0, 1) +
            2 * p.1.1 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (0, 1) =
          8 * Real.pi * G * T ⟨nullChart p, nullChart_mem_nullPatch p⟩ (nullFrame p (0, 1))
            (nullFrame p (0, 1)) ∧
        fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, 1) - 2 / (1 - p.1.1 * p.1.2) ^ 2 * Φ p =
          8 * Real.pi * G * T ⟨nullChart p, nullChart_mem_nullPatch p⟩ (nullFrame p (1, 0))
            (nullFrame p (0, 1)) := by
  classical
  have hcov := CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection
    (𝓡 2) (M := dS₂)
  have hscal := scalarCurvature_nullPatchOpens hcovU
  have hint : Manifold.DensityIntegrable (𝓡 2) (fun x ↦ (φ x * (covU.scalarCurvature x - 2)) •
      Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x) := by
    have h0 : (fun x ↦ (φ x * (covU.scalarCurvature x - 2)) •
        Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x) = 0 := by
      funext x
      rw [hscal x, sub_self, mul_zero]
      ext b
      simp
    rw [h0]
    exact Manifold.densityIntegrable_zero (𝓡 2)
  -- the dilaton and the source, extended from the patch to `dS₂`
  obtain ⟨φ', hφφ'⟩ : ∃ φ' : dS₂ → ℝ, φ' ∘ Subtype.val = φ :=
    ⟨Function.extend (Subtype.val : nullPatchOpens → dS₂) φ 0,
      funext fun x ↦ Subtype.val_injective.extend_apply φ 0 x⟩
  obtain ⟨T', hTT', hT's⟩ : ∃ T' : Π x : dS₂,
      TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ,
      (∀ x : nullPatchOpens, T' x = T x) ∧ ∀ x a b, T' x a b = T' x b a := by
    refine ⟨fun y ↦ if hy : y ∈ nullPatch then T ⟨y, hy⟩ else 0,
      fun x ↦ dite_eq_left x.2, fun x a b ↦ ?_⟩
    by_cases hx : x ∈ nullPatch
    · have e : (if hy : x ∈ nullPatch then T ⟨x, hy⟩ else 0 :
          TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) = T ⟨x, hx⟩ := dite_eq_left hx
      exact (congrArg (fun A : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ ↦ A a b)
        e).trans ((hTs ⟨x, hx⟩ a b).trans
          (congrArg (fun A : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ ↦ A b a)
            e).symm)
    · have e : (if hy : x ∈ nullPatch then T ⟨x, hy⟩ else 0 :
          TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) = 0 := dite_eq_right hx
      exact (congrArg (fun A : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ ↦ A a b)
        e).trans (congrArg (fun A : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ ↦
          A b a) e).symm
  have hφ'2 : ∀ x ∈ nullPatch, ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 φ' x := fun x hx ↦
    contMDiffAt_subtype_iff (U := nullPatchOpens) (x := ⟨x, hx⟩) |>.mp (by
      rw [show (fun y : nullPatchOpens ↦ φ' y) = φ from hφφ']
      exact hφ _)
  have hΦ' : ∀ p : nullDomain, φ' (nullChart p) = Φ p := fun p ↦ by
    rw [← hΦ p, ← hφφ']
    rfl
  have hTf : (fun x : nullPatchOpens ↦ T' x) = T := funext hTT'
  have key : IsSolutionOn covU 1 (8 * Real.pi * G) T univ φ ↔
      IsSolutionOn (pseudoLeviCivitaConnection (𝓡 2) dS₂) 1 (8 * Real.pi * G) T' nullPatch φ' := by
    have h := isSolutionOn_restrict_iff (U := nullPatchOpens) hcovU hcov (Λ := 1)
      (κ := 8 * Real.pi * G) (T := T') (φ := φ')
    rwa [hφφ', hTf] at h
  have hTp (p : nullDomain) : T' (nullChart p) = T ⟨nullChart p, nullChart_mem_nullPatch p⟩ :=
    hTT' ⟨nullChart p, nullChart_mem_nullPatch p⟩
  refine ((action_stationary_iff hcovU hφ hint hG hTc hTs Imatter hT).trans
    (and_iff_right hscal)).trans (key.trans ((isSolutionOn_nullPatch_iff hcov hT's hΦ'
      hφ'2).trans ?_))
  simp only [hTp]
  exact Iff.rfl


/-- At the textbook regularity (`C²` variations, `action_stationary_iff_of_two`).
**The JT action principle** on the null patch: on the null
patch `u v < 1` of `dS₂` as an open submanifold, for a `C²` dilaton `φ`, `G ≠ 0` and a continuous
symmetric stress tensor `T` defined by the matter action, the total action
`(1/16πG) ∫ φ (R - 2) dvol + I_matter` is stationary under every variation compactly supported in
the patch exactly when, at every `(u, v)` with `u v < 1`, with `Φ = φ ∘ X` and `κ = 8πG`,
`-∂²_u Φ + 2v/(1 - uv) ∂_u Φ = κ T_uu`, `-∂²_v Φ + 2u/(1 - uv) ∂_v Φ = κ T_vv` and
`∂_u ∂_v Φ - 2/(1 - uv)² Φ = κ T_uv`. The action principle of the open submanifold
(`action_stationary_iff_of_two`, with `R = 2` by `scalarCurvature_nullPatchOpens`) is the dilaton
equation of the patch, which is that of `dS₂` on the patch (`isSolutionOn_restrict_iff`) and so
the component equations (`isSolutionOn_nullPatch_iff`). -/
lemma action_stationary_nullPatch_iff_of_two (hcovU : covU.IsPseudoLeviCivitaConnection)
    {φ : nullPatchOpens → ℝ} (hφ : ContMDiff (𝓡 2) 𝓘(ℝ) 2 φ) {G : ℝ} (hG : G ≠ 0)
    {T : Π x : nullPatchOpens, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ}
    (hTc : ContMDiff (𝓡 2) ((𝓡 2).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 (TBU% T))
    (hTs : ∀ x a b, T x a b = T x b a)
    (Imatter : (Π x : nullPatchOpens,
      TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) → ℝ)
    (hT : ∀ h : Π x : nullPatchOpens, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ,
      ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 2 (TBU% h) →
      (∀ x a b, h x a b = h x b a) → ∀ K : Set nullPatchOpens, IsCompact K →
        (∀ x ∉ K, h x = 0) →
        HasDerivAt (fun s : ℝ ↦ Imatter fun x ↦
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x)
          (2⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦ metricInner (h x) (T x) •
            Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
              PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x)) 0)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ∀ p : nullDomain, φ ⟨nullChart p, nullChart_mem_nullPatch p⟩ = Φ p) :
    (∀ (h : Π x : nullPatchOpens, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ)
      (ψ : nullPatchOpens → ℝ) (K : Set nullPatchOpens), ContMDiff (𝓡 2) ((𝓡 2).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 2 (TBU% h) →
      (∀ x a b, h x a b = h x b a) →
      Continuous ψ → IsCompact K → (∀ x ∉ K, h x = 0) → (∀ x ∉ K, ψ x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 2) 2 (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : nullPatchOpens → Type _))
        (covs : ℝ → CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
          (TangentSpace (𝓡 2) : nullPatchOpens → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 2) x)).symm :
            TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) + s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ (16 * Real.pi * G)⁻¹ * Manifold.densityIntegral (𝓡 2) (fun x ↦
            ((φ x + s * ψ x) *
              ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2)) •
              Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (gs s).pseudoInner x) +
          Imatter (gs s).pseudoInner) 0 0) ↔
      ∀ p : nullDomain,
        -fderiv ℝ (fderiv ℝ Φ) p (1, 0) (1, 0) +
            2 * p.1.2 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (1, 0) =
          8 * Real.pi * G * T ⟨nullChart p, nullChart_mem_nullPatch p⟩ (nullFrame p (1, 0))
            (nullFrame p (1, 0)) ∧
        -fderiv ℝ (fderiv ℝ Φ) p (0, 1) (0, 1) +
            2 * p.1.1 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (0, 1) =
          8 * Real.pi * G * T ⟨nullChart p, nullChart_mem_nullPatch p⟩ (nullFrame p (0, 1))
            (nullFrame p (0, 1)) ∧
        fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, 1) - 2 / (1 - p.1.1 * p.1.2) ^ 2 * Φ p =
          8 * Real.pi * G * T ⟨nullChart p, nullChart_mem_nullPatch p⟩ (nullFrame p (1, 0))
            (nullFrame p (0, 1)) := by
  classical
  have hcov := CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection
    (𝓡 2) (M := dS₂)
  have hscal := scalarCurvature_nullPatchOpens hcovU
  have hint : Manifold.DensityIntegrable (𝓡 2) (fun x ↦ (φ x * (covU.scalarCurvature x - 2)) •
      Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x) := by
    have h0 : (fun x ↦ (φ x * (covU.scalarCurvature x - 2)) •
        Manifold.volumeDensity (n := 1 + 1) (𝓡 2) (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 2) y)) x) = 0 := by
      funext x
      rw [hscal x, sub_self, mul_zero]
      ext b
      simp
    rw [h0]
    exact Manifold.densityIntegrable_zero (𝓡 2)
  -- the dilaton and the source, extended from the patch to `dS₂`
  obtain ⟨φ', hφφ'⟩ : ∃ φ' : dS₂ → ℝ, φ' ∘ Subtype.val = φ :=
    ⟨Function.extend (Subtype.val : nullPatchOpens → dS₂) φ 0,
      funext fun x ↦ Subtype.val_injective.extend_apply φ 0 x⟩
  obtain ⟨T', hTT', hT's⟩ : ∃ T' : Π x : dS₂,
      TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ,
      (∀ x : nullPatchOpens, T' x = T x) ∧ ∀ x a b, T' x a b = T' x b a := by
    refine ⟨fun y ↦ if hy : y ∈ nullPatch then T ⟨y, hy⟩ else 0,
      fun x ↦ dite_eq_left x.2, fun x a b ↦ ?_⟩
    by_cases hx : x ∈ nullPatch
    · have e : (if hy : x ∈ nullPatch then T ⟨x, hy⟩ else 0 :
          TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) = T ⟨x, hx⟩ := dite_eq_left hx
      exact (congrArg (fun A : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ ↦ A a b)
        e).trans ((hTs ⟨x, hx⟩ a b).trans
          (congrArg (fun A : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ ↦ A b a)
            e).symm)
    · have e : (if hy : x ∈ nullPatch then T ⟨x, hy⟩ else 0 :
          TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) = 0 := dite_eq_right hx
      exact (congrArg (fun A : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ ↦ A a b)
        e).trans (congrArg (fun A : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ ↦
          A b a) e).symm
  have hφ'2 : ∀ x ∈ nullPatch, ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 φ' x := fun x hx ↦
    contMDiffAt_subtype_iff (U := nullPatchOpens) (x := ⟨x, hx⟩) |>.mp (by
      rw [show (fun y : nullPatchOpens ↦ φ' y) = φ from hφφ']
      exact hφ _)
  have hΦ' : ∀ p : nullDomain, φ' (nullChart p) = Φ p := fun p ↦ by
    rw [← hΦ p, ← hφφ']
    rfl
  have hTf : (fun x : nullPatchOpens ↦ T' x) = T := funext hTT'
  have key : IsSolutionOn covU 1 (8 * Real.pi * G) T univ φ ↔
      IsSolutionOn (pseudoLeviCivitaConnection (𝓡 2) dS₂) 1 (8 * Real.pi * G) T' nullPatch φ' := by
    have h := isSolutionOn_restrict_iff (U := nullPatchOpens) hcovU hcov (Λ := 1)
      (κ := 8 * Real.pi * G) (T := T') (φ := φ')
    rwa [hφφ', hTf] at h
  have hTp (p : nullDomain) : T' (nullChart p) = T ⟨nullChart p, nullChart_mem_nullPatch p⟩ :=
    hTT' ⟨nullChart p, nullChart_mem_nullPatch p⟩
  refine ((action_stationary_iff_of_two hcovU hφ hint hG hTc hTs Imatter hT).trans
    (and_iff_right hscal)).trans (key.trans ((isSolutionOn_nullPatch_iff hcov hT's hΦ'
      hφ'2).trans ?_))
  simp only [hTp]
  exact Iff.rfl

end

end NullPatch

end PseudoRiemannian.JT
