/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EinsteinHilbert
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Pseudosphere
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EinsteinLeviCivita
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.ActionPrinciple
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EinsteinScalar
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EinsteinScalarAction

/-!
# Four-dimensional de Sitter space

De Sitter space of radius `ℓ` is the pseudosphere `⟪x, x⟫ = ℓ²` in five-dimensional Minkowski
space `F × ℝ` (`PseudoInnerProductSpace.prodDiff`, signature `(-, +, +, +, +)`).

## i. Overview

It solves the
vacuum Einstein equation `G + Λ g = 0` with `Λ = 3 / ℓ²`: this is the case `n = 4`, `c = ℓ²` of
`PseudoRiemannian.satisfiesEinstein_pseudosphere` (`Λ = (n - 1)(n - 2) / (2c)`), for the induced
metric (the global instance `pseudosphere.metric`). The
induced metric has index `1` (`PseudoRiemannian.index_coe_pseudosphere`), so its negative is
Lorentzian in this library's convention `(+, -, …, -)`
(`PseudoRiemannian.isLorentzian_negMetric_iff`); in that convention de Sitter space is the
pseudosphere `c < 0` of `ℝ × F` (`PseudoRiemannian.isLorentzian_deSitter`).

De Sitter space is a critical point of the relative Einstein–Hilbert action
`∫ ((scal_{g + s h} - 2Λ) dvol_{g + s h} - (scal_g - 2Λ) dvol_g)`, `Λ = 3 / ℓ²`, under every
compactly supported variation `h`. The action `∫ (scal - 2Λ) dvol = (6 / ℓ²) vol` itself diverges,
since de Sitter space has infinite volume, so the first variation of the absolute action, which
asks it to be integrable, does not apply; the relative one asks nothing at infinity. With a
vacuum energy `ρ`, or a constant scalar field at a critical point `c` of its potential `V`, de
Sitter space is a critical point of the full action whenever `Λ + κ ρ = 3 / ℓ²`, respectively
`Λ + κ V(c) = 3 / ℓ²`.

## ii. Key results

* `PseudoRiemannian.satisfiesEinstein_deSitter_four`: four-dimensional de Sitter space of
  radius `ℓ` solves Einstein's equation `G + (3 / ℓ²) g = 0`, as a statement about its metric
  (`PseudoRiemannian.SatisfiesEinstein`).
* `PseudoRiemannian.hasDerivAt_densityIntegral_sub_pseudosphere`: the first variation of the
  relative Einstein–Hilbert action of a pseudosphere of `c`, in dimension `k + 1` and every
  signature, is `(k (k - 1) / (2c) - Λ) ∫ tr_g h dvol_g`.
* `PseudoRiemannian.hasDerivAt_densityIntegral_sub_deSitter_four`: four-dimensional de Sitter
  space is a critical point of the relative Einstein–Hilbert action with `Λ = 3 / ℓ²`.
* `PseudoRiemannian.not_densityIntegrable_mul_volumeDensity_deSitter_four`,
  `not_densityIntegrable_scalarCurvature_sub_mul_volumeDensity_deSitter_four`: de Sitter space
  has infinite volume, and the Einstein–Hilbert density is not integrable.
* `PseudoRiemannian.action_stationary_vacuumEnergy_deSitter_four_iff`: de Sitter space is a
  critical point of the action with vacuum energy `ρ` iff `Λ + κ ρ = 3 / ℓ²`.
* `PseudoRiemannian.isEinsteinScalarSolution_const_deSitter_four`,
  `action_stationary_scalarField_const_deSitter_four`,
  `hasDerivAt_scalarFieldAction_const_add_smul_deSitter_four`: de Sitter space with a constant
  scalar field at a critical point `c` of its potential solves the Einstein–scalar system, and the
  action is stationary in the metric and in the field, whenever `Λ + κ V(c) = 3 / ℓ²`.

## iii. Table of contents

- A. Four-dimensional de Sitter space

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Proposition 4.29 and Definition 12.1.
-/

/-!
## A. Four-dimensional de Sitter space
-/

public section

open Bundle Filter Module CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

/-- The model of a `(k + 1)`-dimensional pseudosphere has dimension `k + 1`, the degree of the
densities on it. -/
scoped instance instFactFinrankEuclideanSpaceFinSucc (k : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

section Pseudosphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  {c : ℝ} [NeZero c] {k : ℕ} [Fact (finrank ℝ V = k + 1 + 1)]

/-- The first variation of the relative Einstein–Hilbert action of a pseudosphere: on the
pseudosphere `⟪v, v⟫ = c` of a `(k + 2)`-dimensional pseudo-inner product space, of any signature
and any `c ≠ 0`, for every symmetric `C²` variation `h` vanishing off a compact set and every
family of metrics `gₛ = g + s h` with Levi-Civita connections `∇ˢ`,
`d/ds ∫ ((scal_{gₛ} - 2Λ) dvol_{gₛ} - (scal_g - 2Λ) dvol_g)` is
`(k (k - 1) / (2c) - Λ) ∫ tr_g h dvol_g` at `s = 0`: the relative first variation
(`hasDerivAt_densityIntegral_sub_scalarCurvature_sub_mul_volumeDensity_of_two` in
`IsPseudoLeviCivitaConnection`) with `G = -(k (k - 1) / (2c)) g`
(`einsteinTensor_pseudoLeviCivitaConnection_pseudosphere`). No integrability of
`(scal - 2Λ) dvol_g` is asked, so noncompact pseudospheres are covered. -/
lemma hasDerivAt_densityIntegral_sub_pseudosphere
    {cov : CovariantDerivative (𝓡 (k + 1)) (EuclideanSpace ℝ (Fin (k + 1)))
      (TangentSpace (𝓡 (k + 1)) : pseudosphere V c → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection)
    {h : Π x : pseudosphere V c,
      TangentSpace (𝓡 (k + 1)) x →L[ℝ] TangentSpace (𝓡 (k + 1)) x →L[ℝ] ℝ}
    (hh : ContMDiff (𝓡 (k + 1)) ((𝓡 (k + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ)) 2 fun y ↦ TotalSpace.mk'
        (EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ)
        (E := fun y : pseudosphere V c ↦
          TangentSpace (𝓡 (k + 1)) y →L[ℝ] TangentSpace (𝓡 (k + 1)) y →L[ℝ] ℝ) y (h y))
    {K : Set (pseudosphere V c)} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0) (Λ : ℝ)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 (k + 1)) 2 (EuclideanSpace ℝ (Fin (k + 1)))
      (TangentSpace (𝓡 (k + 1)) : pseudosphere V c → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
      ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 (k + 1)) x)).symm :
      TangentSpace (𝓡 (k + 1)) x →L[ℝ] TangentSpace (𝓡 (k + 1)) x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative (𝓡 (k + 1)) (EuclideanSpace ℝ (Fin (k + 1)))
      (TangentSpace (𝓡 (k + 1)) : pseudosphere V c → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral (𝓡 (k + 1)) (fun x ↦
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
            Manifold.volumeDensity (n := k + 1) (𝓡 (k + 1)) (gs s).pseudoInner x -
          (cov.scalarCurvature x - 2 * Λ) • Manifold.volumeDensity (n := k + 1) (𝓡 (k + 1))
            (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ)
              (E := TangentSpace (𝓡 (k + 1)) y)) x))
      ((k * (k - 1) / (2 * c) - Λ) * Manifold.densityIntegral (𝓡 (k + 1)) (fun x ↦
        metricTrace (h x) • Manifold.volumeDensity (n := k + 1) (𝓡 (k + 1)) (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
            TangentSpace (𝓡 (k + 1)) y)) x)) 0 := by
  have hG (x : pseudosphere V c) : metricInner (h x) (cov.einsteinTensor x +
      (Λ • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace (𝓡 (k + 1)) x →L[ℝ] TangentSpace (𝓡 (k + 1)) x →L[ℝ] ℝ)) =
      (Λ - k * (k - 1) / (2 * c)) * metricTrace (h x) :=
    calc metricInner (h x) (cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace (𝓡 (k + 1)) x →L[ℝ] TangentSpace (𝓡 (k + 1)) x →L[ℝ] ℝ))
        = metricInner (h x) (cov.einsteinTensor x +
            (((((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) / (2 * c)) •
              PseudoInnerProductSpace.pseudoInnerSL :
            TangentSpace (𝓡 (k + 1)) x →L[ℝ] TangentSpace (𝓡 (k + 1)) x →L[ℝ] ℝ)) +
          (Λ - (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) / (2 * c)) *
            metricTrace (h x) := by
          rw [metricInner_add_right, metricInner_add_right, metricInner_smul_right,
            metricInner_smul_right, metricInner_pseudoInnerSL]
          ring
      _ = metricInner (h x) 0 +
          (Λ - (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) / (2 * c)) *
            metricTrace (h x) := by
          rw [hcov.einsteinTensor_eq, einsteinTensor_pseudoLeviCivitaConnection_pseudosphere x]
          congr 2
          ext u v
          simp
      _ = (Λ - k * (k - 1) / (2 * c)) * metricTrace (h x) := by
          simp only [metricInner_zero_right]
          push_cast
          ring
  refine (hcov.hasDerivAt_densityIntegral_sub_scalarCurvature_sub_mul_volumeDensity_of_two
    hh hK hhK Λ gs hgs covs hcovs).congr_deriv ?_
  calc -Manifold.densityIntegral (𝓡 (k + 1)) (fun x ↦ metricInner (h x)
          (cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
            TangentSpace (𝓡 (k + 1)) x →L[ℝ] TangentSpace (𝓡 (k + 1)) x →L[ℝ] ℝ)) •
        Manifold.volumeDensity (n := k + 1) (𝓡 (k + 1)) (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 (k + 1)) y)) x)
      = -Manifold.densityIntegral (𝓡 (k + 1)) ((Λ - k * (k - 1) / (2 * c)) • fun x ↦
        metricTrace (h x) • Manifold.volumeDensity (n := k + 1) (𝓡 (k + 1)) (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 (k + 1)) y)) x) := by
        congr 2
        funext x
        rw [hG x, Pi.smul_apply, smul_smul]
    _ = _ := by
        rw [Manifold.densityIntegral_const_smul (𝓡 (k + 1)), smul_eq_mul]
        ring

end Pseudosphere

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff

/-- Four-dimensional de Sitter space is a critical point of the relative Einstein–Hilbert
action with `Λ = 3 / ℓ²`: for every symmetric `C²` variation `h` vanishing off a compact set
and every family of metrics `gₛ = g + s h` with Levi-Civita connections `∇ˢ` (they exist,
`exists_pseudoLeviCivitaConnection_family_add_smul_of_two`),
`d/ds ∫ ((scal_{gₛ} - 6 / ℓ²) dvol_{gₛ} - (scal_g - 6 / ℓ²) dvol_g) = 0` at `s = 0`. The case
`k = 3`, `c = ℓ²` of `hasDerivAt_densityIntegral_sub_pseudosphere`. -/
lemma hasDerivAt_densityIntegral_sub_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)]
    {ℓ : ℝ} [NeZero ℓ]
    {cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection)
    {h : Π x : pseudosphere (F × ℝ) (ℓ ^ 2),
      TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ}
    (hh : ContMDiff (𝓡 4) ((𝓡 4).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) 2
      fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        (E := fun y : pseudosphere (F × ℝ) (ℓ ^ (2 : ℕ)) ↦
          TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ) y (h y))
    {K : Set (pseudosphere (F × ℝ) (ℓ ^ 2))} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 4) 2 (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
      ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 4) x)).symm :
      TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral (𝓡 4) (fun x ↦
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) -
              2 * (3 / ℓ ^ 2)) • Manifold.volumeDensity (n := 3 + 1) (𝓡 4) (gs s).pseudoInner x -
          (cov.scalarCurvature x - 2 * (3 / ℓ ^ 2)) • Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
            (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
              TangentSpace (𝓡 4) y)) x))
      0 0 :=
  (hasDerivAt_densityIntegral_sub_pseudosphere (k := 3) hcov hh hK hhK (3 / ℓ ^ 2) gs hgs covs
    hcovs).congr_deriv (mul_eq_zero_of_left (by field_simp; norm_num) _)

/-- Four-dimensional de Sitter space of radius `ℓ` solves Einstein's equation with
`Λ = 3 / ℓ²` and no matter, as a statement about its metric: the pseudosphere of `ℓ²` in
five-dimensional Minkowski space, `n = 4` and `c = ℓ²` in `satisfiesEinstein_pseudosphere`. -/
lemma satisfiesEinstein_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)] {ℓ : ℝ} [NeZero ℓ]
    (κ : ℝ) : SatisfiesEinstein (𝓡 4) (pseudosphere (F × ℝ) (ℓ ^ 2)) (3 / ℓ ^ 2) κ 0 := by
  convert satisfiesEinstein_pseudosphere (V := F × ℝ) (c := ℓ ^ 2) (n := 4) κ using 1
  field_simp
  norm_num


/-- Four-dimensional de Sitter space is a critical point of the action with vacuum energy: for
`Λ + κ ρ = 3 / ℓ²` (for instance `Λ = 0`, the curvature carried by the vacuum energy alone), the
total action `S_rel + 2κ S_vac` with `S_vac(G) = -ρ ∫ (dvol_G - dvol_g)` is stationary along every
compactly supported variation (`IsPseudoLeviCivitaConnection.action_stationary_vacuumEnergy_iff`,
with `satisfiesEinstein_deSitter_four`). -/
lemma action_stationary_vacuumEnergy_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)]
    {ℓ : ℝ} [NeZero ℓ]
    {cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection) {Λ κ ρ : ℝ}
    (hΛ : Λ + κ * ρ = 3 / ℓ ^ 2)
    {h : Π x : pseudosphere (F × ℝ) (ℓ ^ 2),
      TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ}
    (hh : ContMDiff (𝓡 4) ((𝓡 4).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) 2
      fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        (E := fun y : pseudosphere (F × ℝ) (ℓ ^ (2 : ℕ)) ↦
          TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ) y (h y))
    (hsymm : ∀ x a b, h x a b = h x b a)
    {K : Set (pseudosphere (F × ℝ) (ℓ ^ 2))} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 4) 2 (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
      ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 4) x)).symm :
      TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral (𝓡 4) (fun x ↦
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
            Manifold.volumeDensity (n := 3 + 1) (𝓡 4) (gs s).pseudoInner x -
          (cov.scalarCurvature x - 2 * Λ) • Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
            (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
              TangentSpace (𝓡 4) y)) x) +
        2 * κ * Manifold.densityIntegral (𝓡 4) (fun x ↦
          -ρ • Manifold.volumeDensity (n := 3 + 1) (𝓡 4) (gs s).pseudoInner x -
            -ρ • Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
              (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
                TangentSpace (𝓡 4) y)) x))
      0 0 :=
  (hcov.action_stationary_vacuumEnergy_iff Λ κ ρ).2
    (by rw [hΛ]; exact satisfiesEinstein_deSitter_four F 1) h K hh hsymm hK hhK gs covs hgs hcovs

/-- De Sitter space with a constant scalar field solves the Einstein–scalar system: `φ ≡ c`
at a critical point of the potential (`V` has derivative `0` at `c`), with
`Λ + κ V(c) = 3 / ℓ²`; the potential energy `V(c)` acts as a cosmological constant
(`isEinsteinScalarSolution_const`). -/
lemma isEinsteinScalarSolution_const_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)]
    {ℓ : ℝ} [NeZero ℓ] {Λ κ c : ℝ} {V : ℝ → ℝ} (hc : HasDerivAt V 0 c)
    (hΛ : Λ + κ * V c = 3 / ℓ ^ 2) :
    IsEinsteinScalarSolution (𝓡 4) (pseudosphere (F × ℝ) (ℓ ^ 2)) Λ κ (fun _ ↦ c) V :=
  isEinsteinScalarSolution_const (by rw [hΛ]; exact satisfiesEinstein_deSitter_four F 1) hc

/-- De Sitter space with a constant scalar field is a critical point of the Einstein–scalar
action: for `φ ≡ c` and any potential with `Λ + κ V(c) = 3 / ℓ²`, the total action
`S_rel + 2κ S_φ` is stationary along every compactly supported variation of the metric
(`IsPseudoLeviCivitaConnection.action_stationary_scalarField_iff` with
`isEinsteinScalarSolution_const_deSitter_four`; criticality of `c` is not needed for the metric
variation). -/
lemma action_stationary_scalarField_const_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)]
    {ℓ : ℝ} [NeZero ℓ]
    {cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection) {Λ κ c : ℝ}
    {V : ℝ → ℝ} (hΛ : Λ + κ * V c = 3 / ℓ ^ 2)
    {h : Π x : pseudosphere (F × ℝ) (ℓ ^ 2),
      TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ}
    (hh : ContMDiff (𝓡 4) ((𝓡 4).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) 2
      fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        (E := fun y : pseudosphere (F × ℝ) (ℓ ^ (2 : ℕ)) ↦
          TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ) y (h y))
    (hsymm : ∀ x a b, h x a b = h x b a)
    {K : Set (pseudosphere (F × ℝ) (ℓ ^ 2))} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 4) 2 (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
      ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 4) x)).symm :
      TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral (𝓡 4) (fun x ↦
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
            Manifold.volumeDensity (n := 3 + 1) (𝓡 4) (gs s).pseudoInner x -
          (cov.scalarCurvature x - 2 * Λ) • Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
            (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
              TangentSpace (𝓡 4) y)) x) +
        2 * κ * -Manifold.densityIntegral (𝓡 4) (fun x ↦
          (2⁻¹ * mvfderiv (𝓡 4) (fun _ ↦ c) x (((gs s).pseudoInner x).inverse
              (mvfderiv (𝓡 4) (fun _ ↦ c) x)) + V c) •
              Manifold.volumeDensity (n := 3 + 1) (𝓡 4) (gs s).pseudoInner x -
            (2⁻¹ * pseudoInner ℝ (gradient (𝓡 4) (fun _ ↦ c) x) (gradient (𝓡 4) (fun _ ↦ c) x) +
              V c) •
              Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
                (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 4) y))
                  x))
      0 0 :=
  (hcov.action_stationary_scalarField_iff Λ κ contMDiff_const continuous_const).2
    ((satisfiesEinstein_scalarFieldStress_const_iff c V).2
      (by rw [hΛ]; exact satisfiesEinstein_deSitter_four F 1)) h K hh hsymm hK hhK gs covs hgs hcovs

/-- De Sitter space with a constant scalar field at a critical point is a critical point of the
action in the field: for `φ ≡ c`, a `C¹` potential critical at `c` (`V` has derivative `0` there),
and every `C¹` test field `ψ` vanishing off a compact set, `d/ds S_φ[g; c + s ψ] = 0` at `s = 0`
(`IsPseudoLeviCivitaConnection.forall_hasDerivAt_scalarFieldAction_add_smul_iff`, `□c = 0`). With
`action_stationary_scalarField_const_deSitter_four` it is stationary in the metric and the field
(`IsPseudoLeviCivitaConnection.action_stationary_einsteinScalar_iff`). -/
lemma hasDerivAt_scalarFieldAction_const_add_smul_deSitter_four
    [Fact (finrank ℝ (F × ℝ) = 4 + 1)] {ℓ : ℝ} [NeZero ℓ]
    {cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) {c : ℝ} {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hc : HasDerivAt V 0 c) {ψ : pseudosphere (F × ℝ) (ℓ ^ 2) → ℝ}
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ) 1 ψ) {K : Set (pseudosphere (F × ℝ) (ℓ ^ 2))}
    (hK : IsCompact K) (hψK : ∀ x ∉ K, ψ x = 0) :
    HasDerivAt (fun s : ℝ ↦ -Manifold.densityIntegral (𝓡 4) (fun x ↦
        (2⁻¹ * pseudoInner ℝ (gradient (𝓡 4) ((fun _ : pseudosphere (F × ℝ) (ℓ ^ 2) ↦ c) + s • ψ) x)
            (gradient (𝓡 4) ((fun _ : pseudosphere (F × ℝ) (ℓ ^ 2) ↦ c) + s • ψ) x) +
              V (((fun _ ↦ c) + s • ψ : pseudosphere (F × ℝ) (ℓ ^ 2) → ℝ) x)) •
            Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
              (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
                TangentSpace (𝓡 4) y)) x -
          (2⁻¹ * pseudoInner ℝ (gradient (𝓡 4) (fun _ ↦ c) x) (gradient (𝓡 4) (fun _ ↦ c) x) +
            V c) •
            Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
              (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
                TangentSpace (𝓡 4) y)) x))
      0 0 :=
  (hcov.forall_hasDerivAt_scalarFieldAction_add_smul_iff (k := 3) le_rfl (by norm_num)
    contMDiff_const hV).2 (fun x ↦ by rw [gradient_const, divergence_zero, Pi.zero_apply, hc.deriv])
        ψ K hψ hK hψK

/-- A point of four-dimensional de Sitter space with vanishing time coordinate:
`(ℓ u / ‖u‖, 0)` for any `u ≠ 0` in the four-dimensional space `F`. -/
lemma exists_mem_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)] (ℓ : ℝ) :
    ∃ u : F, ((u, 0) : F × ℝ) ∈ pseudosphere (F × ℝ) (ℓ ^ 2) := by
  have : FiniteDimensional ℝ (F × ℝ) := .of_fact_finrank_eq_succ 4
  have : FiniteDimensional ℝ F :=
    Module.Finite.of_surjective (LinearMap.fst ℝ F ℝ) Prod.fst_surjective
  have hF := (Module.finrank_prod (R := ℝ) (M := F) (M' := ℝ)).symm.trans
    (Fact.out : finrank ℝ (F × ℝ) = 4 + 1)
  rw [Module.finrank_self] at hF
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ (Nat.add_right_cancel hF)
  obtain ⟨u, hu⟩ := exists_ne (0 : F)
  refine ⟨(ℓ / ‖u‖) • u, ?_⟩
  rw [mem_pseudosphere, prodDiff_pseudoInner]
  dsimp only
  rw [_root_.real_inner_smul_left, _root_.real_inner_smul_right, real_inner_self_eq_norm_sq,
    _root_.inner_zero_left, sub_zero]
  field_simp [norm_ne_zero_iff.2 hu]

/-- Four-dimensional de Sitter space is not empty (`exists_mem_deSitter_four`). -/
lemma nonempty_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)] (ℓ : ℝ) :
    Nonempty (pseudosphere (F × ℝ) (ℓ ^ 2)) :=
  ⟨⟨_, (exists_mem_deSitter_four F ℓ).choose_spec⟩⟩

/-- Four-dimensional de Sitter space of radius `ℓ` is a critical point of `S_rel + 2κ S_vac`,
`S_vac(G) = -ρ ∫ (dvol_G - dvol_g)`, under every compactly supported variation exactly when
`Λ + κ ρ = 3 / ℓ²` (`IsPseudoLeviCivitaConnection.action_stationary_vacuumEnergy_iff_eq` with
`satisfiesEinstein_deSitter_four`; sufficiency is `action_stationary_vacuumEnergy_deSitter_four`).
-/
lemma action_stationary_vacuumEnergy_deSitter_four_iff [Fact (finrank ℝ (F × ℝ) = 4 + 1)]
    {ℓ : ℝ} [NeZero ℓ]
    {cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection) (Λ κ ρ : ℝ) :
    (∀ (h : Π x : pseudosphere (F × ℝ) (ℓ ^ 2),
        TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ)
      (K : Set (pseudosphere (F × ℝ) (ℓ ^ 2))),
      ContMDiff (𝓡 4) ((𝓡 4).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) 2
        (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
          (E := fun y : pseudosphere (F × ℝ) (ℓ ^ (2 : ℕ)) ↦
            TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ) y (h y)) →
      (∀ x a b, h x a b = h x b a) → IsCompact K → (∀ x ∉ K, h x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric (𝓡 4) 2 (EuclideanSpace ℝ (Fin 4))
          (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
        (covs : ℝ → CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
          (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace (𝓡 4) x)).symm :
          TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ) + s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ Manifold.densityIntegral (𝓡 4) (fun x ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
                Manifold.volumeDensity (n := 3 + 1) (𝓡 4) (gs s).pseudoInner x -
              (cov.scalarCurvature x - 2 * Λ) • Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
                (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ)
                  (E := TangentSpace (𝓡 4) y)) x) +
            2 * κ * Manifold.densityIntegral (𝓡 4) (fun x ↦
              -ρ • Manifold.volumeDensity (n := 3 + 1) (𝓡 4) (gs s).pseudoInner x -
                -ρ • Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
                  (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ)
                    (E := TangentSpace (𝓡 4) y)) x))
          0 0) ↔
      Λ + κ * ρ = 3 / ℓ ^ 2 := by
  obtain ⟨x⟩ := nonempty_deSitter_four F ℓ
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 4))
  exact hcov.action_stationary_vacuumEnergy_iff_eq (satisfiesEinstein_deSitter_four F 1) (x := x)
    (v := v) hv Λ κ ρ

section PseudosphereVolume

open _root_.pseudosphere ContinuousLinearMap Set MeasureTheory
open scoped Pointwise

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  {c : ℝ} [NeZero c] {n : ℕ} [Fact (finrank ℝ V = n + 1)]

/-- The model basis of `EuclideanSpace ℝ (Fin n)` on which densities are read. -/
local notation "𝐛" => finBasisOfFinrankEq ℝ (EuclideanSpace ℝ (Fin n))
  (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n)

/-- The derivative of the inverse graph chart of a pseudosphere at a point `w` of the chart
target: `u ↦ eₓ u - (⟪eₓ w, eₓ u⟫ / (c s)) x`, `s = √(1 - ⟪eₓ w, eₓ w⟫ / c)`. -/
lemma _root_.pseudosphere.hasFDerivAt_graphChartInvFun_of_pos (x : pseudosphere V c)
    {w : EuclideanSpace ℝ (Fin n)}
    (hw : 0 < 1 - pseudoInner ℝ (tangentEmbedding n x w) (tangentEmbedding n x w) / c) :
    HasFDerivAt (graphChartInvFun n x) (tangentEmbedding n x -
      ((c * √(1 - pseudoInner ℝ (tangentEmbedding n x w) (tangentEmbedding n x w) / c))⁻¹ •
        (pseudoInnerSL (𝕜 := ℝ) (tangentEmbedding n x w)).comp (tangentEmbedding n x)).smulRight
          (x : V)) w := by
  have hq := (PseudoInnerProductSpace.hasFDerivAt_inner_self (tangentEmbedding n x w)).comp w
    (tangentEmbedding n x).hasFDerivAt
  have hr := ((hasFDerivAt_const (1 : ℝ) w).sub (hq.mul_const c⁻¹)).sqrt
    (by simpa only [Pi.sub_apply, Function.comp_apply, div_eq_mul_inv] using hw.ne')
  have hg := (tangentEmbedding n x).hasFDerivAt.add (hr.smul_const (x : V))
  unfold graphChartInvFun
  simp only [div_eq_mul_inv] at hw ⊢
  refine hg.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  simp only [Function.comp_apply, add_apply, sub_apply, smulRight_apply, smul_apply, comp_apply,
    zero_apply, pseudoInnerSL_apply, nsmul_eq_mul, smul_eq_mul, Pi.sub_apply, Nat.cast_ofNat]
  rw [sub_eq_add_neg (tangentEmbedding n x u), ← neg_smul]
  congr 2
  have hs : √(1 - pseudoInner ℝ (tangentEmbedding n x w) (tangentEmbedding n x w) * c⁻¹) ≠ 0 :=
    (Real.sqrt_pos.2 hw).ne'
  field_simp
  ring

/-- A point of the chart target of a pseudosphere has positive radicand. -/
lemma _root_.pseudosphere.pos_of_mem_extChartAt_target (x : pseudosphere V c)
    {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ (extChartAt (𝓡 n) x).target) :
    0 < 1 - pseudoInner ℝ (tangentEmbedding n x w) (tangentEmbedding n x w) / c := by
  simp only [mfld_simps] at hw
  exact hw

/-- The inclusion read in the graph chart: at the point of chart coordinate `w`, the
differential of the inclusion after `tangentCoordChange` from the chart at `x` is the derivative
of the inverse graph chart. -/
lemma _root_.pseudosphere.mvfderiv_coe_tangentCoordChange (x : pseudosphere V c)
    {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ (extChartAt (𝓡 n) x).target) (u : EuclideanSpace ℝ (Fin n)) :
    mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) ((extChartAt (𝓡 n) x).symm w)
        (tangentCoordChange (𝓡 n) x ((extChartAt (𝓡 n) x).symm w)
          ((extChartAt (𝓡 n) x).symm w) u) =
      fderiv ℝ (graphChartInvFun n x) w u := by
  have h := (tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, V))
    ((extChartAt (𝓡 n) x).symm w : V))).symm.trans
      (Manifold.tangentCoordChange_mfderiv_apply (𝓡 n) 𝓘(ℝ, V)
        ((extChartAt (𝓡 n) x).map_target hw)
        ((contMDiff_coe_pseudosphere (m := 1) _).mdifferentiableAt one_ne_zero)
        (y := ((extChartAt (𝓡 n) x).symm w : V)) (by simp) u)
  rw [(extChartAt (𝓡 n) x).right_inv hw] at h
  refine h.trans ?_
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  refine congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] V ↦ L u)
    (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds hw] with z hz
  simp only [mfld_simps] at hz ⊢
  exact coe_graphChart_symm_apply n x hz

/-- The induced metric in the graph chart: on the tangent coordinate changes from the chart at
`x`, the metric of the pseudosphere at the point of chart coordinate `w` is
`⟪eₓ u, eₓ v⟫ + ⟪eₓ w, eₓ u⟫ ⟪eₓ w, eₓ v⟫ / (c - ⟪eₓ w, eₓ w⟫)`. -/
lemma _root_.pseudosphere.pseudoInnerSL_tangentCoordChange (x : pseudosphere V c)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ (extChartAt (𝓡 n) x).target)
    (u v : EuclideanSpace ℝ (Fin n)) :
    pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 n) ((extChartAt (𝓡 n) x).symm w))
      (tangentCoordChange (𝓡 n) x ((extChartAt (𝓡 n) x).symm w) ((extChartAt (𝓡 n) x).symm w) u)
      (tangentCoordChange (𝓡 n) x ((extChartAt (𝓡 n) x).symm w)
        ((extChartAt (𝓡 n) x).symm w) v) =
      pseudoInner ℝ (tangentEmbedding n x u) (tangentEmbedding n x v) +
        pseudoInner ℝ (tangentEmbedding n x w) (tangentEmbedding n x u) *
          pseudoInner ℝ (tangentEmbedding n x w) (tangentEmbedding n x v) /
            (c - pseudoInner ℝ (tangentEmbedding n x w) (tangentEmbedding n x w)) := by
  have hr := pos_of_mem_extChartAt_target x hw
  refine (PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ)
    (E := TangentSpace (𝓡 n) ((extChartAt (𝓡 n) x).symm w)) _ _).trans
      (((isQuadricImmersion_coe_pseudosphere.of_le (m := ∞) le_top).inner_metric
        ((extChartAt (𝓡 n) x).symm w) _ _).trans ?_)
  rw [mvfderiv_coe_tangentCoordChange x hw, mvfderiv_coe_tangentCoordChange x hw,
    (hasFDerivAt_graphChartInvFun_of_pos x hr).fderiv]
  simp only [sub_apply, smulRight_apply, smul_apply, comp_apply, pseudoInnerSL_apply, smul_eq_mul,
    pseudoInner_sub_left, pseudoInner_sub_right,
    real_pseudoInner_smul_left, pseudoInner_smul_right,
    inner_coe_pseudosphere]
  rw [real_pseudoInner_comm (x : V) (tangentEmbedding n x u), inner_tangentEmbedding,
    inner_tangentEmbedding]
  have hc : c ≠ 0 := NeZero.ne c
  have hs0 := Real.sqrt_pos.2 hr
  have hs := Real.sq_sqrt hr.le
  generalize √(1 - pseudoInner ℝ (tangentEmbedding n x w) (tangentEmbedding n x w) / c) =
    s at hs hs0 ⊢
  generalize pseudoInner ℝ (tangentEmbedding n x w) (tangentEmbedding n x w) = q at hs ⊢
  have hcq : c - q = c * s ^ 2 := by
    rw [hs]
    field_simp
  rw [hcq]
  field_simp
  ring

/-- The volume density of a pseudosphere in its graph chart at `x`: at chart coordinate `w`
it is `√|det A| √((1 - ⟪eₓ w, eₓ w⟫ / c)⁻¹)`, `A` the Gram matrix of `⟪eₓ ·, eₓ ·⟫` on the model
basis (`pseudoInnerSL_tangentCoordChange` and the matrix determinant lemma). -/
lemma _root_.pseudosphere.chartDensity_volumeDensity
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = n)] (x : pseudosphere V c)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ (extChartAt (𝓡 n) x).target) :
    Manifold.chartDensity (𝓡 n) (Manifold.volumeDensity (n := n) (𝓡 n)
        fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 n) y)) x w =
      √|(Matrix.of fun i j ↦ pseudoInner ℝ
        (tangentEmbedding n x (𝐛 i))
        (tangentEmbedding n x (𝐛 j))).det| *
        √(1 - pseudoInner ℝ (tangentEmbedding n x w) (tangentEmbedding n x w) / c)⁻¹ := by
  set b := 𝐛 with hb
  set q := pseudoInner ℝ (tangentEmbedding n x w) (tangentEmbedding n x w) with hq
  set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    pseudoInner ℝ (tangentEmbedding n x (b i)) (tangentEmbedding n x (b j)) with hA
  set ℓ : Fin n → ℝ := fun i ↦ pseudoInner ℝ (tangentEmbedding n x w) (tangentEmbedding n x (b i))
    with hℓ
  set r : Fin n → ℝ := fun j ↦ b.repr w j with hr
  have hsum (z : V) : pseudoInner ℝ z (tangentEmbedding n x w) =
      ∑ j, r j * pseudoInner ℝ z (tangentEmbedding n x (b j)) := by
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum, ← pseudoInnerSL_apply (𝕜 := ℝ), map_sum]
    simp only [map_smul, pseudoInnerSL_apply, smul_eq_mul, hr]
  have hAr : Matrix.mulVec A r = ℓ := funext fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, hA, Matrix.of_apply, hℓ]
    rw [real_pseudoInner_comm, hsum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hℓr : dotProduct ℓ r = q := by
    simp only [dotProduct, hℓ, hq]
    rw [hsum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hpos := pos_of_mem_extChartAt_target x hw
  have hc : c ≠ 0 := NeZero.ne c
  have hcq : c - q ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [← hq, ← h0, div_self hc, sub_self] at hpos
    exact lt_irrefl 0 hpos
  have hM : (Matrix.of fun i j ↦ pseudoInnerSL (𝕜 := ℝ)
      (E := TangentSpace (𝓡 n) ((extChartAt (𝓡 n) x).symm w))
      (tangentCoordChange (𝓡 n) x ((extChartAt (𝓡 n) x).symm w) ((extChartAt (𝓡 n) x).symm w)
        (b i))
      (tangentCoordChange (𝓡 n) x ((extChartAt (𝓡 n) x).symm w) ((extChartAt (𝓡 n) x).symm w)
        (b j))) =
      A * (1 + Matrix.replicateCol Unit ((c - q)⁻¹ • r) * Matrix.replicateRow Unit ℓ) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.replicateCol_mulVec,
      Matrix.mulVec_smul, hAr]
    ext i j
    rw [Matrix.of_apply, pseudoInnerSL_tangentCoordChange x hw, Matrix.add_apply,
      Matrix.mul_apply]
    simp only [Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.univ_unique,
      Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, hA, hℓ, hq, Matrix.of_apply]
    ring
  have hdet : 1 + dotProduct ℓ ((c - q)⁻¹ • r) = (1 - q / c)⁻¹ := by
    rw [dotProduct_smul, hℓr, smul_eq_mul]
    field_simp
    ring
  have hX : 0 < (1 - q / c)⁻¹ := inv_pos.2 hpos
  calc Manifold.chartDensity (𝓡 n) (Manifold.volumeDensity (n := n) (𝓡 n)
          fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 n) y)) x w =
        √|(A * (1 + Matrix.replicateCol Unit ((c - q)⁻¹ • r) *
          Matrix.replicateRow Unit ℓ)).det| := by
        rw [← hM]
        exact Manifold.volumeDensity_apply _ _ _ _
    _ = _ := by
        rw [Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow, hdet, abs_mul,
          abs_of_pos hX, Real.sqrt_mul (abs_nonneg _)]

/-- The Gram matrix of the graph chart's linear part is nondegenerate: it is the metric of the
pseudosphere at `x` on the model basis (`mvfderiv_coe_pseudosphere`). -/
lemma _root_.pseudosphere.det_gram_tangentEmbedding_ne_zero
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = n)]
    (x : pseudosphere V c) :
    (Matrix.of fun i j ↦ pseudoInner ℝ
      (tangentEmbedding n x (𝐛 i))
      (tangentEmbedding n x (𝐛 j))).det ≠
      0 := by
  have h := (Manifold.volumeDensity_ne_zero_iff (𝓡 n)
    (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 n) y)) x
    (𝐛)).2
    ⟨(𝐛).linearIndependent,
      fun v hv ↦ PseudoInnerProductSpace.pseudoInner_nondegenerate v hv⟩
  have hM : (Matrix.of fun i j ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 n) x)
      (𝐛 i)
      (𝐛 j)) =
      Matrix.of fun i j ↦ pseudoInner ℝ
        (tangentEmbedding n x (𝐛 i))
        (tangentEmbedding n x (𝐛 j)) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, ← mvfderiv_coe_pseudosphere x]
    exact (PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) (E :=
      TangentSpace (𝓡 n) x) _ _).trans
      ((isQuadricImmersion_coe_pseudosphere.of_le (m := ∞) le_top).inner_metric x _ _)
  have h2 : √|(Matrix.of fun i j ↦ pseudoInner ℝ (tangentEmbedding n x (𝐛 i))
      (tangentEmbedding n x (𝐛 j))).det| ≠ 0 := by
    rw [← hM]
    exact ne_of_eq_of_ne (Manifold.volumeDensity_apply (n := n) (𝓡 n)
      (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 n) y)) x _).symm h
  exact abs_pos.1 (Real.sqrt_ne_zero'.1 h2)

/-- The metric of a pseudosphere at `x` is the ambient pairing of the tangent vectors carried into
`V` by the linear part `eₓ` of the inverse graph chart. -/
lemma _root_.pseudosphere.inner_eq_inner_tangentEmbedding (x : pseudosphere V c)
    (v w : TangentSpace (𝓡 n) x) :
    pseudoInner ℝ v w = pseudoInner ℝ (tangentEmbedding n x v) (tangentEmbedding n x w) := by
  rw [← mvfderiv_coe_pseudosphere x]
  exact (isQuadricImmersion_coe_pseudosphere.of_le (m := ∞) le_top).inner_metric x v w

/-- A pseudosphere has infinite volume in dimension at least two as soon as one tangent vector
`v` has `⟪v, v⟫ / c < 0` (a timelike vector of de Sitter space; every nonzero vector of a sheet
of hyperbolic space): no nonzero constant multiple of its volume density is integrable. In the
graph chart at the foot of `v` the density is `K √((1 - ⟪eₓ w, eₓ w⟫ / c)⁻¹)`, `K > 0`
(`pseudosphere.chartDensity_volumeDensity`), on the open cone `C = {⟪eₓ w, eₓ w⟫ / c < 0}`;
`w ↦ 2 w` preserves `C` and at most halves the density, so `∫_C ≤ 2 ∫_C / 2 ^ n`, impossible for
the positive finite integral an integrable density would have there
(`Manifold.integrableOn_chartDensity_target`). -/
lemma not_densityIntegrable_mul_volumeDensity_pseudosphere
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = n)] (hn : 2 ≤ n) {x : pseudosphere V c}
    {v : TangentSpace (𝓡 n) x} (hv : pseudoInner ℝ v v / c < 0) {a : ℝ} (ha : a ≠ 0) :
    ¬ Manifold.DensityIntegrable (𝓡 n) (fun (y : pseudosphere V c) ↦
      a • Manifold.volumeDensity (n := n) (𝓡 n)
        (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 n) y)) y) := by
  intro hd
  obtain ⟨q, hq⟩ : ∃ q : EuclideanSpace ℝ (Fin n) → ℝ,
      q = fun w ↦ pseudoInner ℝ (tangentEmbedding n x w) (tangentEmbedding n x w) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, f = Manifold.chartDensity (𝓡 n)
      (Manifold.volumeDensity (n := n) (𝓡 n)
        fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 n) y)) x := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = √|(Matrix.of fun i j ↦ pseudoInner ℝ (tangentEmbedding n x (𝐛 i))
      (tangentEmbedding n x (𝐛 j))).det| := ⟨_, rfl⟩
  set C : Set (EuclideanSpace ℝ (Fin n)) := {w | q w / c < 0} with hC
  set μ := (𝐛).addHaar with hμ
  have hT := Manifold.integrableOn_chartDensity_target (𝓡 n) μ
    hd.choose_spec.1 hd.choose_spec.2.1 hd.choose_spec.2.2 x
  have hfT : IntegrableOn f (extChartAt (𝓡 n) x).target μ := by
    rw [hf]
    exact IntegrableOn.congr_fun (Integrable.const_mul hT a⁻¹)
      (fun w _ ↦ inv_mul_cancel_left₀ ha _) (isOpen_extChartAt_target x).measurableSet
  have hCt : C ⊆ (extChartAt (𝓡 n) x).target := fun w hw ↦ by
    simp only [hC, hq, Set.mem_ofPred_eq] at hw
    simp only [mfld_simps]
    exact sub_pos.2 (hw.trans one_pos)
  have hqc : Continuous q := by
    rw [hq]
    exact (PseudoInnerProductSpace.contDiff_inner_self (m := 0)).continuous.comp
      (tangentEmbedding n x).continuous
  have hCo : IsOpen C := isOpen_lt (hqc.div_const c) continuous_const
  have hfC : IntegrableOn f C μ := hfT.mono_set hCt
  have hK0 : 0 < K := hK ▸ Real.sqrt_pos.2 (abs_pos.2 (det_gram_tangentEmbedding_ne_zero x))
  have hfeq (w : EuclideanSpace ℝ (Fin n)) (hw : w ∈ C) : f w = K * √(1 - q w / c)⁻¹ := by
    rw [hf, hq, hK]
    exact chartDensity_volumeDensity x (hCt hw)
  have hf0 (w : EuclideanSpace ℝ (Fin n)) : 0 ≤ f w := by
    rw [hf]
    exact Manifold.volumeDensity_nonneg _ _ _ _
  have hqs (t : ℝ) (w : EuclideanSpace ℝ (Fin n)) : q (t • w) = t ^ 2 * q w := by
    simp only [hq, map_smul, real_pseudoInner_smul_left,
      pseudoInner_smul_right]
    ring
  have h2C (w : EuclideanSpace ℝ (Fin n)) : (2 : ℝ) • w ∈ C ↔ w ∈ C := by
    simp only [hC, Set.mem_ofPred_eq, hqs, mul_div_assoc]
    constructor <;> intro h <;> nlinarith
  have hsC : (2 : ℝ) • C = C := Set.ext fun w ↦ by
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ two_ne_zero, ← h2C, smul_inv_smul₀ two_ne_zero]
  have hv0 : q v / c < 0 := by
    rw [hq]
    exact (congrArg (· / c) (inner_eq_inner_tangentEmbedding x v v)).symm.trans_lt hv
  have hJ : 0 < ∫ w in C, f w ∂μ := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hf0) hfC).2
      ((hCo.measure_pos μ ⟨v, hv0⟩).trans_le (measure_mono fun w hw ↦ ⟨?_, hw⟩))
    rw [Function.mem_support, hfeq w hw]
    exact (mul_pos hK0 (Real.sqrt_pos.2 (inv_pos.2 (sub_pos.2 (hw.trans one_pos))))).ne'
  have h2int : IntegrableOn (fun w ↦ f ((2 : ℝ) • w)) C μ := by
    rw [← integrable_indicator_iff hCo.measurableSet]
    refine (((integrable_indicator_iff hCo.measurableSet).2 hfC).comp_smul two_ne_zero).congr
      (ae_of_all _ fun w ↦ ?_)
    beta_reduce
    by_cases hw : w ∈ C
    · rw [Set.indicator_of_mem ((h2C w).2 hw), Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem (mt (h2C w).1 hw), Set.indicator_of_notMem hw]
  have hAB (t : ℝ) (ht : t < 0) : (1 - t)⁻¹ ≤ 4 * (1 - 4 * t)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hs4 : √(4 : ℝ) = 2 := (Real.sqrt_eq_iff_mul_self_eq_of_pos two_pos).2 (by norm_num)
  have hsq (t : ℝ) (ht : t < 0) : √(1 - t)⁻¹ / 2 ≤ √(1 - 4 * t)⁻¹ := by
    rw [div_le_iff₀ two_pos, ← hs4, ← Real.sqrt_mul (inv_nonneg.2 (by linarith))]
    exact Real.sqrt_le_sqrt ((hAB t ht).trans_eq (mul_comm _ _))
  have h22 (r : ℝ) : (2 : ℝ) ^ 2 * r / c = 4 * (r / c) := by ring
  have hmono : ∫ w in C, f w / 2 ∂μ ≤ ∫ w in C, f ((2 : ℝ) • w) ∂μ :=
    setIntegral_mono_on (hfC.div_const 2) h2int hCo.measurableSet fun w hw ↦ by
      rw [hfeq w hw, hfeq _ ((h2C w).2 hw), hqs, h22, mul_div_assoc K]
      exact mul_le_mul_of_nonneg_left (hsq _ hw) hK0.le
  rw [Measure.setIntegral_comp_smul_of_pos μ f C two_pos, hsC, finrank_euclideanSpace_fin,
    integral_div, smul_eq_mul] at hmono
  have hpow : (4 : ℝ) ≤ 2 ^ n := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
  have hle : (2 ^ n : ℝ)⁻¹ * ∫ w in C, f w ∂μ ≤ 4⁻¹ * ∫ w in C, f w ∂μ :=
    mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hpow) hJ.le
  linarith

end PseudosphereVolume

/-- Four-dimensional de Sitter space has infinite volume: no nonzero constant multiple of
its volume density is integrable (`not_densityIntegrable_mul_volumeDensity_pseudosphere` at a point
`(u, 0)`, whose tangent hyperplane holds the timelike vector `(0, 1)`). -/
lemma not_densityIntegrable_mul_volumeDensity_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)]
    {ℓ : ℝ} [NeZero ℓ] {a : ℝ} (ha : a ≠ 0) :
    ¬ Manifold.DensityIntegrable (𝓡 4) (fun (y : pseudosphere (F × ℝ) (ℓ ^ 2)) ↦
      a • Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
        (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 4) y)) y) := by
  obtain ⟨u, hu⟩ := exists_mem_deSitter_four F ℓ
  have hperp : ((0 : F), (1 : ℝ)) ∈
      (pseudoInnerSL (𝕜 := ℝ) (((⟨(u, 0), hu⟩ : pseudosphere (F × ℝ) (ℓ ^ 2))) : F × ℝ)).ker := by
    rw [PseudoInnerProductSpace.mem_ker_pseudoInnerSL, prodDiff_pseudoInner]
    simp
  have hℓ : ℓ ≠ 0 := NeZero.ne ℓ
  refine not_densityIntegrable_mul_volumeDensity_pseudosphere (n := 4) (by norm_num)
    (x := ⟨(u, 0), hu⟩) (v := _root_.pseudosphere.tangentEquiv 4 ⟨(u, 0), hu⟩ ⟨_, hperp⟩) ?_ ha
  refine (congrArg (· / ℓ ^ 2) (_root_.pseudosphere.inner_eq_inner_tangentEmbedding (n := 4)
    ⟨(u, 0), hu⟩
    (_root_.pseudosphere.tangentEquiv 4 ⟨(u, 0), hu⟩ ⟨_, hperp⟩)
    (_root_.pseudosphere.tangentEquiv 4 ⟨(u, 0), hu⟩ ⟨_, hperp⟩))).trans_lt ?_
  rw [_root_.pseudosphere.tangentEmbedding_apply, ContinuousLinearEquiv.symm_apply_apply,
    prodDiff_pseudoInner]
  simp only [_root_.inner_zero_left, zero_sub]
  exact div_neg_of_neg_of_pos (by simp) (by positivity)

/-- The Einstein–Hilbert action of four-dimensional de Sitter space is not an integral: with
`Λ = 3 / ℓ²` the density `(scal - 2Λ) dvol` is `(6 / ℓ²) dvol` (`scal = 12 / ℓ²`,
`scalarCurvature_pseudoLeviCivitaConnection_pseudosphere`), and de Sitter space has infinite volume
(`not_densityIntegrable_mul_volumeDensity_deSitter_four`). So the first variation of the absolute
action does not apply; the relative one does (`hasDerivAt_densityIntegral_sub_deSitter_four`). -/
lemma not_densityIntegrable_scalarCurvature_sub_mul_volumeDensity_deSitter_four
    [Fact (finrank ℝ (F × ℝ) = 4 + 1)] {ℓ : ℝ} [NeZero ℓ]
    {cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection) :
    ¬ Manifold.DensityIntegrable (𝓡 4) (fun x ↦ (cov.scalarCurvature x - 2 * (3 / ℓ ^ 2)) •
      Manifold.volumeDensity (n := 3 + 1) (𝓡 4)
        (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 4) y)) x) := by
  have hℓ : ℓ ≠ 0 := NeZero.ne ℓ
  have hs (x : pseudosphere (F × ℝ) (ℓ ^ 2)) :
      cov.scalarCurvature x - 2 * (3 / ℓ ^ 2) = 6 / ℓ ^ 2 := by
    rw [scalarCurvature_congr (hcov.curvatureTensor_eq
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)),
      scalarCurvature_pseudoLeviCivitaConnection_pseudosphere x]
    field_simp
    norm_num
  simp only [hs]
  exact not_densityIntegrable_mul_volumeDensity_deSitter_four F (by positivity)

end PseudoRiemannian
