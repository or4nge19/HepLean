/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EinsteinHilbert
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WeightedEinsteinHilbert
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.FundamentalLemma
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EinsteinLeviCivita

/-!
# The action principle of general relativity with matter

Let `g` be a `C²` pseudo-Riemannian metric of any signature on a boundaryless `C³` manifold `M` of
dimension `k + 1`, `Λ` a cosmological constant and `κ` a coupling (`κ = 8πG` in physical units).

## i. Overview

A matter action enters as any function `S_m` of the metric whose first variation is
`d/ds S_m(g + s h) = ½ ∫ ⟨h, T⟩_g dvol_g` at `s = 0`, for every symmetric `C²` field `h` vanishing
off a compact set: this hypothesis makes `T` the Hilbert stress tensor of `S_m`. With
`S_rel(gₛ) = ∫ ((scal_{gₛ} - 2Λ) dvol_{gₛ} - (scal_g - 2Λ) dvol_g)` the relative
Einstein–Hilbert integral along `gₛ = g + s h`, we prove that `S_rel + 2κ S_m` is stationary at
`s = 0` for every such `h` exactly when `g` solves Einstein's equation `G + Λ g = κ T`
(`PseudoRiemannian.SatisfiesEinstein`). The relative integral asks nothing of `g` at infinity, so
noncompact solutions such as de Sitter space are covered.

The normalization `S_rel + 2κ S_m` needs no `κ ≠ 0`, and at `κ = 0` it is pure gravity; the
textbook normalization `(2κ)⁻¹ S_rel + S_m` gives the same equation for `κ ≠ 0`.

**Implementation notes**

The first variation of the total action is `-∫ ⟨h, G + Λ g⟩ dvol + κ ∫ ⟨h, T⟩ dvol`
(Hilbert's variation,
`hasDerivAt_densityIntegral_sub_scalarCurvature_sub_mul_volumeDensity_of_two`), and the
fundamental lemma for symmetric two-tensors
(`eq_of_forall_densityIntegral_metricInner_mul_volumeDensity_eq`, valid in every signature)
recovers the equation from the integrals. The stress tensor must be continuous and symmetric, and
the textbook normalization needs `κ ≠ 0` (`ActionPrincipleTest.Flat.hTc_forced_flat`,
`ActionPrincipleTest.Flat.hTs_forced_flat`, `ActionPrincipleTest.textbook_kappa_forced`).

## ii. Key results

* `PseudoRiemannian.hasDerivAt_densityIntegral_metricInner_sub_pseudoInnerSL`: every field `T` is
  the stress tensor of a matter action, `S_m(G) = ½ ∫ ⟨G - g, T⟩_g dvol_g`, so the matter hypothesis
  is satisfiable.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.action_stationary_iff`: the action principle,
  `δ (S_rel + 2κ S_m) = 0 ↔ G + Λ g = κ T`, at every `κ`.
* `IsPseudoLeviCivitaConnection.action_stationary_iff_of_ne_zero`: the textbook normalization
  `(2κ)⁻¹ S_rel + S_m`, for `κ ≠ 0`.
* `IsPseudoLeviCivitaConnection.action_stationary_vacuum_iff`: without matter, the relative
  Einstein–Hilbert integral is stationary exactly at the solutions of `G + Λ g = 0`.
* `IsPseudoLeviCivitaConnection.action_stationary_vacuumEnergy_iff`: the matter action
  `-ρ ∫ (dvol_G - dvol_g)` of a vacuum energy `ρ` has `T = -ρ g`, and the action is stationary
  exactly at the solutions of `G + (Λ + κ ρ) g = 0`; `action_stationary_vacuumEnergy_iff_eq`
  reads off `Λ + κ ρ` on a solution.
* `PseudoRiemannian.SatisfiesEinstein.cosmologicalConstant_eq`: the cosmological constant of a
  solution is unique wherever a tangent space is nonzero.

## iii. Table of contents

- A. The action principle of general relativity with matter

## iv. References

* D. Hilbert, *Die Grundlagen der Physik (Erste Mitteilung)*, Göttinger Nachrichten (1915).
* Robert M. Wald, *General Relativity*, University of Chicago Press (1984).
* Stephen W. Hawking and George F. R. Ellis, *The Large Scale Structure of Space-Time*,
  Cambridge University Press (1973).
-/

/-!
## A. The action principle of general relativity with matter
-/

open Bundle Set Filter Module PseudoInnerProductSpace ContinuousLinearMap CovariantDerivative
open scoped Manifold Topology ContDiff

public section

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]

/-- Every field of bilinear forms is the stress tensor of a matter action: the linear action
`S_m(G) = ½ ∫ ⟨G - g, T⟩_g dvol_g` has first variation `½ ∫ ⟨h, T⟩_g dvol_g` along `g + s h`, for
every `T` and every `h`; it is `s` times that integral. So the matter hypothesis of
`IsPseudoLeviCivitaConnection.action_stationary_iff` is satisfiable for every stress tensor. -/
lemma hasDerivAt_densityIntegral_metricInner_sub_pseudoInnerSL
    (T h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2⁻¹ * Manifold.densityIntegral I (fun x ↦
        metricInner (((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x -
            PseudoInnerProductSpace.pseudoInnerSL) (T x) •
          Manifold.volumeDensity (n := k + 1) I
            (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x))
      (2⁻¹ * Manifold.densityIntegral I (fun x ↦ metricInner (h x) (T x) •
        Manifold.volumeDensity (n := k + 1) I
          (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x)) 0 := by
  refine (hasDerivAt_mul_const (2⁻¹ * Manifold.densityIntegral I (fun x ↦
    metricInner (h x) (T x) • Manifold.volumeDensity (n := k + 1) I
      (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_)
  beta_reduce
  rw [mul_left_comm, ← smul_eq_mul s, ← Manifold.densityIntegral_const_smul I]
  congr 2
  funext x
  rw [Pi.smul_apply, smul_smul]
  congr 1
  rw [metricInner_comm, metricInner_sub_right, metricInner_add_right, metricInner_smul_right,
    coe_flatEquiv, metricInner_comm (T x) (h x)]
  ring

end PseudoRiemannian

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]

/-- The cosmological constant is unique at a point, for every connection: `G + Λ₁ g = κ T` and
`G + Λ₂ g = κ T` at `x` force `Λ₁ = Λ₂` when `T_x M` has a nonzero vector, which the metric
pairs nontrivially. In dimension zero every `Λ` solves the vacuum equation. -/
lemma cosmologicalConstant_eq {Λ₁ Λ₂ κ : ℝ} {x : M}
    {T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h₁ : cov.einsteinTensor x + (Λ₁ • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T)
    (h₂ : cov.einsteinTensor x + (Λ₂ • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T)
    {v : TangentSpace I x} (hv : v ≠ 0) : Λ₁ = Λ₂ := by
  by_contra hΛ
  refine hv (PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  have e₁ := einsteinTensor_add_smul_eq_iff_apply.1 h₁ v w
  have e₂ := einsteinTensor_add_smul_eq_iff_apply.1 h₂ v w
  exact (mul_eq_zero.1 (by linear_combination e₁ - e₂ : (Λ₁ - Λ₂) * pseudoInner ℝ v w =
    0)).resolve_left (sub_ne_zero.2 hΛ)

end CovariantDerivative

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (CovariantDerivative.pseudoLeviCivitaConnection I M) 1]

/-- The cosmological constant of a solution is unique: `G + Λ₁ g = κ T` and `G + Λ₂ g = κ T`
force `Λ₁ = Λ₂` at a point with a nonzero tangent vector, where the metric pairs it nontrivially.
On the empty manifold or in dimension zero every `Λ` solves the vacuum equation. -/
lemma SatisfiesEinstein.cosmologicalConstant_eq {Λ₁ Λ₂ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h₁ : SatisfiesEinstein I M Λ₁ κ T) (h₂ : SatisfiesEinstein I M Λ₂ κ T) {x : M}
    {v : TangentSpace I x} (hv : v ≠ 0) : Λ₁ = Λ₂ :=
  CovariantDerivative.cosmologicalConstant_eq (h₁ x) (h₂ x) hv

end PseudoRiemannian

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- The volume density of the metric instance. -/
local notation "dvol" => Manifold.volumeDensity (n := k + 1) I
  (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))

/-- The action principle of general relativity with matter (Hilbert; Wald, *General
Relativity*), in every dimension and signature and at every coupling `κ`: for a `C²` metric `g`
with Levi-Civita connection `∇` on a `C³` boundaryless manifold, a cosmological constant `Λ`, a
continuous symmetric field `T` and a function `S_m` of the metric whose first variation along
`g + s h` is `½ ∫ ⟨h, T⟩_g dvol_g` (so that `T` is its stress tensor), the total action
`∫ ((scal_{gₛ} - 2Λ) dvol_{gₛ} - (scal_g - 2Λ) dvol_g) + 2κ S_m(gₛ)` is stationary at `s = 0`
along every family of `C²` metrics `gₛ = g + s h` with Levi-Civita connections, for every
symmetric `C²` field `h` vanishing off a compact set, exactly when `g` solves Einstein's equation
`G + Λ g = κ T`. The first variation is `-∫ ⟨h, G + Λ g⟩ dvol_g + κ ∫ ⟨h, T⟩ dvol_g`
(`hasDerivAt_densityIntegral_sub_scalarCurvature_sub_mul_volumeDensity_of_two`); the families
exist (`exists_pseudoLeviCivitaConnection_family_add_smul_of_two`), and the fundamental lemma for
symmetric two-tensors (`eq_of_forall_densityIntegral_metricInner_mul_volumeDensity_eq`) applies
to the continuous symmetric fields `G + Λ g` (`contMDiff_einsteinTensor_of_two`) and `κ T`. -/
lemma action_stationary_iff (hcov : cov.IsPseudoLeviCivitaConnection) (Λ κ : ℝ)
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hTc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% T))
    (hTs : ∀ x a b, T x a b = T x b a)
    (Smatter : (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) → ℝ)
    (hT : ∀ h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      ∀ K : Set M, IsCompact K → (∀ x ∉ K, h x = 0) →
        HasDerivAt (fun s : ℝ ↦ Smatter fun x ↦
            ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
              TangentSpace I x →L[ℝ] ℝ) +
              s • h x)
          (2⁻¹ * Manifold.densityIntegral I (fun x ↦ metricInner (h x) (T x) • dvol x)) 0) :
    (∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      IsCompact K → (∀ x ∉ K, h x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
        (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
            TangentSpace I x →L[ℝ] ℝ) +
            s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
                Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x -
              (cov.scalarCurvature x - 2 * Λ) • dvol x) +
            2 * κ * Smatter (gs s).pseudoInner) 0 0) ↔
      PseudoRiemannian.SatisfiesEinstein I M Λ κ T := by
  have : IsManifold I (((2 : ℕ) : ℕ∞ω) + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  -- `∫ ⟨h, κ T⟩ = κ ∫ ⟨h, T⟩`.
  have hκ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
      Manifold.densityIntegral I (fun x ↦ metricInner (h x) (κ • T x) • dvol x) =
        κ * Manifold.densityIntegral I (fun x ↦ metricInner (h x) (T x) • dvol x) := by
    rw [← smul_eq_mul, ← Manifold.densityIntegral_const_smul I]
    congr 1
    funext x
    simp only [Pi.smul_apply, smul_smul, metricInner_smul_right]
  -- The first variation of the total action: Hilbert's, and the matter's by definition of `T`.
  have htot : ∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      IsCompact K → (∀ x ∉ K, h x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
        (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
            TangentSpace I x →L[ℝ] ℝ) +
            s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
                Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x -
              (cov.scalarCurvature x - 2 * Λ) • dvol x) +
            2 * κ * Smatter (gs s).pseudoInner)
          (-Manifold.densityIntegral I (fun x ↦ metricInner (h x) (cov.einsteinTensor x +
              (Λ • PseudoInnerProductSpace.pseudoInnerSL :
                TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) • dvol x) +
            2 * κ * (2⁻¹ * Manifold.densityIntegral I (fun x ↦
              metricInner (h x) (T x) • dvol x))) 0 := by
    intro h K hh hsymm hK hhK gs covs _ hgs hcovs
    refine (hcov.hasDerivAt_densityIntegral_sub_scalarCurvature_sub_mul_volumeDensity_of_two
      (k := k) hh hK hhK Λ gs hgs covs hcovs).add
      (((hT h hh hsymm K hK hhK).congr_of_eventuallyEq ?_).const_mul (2 * κ))
    filter_upwards [hgs] with s hs
    exact congrArg Smatter (funext hs)
  constructor
  · intro hst
    have hEq : ∀ h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
        ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
        ∀ K : Set M, IsCompact K → (∀ x ∉ K, h x = 0) →
          Manifold.densityIntegral I (fun x ↦ metricInner (h x) (cov.einsteinTensor x +
            (Λ • PseudoInnerProductSpace.pseudoInnerSL :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) • dvol x) =
          Manifold.densityIntegral I (fun x ↦ metricInner (h x) (κ • T x) • dvol x) := by
      intro h hh hsymm K hK hhK
      obtain ⟨gs, covs, hc, hgs, hLC⟩ :=
        exists_pseudoLeviCivitaConnection_family_add_smul_of_two hh hsymm hK hhK
      rw [hκ]
      linarith [(htot h K hh hsymm hK hhK gs covs hgs (Eventually.of_forall hLC)).unique
        (hst h K hh hsymm hK hhK gs covs hgs (Eventually.of_forall hLC))]
    have hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% fun x ↦
        cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
      hcov.contMDiff_einsteinTensor_of_two.add_section
        ((contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).const_smul_section (a := Λ))
    rw [satisfiesEinstein_iff, ← hcov.einsteinTensor_eq]
    refine fun x ↦ congrFun
      (eq_of_forall_densityIntegral_metricInner_mul_volumeDensity_eq (n := 2) (k := k) hA
        (hTc.const_smul_section (a := κ)) (fun x a b ↦ ?_) (fun x a b ↦ ?_) hEq) x
    · simp only [add_apply, smul_apply, PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ),
        smul_eq_mul]
      rw [hcov.isPseudoMetricCompatible.einsteinTensor_comm hcov.torsion x a b,
        real_pseudoInner_comm b a]
    · simp only [Pi.smul_apply, smul_apply, smul_eq_mul, hTs x a b]
  · intro hE h K hh hsymm hK hhK gs covs _ hgs hcovs
    refine (htot h K hh hsymm hK hhK gs covs hgs hcovs).congr_deriv ?_
    have hG : ∀ x, cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T x := by
      rw [hcov.einsteinTensor_eq]
      exact hE
    simp only [hG, hκ]
    ring

/-- The action principle in the textbook normalization `(2κ)⁻¹ S_rel + S_m`, for `κ ≠ 0`: it
is `(2κ)⁻¹` times the action of `action_stationary_iff`, so it is stationary exactly at the
solutions of `G + Λ g = κ T`. -/
lemma action_stationary_iff_of_ne_zero (hcov : cov.IsPseudoLeviCivitaConnection) (Λ : ℝ) {κ : ℝ}
    (hκ : κ ≠ 0) {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hTc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% T))
    (hTs : ∀ x a b, T x a b = T x b a)
    (Smatter : (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) → ℝ)
    (hT : ∀ h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      ∀ K : Set M, IsCompact K → (∀ x ∉ K, h x = 0) →
        HasDerivAt (fun s : ℝ ↦ Smatter fun x ↦
            ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
              TangentSpace I x →L[ℝ] ℝ) +
              s • h x)
          (2⁻¹ * Manifold.densityIntegral I (fun x ↦ metricInner (h x) (T x) • dvol x)) 0) :
    (∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      IsCompact K → (∀ x ∉ K, h x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
        (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
            TangentSpace I x →L[ℝ] ℝ) +
            s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ (2 * κ)⁻¹ * Manifold.densityIntegral I (fun x ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
                Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x -
              (cov.scalarCurvature x - 2 * Λ) • dvol x) +
            Smatter (gs s).pseudoInner) 0 0) ↔
      PseudoRiemannian.SatisfiesEinstein I M Λ κ T := by
  have h2κ : 2 * κ ≠ 0 := mul_ne_zero two_ne_zero hκ
  have key (F G : ℝ → ℝ) : HasDerivAt (fun s ↦ (2 * κ)⁻¹ * F s + G s) 0 0 ↔
      HasDerivAt (fun s ↦ F s + 2 * κ * G s) 0 0 :=
    ⟨fun hd ↦ ((hd.const_mul (2 * κ)).congr_deriv (mul_zero _)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by beta_reduce; rw [mul_add, mul_inv_cancel_left₀ h2κ]),
      fun hd ↦ ((hd.const_mul (2 * κ)⁻¹).congr_deriv (mul_zero _)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by beta_reduce; rw [mul_add, inv_mul_cancel_left₀ h2κ])⟩
  rw [← hcov.action_stationary_iff Λ κ hTc hTs Smatter hT]
  exact forall_congr' fun h ↦ forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun gs ↦ forall_congr' fun covs ↦
      forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ key _ _

/-- The action principle with vacuum energy: the matter action `S_m(G) = -ρ ∫ (dvol_G - dvol_g)`
of a vacuum energy density `ρ` has stress tensor `T = -ρ g` (the relative weighted volume,
`hasDerivAt_densityIntegral_sub_mul_volumeDensity_add_smul`), a perfect fluid with pressure `-ρ`,
so the total action is stationary under every compactly supported variation exactly when `g`
solves the vacuum equation with the effective cosmological constant `Λ + κ ρ`
(`satisfiesEinstein_smul_pseudoInnerSL_iff`). -/
lemma action_stationary_vacuumEnergy_iff (hcov : cov.IsPseudoLeviCivitaConnection) (Λ κ ρ : ℝ) :
    (∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      IsCompact K → (∀ x ∉ K, h x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
        (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
            TangentSpace I x →L[ℝ] ℝ) +
            s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
                Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x -
              (cov.scalarCurvature x - 2 * Λ) • dvol x) +
            2 * κ * Manifold.densityIntegral I (fun x ↦
              -ρ • Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x - -ρ • dvol x))
          0 0) ↔
      PseudoRiemannian.SatisfiesEinstein I M (Λ + κ * ρ) 1 0 := by
  have hTc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% fun x : M ↦
      ((-ρ) • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
    (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).const_smul_section (a := -ρ)
  refine (hcov.action_stationary_iff Λ κ hTc (fun x a b ↦ ?_)
    (fun G ↦ Manifold.densityIntegral I (fun x ↦
      -ρ • Manifold.volumeDensity (n := k + 1) I G x - -ρ • dvol x))
    fun h hh _ K hK hhK ↦ ?_).trans ?_
  · simp only [smul_apply, PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ), smul_eq_mul]
    rw [real_pseudoInner_comm b a]
  · refine (hasDerivAt_densityIntegral_sub_mul_volumeDensity_add_smul (k := k)
      (hh.of_le zero_le_two) hK hhK (f := fun _ ↦ -ρ) continuous_const).congr_deriv ?_
    rw [← smul_eq_mul (2⁻¹ : ℝ) (Manifold.densityIntegral I _),
      ← Manifold.densityIntegral_const_smul I]
    congr 1
    funext x
    simp only [Pi.smul_apply, smul_smul]
    congr 1
    rw [metricInner_smul_right, metricInner_pseudoInnerSL]
    ring
  · exact (satisfiesEinstein_smul_pseudoInnerSL_iff (κ' := 1)).trans
      (by rw [mul_neg, sub_neg_eq_add])

/-- The vacuum action principle: without matter, the relative Einstein–Hilbert action with
cosmological constant `Λ` is stationary under every compactly supported variation exactly when
`g` solves the vacuum equation `G + Λ g = 0`: `action_stationary_vacuumEnergy_iff` at `κ = 0`,
`ρ = 0`. -/
lemma action_stationary_vacuum_iff (hcov : cov.IsPseudoLeviCivitaConnection) (Λ : ℝ) :
    (∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      IsCompact K → (∀ x ∉ K, h x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
        (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
            TangentSpace I x →L[ℝ] ℝ) +
            s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
                Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x -
              (cov.scalarCurvature x - 2 * Λ) • dvol x)) 0 0) ↔
      PseudoRiemannian.SatisfiesEinstein I M Λ 1 0 := by
  simpa only [mul_zero, zero_mul, add_zero] using hcov.action_stationary_vacuumEnergy_iff Λ 0 0

/-- The action with vacuum energy reads off the cosmological constant: on a solution of
`G + Λ₀ g = 0` with a nonzero tangent vector, the action `S_rel + 2κ S_vac` is stationary under
every compactly supported variation exactly when `Λ + κ ρ = Λ₀`
(`action_stationary_vacuumEnergy_iff`; the cosmological constant of a solution is unique,
`SatisfiesEinstein.cosmologicalConstant_eq`). -/
lemma action_stationary_vacuumEnergy_iff_eq (hcov : cov.IsPseudoLeviCivitaConnection) {Λ₀ : ℝ}
    (hvac : PseudoRiemannian.SatisfiesEinstein I M Λ₀ 1 0) {x : M} {v : TangentSpace I x}
    (hv : v ≠ 0) (Λ κ ρ : ℝ) :
    (∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      IsCompact K → (∀ x ∉ K, h x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
        (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
            TangentSpace I x →L[ℝ] ℝ) +
            s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
                Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x -
              (cov.scalarCurvature x - 2 * Λ) • dvol x) +
            2 * κ * Manifold.densityIntegral I (fun x ↦
              -ρ • Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x - -ρ • dvol x))
          0 0) ↔
      Λ + κ * ρ = Λ₀ :=
  (hcov.action_stationary_vacuumEnergy_iff Λ κ ρ).trans
    ⟨fun h ↦ SatisfiesEinstein.cosmologicalConstant_eq h hvac hv, fun h ↦ by rw [h]; exact hvac⟩

end CovariantDerivative.IsPseudoLeviCivitaConnection
