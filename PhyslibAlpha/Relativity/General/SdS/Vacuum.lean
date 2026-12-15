/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Relativity.General.SdS.Lapse
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Kottler

/-!
# Schwarzschild–de Sitter solves Einstein's equation

The Schwarzschild–de Sitter spacetime is `-F(r) dt² + dr² / F(r) + r² dΩ²` with
`F = SdS.lapse m Λ`: the warped product of the static base with the unit sphere, warped by the
radial coordinate.

## i. Overview

It solves `G + Λ g = 0` wherever `r > 0` and `F(r) ≠ 0`: Einstein's vacuum
equation of the metric, `PseudoRiemannian.SatisfiesEinstein _ _ Λ κ 0`. So the horizons of
`SdS.lapse` (`SdS.exists_horizons`) are horizons of a vacuum of general relativity. This is the
case `k = 1` of the Kottler metrics, `IsWarpedProduct.satisfiesEinstein_of_kottler`. The fibre
enters only through `Ric^F = g_F`, which the unit two-sphere satisfies
(`IsQuadricImmersion.ricci_eq` for `isQuadricImmersion_coe_sphere`). The static region
`{r > 0, F(r) > 0}` is nonempty exactly when `m ≤ 0` or `9m²Λ < 1` (`SdS.exists_lapse_pos_iff`).

## ii. Key results

* `PseudoRiemannian.SdS.satisfiesEinstein_of_lapse`: the Schwarzschild–de Sitter spacetime is
  a vacuum with cosmological constant `Λ`, for every mass `m`.

## iii. Table of contents

- A. Schwarzschild–de Sitter solves Einstein's equation

## iv. References

* [CK] W. Cui and D. K. Kolchmeyer, *A de Sitter anti-scrambling algebra*, arXiv:2607.13665
  (2026), (2.1) and (2.2).
-/

/-!
## A. Schwarzschild–de Sitter solves Einstein's equation
-/

public section

open PseudoInnerProductSpace CovariantDerivative PseudoRiemannian TopologicalSpace Module
open scoped Manifold ContDiff

namespace PseudoRiemannian.SdS

variable {U : Opens (ℝ × ℝ)} [∀ p : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)]
  [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
    (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [T2Space F] [IsManifold IF 2 F]
  [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffVectorBundle 2 ((ℝ × ℝ) × EF)
    (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod IF) : U × F → Type _) (𝓘(ℝ, ℝ × ℝ).prod IF)]
  [∀ q : F, PseudoInnerProductSpace ℝ (TangentSpace IF q)]
  [∀ x : U × F, PseudoInnerProductSpace ℝ (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod IF) x)]
  [IsContMDiffPseudoRiemannianBundle IF 1 EF (TangentSpace IF : F → Type _)]
  [IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ × ℝ).prod IF) 1 ((ℝ × ℝ) × EF)
    (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod IF) : U × F → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod IF) (U × F)) 1]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) U) 1]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IF F) 1]
  {g : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}

/-- The Schwarzschild–de Sitter spacetime ([CK], (2.1)) is a vacuum with cosmological constant
`Λ`: the warped product of `-F(r) dt² + dr² / F(r)`, `F = SdS.lapse m Λ`, on
`U ⊆ {r > 0}` with a surface `F` of Ricci curvature `g_F` (the unit sphere), warped by `r`,
solves `G + Λ g = 0` for every mass `m`: Einstein's vacuum equation of the metric
(`PseudoRiemannian.SatisfiesEinstein`). The region `{r > 0, F(r) ≠ 0}`
is nonempty for every `m` and `Λ` (`SdS.exists_lapse_ne_zero`). -/
lemma satisfiesEinstein_of_lapse {m Λ κ : ℝ}
    (hg : ∀ (p : U) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p), pseudoInner ℝ u v =
      g p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v))
    (hgs : ∀ p ∈ U, ∀ u v : ℝ × ℝ,
      g p u v = -(lapse m Λ p.2 * (u.1 * v.1)) + u.2 * v.2 / lapse m Λ p.2)
    (hW : IsWarpedProduct 𝓘(ℝ, ℝ × ℝ) IF F (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)))
    (hd : finrank ℝ EF = 2) (hF : IsEinstein IF F 1) :
    SatisfiesEinstein (𝓘(ℝ, ℝ × ℝ).prod IF) (U × F) Λ κ 0 :=
  IsWarpedProduct.satisfiesEinstein_of_kottler (k := 1) hg hgs hW hd hF

end PseudoRiemannian.SdS
