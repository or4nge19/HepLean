/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Cosmology.FLRW.Spacetime
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.StressEnergy.DustTransport
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.Divergence
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.RobertsonWalkerNull

/-!
# Material Ricci transport on the closed dust FLRW spacetime

On the closed Λ–dust FLRW spacetime `-dt² + s(t)² h_{S³}`, the comoving dust velocity `U = ∂_t`
has expansion `div U = 3 ṡ / s`, one `ṡ / s` from each spherical direction, and the Ricci tensor
is transported along it by `∇_U Ric = -(3 ṡ / s) (Ric - Λ g)`: the term `Λ g` is parallel and the
matter part dilutes at the comoving volume rate.

## i. Overview

No sign is asked of the dust density; the
statement holds also for `ρ₀ = 0`.

## ii. Key results

* `PseudoRiemannian.FLRW.IsFriedmannScale.divergence_unitTime`: `div ∂_t = 3 ṡ / s`.
* `PseudoRiemannian.FLRW.IsFriedmannScale.homBundle_ricci`:
  `∇_U Ric = -(3 ṡ / s) (Ric - Λ g)`.

## iii. Table of contents

- A. Material Ricci transport on the closed dust FLRW spacetime

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Corollaries 12.10 and 12.13.
-/

/-!
## A. Material Ricci transport on the closed dust FLRW spacetime
-/

public section

open Bundle CovariantDerivative PseudoRiemannian
open scoped Manifold ContDiff Topology EuclideanSpace

namespace PseudoRiemannian.FLRW.IsFriedmannScale

local notation "S³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "Iₜ" => 𝓘(ℝ, ℝ)
local notation "Iₘ" => ModelWithCorners.prod Iₜ (𝓡 3)

variable {Λ G ρ₀ a t₀ t₁ : ℝ} {s : ℝ → ℝ} (h : IsFriedmannScale Λ G ρ₀ a t₀ t₁ s)

include h

/-- The comoving matter expands at three times the Hubble rate. -/
lemma divergence_unitTime (x : timeAxis t₁ × S³) :
    letI := (flrwMetric h).toPseudoInnerProductSpace
    (pseudoLeviCivitaConnection Iₘ (timeAxis t₁ × S³)).divergence
      (liftB Iₜ (𝓡 3) (RobertsonWalker.unitTime (timeAxis t₁))) x =
        3 * (deriv s x.1 / s x.1) := by
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  let J := timeAxis t₁
  have hW : IsWarpedProduct Iₜ (𝓡 3) S³ (s ∘ (Subtype.val : J → ℝ)) :=
    RobertsonWalker.isWarpedProduct_metric h.contDiffAt h.pos
  have hf := ((RobertsonWalker.contMDiff_scale h.contDiffAt) x.1).mdifferentiableAt (by simp)
  have hU := ((RobertsonWalker.contMDiff_unitTime J) x.1).mdifferentiableAt (by simp)
  have hB := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection Iₜ (M := J)
  rw [hW.divergence_liftB (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection Iₘ) hB hf hU,
    CovariantDerivative.divergence, RobertsonWalker.cov_unitTime
      (RobertsonWalker.inner_base J) hB.isPseudoMetricCompatible,
    RobertsonWalker.mvfderiv_unitTime, finrank_euclideanSpace_fin]
  simp

/-- Ricci transport on the closed Λ–dust FLRW spacetime: along the dust velocity `U = ∂_t`,
`∇_U Ric = -(3 ṡ / s) (Ric - Λ g)`, so the matter part of the Ricci tensor dilutes at the
comoving volume rate. -/
lemma homBundle_ricci (x : timeAxis t₁ × S³) :
    letI := (flrwMetric h).toPseudoInnerProductSpace
    let D := pseudoLeviCivitaConnection Iₘ (timeAxis t₁ × S³)
    let U := liftB Iₜ (𝓡 3) (F := S³) (RobertsonWalker.unitTime (timeAxis t₁))
    D.homBundle (D.homBundle (trivial Iₘ (timeAxis t₁ × S³) ℝ)) D.ricci x (U x) =
      -(3 * (deriv s x.1 / s x.1)) • (D.ricci x -
        (Λ • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace Iₘ x →L[ℝ] TangentSpace Iₘ x →L[ℝ] ℝ)) := by
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  let J := timeAxis t₁
  let U := liftB Iₜ (𝓡 3) (F := S³) (RobertsonWalker.unitTime J)
  have hW : IsWarpedProduct Iₜ (𝓡 3) S³ (s ∘ (Subtype.val : J → ℝ)) :=
    RobertsonWalker.isWarpedProduct_metric h.contDiffAt h.pos
  have hU := ((contMDiff_liftB (F := S³) (IF := 𝓡 3) (RobertsonWalker.contMDiff_unitTime J))
    x).mdifferentiableAt (by simp)
  have hUU (y : J × S³) : pseudoInner ℝ (U y) (U y) = -1 := by
    rw [show U y = inlT Iₜ (𝓡 3) y (RobertsonWalker.unitTime J y.1) from rfl,
      hW.inner_inlT_inlT, RobertsonWalker.inner_unitTime_self (RobertsonWalker.inner_base J)]
  have hs := ((RobertsonWalker.contMDiff_scale h.contDiffAt) x.1).mdifferentiableAt (by simp)
  have hsx : MDifferentiableAt Iₘ 𝓘(ℝ) (fun y : J × S³ ↦ s y.1) x :=
    hs.comp x mdifferentiableAt_fst
  have hρ : MDifferentiableAt Iₘ 𝓘(ℝ) (fun y : J × S³ ↦ ρ₀ * (a / s y.1) ^ 3) x :=
    mdifferentiableAt_const.mul ((mdifferentiableAt_const.div hsx (h.pos _ x.1.2).ne').pow 3)
  have hE := h.satisfiesEinstein_flrwMetric
  have hn : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  have hRic := hE.homBundle_ricci_of_dust (by rw [hn]; decide) hρ hU (.of_forall hUU)
  rw [h.divergence_unitTime x, hn] at hRic
  convert hRic using 1
  ring_nf

end PseudoRiemannian.FLRW.IsFriedmannScale
