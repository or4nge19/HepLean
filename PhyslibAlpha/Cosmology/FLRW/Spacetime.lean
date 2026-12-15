/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Cosmology.FLRW.Friedmann
public import PhyslibAlpha.Cosmology.FLRW.DeformedData
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.RobertsonWalker
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.CausalCut

/-!
# The closed Λ–dust FLRW spacetime and the central observer's causal past

For a scale factor `s` of the expanding closed Λ–dust universe (`IsFriedmannScale`, which exists
by `exists_isFriedmannScale`), the spacetime `-dt² + s(t)² h_{S³}` on `(t₁, ∞) × S³`
(`flrwMetric`) is a closed Robertson–Walker spacetime solving Einstein's equation
`G + Λ g = 8πG T` for dust of density `ρ₀ (a / s)³`, time-oriented by `∂_t`. The central observer
sits at the pole `e₀` (`χ = 0`).

## i. Overview

With the conformal time `η(t) = ∫_{t₀}^t du / s` (`conformalTime`), the angular distance on the
unit sphere between two causally related events is at most their conformal time difference.
Since the future conformal time is at most `r_*` (`IsFriedmannScale.integral_inv_le`), the past
light cone of every point of the central worldline meets the initial slice `t = t₀` inside the
cap `χ ≤ r_*`. For `r_* < χ₀` the region `χ ≥ χ₀` is never seen, and with the seeds of the
deformation of `FLRW/DeformedData.lean` supported in the annulus `χ₀ < χ < χ₁`, the observer's
causal past on the initial slice carries only FLRW data, for every value of the deformation
parameters. The slice `t = t₀` carries the closed-FLRW initial data of
`FLRW/InitialData.lean` (`FLRW/InitialSlice.lean`).

* `PseudoRiemannian.FLRW.flrwMetric h`: the closed Λ–dust FLRW spacetime of the scale factor.
* `PseudoRiemannian.FLRW.conformalTime s t₀`: `η(t) = ∫_{t₀}^t du / s`.
* `PseudoRiemannian.FLRW.pole`: the central observer's position `e₀`.

**Conventions**

The metric `g` keeps O'Neill's signature `(-, +, +, +)`; the causal relation is that of the
spacetime metric `-g` (`PseudoRiemannian.negMetric`), so that its physical meaning is unchanged.

## ii. Key results

* `PseudoRiemannian.FLRW.IsFriedmannScale.satisfiesEinstein_flrwMetric`: an Einstein–Λ–dust
  solution.
* `PseudoRiemannian.FLRW.IsFriedmannScale.arccos_inner_le_conformalTime_sub_of_causalLE`:
  angular distance is bounded by conformal time along the causal relation.
* `PseudoRiemannian.FLRW.IsFriedmannScale.arccos_le_conformalHorizon_of_causalLE`: the
  observer's causal past on the initial slice lies in `χ ≤ r_*`.
* `PseudoRiemannian.FLRW.IsFriedmannScale.not_causalLE_of_conformalHorizon_lt`,
  `deformedData_eq_of_causalLE`: the deformation region is never seen.

## iii. Table of contents

- A. The closed Λ–dust FLRW spacetime and the central observer's causal past

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Definition 12.7 and Theorem 12.11.
* [CBF] Y. Choquet-Bruhat and H. Friedrich, *Motion of isolated bodies*, Class. Quantum Grav. 23
  (2006), 5941–5950.
-/

/-!
## A. The closed Λ–dust FLRW spacetime and the central observer's causal past
-/

public section

open Set Filter Function Real TopologicalSpace PseudoRiemannian
open scoped Manifold ContDiff Topology EuclideanSpace

namespace PseudoRiemannian.FLRW

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {Λ G ρ₀ a t₀ t₁ : ℝ} {s : ℝ → ℝ}

@[expose] public section

/-- The time axis `(t₁, ∞)`. -/
def timeAxis (t₁ : ℝ) : Opens ℝ := ⟨Ioi t₁, isOpen_Ioi⟩

/-- The central observer's position, the pole `e₀`, at polar angle `χ = 0`. -/
noncomputable def pole : S³ := ⟨EuclideanSpace.single 0 1, by simp⟩

end

/-- The scale factor is smooth on the time axis. -/
lemma IsFriedmannScale.contDiffAt (h : IsFriedmannScale Λ G ρ₀ a t₀ t₁ s) :
    ∀ t ∈ timeAxis t₁, ContDiffAt ℝ ∞ s t := fun _ ht ↦
  h.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds ht)

@[expose] public section

/-- The closed Λ–dust FLRW spacetime `-dt² + s(t)² h_{S³}` on `(t₁, ∞) × S³`: the closed
Robertson–Walker metric (`PseudoRiemannian.RobertsonWalker.metric`) of the scale factor `s`, with
the unit round sphere `h_{S³}` of `ℝ⁴`. -/
noncomputable def flrwMetric (h : IsFriedmannScale Λ G ρ₀ a t₀ t₁ s) :
    PseudoRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (timeAxis t₁ × S³) :=
  RobertsonWalker.metric (timeAxis t₁) h.contDiffAt h.pos

/-- The _conformal time_ `η(t) = ∫_{t₀}^t du / s(u)`. -/
noncomputable def conformalTime (s : ℝ → ℝ) (t₀ t : ℝ) : ℝ := ∫ u in t₀..t, (s u)⁻¹

end

namespace IsFriedmannScale

variable (h : IsFriedmannScale Λ G ρ₀ a t₀ t₁ s)
include h

/-- `1 / s` is continuous. -/
lemma continuousOn_inv : ContinuousOn (fun u ↦ (s u)⁻¹) (Ioi t₁) := fun u hu ↦
  ((h.hasDerivAt u hu).continuousAt.inv₀ (h.pos u hu).ne').continuousWithinAt

/-- `η' = 1 / s`. -/
lemma hasDerivAt_conformalTime {t : ℝ} (ht : t ∈ Ioi t₁) :
    HasDerivAt (conformalTime s t₀) (s t)⁻¹ t := by
  have hsub : uIcc t₀ t ⊆ Ioi t₁ := by
    intro u hu
    rw [mem_uIcc] at hu
    rcases hu with hu | hu
    · exact lt_of_lt_of_le h.lt hu.1
    · exact lt_of_lt_of_le ht hu.1
  exact intervalIntegral.integral_hasDerivAt_right (h.continuousOn_inv.mono hsub).intervalIntegrable
    (h.continuousOn_inv.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (h.continuousOn_inv.continuousAt (isOpen_Ioi.mem_nhds ht))

/-- The conformal time is `C¹` on the time axis. -/
lemma contMDiff_conformalTime :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 1 (conformalTime s t₀ ∘ (Subtype.val : timeAxis t₁ → ℝ)) := by
  have hC : ContDiffOn ℝ 1 (conformalTime s t₀) (Ioi t₁) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht ↦ (h.hasDerivAt_conformalTime ht).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (contDiffOn_zero.mpr h.continuousOn_inv).congr fun t ht ↦
      (h.hasDerivAt_conformalTime ht).deriv
  intro b
  exact contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr
    (hC.contDiffAt (isOpen_Ioi.mem_nhds b.2)))

/-- The conformal time never exceeds `r_*` (`integral_inv_le` after `t₀`, and `η ≤ 0`
before). -/
lemma conformalTime_le (ha : 0 < a) (hΛ : (a ^ 2)⁻¹ < Λ / 3) (hGρ : 0 ≤ G * ρ₀) {t : ℝ}
    (ht : t ∈ Ioi t₁) : conformalTime s t₀ t ≤ conformalHorizon Λ a := by
  rcases le_total t₀ t with hle | hle
  · exact h.integral_inv_le ha hΛ hGρ hle
  · have hpos : 0 < conformalHorizon Λ a := by
      unfold conformalHorizon
      have : 0 < Λ / 3 - (a ^ 2)⁻¹ := by linarith
      positivity
    have hnn : 0 ≤ ∫ u in t..t₀, (s u)⁻¹ := intervalIntegral.integral_nonneg hle fun u hu ↦
      (inv_pos.mpr (h.pos u (lt_of_lt_of_le ht hu.1))).le
    unfold conformalTime
    rw [intervalIntegral.integral_symm]
    linarith

/-- For any two causally ordered events in the closed dust spacetime, the angular
distance on the unit three-sphere is bounded by their conformal time difference. -/
lemma arccos_inner_le_conformalTime_sub_of_causalLE
    {u v : timeAxis t₁} {x y : S³}
    {C : Manifold.ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeAxis t₁ × S³)}
    (hC : ∀ p, ∀ w ∈ C.cone p, letI := (flrwMetric h).toPseudoInnerProductSpace
      letI := negMetric (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeAxis t₁ × S³)
      PseudoInnerProductSpace.IsFutureCausal
        (liftB 𝓘(ℝ, ℝ) (𝓡 3) (RobertsonWalker.unitTime (timeAxis t₁)) p) w)
    (hc : C.CausalLE (u, x) (v, y)) :
    arccos (inner ℝ (y : ℝ⁴) (x : ℝ⁴)) ≤ conformalTime s t₀ v - conformalTime s t₀ u := by
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  have hW : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 3) S³ (s ∘ (Subtype.val : timeAxis t₁ → ℝ)) :=
    RobertsonWalker.isWarpedProduct_metric h.contDiffAt h.pos
  exact RobertsonWalker.arccos_inner_le_of_causalLE hW (fun b ↦ h.hasDerivAt_conformalTime b.2)
    h.contMDiff_conformalTime hC hc

/-- The observer's causal past on the initial slice lies in the cap `χ ≤ r_*`:
in the closed Λ–dust FLRW spacetime, time-oriented by
`∂_t`, if `(t₀, x)` causally precedes a point `(t, e₀)` of the central observer's worldline, then
the polar angle of `x` from the pole is at most `r_* = [a √(Λ/3 - a⁻²)]⁻¹`. -/
lemma arccos_le_conformalHorizon_of_causalLE (ha : 0 < a) (hΛ : (a ^ 2)⁻¹ < Λ / 3)
    (hGρ : 0 ≤ G * ρ₀) {x : S³} {t : ℝ} (ht : t ∈ timeAxis t₁)
    {C : Manifold.ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeAxis t₁ × S³)}
    (hC : ∀ p, ∀ w ∈ C.cone p, letI := (flrwMetric h).toPseudoInnerProductSpace
      letI := negMetric (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeAxis t₁ × S³)
      PseudoInnerProductSpace.IsFutureCausal
        (liftB 𝓘(ℝ, ℝ) (𝓡 3) (RobertsonWalker.unitTime (timeAxis t₁)) p) w)
    (hc : C.CausalLE
        ((⟨t₀, h.lt⟩ : timeAxis t₁), x) ((⟨t, ht⟩ : timeAxis t₁), pole)) :
    arccos ((x : ℝ⁴) 0) ≤ conformalHorizon Λ a := by
  have hangle := h.arccos_inner_le_conformalTime_sub_of_causalLE hC hc
  simpa [pole, EuclideanSpace.inner_single_left, conformalTime] using
    hangle.trans (show conformalTime s t₀ t - conformalTime s t₀ t₀ ≤ conformalHorizon Λ a by
      simpa [conformalTime] using h.conformalTime_le ha hΛ hGρ ht)

/-- The central observer never sees the region `χ ≥ χ₀` of the initial slice when
`r_* < χ₀`: no point `(t₀, x)` with polar angle at least `χ₀` causally precedes a point of the
worldline `t ↦ (t, e₀)`. -/
lemma not_causalLE_of_conformalHorizon_lt (ha : 0 < a) (hΛ : (a ^ 2)⁻¹ < Λ / 3)
    (hGρ : 0 ≤ G * ρ₀) {χ₀ : ℝ} (hχ : conformalHorizon Λ a < χ₀) {x : S³}
    (hx : χ₀ ≤ arccos ((x : ℝ⁴) 0)) {t : ℝ} (ht : t ∈ timeAxis t₁)
    {C : Manifold.ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeAxis t₁ × S³)}
    (hC : ∀ p, ∀ w ∈ C.cone p, letI := (flrwMetric h).toPseudoInnerProductSpace
      letI := negMetric (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeAxis t₁ × S³)
      PseudoInnerProductSpace.IsFutureCausal
        (liftB 𝓘(ℝ, ℝ) (𝓡 3) (RobertsonWalker.unitTime (timeAxis t₁)) p) w) :
    ¬ C.CausalLE ((⟨t₀, h.lt⟩ : timeAxis t₁), x) ((⟨t, ht⟩ : timeAxis t₁), pole) := fun hc ↦
  absurd (h.arccos_le_conformalHorizon_of_causalLE ha hΛ hGρ ht hC hc)
    (not_le.mpr (lt_of_lt_of_le hχ hx))

/-- The FLRW spacetime is an Einstein–Λ–dust solution: with the Levi-Civita connection of
`-dt² + s(t)² h_{S³}`, Einstein's equation `G + Λ g = 8πG T` holds for dust comoving with `∂_t`,
of density `ρ = ρ₀ (a / s)³` and pressure `0`. -/
lemma satisfiesEinstein_flrwMetric :
    letI := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
    letI := (flrwMetric h).toPseudoInnerProductSpace
    SatisfiesEinstein (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeAxis t₁ × S³) Λ (8 * π * G)
      (perfectFluid (fun x ↦ ρ₀ * (a / s x.1) ^ 3) 0
        (liftB 𝓘(ℝ, ℝ) (𝓡 3) (F := S³) (RobertsonWalker.unitTime (timeAxis t₁)))) :=
  (RobertsonWalker.satisfiesEinstein_perfectFluid_iff h.contDiffAt h.pos (by simp) Λ (8 * π * G)
    (fun x ↦ ρ₀ * (a / s x.1) ^ 3) 0).mpr fun x ↦
      ⟨h.friedmann x.1.2, by simpa using h.friedmann_accel x.1.2⟩

/-- The observer's causal past sees only FLRW data: for
`r_* < χ₀` and seeds supported in the band of the annulus `χ₀ < χ < χ₁` (as given by
`exists_seed_subannuli`), every point `(t₀, x)` of the initial slice causally preceding a point
of the central worldline carries the FLRW data for every deformation parameter `(q, p)`:
`γ(q) = γ̄`, `S(q, p) = 0`, `ρ = ρ₀`, `j = 0` at `x`. -/
lemma deformedData_eq_of_causalLE (ha : 0 < a) (hΛ : (a ^ 2)⁻¹ < Λ / 3) (hGρ : 0 ≤ G * ρ₀)
    (hG : G ≠ 0) {H₀ : ℝ} (hH₀ : H₀ ^ 2 = Λ / 3 - (a ^ 2)⁻¹ + 8 * π * G * ρ₀ / 3)
    {χ₀ χ₁ : ℝ} (h₀ : 0 ≤ χ₀) (h₀₁ : χ₀ < χ₁) (h₁ : χ₁ ≤ π) (hχ : conformalHorizon Λ a < χ₀)
    {k : ℕ} {ψ : Fin k → ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hsupp : ∀ i, tsupport (ψ i) ⊆ Ioo (a * Real.cos χ₁) (a * Real.cos χ₀)) (q p : Fin k → ℝ)
    {x : S³} {t : ℝ} (ht : t ∈ timeAxis t₁)
    {C : Manifold.ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeAxis t₁ × S³)}
    (hC : ∀ p, ∀ w ∈ C.cone p, letI := (flrwMetric h).toPseudoInnerProductSpace
      letI := negMetric (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeAxis t₁ × S³)
      PseudoInnerProductSpace.IsFutureCausal
        (liftB 𝓘(ℝ, ℝ) (𝓡 3) (RobertsonWalker.unitTime (timeAxis t₁)) p) w)
    (hc : C.CausalLE
        ((⟨t₀, h.lt⟩ : timeAxis t₁), x) ((⟨t, ht⟩ : timeAxis t₁), pole)) :
    (deformedMetric ha.ne' hψ q).pseudoInner x = (roundMetric ha.ne').pseudoInner x ∧
      deformedShear ha.ne' hψ q p x = 0 ∧ deformedDensity ha.ne' hψ Λ G H₀ q p x = ρ₀ ∧
      deformedCurrent ha.ne' hψ G q p x = 0 := by
  have hx := h.arccos_le_conformalHorizon_of_causalLE ha hΛ hGρ ht hC hc
  refine deformedData_eq_of_notMem ha.ne' hψ hG hH₀ q p fun i hi ↦ ?_
  have := (arccos_mem_Ioo_of_mul_mem_Ioo ha h₀ h₀₁ h₁ (hsupp i hi)).1
  linarith

end IsFriedmannScale

end PseudoRiemannian.FLRW
