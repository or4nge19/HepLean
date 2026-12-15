/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve.Smooth
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve.Transport

/-!
# Uniqueness of covariant transport on an interval

On a preconnected set `s ⊆ ℝ`, two sections that are continuous on `s`, differentiable on its
interior, have the same covariant derivative almost everywhere on the interior of `s`, and agree
at one point agree on all of `s`, provided the connection coefficients are locally bounded.

## i. Overview

For a
vector bundle over `ℝ` a `C⁰` connection has such coefficients; for sections along a `C¹` curve
`γ : ℝ → M`, a `C⁰` pullback connection suffices.

## ii. Key results

* `CovariantDerivative.eqOn_of_covariantDerivative_eq`: uniqueness for a `C⁰` connection on a
  vector bundle over `ℝ`.
* `CovariantDerivative.eqOn_of_covDerivAlong_eq`: uniqueness for sections along a curve.

## iii. Table of contents

- A. Uniqueness of covariant transport on an interval

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve.Smooth`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve.Transport`
-/

/-!
## A. Uniqueness of covariant transport on an interval
-/

public section

open Bundle FiberBundle Filter Set NormedSpace MeasureTheory
open scoped Manifold ContDiff Topology NNReal

namespace CovariantDerivative

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section Line

variable {V : ℝ → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ t, AddCommGroup (V t)] [∀ t, Module ℝ (V t)] [∀ t, TopologicalSpace (V t)]
  [∀ t, IsTopologicalAddGroup (V t)] [∀ t, ContinuousSMul ℝ (V t)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V 𝓘(ℝ)]

/-- Uniqueness of covariant transport on a preconnected `s ⊆ ℝ` for a connection whose
coefficients are bounded near each point of `s` (within the interior of `s`). -/
lemma eqOn_of_covariantDerivative_eq_of_eventually_le (D : CovariantDerivative 𝓘(ℝ) F V)
    {s : Set ℝ} (hs : IsPreconnected s)
    (hcoeff : ∀ o ∈ s, ∃ K : ℝ≥0, ∀ᶠ t in 𝓝[interior s] o, ‖D.connectionCoeff o t 1‖₊ ≤ K)
    {σ τ : Π t, V t} (hcσ : ContinuousOn (T% σ) s) (hcτ : ContinuousOn (T% τ) s)
    (hdσ : ∀ t ∈ interior s, MDiffAt (T% σ) t) (hdτ : ∀ t ∈ interior s, MDiffAt (T% τ) t)
    (hD : ∀ᵐ t, t ∈ interior s → D σ t ((fromTangentSpace (𝕜 := ℝ) t).symm 1) =
      D τ t ((fromTangentSpace (𝕜 := ℝ) t).symm 1))
    {a : ℝ} (ha : a ∈ s) (hinit : σ a = τ a) : ∀ t ∈ s, σ t = τ t := by
  have hv (t : ℝ) : (velocity 𝓘(ℝ) id t).2 = (fromTangentSpace (𝕜 := ℝ) t).symm 1 := by
    rw [velocity_model_space, deriv_id]
    rfl
  apply D.eqOn_comp_of_covariantDerivative_eq_of_eventually_le (γ := id) hs continuousOn_id
    (fun _ _ ↦ mdifferentiableAt_id) _ hcσ hcτ hdσ hdτ _ ha hinit
  · intro o ho
    obtain ⟨K, hK⟩ := hcoeff o ho
    refine ⟨K, ?_⟩
    filter_upwards [hK] with t ht
    rw [hv, TangentBundle.continuousLinearMapAt_model_space]
    exact ht
  · filter_upwards [hD] with t hDt ht
    simpa only [hv, id_eq] using hDt ht

/-- For a `C⁰` connection over `ℝ`, two sections with equal covariant derivatives on the
interior of a preconnected `s` agree on `s` if they agree at one point of `s`. -/
lemma eqOn_of_covariantDerivative_eq (D : CovariantDerivative 𝓘(ℝ) F V)
    [ContMDiffCovariantDerivative D 0] {s : Set ℝ} (hs : IsPreconnected s)
    {σ τ : Π t, V t} (hcσ : ContinuousOn (T% σ) s) (hcτ : ContinuousOn (T% τ) s)
    (hdσ : ∀ t ∈ interior s, MDiffAt (T% σ) t) (hdτ : ∀ t ∈ interior s, MDiffAt (T% τ) t)
    (hD : ∀ᵐ t, t ∈ interior s → D σ t ((fromTangentSpace (𝕜 := ℝ) t).symm 1) =
      D τ t ((fromTangentSpace (𝕜 := ℝ) t).symm 1))
    {a : ℝ} (ha : a ∈ s) (hinit : σ a = τ a) : ∀ t ∈ s, σ t = τ t := by
  apply D.eqOn_of_covariantDerivative_eq_of_eventually_le hs _ hcσ hcτ hdσ hdτ hD ha hinit
  intro o _
  let e := trivializationAt F V o
  have : ContMDiffVectorBundle (0 + 1) F V 𝓘(ℝ) := by simpa using ‹ContMDiffVectorBundle 1 F V 𝓘(ℝ)›
  have hΓ : ContinuousOn (D.connectionCoeff o) e.baseSet := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_target, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, preimage_id, univ_inter, e] using
      (D.contDiffOn_connectionCoeff (n := 0) (by norm_num) o).continuousOn
  have h := (hΓ.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V o)))
    |>.clm_apply (continuousAt_const (y := (1 : ℝ)))
  exact h.continuousWithinAt.nnNorm.tendsto.isBoundedUnder_le

end Line

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]

/-- Two sections along a `C¹` curve with the same covariant derivative along it agree on a
preconnected `s` if they agree at one point of `s`, provided the pullback connection is `C⁰`. -/
lemma eqOn_of_covDerivAlong_eq (D : CovariantDerivative I F V)
    (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) [ContMDiffCovariantDerivative (D.pullback γ) 0]
    {s : Set ℝ} (hs : IsPreconnected s) {σ τ : Π t, ((γ : ℝ → M) *ᵖ V) t}
    (hcσ : ContinuousOn (fun t ↦ TotalSpace.mk' F (E := (γ : ℝ → M) *ᵖ V) t (σ t)) s)
    (hcτ : ContinuousOn (fun t ↦ TotalSpace.mk' F (E := (γ : ℝ → M) *ᵖ V) t (τ t)) s)
    (hdσ : ∀ t ∈ interior s, MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, F))
      (fun u ↦ TotalSpace.mk' F (E := (γ : ℝ → M) *ᵖ V) u (σ u)) t)
    (hdτ : ∀ t ∈ interior s, MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, F))
      (fun u ↦ TotalSpace.mk' F (E := (γ : ℝ → M) *ᵖ V) u (τ u)) t)
    (hD : ∀ᵐ t, t ∈ interior s → D.covDerivAlong γ σ t = D.covDerivAlong γ τ t)
    {a : ℝ} (ha : a ∈ s) (hinit : σ a = τ a) : ∀ t ∈ s, σ t = τ t := by
  have := ContMDiffVectorBundle.pullback_of_contMDiff (F := F) (V := V) γ.contMDiff
  simp only [covDerivAlong_eq_pullback] at hD
  exact (D.pullback γ).eqOn_of_covariantDerivative_eq hs hcσ hcτ hdσ hdτ hD ha hinit

end Curve

end CovariantDerivative
