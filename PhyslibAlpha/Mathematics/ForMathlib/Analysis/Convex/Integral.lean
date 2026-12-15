/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convex.Integral

/-!
# Weighted averages in a closed convex set

Jensen's membership `Convex.integral_mem` for a weight: if `f ≥ 0` has integral `1` and `g` lies in
a closed convex set wherever `f ≠ 0`, then `∫ f • g` lies in it (`Convex.integral_smul_mem`).

## i. Overview

It is
`Convex.integral_mem` for the probability measure `μ.withDensity f`.

**Implementation notes**

Completeness is needed: in an incomplete space the Bochner integral is the junk `0`, which a Dirac
mass and a constant `g = v ≠ 0` put outside `{v}`.

## ii. Key results

* `Convex.integral_smul_mem`

## iii. Table of contents

- A. Weighted averages in a closed convex set

## iv. References

* `Mathlib.Analysis.Convex.Integral`
-/

/-!
## A. Weighted averages in a closed convex set
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

/-- Weighted Jensen membership: a closed convex set contains every `f`-weighted average of a
map into it, for a nonnegative weight `f` of integral `1`. -/
lemma Convex.integral_smul_mem {α E : Type*} {m0 : MeasurableSpace α} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure α} {s : Set E} {f : α → ℝ} {g : α → E}
    (hs : Convex ℝ s) (hsc : IsClosed s) (hf : 0 ≤ᵐ[μ] f) (hf1 : ∫ x, f x ∂μ = 1)
    (hg : ∀ᵐ x ∂μ, f x ≠ 0 → g x ∈ s) (hfg : Integrable (fun x ↦ f x • g x) μ) :
    ∫ x, f x • g x ∂μ ∈ s := by
  have hm : AEMeasurable (fun x ↦ (f x).toNNReal) μ :=
    (integrable_of_integral_eq_one hf1).aemeasurable.real_toNNReal
  have he : (fun x ↦ (f x).toNNReal • g x) =ᵐ[μ] fun x ↦ f x • g x :=
    hf.mono fun x hx ↦ by simp [NNReal.smul_def, Real.coe_toNNReal _ hx]
  have : IsProbabilityMeasure (μ.withDensity fun x ↦ ((f x).toNNReal : ℝ≥0∞)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hf1) hf).symm.trans
      (by rw [hf1, ENNReal.ofReal_one])⟩
  rw [← integral_congr_ae he, ← integral_withDensity_eq_integral_smul₀ hm]
  exact hs.integral_mem hsc ((ae_withDensity_iff' hm.coe_nnreal_ennreal).2
    (hg.mono fun x hx h0 ↦ hx fun h ↦ h0 (by simp [h])))
    ((integrable_withDensity_iff_integrable_smul₀ hm).2 (hfg.congr he.symm))
