/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.ClassicalFieldTheory.GreenOperator.Manifold
public import PhyslibAlpha.Relativity.Causality.LightCone
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Fields

/-!

# Smooth spacetime fields as Green operator input

## i. Overview

Compactly supported smooth multipliers give localization and a causal splitting.
The temporal estimates also control the explicit smooth transition in the time coordinate.

## ii. Key results

- `pastLocalization` : Retarded localization for every admissible field space with local gluing and
  bump stability.
- `futureLocalization` : Advanced localization uses the same field hypotheses and the reversed
  verified causal geometry.
- `smoothPastLocalization` : All past-compact smooth fields admit the compact truncations required
  by the general theory.
- `smoothFutureLocalization` : The same analytic field class supplies advanced localization after
  causal reversal.

## iii. Table of contents

- A. Localization of admissible fields in Minkowski spacetime
- B. Localization of smooth spacetime fields
- C. Temporal cutoffs of spacelike-compact smooth fields

## iv. References

None.

## A. Localization of admissible fields in Minkowski spacetime

- `pastLocalization` : Retarded localization for every admissible field space with local gluing and
  bump stability.
- `futureLocalization` : Advanced localization uses the same field hypotheses and the reversed
  verified causal geometry.

## B. Localization of smooth spacetime fields

- `smoothPastLocalization` : All past-compact smooth fields admit the compact truncations required
  by the general theory.
- `smoothFutureLocalization` : The same analytic field class supplies advanced localization after
  causal reversal.

Lemmas: `smoothFields_bumpStable`.

## C. Temporal cutoffs of spacelike-compact smooth fields

Lemmas: `isCompact_causalPast_inter`, `isCompact_causalFuture_inter`, `tsupport_cutoff_subset`,
`tsupport_cutoff_sub_subset`, `smoothHasCausalCutoffs`.

-/

@[expose] public section

noncomputable section

open scoped ContDiff Manifold
open CausalRelation Minkowski Lorentz.Vector Topology

namespace GreenOperator.Minkowski

section
variable {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] {S : Submodule ℝ (SpaceTime d → V)} {P :
    LocalOperator S}

/-- Retarded localization for every admissible field space with local gluing and bump stability. -/
def pastLocalization (hlocal : IsLocalFieldSpace S)
    (hmul : ∀ (b : ContDiffBump (0 : SpaceTime d)) (u : S), (fun x => b x • u.val x) ∈ S) :
    PastLocalization (causalRelation d) P :=
  PastLocalization.ofBumpFunctions hmul hlocal

/-- Advanced localization uses the same field hypotheses and the reversed verified causal
geometry. -/
def futureLocalization (hlocal : IsLocalFieldSpace S)
    (hmul : ∀ (b : ContDiffBump (0 : SpaceTime d)) (u : S), (fun x => b x • u.val x) ∈ S) :
    PastLocalization (causalRelation d).reverse P :=
  PastLocalization.ofBumpFunctions hmul hlocal
end

section
variable {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Smooth scalar multiplication preserves smooth fields. -/
lemma smoothFields_smul (χ : SpaceTime d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (u : smoothFields d V) : (fun x ↦ χ x • u.val x) ∈ smoothFields d V :=
  hχ.smul (smoothFields_contDiff u)

/-- Smooth scalar bump multiplication preserves the smooth admissible field space. -/
lemma smoothFields_bumpStable (b : ContDiffBump (0 : SpaceTime d)) (u : smoothFields d V) :
    (fun x => b x • u.val x) ∈ smoothFields d V :=
  smoothFields_smul b b.contDiff u

/-- All past-compact smooth fields admit the compact truncations required by the general theory. -/
def smoothPastLocalization (P : LocalOperator (smoothFields d V)) :
    PastLocalization (causalRelation d) P :=
  Minkowski.pastLocalization smoothFields_isLocal smoothFields_bumpStable

/-- The same analytic field class supplies advanced localization after causal reversal. -/
def smoothFutureLocalization (P : LocalOperator (smoothFields d V)) :
    PastLocalization (causalRelation d).reverse P :=
  Minkowski.futureLocalization smoothFields_isLocal smoothFields_bumpStable
end

section
variable {d : ℕ}

/-- The part of the causal past of a compact set with nonnegative time is compact. -/
lemma isCompact_causalPast_inter {K : Set (SpaceTime d)} (hK : IsCompact K) :
    IsCompact ((causalRelation d).causalPast K ∩ {x | 0 ≤ x.timeComponent}) := by
  simpa only [SpaceTime.time_val_toCoord_symm, SpeedOfLight.val_one, div_one, timeComponent]
    using isCompact_past_inter_time 1 hK ⟨0⟩

/-- The part of the causal future of a compact set with time at most one is compact. -/
lemma isCompact_causalFuture_inter {K : Set (SpaceTime d)} (hK : IsCompact K) :
    IsCompact ((causalRelation d).causalFuture K ∩ {x | x.timeComponent ≤ 1}) := by
  simpa only [SpaceTime.time_val_toCoord_symm, SpeedOfLight.val_one, div_one, timeComponent]
    using isCompact_future_inter_time 1 hK ⟨1⟩

end

section
variable {d : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma tsupport_cutoff_subset (u : SpaceTime d → V) :
    tsupport (fun x : SpaceTime d => Real.smoothTransition x.timeComponent • u x) ⊆
      {x | 0 ≤ x.timeComponent} ∩ tsupport u := by
  refine Set.subset_inter ?_ (tsupport_smul_subset_right _ _)
  refine (tsupport_smul_subset_left _ _).trans ?_
  refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const (temporalCLM d).continuous)
  by_contra h
  exact hx (Real.smoothTransition.zero_of_nonpos (not_le.1 h).le)

lemma tsupport_cutoff_sub_subset (u : SpaceTime d → V) :
    tsupport (fun x : SpaceTime d => (Real.smoothTransition x.timeComponent - 1) • u x) ⊆
      {x | x.timeComponent ≤ 1} ∩ tsupport u := by
  refine Set.subset_inter ?_ (tsupport_smul_subset_right _ _)
  refine (tsupport_smul_subset_left _ _).trans ?_
  refine closure_minimal (fun x hx => ?_) (isClosed_le (temporalCLM d).continuous continuous_const)
  by_contra h
  exact hx (by simp only [Real.smoothTransition.one_of_one_le (not_le.1 h).le, sub_self])

/-- The causal splitting follows from compact diamonds in every spatial dimension. -/
lemma smoothHasCausalCutoffs (P : LocalOperator (smoothFields d V)) :
    P.HasCausalCutoffs (causalRelation d) :=
  smoothFields_isLocal.hasCausalCutoffs
    (compactFields.exists_eventuallyEq (I := 𝓘(ℝ, SpaceTime d)) (r := ∞) le_rfl
      (fun χ hχ _ ↦ smoothFields_smul χ hχ.contDiff)) (hasCompactCausalDiamonds d)
end

end GreenOperator.Minkowski
