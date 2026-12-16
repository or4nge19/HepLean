/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.ClassicalFieldTheory.GreenOperator.Uniqueness
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.BumpFunction

/-!

# Green operators on manifolds with corners

## i. Overview

A finite chart cover supplies compact truncations of past-compact fields. The same
construction splits a spacelike-compact field into future and past parts. The cutoff
only needs to equal one near the compact overlap of the two causal sets.
Neither a time function nor a global partition of unity is required.

## ii. Key results

* `GreenOperator.PastLocalization.ofManifold`
* `compactFields.exists_eventuallyEq`
* `GreenOperator.GreenOperators.causalGreen_exactSequence_of_manifold`

## iii. Table of contents

- A. Compact truncations
- B. Localization
- C. The exact sequence

## iv. References

* `PhyslibAlpha.ClassicalFieldTheory.GreenOperator.Uniqueness`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.BumpFunction`
-/

@[expose] public noncomputable section

open Filter GreenOperator
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-!
## A. Compact truncations
-/

variable [FiniteDimensional ℝ E] [T2Space M] {r : ℕ∞ω} [IsManifold I r M]
  {𝕜 V : Type*} [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V] [MulActionWithZero ℝ V]
  {S : Submodule 𝕜 (M → V)} {P : LocalOperator S} {C : CausalRelation M}
  (hr : r ≤ ∞) (hlocal : IsLocalFieldSpace S)
  (hmul : ∀ χ : M → ℝ, ContMDiff I 𝓘(ℝ) r χ → HasCompactSupport χ →
    ∀ u : S, (fun x ↦ χ x • u.val x) ∈ S)

include hr hmul in
/-- An admissible field can be replaced by a compact field near any set meeting its
support in a compact set. The observation set itself need not be compact. -/
lemma compactFields.exists_eventuallyEq (u : S) (A : Set M)
    (hA : IsCompact (tsupport (u : M → V) ∩ A)) :
    ∃ a : compactFields S, ∀ x ∈ A, (a.val : M → V) =ᶠ[𝓝 x] (u : M → V) := by
  obtain ⟨χ, hχ, hc, hone⟩ := hA.exists_contMDiff_one_nhds I hr
  refine ⟨⟨⟨fun x ↦ χ x • u.val x, hmul χ hχ hc u⟩,
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)⟩, ?_⟩
  intro x hx
  by_cases hs : x ∈ tsupport (u : M → V)
  · filter_upwards [hone x ⟨hs, hx⟩] with y hy
    exact (congrArg (fun c : ℝ ↦ c • u.val y) hy).trans (one_smul ℝ _)
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
    exact (congrArg (χ y • ·) hy).trans ((smul_zero _).trans hy.symm)

/-!
## B. Localization
-/

namespace GreenOperator.PastLocalization

/-- Local fields stable under compactly supported scalar cutoffs admit past localization
for every causal relation, including the reversed relation. -/
def ofManifold (hr : r ≤ ∞) (hlocal : IsLocalFieldSpace S)
    (hmul : ∀ χ : M → ℝ, ContMDiff I 𝓘(ℝ) r χ → HasCompactSupport χ →
      ∀ u : S, (fun x ↦ χ x • u.val x) ∈ S) : PastLocalization C P := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  choose cut hcut using fun (f : P.pastCompactFields C) K hK ↦
    compactFields.exists_eventuallyEq hr hmul f.val _ (f.property K hK)
  exact ofTruncation hlocal cut hcut

end GreenOperator.PastLocalization

/-!
## C. The exact sequence
-/

include hr hlocal hmul in
/-- Given compact-source Green operators and compact causal diamonds, local gluing and
stability under compactly supported multipliers imply exactness on a manifold with corners. -/
lemma GreenOperator.GreenOperators.causalGreen_exactSequence_of_manifold
    (G : GreenOperators C P) (hC : C.HasCompactCausalDiamonds) :
    Function.Injective P.compactOperator ∧
      Function.Exact P.compactOperator G.toSpacelikeCompact ∧
      Function.Exact G.toSpacelikeCompact (P.spacelikeCompactOperator C) ∧
      Function.Surjective (P.spacelikeCompactOperator C) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  exact G.causalGreen_exactSequence (PastLocalization.ofManifold hr hlocal hmul)
    (PastLocalization.ofManifold hr hlocal hmul) hC
    (hlocal.hasCausalCutoffs (compactFields.exists_eventuallyEq hr hmul) hC)
