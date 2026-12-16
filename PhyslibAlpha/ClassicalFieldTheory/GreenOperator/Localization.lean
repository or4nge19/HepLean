/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import PhyslibAlpha.ClassicalFieldTheory.GreenOperator.CausalPropagator

/-!

# Localization and extension of retarded responses

A past compact source is cut off to compact pieces.

## i. Overview

The response germ at each event depends only on the source germs at its predecessors.
Truncations can be arbitrary away from the relevant causal past. Compact diamonds
put the response in the past-compact field space and give the compact overlap needed
to split spacelike-compact fields.

## ii. Key results

- `PastLocalization` : The geometric and cutoff data for localizing past-compact sections to compact
  test sections.
- `sourceAt` : Each source has a compact truncation adapted to the observation event.
- `retardedValue` : The pointwise retarded response obtained from observation-adapted compact
  truncations.
- `retardedSection` : The glued retarded field as an admissible section.
- `retardedExtension` : The two-sided linear Green extension to all past-compact sources.
- `truncationRadius` : A positive ball radius enclosing the relevant compact part of the source.
- `truncationBump` : A smooth compact bump equal to one near the relevant source intersection.
- `bumpTruncate` : A bump truncation is a compact admissible source, not an assumed larger-support
  solution.

## iii. Table of contents

- A. Causal splitting and compact localization of past-compact sources
- B. Constructing Green extensions by local compact truncation
- C. Compact source localization by smooth bump functions

## iv. References

None.

## A. Causal splitting and compact localization of past-compact sources

- `IsLocalFieldSpace.hasCausalCutoffs` glues two fields near their compact overlap.

- `PastLocalization` : The geometric and cutoff data for localizing past-compact sections to compact
  test sections.
- `sourceAt` : Each source has a compact truncation adapted to the observation event.
- `retardedValue` : The pointwise retarded response obtained from observation-adapted compact
  truncations.

Lemmas: `mem_past_bound`, `sourceAt_agrees`, `predecessor_mem_past_bound`,
`ofTruncation`, `retardedValue_eq_on_past_bound`, `retardedValue_eq`, `retardedValue_eventuallyEq`,
`retardedValue_mem`,
`homogeneous_eq_zero`, `pastCompactOperator_injective`.

## B. Constructing Green extensions by local compact truncation

- `retardedSection` : The glued retarded field as an admissible section.
- `retardedExtension` : The two-sided linear Green extension to all past-compact sources.

Lemmas: `retardedSection_solves`, `retardedValue_support`, `retardedSection_support`,
`retardedSection_mem_pastCompactFields`, `pastCompactOperator_surjective`,
`retardedExtension_solves`, `retardedExtension_eq_section`, `retardedExtension_support`,
`pastCompact_unique`, `futureSupportedOperator_injective` and more.

## C. Compact source localization by smooth bump functions

- `truncationRadius` : A positive ball radius enclosing the relevant compact part of the source.
- `truncationBump` : A smooth compact bump equal to one near the relevant source intersection.
- `bumpTruncate` : A bump truncation is a compact admissible source, not an assumed larger-support
  solution.
- `ofBumpFunctions` : Construct local truncations for any causal relation from bump stability
  and local gluing.

Lemmas: `truncationRadius_pos`, `mem_truncation_ball`, `bumpTruncate_support`,
`bumpTruncate_agrees`.

-/

@[expose] public section

noncomputable section

open scoped Topology
open CausalRelation LocalOperator Topology

section

variable {𝕜 M V : Type*} [Ring 𝕜] [TopologicalSpace M] [AddCommGroup V] [Module 𝕜 V]
  {S : Submodule 𝕜 (M → V)} {C : CausalRelation M} {P : LocalOperator S}

/-- Glue the original field on the future to a compact truncation on the past.
The two representatives agree near the compact overlap and off the causal hull. -/
lemma IsLocalFieldSpace.hasCausalCutoffs [CompactlyCoherentSpace M] [T2Space M]
    (hlocal : IsLocalFieldSpace S)
    (hcut : ∀ (u : S) (A : Set M), IsCompact (tsupport (u : M → V) ∩ A) →
      ∃ a : compactFields S, ∀ x ∈ A, (a.val : M → V) =ᶠ[𝓝 x] (u : M → V))
    (hC : C.HasCompactCausalDiamonds) : P.HasCausalCutoffs C := by
  classical
  intro u
  obtain ⟨K, hK, hu⟩ := u.property
  obtain ⟨a, ha⟩ := hcut u.val ((C.causalFuture K ∩ C.causalPast K) ∪
      (tsupport u.val.val)ᶜ) (by
    rw [Set.inter_union_distrib_left, Set.inter_compl_self, Set.union_empty]
    exact (hC K K hK hK).inter_left (isClosed_tsupport _))
  have hf := CausalRelation.HasCompactCausalDiamonds.isClosed_causalFuture C hC hK
  have hp : IsClosed (C.causalPast K) :=
    CausalRelation.HasCompactCausalDiamonds.isClosed_causalFuture C.reverse
      (CausalRelation.HasCompactCausalDiamonds.reverse C hC) hK
  let w := fun x ↦ if x ∈ C.causalFuture K then u.val.val x else a.val.val x
  have hagree : ∀ x ∉ C.causalPast K, w =ᶠ[𝓝 x] u.val.val := by
    intro x hx
    filter_upwards [hp.isOpen_compl.mem_nhds hx] with y hy
    by_cases h : y ∈ C.causalFuture K
    · exact ite_eq_left h
    exact (show w y = a.val.val y from ite_eq_right h).trans
      (ha y (Or.inr fun ht ↦ (hu ht).elim h hy)).eq_of_nhds
  have hw : w ∈ S := by
    apply hlocal
    intro x
    by_cases h : x ∈ C.causalFuture K
    · refine ⟨u.val, ?_⟩
      by_cases h' : x ∈ C.causalPast K
      · filter_upwards [ha x (Or.inl ⟨h, h'⟩)] with y hy
        exact if h : y ∈ C.causalFuture K then ite_eq_left h else
          (show w y = a.val.val y from ite_eq_right h).trans hy
      · exact hagree x h'
    refine ⟨a.val, ?_⟩
    filter_upwards [hf.isOpen_compl.mem_nhds h] with y hy using ite_eq_right hy
  let v : S := ⟨w, hw⟩
  refine ⟨⟨v, K ∪ tsupport a.val.val, hK.union a.property, ?_⟩,
    ⟨v - u.val, K, hK, ?_⟩, sub_sub_cancel _ _⟩
  · refine closure_minimal ?_
      (CausalRelation.HasCompactCausalDiamonds.isClosed_causalFuture C hC (hK.union a.property))
    intro x hx
    by_cases h : x ∈ C.causalFuture K
    · exact C.causalFuture_mono Set.subset_union_left h
    refine C.subset_causalFuture (Or.inr (subset_tsupport _ ?_))
    exact fun hz ↦ hx ((show w x = a.val.val x from ite_eq_right h).trans hz)
  · intro x hx
    by_contra h
    exact (notMem_tsupport_sub_iff_eventuallyEq.mpr (hagree x h)) hx

end

namespace GreenOperator

section
variable {𝕜 M V : Type*} [Ring 𝕜] [TopologicalSpace M] [AddCommGroup V] [Module 𝕜 V] {S : Submodule
    𝕜 (M → V)}

/-- The geometric and cutoff data for localizing past-compact sections to compact test sections. -/
structure PastLocalization (C : CausalRelation M) (P : LocalOperator S) where
  /-- Compact observation bounds whose causal pasts are neighborhoods. -/
  bound : M → Set M
  /-- Every observation bound is compact. -/
  bound_compact : ∀ x, IsCompact (bound x)
  /-- The causal past of an observation bound contains a neighborhood of the event. -/
  bound_neighborhood : ∀ x, C.causalPast (bound x) ∈ 𝓝 x
  /-- Admissible fields glue from local representatives. -/
  local_fields : IsLocalFieldSpace S
  /-- Compact source truncation near the causal past of a compact observation set. -/
  truncate : P.pastCompactFields C → (K : Set M) → IsCompact K → P.compactSources
  /-- Truncation agrees as germs with the source throughout that causal past. -/
  truncate_agrees : ∀ f K hK x, x ∈ C.causalPast K →
    ((truncate f K hK).val : M → V) =ᶠ[𝓝 x] (f.val : M → V)
end

end GreenOperator

namespace GreenOperator.PastLocalization

section
variable {𝕜 M V : Type*} [Ring 𝕜] [TopologicalSpace M] [AddCommGroup V] [Module 𝕜 V] {S : Submodule
    𝕜 (M → V)}
variable {C : CausalRelation M} {P : LocalOperator S} (L : PastLocalization C P)

/-- On a weakly locally compact space every compact neighborhood is already an
observation bound by reflexivity. It suffices to truncate the source on its causal past. -/
def ofTruncation [WeaklyLocallyCompactSpace M] (hlocal : IsLocalFieldSpace S)
    (cut : P.pastCompactFields C → (K : Set M) → IsCompact K → P.compactSources)
    (hcut : ∀ f K hK x, x ∈ C.causalPast K →
      ((cut f K hK).val : M → V) =ᶠ[𝓝 x] (f.val : M → V)) : PastLocalization C P where
  bound x := (exists_compact_mem_nhds x).choose
  bound_compact x := (exists_compact_mem_nhds x).choose_spec.1
  bound_neighborhood x := Filter.mem_of_superset (exists_compact_mem_nhds x).choose_spec.2
    C.subset_causalPast
  local_fields := hlocal
  truncate := cut
  truncate_agrees := hcut

lemma mem_past_bound (x : M) : x ∈ C.causalPast (L.bound x) :=
  mem_of_mem_nhds (L.bound_neighborhood x)

/-- Each source has a compact truncation adapted to the observation event. -/
def sourceAt (f : P.pastCompactFields C) (x : M) : P.compactSources :=
  L.truncate f (L.bound x) (L.bound_compact x)

lemma sourceAt_agrees (f : P.pastCompactFields C) (x : M) {y : M}
    (hy : y ∈ C.causalPast (L.bound x)) :
    ((L.sourceAt f x).val : M → V) =ᶠ[𝓝 y] (f.val : M → V) :=
  L.truncate_agrees f _ _ y hy

lemma predecessor_mem_past_bound {x y : M} (hyx : C.Precedes y x) :
    y ∈ C.causalPast (L.bound x) := by
  obtain ⟨z, hz, hxz⟩ := L.mem_past_bound x
  exact ⟨z, hz, C.trans hyx hxz⟩

/-- The pointwise retarded response obtained from observation-adapted compact truncations. -/
def retardedValue (G : RetardedGreenOperator C P) (f : P.pastCompactFields C) : M → V :=
  fun x => (G.toLinearMap (L.sourceAt f x) : M → V) x

/-- Retarded responses of different admissible truncations agree locally.
No limit or convergence of the truncation family is required. -/
lemma retardedValue_eq_on_past_bound (G : RetardedGreenOperator C P)
    (f : P.pastCompactFields C) (x : M) {y : M}
    (hy : y ∈ C.causalPast (L.bound x)) :
    L.retardedValue G f y = (G.toLinearMap (L.sourceAt f x) : M → V) y := by
  apply G.eq_of_local_truncations (L.sourceAt f y) (L.sourceAt f x) f.val
  · intro z hzy
    exact L.sourceAt_agrees f y (L.predecessor_mem_past_bound hzy)
  · intro z hzy
    obtain ⟨k, hk, hyk⟩ := hy
    exact L.sourceAt_agrees f x ⟨k, hk, C.trans hzy hyk⟩

/-- Near any event the response is an ordinary compact-source Green response. -/
lemma retardedValue_eventuallyEq (G : RetardedGreenOperator C P)
    (f : P.pastCompactFields C) (x : M) :
    L.retardedValue G f =ᶠ[𝓝 x] (G.toLinearMap (L.sourceAt f x) : M → V) := by
  filter_upwards [L.bound_neighborhood x] with y hy
  exact L.retardedValue_eq_on_past_bound G f x hy

/-- Agreement near each predecessor suffices for agreement near the observation event.
The two solutions can use unrelated choices of bounds and truncations. -/
lemma retardedValue_eventuallyEq_of_predecessors (L' : PastLocalization C P)
    (G : RetardedGreenOperator C P) (f g : P.pastCompactFields C) {x : M}
    (h : ∀ y, C.Precedes y x → (f.val : M → V) =ᶠ[𝓝 y] (g.val : M → V)) :
    L.retardedValue G f =ᶠ[𝓝 x] L'.retardedValue G g := by
  refine (L.retardedValue_eventuallyEq G f x).trans
    ((G.eventuallyEq_of_predecessors (L.sourceAt f x) (L'.sourceAt g x) ?_).trans
      (L'.retardedValue_eventuallyEq G g x).symm)
  intro y hy
  exact (L.sourceAt_agrees f x (L.predecessor_mem_past_bound hy)).trans
    ((h y hy).trans (L'.sourceAt_agrees g x (L'.predecessor_mem_past_bound hy)).symm)

/-- The glued response is independent of every localization choice. -/
lemma retardedValue_eq (L' : PastLocalization C P) (G : RetardedGreenOperator C P)
    (f : P.pastCompactFields C) : L.retardedValue G f = L'.retardedValue G f :=
  funext fun x ↦ (L.retardedValue_eventuallyEq_of_predecessors L' G f f (x := x)
    fun _ _ ↦ Filter.EventuallyEq.rfl).eq_of_nhds

/-- The pointwise construction is admissible by local gluing. -/
lemma retardedValue_mem (G : RetardedGreenOperator C P) (f : P.pastCompactFields C) :
    L.retardedValue G f ∈ S :=
  L.local_fields _ (fun x => ⟨G.toLinearMap (L.sourceAt f x), L.retardedValue_eventuallyEq G f x⟩)

include L in
/-- A past-compact homogeneous field vanishes, proved from compact Green identities and cutoffs. -/
lemma homogeneous_eq_zero (G : RetardedGreenOperator C P) (u : P.pastCompactFields C)
    (hPu : P.operator u.val = 0) : u.val = 0 := by
  apply Subtype.ext
  funext x
  let a := L.sourceAt u x
  have hzero : (G.toLinearMap (P.compactOperator a) : M → V) x = 0 := by
    apply G.eq_zero_of_no_causal_source
    intro y hyx
    have hagree := L.sourceAt_agrees u x (L.predecessor_mem_past_bound hyx)
    have hPagree := P.operator_eventuallyEq hagree
    rw [hPu] at hPagree
    exact notMem_tsupport_iff_eventuallyEq.mpr hPagree
  rw [G.comp_operator] at hzero
  have hagree := L.sourceAt_agrees u x (L.mem_past_bound x)
  exact hagree.eq_of_nhds.symm.trans hzero

include L in
/-- One-sided uniqueness is a consequence of local compact truncation and the compact Green
inverse. -/
lemma pastCompactOperator_injective (G : RetardedGreenOperator C P) :
    Function.Injective (P.pastCompactOperator C) := by
  intro u v huv
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply L.homogeneous_eq_zero G (u - v)
  change P.operator (u.val - v.val) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg Subtype.val huv)
end

section
variable {𝕜 M V : Type*} [Ring 𝕜] [TopologicalSpace M] [AddCommGroup V] [Module 𝕜 V] {S : Submodule
    𝕜 (M → V)} {C : CausalRelation M} {P : LocalOperator S} (L : PastLocalization C P) (G :
    RetardedGreenOperator C P)

/-- The glued retarded field as an admissible section. -/
def retardedSection (f : P.pastCompactFields C) : S :=
  ⟨L.retardedValue G f, L.retardedValue_mem G f⟩

/-- The glued field solves the full past-compact source equation. -/
lemma retardedSection_solves (f : P.pastCompactFields C) :
    P.operator (L.retardedSection G f) = f.val := by
  apply Subtype.ext
  funext x
  have hlocal := P.operator_eq_of_eventuallyEq
    (u := L.retardedSection G f) (v := G.toLinearMap (L.sourceAt f x))
    (L.retardedValue_eventuallyEq G f x)
  have hsolve := congrArg (fun u : S => (u : M → V) x) (G.solves (L.sourceAt f x))
  exact hlocal.trans (hsolve.trans (L.sourceAt_agrees f x (L.mem_past_bound x)).eq_of_nhds)

/-- The support of the glued response is causal. At `x` the response agrees locally with
the response to a single truncation. Any source point witnessing the latter support must
precede `x`, where the truncation agrees locally with the original field. -/
lemma retardedSection_support (f : P.pastCompactFields C) :
    tsupport (L.retardedSection G f : M → V) ⊆ C.causalFuture (tsupport (f.val : M → V)) := by
  intro x hx
  have hresp : x ∈ tsupport (G.toLinearMap (L.sourceAt f x) : M → V) := by
    by_contra h
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      ((L.retardedValue_eventuallyEq G f x).trans (notMem_tsupport_iff_eventuallyEq.mp h))) hx
  obtain ⟨y, hy, hyx⟩ := G.support _ hresp
  refine ⟨y, ?_, hyx⟩
  by_contra h
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    ((L.sourceAt_agrees f x (L.predecessor_mem_past_bound hyx)).trans
      (notMem_tsupport_iff_eventuallyEq.mp h))) hy

/-- Pointwise support of the glued response lies in the future of the source. -/
lemma retardedValue_support (f : P.pastCompactFields C) :
    Function.support (L.retardedValue G f) ⊆ C.causalFuture (tsupport (f.val : M → V)) :=
  (subset_tsupport _).trans (L.retardedSection_support G f)

/-- Causal support and compact diamonds put the constructed response in the full past-compact
class. -/
lemma retardedSection_mem_pastCompactFields (hC : C.HasCompactCausalDiamonds)
    (f : P.pastCompactFields C) : L.retardedSection G f ∈ P.pastCompactFields C :=
  IsPastCompact.mono C
    (IsPastCompact.causalFuture C hC f.property)
    (isClosed_tsupport _) (L.retardedSection_support G f)

include L G in
/-- Existence on the larger support class is constructed from local compact responses. -/
lemma pastCompactOperator_surjective (hC : C.HasCompactCausalDiamonds) :
    Function.Surjective (P.pastCompactOperator C) := by
  intro f
  exact ⟨⟨L.retardedSection G f, L.retardedSection_mem_pastCompactFields G hC f⟩,
    Subtype.ext (L.retardedSection_solves G f)⟩

/-- The two-sided linear Green extension to all past-compact sources. -/
noncomputable def retardedExtension (hC : C.HasCompactCausalDiamonds) :
    P.pastCompactFields C ≃ₗ[𝕜] P.pastCompactFields C :=
  (LinearEquiv.ofBijective (P.pastCompactOperator C)
    ⟨L.pastCompactOperator_injective G, L.pastCompactOperator_surjective G hC⟩).symm

/-- The constructed extension solves the source equation. -/
lemma retardedExtension_solves (hC : C.HasCompactCausalDiamonds) (f : P.pastCompactFields C) :
    P.pastCompactOperator C (L.retardedExtension G hC f) = f :=
  (LinearEquiv.ofBijective (P.pastCompactOperator C)
    ⟨L.pastCompactOperator_injective G, L.pastCompactOperator_surjective G hC⟩).apply_symm_apply f

/-- The abstract linear inverse equals the explicitly glued local response. -/
lemma retardedExtension_eq_section (hC : C.HasCompactCausalDiamonds)
    (f : P.pastCompactFields C) :
    (L.retardedExtension G hC f).val = L.retardedSection G f := by
  have heq : L.retardedExtension G hC f =
      ⟨L.retardedSection G f, L.retardedSection_mem_pastCompactFields G hC f⟩ := by
    apply L.pastCompactOperator_injective G
    exact (L.retardedExtension_solves G hC f).trans
      (Subtype.ext (L.retardedSection_solves G f)).symm
  exact congrArg Subtype.val heq

/-- The full past-compact extension retains the sharp causal support bound. -/
lemma retardedExtension_support (hC : C.HasCompactCausalDiamonds) (f : P.pastCompactFields C) :
    tsupport ((L.retardedExtension G hC f).val : M → V) ⊆
      C.causalFuture (tsupport (f.val : M → V)) := by
  rw [L.retardedExtension_eq_section G hC f]
  exact L.retardedSection_support G f

include L G in
/-- Uniqueness for admissible fields in the full past-compact class. -/
lemma pastCompact_unique {u v : S}
    (hu : u ∈ P.pastCompactFields C) (hv : v ∈ P.pastCompactFields C)
    (heq : P.operator u = P.operator v) : u = v := by
  have h : (⟨u, hu⟩ : P.pastCompactFields C) = ⟨v, hv⟩ :=
    L.pastCompactOperator_injective G (Subtype.ext heq)
  exact congrArg Subtype.val h

include L G in
/-- A past-compact source admits a unique solution with sharp retarded support.
The support bound alone puts every competing solution in the uniqueness class. -/
lemma existsUnique_retardedSolution (hC : C.HasCompactCausalDiamonds)
    (f : P.pastCompactFields C) :
    ∃! u : S, P.operator u = f.val ∧
      tsupport (u : M → V) ⊆ C.causalFuture (tsupport (f.val : M → V)) := by
  refine ⟨L.retardedSection G f, ⟨L.retardedSection_solves G f, L.retardedSection_support G f⟩,
    fun u hu ↦ ?_⟩
  exact L.pastCompact_unique G
    (IsPastCompact.mono C (IsPastCompact.causalFuture C hC f.property) (isClosed_tsupport _) hu.2)
    (L.retardedSection_mem_pastCompactFields G hC f)
    (hu.1.trans (L.retardedSection_solves G f).symm)

include L G in
/-- One-sided uniqueness on compactly generated future support is now a theorem. -/
lemma futureSupportedOperator_injective (hC : C.HasCompactCausalDiamonds) :
    Function.Injective (P.futureSupportedOperator C) := by
  intro u v huv
  apply Subtype.ext
  apply L.pastCompact_unique G
    (P.futureSupportedFields_le_pastCompactFields C hC u.property)
    (P.futureSupportedFields_le_pastCompactFields C hC v.property)
  exact congrArg Subtype.val huv

/-- The extension preserves support in the future of any one compact source bound. -/
lemma retardedExtension_mem_futureSupportedFields (hC : C.HasCompactCausalDiamonds)
    (f : P.futureSupportedFields C) :
    (L.retardedExtension G hC
      ⟨f.val, P.futureSupportedFields_le_pastCompactFields C hC f.property⟩).val ∈
      P.futureSupportedFields C := by
  obtain ⟨K, hK, hfK⟩ := f.property
  refine ⟨K, hK, ?_⟩
  have hs := (L.retardedExtension_support G hC
    ⟨f.val, P.futureSupportedFields_le_pastCompactFields C hC f.property⟩).trans
    (C.causalFuture_mono hfK)
  simpa only [C.causalFuture_idem] using hs

include L G in
/-- Solvability on compactly generated future support is proved by restricting the constructed
past-compact extension. It is not an additional existence assumption. -/
lemma futureSupportedOperator_surjective (hC : C.HasCompactCausalDiamonds) :
    Function.Surjective (P.futureSupportedOperator C) := by
  intro f
  let fp : P.pastCompactFields C :=
    ⟨f.val, P.futureSupportedFields_le_pastCompactFields C hC f.property⟩
  have hs : P.operator (L.retardedExtension G hC fp).val = f.val :=
    congrArg (fun u : P.pastCompactFields C => u.val) (L.retardedExtension_solves G hC fp)
  exact ⟨⟨(L.retardedExtension G hC fp).val,
    L.retardedExtension_mem_futureSupportedFields G hC f⟩, Subtype.ext hs⟩
end

section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup V] [Module ℝ V] {S : Submodule ℝ (E → V)} {P : LocalOperator S} {C :
    CausalRelation E} (hmul : ∀ (b : ContDiffBump (0 : E)) (u : S), (fun x => b x • u.val x) ∈ S)

/-- A positive ball radius enclosing the relevant compact part of the source. -/
def truncationRadius (f : P.pastCompactFields C) (K : Set E) (hK : IsCompact K) : ℝ :=
  Classical.choose ((f.property K hK).isBounded.exists_pos_norm_lt)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma truncationRadius_pos (f : P.pastCompactFields C) (K : Set E) (hK : IsCompact K) :
    0 < truncationRadius f K hK :=
  (Classical.choose_spec ((f.property K hK).isBounded.exists_pos_norm_lt)).1

/-- A smooth compact bump equal to one near the relevant source intersection. -/
def truncationBump (f : P.pastCompactFields C) (K : Set E) (hK : IsCompact K) :
    ContDiffBump (0 : E) where
  rIn := truncationRadius f K hK
  rOut := truncationRadius f K hK + 1
  rIn_pos := truncationRadius_pos f K hK
  rIn_lt_rOut := lt_add_one _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma mem_truncation_ball (f : P.pastCompactFields C) (K : Set E) (hK : IsCompact K)
    {x : E} (hx : x ∈ tsupport (f.val : E → V)) (hp : x ∈ C.causalPast K) :
    x ∈ Metric.ball (0 : E) (truncationBump f K hK).rIn := by
  rw [Metric.mem_ball, dist_zero_right]
  exact (Classical.choose_spec ((f.property K hK).isBounded.exists_pos_norm_lt)).2 x ⟨hx, hp⟩

/-- A bump truncation is a compact admissible source, not an assumed larger-support solution. -/
def bumpTruncate (f : P.pastCompactFields C) (K : Set E) (hK : IsCompact K) :
    P.compactSources :=
  ⟨⟨fun x => truncationBump f K hK x • (f.val : E → V) x,
    hmul (truncationBump f K hK) f.val⟩,
    (truncationBump f K hK).hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_smul_subset_left _ _)⟩

/-- Truncating by multiplication introduces no support outside the source. -/
lemma bumpTruncate_support (f : P.pastCompactFields C) (K : Set E) (hK : IsCompact K) :
    tsupport ((bumpTruncate hmul f K hK).val : E → V) ⊆ tsupport (f.val : E → V) :=
  tsupport_smul_subset_right _ _

/-- The truncation agrees as germs on the entire causal past of the observation set. -/
lemma bumpTruncate_agrees (f : P.pastCompactFields C) (K : Set E) (hK : IsCompact K)
    (x : E) (hx : x ∈ C.causalPast K) :
    ((bumpTruncate hmul f K hK).val : E → V) =ᶠ[𝓝 x] (f.val : E → V) := by
  by_cases hs : x ∈ tsupport (f.val : E → V)
  · have hb := (truncationBump f K hK).eventuallyEq_one_of_mem_ball
      (mem_truncation_ball f K hK hs hx)
    filter_upwards [hb] with y hy
    change truncationBump f K hK y • (f.val : E → V) y = _
    rw [hy]
    exact one_smul ℝ _
  · have hf := notMem_tsupport_iff_eventuallyEq.mp hs
    filter_upwards [hf] with y hy
    change truncationBump f K hK y • (f.val : E → V) y = _
    rw [hy]
    exact smul_zero _

/-- Smooth bump stability and local gluing suffice for every causal relation on a
finite-dimensional normed space. -/
def ofBumpFunctions (hlocal : IsLocalFieldSpace S) : PastLocalization C P :=
  ofTruncation hlocal (bumpTruncate hmul) (bumpTruncate_agrees hmul)
end

end GreenOperator.PastLocalization
