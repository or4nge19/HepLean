/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Metrizable.Uniformity
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.PushUp

/-!
# Cauchy hypersurfaces of cone structures

A *Cauchy hypersurface* (O'Neill, Definition 14.28) is a set met at exactly one parameter by every
timelike curve without past or future endpoint.

## i. Overview

This file proves its elementary theory, the
crossing theorems that push inextendible causal curves across it, and the strict causal criterion
of Sämann and Minguzzi, on cone structures of any regularity, on manifolds with corners.

The elementary theory asks one thing of the cone structure: every point lies on an inextendible
timelike curve (the hypothesis `hext`); the crossing theorems and the strict criterion ask only for
rays at the points they use. On a metrizable manifold this follows from nonempty
chronological pasts and futures (`ConeStructure.exists_isTimelikeCurveOn_univ`), with no timelike
vector field: the curve is a chain of timelike segments chosen greedily in a compatible metric.

* `ConeStructure.IsAcausal`: no causal curve joins two points of the set, or one to itself.
* `ConeStructure.IsCauchyHypersurface`: O'Neill's Cauchy hypersurfaces, with parameter uniqueness.

**Implementation notes**

Uniqueness is of the parameter, not of the point, so a closed timelike curve through `S` fails the
test (O'Neill's "met exactly once"). The two conventions are kept apart: the strict causal
criterion is stated as a hypothesis on causal curves, not as a second notion of Cauchy
hypersurface.

Plainness is essential to crossing, even for continuous cone structures: on the plane with the
cones `x' ≥ 0`, `t' ≥ √|t| x'` every time slice is a Cauchy hypersurface, and the causal line
`t = 0` never enters the chronological future of the slice `t = 1` (`Counterexample.Cauchy`).
Without inextendible timelike curves every set is a Cauchy hypersurface, closed or not.

That a Cauchy hypersurface is a topological hypersurface (the rest of Lemma 14.29) is not proved
here.

## ii. Key results

* `ConeStructure.exists_isTimelikeCurveOn_Ici`, `exists_isTimelikeCurveOn_Iic`,
  `exists_isTimelikeCurveOn_univ`: inextendible timelike rays and curves through every point of a
  metrizable manifold; the future ray needs only nonempty chronological futures.
* `ConeStructure.IsCausalCurveOn.exists_isCausalCurveOn_univ`,
  `ConeStructure.IsTimelikeCurveOn.exists_isTimelikeCurveOn_univ`: segments extend by rays at
  their ends to curves without endpoints; `ConeStructure.IsCausalCurveOn.exists_prefix`: a causal
  curve prefixed by a past timelike ray.
* `ConeStructure.IsCauchyHypersurface.isClosed_isAchronal`, `compl_eq`, `frontier_chronoFuture`,
  `frontier_chronoPast`: the first half of O'Neill's Lemma 14.29.
* `ConeStructure.eventually_mem_chronoFuture_of_forall_exists`,
  `eventually_mem_chronoPast_of_forall_exists`: **crossing** (O'Neill, Lemmas 14.29 and
  14.30 (1)), for every set met by all inextendible timelike curves; under causal plainness a
  future inextendible causal curve with one past timelike ray ending on it ends in `I⁺(S)`, and
  dually. `ConeStructure.IsCauchyHypersurface.eventually_mem_chronoFuture`,
  `eventually_mem_chronoPast` specialize them to Cauchy hypersurfaces.
* `ConeStructure.IsCauchyHypersurface.exists_mem_of_isCausalCurveOn`,
  `ConeStructure.isCauchyHypersurface_iff_forall_isCausalCurveOn`: the second half of Lemma 14.29;
  under plainness, Cauchy hypersurfaces are the achronal sets met by every inextendible causal
  curve.
* `ConeStructure.forall_existsUnique_iff`: the strict causal criterion (exactly one parameter on
  every inextendible causal curve) is acausality and the causal hitting property, without
  plainness, for sets whose points end and start inextendible causal rays;
  `eventually_mem_chronoFuture_of_forall_existsUnique`,
  `eventually_mem_chronoPast_of_forall_existsUnique`: crossing for it, without plainness, from
  timelike rays at the points of the curve;
  `forall_existsUnique_iff_isCauchyHypersurface_and_isAcausal`: under plainness it is an acausal
  Cauchy hypersurface.

The crossing theorems beat O'Neill's Lemmas 14.29–14.30, stated for smooth spacetimes, by asking
of the cone structure only causal plainness, metrizability and nonempty chronological pasts (for
the future crossing) or futures (for the past crossing).

## iii. Table of contents

- A. Cauchy hypersurfaces of cone structures
- B. Acausal sets
- C. Relations along curves
- D. Extension of segments
- E. The strict causal criterion
- F. Inextendible timelike curves
- G. Extension of timelike segments and prefixes of causal curves
- H. Uniqueness of crossings
- I. Cauchy hypersurfaces
- J. Crossing
- K. Crossing for the strict causal criterion

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 14: acausal sets, p. 415; Definition 14.28 and Lemmas 14.29–14.30, pp. 415–416.
* C. Sämann, *Global hyperbolicity for spacetimes with continuous metrics*, Ann. Henri Poincaré 17
  (2016), arXiv:1412.2408: Definition 5.1 and Lemmas 5.3–5.5, pp. 18–19.
* E. Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019) 1930001, arXiv:1709.06494: Definition 2.21, p. 51.
* P. T. Chruściel, J. D. E. Grant, *On Lorentzian causality with continuous metrics*, Classical
  Quantum Gravity 29 (2012), arXiv:1111.0400: causal bubbles, Example 1.11, pp. 11–12.
-/

/-!
## A. Cauchy hypersurfaces of cone structures
-/

@[expose] public section

noncomputable section

open Set Filter
open TopologicalSpace
open scoped Topology Manifold ContDiff


/-- In a pseudometric space, a nonempty set `A` has a point `y` whose distance from `x`, capped at
`1`, is at least half the capped distance from `x` of every point of `A`. -/
lemma exists_mem_forall_min_dist_le {X : Type*} [PseudoMetricSpace X] (x : X) {A : Set X}
    (hA : A.Nonempty) : ∃ y ∈ A, ∀ z ∈ A, min 1 (dist x z) ≤ 2 * min 1 (dist x y) := by
  have hbdd : BddAbove ((fun z ↦ min 1 (dist x z)) '' A) :=
    ⟨1, by rintro _ ⟨z, -, rfl⟩; exact min_le_left _ _⟩
  have hle : ∀ z ∈ A, min 1 (dist x z) ≤ sSup ((fun z ↦ min 1 (dist x z)) '' A) :=
    fun z hz ↦ le_csSup hbdd ⟨z, hz, rfl⟩
  rcases le_or_gt (sSup ((fun z ↦ min 1 (dist x z)) '' A)) 0 with h0 | h0
  · obtain ⟨y, hy⟩ := hA
    have hy0 : 0 ≤ min 1 (dist x y) := le_min zero_le_one dist_nonneg
    exact ⟨y, hy, fun z hz ↦ by linarith [hle z hz]⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hA.image _) (half_lt_self h0)
    exact ⟨y, hy, fun z hz ↦ by linarith [hle z hz]⟩

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (C : ConeStructure I M)
  {γ : ℝ → M} {s : Set ℝ} {a b : ℝ} {p q : M} {S T : Set M}

/-!
## B. Acausal sets
-/

/-- A set is *acausal* when no causal curve joins two of its points, or one of its points to
itself (O'Neill, p. 415: no causal curve meets it more than once). -/
def IsAcausal (S : Set M) : Prop := ∀ p ∈ S, ∀ q ∈ S, ¬ C.CausalPrec p q

lemma isAcausal_iff : C.IsAcausal S ↔ ∀ p ∈ S, ∀ q ∈ S, ¬ C.CausalPrec p q := Iff.rfl

/-- Acausality is Mathlib's antichain condition for `J`, together with the absence of causal loops
through the set. -/
lemma isAcausal_iff_isAntichain :
    C.IsAcausal S ↔ IsAntichain C.CausalLE S ∧ ∀ p ∈ S, ¬ C.CausalPrec p p := by
  refine ⟨fun h ↦ ⟨fun ⦃p⦄ hp ⦃q⦄ hq hpq hle ↦
      h p hp q hq ((C.causalLE_iff.1 hle).resolve_left hpq),
    fun p hp ↦ h p hp p hp⟩, fun ⟨h₁, h₂⟩ p hp q hq hpq ↦ ?_⟩
  rcases eq_or_ne p q with rfl | hne
  · exact h₂ p hp hpq
  · exact h₁ hp hq hne hpq.causalLE

@[simp]
lemma isAcausal_empty : C.IsAcausal ∅ := fun _ h ↦ h.elim

@[simp]
lemma isAcausal_singleton_iff : C.IsAcausal {p} ↔ ¬ C.CausalPrec p p :=
  ⟨fun h ↦ h p rfl p rfl, fun h _ hp _ hq ↦ by rw [hp, hq]; exact h⟩

@[simp]
lemma isAcausal_reverse_iff : C.reverse.IsAcausal S ↔ C.IsAcausal S :=
  ⟨fun h p hp q hq hpq ↦ h q hq p hp (C.reverse_causalPrec_iff.2 hpq),
    fun h p hp q hq hpq ↦ h q hq p hp (C.reverse_causalPrec_iff.1 hpq)⟩

@[simp]
lemma isAcausal_bot (S : Set M) : (⊥ : ConeStructure I M).IsAcausal S :=
  fun _ _ _ _ ↦ not_causalPrec_bot

variable {C}

lemma IsAcausal.mono (h : C.IsAcausal S) (hT : T ⊆ S) : C.IsAcausal T :=
  fun p hp q hq ↦ h p (hT hp) q (hT hq)

lemma IsAcausal.of_le {C' : ConeStructure I M} (h : C'.IsAcausal S) (hC : C ≤ C') :
    C.IsAcausal S :=
  fun p hp q hq hpq ↦ h p hp q hq (hpq.mono_cone hC)

lemma IsAcausal.reverse (h : C.IsAcausal S) : C.reverse.IsAcausal S :=
  (isAcausal_reverse_iff C).2 h

/-- A set acausal in the manifold is acausal in every open subset containing it. -/
lemma IsAcausal.restrict {U : TopologicalSpace.Opens M} {A : Set U}
    (h : C.IsAcausal (Subtype.val '' A)) : (C.restrict U).IsAcausal A :=
  fun p hp q hq hpq ↦ h p ⟨p, hp, rfl⟩ q ⟨q, hq, rfl⟩ hpq.of_restrict

/-!
## C. Relations along curves
-/

/-- A causal curve meets an acausal set at most once. -/
lemma IsAcausal.existsUnique (hS : C.IsAcausal S) (hγ : C.IsCausalCurveOn γ s)
    (h : ∃ t ∈ s, γ t ∈ S) : ∃! t, t ∈ s ∧ γ t ∈ S := by
  obtain ⟨t, hts, htS⟩ := h
  refine ⟨t, ⟨hts, htS⟩, fun t' ⟨ht's, ht'S⟩ ↦ ?_⟩
  rcases lt_trichotomy t' t with hlt | heq | hgt
  · exact absurd (hγ.causalPrec_of_lt ht's hts hlt) (hS _ ht'S _ htS)
  · exact heq
  · exact absurd (hγ.causalPrec_of_lt hts ht's hgt) (hS _ htS _ ht'S)

/-- The strict causal criterion passes to the time-reversed cones. -/
lemma reverse_forall_existsUnique
    (hS : ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ S) :
    ∀ γ : ℝ → M, ∀ s : Set ℝ, C.reverse.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ S := by
  intro γ s hγ hp hf
  have hγ' := hγ.comp_neg
  rw [reverse_reverse] at hγ'
  obtain ⟨t, ⟨hts, htS⟩, hu⟩ := hS _ _ hγ' (isPastInextendibleIn_comp_neg_iff.2 hf)
    (isFutureInextendibleIn_comp_neg_iff.2 hp)
  exact ⟨-t, ⟨hts, htS⟩, fun t' ⟨ht's, ht'S⟩ ↦ by
    rw [← hu (-t') ⟨by simpa using ht's, by simpa using ht'S⟩, neg_neg]⟩

/-!
## D. Extension of segments
-/

/-- A causal segment, with a past inextendible causal ray ending at its start and a future
inextendible causal ray starting at its end, extends to a causal curve without endpoints. -/
lemma IsCausalCurveOn.exists_isCausalCurveOn_univ (hγ : C.IsCausalCurveOn γ (Icc a b))
    (hab : a ≤ b)
    (hρ : ∃ ρ : ℝ → M, ρ 0 = γ a ∧ C.IsCausalCurveOn ρ (Iic 0) ∧ IsPastInextendibleOn ρ (Iic 0))
    (hσ : ∃ σ : ℝ → M, σ 0 = γ b ∧ C.IsCausalCurveOn σ (Ici 0) ∧ IsFutureInextendibleOn σ (Ici 0)) :
    ∃ γ' : ℝ → M, EqOn γ' γ (Icc a b) ∧ C.IsCausalCurveOn γ' univ ∧
      IsPastInextendibleOn γ' univ ∧ IsFutureInextendibleOn γ' univ := by
  obtain ⟨ρ, hρa, hρ, hρp⟩ := hρ
  obtain ⟨σ, hσb, hσ, hσf⟩ := hσ
  have eρ : (fun u : ℝ ↦ 1 * u + -a) ⁻¹' Iic 0 = Iic a := by
    ext u
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  have eσ : (fun u : ℝ ↦ 1 * u + -b) ⁻¹' Ici 0 = Ici b := by
    ext u
    simp only [mem_preimage, mem_Ici]
    constructor <;> intro h <;> linarith
  have hρ' := hρ.comp_mul_add_of_pos one_pos (-a)
  have hσ' := hσ.comp_mul_add_of_pos one_pos (-b)
  have hρp' := (isPastInextendibleIn_comp_mul_add_iff one_pos (b := -a)).2 hρp
  have hσf' := (isFutureInextendibleIn_comp_mul_add_iff one_pos (b := -b)).2 hσf
  rw [eρ] at hρ' hρp'
  rw [eσ] at hσ' hσf'
  have hρa' : ρ (1 * a + -a) = γ a := by rw [one_mul, add_neg_cancel, hρa]
  have hσb' : σ (1 * b + -b) = γ b := by rw [one_mul, add_neg_cancel, hσb]
  set γ₁ := (Iic b).piecewise γ fun u ↦ σ (1 * u + -b) with hγ₁
  have hT : Icc a b ∪ Ici b ⊆ Ici a := union_subset (fun u hu ↦ hu.1) fun u hu ↦ hab.trans hu
  have hγ₁a : ρ (1 * a + -a) = γ₁ a := by
    rw [hρa', hγ₁, piecewise_eq_of_mem _ _ _ (mem_Iic.2 hab)]
  have hU : Iic a ∪ (Icc a b ∪ Ici b) = univ := by
    refine eq_univ_of_forall fun u ↦ ?_
    rcases le_total u a with hua | hau
    · exact Or.inl hua
    rcases le_total u b with hub | hbu
    · exact Or.inr (Or.inl ⟨hau, hub⟩)
    · exact Or.inr (Or.inr hbu)
  have h₁ : C.IsCausalCurveOn γ₁ (Icc a b ∪ Ici b) :=
    hγ.piecewise hσ' (fun u hu ↦ hu.2) subset_rfl ⟨hab, le_rfl⟩ self_mem_Ici hσb'.symm
  refine ⟨(Iic a).piecewise (fun u ↦ ρ (1 * u + -a)) γ₁, fun u hu ↦ ?_, ?_, ?_, ?_⟩
  · rcases hu.1.eq_or_lt with rfl | hau
    · rw [piecewise_eq_of_mem _ _ _ (mem_Iic.2 le_rfl), hρa']
    · rw [piecewise_eq_of_notMem _ _ _ (notMem_Iic.2 hau), hγ₁, piecewise_eq_of_mem _ _ _ hu.2]
  · rw [← hU]
    exact hρ'.piecewise h₁ subset_rfl hT self_mem_Iic (Or.inl ⟨le_rfl, hab⟩) hγ₁a
  · rw [← hU]
    exact (isPastInextendibleIn_union_iff hT self_mem_Iic).2
      (hρp'.congr (piecewise_eqOn _ _ _).symm)
  · rw [← hU]
    refine (isFutureInextendibleIn_union_iff subset_rfl (Or.inl ⟨le_rfl, hab⟩)).2
      ((isFutureInextendibleIn_union_iff (s := Icc a b) (fun u hu ↦ hu.2) self_mem_Ici).2 ?_)
    exact (hσf'.congr (eqOn_piecewise_Iic hσb'.symm)).congr
      ((eqOn_piecewise_Iic hγ₁a).mono fun u hu ↦ hab.trans hu)

/-!
## E. The strict causal criterion
-/

/-- A set met at exactly one parameter by every inextendible causal curve is acausal, when its
points end past inextendible causal rays and start future inextendible ones: a causal segment
between two of its points, or a causal loop through one, extends to an inextendible causal curve
meeting it twice. -/
lemma isAcausal_of_forall_existsUnique
    (hρ : ∀ x ∈ S, ∃ ρ : ℝ → M, ρ 0 = x ∧ C.IsCausalCurveOn ρ (Iic 0) ∧
      IsPastInextendibleOn ρ (Iic 0))
    (hσ : ∀ x ∈ S, ∃ σ : ℝ → M, σ 0 = x ∧ C.IsCausalCurveOn σ (Ici 0) ∧
      IsFutureInextendibleOn σ (Ici 0))
    (hS : ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ S) : C.IsAcausal S := by
  rintro p hp q hq ⟨γ, hγ, rfl, rfl⟩
  obtain ⟨γ', hγ'γ, hγ', hp', hf'⟩ :=
    hγ.exists_isCausalCurveOn_univ zero_le_one (hρ _ hp) (hσ _ hq)
  obtain ⟨t, -, hu⟩ := hS γ' univ hγ' hp' hf'
  have h0 := hu 0 ⟨mem_univ _, by rw [hγ'γ ⟨le_rfl, zero_le_one⟩]; exact hp⟩
  have h1 := hu 1 ⟨mem_univ _, by rw [hγ'γ ⟨zero_le_one, le_rfl⟩]; exact hq⟩
  exact zero_ne_one (h0.trans h1.symm)

/-- **The strict causal criterion** (Sämann, Definition 5.1; Minguzzi, Definition 2.21): a set
whose points end and start inextendible causal rays is met at exactly one parameter by every
inextendible causal curve exactly when it is acausal and met by every such curve. No plainness
is assumed. -/
lemma forall_existsUnique_iff
    (hρ : ∀ x ∈ S, ∃ ρ : ℝ → M, ρ 0 = x ∧ C.IsCausalCurveOn ρ (Iic 0) ∧
      IsPastInextendibleOn ρ (Iic 0))
    (hσ : ∀ x ∈ S, ∃ σ : ℝ → M, σ 0 = x ∧ C.IsCausalCurveOn σ (Ici 0) ∧
      IsFutureInextendibleOn σ (Ici 0)) :
    (∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ S) ↔ C.IsAcausal S ∧
      ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
        IsFutureInextendibleOn γ s → ∃ t ∈ s, γ t ∈ S :=
  ⟨fun hS ↦ ⟨isAcausal_of_forall_existsUnique hρ hσ hS,
      fun γ s hγ hp hf ↦ (hS γ s hγ hp hf).exists⟩,
    fun h γ s hγ hp hf ↦ h.1.existsUnique hγ (h.2 γ s hγ hp hf)⟩

section Timelike

variable [IsManifold I 1 M]

/-- An acausal set is achronal. -/
lemma IsAcausal.isAchronal (h : C.IsAcausal S) : C.IsAchronal S :=
  fun p hp q hq hpq ↦ h p hp q hq hpq.causalPrec

/-- `p ≪ q` gives a point `r ≠ p` with `p ≪ r`: timelike curves do not pause. -/
lemma ChronoLT.exists_chronoLT_ne (h : C.ChronoLT p q) : ∃ r, C.ChronoLT p r ∧ r ≠ p := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  obtain ⟨t, ht, hne⟩ := hγ.isCausalCurveOn.exists_ne zero_lt_one
  exact ⟨γ t, hγ.chronoLT_of_lt ⟨le_rfl, zero_le_one⟩ ht
    (ht.1.lt_of_ne fun h ↦ hne (by rw [← h])), hne⟩


variable (C)

/-!
## F. Inextendible timelike curves
-/

/-- A `≪`-chain is sampled at the natural numbers by a timelike curve on `[0, ∞)`. -/
lemma exists_isTimelikeCurveOn_Ici_of_chronoLT {x : ℕ → M}
    (h : ∀ k, C.ChronoLT (x k) (x (k + 1))) :
    ∃ γ : ℝ → M, C.IsTimelikeCurveOn γ (Ici 0) ∧ ∀ k : ℕ, γ k = x k := by
  have h' : ∀ k, ∃ c : ℝ → M, C.IsTimelikeCurveOn c (Icc 0 1) ∧ c 0 = x k ∧ c 1 = x (k + 1) := h
  choose c hc hc0 hc1 using h'
  refine ⟨fun t ↦ c ⌊t⌋₊ (t - ⌊t⌋₊), IsTimelikeCurveOn.of_forall_nat fun k ↦ ?_,
    fun k ↦ by simp [hc0]⟩
  have hk := (hc k).comp_mul_add_of_pos one_pos (-k)
  have e : (fun t : ℝ ↦ 1 * t + -(k : ℝ)) ⁻¹' Icc 0 1 = Icc (k : ℝ) (k + 1) := by
    rw [preimage_mul_add_Icc one_pos]
    congr 1 <;> ring
  rw [e] at hk
  refine hk.congr fun t ht ↦ ?_
  rcases ht.2.eq_or_lt with rfl | hlt
  · have hfl : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by exact_mod_cast Nat.floor_natCast (k + 1)
    simp [hfl, hc0, hc1]
  · have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans ht.1)).2 ⟨ht.1, hlt⟩
    simp [hfl, sub_eq_add_neg]


/-- **Future timelike rays.** On a metrizable manifold where every point has a nonempty
chronological future, every point starts a future inextendible timelike curve. In a compatible
metric capped at `1`, each point of the chain is at least half as far from its predecessor as any
point of the chronological future of the predecessor: a limit `p` of the chain is then excluded by
any `y ≫ p`, `y ≠ p`. -/
lemma exists_isTimelikeCurveOn_Ici [MetrizableSpace M]
    (h : ∀ x : M, (C.chronoFuture {x}).Nonempty) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ C.IsTimelikeCurveOn γ (Ici 0) ∧ IsFutureInextendibleOn γ (Ici 0) := by
  let _i : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  choose next hnext hmax using fun y : M ↦ exists_mem_forall_min_dist_le y (h y)
  have hrel : ∀ k, C.ChronoLT (next^[k] x) (next^[k + 1] x) := fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact C.mem_chronoFuture_singleton.1 (hnext _)
  obtain ⟨γ, hγ, hγk⟩ := C.exists_isTimelikeCurveOn_Ici_of_chronoLT hrel
  refine ⟨γ, by simpa using hγk 0, hγ, isFutureInextendibleIn_of_seq (u := fun k : ℕ ↦ (k : ℝ))
    (fun k ↦ Nat.cast_nonneg k) tendsto_natCast_atTop_atTop fun p _ hp ↦ ?_⟩
  simp only [hγk] at hp
  obtain ⟨y', hy'⟩ := h p
  obtain ⟨y, hpy, hyp⟩ := (C.mem_chronoFuture_singleton.1 hy').exists_chronoLT_ne
  have hev : ∀ᶠ k in atTop, min 1 (dist (next^[k] x) y) ≤
      2 * min 1 (dist (next^[k] x) (next^[k + 1] x)) := by
    filter_upwards [hp.eventually ((C.isOpen_chronoPast {y}).mem_nhds
      (C.mem_chronoPast_singleton.2 hpy))] with k hk
    rw [Function.iterate_succ_apply']
    exact hmax _ y (C.mem_chronoFuture_singleton.2 (C.mem_chronoPast_singleton.1 hk))
  have hlim := le_of_tendsto_of_tendsto (tendsto_const_nhds.min (hp.dist tendsto_const_nhds))
    ((tendsto_const_nhds.min (hp.dist (hp.comp (tendsto_add_atTop_nat 1)))).const_mul 2) hev
  rw [dist_self, min_eq_right zero_le_one, mul_zero] at hlim
  exact absurd hlim (not_le.2 (lt_min one_pos (dist_pos.2 hyp.symm)))

/-- **Past timelike rays.** On a metrizable manifold where every point has a nonempty
chronological past, every point ends a past inextendible timelike curve. -/
lemma exists_isTimelikeCurveOn_Iic [MetrizableSpace M]
    (h : ∀ x : M, (C.chronoPast {x}).Nonempty) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ C.IsTimelikeCurveOn γ (Iic 0) ∧ IsPastInextendibleOn γ (Iic 0) := by
  obtain ⟨γ, h0, hγ, hi⟩ := C.reverse.exists_isTimelikeCurveOn_Ici
    (fun y ↦ by rw [reverse_chronoFuture]; exact h y) x
  have e : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext; simp
  refine ⟨fun t ↦ γ (-t), by simpa using h0, ?_, ?_⟩
  · have hγ' := hγ.comp_neg
    rw [reverse_reverse, e] at hγ'
    exact hγ'
  · rw [← e]
    exact isPastInextendibleIn_comp_neg_iff.2 hi

/-- **Inextendible timelike curves through every point** (the geometric minimum of Cauchy
theory): on a metrizable manifold where every point has nonempty chronological past and future,
every point lies on a timelike curve without past or future endpoint. -/
lemma exists_isTimelikeCurveOn_univ [MetrizableSpace M]
    (hT : ∀ x : M, (C.chronoPast {x}).Nonempty ∧ (C.chronoFuture {x}).Nonempty) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ C.IsTimelikeCurveOn γ univ ∧ IsPastInextendibleOn γ univ ∧
      IsFutureInextendibleOn γ univ := by
  obtain ⟨γ₁, h₁0, h₁, hi₁⟩ := C.exists_isTimelikeCurveOn_Iic (fun y ↦ (hT y).1) x
  obtain ⟨γ₂, h₂0, h₂, hi₂⟩ := C.exists_isTimelikeCurveOn_Ici (fun y ↦ (hT y).2) x
  have hU : Iic (0 : ℝ) ∪ Ici 0 = univ := Iic_union_Ici
  have hb : γ₁ 0 = γ₂ 0 := h₁0.trans h₂0.symm
  refine ⟨(Iic 0).piecewise γ₁ γ₂, by simp [h₁0], ?_, ?_, ?_⟩
  · rw [← hU]
    exact h₁.piecewise h₂ subset_rfl subset_rfl self_mem_Iic self_mem_Ici hb
  · rw [← hU]
    exact (isPastInextendibleIn_union_iff subset_rfl self_mem_Iic).2
      (hi₁.congr (piecewise_eqOn _ _ _).symm)
  · rw [← hU]
    exact (isFutureInextendibleIn_union_iff subset_rfl self_mem_Ici).2
      (hi₂.congr (eqOn_piecewise_Iic hb))


/-!
## G. Extension of timelike segments and prefixes of causal curves
-/

variable {C}

/-- An inextendible timelike curve through `x` splits into a past ray ending at `x` and a future
ray starting at it. -/
lemma exists_isTimelikeCurveOn_Iic_and_Ici {x : M}
    (h : ∃ γ : ℝ → M, γ 0 = x ∧ C.IsTimelikeCurveOn γ univ ∧ IsPastInextendibleOn γ univ ∧
      IsFutureInextendibleOn γ univ) :
    (∃ ρ : ℝ → M, ρ 0 = x ∧ C.IsTimelikeCurveOn ρ (Iic 0) ∧ IsPastInextendibleOn ρ (Iic 0)) ∧
      ∃ σ : ℝ → M, σ 0 = x ∧ C.IsTimelikeCurveOn σ (Ici 0) ∧ IsFutureInextendibleOn σ (Ici 0) := by
  obtain ⟨γ, h0, hγ, hp, hf⟩ := h
  exact ⟨⟨γ, h0, hγ.mono (subset_univ _) ordConnected_Iic,
      by simpa using (isPastInextendibleIn_inter_Iic (D := univ) (γ := γ) (mem_univ 0)).2 hp⟩,
    ⟨γ, h0, hγ.mono (subset_univ _) ordConnected_Ici,
      by simpa using (isFutureInextendibleIn_inter_Ici (D := univ) (γ := γ) (mem_univ 0)).2 hf⟩⟩

/-- A timelike segment, with a past inextendible timelike ray ending at its start and a future
inextendible timelike ray starting at its end, extends to a timelike curve without endpoints. -/
lemma IsTimelikeCurveOn.exists_isTimelikeCurveOn_univ (hγ : C.IsTimelikeCurveOn γ (Icc a b))
    (hab : a ≤ b)
    (hρ : ∃ ρ : ℝ → M, ρ 0 = γ a ∧ C.IsTimelikeCurveOn ρ (Iic 0) ∧ IsPastInextendibleOn ρ (Iic 0))
    (hσ : ∃ σ : ℝ → M, σ 0 = γ b ∧ C.IsTimelikeCurveOn σ (Ici 0) ∧
      IsFutureInextendibleOn σ (Ici 0)) :
    ∃ γ' : ℝ → M, EqOn γ' γ (Icc a b) ∧ C.IsTimelikeCurveOn γ' univ ∧
      IsPastInextendibleOn γ' univ ∧ IsFutureInextendibleOn γ' univ := by
  obtain ⟨ρ, hρa, hρ, hρp⟩ := hρ
  obtain ⟨σ, hσb, hσ, hσf⟩ := hσ
  have eρ : (fun u : ℝ ↦ 1 * u + -a) ⁻¹' Iic 0 = Iic a := by
    ext u
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  have eσ : (fun u : ℝ ↦ 1 * u + -b) ⁻¹' Ici 0 = Ici b := by
    ext u
    simp only [mem_preimage, mem_Ici]
    constructor <;> intro h <;> linarith
  have hρ' := hρ.comp_mul_add_of_pos one_pos (-a)
  have hσ' := hσ.comp_mul_add_of_pos one_pos (-b)
  have hρp' := (isPastInextendibleIn_comp_mul_add_iff one_pos (b := -a)).2 hρp
  have hσf' := (isFutureInextendibleIn_comp_mul_add_iff one_pos (b := -b)).2 hσf
  rw [eρ] at hρ' hρp'
  rw [eσ] at hσ' hσf'
  have hρa' : ρ (1 * a + -a) = γ a := by rw [one_mul, add_neg_cancel, hρa]
  have hσb' : σ (1 * b + -b) = γ b := by rw [one_mul, add_neg_cancel, hσb]
  set γ₁ := (Iic b).piecewise γ fun u ↦ σ (1 * u + -b) with hγ₁
  have hT : Icc a b ∪ Ici b ⊆ Ici a := union_subset (fun u hu ↦ hu.1) fun u hu ↦ hab.trans hu
  have hγ₁a : ρ (1 * a + -a) = γ₁ a := by
    rw [hρa', hγ₁, piecewise_eq_of_mem _ _ _ (mem_Iic.2 hab)]
  have hU : Iic a ∪ (Icc a b ∪ Ici b) = univ := by
    refine eq_univ_of_forall fun u ↦ ?_
    rcases le_total u a with hua | hau
    · exact Or.inl hua
    rcases le_total u b with hub | hbu
    · exact Or.inr (Or.inl ⟨hau, hub⟩)
    · exact Or.inr (Or.inr hbu)
  have h₁ : C.IsTimelikeCurveOn γ₁ (Icc a b ∪ Ici b) :=
    hγ.piecewise hσ' (fun u hu ↦ hu.2) subset_rfl ⟨hab, le_rfl⟩ self_mem_Ici hσb'.symm
  refine ⟨(Iic a).piecewise (fun u ↦ ρ (1 * u + -a)) γ₁, fun u hu ↦ ?_, ?_, ?_, ?_⟩
  · rcases hu.1.eq_or_lt with rfl | hau
    · rw [piecewise_eq_of_mem _ _ _ (mem_Iic.2 le_rfl), hρa']
    · rw [piecewise_eq_of_notMem _ _ _ (notMem_Iic.2 hau), hγ₁, piecewise_eq_of_mem _ _ _ hu.2]
  · rw [← hU]
    exact hρ'.piecewise h₁ subset_rfl hT self_mem_Iic (Or.inl ⟨le_rfl, hab⟩) hγ₁a
  · rw [← hU]
    exact (isPastInextendibleIn_union_iff hT self_mem_Iic).2
      (hρp'.congr (piecewise_eqOn _ _ _).symm)
  · rw [← hU]
    refine (isFutureInextendibleIn_union_iff subset_rfl (Or.inl ⟨le_rfl, hab⟩)).2
      ((isFutureInextendibleIn_union_iff (s := Icc a b) (fun u hu ↦ hu.2) self_mem_Ici).2 ?_)
    exact (hσf'.congr (eqOn_piecewise_Iic hσb'.symm)).congr
      ((eqOn_piecewise_Iic hγ₁a).mono fun u hu ↦ hab.trans hu)

/-- A causal curve prefixed at a parameter `t` by a past inextendible timelike ray ending at `γ t`:
a past inextendible causal curve agreeing with `γ` from `t` on, future inextendible when `γ` is,
whose points before `t` are in the chronological past of `γ t`. -/
lemma IsCausalCurveOn.exists_prefix {t : ℝ} (hγ : C.IsCausalCurveOn γ s) (ht : t ∈ s)
    (hρ : ∃ ρ : ℝ → M, ρ 0 = γ t ∧ C.IsTimelikeCurveOn ρ (Iic 0) ∧
      IsPastInextendibleOn ρ (Iic 0)) :
    ∃ c : ℝ → M, EqOn c γ (s ∩ Ici t) ∧ C.IsCausalCurveOn c (Iic t ∪ s ∩ Ici t) ∧
      IsPastInextendibleOn c (Iic t ∪ s ∩ Ici t) ∧
      (IsFutureInextendibleOn γ s → IsFutureInextendibleOn c (Iic t ∪ s ∩ Ici t)) ∧
      ∀ u < t, C.ChronoLT (c u) (γ t) := by
  obtain ⟨ρ, hρt, hρ, hρp⟩ := hρ
  have eρ : (fun u : ℝ ↦ 1 * u + -t) ⁻¹' Iic 0 = Iic t := by
    ext u
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  have hρ' := hρ.comp_mul_add_of_pos one_pos (-t)
  have hρp' := (isPastInextendibleIn_comp_mul_add_iff one_pos (b := -t)).2 hρp
  rw [eρ] at hρ' hρp'
  have hρt' : ρ (1 * t + -t) = γ t := by rw [one_mul, add_neg_cancel, hρt]
  have hs₀ : s ∩ Ici t ⊆ Ici t := inter_subset_right
  have ht' : t ∈ s ∩ Ici t := ⟨ht, self_mem_Ici⟩
  refine ⟨(Iic t).piecewise (fun u ↦ ρ (1 * u + -t)) γ, (eqOn_piecewise_Iic hρt').symm.mono hs₀,
    hρ'.isCausalCurveOn.piecewise (hγ.mono inter_subset_left (hγ.ordConnected.inter
      ordConnected_Ici)) subset_rfl hs₀ self_mem_Iic ht' hρt',
    (isPastInextendibleIn_union_iff hs₀ self_mem_Iic).2 (hρp'.congr (piecewise_eqOn _ _ _).symm),
    fun hi ↦ (isFutureInextendibleIn_union_iff subset_rfl ht').2
      (((isFutureInextendibleIn_inter_Ici ht).2 hi).congr ((eqOn_piecewise_Iic hρt').mono hs₀)),
    fun u hu ↦ ?_⟩
  rw [piecewise_eq_of_mem _ _ _ (mem_Iic.2 hu.le), ← hρt']
  exact hρ'.chronoLT_of_lt (mem_Iic.2 hu.le) self_mem_Iic hu

variable (C)

/-!
## H. Uniqueness of crossings
-/

variable {C} in
/-- A timelike curve meets an achronal set at most once. -/
lemma IsAchronal.existsUnique (hS : C.IsAchronal S) (hγ : C.IsTimelikeCurveOn γ s)
    (h : ∃ t ∈ s, γ t ∈ S) : ∃! t, t ∈ s ∧ γ t ∈ S := by
  obtain ⟨t, hts, htS⟩ := h
  refine ⟨t, ⟨hts, htS⟩, fun t' ⟨ht's, ht'S⟩ ↦ ?_⟩
  rcases lt_trichotomy t' t with hlt | heq | hgt
  · exact absurd (hγ.chronoLT_of_lt ht's hts hlt) (hS _ ht'S _ htS)
  · exact heq
  · exact absurd (hγ.chronoLT_of_lt hts ht's hgt) (hS _ htS _ ht'S)

variable {C} in
/-- An achronal set has disjoint chronological past and future. -/
lemma IsAchronal.disjoint_chronoPast_chronoFuture (hS : C.IsAchronal S) :
    Disjoint (C.chronoPast S) (C.chronoFuture S) :=
  disjoint_left.2 fun _ ⟨q, hq, hxq⟩ ⟨p, hp, hpx⟩ ↦ hS p hp q hq (hpx.trans hxq)

/-!
## I. Cauchy hypersurfaces
-/

/-- A *Cauchy hypersurface* (O'Neill, Definition 14.28): a set met at exactly one parameter by
every timelike curve without past or future endpoint. Parameter uniqueness, not point uniqueness:
a closed timelike curve through the set fails the test. -/
def IsCauchyHypersurface (S : Set M) : Prop :=
  ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsTimelikeCurveOn γ s → IsPastInextendibleOn γ s →
    IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ S

lemma isCauchyHypersurface_iff : C.IsCauchyHypersurface S ↔
    ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsTimelikeCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ S :=
  Iff.rfl

/-- The empty set is a Cauchy hypersurface exactly when there is no inextendible timelike
curve. -/
lemma isCauchyHypersurface_empty_iff : C.IsCauchyHypersurface ∅ ↔
    ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsTimelikeCurveOn γ s → IsPastInextendibleOn γ s →
      ¬ IsFutureInextendibleOn γ s :=
  ⟨fun h γ s hγ hp hf ↦ by obtain ⟨_, ⟨-, ht⟩, -⟩ := h γ s hγ hp hf; exact ht,
    fun h γ s hγ hp hf ↦ (h γ s hγ hp hf).elim⟩

/-- Without causal vectors every set is a Cauchy hypersurface: inextendible curves have two
parameters, and no timelike curve joins them. -/
@[simp]
lemma isCauchyHypersurface_bot (S : Set M) : (⊥ : ConeStructure I M).IsCauchyHypersurface S := by
  rintro γ s hγ - hf
  obtain ⟨a, ha⟩ := IsFutureInextendibleIn.nonempty hf ⟨γ 0, trivial⟩
  obtain ⟨b, hb, hab⟩ := IsFutureInextendibleIn.exists_gt hf ha trivial
  exact absurd (hγ.chronoLT_of_lt ha hb hab) not_chronoLT_bot

variable {C}

/-- A Cauchy hypersurface for wider cones is one for narrower cones. -/
lemma IsCauchyHypersurface.of_le {C' : ConeStructure I M} (h : C'.IsCauchyHypersurface S)
    (hC : C ≤ C') : C.IsCauchyHypersurface S :=
  fun γ s hγ hp hf ↦ h γ s (hγ.mono_cone hC) hp hf

/-- A Cauchy hypersurface is one for the time-reversed cones. -/
lemma IsCauchyHypersurface.reverse (h : C.IsCauchyHypersurface S) :
    C.reverse.IsCauchyHypersurface S := by
  intro γ s hγ hp hf
  have hγ' := hγ.comp_neg
  rw [reverse_reverse] at hγ'
  obtain ⟨t, ⟨hts, htS⟩, hu⟩ := h _ _ hγ' (isPastInextendibleIn_comp_neg_iff.2 hf)
    (isFutureInextendibleIn_comp_neg_iff.2 hp)
  exact ⟨-t, ⟨hts, htS⟩, fun t' ⟨ht's, ht'S⟩ ↦ by
    rw [← hu (-t') ⟨by simpa using ht's, by simpa using ht'S⟩, neg_neg]⟩

@[simp]
lemma isCauchyHypersurface_reverse_iff :
    C.reverse.IsCauchyHypersurface S ↔ C.IsCauchyHypersurface S :=
  ⟨fun h ↦ by simpa [reverse_reverse] using h.reverse, IsCauchyHypersurface.reverse⟩

/-- An achronal set met by every inextendible timelike curve is a Cauchy hypersurface. -/
lemma IsAchronal.isCauchyHypersurface (hS : C.IsAchronal S)
    (h : ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsTimelikeCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃ t ∈ s, γ t ∈ S) : C.IsCauchyHypersurface S :=
  fun γ s hγ hp hf ↦ hS.existsUnique hγ (h γ s hγ hp hf)

section Elementary

variable (hext : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ C.IsTimelikeCurveOn γ univ ∧
  IsPastInextendibleOn γ univ ∧ IsFutureInextendibleOn γ univ)
include hext

/-- Reversing the parameter of inextendible timelike curves through every point. -/
lemma reverse_exists_isTimelikeCurveOn_univ (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ C.reverse.IsTimelikeCurveOn γ univ ∧
      IsPastInextendibleOn γ univ ∧ IsFutureInextendibleOn γ univ := by
  obtain ⟨γ, h0, hγ, hp, hf⟩ := hext x
  refine ⟨fun t ↦ γ (-t), by simpa using h0, by simpa using hγ.comp_neg, ?_, ?_⟩
  · simpa using isPastInextendibleIn_comp_neg_iff.2 hf
  · simpa using isFutureInextendibleIn_comp_neg_iff.2 hp

/-- A Cauchy hypersurface is achronal (O'Neill, Lemma 14.29). -/
lemma IsCauchyHypersurface.isAchronal (hS : C.IsCauchyHypersurface S) : C.IsAchronal S := by
  rintro p hp q hq ⟨γ, hγ, rfl, rfl⟩
  obtain ⟨γ', hγ'γ, hγ', hp', hf'⟩ := hγ.exists_isTimelikeCurveOn_univ zero_le_one
    (exists_isTimelikeCurveOn_Iic_and_Ici (hext _)).1
    (exists_isTimelikeCurveOn_Iic_and_Ici (hext _)).2
  obtain ⟨t, -, hu⟩ := hS γ' univ hγ' hp' hf'
  have h0 := hu 0 ⟨mem_univ _, by rw [hγ'γ ⟨le_rfl, zero_le_one⟩]; exact hp⟩
  have h1 := hu 1 ⟨mem_univ _, by rw [hγ'γ ⟨zero_le_one, le_rfl⟩]; exact hq⟩
  exact zero_ne_one (h0.trans h1.symm)

/-- Off a Cauchy hypersurface every point is in its chronological past or future. -/
lemma IsCauchyHypersurface.compl_subset (hS : C.IsCauchyHypersurface S) :
    Sᶜ ⊆ C.chronoPast S ∪ C.chronoFuture S := by
  intro x hx
  obtain ⟨γ, h0, hγ, hp, hf⟩ := hext x
  obtain ⟨t, ⟨-, htS⟩, -⟩ := hS γ univ hγ hp hf
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact Or.inr ⟨γ t, htS, h0 ▸ hγ.chronoLT_of_lt (mem_univ _) (mem_univ _) ht⟩
  · exact absurd (h0 ▸ htS) hx
  · exact Or.inl ⟨γ t, htS, h0 ▸ hγ.chronoLT_of_lt (mem_univ _) (mem_univ _) ht⟩

/-- **Trichotomy** (O'Neill, proof of Lemma 14.29): `M` is the disjoint union of `I⁻(S)`, `S`
and `I⁺(S)`. -/
lemma IsCauchyHypersurface.compl_eq (hS : C.IsCauchyHypersurface S) :
    Sᶜ = C.chronoPast S ∪ C.chronoFuture S := by
  have hA := hS.isAchronal hext
  refine (hS.compl_subset hext).antisymm (union_subset ?_ ?_)
  · exact fun x ⟨q, hq, hxq⟩ hx ↦ hA x hx q hq hxq
  · exact fun x ⟨p, hp, hpx⟩ hx ↦ hA p hp x hx hpx

/-- A Cauchy hypersurface is closed (O'Neill, Lemma 14.29). -/
lemma IsCauchyHypersurface.isClosed (hS : C.IsCauchyHypersurface S) : IsClosed S := by
  rw [← isOpen_compl_iff, hS.compl_eq hext]
  exact (C.isOpen_chronoPast S).union (C.isOpen_chronoFuture S)

/-- A Cauchy hypersurface is closed and achronal (O'Neill, Lemma 14.29). -/
lemma IsCauchyHypersurface.isClosed_isAchronal (hS : C.IsCauchyHypersurface S) :
    IsClosed S ∧ C.IsAchronal S :=
  ⟨hS.isClosed hext, hS.isAchronal hext⟩

/-- The closure of the chronological future of a Cauchy hypersurface adds the hypersurface. -/
lemma IsCauchyHypersurface.closure_chronoFuture (hS : C.IsCauchyHypersurface S) :
    closure (C.chronoFuture S) = C.chronoFuture S ∪ S := by
  have hA := hS.isAchronal hext
  refine Subset.antisymm (fun x hx ↦ ?_) (union_subset subset_closure fun p hp ↦ ?_)
  · by_cases hxS : x ∈ S
    · exact Or.inr hxS
    refine Or.inl ((hS.compl_subset hext hxS).resolve_left fun hx' ↦ ?_)
    exact closure_minimal (s := C.chronoFuture S) (t := (C.chronoPast S)ᶜ)
      (fun y hy hy' ↦ disjoint_left.1 hA.disjoint_chronoPast_chronoFuture hy' hy)
      (C.isOpen_chronoPast S).isClosed_compl hx hx'
  · obtain ⟨γ, h0, hγ, -, -⟩ := hext p
    have hlt := hγ.chronoLT_of_lt (mem_univ 0) (mem_univ 1) zero_lt_one
    rw [h0] at hlt
    exact closure_mono (C.chronoFuture_mono (singleton_subset_iff.2 hp))
      hlt.mem_closure_chronoFuture

/-- The closure of the chronological past of a Cauchy hypersurface adds the hypersurface. -/
lemma IsCauchyHypersurface.closure_chronoPast (hS : C.IsCauchyHypersurface S) :
    closure (C.chronoPast S) = C.chronoPast S ∪ S := by
  rw [← reverse_chronoFuture]
  exact hS.reverse.closure_chronoFuture (reverse_exists_isTimelikeCurveOn_univ hext)

/-- A Cauchy hypersurface is the frontier of its chronological future (O'Neill, Lemma 14.29). -/
lemma IsCauchyHypersurface.frontier_chronoFuture (hS : C.IsCauchyHypersurface S) :
    frontier (C.chronoFuture S) = S := by
  rw [frontier, hS.closure_chronoFuture hext, (C.isOpen_chronoFuture S).interior_eq,
    union_sdiff_left, sdiff_eq_left.2 ((C.isAchronal_iff_disjoint).1 (hS.isAchronal hext))]

/-- A Cauchy hypersurface is the frontier of its chronological past (O'Neill, Lemma 14.29). -/
lemma IsCauchyHypersurface.frontier_chronoPast (hS : C.IsCauchyHypersurface S) :
    frontier (C.chronoPast S) = S := by
  rw [← reverse_chronoFuture]
  exact hS.reverse.frontier_chronoFuture (reverse_exists_isTimelikeCurveOn_univ hext)

/-- A Cauchy hypersurface is an achronal set met by every inextendible timelike curve. -/
lemma isCauchyHypersurface_iff_isAchronal : C.IsCauchyHypersurface S ↔ C.IsAchronal S ∧
    ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsTimelikeCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃ t ∈ s, γ t ∈ S :=
  ⟨fun hS ↦ ⟨hS.isAchronal hext, fun γ s hγ hp hf ↦ (hS γ s hγ hp hf).exists⟩,
    fun h ↦ h.1.isCauchyHypersurface h.2⟩

end Elementary


/-!
## J. Crossing
-/

section Crossing

variable [MetrizableSpace M]

/-- **Crossing** (O'Neill, Lemmas 14.29 and 14.30 (1)), for any set met by every inextendible
timelike curve: under causal plainness, a future inextendible causal curve with one past
inextendible timelike ray ending on it ends in the chronological future of the set. The curve is
pushed slightly to the past along a chain `x n ≪ γ (τ n)` starting on the ray, with parameters
`τ n` chosen greedily in a compatible metric so that a limit of `γ (τ n)` would be a future endpoint
of `γ`; with the ray this is an inextendible timelike curve, and its crossing with `S` puts a point
of `γ` in `I⁺(S)`, whence all later ones by push-up. -/
lemma eventually_mem_chronoFuture_of_forall_exists
    (hS : ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsTimelikeCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃ t ∈ s, γ t ∈ S)
    (hP : C.IsCausallyPlain) (hγ : C.IsCausalCurveOn γ s) (hi : IsFutureInextendibleOn γ s)
    (hr : ∃ u ∈ s, ∃ r : ℝ → M, r 0 = γ u ∧ C.IsTimelikeCurveOn r (Iic 0) ∧
      IsPastInextendibleOn r (Iic 0)) :
    ∀ᶠ t : s in atTop, γ t ∈ C.chronoFuture S := by
  suffices h : ∃ t ∈ s, γ t ∈ C.chronoFuture S by
    obtain ⟨t₀, ht₀, p, hp, hpt⟩ := h
    filter_upwards [eventually_ge_atTop (⟨t₀, ht₀⟩ : s)] with t ht
    exact ⟨p, hp, hpt.trans_causalLE hP (hγ.causalLE_of_le ht₀ t.2 ht)⟩
  by_contra hno
  push Not at hno
  let _i : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨t₀, ht₀, r, hr0, hr, hrp⟩ := hr
  have hnext : ∀ u : s, ∃ v : s, u ≤ v ∧ ∀ w : s, u ≤ w →
      min 1 (dist (γ u) (γ w)) ≤ 2 * min 1 (dist (γ u) (γ v)) := by
    intro u
    obtain ⟨_, ⟨v, hv, rfl⟩, hmax⟩ := exists_mem_forall_min_dist_le (γ u)
      (A := γ '' (s ∩ Ici (u : ℝ))) ⟨γ u, u, ⟨u.2, le_rfl⟩, rfl⟩
    exact ⟨⟨v, hv.1⟩, hv.2, fun w hw ↦ hmax _ ⟨w, ⟨w.2, hw⟩, rfl⟩⟩
  choose nx hnx_le hnx using hnext
  let τ : ℕ → s := fun n ↦ nx^[n] ⟨t₀, ht₀⟩
  have hτs : ∀ n, τ (n + 1) = nx (τ n) := fun n ↦ Function.iterate_succ_apply' _ _ _
  have hτm : Monotone τ := monotone_nat_of_le_succ fun n ↦ by rw [hτs]; exact hnx_le _
  -- `γ ∘ τ` has no limit: a limit would be a future endpoint of `γ`
  have hconv : ∀ p, ¬ Tendsto (fun n ↦ γ (τ n)) atTop (𝓝 p) := by
    intro p hp
    refine hi p (mem_univ p) (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
    have h2 : Tendsto (fun n ↦ 2 * min 1 (dist (γ (τ n)) (γ (τ (n + 1))))) atTop (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).min
        (hp.dist (hp.comp (tendsto_add_atTop_nat 1)))).const_mul 2
      rwa [dist_self, min_eq_right zero_le_one, mul_zero] at h
    obtain ⟨n, hn1, hn2⟩ := ((Metric.tendsto_nhds.1 hp _ (half_pos hε)).and
      (h2.eventually (gt_mem_nhds (lt_min one_pos (half_pos hε))))).exists
    filter_upwards [eventually_ge_atTop (τ n)] with w hw
    have hw' := hnx (τ n) w hw
    rw [← hτs] at hw'
    have hd : dist (γ (τ n)) (γ w) < ε / 2 := by
      by_contra hge
      have := min_le_min_left (1 : ℝ) (not_lt.1 hge)
      linarith
    calc dist (γ w) p ≤ dist (γ w) (γ (τ n)) + dist (γ (τ n)) p := dist_triangle _ _ _
      _ < ε := by rw [dist_comm]; linarith
  -- a chain `x n ≪ γ (τ n)`, `x n ≪ x (n + 1)`, with `x n` close to `γ (τ n)`
  have hr₀ : C.ChronoLT (r (-1)) (γ t₀) := by
    rw [← hr0]
    exact hr.chronoLT_of_lt (by norm_num) self_mem_Iic (by norm_num)
  have hacc : ∀ n, γ (τ n) ∈ closure (C.chronoPast {γ (τ n)}) := fun n ↦
    (hr₀.trans_causalLE hP
      (hγ.causalLE_of_le ht₀ (τ n).2 (hτm (Nat.zero_le n)))).mem_closure_chronoPast
  have step : ∀ n : ℕ, ∀ y : M, C.ChronoLT y (γ (τ n)) → ∃ z, (C.ChronoLT z (γ (τ (n + 1))) ∧
      dist (γ (τ (n + 1))) z < 1 / (((n + 1 : ℕ) : ℝ) + 1)) ∧ C.ChronoLT y z := by
    intro n y hy
    have hy' : C.ChronoLT y (γ (τ (n + 1))) :=
      hy.trans_causalLE hP (hγ.causalLE_of_le (τ n).2 (τ (n + 1)).2 (hτm n.le_succ))
    obtain ⟨z, hz, hzy⟩ := mem_closure_iff_nhds.1 (hacc (n + 1))
      (C.chronoFuture {y} ∩ Metric.ball (γ (τ (n + 1))) (1 / (((n + 1 : ℕ) : ℝ) + 1)))
      (inter_mem ((C.isOpen_chronoFuture {y}).mem_nhds (C.mem_chronoFuture_singleton.2 hy'))
        (Metric.ball_mem_nhds _ (by positivity)))
    exact ⟨z, ⟨C.mem_chronoPast_singleton.1 hzy, by rw [dist_comm]; exact hz.2⟩,
      C.mem_chronoFuture_singleton.1 hz.1⟩
  -- the chain starts on the ray, near its end
  have hrc : Tendsto r (𝓝[<] 0) (𝓝 (γ t₀)) := by
    rw [← hr0]
    exact ((hr.continuousOn 0 self_mem_Iic).mono_of_mem_nhdsWithin
      (mem_of_superset self_mem_nhdsWithin Iio_subset_Iic_self)).tendsto
  obtain ⟨t₁, ht₁d, ht₁⟩ := ((Metric.tendsto_nhds.1 hrc 1 one_pos).and self_mem_nhdsWithin).exists
  have ht₁' : t₁ < 0 := ht₁
  have hy₀ : C.ChronoLT (r t₁) (γ t₀) := by
    rw [← hr0]
    exact hr.chronoLT_of_lt ht₁'.le self_mem_Iic ht₁'
  have hd₀ : dist (γ t₀) (r t₁) < 1 := by
    rw [dist_comm]
    exact ht₁d
  choose g hg using step
  classical
  let F : ℕ → M → M := fun n y ↦ if h : C.ChronoLT y (γ (τ n)) then g n y h else y
  let x : ℕ → M := fun n ↦ Nat.rec (motive := fun _ ↦ M) (r t₁) F n
  have hx : ∀ n, C.ChronoLT (x n) (γ (τ n)) ∧ dist (γ (τ n)) (x n) < 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero =>
      exact ⟨hy₀, by rw [Nat.cast_zero, zero_add, div_one]; exact hd₀⟩
    | succ n ih =>
      have e : x (n + 1) = g n (x n) ih.1 := dite_eq_left ih.1
      rw [e]
      exact (hg n (x n) ih.1).1
  have hxx : ∀ n, C.ChronoLT (x n) (x (n + 1)) := fun n ↦ by
    have e : x (n + 1) = g n (x n) (hx n).1 := dite_eq_left (hx n).1
    rw [e]
    exact (hg n (x n) (hx n).1).2
  -- the timelike curve through the chain, with a past ray at `x 0`
  obtain ⟨σ, hσ, hσk⟩ := C.exists_isTimelikeCurveOn_Ici_of_chronoLT hxx
  have hσf : IsFutureInextendibleOn σ (Ici 0) :=
    isFutureInextendibleIn_of_seq (u := fun k : ℕ ↦ (k : ℝ)) (fun k ↦ Nat.cast_nonneg k)
      tendsto_natCast_atTop_atTop fun p _ hp ↦ hconv p (by
        simp only [hσk] at hp
        exact hp.congr_dist (squeeze_zero (fun n ↦ dist_nonneg)
          (fun n ↦ by rw [dist_comm]; exact (hx n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat))
  -- the ray up to `x 0 = r t₁`, reparametrized to end at `0`
  have eρ : (fun v : ℝ ↦ 1 * v + t₁) ⁻¹' Iic 0 = Iic (-t₁) := by
    ext v
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  have hsub : Iic (0 : ℝ) ⊆ Iic (-t₁) := Iic_subset_Iic.2 (by linarith)
  have hρ' := hr.comp_mul_add_of_pos one_pos t₁
  have hρp' := (isPastInextendibleIn_comp_mul_add_iff one_pos (b := t₁)).2 hrp
  rw [eρ] at hρ' hρp'
  set ρ : ℝ → M := fun v ↦ r (1 * v + t₁) with hρdef
  have hρ0 : ρ 0 = x 0 := by
    simp only [ρ, mul_zero, zero_add]
    rfl
  have hρ : C.IsTimelikeCurveOn ρ (Iic 0) := hρ'.mono hsub ordConnected_Iic
  have hρp : IsPastInextendibleOn ρ (Iic 0) := by
    have h := (isPastInextendibleIn_inter_Iic (D := univ) (γ := ρ) (hsub self_mem_Iic)).2 hρp'
    rwa [inter_eq_right.2 hsub] at h
  have hb : ρ 0 = σ 0 := by rw [hρ0, ← hσk 0, Nat.cast_zero]
  have hU : Iic (0 : ℝ) ∪ Ici 0 = univ := Iic_union_Ici
  have hc : C.IsTimelikeCurveOn ((Iic 0).piecewise ρ σ) univ := by
    rw [← hU]
    exact hρ.piecewise hσ subset_rfl subset_rfl self_mem_Iic self_mem_Ici hb
  have hcp : IsPastInextendibleOn ((Iic 0).piecewise ρ σ) univ := by
    rw [← hU]
    exact (isPastInextendibleIn_union_iff subset_rfl self_mem_Iic).2
      (hρp.congr (piecewise_eqOn _ _ _).symm)
  have hcf : IsFutureInextendibleOn ((Iic 0).piecewise ρ σ) univ := by
    rw [← hU]
    exact (isFutureInextendibleIn_union_iff subset_rfl self_mem_Ici).2
      (hσf.congr (eqOn_piecewise_Iic hb))
  obtain ⟨t, -, htS⟩ := hS _ univ hc hcp hcf
  have hm : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one t
  have hcm : (Iic 0).piecewise ρ σ ((⌊t⌋₊ + 1 : ℕ) : ℝ) = x (⌊t⌋₊ + 1) := by
    rw [piecewise_eq_of_notMem _ _ _ (notMem_Iic.2 (by positivity)), hσk]
  have hlt := hc.chronoLT_of_lt (mem_univ t) (mem_univ _) hm
  rw [hcm] at hlt
  exact hno _ (τ (⌊t⌋₊ + 1)).2 ⟨_, htS, hlt.trans (hx (⌊t⌋₊ + 1)).1⟩

/-- **Crossing**, past form, for any set met by every inextendible timelike curve: under causal
plainness, a past inextendible causal curve with one future inextendible timelike ray starting
on it starts in the chronological past of the set. -/
lemma eventually_mem_chronoPast_of_forall_exists
    (hS : ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsTimelikeCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃ t ∈ s, γ t ∈ S)
    (hP : C.IsCausallyPlain) (hγ : C.IsCausalCurveOn γ s) (hi : IsPastInextendibleOn γ s)
    (hr : ∃ u ∈ s, ∃ r : ℝ → M, r 0 = γ u ∧ C.IsTimelikeCurveOn r (Ici 0) ∧
      IsFutureInextendibleOn r (Ici 0)) :
    ∀ᶠ t : s in atBot, γ t ∈ C.chronoPast S := by
  have e : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext; simp
  have hS' : ∀ γ : ℝ → M, ∀ s : Set ℝ, C.reverse.IsTimelikeCurveOn γ s →
      IsPastInextendibleOn γ s → IsFutureInextendibleOn γ s → ∃ t ∈ s, γ t ∈ S := by
    intro γ' s' hγ' hp' hf'
    have h' := hγ'.comp_neg
    rw [reverse_reverse] at h'
    obtain ⟨t, ht, htS⟩ := hS _ _ h' (isPastInextendibleIn_comp_neg_iff.2 hf')
      (isFutureInextendibleIn_comp_neg_iff.2 hp')
    exact ⟨-t, ht, htS⟩
  obtain ⟨u, hu, r, hr0, hr, hrf⟩ := hr
  have h := eventually_mem_chronoFuture_of_forall_exists hS' hP.reverse hγ.comp_neg
    (isFutureInextendibleIn_comp_neg_iff.2 hi) ⟨-u, by simpa using hu, fun v ↦ r (-v),
      by simpa using hr0, by simpa [e] using hr.comp_neg,
      by rw [← e]; exact isPastInextendibleIn_comp_neg_iff.2 hrf⟩
  rw [reverse_chronoFuture] at h
  have hψ : Tendsto (fun v : s ↦ (⟨-v, by simp⟩ : ↥(Neg.neg ⁻¹' s))) atBot atTop :=
    tendsto_atTop.2 fun u ↦ (eventually_le_atBot (⟨-u, u.2⟩ : s)).mono
      fun v hv ↦ le_neg.1 (Subtype.coe_le_coe.2 hv)
  filter_upwards [hψ.eventually h] with v hv
  simpa using hv

/-- **Crossing** (O'Neill, Lemmas 14.29 and 14.30 (1)): under causal plainness, on a metrizable
manifold where every point has a nonempty chronological past, a future inextendible causal curve
ends in the chronological future of a Cauchy hypersurface. -/
lemma IsCauchyHypersurface.eventually_mem_chronoFuture
    (hpast : ∀ x : M, (C.chronoPast {x}).Nonempty) (hS : C.IsCauchyHypersurface S)
    (hP : C.IsCausallyPlain) (hγ : C.IsCausalCurveOn γ s) (hi : IsFutureInextendibleOn γ s) :
    ∀ᶠ t : s in atTop, γ t ∈ C.chronoFuture S := by
  obtain ⟨t₀, ht₀⟩ := IsFutureInextendibleIn.nonempty hi ⟨γ 0, trivial⟩
  exact eventually_mem_chronoFuture_of_forall_exists
    (fun γ s hγ hp hf ↦ (hS γ s hγ hp hf).exists) hP hγ hi
    ⟨t₀, ht₀, C.exists_isTimelikeCurveOn_Iic hpast (γ t₀)⟩

/-- **Crossing**, past form: under causal plainness, on a metrizable manifold where every point
has a nonempty chronological future, a past inextendible causal curve starts in the chronological
past of a Cauchy hypersurface. -/
lemma IsCauchyHypersurface.eventually_mem_chronoPast
    (hfut : ∀ x : M, (C.chronoFuture {x}).Nonempty) (hS : C.IsCauchyHypersurface S)
    (hP : C.IsCausallyPlain) (hγ : C.IsCausalCurveOn γ s) (hi : IsPastInextendibleOn γ s) :
    ∀ᶠ t : s in atBot, γ t ∈ C.chronoPast S := by
  obtain ⟨t₀, ht₀⟩ := IsPastInextendibleIn.nonempty hi ⟨γ 0, trivial⟩
  exact eventually_mem_chronoPast_of_forall_exists
    (fun γ s hγ hp hf ↦ (hS γ s hγ hp hf).exists) hP hγ hi
    ⟨t₀, ht₀, C.exists_isTimelikeCurveOn_Ici hfut (γ t₀)⟩

/-- A Cauchy hypersurface is met by every inextendible causal curve (O'Neill, Lemma 14.29). -/
lemma IsCauchyHypersurface.exists_mem_of_isCausalCurveOn
    (hT : ∀ x : M, (C.chronoPast {x}).Nonempty ∧ (C.chronoFuture {x}).Nonempty)
    (hS : C.IsCauchyHypersurface S) (hP : C.IsCausallyPlain) (hγ : C.IsCausalCurveOn γ s)
    (hp : IsPastInextendibleOn γ s) (hf : IsFutureInextendibleOn γ s) : ∃ t ∈ s, γ t ∈ S := by
  have hext := C.exists_isTimelikeCurveOn_univ hT
  obtain ⟨t₀, ht₀⟩ := IsFutureInextendibleIn.nonempty hf ⟨γ 0, trivial⟩
  have : Nonempty s := ⟨⟨t₀, ht₀⟩⟩
  obtain ⟨u, hu⟩ := (hS.eventually_mem_chronoFuture (fun x ↦ (hT x).1) hP hγ hf).exists
  obtain ⟨v, hv⟩ := (hS.eventually_mem_chronoPast (fun x ↦ (hT x).2) hP hγ hp).exists
  by_contra hno
  push Not at hno
  have hcov : γ '' s ⊆ C.chronoPast S ∪ C.chronoFuture S := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hS.compl_eq hext).subset (hno t ht)
  obtain ⟨_, -, h₁, h₂⟩ := (hγ.ordConnected.isPreconnected.image γ hγ.continuousOn) _ _
    (C.isOpen_chronoPast S) (C.isOpen_chronoFuture S) hcov ⟨γ v, mem_image_of_mem γ v.2, hv⟩
    ⟨γ u, mem_image_of_mem γ u.2, hu⟩
  exact disjoint_left.1 (hS.isAchronal hext).disjoint_chronoPast_chronoFuture h₁ h₂

/-- Under causal plainness, a Cauchy hypersurface is an achronal set met by every inextendible
causal curve (O'Neill, Lemma 14.29 and its converse). -/
lemma isCauchyHypersurface_iff_forall_isCausalCurveOn
    (hT : ∀ x : M, (C.chronoPast {x}).Nonempty ∧ (C.chronoFuture {x}).Nonempty)
    (hP : C.IsCausallyPlain) : C.IsCauchyHypersurface S ↔ C.IsAchronal S ∧
      ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
        IsFutureInextendibleOn γ s → ∃ t ∈ s, γ t ∈ S :=
  ⟨fun hS ↦ ⟨hS.isAchronal (C.exists_isTimelikeCurveOn_univ hT),
      fun _ _ hγ hp hf ↦ hS.exists_mem_of_isCausalCurveOn hT hP hγ hp hf⟩,
    fun h ↦ h.1.isCauchyHypersurface fun γ s hγ hp hf ↦ h.2 γ s hγ.isCausalCurveOn hp hf⟩

end Crossing


/-!
## K. Crossing for the strict causal criterion
-/

/-- A set met at exactly one parameter by every inextendible causal curve is a Cauchy
hypersurface. -/
lemma isCauchyHypersurface_of_forall_existsUnique
    (hS : ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ S) : C.IsCauchyHypersurface S :=
  fun γ s hγ hp hf ↦ hS γ s hγ.isCausalCurveOn hp hf

/-- **Crossing for the strict causal criterion**, without plainness or availability elsewhere: a
future inextendible causal curve whose points end past inextendible timelike rays ends in the
chronological future of a set met at exactly one parameter by every inextendible causal curve.
Prefix the curve at some parameter by a ray: past its crossing the curve avoids the set; prefixed
again at a later parameter, its crossing lies on the new ray, in the chronological past of the
splice. -/
lemma eventually_mem_chronoFuture_of_forall_existsUnique
    (hS : ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ S)
    (hρ : ∀ t ∈ s, ∃ ρ : ℝ → M, ρ 0 = γ t ∧ C.IsTimelikeCurveOn ρ (Iic 0) ∧
      IsPastInextendibleOn ρ (Iic 0))
    (hγ : C.IsCausalCurveOn γ s) (hi : IsFutureInextendibleOn γ s) :
    ∀ᶠ t : s in atTop, γ t ∈ C.chronoFuture S := by
  obtain ⟨t₀, ht₀⟩ := IsFutureInextendibleIn.nonempty hi ⟨γ 0, trivial⟩
  obtain ⟨c₀, hc₀γ, hc₀, hc₀p, hc₀f, -⟩ := hγ.exists_prefix ht₀ (hρ t₀ ht₀)
  obtain ⟨τ₀, ⟨hτ₀, -⟩, hu₀⟩ := hS c₀ _ hc₀ hc₀p (hc₀f hi)
  have hmax : max τ₀ t₀ ∈ s := by
    rcases le_total τ₀ t₀ with h | h
    · rw [max_eq_right h]
      exact ht₀
    · rw [max_eq_left h]
      exact hτ₀.elim (fun h' ↦ by rw [le_antisymm h' h]; exact ht₀) fun h' ↦ h'.1
  obtain ⟨b, hb, hlt⟩ := IsFutureInextendibleIn.exists_gt hi hmax trivial
  filter_upwards [eventually_ge_atTop (⟨b, hb⟩ : s)] with t ht
  have hbt : b ≤ t := ht
  obtain ⟨c, hcγ, hc, hcp, hcf, hcρ⟩ := hγ.exists_prefix t.2 (hρ t t.2)
  obtain ⟨τ, ⟨hτ, hτS⟩, -⟩ := hS c _ hc hcp (hcf hi)
  have hτt : τ < t := by
    by_contra hle
    push Not at hle
    have hτs : τ ∈ s := hτ.elim (fun h ↦ by rw [le_antisymm h hle]; exact t.2) fun h ↦ h.1
    have h₀ : t₀ ≤ τ := (le_max_right τ₀ t₀).trans (hlt.le.trans (hbt.trans hle))
    have h₁ : τ₀ < τ := (le_max_left τ₀ t₀).trans_lt (hlt.trans_le (hbt.trans hle))
    refine h₁.ne' (hu₀ τ ⟨Or.inr ⟨hτs, h₀⟩, ?_⟩)
    rw [hc₀γ ⟨hτs, h₀⟩, ← hcγ ⟨hτs, hle⟩]
    exact hτS
  exact ⟨c τ, hτS, hcρ τ hτt⟩

/-- **Crossing for the strict causal criterion**, past form: a past inextendible causal curve
whose points start future inextendible timelike rays starts in the chronological past. -/
lemma eventually_mem_chronoPast_of_forall_existsUnique
    (hS : ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ S)
    (hσ : ∀ t ∈ s, ∃ σ : ℝ → M, σ 0 = γ t ∧ C.IsTimelikeCurveOn σ (Ici 0) ∧
      IsFutureInextendibleOn σ (Ici 0))
    (hγ : C.IsCausalCurveOn γ s) (hi : IsPastInextendibleOn γ s) :
    ∀ᶠ t : s in atBot, γ t ∈ C.chronoPast S := by
  have e : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext; simp
  have h := eventually_mem_chronoFuture_of_forall_existsUnique (reverse_forall_existsUnique hS)
    (fun t ht ↦ by
      obtain ⟨σ, hσ0, hσt, hσf⟩ := hσ (-t) ht
      refine ⟨fun u ↦ σ (-u), by simpa using hσ0, ?_, ?_⟩
      · have h' := hσt.comp_neg
        rwa [e] at h'
      · rw [← e]
        exact isPastInextendibleIn_comp_neg_iff.2 hσf) hγ.comp_neg
    (isFutureInextendibleIn_comp_neg_iff.2 hi)
  rw [reverse_chronoFuture] at h
  have hψ : Tendsto (fun v : s ↦ (⟨-v, by simp⟩ : ↥(Neg.neg ⁻¹' s))) atBot atTop :=
    tendsto_atTop.2 fun u ↦ (eventually_le_atBot (⟨-u, u.2⟩ : s)).mono
      fun v hv ↦ le_neg.1 (Subtype.coe_le_coe.2 hv)
  filter_upwards [hψ.eventually h] with v hv
  simpa using hv

/-- Under causal plainness, the strict causal criterion is a Cauchy hypersurface that is
acausal. -/
lemma forall_existsUnique_iff_isCauchyHypersurface_and_isAcausal [MetrizableSpace M]
    (hT : ∀ x : M, (C.chronoPast {x}).Nonempty ∧ (C.chronoFuture {x}).Nonempty)
    (hP : C.IsCausallyPlain) :
    (∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ S) ↔
      C.IsCauchyHypersurface S ∧ C.IsAcausal S := by
  refine ⟨fun h ↦ ⟨isCauchyHypersurface_of_forall_existsUnique h,
      isAcausal_of_forall_existsUnique (fun x _ ↦ ?_) (fun x _ ↦ ?_) h⟩,
    fun ⟨hS, hA⟩ _ _ hγ hp hf ↦
      hA.existsUnique hγ (hS.exists_mem_of_isCausalCurveOn hT hP hγ hp hf)⟩
  · obtain ⟨ρ, hρ0, hρ, hρp⟩ := C.exists_isTimelikeCurveOn_Iic (fun y ↦ (hT y).1) x
    exact ⟨ρ, hρ0, hρ.isCausalCurveOn, hρp⟩
  · obtain ⟨σ, hσ0, hσ, hσf⟩ := C.exists_isTimelikeCurveOn_Ici (fun y ↦ (hT y).2) x
    exact ⟨σ, hσ0, hσ.isCausalCurveOn, hσf⟩

end Timelike

end Manifold.ConeStructure
