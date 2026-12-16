/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.LimitCurve
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.PushUp

/-!
# Causality and causal simplicity

The order induced by causal curves encodes several rungs of the causal ladder.

## i. Overview

Closedness of the causal relation controls the futures of compact sets and local causality.
Antisymmetry then separates distinct points.

## ii. Key results

* `ConeStructure.isCausal_iff_antisymm` characterizes causality by antisymmetry.
* `ConeStructure.IsCausallySimple.t2Space` gives Hausdorffness from causal simplicity.

## iii. Table of contents

- A. The causal ladder
- B. Causal curves and the relations
- C. Causality
- D. The causal order and closed `J`
- E. Strong causality from closed `J`
- F. Distinction
- G. Reflectivity
- H. Causal simplicity

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  pp. 407–412: the chronology and causality conditions, Lemma 14.10, Definitions 14.11 and 14.20,
  Lemma 14.22; Exercise 14.4, p. 438.
* E. Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019) 1930001, arXiv:1709.06494: Definitions 2.13–2.16, pp. 40–42; Theorems 2.37 and 2.38,
  Definition 2.20, pp. 47–48; Propositions 2.20 and 2.21, p. 51; Definition 2.23 and Theorem 2.47,
  p. 57.
* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. 22 (2019) 3, cited as
  Minguzzi 2019b: Proposition 2.143, p. 79; Theorem 4.44, p. 121.
* A. N. Bernal, M. Sánchez, *Globally hyperbolic spacetimes can be defined as 'causal' instead of
  'strongly causal'*, Classical Quantum Gravity 24 (2007), arXiv:gr-qc/0611138.
-/

/-!
## A. The causal ladder
-/

@[expose] public section

open Set Filter
open scoped Topology Manifold

/-- A manifold modelled on a normed space is first countable: its neighbourhood filters are images
of those of the model space. -/
protected lemma ModelWithCorners.firstCountableTopology {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    FirstCountableTopology M :=
  have := I.isClosedEmbedding.isEmbedding.firstCountableTopology
  ⟨fun x ↦ by
    rw [← (chartAt H x).symm_map_nhds_eq (mem_chart_source H x)]
    infer_instance⟩

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (C : ConeStructure I M) {p q r : M}

/-!
## B. Causal curves and the relations
-/

section Implicit

variable {C}

/-- A causal curve on `[a, b]` relates its start, each of its points and its end by `J`. -/
lemma IsCausalCurveOn.causalLE_of_mem {γ : ℝ → M} {a b t : ℝ}
    (hγ : C.IsCausalCurveOn γ (Icc a b)) (ht : t ∈ Icc a b) :
    C.CausalLE (γ a) (γ t) ∧ C.CausalLE (γ t) (γ b) :=
  ⟨hγ.causalLE_of_le (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1,
    hγ.causalLE_of_le ht (right_mem_Icc.2 (ht.1.trans ht.2)) ht.2⟩

/-- **Strong causality through `J`**: at `p`, every neighbourhood `U` contains a neighbourhood `V`
such that `x ≤ y ≤ z` with `x, z ∈ V` puts `y` in `U`. -/
lemma isStronglyCausalAt_iff_causalLE : C.IsStronglyCausalAt p ↔ ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧
    ∀ x ∈ V, ∀ y, ∀ z ∈ V, C.CausalLE x y → C.CausalLE y z → y ∈ U := by
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨V, hV, hVU, hγ⟩ := isStronglyCausalAt_iff_forall_Icc.1 h U hU
    refine ⟨V, hV, hVU, fun x hx y z hz hxy hyz ↦ ?_⟩
    rcases C.causalLE_iff.1 hxy with rfl | hxy
    · exact hVU hx
    rcases C.causalLE_iff.1 hyz with rfl | hyz
    · exact hVU hz
    obtain ⟨γ, hγ', h0, h1, h2⟩ := hxy.exists_isCausalCurveOn_Icc hyz
    rw [← h1]
    exact hγ γ 0 2 hγ' (h0 ▸ hx) (h2 ▸ hz) ⟨zero_le_one, one_le_two⟩
  · obtain ⟨V, hV, hVU, hrel⟩ := h U hU
    refine ⟨V, hV, hVU, fun γ hγ h0 h1 t ht ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := hγ.causalLE_of_mem ht
    exact hrel _ h0 _ _ h1 h₁ h₂

/-- Strong causality at `p` forbids a closed causal curve through `p`. -/
lemma IsStronglyCausalAt.not_causalPrec_self (h : C.IsStronglyCausalAt p) :
    ¬ C.CausalPrec p p := by
  have := I.t1Space M
  rintro ⟨γ, hγ, h0, h1⟩
  obtain ⟨t, ht, hne⟩ := hγ.exists_ne zero_lt_one
  obtain ⟨V, hV, -, hmaps⟩ :=
    h _ (isOpen_compl_singleton.mem_nhds fun h' ↦ hne (h0.trans h').symm)
  have h0V : γ 0 ∈ V := by
    rw [h0]
    exact mem_of_mem_nhds hV
  have h1V : γ 1 ∈ V := by
    rw [h1]
    exact mem_of_mem_nhds hV
  exact hmaps γ hγ h0V h1V ht rfl

end Implicit

/-!
## C. Causality
-/

lemma isCausal_iff : C.IsCausal ↔ ∀ p, ¬ C.CausalPrec p p :=
  Iff.rfl

/-- Causality is antisymmetry of `J`: a closed causal curve passes through a second point, since
causal curves do not pause. -/
lemma isCausal_iff_antisymm :
    C.IsCausal ↔ ∀ ⦃p q⦄, C.CausalLE p q → C.CausalLE q p → p = q := by
  refine ⟨fun h p q hpq hqp ↦ ?_, fun h p ⟨γ, hγ, h0, h1⟩ ↦ ?_⟩
  · rcases C.causalLE_iff.1 hpq with rfl | hpq
    · rfl
    rcases C.causalLE_iff.1 hqp with rfl | hqp
    · rfl
    exact (h p (hpq.trans hqp)).elim
  · obtain ⟨t, ht, hne⟩ := hγ.exists_ne zero_lt_one
    obtain ⟨h₁, h₂⟩ := hγ.causalLE_of_mem ht
    rw [h1, ← h0] at h₂
    exact hne (h h₁ h₂).symm

section Implicit

variable {C}

lemma IsCausal.antisymm (h : C.IsCausal) (hpq : C.CausalLE p q) (hqp : C.CausalLE q p) : p = q :=
  C.isCausal_iff_antisymm.1 h hpq hqp

/-- Under causality `J` is a partial order on the causal order. It depends on the proof of
causality, so it is not an instance. -/
abbrev IsCausal.partialOrder (h : C.IsCausal) : PartialOrder C.CausalOrder where
  __ := C.instPreorderCausalOrder
  le_antisymm _ _ hab hba := C.ofCausalOrder_inj.1 (h.antisymm hab hba)

/-- Under causality the strict causal order is O'Neill's `<`; without it a causal loop is invisible
to the strict order (`toCausalOrder_lt_toCausalOrder`). -/
lemma IsCausal.toCausalOrder_lt_toCausalOrder (h : C.IsCausal) :
    C.toCausalOrder p < C.toCausalOrder q ↔ C.CausalPrec p q := by
  rw [C.toCausalOrder_lt_toCausalOrder]
  refine ⟨fun ⟨hpq, hqp⟩ ↦ ?_, fun hpq ↦ ⟨hpq.causalLE, fun hqp ↦ h p ?_⟩⟩
  · rcases C.causalLE_iff.1 hpq with rfl | hpq
    · exact (hqp (C.causalLE_refl _)).elim
    · exact hpq
  · rcases C.causalLE_iff.1 hqp with rfl | hqp
    · exact hpq
    · exact hpq.trans hqp

/-- In a causal cone structure the diamond of a point with itself is the point. -/
lemma IsCausal.diamond_self (h : C.IsCausal) (p : M) : C.diamond p p = {p} := by
  ext r
  rw [mem_diamond, mem_singleton_iff]
  exact ⟨fun hr ↦ (h.antisymm hr.1 hr.2).symm,
    fun hr ↦ hr ▸ ⟨C.causalLE_refl _, C.causalLE_refl _⟩⟩

/-- Causality passes to narrower cones. -/
lemma IsCausal.mono_cone {C' : ConeStructure I M} (h : C'.IsCausal) (hC : C ≤ C') :
    C.IsCausal :=
  fun p hp ↦ h p (hp.mono_cone hC)

/-- The restriction of a causal cone structure to an open subset is causal. -/
lemma IsCausal.restrict (h : C.IsCausal) (U : TopologicalSpace.Opens M) :
    (C.restrict U).IsCausal :=
  fun _ hp ↦ h _ hp.of_restrict

/-- **Strong causality implies causality** (O'Neill, p. 408). -/
lemma IsStronglyCausalOn.isCausal (h : C.IsStronglyCausalOn univ) : C.IsCausal :=
  fun p ↦ (h p (mem_univ p)).not_causalPrec_self

end Implicit

@[simp]
lemma isCausal_reverse_iff : C.reverse.IsCausal ↔ C.IsCausal :=
  forall_congr' fun _ ↦ not_congr C.reverse_causalPrec_iff

/-- The empty cone structure is causal. -/
lemma isCausal_bot : (⊥ : ConeStructure I M).IsCausal :=
  fun _ ↦ not_causalPrec_bot

/-!
## D. The causal order and closed `J`
-/

lemma isCompact_preimage_toCausalOrder {s : Set C.CausalOrder} :
    IsCompact (C.toCausalOrder ⁻¹' s) ↔ IsCompact s :=
  Iff.rfl

lemma isClosed_preimage_toCausalOrder {s : Set C.CausalOrder} :
    IsClosed (C.toCausalOrder ⁻¹' s) ↔ IsClosed s :=
  Iff.rfl

/-- `J` is closed iff the causal order has Mathlib's `OrderClosedTopology`. -/
lemma orderClosedTopology_iff :
    OrderClosedTopology C.CausalOrder ↔ IsClosed {x : M × M | C.CausalLE x.1 x.2} :=
  ⟨fun h ↦ h.isClosed_le', fun h ↦ ⟨h⟩⟩

/-- The sections `J⁺(p)` are closed iff the causal order has Mathlib's `ClosedIciTopology`. -/
lemma closedIciTopology_iff :
    ClosedIciTopology C.CausalOrder ↔ ∀ p, IsClosed (C.causalFuture {p}) := by
  refine ⟨fun h p ↦ ?_, fun h ↦ ⟨fun a ↦ ?_⟩⟩
  · rw [← preimage_Ici, isClosed_preimage_toCausalOrder]
    exact isClosed_Ici
  · rw [← isClosed_preimage_toCausalOrder, ← C.toCausalOrder_ofCausalOrder a, preimage_Ici]
    exact h _

/-- The sections `J⁻(q)` are closed iff the causal order has Mathlib's `ClosedIicTopology`. -/
lemma closedIicTopology_iff :
    ClosedIicTopology C.CausalOrder ↔ ∀ q, IsClosed (C.causalPast {q}) := by
  refine ⟨fun h q ↦ ?_, fun h ↦ ⟨fun a ↦ ?_⟩⟩
  · rw [← preimage_Iic, isClosed_preimage_toCausalOrder]
    exact isClosed_Iic
  · rw [← isClosed_preimage_toCausalOrder, ← C.toCausalOrder_ofCausalOrder a, preimage_Iic]
    exact h _

/-- The causal diamonds are compact iff the causal order has Mathlib's `CompactIccSpace`. -/
lemma compactIccSpace_iff :
    CompactIccSpace C.CausalOrder ↔ ∀ p q, IsCompact (C.diamond p q) := by
  refine ⟨fun h p q ↦ ?_, fun h ↦ ⟨fun {a b} ↦ ?_⟩⟩
  · rw [← preimage_Icc, isCompact_preimage_toCausalOrder]
    exact isCompact_Icc
  · have := h (C.ofCausalOrder a) (C.ofCausalOrder b)
    rwa [← preimage_Icc, isCompact_preimage_toCausalOrder, toCausalOrder_ofCausalOrder,
      toCausalOrder_ofCausalOrder] at this

/-- Reversal transposes `J`. -/
lemma setOf_reverse_causalLE :
    {x : M × M | C.reverse.CausalLE x.1 x.2} =
      Homeomorph.prodComm M M ⁻¹' {x : M × M | C.CausalLE x.1 x.2} :=
  ext fun _ ↦ C.reverse_causalLE_iff

/-- Reversal transposes `J`, so it keeps `J` closed. -/
@[simp]
lemma isClosed_reverse_causalLE_iff :
    IsClosed {x : M × M | C.reverse.CausalLE x.1 x.2} ↔
      IsClosed {x : M × M | C.CausalLE x.1 x.2} := by
  rw [setOf_reverse_causalLE, Homeomorph.isClosed_preimage]

/-- Reversal transposes the closure of `J`. -/
lemma closure_reverse_causalLE :
    closure {x : M × M | C.reverse.CausalLE x.1 x.2} =
      Homeomorph.prodComm M M ⁻¹' closure {x : M × M | C.CausalLE x.1 x.2} := by
  rw [setOf_reverse_causalLE, Homeomorph.preimage_closure]

/-- **`J⁺(K)` is closed for compact `K` when `J` is closed** (Minguzzi, Theorem 2.37, p. 47;
Minguzzi 2019b, Proposition 2.143, p. 79; O'Neill, Exercise 14.4, p. 438, from closed sections
in the smooth case): it is the projection of the closed set `J ∩ (K × M)` along the compact
factor. -/
lemma isClosed_causalFuture_of_isClosed (hJ : IsClosed {x : M × M | C.CausalLE x.1 x.2})
    {K : Set M} (hK : IsCompact K) : IsClosed (C.causalFuture K) := by
  have := isCompact_iff_compactSpace.1 hK
  have h : C.causalFuture K = Prod.snd '' {x : K × M | C.CausalLE x.1 x.2} :=
    ext fun q ↦ ⟨fun ⟨p, hp, hpq⟩ ↦ ⟨(⟨p, hp⟩, q), hpq, rfl⟩,
      fun ⟨x, hx, hxq⟩ ↦ ⟨x.1, x.1.2, hxq ▸ hx⟩⟩
  rw [h]
  exact isClosedMap_snd_of_compactSpace _
    (hJ.preimage (continuous_subtype_val.prodMap continuous_id))

/-- `J⁻(K)` is closed for compact `K` when `J` is closed. -/
lemma isClosed_causalPast_of_isClosed (hJ : IsClosed {x : M × M | C.CausalLE x.1 x.2})
    {K : Set M} (hK : IsCompact K) : IsClosed (C.causalPast K) := by
  rw [← reverse_causalFuture]
  exact C.reverse.isClosed_causalFuture_of_isClosed (C.isClosed_reverse_causalLE_iff.2 hJ) hK

/-!
## E. Strong causality from closed `J`
-/

section Implicit

variable {C}

/-- **The barrier argument.** If `C` is causal and `J` is closed, then for every compact `K` not
containing `p` there is a neighbourhood `V` of `p` such that no `y ∈ K` satisfies `x ≤ y ≤ z`
with `x, z ∈ V`: otherwise `p ≤ y ≤ p` in the limit. -/
lemma IsCausal.exists_nhds_not_causalLE (hC : C.IsCausal)
    (hJ : IsClosed {x : M × M | C.CausalLE x.1 x.2}) {K : Set M} (hK : IsCompact K)
    (hp : p ∉ K) :
    ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ K, ∀ z ∈ V, ¬ (C.CausalLE x y ∧ C.CausalLE y z) := by
  have key : ∀ y ∈ K, ∀ᶠ w : (M × M) × M in 𝓝 ((p, p), y),
      ¬ (C.CausalLE w.1.1 w.2 ∧ C.CausalLE w.2 w.1.2) := by
    intro y hy
    have hne : ¬ (C.CausalLE p y ∧ C.CausalLE y p) := fun h ↦ hp (hC.antisymm h.1 h.2 ▸ hy)
    rcases not_and_or.1 hne with h | h
    · have hc : Tendsto (fun w : (M × M) × M ↦ (w.1.1, w.2)) (𝓝 ((p, p), y)) (𝓝 (p, y)) :=
        (by fun_prop : Continuous fun w : (M × M) × M ↦ (w.1.1, w.2)).tendsto _
      exact (hc.eventually (hJ.isOpen_compl.mem_nhds h)).mono fun w hw h' ↦ hw h'.1
    · have hc : Tendsto (fun w : (M × M) × M ↦ (w.2, w.1.2)) (𝓝 ((p, p), y)) (𝓝 (y, p)) :=
        (by fun_prop : Continuous fun w : (M × M) × M ↦ (w.2, w.1.2)).tendsto _
      exact (hc.eventually (hJ.isOpen_compl.mem_nhds h)).mono fun w hw h' ↦ hw h'.2
  have h := hK.eventually_forall_of_forall_eventually
    (P := fun (x : M × M) (y : M) ↦ ¬ (C.CausalLE x.1 y ∧ C.CausalLE y x.2)) key
  rw [nhds_prod_eq] at h
  obtain ⟨V, hV, hVV⟩ := eventually_prod_self_iff
    (r := fun x z ↦ ∀ y ∈ K, ¬ (C.CausalLE x y ∧ C.CausalLE y z)).1 h
  exact ⟨V, hV, fun x hx y hy z hz ↦ hVV x hx z hz y hy⟩

end Implicit

/-!
## F. Distinction
-/

/-- Future distinction through `J`: every neighbourhood `U` of `p` contains a neighbourhood `V` of
`p` such that `p ≤ y ≤ z` with `z ∈ V` puts `y` in `U`. -/
lemma isFutureDistinguishing_iff_causalLE : C.IsFutureDistinguishing ↔ ∀ p, ∀ U ∈ 𝓝 p,
    ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ y, ∀ z ∈ V, C.CausalLE p y → C.CausalLE y z → y ∈ U := by
  refine ⟨fun h p U hU ↦ ?_, fun h p U hU ↦ ?_⟩
  · obtain ⟨V, hV, hVU, hγ⟩ := h p U hU
    refine ⟨V, hV, hVU, fun y z hz hpy hyz ↦ ?_⟩
    rcases C.causalLE_iff.1 hpy with rfl | hpy
    · exact mem_of_mem_nhds hU
    rcases C.causalLE_iff.1 hyz with rfl | hyz
    · exact hVU hz
    obtain ⟨γ, hc, h0, h1, h2⟩ := hpy.exists_isCausalCurveOn_Icc hyz
    have hc' := hc.comp_mul_add_of_pos two_pos 0
    rw [preimage_mul_add_Icc two_pos] at hc'
    norm_num at hc'
    have hy := hγ _ hc' (by norm_num [h0]) (by norm_num [h2, hz])
      (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
    norm_num [h1] at hy
    exact hy
  · obtain ⟨V, hV, hVU, hrel⟩ := h p U hU
    refine ⟨V, hV, hVU, fun γ hγ h0 h1 t ht ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := hγ.causalLE_of_mem ht
    rw [h0] at h₁
    exact hrel _ _ h1 h₁ h₂

/-- Past distinction through `J`: every neighbourhood `U` of `p` contains a neighbourhood `V` of `p`
such that `x ≤ y ≤ p` with `x ∈ V` puts `y` in `U`. -/
lemma isPastDistinguishing_iff_causalLE : C.IsPastDistinguishing ↔ ∀ p, ∀ U ∈ 𝓝 p,
    ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ x ∈ V, ∀ y, C.CausalLE x y → C.CausalLE y p → y ∈ U := by
  refine ⟨fun h p U hU ↦ ?_, fun h p U hU ↦ ?_⟩
  · obtain ⟨V, hV, hVU, hγ⟩ := h p U hU
    refine ⟨V, hV, hVU, fun x hx y hxy hyp ↦ ?_⟩
    rcases C.causalLE_iff.1 hxy with rfl | hxy
    · exact hVU hx
    rcases C.causalLE_iff.1 hyp with rfl | hyp
    · exact mem_of_mem_nhds hU
    obtain ⟨γ, hc, h0, h1, h2⟩ := hxy.exists_isCausalCurveOn_Icc hyp
    have hc' := hc.comp_mul_add_of_pos two_pos 0
    rw [preimage_mul_add_Icc two_pos] at hc'
    norm_num at hc'
    have hy := hγ _ hc' (by norm_num [h0, hx]) (by norm_num [h2])
      (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
    norm_num [h1] at hy
    exact hy
  · obtain ⟨V, hV, hVU, hrel⟩ := h p U hU
    refine ⟨V, hV, hVU, fun γ hγ h0 h1 t ht ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := hγ.causalLE_of_mem ht
    rw [h1] at h₂
    exact hrel _ h0 _ h₁ h₂

@[simp]
lemma isFutureDistinguishing_reverse_iff :
    C.reverse.IsFutureDistinguishing ↔ C.IsPastDistinguishing := by
  rw [isFutureDistinguishing_iff_causalLE, isPastDistinguishing_iff_causalLE]
  simp only [reverse_causalLE_iff]
  exact forall_congr' fun p ↦ forall₂_congr fun U _ ↦ exists_congr fun V ↦
    and_congr_right' (and_congr_right' ⟨fun h x hx y hxy hyp ↦ h y x hx hyp hxy,
      fun h y z hz hyp hzy ↦ h z hz y hzy hyp⟩)

@[simp]
lemma isPastDistinguishing_reverse_iff :
    C.reverse.IsPastDistinguishing ↔ C.IsFutureDistinguishing := by
  rw [← isFutureDistinguishing_reverse_iff, reverse_reverse]

@[simp]
lemma isDistinguishing_reverse_iff : C.reverse.IsDistinguishing ↔ C.IsDistinguishing :=
  ⟨fun h ↦ ⟨C.isPastDistinguishing_reverse_iff.1 h.2, C.isFutureDistinguishing_reverse_iff.1 h.1⟩,
    fun h ↦ ⟨C.isFutureDistinguishing_reverse_iff.2 h.2, C.isPastDistinguishing_reverse_iff.2 h.1⟩⟩

lemma isDistinguishing_iff_and :
    C.IsDistinguishing ↔ C.IsFutureDistinguishing ∧ C.IsPastDistinguishing :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- **Distinction through the curves through `p`**, O'Neill's form of Minguzzi's Definition 2.16:
every neighbourhood `U` of `p` contains a neighbourhood `V` of `p` such that a causal curve through
`p` with both ends in `V` stays in `U`. -/
lemma isDistinguishing_iff : C.IsDistinguishing ↔ ∀ p, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧
    ∀ γ : ℝ → M, C.IsCausalCurveOn γ (Icc 0 1) → p ∈ γ '' Icc 0 1 → γ 0 ∈ V → γ 1 ∈ V →
      MapsTo γ (Icc 0 1) U := by
  refine ⟨fun h p U hU ↦ ?_, fun h ↦ ⟨fun p U hU ↦ ?_, fun p U hU ↦ ?_⟩⟩
  · obtain ⟨V₁, hV₁, hV₁U, h₁⟩ := C.isFutureDistinguishing_iff_causalLE.1 h.1 p U hU
    obtain ⟨V₂, hV₂, -, h₂⟩ := C.isPastDistinguishing_iff_causalLE.1 h.2 p U hU
    refine ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, inter_subset_left.trans hV₁U, ?_⟩
    rintro γ hγ ⟨t₀, ht₀, hp⟩ h0 h1 s hs
    subst hp
    have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.2 zero_le_one
    have h₁' : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.2 zero_le_one
    rcases le_total s t₀ with hst | hts
    · exact h₂ _ h0.2 _ (hγ.causalLE_of_le h₀ hs hs.1) (hγ.causalLE_of_le hs ht₀ hst)
    · exact h₁ _ _ h1.1 (hγ.causalLE_of_le ht₀ hs hts) (hγ.causalLE_of_le hs h₁' hs.2)
  · obtain ⟨V, hV, hVU, hγ⟩ := h p U hU
    refine ⟨V, hV, hVU, fun γ hc h0 h1 ↦ hγ γ hc ⟨0, left_mem_Icc.2 zero_le_one, h0⟩ ?_ h1⟩
    rw [h0]
    exact mem_of_mem_nhds hV
  · obtain ⟨V, hV, hVU, hγ⟩ := h p U hU
    refine ⟨V, hV, hVU, fun γ hc h0 h1 ↦ hγ γ hc ⟨1, right_mem_Icc.2 zero_le_one, h1⟩ h0 ?_⟩
    rw [h1]
    exact mem_of_mem_nhds hV

section Implicit

variable {C}

/-- **Strongly causal ⇒ distinguishing** (Minguzzi, Theorem 2.47). -/
lemma IsStronglyCausalOn.isDistinguishing (h : C.IsStronglyCausalOn univ) :
    C.IsDistinguishing :=
  C.isDistinguishing_iff.2 fun p U hU ↦
    let ⟨V, hV, hVU, hγ⟩ := h p (mem_univ p) U hU
    ⟨V, hV, hVU, fun γ hc _ h0 h1 ↦ hγ γ hc h0 h1⟩

/-- **Future distinguishing ⇒ causal**: a closed causal curve through `p` leaves a neighbourhood
of `p` and returns to `p`. -/
lemma IsFutureDistinguishing.isCausal (h : C.IsFutureDistinguishing) : C.IsCausal := by
  have := I.t1Space M
  rintro p ⟨γ, hγ, h0, h1⟩
  obtain ⟨t, ht, hne⟩ := hγ.exists_ne zero_lt_one
  obtain ⟨V, hV, -, hmaps⟩ :=
    h p _ (isOpen_compl_singleton.mem_nhds fun h' ↦ hne (h0.trans h').symm)
  have h1V : γ 1 ∈ V := by
    rw [h1]
    exact mem_of_mem_nhds hV
  exact hmaps γ hγ h0 h1V ht rfl

/-- **Past distinguishing ⇒ causal.** -/
lemma IsPastDistinguishing.isCausal (h : C.IsPastDistinguishing) : C.IsCausal :=
  C.isCausal_reverse_iff.1 (C.isFutureDistinguishing_reverse_iff.2 h).isCausal

/-- **Distinguishing ⇒ causal** (Minguzzi, Theorem 2.47). -/
lemma IsDistinguishing.isCausal (h : C.IsDistinguishing) : C.IsCausal :=
  h.isFutureDistinguishing.isCausal

/-- Future distinction passes to narrower cones. -/
lemma IsFutureDistinguishing.mono_cone {C' : ConeStructure I M}
    (h : C'.IsFutureDistinguishing) (hC : C ≤ C') : C.IsFutureDistinguishing :=
  C.isFutureDistinguishing_iff_causalLE.2 fun p U hU ↦
    let ⟨V, hV, hVU, hrel⟩ := C'.isFutureDistinguishing_iff_causalLE.1 h p U hU
    ⟨V, hV, hVU, fun y z hz hpy hyz ↦ hrel y z hz (hpy.mono_cone hC) (hyz.mono_cone hC)⟩

/-- Past distinction passes to narrower cones. -/
lemma IsPastDistinguishing.mono_cone {C' : ConeStructure I M}
    (h : C'.IsPastDistinguishing) (hC : C ≤ C') : C.IsPastDistinguishing :=
  C.isPastDistinguishing_iff_causalLE.2 fun p U hU ↦
    let ⟨V, hV, hVU, hrel⟩ := C'.isPastDistinguishing_iff_causalLE.1 h p U hU
    ⟨V, hV, hVU, fun x hx y hxy hyp ↦ hrel x hx y (hxy.mono_cone hC) (hyp.mono_cone hC)⟩

/-- Distinction passes to narrower cones. -/
lemma IsDistinguishing.mono_cone {C' : ConeStructure I M} (h : C'.IsDistinguishing)
    (hC : C ≤ C') : C.IsDistinguishing :=
  ⟨h.1.mono_cone hC, h.2.mono_cone hC⟩

/-- The restriction of a future distinguishing cone structure to an open subset is future
distinguishing: its causal curves are causal curves of the manifold. -/
lemma IsFutureDistinguishing.restrict (h : C.IsFutureDistinguishing)
    (U : TopologicalSpace.Opens M) : (C.restrict U).IsFutureDistinguishing := by
  refine (C.restrict U).isFutureDistinguishing_iff_causalLE.2 fun p W hW ↦ ?_
  obtain ⟨V, hV, -, hrel⟩ := C.isFutureDistinguishing_iff_causalLE.1 h p
    (Subtype.val '' W) (U.isOpenEmbedding'.image_mem_nhds.2 hW)
  refine ⟨W ∩ Subtype.val ⁻¹' V,
    inter_mem hW (continuous_subtype_val.continuousAt.preimage_mem_nhds hV), inter_subset_left,
    fun y z hz hpy hyz ↦ ?_⟩
  obtain ⟨y', hy', hyy'⟩ := hrel y z hz.2 hpy.of_restrict hyz.of_restrict
  rwa [← Subtype.val_injective hyy']

/-- The restriction of a past distinguishing cone structure to an open subset is past
distinguishing. -/
lemma IsPastDistinguishing.restrict (h : C.IsPastDistinguishing)
    (U : TopologicalSpace.Opens M) : (C.restrict U).IsPastDistinguishing := by
  refine (C.restrict U).isPastDistinguishing_iff_causalLE.2 fun p W hW ↦ ?_
  obtain ⟨V, hV, -, hrel⟩ := C.isPastDistinguishing_iff_causalLE.1 h p
    (Subtype.val '' W) (U.isOpenEmbedding'.image_mem_nhds.2 hW)
  refine ⟨W ∩ Subtype.val ⁻¹' V,
    inter_mem hW (continuous_subtype_val.continuousAt.preimage_mem_nhds hV), inter_subset_left,
    fun x hx y hxy hyp ↦ ?_⟩
  obtain ⟨y', hy', hyy'⟩ := hrel x hx.2 y hxy.of_restrict hyp.of_restrict
  rwa [← Subtype.val_injective hyy']

/-- The restriction of a distinguishing cone structure to an open subset is distinguishing. -/
lemma IsDistinguishing.restrict (h : C.IsDistinguishing) (U : TopologicalSpace.Opens M) :
    (C.restrict U).IsDistinguishing :=
  ⟨h.1.restrict U, h.2.restrict U⟩

end Implicit

/-- The empty cone structure is distinguishing. -/
lemma isDistinguishing_bot : (⊥ : ConeStructure I M).IsDistinguishing :=
  (isDistinguishing_iff _).2 fun _ U hU ↦ ⟨U, hU, subset_rfl, fun γ hγ _ _ _ ↦
    (not_causalPrec_bot ⟨γ, hγ, rfl, rfl⟩).elim⟩

/-!
## G. Reflectivity
-/

/-- `D_f` lies in the closure of `J`. -/
lemma mem_closure_causalLE_of_mem_closure_causalFuture
    (h : q ∈ closure (C.causalFuture {p})) :
    (p, q) ∈ closure {x : M × M | C.CausalLE x.1 x.2} :=
  map_mem_closure (f := fun y ↦ (p, y)) (by fun_prop) h
    fun _ hy ↦ C.mem_causalFuture_singleton.1 hy

/-- `D_p` lies in the closure of `J`. -/
lemma mem_closure_causalLE_of_mem_closure_causalPast (h : p ∈ closure (C.causalPast {q})) :
    (p, q) ∈ closure {x : M × M | C.CausalLE x.1 x.2} :=
  map_mem_closure (f := fun x ↦ (x, q)) (by fun_prop) h
    fun _ hy ↦ C.mem_causalPast_singleton.1 hy

/-- **Reflectivity is Minguzzi's Definition 2.15**: `D_f` and `D_p` are the closure of `J`. -/
lemma isReflective_iff : C.IsReflective ↔
    {x : M × M | x.2 ∈ closure (C.causalFuture {x.1})} =
        closure {x : M × M | C.CausalLE x.1 x.2} ∧
      {x : M × M | x.1 ∈ closure (C.causalPast {x.2})} =
        closure {x : M × M | C.CausalLE x.1 x.2} := by
  refine ⟨fun h ↦ ⟨Subset.antisymm
    (fun x hx ↦ C.mem_closure_causalLE_of_mem_closure_causalFuture hx) fun x hx ↦ h.1 hx,
    Subset.antisymm
      (fun x hx ↦ C.mem_closure_causalLE_of_mem_closure_causalPast hx) fun x hx ↦ h.2 hx⟩,
    fun h ↦ ⟨fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩⟩
  · rw [← h.1] at hpq
    exact hpq
  · rw [← h.2] at hpq
    exact hpq

/-- A cone structure with `J` closed is reflective: `J`, its closure, `D_f` and `D_p` agree. -/
lemma isReflective_of_isClosed (hJ : IsClosed {x : M × M | C.CausalLE x.1 x.2}) :
    C.IsReflective where
  mem_closure_causalFuture p q hpq := by
    rw [hJ.closure_eq] at hpq
    exact subset_closure (C.mem_causalFuture_singleton.2 hpq)
  mem_closure_causalPast p q hpq := by
    rw [hJ.closure_eq] at hpq
    exact subset_closure (C.mem_causalPast_singleton.2 hpq)

section Implicit

variable {C}

/-- **Reflectivity gives `D_f = D_p`** (Minguzzi, Proposition 2.16, p. 41): both are the closure
of `J`. -/
lemma IsReflective.mem_closure_causalFuture_iff (h : C.IsReflective) :
    q ∈ closure (C.causalFuture {p}) ↔ p ∈ closure (C.causalPast {q}) :=
  ⟨fun hpq ↦ h.2 (C.mem_closure_causalLE_of_mem_closure_causalFuture hpq),
    fun hpq ↦ h.1 (C.mem_closure_causalLE_of_mem_closure_causalPast hpq)⟩

/-- Time reversal keeps a cone structure reflective: it swaps `D_f` and `D_p`. -/
lemma IsReflective.reverse (h : C.IsReflective) : C.reverse.IsReflective where
  mem_closure_causalFuture p q hpq := by
    rw [closure_reverse_causalLE] at hpq
    rw [reverse_causalFuture]
    exact h.2 hpq
  mem_closure_causalPast p q hpq := by
    rw [closure_reverse_causalLE] at hpq
    rw [reverse_causalPast]
    exact h.1 hpq

/-- Time reversal keeps a cone structure causally continuous. -/
lemma IsCausallyContinuous.reverse (h : C.IsCausallyContinuous) :
    C.reverse.IsCausallyContinuous :=
  ⟨C.isDistinguishing_reverse_iff.2 h.toIsDistinguishing, h.isReflective.reverse⟩

end Implicit

@[simp]
lemma isReflective_reverse_iff : C.reverse.IsReflective ↔ C.IsReflective :=
  ⟨fun h ↦ C.reverse_reverse ▸ h.reverse, IsReflective.reverse⟩

lemma isCausallyContinuous_iff :
    C.IsCausallyContinuous ↔ C.IsDistinguishing ∧ C.IsReflective :=
  ⟨fun h ↦ ⟨h.toIsDistinguishing, h.isReflective⟩, fun h ↦ ⟨h.1, h.2⟩⟩

@[simp]
lemma isCausallyContinuous_reverse_iff :
    C.reverse.IsCausallyContinuous ↔ C.IsCausallyContinuous :=
  ⟨fun h ↦ C.reverse_reverse ▸ h.reverse, IsCausallyContinuous.reverse⟩

/-!
## H. Causal simplicity
-/

section Implicit

variable {C}

/-- In a causally simple cone structure `J` is closed. -/
lemma IsCausallySimple.isClosed_causalLE (h : C.IsCausallySimple) :
    IsClosed {x : M × M | C.CausalLE x.1 x.2} :=
  C.orderClosedTopology_iff.1 h.orderClosedTopology

/-- In a causally simple cone structure `J⁺(K)` is closed for compact `K`. -/
lemma IsCausallySimple.isClosed_causalFuture (h : C.IsCausallySimple) {K : Set M}
    (hK : IsCompact K) : IsClosed (C.causalFuture K) :=
  C.isClosed_causalFuture_of_isClosed h.isClosed_causalLE hK

/-- In a causally simple cone structure `J⁻(K)` is closed for compact `K`. -/
lemma IsCausallySimple.isClosed_causalPast (h : C.IsCausallySimple) {K : Set M}
    (hK : IsCompact K) : IsClosed (C.causalPast K) :=
  C.isClosed_causalPast_of_isClosed h.isClosed_causalLE hK

/-- **A causally simple cone structure is Hausdorff**: the diagonal is `J ∩ J⁻¹`, closed. -/
lemma IsCausallySimple.t2Space (h : C.IsCausallySimple) : T2Space M := by
  let _ := h.isCausal.partialOrder
  have := h.orderClosedTopology
  exact OrderClosedTopology.to_t2Space (α := C.CausalOrder)

/-- **Causally simple ⇒ reflective**: `J` is its closure, `D_f` and `D_p`. -/
lemma IsCausallySimple.isReflective (h : C.IsCausallySimple) : C.IsReflective :=
  C.isReflective_of_isClosed h.isClosed_causalLE

/-- **Causally simple ⇒ strongly causal**, on a locally compact manifold: a causal curve with ends
near `p` leaving a compact neighbourhood `K` of `p` crosses `K \ int K`, which the barrier
argument forbids. -/
lemma IsCausallySimple.isStronglyCausalOn [LocallyCompactSpace M] (h : C.IsCausallySimple) :
    C.IsStronglyCausalOn univ := fun p _ U hU ↦ by
  have := h.t2Space
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds hU
  obtain ⟨V, hV, hVK⟩ := h.isCausal.exists_nhds_not_causalLE h.isClosed_causalLE
    (hKc.diff isOpen_interior) fun h' ↦ h'.2 (mem_interior_iff_mem_nhds.2 hK)
  refine ⟨V ∩ interior K, inter_mem hV (interior_mem_nhds.2 hK),
    inter_subset_right.trans (interior_subset.trans hKU), fun γ hγ h0 h1 ↦ ?_⟩
  have hS : γ '' Icc 0 1 ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    by_contra hs'
    rw [mem_union, not_or, mem_compl_iff, not_not] at hs'
    exact hVK _ h0.1 _ ⟨hs'.2, hs'.1⟩ _ h1.1 (hγ.causalLE_of_mem hs)
  have hsub := (isPreconnected_Icc.image γ hγ.continuousOn).subset_left_of_subset_union
    isOpen_interior hKc.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hS
    ⟨γ 0, mem_image_of_mem γ (left_mem_Icc.2 zero_le_one), h0.2⟩
  exact fun t ht ↦ hKU (interior_subset (hsub (mem_image_of_mem γ ht)))

/-- **Causally simple ⇒ distinguishing**, on a locally compact manifold. -/
lemma IsCausallySimple.isDistinguishing [LocallyCompactSpace M] (h : C.IsCausallySimple) :
    C.IsDistinguishing :=
  h.isStronglyCausalOn.isDistinguishing

/-- **Causally simple ⇒ causally continuous** (Minguzzi, Theorem 2.47), on a locally compact
manifold. -/
lemma IsCausallySimple.isCausallyContinuous [LocallyCompactSpace M] (h : C.IsCausallySimple) :
    C.IsCausallyContinuous :=
  ⟨h.isDistinguishing, h.isReflective⟩

end Implicit

/-- Causal simplicity is causality with `J` closed. -/
lemma isCausallySimple_iff :
    C.IsCausallySimple ↔ C.IsCausal ∧ IsClosed {x : M × M | C.CausalLE x.1 x.2} :=
  ⟨fun h ↦ ⟨h.isCausal, h.isClosed_causalLE⟩,
    fun h ↦ ⟨h.1, C.orderClosedTopology_iff.2 h.2⟩⟩

@[simp]
lemma isCausallySimple_reverse_iff : C.reverse.IsCausallySimple ↔ C.IsCausallySimple := by
  rw [isCausallySimple_iff, isCausallySimple_iff, isCausal_reverse_iff,
    isClosed_reverse_causalLE_iff]

end Manifold.ConeStructure
