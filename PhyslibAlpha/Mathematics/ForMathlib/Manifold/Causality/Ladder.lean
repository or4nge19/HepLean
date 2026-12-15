/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.LimitCurve
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.PushUp

/-!
# The causal ladder

The rungs of the causal ladder of a cone structure, in Minguzzi's definitions for closed cone
structures (`Causality/Defs.lean`), the inclusions between them, their chronological and
point-diamond forms under the hypotheses those need, and O'Neill's Lemmas 14.10 and 14.22.

## i. Overview

Distinction is by distinguishing neighbourhoods, reflectivity is `D_f = D_p = closure J`, and
global hyperbolicity asks compact causal emeralds `J⁺(K₁) ∩ J⁻(K₂)`. In one direction each, the
smooth-spacetime forms follow: distinction makes `p ↦ I^±(p)` injective up to the points with
empty `I^±(p)` (`IsFutureDistinguishing.injective_chronoFuture_iff`); injective `p ↦ I⁺(p)`
gives causality under push-up (`isCausal_of_injective_chronoFuture`); reflectivity is
`I⁺(q) ⊆ I⁺(p) ↔ I⁻(p) ⊆ I⁻(q)` under push-up and accumulation
(`isReflective_iff_chronoFuture_subset_iff`); and compact diamonds give global hyperbolicity
under chronological accessibility (`isGloballyHyperbolic_iff_compactIccSpace`). Without these
hypotheses the smooth forms are not the rungs (`Counterexample.CausalLadder`; Minguzzi's remark
after Proposition 2.21, p. 51).

Compact emeralds close `J` (Minguzzi, Theorem 2.38), without causality, and with causality they
give strong causality through a compactness argument on a barrier around the point: no causal
curve with ends near `p` may cross a compact set avoiding `p`. Neither step uses chronology,
push-up or limit curves.

**Domain of the ladder**

Minguzzi's cones are nonempty (Definition 2.2, p. 11); here they may be empty. The inclusions above
hold for every cone structure, under the topological hypotheses stated. Minguzzi's implications
into stable causality (Theorem 2.47, p. 57) do not: the empty cone structure of the circle is
globally hyperbolic, causally simple and causally continuous, and not stably causal
(`Counterexample.CausalLadder`).

Distinction and strong causality are in O'Neill's form (Definition 14.11): the curves with ends in
`V` stay in `U`. Minguzzi's Definitions 2.16 and 2.23 ask for an open `V ⊆ U` that those curves do
not leave, which implies O'Neill's form; that the two agree on closed cone structures is owed.

## ii. Key results

* `ConeStructure.isCausal_iff_antisymm`: causality is antisymmetry of `J`;
  `IsCausal.partialOrder`, `IsCausal.toCausalOrder_lt_toCausalOrder`: `J` is then a partial order
  whose strict part is O'Neill's `<`.
* `ConeStructure.isClosed_causalFuture_of_isClosed`: closed `J` closes `J^±(K)` for compact `K`
  (Minguzzi, Theorem 2.37; Minguzzi 2019b, Proposition 2.143).
* `ConeStructure.IsCausallySimple.t2Space`: a causally simple cone structure is Hausdorff.
* `ConeStructure.isClosed_causalLE_of_isCompact`: on a Hausdorff manifold compact emeralds close
  `J`; `isGloballyHyperbolic_iff_isCausallySimple`: Minguzzi's Definition 2.20 (β) is (γ).
* `ConeStructure.IsGloballyHyperbolicOn.isClosed_causalLE`: O'Neill, Lemma 14.22: the causal
  relation of `M` is closed on a globally hyperbolic open set, under chronological accessibility.
* `ConeStructure.isGloballyHyperbolic_iff_compactIccSpace`, `isGloballyHyperbolic_iff_oneill`:
  compact diamonds (Bernal–Sánchez) and O'Neill's definition, under chronological accessibility.
* `ConeStructure.not_isChronological_of_compactSpace`: O'Neill, Lemma 14.10.
* The inclusions. On a Hausdorff manifold: `IsGloballyHyperbolic.isCausallySimple`,
  `IsGloballyHyperbolic.isStronglyCausalOn`, `IsGloballyHyperbolic.isCausallyContinuous`. On a
  locally compact manifold: `IsCausallySimple.isStronglyCausalOn`,
  `IsCausallySimple.isCausallyContinuous`. For every cone structure:
  `IsCausallySimple.isReflective`, `IsStronglyCausalOn.isDistinguishing`,
  `IsDistinguishing.isCausal`, `IsStablyCausal.isCausal`, `IsCausal.isChronological`.

Beats Minguzzi's Theorem 2.38 (closed cone structures on finite-dimensional manifolds, through
compact neighbourhoods) by closing `J` from compact emeralds for every cone structure on a
Hausdorff manifold with corners modelled on a real normed space, through sequences.

## iii. Table of contents

- A. The causal ladder
- B. Causal curves and the relations
- C. Causality
- D. The causal order and closed `J`
- E. Strong causality from closed `J`
- F. Distinction
- G. Reflectivity
- H. Causal simplicity
- I. Global hyperbolicity
- J. Global hyperbolicity on a subset (O'Neill, Definition 14.20)
- K. Chronology and O'Neill's Lemma 14.10
- L. Stable causality
- M. Closedness of `J` and O'Neill's Lemma 14.22
- N. The chronological forms of distinction and reflectivity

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

/-!
## I. Global hyperbolicity
-/

section Implicit

variable {C}

/-- The causal diamonds of a globally hyperbolic cone structure are compact. -/
lemma IsGloballyHyperbolic.isCompact_diamond (h : C.IsGloballyHyperbolic) (p q : M) :
    IsCompact (C.diamond p q) :=
  h.isCompact_causalFuture_inter_causalPast isCompact_singleton isCompact_singleton

/-- A globally hyperbolic causal order has compact intervals. -/
lemma IsGloballyHyperbolic.compactIccSpace (h : C.IsGloballyHyperbolic) :
    CompactIccSpace C.CausalOrder :=
  C.compactIccSpace_iff.2 h.isCompact_diamond

/-- Time reversal keeps a cone structure globally hyperbolic: it swaps the two halves of an
emerald. -/
lemma IsGloballyHyperbolic.reverse (h : C.IsGloballyHyperbolic) :
    C.reverse.IsGloballyHyperbolic where
  isCausal := C.isCausal_reverse_iff.2 h.isCausal
  isCompact_causalFuture_inter_causalPast _ _ h₁ h₂ := by
    rw [reverse_causalFuture, reverse_causalPast, inter_comm]
    exact h.isCompact_causalFuture_inter_causalPast h₂ h₁

end Implicit

/-- `J⁺(p)` is closed when the causal emeralds are compact, on a Hausdorff manifold: a limit `q` of
`u n ∈ J⁺(p)` lies in the compact emerald `J⁺(p) ∩ J⁻({q} ∪ range u)` (Minguzzi, Theorem 2.38). -/
lemma isClosed_causalFuture_singleton_of_isCompact [T2Space M]
    (hE : ∀ ⦃K₁ K₂ : Set M⦄, IsCompact K₁ → IsCompact K₂ →
      IsCompact (C.causalFuture K₁ ∩ C.causalPast K₂)) (p : M) :
    IsClosed (C.causalFuture {p}) := by
  have := I.firstCountableTopology M
  refine isClosed_of_closure_subset fun q hq ↦ ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hq
  have hB := (hE (isCompact_singleton (x := p)) hlim.isCompact_insert_range).isClosed
  exact (hB.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ ⟨hu n,
    C.mem_causalPast.2 ⟨u n, mem_insert_of_mem _ (mem_range_self n), C.causalLE_refl _⟩⟩)).1

/-- `J⁻(q)` is closed when the causal emeralds are compact, on a Hausdorff manifold. -/
lemma isClosed_causalPast_singleton_of_isCompact [T2Space M]
    (hE : ∀ ⦃K₁ K₂ : Set M⦄, IsCompact K₁ → IsCompact K₂ →
      IsCompact (C.causalFuture K₁ ∩ C.causalPast K₂)) (q : M) :
    IsClosed (C.causalPast {q}) := by
  rw [← reverse_causalFuture]
  refine C.reverse.isClosed_causalFuture_singleton_of_isCompact (fun K₁ K₂ h₁ h₂ ↦ ?_) q
  rw [reverse_causalFuture, reverse_causalPast, inter_comm]
  exact hE h₂ h₁

/-- **Compact emeralds close `J`** (Minguzzi, Theorem 2.38, p. 48), on a Hausdorff manifold, without
causality: for `(a n, b n) → (p, q)` in `J`, the emeralds of the tails of `a` and `b` are nested,
compact and nonempty, and a point `r` of their intersection has `p ≤ r ≤ q`. No chronology,
push-up or limit curve enters. -/
lemma isClosed_causalLE_of_isCompact [T2Space M]
    (hE : ∀ ⦃K₁ K₂ : Set M⦄, IsCompact K₁ → IsCompact K₂ →
      IsCompact (C.causalFuture K₁ ∩ C.causalPast K₂)) :
    IsClosed {x : M × M | C.CausalLE x.1 x.2} := by
  have := I.firstCountableTopology M
  refine isClosed_of_closure_subset fun ⟨p, q⟩ hpq ↦ ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hpq
  have ha : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hlim
  have hb : Tendsto (fun n ↦ (u n).2) atTop (𝓝 q) := (continuous_snd.tendsto _).comp hlim
  have hK₁ : ∀ N, IsCompact (insert p (range fun n ↦ (u (n + N)).1)) := fun N ↦
    (ha.comp (tendsto_add_atTop_nat N)).isCompact_insert_range
  have hK₂ : ∀ N, IsCompact (insert q (range fun n ↦ (u (n + N)).2)) := fun N ↦
    (hb.comp (tendsto_add_atTop_nat N)).isCompact_insert_range
  have hshift : ∀ (f : ℕ → M) (N : ℕ),
      range (fun n ↦ f (n + (N + 1))) ⊆ range fun n ↦ f (n + N) := fun f N _ ⟨n, hn⟩ ↦
    ⟨n + 1, by rw [← hn]; exact congrArg f (by omega)⟩
  obtain ⟨r, hr⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun N ↦ C.causalFuture (insert p (range fun n ↦ (u (n + N)).1)) ∩
      C.causalPast (insert q (range fun n ↦ (u (n + N)).2)))
    (fun N ↦ inter_subset_inter
      (C.causalFuture_mono (insert_subset_insert (hshift (fun n ↦ (u n).1) N)))
      (C.causalPast_mono (insert_subset_insert (hshift (fun n ↦ (u n).2) N))))
    (fun N ↦ ⟨(u N).1, C.mem_causalFuture.2 ⟨(u N).1, mem_insert_of_mem _ ⟨0, by simp⟩,
      C.causalLE_refl _⟩, C.mem_causalPast.2 ⟨(u N).2, mem_insert_of_mem _ ⟨0, by simp⟩, hu N⟩⟩)
    (hE (hK₁ 0) (hK₂ 0)) (fun N ↦ (hE (hK₁ N) (hK₂ N)).isClosed)
  rw [mem_iInter] at hr
  have hpr : C.CausalLE p r := by
    by_contra hpr
    refine hpr (C.mem_causalPast_singleton.1 ((C.isClosed_causalPast_singleton_of_isCompact hE r)
      |>.mem_of_frequently_of_tendsto (frequently_atTop.2 fun N ↦ ?_) ha))
    obtain ⟨x, hx, hxr⟩ := C.mem_causalFuture.1 (hr N).1
    rcases hx with rfl | ⟨n, rfl⟩
    · exact (hpr hxr).elim
    · exact ⟨n + N, Nat.le_add_left N n, C.mem_causalPast_singleton.2 hxr⟩
  have hrq : C.CausalLE r q := by
    by_contra hrq
    refine hrq (C.mem_causalFuture_singleton.1
      ((C.isClosed_causalFuture_singleton_of_isCompact hE r)
        |>.mem_of_frequently_of_tendsto (frequently_atTop.2 fun N ↦ ?_) hb))
    obtain ⟨y, hy, hry⟩ := C.mem_causalPast.1 (hr N).2
    rcases hy with rfl | ⟨n, rfl⟩
    · exact (hrq hry).elim
    · exact ⟨n + N, Nat.le_add_left N n, C.mem_causalFuture_singleton.2 hry⟩
  exact hpr.trans hrq

section Implicit

variable {C}

/-- **The causal relation of a globally hyperbolic cone structure is closed**, on a Hausdorff
manifold. -/
lemma IsGloballyHyperbolic.isClosed_causalLE [T2Space M] (h : C.IsGloballyHyperbolic) :
    IsClosed {x : M × M | C.CausalLE x.1 x.2} :=
  C.isClosed_causalLE_of_isCompact h.isCompact_causalFuture_inter_causalPast

/-- **Globally hyperbolic ⇒ causally simple** (Minguzzi, Theorem 2.47), on a Hausdorff
manifold. -/
lemma IsGloballyHyperbolic.isCausallySimple [T2Space M] (h : C.IsGloballyHyperbolic) :
    C.IsCausallySimple :=
  C.isCausallySimple_iff.2 ⟨h.isCausal, h.isClosed_causalLE⟩

/-- **Globally hyperbolic ⇒ strongly causal** (Bernal–Sánchez), on a Hausdorff manifold. If causal
curves with ends `x n, z n → p` pass through `y n ∉ U`, the `y n` lie in the compact emerald of
`{p} ∪ range x ∪ range z`, which the barrier argument keeps away from causal curves with ends
near `p`. -/
lemma IsGloballyHyperbolic.isStronglyCausalOn [T2Space M] (h : C.IsGloballyHyperbolic) :
    C.IsStronglyCausalOn univ := fun p _ ↦ by
  have := I.firstCountableTopology M
  refine isStronglyCausalAt_iff_causalLE.2 fun U hU ↦ ?_
  obtain ⟨W, hW⟩ := (𝓝 p).exists_antitone_basis
  by_contra hbad
  have key : ∀ n, ∃ x ∈ W n, ∃ y, ∃ z ∈ W n, C.CausalLE x y ∧ C.CausalLE y z ∧ y ∉ U := by
    intro n
    by_contra hn
    push Not at hn
    exact hbad ⟨W n ∩ interior U, inter_mem (hW.mem n) (interior_mem_nhds.2 hU),
      inter_subset_right.trans interior_subset, fun x hx y z hz hxy hyz ↦
        hn x hx.1 y z hz.1 hxy hyz⟩
  choose x hx y z hz hxy hyz hyU using key
  have hxp := hW.tendsto hx
  have hzp := hW.tendsto hz
  have hK := hxp.isCompact_insert_range.union hzp.isCompact_insert_range
  obtain ⟨V, hV, hVK⟩ := h.isCausal.exists_nhds_not_causalLE h.isClosed_causalLE
    ((h.isCompact_causalFuture_inter_causalPast hK hK).diff isOpen_interior)
    fun h' ↦ h'.2 (mem_interior_iff_mem_nhds.2 hU)
  obtain ⟨n, hxn, hzn⟩ := ((hxp.eventually hV).and (hzp.eventually hV)).exists
  refine hVK _ hxn (y n) ⟨⟨C.mem_causalFuture.2 ⟨x n, Or.inl (mem_insert_of_mem _
    (mem_range_self n)), hxy n⟩, C.mem_causalPast.2 ⟨z n, Or.inr (mem_insert_of_mem _
      (mem_range_self n)), hyz n⟩⟩, fun h' ↦ hyU n (interior_subset h')⟩ _ hzn ⟨hxy n, hyz n⟩

/-- A causally convex set of a globally hyperbolic cone structure is globally hyperbolic in
O'Neill's sense (Definition 14.20), on a Hausdorff manifold. -/
lemma IsGloballyHyperbolic.isGloballyHyperbolicOn [T2Space M] (h : C.IsGloballyHyperbolic)
    {X : Set M} (hX : (C.ofCausalOrder ⁻¹' X).OrdConnected) : C.IsGloballyHyperbolicOn X where
  isStronglyCausalOn p _ := h.isStronglyCausalOn p (mem_univ p)
  isCompact_diamond p _ q _ _ := h.isCompact_diamond p q
  diamond_subset p hp q hq _ _ hr :=
    hX.out (hp : C.toCausalOrder p ∈ C.ofCausalOrder ⁻¹' X)
      (hq : C.toCausalOrder q ∈ C.ofCausalOrder ⁻¹' X)
      ⟨C.toCausalOrder_le_toCausalOrder.2 (C.mem_diamond.1 hr).1,
        C.toCausalOrder_le_toCausalOrder.2 (C.mem_diamond.1 hr).2⟩

/-- A globally hyperbolic cone structure is globally hyperbolic on `M` in O'Neill's sense, on a
Hausdorff manifold. -/
lemma IsGloballyHyperbolic.isGloballyHyperbolicOn_univ [T2Space M]
    (h : C.IsGloballyHyperbolic) : C.IsGloballyHyperbolicOn univ :=
  h.isGloballyHyperbolicOn (by rw [preimage_univ]; exact ordConnected_univ)

/-- **Globally hyperbolic ⇒ causally continuous**, on a Hausdorff manifold, without local
compactness. -/
lemma IsGloballyHyperbolic.isCausallyContinuous [T2Space M] (h : C.IsGloballyHyperbolic) :
    C.IsCausallyContinuous :=
  ⟨h.isStronglyCausalOn.isDistinguishing, h.isCausallySimple.isReflective⟩

end Implicit

/-- **Minguzzi's Definition 2.20: (β) is (γ)** (Theorem 2.38, p. 48): compact emeralds are causal
simplicity with compact causally convex hulls `J⁺(K) ∩ J⁻(K)`, on a Hausdorff manifold. -/
lemma isGloballyHyperbolic_iff_isCausallySimple [T2Space M] : C.IsGloballyHyperbolic ↔
    C.IsCausallySimple ∧ ∀ K, IsCompact K → IsCompact (C.causalFuture K ∩ C.causalPast K) := by
  refine ⟨fun h ↦ ⟨h.isCausallySimple, fun K hK ↦ h.isCompact_causalFuture_inter_causalPast hK hK⟩,
    fun ⟨h, hK⟩ ↦ ⟨h.isCausal, fun K₁ K₂ h₁ h₂ ↦ ?_⟩⟩
  exact (hK _ (h₁.union h₂)).of_isClosed_subset
    ((h.isClosed_causalFuture h₁).inter (h.isClosed_causalPast h₂))
    (inter_subset_inter (C.causalFuture_mono subset_union_left)
      (C.causalPast_mono subset_union_right))

@[simp]
lemma isGloballyHyperbolic_reverse_iff :
    C.reverse.IsGloballyHyperbolic ↔ C.IsGloballyHyperbolic :=
  ⟨fun h ↦ C.reverse_reverse ▸ h.reverse, IsGloballyHyperbolic.reverse⟩

/-- The empty cone structure of a Hausdorff manifold is globally hyperbolic: its emeralds are
`K₁ ∩ K₂`. -/
lemma isGloballyHyperbolic_bot [T2Space M] : (⊥ : ConeStructure I M).IsGloballyHyperbolic where
  isCausal := isCausal_bot
  isCompact_causalFuture_inter_causalPast _ _ h₁ h₂ := by
    rw [causalFuture_bot, causalPast_bot]
    exact h₁.inter h₂

/-!
## J. Global hyperbolicity on a subset (O'Neill, Definition 14.20)
-/

/-- O'Neill's Definition 14.20 at `X = M` is strong causality with compact diamonds: the diamonds
of unrelated points are empty, and those of a point with itself are the point. -/
lemma isGloballyHyperbolicOn_univ_iff : C.IsGloballyHyperbolicOn univ ↔
    C.IsStronglyCausalOn univ ∧ ∀ p q, IsCompact (C.diamond p q) := by
  refine ⟨fun h ↦ ⟨h.isStronglyCausalOn, fun p q ↦ ?_⟩,
    fun h ↦ ⟨h.1, fun p _ q _ _ ↦ h.2 p q, fun _ _ _ _ _ ↦ subset_univ _⟩⟩
  by_cases hpq : C.CausalLE p q
  · rcases C.causalLE_iff.1 hpq with rfl | hpq
    · rw [h.isStronglyCausalOn.isCausal.diamond_self]
      exact isCompact_singleton
    · exact h.isCompact_diamond p (mem_univ p) q (mem_univ q) hpq
  · rw [C.diamond_eq_empty_iff.2 hpq]
    exact isCompact_empty

@[simp]
lemma isGloballyHyperbolicOn_reverse_iff {X : Set M} :
    C.reverse.IsGloballyHyperbolicOn X ↔ C.IsGloballyHyperbolicOn X := by
  refine ⟨fun h ↦ ⟨isStronglyCausalOn_reverse_iff.1 h.1, fun p hp q hq hpq ↦ ?_,
    fun p hp q hq hpq ↦ ?_⟩, fun h ↦ ⟨isStronglyCausalOn_reverse_iff.2 h.1, fun p hp q hq hpq ↦ ?_,
    fun p hp q hq hpq ↦ ?_⟩⟩
  · rw [← reverse_diamond]
    exact h.2 q hq p hp (C.reverse_causalPrec_iff.2 hpq)
  · rw [← reverse_diamond]
    exact h.3 q hq p hp (C.reverse_causalPrec_iff.2 hpq)
  · rw [reverse_diamond]
    exact h.2 q hq p hp (C.reverse_causalPrec_iff.1 hpq)
  · rw [reverse_diamond]
    exact h.3 q hq p hp (C.reverse_causalPrec_iff.1 hpq)

/-- The empty set is globally hyperbolic. -/
@[simp]
lemma isGloballyHyperbolicOn_empty : C.IsGloballyHyperbolicOn ∅ :=
  ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- A point is a globally hyperbolic set iff strong causality holds there: it excludes a closed
causal curve through the point. -/
@[simp]
lemma isGloballyHyperbolicOn_singleton_iff :
    C.IsGloballyHyperbolicOn {p} ↔ C.IsStronglyCausalAt p := by
  refine ⟨fun h ↦ h.1 p rfl, fun h ↦ ⟨fun _ hq ↦ hq ▸ h, ?_, ?_⟩⟩ <;>
  · rintro _ rfl _ rfl hpp
    exact (h.not_causalPrec_self hpp).elim

section Implicit

variable {C} {X Y : Set M}

/-- A globally hyperbolic set is causally convex: `p ≤ r ≤ q` with `p, q ∈ X` puts `r` in `X`. -/
lemma IsGloballyHyperbolicOn.ordConnected (h : C.IsGloballyHyperbolicOn X) :
    (C.ofCausalOrder ⁻¹' X).OrdConnected := by
  refine ⟨fun a ha b hb c hc ↦ ?_⟩
  have hac : C.CausalLE (C.ofCausalOrder a) (C.ofCausalOrder c) := hc.1
  have hcb : C.CausalLE (C.ofCausalOrder c) (C.ofCausalOrder b) := hc.2
  rcases C.causalLE_iff.1 (hac.trans hcb) with hab | hab
  · rcases C.causalLE_iff.1 hac with hac' | hac'
    · rw [mem_preimage, ← hac']
      exact ha
    · rw [← hab] at hcb
      exact h.diamond_subset _ ha _ ha (hac'.trans_causalLE hcb) (C.mem_diamond.2 ⟨hac, hcb⟩)
  · exact h.diamond_subset _ ha _ hb hab (C.mem_diamond.2 ⟨hac, hcb⟩)

/-- A causally convex subset of a globally hyperbolic set is globally hyperbolic. Arbitrary
subsets need not be: the diamonds must stay inside. -/
lemma IsGloballyHyperbolicOn.mono (h : C.IsGloballyHyperbolicOn X) (hYX : Y ⊆ X)
    (hY : (C.ofCausalOrder ⁻¹' Y).OrdConnected) : C.IsGloballyHyperbolicOn Y where
  isStronglyCausalOn p hp := h.1 p (hYX hp)
  isCompact_diamond p hp q hq hpq := h.2 p (hYX hp) q (hYX hq) hpq
  diamond_subset p hp q hq _ _ hr :=
    hY.out (hp : C.toCausalOrder p ∈ C.ofCausalOrder ⁻¹' Y)
      (hq : C.toCausalOrder q ∈ C.ofCausalOrder ⁻¹' Y)
      ⟨C.toCausalOrder_le_toCausalOrder.2 (C.mem_diamond.1 hr).1,
        C.toCausalOrder_le_toCausalOrder.2 (C.mem_diamond.1 hr).2⟩

/-- The diamond of two points `p ≮ q` lies in `{p}`. -/
lemma diamond_subset_singleton_of_not_causalPrec (hpq : ¬ C.CausalPrec p q) :
    C.diamond p q ⊆ {p} := fun r hr ↦ by
  rcases C.causalLE_iff.1 (C.mem_diamond.1 hr).1 with hpr | hpr
  · exact hpr.symm
  · exact (hpq (hpr.trans_causalLE (C.mem_diamond.1 hr).2)).elim

/-- In a globally hyperbolic set the diamond of any two of its points is compact. -/
lemma IsGloballyHyperbolicOn.isCompact_diamond_of_mem (h : C.IsGloballyHyperbolicOn X)
    (hp : p ∈ X) (hq : q ∈ X) : IsCompact (C.diamond p q) := by
  by_cases hpq : C.CausalPrec p q
  · exact h.isCompact_diamond p hp q hq hpq
  · exact (subsingleton_singleton.anti (diamond_subset_singleton_of_not_causalPrec hpq)).isCompact

/-- In a globally hyperbolic set the diamond of any two of its points lies in the set. -/
lemma IsGloballyHyperbolicOn.diamond_subset_of_mem (h : C.IsGloballyHyperbolicOn X)
    (hp : p ∈ X) (hq : q ∈ X) : C.diamond p q ⊆ X := by
  by_cases hpq : C.CausalPrec p q
  · exact h.diamond_subset p hp q hq hpq
  · exact (diamond_subset_singleton_of_not_causalPrec hpq).trans (singleton_subset_iff.2 hp)

/-- The intersection of two globally hyperbolic sets is globally hyperbolic. -/
lemma IsGloballyHyperbolicOn.inter (hX : C.IsGloballyHyperbolicOn X)
    (hY : C.IsGloballyHyperbolicOn Y) : C.IsGloballyHyperbolicOn (X ∩ Y) where
  isStronglyCausalOn p hp := hX.1 p hp.1
  isCompact_diamond p hp q hq hpq := hX.2 p hp.1 q hq.1 hpq
  diamond_subset p hp q hq hpq :=
    subset_inter (hX.3 p hp.1 q hq.1 hpq) (hY.3 p hp.2 q hq.2 hpq)

end Implicit

section Manifold

variable [IsManifold I 1 M]

/-!
## K. Chronology and O'Neill's Lemma 14.10
-/

lemma isChronological_iff : C.IsChronological ↔ ∀ p, ¬ C.ChronoLT p p :=
  Iff.rfl

section Implicit

variable {C}

/-- **Causal ⇒ chronological** (O'Neill, p. 407). -/
lemma IsCausal.isChronological (h : C.IsCausal) : C.IsChronological :=
  fun p hp ↦ h p hp.causalPrec

/-- Chronology passes to narrower cones. -/
lemma IsChronological.mono_cone {C' : ConeStructure I M} (h : C'.IsChronological)
    (hC : C ≤ C') : C.IsChronological :=
  fun p hp ↦ h p (hp.mono_cone hC)

/-- The restriction of a chronological cone structure to an open subset is chronological. -/
lemma IsChronological.restrict (h : C.IsChronological) (U : TopologicalSpace.Opens M) :
    (C.restrict U).IsChronological :=
  fun _ hp ↦ h _ hp.of_restrict

/-- Strong causality implies chronology. -/
lemma IsStronglyCausalOn.isChronological (h : C.IsStronglyCausalOn univ) :
    C.IsChronological :=
  h.isCausal.isChronological

/-- A causal cone structure with `J` closed is strongly causal at every `p` lying in the open
diamond `I⁺(a) ∩ I⁻(b)` of a compact diamond `J(a, b)`. -/
lemma IsCausal.isStronglyCausalAt_of_isCompact (hC : C.IsCausal)
    (hJ : IsClosed {x : M × M | C.CausalLE x.1 x.2}) {a b : M} (ha : C.ChronoLT a p)
    (hb : C.ChronoLT p b) (hK : IsCompact (C.diamond a b)) : C.IsStronglyCausalAt p := by
  refine isStronglyCausalAt_iff_causalLE.2 fun U hU ↦ ?_
  obtain ⟨U', hU'U, hU'o, hpU'⟩ := mem_nhds_iff.1 hU
  obtain ⟨V, hV, hVK⟩ := hC.exists_nhds_not_causalLE hJ (hK.diff hU'o) fun h ↦ h.2 hpU'
  have hW : C.chronoFuture {a} ∩ C.chronoPast {b} ∈ 𝓝 p :=
    inter_mem ((C.isOpen_chronoFuture _).mem_nhds (C.mem_chronoFuture_singleton.2 ha))
      ((C.isOpen_chronoPast _).mem_nhds (C.mem_chronoPast_singleton.2 hb))
  refine ⟨V ∩ (C.chronoFuture {a} ∩ C.chronoPast {b}) ∩ U',
    inter_mem (inter_mem hV hW) (hU'o.mem_nhds hpU'), inter_subset_right.trans hU'U,
    fun x hx y z hz hxy hyz ↦ hU'U ?_⟩
  by_contra hy
  have hax : C.CausalLE a x := (C.mem_chronoFuture_singleton.1 hx.1.2.1).causalLE
  have hzb : C.CausalLE z b := (C.mem_chronoPast_singleton.1 hz.1.2.2).causalLE
  exact hVK x hx.1.1 y ⟨C.mem_diamond.2 ⟨hax.trans hxy, hyz.trans hzb⟩, hy⟩ z hz.1.1 ⟨hxy, hyz⟩

end Implicit

@[simp]
lemma isChronological_reverse_iff : C.reverse.IsChronological ↔ C.IsChronological :=
  forall_congr' fun _ ↦ not_congr C.reverse_chronoLT_iff

/-- The empty cone structure is chronological. -/
lemma isChronological_bot : (⊥ : ConeStructure I M).IsChronological :=
  fun _ ↦ not_chronoLT_bot

/-- **O'Neill, Lemma 14.10.** A nonempty compact manifold whose points all have nonempty
chronological pasts has a closed timelike curve: finitely many `I⁺(p)` cover it, and `≪` has no
minimal element among their vertices. On a manifold with boundary the hypothesis on the pasts is
forced. -/
lemma not_isChronological_of_compactSpace [CompactSpace M] [Nonempty M]
    (hI : ∀ x, (C.chronoPast {x}).Nonempty) : ¬ C.IsChronological := by
  intro hC
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p : M ↦ C.chronoFuture {p})
    (fun p ↦ C.isOpen_chronoFuture {p}) fun x _ ↦ by
      obtain ⟨p, hp⟩ := hI x
      exact mem_iUnion.2 ⟨p, C.mem_chronoFuture_singleton.2 (C.mem_chronoPast_singleton.1 hp)⟩
  have : IsTrans t fun a b : t ↦ C.ChronoLT a b := ⟨fun _ _ _ ↦ ChronoLT.trans⟩
  have : Std.Irrefl fun a b : t ↦ C.ChronoLT a b := ⟨fun a ↦ hC a⟩
  obtain ⟨p₀, hp₀, -⟩ := mem_iUnion₂.1 (ht (mem_univ (Classical.arbitrary M)))
  obtain ⟨m, -, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl
    fun a b : t ↦ C.ChronoLT a b).has_min univ ⟨⟨p₀, hp₀⟩, mem_univ _⟩
  obtain ⟨p, hp, hpm⟩ := mem_iUnion₂.1 (ht (mem_univ (m : M)))
  exact hm ⟨p, hp⟩ (mem_univ _) (C.mem_chronoFuture_singleton.1 hpm)

/-- O'Neill, Lemma 14.10, with nonempty chronological futures. -/
lemma not_isChronological_of_compactSpace_future [CompactSpace M] [Nonempty M]
    (hI : ∀ x, (C.chronoFuture {x}).Nonempty) : ¬ C.IsChronological := by
  rw [← isChronological_reverse_iff]
  exact C.reverse.not_isChronological_of_compactSpace fun x ↦ by
    rw [reverse_chronoPast]
    exact hI x

/-- **O'Neill, Lemma 14.10**, in O'Neill's setting: a nonempty compact manifold without boundary
with a timelike vector at every point has a closed timelike curve. -/
lemma not_isChronological_of_boundaryless [BoundarylessManifold I M] [CompactSpace M]
    [Nonempty M] (hC : ∀ x, (C.timelike.cone x : Set (TangentSpace I x)).Nonempty) :
    ¬ C.IsChronological :=
  C.not_isChronological_of_compactSpace fun x ↦ closure_nonempty_iff.1
    ⟨x, C.mem_closure_chronoPast_self BoundarylessManifold.isInteriorPoint (hC x)⟩

section Implicit

variable {C}

/-- At every point of a proper cone structure on a manifold without boundary, the chronological
future accumulates. -/
lemma IsProper.mem_closure_chronoFuture [BoundarylessManifold I M] (hC : C.IsProper) (x : M) :
    x ∈ closure (C.chronoFuture {x}) :=
  C.mem_closure_chronoFuture_self BoundarylessManifold.isInteriorPoint (hC.nonempty_timelike x)

/-- At every point of a proper cone structure on a manifold without boundary, the chronological
past accumulates. -/
lemma IsProper.mem_closure_chronoPast [BoundarylessManifold I M] (hC : C.IsProper) (x : M) :
    x ∈ closure (C.chronoPast {x}) :=
  C.mem_closure_chronoPast_self BoundarylessManifold.isInteriorPoint (hC.nonempty_timelike x)

/-- **O'Neill, Lemma 14.10**, for a proper cone structure on a manifold without boundary. -/
lemma IsProper.not_isChronological [BoundarylessManifold I M] [CompactSpace M] [Nonempty M]
    (hC : C.IsProper) : ¬ C.IsChronological :=
  C.not_isChronological_of_boundaryless hC.nonempty_timelike

end Implicit

/-!
## L. Stable causality
-/

section Implicit

variable {C}

/-- A stably causal cone structure is causal. -/
lemma IsStablyCausal.isCausal (h : C.IsStablyCausal) : C.IsCausal := by
  obtain ⟨C', hC', -, hcaus⟩ := h
  exact hcaus.mono_cone hC'.le

/-- A stably causal cone structure is chronological. -/
lemma IsStablyCausal.isChronological (h : C.IsStablyCausal) : C.IsChronological :=
  h.isCausal.isChronological

/-- Time reversal keeps a cone structure stably causal. -/
lemma IsStablyCausal.reverse (h : C.IsStablyCausal) : C.reverse.IsStablyCausal := by
  obtain ⟨C', h₁, h₂, h₃⟩ := h
  exact ⟨C'.reverse, h₁.reverse, h₂.reverse, C'.isCausal_reverse_iff.2 h₃⟩

/-- Stable causality passes to narrower cones. -/
lemma IsStablyCausal.mono_cone {C' : ConeStructure I M} (h : C'.IsStablyCausal)
    (hC : C ≤ C') : C.IsStablyCausal := by
  obtain ⟨C'', h₁, h₂, h₃⟩ := h
  exact ⟨C'', h₁.mono_left hC, h₂, h₃⟩

end Implicit

lemma isStablyCausal_iff : C.IsStablyCausal ↔
    ∃ C' : ConeStructure I M, C.Narrower C' ∧ C'.IsContinuous ∧ C'.IsCausal :=
  Iff.rfl

@[simp]
lemma isStablyCausal_reverse_iff : C.reverse.IsStablyCausal ↔ C.IsStablyCausal :=
  ⟨fun h ↦ by simpa using h.reverse, IsStablyCausal.reverse⟩

/-!
## M. Closedness of `J` and O'Neill's Lemma 14.22
-/

/-- If `J⁺(p)` is closed, a point `q` that is a limit of `I⁺(q)` with `I⁺(q) ⊆ I⁺(p)` lies in
`J⁺(p)`. -/
lemma causalLE_of_chronoFuture_subset (hp : IsClosed (C.causalFuture {p}))
    (hq : q ∈ closure (C.chronoFuture {q})) (h : C.chronoFuture {q} ⊆ C.chronoFuture {p}) :
    C.CausalLE p q :=
  C.mem_causalFuture_singleton.1 (hp.closure_subset (closure_mono
    (h.trans (C.chronoFuture_subset_causalFuture _)) hq))

/-- If `J⁻(q)` is closed, a point `p` that is a limit of `I⁻(p)` with `I⁻(p) ⊆ I⁻(q)` lies in
`J⁻(q)`. -/
lemma causalLE_of_chronoPast_subset (hq : IsClosed (C.causalPast {q}))
    (hp : p ∈ closure (C.chronoPast {p})) (h : C.chronoPast {p} ⊆ C.chronoPast {q}) :
    C.CausalLE p q :=
  C.mem_causalPast_singleton.1 (hq.closure_subset (closure_mono
    (h.trans (C.chronoPast_subset_causalPast _)) hp))

/-- **`J` is closed when its sections are**, if every point is a limit of its chronological past:
for `x ≪ p`, `x ≤ q` passes to the limit, and then `p ≤ q` does. -/
lemma isClosed_causalLE_of_isClosed (hJ₁ : ∀ p, IsClosed (C.causalFuture {p}))
    (hJ₂ : ∀ q, IsClosed (C.causalPast {q})) (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) :
    IsClosed {x : M × M | C.CausalLE x.1 x.2} := by
  refine isClosed_of_closure_subset fun ⟨p, q⟩ hpq ↦ ?_
  have hx : ∀ x ∈ C.chronoPast {p}, x ∈ C.causalPast {q} := fun x hx ↦ by
    have hxp := C.mem_chronoPast_singleton.1 hx
    have hq : q ∈ closure (C.causalFuture {x}) := mem_closure_iff_nhds.2 fun N hN ↦ by
      obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := mem_closure_iff_nhds.1 hpq _ (prod_mem_nhds
        ((C.isOpen_chronoFuture {x}).mem_nhds (C.mem_chronoFuture_singleton.2 hxp)) hN)
      exact ⟨b, hb, C.mem_causalFuture_singleton.2
        ((C.mem_chronoFuture_singleton.1 ha).causalLE.trans (hab : C.CausalLE a b))⟩
    exact C.mem_causalPast_singleton.2 (C.mem_causalFuture_singleton.1 ((hJ₁ x).closure_subset hq))
  exact C.mem_causalPast_singleton.1 ((hJ₂ q).closure_subset (closure_mono hx (hpast p)))

/-- Causal simplicity is causality with `J⁺(p)` and `J⁻(p)` closed, when every point is a limit
of its chronological past: `OrderClosedTopology` is `ClosedIciTopology` and `ClosedIicTopology` on
the causal order. -/
lemma isCausallySimple_iff_isClosed_causalFuture_isClosed_causalPast
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) : C.IsCausallySimple ↔
      C.IsCausal ∧ (∀ p, IsClosed (C.causalFuture {p})) ∧ ∀ q, IsClosed (C.causalPast {q}) :=
  ⟨fun h ↦ ⟨h.isCausal, fun _ ↦ h.isClosed_causalFuture isCompact_singleton,
    fun _ ↦ h.isClosed_causalPast isCompact_singleton⟩, fun h ↦
    C.isCausallySimple_iff.2 ⟨h.1, C.isClosed_causalLE_of_isClosed h.2.1 h.2.2 hpast⟩⟩

/-- Inside a set `U` whose points `p < q` have compact diamonds, a point `q ∈ U` that is a limit of
`J⁺(p)`, `p ∈ U`, lies in `J⁺(p)` when `I⁺(q)` meets `U`: near `q`, `J⁺(p) ∩ I⁻(r)` lies in the
compact diamond `J(p, r)` for `r ∈ I⁺(q) ∩ U`. -/
lemma causalLE_of_mem_closure_causalFuture [T2Space M] {U : Set M}
    (hdiam : ∀ p ∈ U, ∀ q ∈ U, C.CausalPrec p q → IsCompact (C.diamond p q)) (hp : p ∈ U)
    (hq : (C.chronoFuture {q} ∩ U).Nonempty) (hpq : q ∈ closure (C.causalFuture {p})) :
    C.CausalLE p q := by
  obtain ⟨r, hr, hrU⟩ := hq
  have hqr := C.mem_chronoFuture_singleton.1 hr
  have hcl : q ∈ closure (C.chronoPast {r} ∩ C.causalFuture {p}) :=
    (C.isOpen_chronoPast {r}).inter_closure ⟨C.mem_chronoPast_singleton.2 hqr, hpq⟩
  obtain ⟨x, hxr, hpx⟩ := closure_nonempty_iff.1 ⟨q, hcl⟩
  have hpr := (C.mem_causalFuture_singleton.1 hpx).trans_causalPrec
    (C.mem_chronoPast_singleton.1 hxr).causalPrec
  have hsub : C.chronoPast {r} ∩ C.causalFuture {p} ⊆ C.diamond p r := fun x ⟨hx, hx'⟩ ↦
    C.mem_diamond.2 ⟨C.mem_causalFuture_singleton.1 hx', (C.mem_chronoPast_singleton.1 hx).causalLE⟩
  exact (C.mem_diamond.1 ((hdiam p hp r hrU hpr).isClosed.closure_subset
    (closure_mono hsub hcl))).1

/-- Inside a set `U` whose points `p < q` have compact diamonds, a point `p` that is a limit of
`J⁻(q)`, `q ∈ U`, lies in `J⁻(q)` when `I⁻(p)` meets `U`. -/
lemma causalLE_of_mem_closure_causalPast [T2Space M] {U : Set M}
    (hdiam : ∀ p ∈ U, ∀ q ∈ U, C.CausalPrec p q → IsCompact (C.diamond p q)) (hq : q ∈ U)
    (hp : (C.chronoPast {p} ∩ U).Nonempty) (hpq : p ∈ closure (C.causalPast {q})) :
    C.CausalLE p q := by
  rw [← reverse_causalFuture] at hpq
  rw [← reverse_chronoFuture] at hp
  refine C.reverse_causalLE_iff.1 (C.reverse.causalLE_of_mem_closure_causalFuture (U := U)
    (fun a ha b hb hab ↦ ?_) hq hp hpq)
  rw [reverse_diamond]
  exact hdiam b hb a ha (C.reverse_causalPrec_iff.1 hab)

/-- **`J` is closed at `(p, q)`** inside a set `U` whose points `p < q` have compact diamonds,
when `p ∈ U` is a limit of `I⁻(p) ∩ U` and `I⁺(q)` meets `U` (O'Neill, Lemma 14.22, p. 412, for a
globally hyperbolic open set): for `x ∈ I⁻(p) ∩ U`, `x ≤ q` passes to the limit, and then
`p ≤ q` does. -/
lemma causalLE_of_mem_closure_of_isCompact_diamond [T2Space M] {U : Set M}
    (hdiam : ∀ p ∈ U, ∀ q ∈ U, C.CausalPrec p q → IsCompact (C.diamond p q)) (hq : q ∈ U)
    (hp : p ∈ closure (C.chronoPast {p} ∩ U)) (hq' : (C.chronoFuture {q} ∩ U).Nonempty)
    (hpq : (p, q) ∈ closure {x : M × M | C.CausalLE x.1 x.2}) : C.CausalLE p q := by
  have hx : C.chronoPast {p} ∩ U ⊆ C.causalPast {q} := fun x ⟨hxp, hxU⟩ ↦ by
    have hq'' : q ∈ closure (C.causalFuture {x}) := mem_closure_iff_nhds.2 fun N hN ↦ by
      obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := mem_closure_iff_nhds.1 hpq _ (prod_mem_nhds
        ((C.isOpen_chronoFuture {x}).mem_nhds
          (C.mem_chronoFuture_singleton.2 (C.mem_chronoPast_singleton.1 hxp))) hN)
      exact ⟨b, hb, C.mem_causalFuture_singleton.2
        ((C.mem_chronoFuture_singleton.1 ha).causalLE.trans (hab : C.CausalLE a b))⟩
    exact C.mem_causalPast_singleton.2 (C.causalLE_of_mem_closure_causalFuture hdiam hxU hq' hq'')
  exact C.causalLE_of_mem_closure_causalPast hdiam hq (closure_nonempty_iff.1 ⟨p, hp⟩)
    (closure_mono hx hp)

section Implicit

variable {C}

/-- **O'Neill, Lemma 14.22**: the causal relation of `M` is closed on a globally hyperbolic open
set `U` whose points have chronological futures meeting `U` and are limits of their chronological
pasts. O'Neill assumes a smooth metric; strong causality is not used. -/
lemma IsGloballyHyperbolicOn.isClosed_causalLE [T2Space M] {U : Set M}
    (h : C.IsGloballyHyperbolicOn U) (hU : IsOpen U)
    (hfut : ∀ x ∈ U, (C.chronoFuture {x} ∩ U).Nonempty)
    (hpast : ∀ x ∈ U, x ∈ closure (C.chronoPast {x})) :
    IsClosed {x : U × U | C.CausalLE x.1 x.2} :=
  isClosed_of_closure_subset fun x hx ↦ C.causalLE_of_mem_closure_of_isCompact_diamond
    h.isCompact_diamond x.2.2
    (by rw [inter_comm]; exact hU.inter_closure ⟨x.1.2, hpast _ x.1.2⟩) (hfut _ x.2.2)
    (map_mem_closure (f := fun x : U × U ↦ ((x.1 : M), (x.2 : M))) (by fun_prop) hx
      fun _ hy ↦ hy)

end Implicit

/-- **Compact diamonds close `J`**, when every point has a nonempty chronological future and is a
limit of its chronological past (O'Neill, Lemma 14.22, at `U = M`). -/
lemma isClosed_causalLE_of_isCompact_diamond [T2Space M]
    (hdiam : ∀ p q, IsCompact (C.diamond p q)) (hfut : ∀ x, (C.chronoFuture {x}).Nonempty)
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) :
    IsClosed {x : M × M | C.CausalLE x.1 x.2} :=
  isClosed_of_closure_subset fun _ hx ↦ C.causalLE_of_mem_closure_of_isCompact_diamond (U := univ)
    (fun p _ q _ _ ↦ hdiam p q) (mem_univ _) (by rw [inter_univ]; exact hpast _)
    (by rw [inter_univ]; exact hfut _) hx

/-- **Compact diamonds give compact emeralds** (Minguzzi, Proposition 2.21, p. 51), when every
point has a nonempty chronological future and is a limit of its chronological past: finitely many
`I⁺(q)` cover `K₁` and `I⁻(r)` cover `K₂`, and the emerald lies in the union of the diamonds
`J(q, r)`. -/
lemma isCompact_causalFuture_inter_causalPast_of_isCompact_diamond [T2Space M]
    (hdiam : ∀ p q, IsCompact (C.diamond p q)) (hfut : ∀ x, (C.chronoFuture {x}).Nonempty)
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) {K₁ K₂ : Set M} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) : IsCompact (C.causalFuture K₁ ∩ C.causalPast K₂) := by
  have hJ := C.isClosed_causalLE_of_isCompact_diamond hdiam hfut hpast
  obtain ⟨t₁, ht₁⟩ := hK₁.elim_finite_subcover (fun q ↦ C.chronoFuture {q})
    (fun q ↦ C.isOpen_chronoFuture {q}) fun a _ ↦ by
      obtain ⟨q, hq⟩ := closure_nonempty_iff.1 ⟨a, hpast a⟩
      exact mem_iUnion.2 ⟨q, C.mem_chronoFuture_singleton.2 (C.mem_chronoPast_singleton.1 hq)⟩
  obtain ⟨t₂, ht₂⟩ := hK₂.elim_finite_subcover (fun r ↦ C.chronoPast {r})
    (fun r ↦ C.isOpen_chronoPast {r}) fun b _ ↦ by
      obtain ⟨r, hr⟩ := hfut b
      exact mem_iUnion.2 ⟨r, C.mem_chronoPast_singleton.2 (C.mem_chronoFuture_singleton.1 hr)⟩
  refine IsCompact.of_isClosed_subset (t₁.finite_toSet.isCompact_biUnion fun q _ ↦
    t₂.finite_toSet.isCompact_biUnion fun r _ ↦ hdiam q r)
    ((C.isClosed_causalFuture_of_isClosed hJ hK₁).inter (C.isClosed_causalPast_of_isClosed hJ hK₂))
    ?_
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨a, ha, hax⟩ := C.mem_causalFuture.1 hx₁
  obtain ⟨b, hb, hxb⟩ := C.mem_causalPast.1 hx₂
  obtain ⟨q, hq, haq⟩ := mem_iUnion₂.1 (ht₁ ha)
  obtain ⟨r, hr, hbr⟩ := mem_iUnion₂.1 (ht₂ hb)
  exact mem_iUnion₂.2 ⟨q, hq, mem_iUnion₂.2 ⟨r, hr, C.mem_diamond.2
    ⟨(C.mem_chronoFuture_singleton.1 haq).causalLE.trans hax,
      hxb.trans (C.mem_chronoPast_singleton.1 hbr).causalLE⟩⟩⟩

/-- **Global hyperbolicity through compact diamonds** (Bernal–Sánchez; Minguzzi, Corollary 2.4,
p. 52): causality with Mathlib's `CompactIccSpace` on the causal order, when every point has a
nonempty chronological future and is a limit of its chronological past. Without these the
compact diamonds do not suffice (Minguzzi, Proposition 2.21). -/
lemma isGloballyHyperbolic_iff_compactIccSpace [T2Space M]
    (hfut : ∀ x, (C.chronoFuture {x}).Nonempty) (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) :
    C.IsGloballyHyperbolic ↔ C.IsCausal ∧ CompactIccSpace C.CausalOrder :=
  ⟨fun h ↦ ⟨h.isCausal, h.compactIccSpace⟩, fun h ↦ ⟨h.1, fun _ _ h₁ h₂ ↦
    C.isCompact_causalFuture_inter_causalPast_of_isCompact_diamond (C.compactIccSpace_iff.1 h.2)
      hfut hpast h₁ h₂⟩⟩

/-- **Global hyperbolicity is O'Neill's** (strong causality and compact diamonds, p. 411), when
every point has a nonempty chronological future and is a limit of its chronological past. -/
lemma isGloballyHyperbolic_iff_oneill [T2Space M] (hfut : ∀ x, (C.chronoFuture {x}).Nonempty)
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) : C.IsGloballyHyperbolic ↔
      C.IsStronglyCausalOn univ ∧ ∀ p q, IsCompact (C.diamond p q) :=
  ⟨fun h ↦ ⟨h.isStronglyCausalOn, h.isCompact_diamond⟩, fun h ↦
    (C.isGloballyHyperbolic_iff_compactIccSpace hfut hpast).2
      ⟨h.1.isCausal, C.compactIccSpace_iff.2 h.2⟩⟩

/-- Global hyperbolicity is O'Neill's Definition 14.20 at `X = M`, when every point has a nonempty
chronological future and is a limit of its chronological past. -/
lemma isGloballyHyperbolic_iff_isGloballyHyperbolicOn_univ [T2Space M]
    (hfut : ∀ x, (C.chronoFuture {x}).Nonempty) (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) :
    C.IsGloballyHyperbolic ↔ C.IsGloballyHyperbolicOn univ := by
  rw [C.isGloballyHyperbolic_iff_oneill hfut hpast, isGloballyHyperbolicOn_univ_iff]

/-- Global hyperbolicity through compact diamonds for a proper cone structure on a Hausdorff
manifold without boundary (O'Neill's setting). -/
lemma IsProper.isGloballyHyperbolic_iff_compactIccSpace [T2Space M] [BoundarylessManifold I M]
    {C : ConeStructure I M} (hC : C.IsProper) :
    C.IsGloballyHyperbolic ↔ C.IsCausal ∧ CompactIccSpace C.CausalOrder :=
  C.isGloballyHyperbolic_iff_compactIccSpace
    (fun x ↦ closure_nonempty_iff.1 ⟨x, hC.mem_closure_chronoFuture x⟩) hC.mem_closure_chronoPast

/-!
## N. The chronological forms of distinction and reflectivity
-/

section Implicit

variable {C}

/-- Under future distinction, points that are limits of their chronological futures and have the
same chronological future agree. -/
lemma IsFutureDistinguishing.eq_of_chronoFuture_eq [T2Space M] (h : C.IsFutureDistinguishing)
    (hp : p ∈ closure (C.chronoFuture {p})) (hq : q ∈ closure (C.chronoFuture {q}))
    (hpq : C.chronoFuture {p} = C.chronoFuture {q}) : p = q := by
  by_contra hne
  obtain ⟨U, W, hU, hW, hqU, hpW, hUW⟩ := t2_separation (Ne.symm hne)
  obtain ⟨V, hV, -, hrel⟩ :=
    C.isFutureDistinguishing_iff_causalLE.1 h q U (hU.mem_nhds hqU)
  rw [← hpq] at hq
  rw [hpq] at hp
  obtain ⟨z, hzV, hz⟩ := mem_closure_iff_nhds.1 hq V hV
  obtain ⟨u, ⟨huW, huz⟩, hu⟩ := mem_closure_iff_nhds.1 hp (W ∩ C.chronoPast {z}) (inter_mem
    (hW.mem_nhds hpW) ((C.isOpen_chronoPast {z}).mem_nhds
      (C.mem_chronoPast_singleton.2 (C.mem_chronoFuture_singleton.1 hz))))
  exact disjoint_left.1 hUW (hrel u z hzV (C.mem_chronoFuture_singleton.1 hu).causalLE
    (C.mem_chronoPast_singleton.1 huz).causalLE) huW

/-- **Future distinction separates chronological futures, up to the points without one**: on a
Hausdorff manifold, `p ↦ I⁺(p)` is injective iff at most one point has an empty chronological
future. If `I⁺(p) = I⁺(q)` is nonempty, a timelike curve from `q` passes near `p` and returns near
`q`. Push-up is not needed. -/
lemma IsFutureDistinguishing.injective_chronoFuture_iff [T2Space M]
    (h : C.IsFutureDistinguishing) : (Function.Injective fun p ↦ C.chronoFuture {p}) ↔
      {p | C.chronoFuture {p} = ∅}.Subsingleton := by
  refine ⟨fun hi p hp q hq ↦ hi (hp.trans hq.symm), fun hs p q hpq ↦ ?_⟩
  have hpq' : C.chronoFuture {p} = C.chronoFuture {q} := hpq
  rcases (C.chronoFuture {p}).eq_empty_or_nonempty with he | ⟨r, hr⟩
  · exact hs he (hpq'.symm.trans he)
  · exact h.eq_of_chronoFuture_eq (C.mem_chronoFuture_singleton.1 hr).mem_closure_chronoFuture
      ((C.mem_chronoFuture_singleton.1 (hpq' ▸ hr)).mem_closure_chronoFuture) hpq'

/-- **Past distinction separates chronological pasts, up to the points without one.** -/
lemma IsPastDistinguishing.injective_chronoPast_iff [T2Space M]
    (h : C.IsPastDistinguishing) : (Function.Injective fun p ↦ C.chronoPast {p}) ↔
      {p | C.chronoPast {p} = ∅}.Subsingleton := by
  simpa only [reverse_chronoFuture] using
    (C.isFutureDistinguishing_reverse_iff.2 h).injective_chronoFuture_iff

/-- A causally simple cone structure separates chronological futures, up to the points without
one: `I⁺(p) = I⁺(q)` nonempty gives `p ≤ q ≤ p`. No Hausdorff hypothesis is needed. -/
lemma IsCausallySimple.injective_chronoFuture_iff (h : C.IsCausallySimple) :
    (Function.Injective fun p ↦ C.chronoFuture {p}) ↔
      {p | C.chronoFuture {p} = ∅}.Subsingleton := by
  refine ⟨fun hi p hp q hq ↦ hi (hp.trans hq.symm), fun hs p q hpq ↦ ?_⟩
  have hpq' : C.chronoFuture {p} = C.chronoFuture {q} := hpq
  rcases (C.chronoFuture {p}).eq_empty_or_nonempty with he | ⟨r, hr⟩
  · exact hs he (hpq'.symm.trans he)
  · exact h.isCausal.antisymm
      (C.causalLE_of_chronoFuture_subset (h.isClosed_causalFuture isCompact_singleton)
        (C.mem_chronoFuture_singleton.1 (hpq' ▸ hr)).mem_closure_chronoFuture hpq'.ge)
      (C.causalLE_of_chronoFuture_subset (h.isClosed_causalFuture isCompact_singleton)
        (C.mem_chronoFuture_singleton.1 hr).mem_closure_chronoFuture hpq'.le)

/-- A causally simple cone structure separates chronological pasts, up to the points without
one. -/
lemma IsCausallySimple.injective_chronoPast_iff (h : C.IsCausallySimple) :
    (Function.Injective fun p ↦ C.chronoPast {p}) ↔ {p | C.chronoPast {p} = ∅}.Subsingleton := by
  simpa only [reverse_chronoFuture] using
    (C.isCausallySimple_reverse_iff.2 h).injective_chronoFuture_iff

/-- **Injective chronological futures give causality** under future push-up `J ∘ I ⊆ I`: the
points of a closed causal curve share their chronological future. Without push-up this fails
(`Counterexample.CausalLadder.not_forall_injective_chronoFuture_isCausal`). -/
lemma isCausal_of_injective_chronoFuture
    (hP : ∀ ⦃a b c : M⦄, C.CausalLE a b → C.ChronoLT b c → C.ChronoLT a c)
    (h : Function.Injective fun p ↦ C.chronoFuture {p}) : C.IsCausal := by
  rintro p ⟨γ, hγ, h0, h1⟩
  obtain ⟨t, ht, hne⟩ := hγ.exists_ne zero_lt_one
  obtain ⟨h₁, h₂⟩ := hγ.causalLE_of_mem ht
  rw [h0] at h₁ hne
  rw [h1] at h₂
  refine hne (h (Subset.antisymm (fun r hr ↦ ?_) fun r hr ↦ ?_))
  · exact C.mem_chronoFuture_singleton.2 (hP h₁ (C.mem_chronoFuture_singleton.1 hr))
  · exact C.mem_chronoFuture_singleton.2 (hP h₂ (C.mem_chronoFuture_singleton.1 hr))

/-- **Injective chronological pasts give causality** under past push-up `I ∘ J ⊆ I`. -/
lemma isCausal_of_injective_chronoPast
    (hP : ∀ ⦃a b c : M⦄, C.ChronoLT a b → C.CausalLE b c → C.ChronoLT a c)
    (h : Function.Injective fun p ↦ C.chronoPast {p}) : C.IsCausal := by
  refine C.isCausal_reverse_iff.1 (isCausal_of_injective_chronoFuture (C := C.reverse)
    (fun a b c hab hbc ↦ C.reverse_chronoLT_iff.2 (hP (C.reverse_chronoLT_iff.1 hbc)
      (C.reverse_causalLE_iff.1 hab))) ?_)
  simpa only [reverse_chronoFuture] using h

end Implicit

/-- **`D_f = D_p` gives reflectivity** when every point is a limit of its chronological future
(Minguzzi, Proposition 2.16, p. 41): for `q' ≫ q`, points near `p` lie in `J⁻(q')`, so
`(p, q') ∈ D_p = D_f`, and `q' → q`. -/
lemma isReflective_of_mem_closure_causalFuture_iff
    (hfut : ∀ x, x ∈ closure (C.chronoFuture {x}))
    (h : ∀ p q, q ∈ closure (C.causalFuture {p}) ↔ p ∈ closure (C.causalPast {q})) :
    C.IsReflective := by
  have hf : ∀ ⦃p q⦄, (p, q) ∈ closure {x : M × M | C.CausalLE x.1 x.2} →
      q ∈ closure (C.causalFuture {p}) := fun p q hpq ↦ by
    refine closure_minimal (fun q' hq' ↦ (h p q').2 (mem_closure_iff_nhds.2 fun N hN ↦ ?_))
      isClosed_closure (hfut q)
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := mem_closure_iff_nhds.1 hpq _ (prod_mem_nhds hN
      ((C.isOpen_chronoPast {q'}).mem_nhds
        (C.mem_chronoPast_singleton.2 (C.mem_chronoFuture_singleton.1 hq'))))
    exact ⟨a, ha, C.mem_causalPast_singleton.2
      ((hab : C.CausalLE a b).trans (C.mem_chronoPast_singleton.1 hb).causalLE)⟩
  exact ⟨hf, fun p q hpq ↦ (h p q).1 (hf hpq)⟩

/-- **`D_f = D_p` gives reflectivity** when every point is a limit of its chronological past. -/
lemma isReflective_of_mem_closure_causalPast_iff
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x}))
    (h : ∀ p q, q ∈ closure (C.causalFuture {p}) ↔ p ∈ closure (C.causalPast {q})) :
    C.IsReflective := by
  refine C.isReflective_reverse_iff.1 (C.reverse.isReflective_of_mem_closure_causalFuture_iff
    (fun x ↦ by rw [reverse_chronoFuture]; exact hpast x) fun p q ↦ ?_)
  rw [reverse_causalFuture, reverse_causalPast]
  exact (h q p).symm

/-- **`D_f` through `I⁺`** (Minguzzi 2019b, p. 121), one direction: under future push-up
`J ∘ I ⊆ I`, a limit `q` of `J⁺(p)` has `I⁺(q) ⊆ I⁺(p)`. -/
lemma chronoFuture_subset_of_mem_closure_causalFuture
    (hP : ∀ ⦃a b c : M⦄, C.CausalLE a b → C.ChronoLT b c → C.ChronoLT a c)
    (h : q ∈ closure (C.causalFuture {p})) : C.chronoFuture {q} ⊆ C.chronoFuture {p} :=
  fun r hr ↦ by
    obtain ⟨x, hxr, hpx⟩ := mem_closure_iff_nhds.1 h _ ((C.isOpen_chronoPast {r}).mem_nhds
      (C.mem_chronoPast_singleton.2 (C.mem_chronoFuture_singleton.1 hr)))
    exact C.mem_chronoFuture_singleton.2
      (hP (C.mem_causalFuture_singleton.1 hpx) (C.mem_chronoPast_singleton.1 hxr))

/-- **`D_f` through `I⁺`**, the other direction: when `q` is a limit of `I⁺(q)`, `I⁺(q) ⊆ I⁺(p)`
makes `q` a limit of `J⁺(p)`. -/
lemma mem_closure_causalFuture_of_chronoFuture_subset (hq : q ∈ closure (C.chronoFuture {q}))
    (h : C.chronoFuture {q} ⊆ C.chronoFuture {p}) : q ∈ closure (C.causalFuture {p}) :=
  closure_mono (h.trans (C.chronoFuture_subset_causalFuture _)) hq

/-- **Reflectivity through `I^±`**: for a cone structure with push-up `J ∘ I ⊆ I` and
`I ∘ J ⊆ I` whose points are limits of their chronological futures and pasts, reflectivity is
`I⁺(q) ⊆ I⁺(p) ↔ I⁻(p) ⊆ I⁻(q)`, the smooth-spacetime definition. -/
lemma isReflective_iff_chronoFuture_subset_iff
    (hJI : ∀ ⦃a b c : M⦄, C.CausalLE a b → C.ChronoLT b c → C.ChronoLT a c)
    (hIJ : ∀ ⦃a b c : M⦄, C.ChronoLT a b → C.CausalLE b c → C.ChronoLT a c)
    (hfut : ∀ x, x ∈ closure (C.chronoFuture {x})) (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) :
    C.IsReflective ↔
      ∀ p q, C.chronoFuture {q} ⊆ C.chronoFuture {p} ↔ C.chronoPast {p} ⊆ C.chronoPast {q} := by
  have hf : ∀ p q, q ∈ closure (C.causalFuture {p}) ↔ C.chronoFuture {q} ⊆ C.chronoFuture {p} :=
    fun p q ↦ ⟨C.chronoFuture_subset_of_mem_closure_causalFuture hJI,
      C.mem_closure_causalFuture_of_chronoFuture_subset (hfut q)⟩
  have hp : ∀ p q, p ∈ closure (C.causalPast {q}) ↔ C.chronoPast {p} ⊆ C.chronoPast {q} :=
    fun p q ↦ by
      rw [← reverse_causalFuture, ← reverse_chronoFuture, ← reverse_chronoFuture]
      exact ⟨C.reverse.chronoFuture_subset_of_mem_closure_causalFuture
        (fun a b c hab hbc ↦ C.reverse_chronoLT_iff.2 (hIJ (C.reverse_chronoLT_iff.1 hbc)
          (C.reverse_causalLE_iff.1 hab))),
        C.reverse.mem_closure_causalFuture_of_chronoFuture_subset
          (by rw [reverse_chronoFuture]; exact hpast p)⟩
  refine ⟨fun h p q ↦ ?_, fun h ↦ C.isReflective_of_mem_closure_causalFuture_iff hfut
    fun p q ↦ ?_⟩
  · rw [← hf, ← hp]
    exact h.mem_closure_causalFuture_iff
  · rw [hf, hp]
    exact h p q

end Manifold

end Manifold.ConeStructure
