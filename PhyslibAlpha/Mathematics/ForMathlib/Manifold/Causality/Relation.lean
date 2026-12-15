/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Curve

/-!
# The causal relations

Concatenation of causal curves identifies geometric reachability with the causal preorder.

## i. Overview

The relations `J` (`CausalLE`), `I` (`ChronoLT`) and O'Neill's `<` (`CausalPrec`) of a cone
structure. Causal and timelike curves concatenate, so `<` and `≪` are transitive and `J` is
O'Neill's `p = q ∨ p < q`; a timelike curve is causal, so `I ⊆ J`; a timelike curve passes
through a point between its ends. Time reversal swaps the future and the past, and an open
subset's intrinsic relations imply those of the manifold. The causal order carries `J` as Mathlib's
`Preorder`, with `Set.Ici`, `Set.Iic`, `Set.Icc`, `upperClosure` and `lowerClosure` as `J⁺(p)`,
`J⁻(p)`, `J(p, q)`, `J⁺(A)` and `J⁻(A)`.

The sets `J±(A)` and `I±(A)` are monotone in `A` and in the cone structure, are unions over the
points of `A`, and are computed on `∅`, `univ`, unions and reversal; the diamonds are monotone in
the cone structure; the empty cone structure `⊥` has no causal curve. The future horismos
`E⁺(A) = J⁺(A) \ I⁺(A)` lies in `J⁺(A)` and misses `I⁺(A)`, and is neither monotone in `A` nor a
union over its points: in Minkowski space with `p ≪ q`, `q ∈ E⁺({q})` and `q ∉ E⁺({p, q})`. The
simp normal form of a membership is the existential over `A` (`mem_causalFuture`); the point
versions (`mem_causalFuture_singleton`) are not simp lemmas.

No hypothesis on the cone structure is used: every statement holds for every cone structure, at
any regularity, where O'Neill proves them for smooth metrics. There is one relation of each kind in
the library: a time-oriented Lorentzian metric acts through its cone structure
(`PseudoRiemannian.TimeOrientation.coneStructure`), and chains of `C¹` future causal segments relate
points by `J` (`ConeStructure.causalPrec_of_contMDiff`).

## ii. Key results

* `ConeStructure.CausalPrec.trans`, `ConeStructure.ChronoLT.trans`: concatenation.
* `ConeStructure.causalPrec_of_contMDiff`, `ConeStructure.chronoLT_of_contMDiff`: a `C¹` curve with
  causal (timelike) velocity on `[a, b]` joins its ends by `<` (`≪`), so chains of `C¹` causal
  segments relate points by `J`, at any regularity of the cones.
* `ConeStructure.causalLE_iff`: `J` is O'Neill's `p = q ∨ p < q`.
* `ConeStructure.ChronoLT.causalPrec`, `ConeStructure.chronoFuture_subset_causalFuture`: `I ⊆ J`.
* `ConeStructure.ChronoLT.exists_between`: between `p ≪ q` lies `r` with `p ≪ r ≪ q`.
* `ConeStructure.reverse_causalLE_iff`, `ConeStructure.reverse_chronoLT_iff`: reversal.
* `ConeStructure.CausalLE.of_restrict`, `ConeStructure.ChronoLT.of_restrict`: the intrinsic
  causality of an open subset implies that of the manifold.
* `ConeStructure.preimage_Ici`, `preimage_Icc`, `preimage_upperClosure`: the Mathlib bridges.
* `ConeStructure.causalPrec_iff_exists_isCausalPath`: `<` through causal paths in
  `C(unitInterval, M)`.
* `ConeStructure.chronoFuture_chronoFuture`, `ConeStructure.causalFuture_causalFuture`:
  `I⁺(I⁺(A)) = I⁺(A)` and `J⁺(J⁺(A)) = J⁺(A)` (O'Neill, Corollary 14.1), with no hypothesis.
* `ConeStructure.nonempty_diamond`, `ConeStructure.reverse_diamond`: diamonds.
* `ConeStructure.isAchronal_iff_disjoint`, `ConeStructure.subset_horismosFuture_iff`: achronal
  sets, and `A ⊆ E⁺(A)` iff `A` is achronal (O'Neill, p. 435).
* `ConeStructure.const_causalPrec`, `ConeStructure.const_chronoLT`: in a constant cone structure,
  straight segments with direction in the cone, resp. its interior.

* `causalFuture_causalFuture` and `causalPast_causalPast` follow from idempotence in
  `CausalRelation`.

## iii. Table of contents

- A. The causal relations
- B. Concatenation
- C. The causal relation
- D. Reversal
- E. The causal order
- F. Open subsets
- G. Comparison of cone structures
- H. Causal paths
- I. Sets
- J. Diamonds
- K. The horismos
- L. Achronal sets
- M. Constant cone structures

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 14, pp. 402–403, 413, 435. O'Neill proves these for smooth metrics; here they hold for
  every cone structure.
-/

/-!
## A. The causal relations
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

/-- The preimage of a compact interval under an increasing affine map. -/
lemma Set.preimage_mul_add_Icc {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    (fun t ↦ a * t + b) ⁻¹' Icc c d = Icc ((c - b) / a) ((d - b) / a) := by
  ext t
  simp only [mem_preimage, mem_Icc, div_le_iff₀ ha, le_div_iff₀ ha]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (C : ConeStructure I M) {p q r : M}

/-!
## B. Concatenation
-/

section Implicit

variable {C}

/-- A causal curve on `[a, b]`, `a < b`, joins its endpoints by `<`. -/
lemma causalPrec_of_isCausalCurveOn {γ : ℝ → M} {a b : ℝ} (hγ : C.IsCausalCurveOn γ (Icc a b))
    (hab : a < b) : C.CausalPrec (γ a) (γ b) := by
  have c := hγ.comp_mul_add_of_pos (sub_pos.2 hab) a
  rw [preimage_mul_add_Icc (sub_pos.2 hab), sub_self, zero_div,
    div_self (sub_pos.2 hab).ne'] at c
  exact ⟨_, c, by simp, by simp⟩

/-- A timelike curve on `[a, b]`, `a < b`, joins its endpoints by `≪`. -/
lemma chronoLT_of_isTimelikeCurveOn [IsManifold I 1 M] {γ : ℝ → M} {a b : ℝ}
    (hγ : C.IsTimelikeCurveOn γ (Icc a b)) (hab : a < b) : C.ChronoLT (γ a) (γ b) := by
  have c := hγ.comp_mul_add_of_pos (sub_pos.2 hab) a
  rw [preimage_mul_add_Icc (sub_pos.2 hab), sub_self, zero_div,
    div_self (sub_pos.2 hab).ne'] at c
  exact ⟨_, c, by simp, by simp⟩

/-- A `C¹` curve on `[a, b]`, `a < b`, with velocity in the cones joins its endpoints by `<`. -/
lemma causalPrec_of_contMDiffOn {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (hv : ∀ t ∈ Icc a b, (velocityWithin I γ (Icc a b) t).2 ∈ C.cone (γ t)) :
    C.CausalPrec (γ a) (γ b) :=
  causalPrec_of_isCausalCurveOn (IsPiecewiseConeCurveOn.of_contMDiffOn ordConnected_Icc hγ le_rfl
    fun _ _ _ hsub t ht ↦ hv t (hsub ht)).isCausalCurveOn hab

/-- A `C¹` curve on `ℝ` with velocity on `[a, b]`, `a < b`, in the cones joins its endpoints by
`<`. -/
lemma causalPrec_of_contMDiff {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (hv : ∀ t ∈ Icc a b, (velocity I γ t).2 ∈ C.cone (γ t)) :
    C.CausalPrec (γ a) (γ b) :=
  causalPrec_of_contMDiffOn hab hγ.contMDiffOn fun t ht ↦ by
    rw [((hγ t).mdifferentiableAt one_ne_zero).velocityWithin_eq (uniqueDiffOn_Icc hab t ht)]
    exact hv t ht

/-- A `C¹` curve on `[a, b]`, `a < b`, with timelike velocity joins its endpoints by `≪`. -/
lemma chronoLT_of_contMDiffOn [IsManifold I 1 M] {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (hv : ∀ t ∈ Icc a b, (velocityWithin I γ (Icc a b) t).2 ∈ C.timelike.cone (γ t)) :
    C.ChronoLT (γ a) (γ b) :=
  chronoLT_of_isTimelikeCurveOn (IsPiecewiseConeCurveOn.of_contMDiffOn ordConnected_Icc hγ le_rfl
    fun _ _ _ hsub t ht ↦ hv t (hsub ht)) hab

/-- A `C¹` curve on `ℝ` with timelike velocity on `[a, b]`, `a < b`, joins its endpoints by `≪`. -/
lemma chronoLT_of_contMDiff [IsManifold I 1 M] {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (hv : ∀ t ∈ Icc a b, (velocity I γ t).2 ∈ C.timelike.cone (γ t)) :
    C.ChronoLT (γ a) (γ b) :=
  chronoLT_of_contMDiffOn hab hγ.contMDiffOn fun t ht ↦ by
    rw [((hγ t).mdifferentiableAt one_ne_zero).velocityWithin_eq (uniqueDiffOn_Icc hab t ht)]
    exact hv t ht

/-- Two causal curves concatenate to a causal curve on `[0, 2]` through the common point at `1`. -/
lemma CausalPrec.exists_isCausalCurveOn_Icc (hpq : C.CausalPrec p q) (hqr : C.CausalPrec q r) :
    ∃ γ : ℝ → M, C.IsCausalCurveOn γ (Icc 0 2) ∧ γ 0 = p ∧ γ 1 = q ∧ γ 2 = r := by
  obtain ⟨γ₁, h₁, rfl, hq₁⟩ := hpq
  obtain ⟨γ₂, h₂, hq₂, rfl⟩ := hqr
  have c₂ := h₂.comp_mul_add_of_pos one_pos (-1)
  have e : (fun t : ℝ ↦ 1 * t + -1) ⁻¹' Icc 0 1 = Icc 1 2 := by
    rw [preimage_mul_add_Icc one_pos]
    norm_num
  rw [e] at c₂
  refine ⟨fun t ↦ if t ≤ 1 then γ₁ t else γ₂ (1 * t + -1),
    (h₁.congr fun t ht ↦ (ite_eq_left ht.2).symm).union_Icc (c₂.congr fun t ht ↦ ?_), ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | h
    · norm_num [hq₁, hq₂]
    · simp only [ite_eq_right (not_le.2 h)]
  · norm_num
  · norm_num [hq₁]
  · norm_num

/-- Causal curves concatenate: O'Neill's `<` is transitive. -/
lemma CausalPrec.trans (hpq : C.CausalPrec p q) (hqr : C.CausalPrec q r) : C.CausalPrec p r := by
  obtain ⟨γ, hγ, h0, -, h2⟩ := hpq.exists_isCausalCurveOn_Icc hqr
  rw [← h0, ← h2]
  exact causalPrec_of_isCausalCurveOn hγ two_pos

instance : IsTrans M C.CausalPrec := ⟨fun _ _ _ ↦ CausalPrec.trans⟩

/-- Timelike curves concatenate: `≪` is transitive. -/
lemma ChronoLT.trans [IsManifold I 1 M]
    (hpq : C.ChronoLT p q) (hqr : C.ChronoLT q r) : C.ChronoLT p r := by
  obtain ⟨γ₁, h₁, rfl, hq₁⟩ := hpq
  obtain ⟨γ₂, h₂, hq₂, rfl⟩ := hqr
  have c₂ := IsTimelikeCurveOn.comp_mul_add_of_pos h₂ one_pos (-1)
  have e : (fun t : ℝ ↦ 1 * t + -1) ⁻¹' Icc 0 1 = Icc 1 2 := by
    rw [preimage_mul_add_Icc one_pos]
    norm_num
  rw [e] at c₂
  have hγ : C.IsTimelikeCurveOn (fun t ↦ if t ≤ 1 then γ₁ t else γ₂ (1 * t + -1)) (Icc 0 2) :=
    IsPiecewiseConeCurveOn.union_Icc (IsPiecewiseConeCurveOn.congr h₁ fun t ht ↦
      (ite_eq_left ht.2).symm) (c₂.congr fun t ht ↦ ?_) le_rfl
  · have h := chronoLT_of_isTimelikeCurveOn hγ two_pos
    norm_num at h
    exact h
  · rcases eq_or_lt_of_le ht.1 with rfl | h
    · norm_num [hq₁, hq₂]
    · simp only [ite_eq_right (not_le.2 h)]

instance [IsManifold I 1 M] : IsTrans M C.ChronoLT := ⟨fun _ _ _ ↦ ChronoLT.trans⟩

/-- A timelike curve ends with a timelike velocity, so the timelike cone at the endpoint of `≪` is
nonempty. -/
lemma ChronoLT.nonempty_timelike_cone_right [IsManifold I 1 M] (h : C.ChronoLT p q) :
    (C.timelike.cone q : Set (TangentSpace I q)).Nonempty := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  obtain ⟨c, ⟨hc, hγc⟩, hc1⟩ := (((IsPiecewiseConeCurveOn.isPiecewiseContMDiffOn hγ 0 1
    subset_rfl).eventually_contMDiffOn_Icc_right zero_lt_one).and self_mem_nhdsWithin).exists
  exact ⟨_, IsPiecewiseConeCurveOn.velocityWithin_mem hγ c 1 hc1 (Icc_subset_Icc_left hc) hγc 1
    ⟨le_of_lt hc1, le_rfl⟩⟩

/-- A timelike curve starts with a timelike velocity, so the timelike cone at the start of `≪` is
nonempty. -/
lemma ChronoLT.nonempty_timelike_cone_left [IsManifold I 1 M] (h : C.ChronoLT p q) :
    (C.timelike.cone p : Set (TangentSpace I p)).Nonempty := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  obtain ⟨d, ⟨hd, hγd⟩, hd0⟩ := (((IsPiecewiseConeCurveOn.isPiecewiseContMDiffOn hγ 0 1
    subset_rfl).eventually_contMDiffOn_Icc_left zero_lt_one).and self_mem_nhdsWithin).exists
  exact ⟨_, IsPiecewiseConeCurveOn.velocityWithin_mem hγ 0 d hd0 (Icc_subset_Icc_right hd) hγd 0
    ⟨le_rfl, le_of_lt hd0⟩⟩

end Implicit

/-!
## C. The causal relation
-/

/-- `J` is O'Neill's `p ≤ q`: `p = q` or a future causal curve runs from `p` to `q`. -/
lemma causalLE_iff : C.CausalLE p q ↔ p = q ∨ C.CausalPrec p q := by
  rw [CausalLE, Relation.reflTransGen_iff_eq_or_transGen, Relation.transGen_eq_self, eq_comm]

@[refl]
lemma causalLE_refl (p : M) : C.CausalLE p p :=
  Relation.ReflTransGen.refl

section Implicit

variable {C}

lemma CausalPrec.causalLE (h : C.CausalPrec p q) : C.CausalLE p q :=
  Relation.ReflTransGen.single h

/-- Causal influence stays in the connected component of the initial point. -/
lemma CausalLE.connectedComponent_eq (h : C.CausalLE p q) :
    connectedComponent p = connectedComponent q := by
  rcases C.causalLE_iff.1 h with rfl | ⟨γ, hγ, rfl, rfl⟩
  · rfl
  exact _root_.connectedComponent_eq
    ((isPreconnected_Icc.image γ hγ.continuousOn).subset_connectedComponent
      (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
      (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)))

lemma CausalLE.trans (hpq : C.CausalLE p q) (hqr : C.CausalLE q r) : C.CausalLE p r :=
  Relation.ReflTransGen.trans hpq hqr

lemma CausalPrec.trans_causalLE (hpq : C.CausalPrec p q) (hqr : C.CausalLE q r) :
    C.CausalPrec p r := by
  rcases C.causalLE_iff.1 hqr with rfl | hqr
  · exact hpq
  · exact hpq.trans hqr

lemma CausalLE.trans_causalPrec (hpq : C.CausalLE p q) (hqr : C.CausalPrec q r) :
    C.CausalPrec p r := by
  rcases C.causalLE_iff.1 hpq with rfl | hpq
  · exact hqr
  · exact hpq.trans hqr

/-- A timelike curve is causal: `p ≪ q → p < q`. -/
lemma ChronoLT.causalPrec [IsManifold I 1 M] (h : C.ChronoLT p q) : C.CausalPrec p q :=
  h.imp fun _ hγ ↦ ⟨hγ.1.isCausalCurveOn, hγ.2⟩

lemma ChronoLT.causalLE [IsManifold I 1 M] (h : C.ChronoLT p q) : C.CausalLE p q :=
  h.causalPrec.causalLE

/-- Between chronologically related points lies a third (O'Neill, p. 402: infinitely many). -/
lemma ChronoLT.exists_between [IsManifold I 1 M]
    (h : C.ChronoLT p q) : ∃ r, C.ChronoLT p r ∧ C.ChronoLT r q := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  exact ⟨γ (1 / 2), chronoLT_of_isTimelikeCurveOn (IsPiecewiseConeCurveOn.mono hγ
      (Icc_subset_Icc_right (by norm_num)) ordConnected_Icc) (by norm_num),
    chronoLT_of_isTimelikeCurveOn (IsPiecewiseConeCurveOn.mono hγ
      (Icc_subset_Icc_left (by norm_num)) ordConnected_Icc) (by norm_num)⟩

/-- A causal curve joins two of its parameters by `<`. -/
lemma IsCausalCurveOn.causalPrec_of_lt {γ : ℝ → M} {s : Set ℝ} (hγ : C.IsCausalCurveOn γ s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) : C.CausalPrec (γ a) (γ b) :=
  causalPrec_of_isCausalCurveOn (hγ.mono (hγ.ordConnected.out ha hb) ordConnected_Icc) hab

/-- A causal curve relates its points by `J` in the order of the parameter. -/
lemma IsCausalCurveOn.causalLE_of_le {γ : ℝ → M} {s : Set ℝ} (hγ : C.IsCausalCurveOn γ s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) : C.CausalLE (γ a) (γ b) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact C.causalLE_refl _
  · exact (hγ.causalPrec_of_lt ha hb hab).causalLE

end Implicit

/-- `I⁺(A) ⊆ J⁺(A)` (O'Neill, p. 402). -/
lemma chronoFuture_subset_causalFuture [IsManifold I 1 M]
    (A : Set M) : C.chronoFuture A ⊆ C.causalFuture A :=
  fun _ ⟨p, hp, h⟩ ↦ ⟨p, hp, h.causalLE⟩

/-- `I⁻(A) ⊆ J⁻(A)`. -/
lemma chronoPast_subset_causalPast [IsManifold I 1 M]
    (A : Set M) : C.chronoPast A ⊆ C.causalPast A :=
  fun _ ⟨q, hq, h⟩ ↦ ⟨q, hq, h.causalLE⟩

/-- `A ⊆ J⁺(A)`. -/
lemma subset_causalFuture (A : Set M) : A ⊆ C.causalFuture A :=
  C.toCausalRelation.subset_causalFuture

/-- `A ⊆ J⁻(A)`. -/
lemma subset_causalPast (A : Set M) : A ⊆ C.causalPast A :=
  C.toCausalRelation.subset_causalPast

/-!
## D. Reversal
-/

/-- Reversal exchanges future and past for `<`. -/
lemma reverse_causalPrec_iff : C.reverse.CausalPrec p q ↔ C.CausalPrec q p := by
  have key : ∀ (C : ConeStructure I M) {p q : M}, C.CausalPrec q p → C.reverse.CausalPrec p q := by
    rintro C p q ⟨γ, hγ, rfl, rfl⟩
    have e : (fun t : ℝ ↦ -1 * t + 1) ⁻¹' Icc 0 1 = Icc 0 1 := by
      ext t
      simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have c := hγ.comp_mul_add_of_neg (by norm_num : (-1 : ℝ) < 0) 1
    rw [e] at c
    exact ⟨_, c, by norm_num, by norm_num⟩
  exact ⟨fun h ↦ C.reverse_reverse ▸ key C.reverse h, key C⟩

/-- Reversal exchanges future and past for `J` (O'Neill, p. 402). -/
lemma reverse_causalLE_iff : C.reverse.CausalLE p q ↔ C.CausalLE q p := by
  have h : C.reverse.CausalPrec = Function.swap C.CausalPrec := by
    ext p q
    exact C.reverse_causalPrec_iff
  rw [CausalLE, CausalLE, h, Relation.reflTransGen_swap]

/-- Reversal exchanges future and past for `≪`. -/
lemma reverse_chronoLT_iff [IsManifold I 1 M] : C.reverse.ChronoLT p q ↔ C.ChronoLT q p := by
  have key : ∀ (C : ConeStructure I M) {p q : M}, C.ChronoLT q p → C.reverse.ChronoLT p q := by
    rintro C p q ⟨γ, hγ, rfl, rfl⟩
    have c₂ := IsTimelikeCurveOn.comp_mul_add_of_pos (IsTimelikeCurveOn.comp_neg hγ) one_pos (-1)
    have e : (fun t : ℝ ↦ 1 * t + -1) ⁻¹' (Neg.neg ⁻¹' Icc 0 1) = Icc 0 1 := by
      ext t
      simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [e] at c₂
    exact ⟨_, c₂, by norm_num, by norm_num⟩
  exact ⟨fun h ↦ C.reverse_reverse ▸ key C.reverse h, key C⟩

lemma reverse_causalFuture (A : Set M) : C.reverse.causalFuture A = C.causalPast A := by
  ext q
  exact exists_congr fun _ ↦ and_congr_right' C.reverse_causalLE_iff

lemma reverse_causalPast (A : Set M) : C.reverse.causalPast A = C.causalFuture A := by
  ext q
  exact exists_congr fun _ ↦ and_congr_right' C.reverse_causalLE_iff

lemma reverse_chronoFuture [IsManifold I 1 M]
    (A : Set M) : C.reverse.chronoFuture A = C.chronoPast A := by
  ext q
  simp only [chronoFuture, chronoPast, mem_ofPred_eq]
  exact exists_congr fun _ ↦ and_congr_right' C.reverse_chronoLT_iff

lemma reverse_chronoPast [IsManifold I 1 M]
    (A : Set M) : C.reverse.chronoPast A = C.chronoFuture A := by
  ext q
  simp only [chronoFuture, chronoPast, mem_ofPred_eq]
  exact exists_congr fun _ ↦ and_congr_right' C.reverse_chronoLT_iff

/-!
## E. The causal order
-/

@[simp]
lemma toCausalOrder_symm_eq : C.toCausalOrder.symm = C.ofCausalOrder :=
  rfl

@[simp]
lemma ofCausalOrder_symm_eq : C.ofCausalOrder.symm = C.toCausalOrder :=
  rfl

@[simp]
lemma toCausalOrder_ofCausalOrder (a : C.CausalOrder) : C.toCausalOrder (C.ofCausalOrder a) = a :=
  rfl

@[simp]
lemma ofCausalOrder_toCausalOrder (p : M) : C.ofCausalOrder (C.toCausalOrder p) = p :=
  rfl

lemma toCausalOrder_inj : C.toCausalOrder p = C.toCausalOrder q ↔ p = q :=
  Iff.rfl

lemma ofCausalOrder_inj {a b : C.CausalOrder} : C.ofCausalOrder a = C.ofCausalOrder b ↔ a = b :=
  Iff.rfl

@[simp]
lemma toCausalOrder_le_toCausalOrder :
    C.toCausalOrder p ≤ C.toCausalOrder q ↔ C.CausalLE p q :=
  Iff.rfl

@[simp]
lemma causalLE_ofCausalOrder_ofCausalOrder {a b : C.CausalOrder} :
    C.CausalLE (C.ofCausalOrder a) (C.ofCausalOrder b) ↔ a ≤ b :=
  Iff.rfl

lemma toCausalOrder_le {a : C.CausalOrder} :
    C.toCausalOrder p ≤ a ↔ C.CausalLE p (C.ofCausalOrder a) :=
  Iff.rfl

lemma le_toCausalOrder {a : C.CausalOrder} :
    a ≤ C.toCausalOrder q ↔ C.CausalLE (C.ofCausalOrder a) q :=
  Iff.rfl

/-- The strict order of the causal order: `J` one way and not the other. A causal loop through
distinct points is invisible to it. -/
lemma toCausalOrder_lt_toCausalOrder :
    C.toCausalOrder p < C.toCausalOrder q ↔ C.CausalLE p q ∧ ¬ C.CausalLE q p :=
  Iff.rfl

lemma continuous_toCausalOrder : Continuous C.toCausalOrder :=
  continuous_id

lemma continuous_ofCausalOrder : Continuous C.ofCausalOrder :=
  continuous_id

lemma isOpen_preimage_toCausalOrder {s : Set C.CausalOrder} :
    IsOpen (C.toCausalOrder ⁻¹' s) ↔ IsOpen s :=
  Iff.rfl

instance instNonemptyCausalOrder [h : Nonempty M] : Nonempty C.CausalOrder :=
  h

instance instInhabitedCausalOrder [h : Inhabited M] : Inhabited C.CausalOrder :=
  h

/-- `Set.Ici` in the causal order is `J⁺(p)`. -/
lemma preimage_Ici (p : M) :
    C.toCausalOrder ⁻¹' Ici (C.toCausalOrder p) = C.causalFuture {p} := by
  ext q
  simp [causalFuture, CausalRelation.causalFuture, toCausalRelation]

/-- `Set.Iic` in the causal order is `J⁻(q)`. -/
lemma preimage_Iic (q : M) :
    C.toCausalOrder ⁻¹' Iic (C.toCausalOrder q) = C.causalPast {q} := by
  ext p
  simp [causalPast, CausalRelation.causalPast, toCausalRelation]

/-- `Set.Icc` in the causal order is the causal diamond `J(p, q)`. -/
lemma preimage_Icc (p q : M) :
    C.toCausalOrder ⁻¹' Icc (C.toCausalOrder p) (C.toCausalOrder q) = C.diamond p q := by
  rw [← Ici_inter_Iic, preimage_inter, preimage_Ici, preimage_Iic, diamond]

/-- `upperClosure` in the causal order is `J⁺(A)`. -/
lemma preimage_upperClosure (A : Set M) :
    C.toCausalOrder ⁻¹' (upperClosure (C.toCausalOrder '' A) : Set C.CausalOrder) =
      C.causalFuture A := by
  ext q
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
    exact ⟨p, hp, h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨_, ⟨p, hp, rfl⟩, h⟩

/-- `lowerClosure` in the causal order is `J⁻(A)`. -/
lemma preimage_lowerClosure (A : Set M) :
    C.toCausalOrder ⁻¹' (lowerClosure (C.toCausalOrder '' A) : Set C.CausalOrder) =
      C.causalPast A := by
  ext p
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
    exact ⟨q, hq, h⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨_, ⟨q, hq, rfl⟩, h⟩

/-!
## F. Open subsets
-/

/-- The chart of an open subset at `x` is the chart of the manifold at `x`. -/
lemma _root_.TopologicalSpace.Opens.extChartAt_subtype_apply (U : TopologicalSpace.Opens M)
    (x y : U) : extChartAt I x y = extChartAt I (x : M) y :=
  rfl

/-- The source of the chart of an open subset at `x` is the trace of the chart of the manifold. -/
lemma _root_.TopologicalSpace.Opens.extChartAt_subtype_source (U : TopologicalSpace.Opens M)
    (x : U) : (extChartAt I x).source = Subtype.val ⁻¹' (extChartAt I (x : M)).source := by
  rw [_root_.extChartAt_source, _root_.extChartAt_source]
  exact OpenPartialHomeomorph.subtypeRestr_source _ _

/-- A locally Lipschitz curve in an open subset is locally Lipschitz in the manifold. -/
lemma _root_.IsLocallyLipschitzCurveOn.subtypeVal {U : TopologicalSpace.Opens M} {γ : ℝ → U}
    {s : Set ℝ} (h : IsLocallyLipschitzCurveOn I γ s) :
    IsLocallyLipschitzCurveOn I (fun t ↦ (γ t : M)) s := by
  intro t ht
  obtain ⟨V, hV, K, hmaps, hlip⟩ := h t ht
  refine ⟨V, hV, K, fun u hu ↦ ?_, hlip⟩
  have hu' := hmaps hu
  rw [TopologicalSpace.Opens.extChartAt_subtype_source] at hu'
  exact hu'

/-- The velocity within a parameter set of a curve in an open subset is its velocity in the
manifold. -/
lemma _root_.mfderivWithin_subtypeVal_comp {U : TopologicalSpace.Opens M} (γ : ℝ → U)
    (s : Set ℝ) (t : ℝ) :
    mfderivWithin 𝓘(ℝ) I (fun u ↦ (γ u : M)) s t = mfderivWithin 𝓘(ℝ) I γ s t := by
  have h : MDifferentiableWithinAt 𝓘(ℝ) I (fun u ↦ (γ u : M)) s t ↔
      MDifferentiableWithinAt 𝓘(ℝ) I γ s t :=
    ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff γ s t
  by_cases hd : MDifferentiableWithinAt 𝓘(ℝ) I γ s t
  · exact (MDifferentiableWithinAt.mfderivWithin_abuse (h.2 hd)).trans
      (MDifferentiableWithinAt.mfderivWithin_abuse hd).symm
  · exact (mfderivWithin_zero_of_not_mdifferentiableWithinAt (mt h.1 hd)).trans
      (mfderivWithin_zero_of_not_mdifferentiableWithinAt hd).symm

/-- The inverse chart of an open subset is the inverse chart of the manifold. -/
lemma _root_.TopologicalSpace.Opens.coe_extChartAt_symm (U : TopologicalSpace.Opens M) (x : U)
    {w : E} (hw : w ∈ (extChartAt I x).target) :
    ((extChartAt I x).symm w : M) = (extChartAt I (x : M)).symm w := by
  rw [extChartAt_target] at hw
  rw [extChartAt_coe_symm, extChartAt_coe_symm]
  exact (chartAt H (x : M)).subtypeRestr_symm_apply ⟨x⟩ hw.1

/-- The coordinate changes of the tangent bundle of an open subset are those of the manifold. -/
lemma _root_.TopologicalSpace.Opens.tangentCoordChange_subtype [IsManifold I 1 M]
    (U : TopologicalSpace.Opens M) {x y z : U} (hz : z ∈ (extChartAt I x).source) :
    tangentCoordChange I x y z = tangentCoordChange I (x : M) y z := by
  rw [tangentCoordChange_def, tangentCoordChange_def]
  refine Filter.EventuallyEq.fderivWithin_eq_of_mem ?_ (extChartAt_target_subset_range x
    ((extChartAt I x).map_source hz))
  filter_upwards [extChartAt_target_mem_nhdsWithin' hz] with w hw
  simp only [Function.comp_apply]
  rw [TopologicalSpace.Opens.extChartAt_subtype_apply, U.coe_extChartAt_symm x hw]

/-- The timelike cones of the restriction of a cone structure to an open subset are those of the
cone structure: the tangent bundle of the open subset is open in that of the manifold. -/
@[simp]
lemma restrict_timelike [IsManifold I 1 M] (U : TopologicalSpace.Opens M) :
    (C.restrict U).timelike = C.timelike.restrict U := by
  ext x v
  refine (mem_timelike_cone (C.restrict U)).trans (Iff.trans ?_
    (mem_timelike_cone C (x := (x : M)) (v := v)).symm)
  set eU := trivializationAt E (TangentSpace I) x
  set e := trivializationAt E (TangentSpace I) (x : M)
  have hxU : x ∈ eU.baseSet := mem_baseSet_trivializationAt E _ x
  have hx : (x : M) ∈ e.baseSet := mem_baseSet_trivializationAt E _ (x : M)
  have hU : ∀ y ∈ eU.baseSet, ∀ u : E, eU.toOpenPartialHomeomorph.symm (y, u) ∈
      (C.restrict U).totalSet ↔ tangentCoordChange I x y y u ∈ C.cone (y : M) := fun y hy u ↦ by
    rw [← eU.mk_symm hy, mem_totalSet, ← Bundle.Trivialization.symmL_apply (R := ℝ) eU hy u,
      TangentBundle.symmL_trivializationAt_eq_core hy]
    exact Iff.rfl
  have hM : ∀ y ∈ e.baseSet, ∀ u : E, e.toOpenPartialHomeomorph.symm (y, u) ∈ C.totalSet ↔
      tangentCoordChange I (x : M) y y u ∈ C.cone y := fun y hy u ↦ by
    rw [← e.mk_symm hy, mem_totalSet, ← Bundle.Trivialization.symmL_apply (R := ℝ) e hy u,
      TangentBundle.symmL_trivializationAt_eq_core hy]
    exact Iff.rfl
  have hvU : eU ⟨x, v⟩ = ((x, (v : E)) : U × E) :=
    Prod.ext rfl (tangentCoordChange_self (I := I) (mem_extChartAt_source x))
  have hv : e ⟨(x : M), v⟩ = (((x : M), (v : E)) : M × E) :=
    Prod.ext rfl (tangentCoordChange_self (I := I) (mem_extChartAt_source (x : M)))
  rw [eU.mem_interior_iff (eU.mem_source.2 hxU), e.mem_interior_iff (e.mem_source.2 hx), hvU, hv]
  have hN : 𝓝 (((x : M), (v : E)) : M × E) =
      Filter.map (Prod.map ((↑) : U → M) (id : E → E)) (𝓝 ((x, (v : E)) : U × E)) :=
    ((U.isOpenEmbedding'.prodMap .id).map_nhds_eq (x, (v : E))).symm
  rw [hN, Filter.eventually_map]
  refine Filter.eventually_congr ?_
  filter_upwards [(continuous_fst.tendsto (x, v)).eventually (eU.open_baseSet.mem_nhds hxU)]
    with p hp
  have hp' : (p.1 : M) ∈ e.baseSet :=
    (Set.ext_iff.1 ((chartAt H (x : M)).subtypeRestr_source ⟨x⟩) p.1).1 hp
  rw [hU p.1 hp p.2, Prod.map_apply, id_eq, hM _ hp' p.2,
    U.tangentCoordChange_subtype (by rwa [extChartAt_source])]

lemma Narrower.restrict [IsManifold I 1 M] {C' : ConeStructure I M} (h : C.Narrower C')
    (U : TopologicalSpace.Opens M) : (C.restrict U).Narrower (C'.restrict U) := fun x _ hv ↦ by
  rw [SetLike.mem_coe, restrict_timelike]
  exact h x hv

section Implicit

variable {C}

lemma IsCausalCurveOn.subtypeVal {U : TopologicalSpace.Opens M} {γ : ℝ → U} {s : Set ℝ}
    (h : (C.restrict U).IsCausalCurveOn γ s) : C.IsCausalCurveOn (fun t ↦ (γ t : M)) s := by
  refine ⟨h.ordConnected, h.isLocallyLipschitzCurveOn.subtypeVal, ?_⟩
  filter_upwards [h.ae_mem_cone] with t ht
  refine ⟨(ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff γ s t).2 ht.1, ?_⟩
  have hv : (velocityWithin I (fun u ↦ (γ u : M)) s t).2 = (velocityWithin I γ s t).2 :=
    congrArg (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I (γ t : M) ↦
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) (mfderivWithin_subtypeVal_comp γ s t)
  exact (congrArg (· ∈ C.cone (γ t : M)) hv).mpr ht.2

/-- A curve in an open subset that is causal in the manifold is causal for the restriction. -/
lemma IsCausalCurveOn.of_subtypeVal {U : TopologicalSpace.Opens M} {γ : ℝ → U} {s : Set ℝ}
    (h : C.IsCausalCurveOn (fun t ↦ (γ t : M)) s) : (C.restrict U).IsCausalCurveOn γ s := by
  refine ⟨h.ordConnected, fun t ht ↦ ?_, ?_⟩
  · obtain ⟨V, hV, K, hmaps, hlip⟩ := h.isLocallyLipschitzCurveOn t ht
    refine ⟨V, hV, K, fun u hu ↦ ?_, hlip⟩
    rw [TopologicalSpace.Opens.extChartAt_subtype_source]
    exact hmaps hu
  · filter_upwards [h.ae_mem_cone] with t ht
    refine ⟨(ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff γ s t).1 ht.1, ?_⟩
    have hv : (velocityWithin I (fun u ↦ (γ u : M)) s t).2 = (velocityWithin I γ s t).2 :=
      congrArg (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I (γ t : M) ↦
        L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) (mfderivWithin_subtypeVal_comp γ s t)
    exact (congrArg (· ∈ C.cone (γ t : M)) hv).mp ht.2

/-- The intrinsic `<` of an open subset implies that of the manifold (O'Neill, p. 402). -/
lemma CausalPrec.of_restrict {U : TopologicalSpace.Opens M} {p q : U}
    (h : (C.restrict U).CausalPrec p q) : C.CausalPrec p q := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  exact ⟨_, hγ.subtypeVal, rfl, rfl⟩

/-- The intrinsic `J` of an open subset implies that of the manifold (O'Neill, p. 402). -/
lemma CausalLE.of_restrict {U : TopologicalSpace.Opens M} {p q : U}
    (h : (C.restrict U).CausalLE p q) : C.CausalLE p q := by
  unfold CausalLE at h
  induction h with
  | refl => exact C.causalLE_refl _
  | tail _ hbc ih => exact ih.trans hbc.of_restrict.causalLE

/-- A piecewise cone curve in an open subset is one in the manifold. -/
lemma _root_.IsPiecewiseConeCurveOn.subtypeVal {U : TopologicalSpace.Opens M} {n : ℕ∞ω}
    {S : ∀ x : M, Set (TangentSpace I x)} {γ : ℝ → U} {s : Set ℝ}
    (h : IsPiecewiseConeCurveOn I n (fun x : U ↦ S x) γ s) :
    IsPiecewiseConeCurveOn I n S (fun t ↦ (γ t : M)) s := by
  have hiff : ∀ u : Set ℝ, ContMDiffOn 𝓘(ℝ) I n (fun t ↦ (γ t : M)) u ↔
      ContMDiffOn 𝓘(ℝ) I n γ u :=
    fun u ↦ forall₂_congr fun t _ ↦ ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff γ u t
  refine ⟨h.ordConnected, fun a b hab ↦ ?_, fun c d hcd hsub hγ t ht ↦ ?_⟩
  · obtain ⟨hcont, S', hS'⟩ := h.isPiecewiseContMDiffOn a b hab
    exact ⟨continuous_subtype_val.comp_continuousOn hcont, S',
      fun c d hc hd hS ↦ (hiff _).2 (hS' c d hc hd hS)⟩
  have hv := h.velocityWithin_mem c d hcd hsub ((hiff _).1 hγ) t ht
  have heq : (velocityWithin I (fun u ↦ (γ u : M)) (Icc c d) t).2 =
      (velocityWithin I γ (Icc c d) t).2 :=
    congrArg (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I (γ t : M) ↦
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))
      (mfderivWithin_subtypeVal_comp γ (Icc c d) t)
  exact (congrArg (· ∈ S (γ t : M)) heq).mpr hv

/-- The intrinsic `≪` of an open subset implies that of the manifold (O'Neill, p. 402). -/
lemma ChronoLT.of_restrict [IsManifold I 1 M] {U : TopologicalSpace.Opens M} {p q : U}
    (h : (C.restrict U).ChronoLT p q) : C.ChronoLT p q := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  exact ⟨_, IsPiecewiseConeCurveOn.subtypeVal
    (S := fun y : M ↦ (C.timelike.cone y : Set (TangentSpace I y)))
    (IsPiecewiseConeCurveOn.mono_set hγ fun x ↦
      SetLike.coe_subset_coe.2 ((C.restrict_timelike U).le x)), rfl, rfl⟩

end Implicit

/-!
## G. Comparison of cone structures
-/

section Implicit

variable {C} {C' : ConeStructure I M}

lemma CausalPrec.mono_cone (h : C.CausalPrec p q) (hC : C ≤ C') : C'.CausalPrec p q :=
  h.imp fun _ hγ ↦ ⟨hγ.1.mono_cone hC, hγ.2⟩

/-- Wider cones have a larger causal relation. -/
lemma CausalLE.mono_cone (h : C.CausalLE p q) (hC : C ≤ C') : C'.CausalLE p q :=
  Relation.ReflTransGen.mono (fun a b (h' : C.CausalPrec a b) ↦ h'.mono_cone hC) p q h

/-- Wider cones have a larger chronological relation. -/
lemma ChronoLT.mono_cone [IsManifold I 1 M]
    (h : C.ChronoLT p q) (hC : C ≤ C') : C'.ChronoLT p q :=
  h.imp fun _ hγ ↦ ⟨hγ.1.mono_cone hC, hγ.2⟩

end Implicit

/-- The empty cone structure has no causal curve. -/
lemma not_causalPrec_bot : ¬ (⊥ : ConeStructure I M).CausalPrec p q := by
  rintro ⟨γ, hγ, -, -⟩
  have h0 : volume.restrict (Icc (0 : ℝ) 1) = 0 := ae_eq_bot.1 (eventually_false_iff_eq_bot.1
    (hγ.ae_mem_cone.mono fun _ ht ↦ ConvexCone.notMem_bot ht.2))
  rw [Measure.restrict_eq_zero, Real.volume_Icc] at h0
  norm_num at h0

/-- In the empty cone structure, `J` is equality. -/
@[simp]
lemma causalLE_bot_iff : (⊥ : ConeStructure I M).CausalLE p q ↔ p = q := by
  rw [causalLE_iff]
  exact or_iff_left not_causalPrec_bot

/-- In the empty cone structure, `J⁺(A) = A`. -/
@[simp]
lemma causalFuture_bot (A : Set M) : (⊥ : ConeStructure I M).causalFuture A = A := by
  ext q
  simp [causalFuture, CausalRelation.causalFuture, toCausalRelation]

/-- In the empty cone structure, `J⁻(A) = A`. -/
@[simp]
lemma causalPast_bot (A : Set M) : (⊥ : ConeStructure I M).causalPast A = A := by
  ext p
  simp [causalPast, CausalRelation.causalPast, toCausalRelation]

/-- The empty cone structure has no timelike curve. -/
lemma not_chronoLT_bot [IsManifold I 1 M] : ¬ (⊥ : ConeStructure I M).ChronoLT p q :=
  fun h ↦ by simpa using h.nonempty_timelike_cone_right

/-!
## H. Causal paths
-/

/-- A causal path runs from its start to its end. -/
lemma IsCausalPath.causalPrec {c : C(unitInterval, M)} (h : C.IsCausalPath c) :
    C.CausalPrec (c 0) (c 1) :=
  ⟨_, h, IccExtend_of_mem _ _ ⟨le_rfl, zero_le_one⟩, IccExtend_of_mem _ _ ⟨zero_le_one, le_rfl⟩⟩

/-- O'Neill's `<` through Mathlib's continuous maps on `[0, 1]`: `p < q` iff a causal path runs from
`p` to `q`. -/
lemma causalPrec_iff_exists_isCausalPath :
    C.CausalPrec p q ↔ ∃ c : C(unitInterval, M), C.IsCausalPath c ∧ c 0 = p ∧ c 1 = q := by
  refine ⟨fun ⟨γ, hγ, hp, hq⟩ ↦ ?_, fun ⟨c, hc, hp, hq⟩ ↦ ?_⟩
  · let c : C(unitInterval, M) :=
      ⟨(Icc 0 1).domRestrict γ, continuousOn_iff_continuous_domRestrict.1 hγ.continuousOn⟩
    exact ⟨c, hγ.congr fun t ht ↦ (IccExtend_of_mem (zero_le_one' ℝ) c ht).symm, hp, hq⟩
  · rw [← hp, ← hq]
    exact hc.causalPrec

/-!
## I. Sets
-/

@[simp]
lemma mem_causalFuture {A : Set M} : q ∈ C.causalFuture A ↔ ∃ p ∈ A, C.CausalLE p q :=
  Iff.rfl

@[simp]
lemma mem_causalPast {A : Set M} : p ∈ C.causalPast A ↔ ∃ q ∈ A, C.CausalLE p q :=
  Iff.rfl

@[simp]
lemma mem_chronoFuture [IsManifold I 1 M]
    {A : Set M} : q ∈ C.chronoFuture A ↔ ∃ p ∈ A, C.ChronoLT p q :=
  Iff.rfl

@[simp]
lemma mem_chronoPast [IsManifold I 1 M]
    {A : Set M} : p ∈ C.chronoPast A ↔ ∃ q ∈ A, C.ChronoLT p q :=
  Iff.rfl

@[simp]
lemma mem_horismosFuture [IsManifold I 1 M] {A : Set M} :
    q ∈ C.horismosFuture A ↔ q ∈ C.causalFuture A ∧ q ∉ C.chronoFuture A :=
  Iff.rfl

@[simp]
lemma mem_diamond {r : M} : r ∈ C.diamond p q ↔ C.CausalLE p r ∧ C.CausalLE r q := by
  simp [diamond]

lemma mem_causalFuture_singleton : q ∈ C.causalFuture {p} ↔ C.CausalLE p q := by
  simp

lemma mem_causalPast_singleton : p ∈ C.causalPast {q} ↔ C.CausalLE p q := by
  simp

lemma mem_chronoFuture_singleton [IsManifold I 1 M] :
    q ∈ C.chronoFuture {p} ↔ C.ChronoLT p q := by
  simp

lemma mem_chronoPast_singleton [IsManifold I 1 M] : p ∈ C.chronoPast {q} ↔ C.ChronoLT p q := by
  simp

lemma mem_horismosFuture_singleton [IsManifold I 1 M] :
    q ∈ C.horismosFuture {p} ↔ C.Horismos p q := by
  simp [Horismos]

section Implicit

variable {C}

/-- A timelike curve joins two of its parameters by `≪`. -/
lemma IsTimelikeCurveOn.chronoLT_of_lt [IsManifold I 1 M] {γ : ℝ → M} {s : Set ℝ}
    {a b : ℝ} (hγ : C.IsTimelikeCurveOn γ s) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a < b) : C.ChronoLT (γ a) (γ b) :=
  chronoLT_of_isTimelikeCurveOn
    (hγ.mono ((IsPiecewiseConeCurveOn.ordConnected hγ).out ha hb) ordConnected_Icc) hab

/-- The end of a timelike curve is a limit of its chronological past. -/
lemma ChronoLT.mem_closure_chronoPast [IsManifold I 1 M] {p q : M} (h : C.ChronoLT p q) :
    q ∈ closure (C.chronoPast {q}) := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  refine mem_closure_of_tendsto (((hγ.continuousOn 1 h1).mono_of_mem_nhdsWithin
    (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)).tendsto) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  exact C.mem_chronoPast_singleton.2 (hγ.chronoLT_of_lt (Ioo_subset_Icc_self ht) h1 ht.2)

/-- The start of a timelike curve is a limit of its chronological future. -/
lemma ChronoLT.mem_closure_chronoFuture [IsManifold I 1 M] {p q : M} (h : C.ChronoLT p q) :
    p ∈ closure (C.chronoFuture {p}) := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  refine mem_closure_of_tendsto (((hγ.continuousOn 0 h0).mono_of_mem_nhdsWithin
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)).tendsto) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact C.mem_chronoFuture_singleton.2 (hγ.chronoLT_of_lt h0 (Ioo_subset_Icc_self ht) ht.1)

end Implicit

/-- `J⁺(A)` is the union of the `J⁺(p)`, `p ∈ A` (O'Neill, p. 402). -/
lemma causalFuture_eq_biUnion (A : Set M) : C.causalFuture A = ⋃ p ∈ A, C.causalFuture {p} := by
  ext q
  simp

lemma causalPast_eq_biUnion (A : Set M) : C.causalPast A = ⋃ q ∈ A, C.causalPast {q} := by
  ext p
  simp

/-- `I⁺(A)` is the union of the `I⁺(p)`, `p ∈ A` (O'Neill, p. 402). -/
lemma chronoFuture_eq_biUnion [IsManifold I 1 M]
    (A : Set M) : C.chronoFuture A = ⋃ p ∈ A, C.chronoFuture {p} := by
  ext q
  simp

lemma chronoPast_eq_biUnion [IsManifold I 1 M]
    (A : Set M) : C.chronoPast A = ⋃ q ∈ A, C.chronoPast {q} := by
  ext p
  simp

@[gcongr]
lemma causalFuture_mono {A B : Set M} (h : A ⊆ B) : C.causalFuture A ⊆ C.causalFuture B :=
  C.toCausalRelation.causalFuture_mono h

@[gcongr]
lemma causalPast_mono {A B : Set M} (h : A ⊆ B) : C.causalPast A ⊆ C.causalPast B :=
  C.toCausalRelation.causalPast_mono h

@[gcongr]
lemma chronoFuture_mono [IsManifold I 1 M]
    {A B : Set M} (h : A ⊆ B) : C.chronoFuture A ⊆ C.chronoFuture B :=
  fun _ ⟨p, hp, hpq⟩ ↦ ⟨p, h hp, hpq⟩

@[gcongr]
lemma chronoPast_mono [IsManifold I 1 M]
    {A B : Set M} (h : A ⊆ B) : C.chronoPast A ⊆ C.chronoPast B :=
  fun _ ⟨q, hq, hpq⟩ ↦ ⟨q, h hq, hpq⟩

@[simp]
lemma causalFuture_empty : C.causalFuture ∅ = ∅ :=
  C.toCausalRelation.causalFuture_empty

@[simp]
lemma causalPast_empty : C.causalPast ∅ = ∅ :=
  C.toCausalRelation.causalPast_empty

@[simp]
lemma chronoFuture_empty [IsManifold I 1 M] : C.chronoFuture ∅ = ∅ := by
  ext
  simp

@[simp]
lemma chronoPast_empty [IsManifold I 1 M] : C.chronoPast ∅ = ∅ := by
  ext
  simp

@[simp]
lemma causalFuture_univ : C.causalFuture univ = univ :=
  eq_univ_of_univ_subset (C.subset_causalFuture univ)

@[simp]
lemma causalPast_univ : C.causalPast univ = univ :=
  eq_univ_of_univ_subset (C.subset_causalPast univ)

lemma causalFuture_union (A B : Set M) :
    C.causalFuture (A ∪ B) = C.causalFuture A ∪ C.causalFuture B :=
  C.toCausalRelation.causalFuture_union

lemma causalPast_union (A B : Set M) :
    C.causalPast (A ∪ B) = C.causalPast A ∪ C.causalPast B :=
  C.toCausalRelation.causalPast_union

lemma chronoFuture_union [IsManifold I 1 M] (A B : Set M) :
    C.chronoFuture (A ∪ B) = C.chronoFuture A ∪ C.chronoFuture B := by
  ext
  simp [or_and_right, exists_or]

lemma chronoPast_union [IsManifold I 1 M] (A B : Set M) :
    C.chronoPast (A ∪ B) = C.chronoPast A ∪ C.chronoPast B := by
  ext
  simp [or_and_right, exists_or]

/-- `J⁺(J⁺(A)) = J⁺(A)` (O'Neill, Corollary 14.1). -/
@[simp]
lemma causalFuture_causalFuture (A : Set M) :
    C.causalFuture (C.causalFuture A) = C.causalFuture A :=
  C.toCausalRelation.causalFuture_idem

@[simp]
lemma causalPast_causalPast (A : Set M) : C.causalPast (C.causalPast A) = C.causalPast A :=
  C.toCausalRelation.causalPast_idem

/-- `I⁺(I⁺(A)) = I⁺(A)` (O'Neill, Corollary 14.1): `≪` is transitive and has points in between. -/
@[simp]
lemma chronoFuture_chronoFuture [IsManifold I 1 M] (A : Set M) :
    C.chronoFuture (C.chronoFuture A) = C.chronoFuture A := by
  refine Subset.antisymm ?_ fun _ ⟨p, hp, hpr⟩ ↦ ?_
  · rintro r ⟨q, ⟨p, hp, hpq⟩, hqr⟩
    exact ⟨p, hp, hpq.trans hqr⟩
  · obtain ⟨q, hpq, hqr⟩ := hpr.exists_between
    exact ⟨q, ⟨p, hp, hpq⟩, hqr⟩

@[simp]
lemma chronoPast_chronoPast [IsManifold I 1 M]
    (A : Set M) : C.chronoPast (C.chronoPast A) = C.chronoPast A := by
  simpa only [reverse_chronoFuture] using C.reverse.chronoFuture_chronoFuture A

section Implicit

variable {C} {C' : ConeStructure I M}

lemma causalFuture_mono_cone (hC : C ≤ C') (A : Set M) :
    C.causalFuture A ⊆ C'.causalFuture A :=
  fun _ ⟨p, hp, h⟩ ↦ ⟨p, hp, h.mono_cone hC⟩

lemma causalPast_mono_cone (hC : C ≤ C') (A : Set M) : C.causalPast A ⊆ C'.causalPast A :=
  fun _ ⟨q, hq, h⟩ ↦ ⟨q, hq, h.mono_cone hC⟩

lemma chronoFuture_mono_cone [IsManifold I 1 M] (hC : C ≤ C') (A : Set M) :
    C.chronoFuture A ⊆ C'.chronoFuture A :=
  fun _ ⟨p, hp, h⟩ ↦ ⟨p, hp, h.mono_cone hC⟩

lemma chronoPast_mono_cone [IsManifold I 1 M]
    (hC : C ≤ C') (A : Set M) : C.chronoPast A ⊆ C'.chronoPast A :=
  fun _ ⟨q, hq, h⟩ ↦ ⟨q, hq, h.mono_cone hC⟩

lemma diamond_mono_cone (hC : C ≤ C') : C.diamond p q ⊆ C'.diamond p q :=
  inter_subset_inter (causalFuture_mono_cone hC _) (causalPast_mono_cone hC _)

end Implicit

/-- The intrinsic causal future of a subset of an open subset lies in the causal future in the
manifold (O'Neill, p. 403). -/
lemma causalFuture_restrict_subset {U : TopologicalSpace.Opens M} (A : Set U) :
    (C.restrict U).causalFuture A ⊆ Subtype.val ⁻¹' C.causalFuture (Subtype.val '' A) :=
  fun _ ⟨p, hp, h⟩ ↦ ⟨p, ⟨p, hp, rfl⟩, h.of_restrict⟩

lemma causalPast_restrict_subset {U : TopologicalSpace.Opens M} (A : Set U) :
    (C.restrict U).causalPast A ⊆ Subtype.val ⁻¹' C.causalPast (Subtype.val '' A) :=
  fun _ ⟨q, hq, h⟩ ↦ ⟨q, ⟨q, hq, rfl⟩, h.of_restrict⟩

/-- `I⁺(A, U) ⊆ I⁺(A) ∩ U` (O'Neill, p. 403). -/
lemma chronoFuture_restrict_subset [IsManifold I 1 M] {U : TopologicalSpace.Opens M} (A : Set U) :
    (C.restrict U).chronoFuture A ⊆ Subtype.val ⁻¹' C.chronoFuture (Subtype.val '' A) :=
  fun _ ⟨p, hp, h⟩ ↦ ⟨p, ⟨p, hp, rfl⟩, h.of_restrict⟩

lemma chronoPast_restrict_subset [IsManifold I 1 M] {U : TopologicalSpace.Opens M} (A : Set U) :
    (C.restrict U).chronoPast A ⊆ Subtype.val ⁻¹' C.chronoPast (Subtype.val '' A) :=
  fun _ ⟨q, hq, h⟩ ↦ ⟨q, ⟨q, hq, rfl⟩, h.of_restrict⟩

/-!
## J. Diamonds
-/

lemma diamond_subset_causalFuture : C.diamond p q ⊆ C.causalFuture {p} :=
  inter_subset_left

lemma diamond_subset_causalPast : C.diamond p q ⊆ C.causalPast {q} :=
  inter_subset_right

lemma left_mem_diamond (h : C.CausalLE p q) : p ∈ C.diamond p q :=
  C.mem_diamond.2 ⟨C.causalLE_refl p, h⟩

lemma right_mem_diamond (h : C.CausalLE p q) : q ∈ C.diamond p q :=
  C.mem_diamond.2 ⟨h, C.causalLE_refl q⟩

/-- A causal diamond is nonempty iff its vertices are causally related. -/
@[simp]
lemma nonempty_diamond : (C.diamond p q).Nonempty ↔ C.CausalLE p q :=
  ⟨fun ⟨_, hr⟩ ↦ (C.mem_diamond.1 hr).1.trans (C.mem_diamond.1 hr).2,
    fun h ↦ ⟨p, C.left_mem_diamond h⟩⟩

@[simp]
lemma diamond_eq_empty_iff : C.diamond p q = ∅ ↔ ¬ C.CausalLE p q := by
  rw [← C.nonempty_diamond, not_nonempty_iff_eq_empty]

/-- Reversal exchanges the vertices of a causal diamond. -/
lemma reverse_diamond : C.reverse.diamond p q = C.diamond q p := by
  ext r
  simp [reverse_causalLE_iff, and_comm]

/-!
## K. The horismos
-/

lemma horismos_iff [IsManifold I 1 M] : C.Horismos p q ↔ C.CausalLE p q ∧ ¬ C.ChronoLT p q :=
  Iff.rfl

lemma Horismos.causalLE [IsManifold I 1 M]
    {C : ConeStructure I M} (h : C.Horismos p q) : C.CausalLE p q :=
  h.1

lemma Horismos.not_chronoLT [IsManifold I 1 M]
    {C : ConeStructure I M} (h : C.Horismos p q) : ¬ C.ChronoLT p q :=
  h.2

/-- A point is in its own horismos iff no closed timelike curve passes through it. -/
lemma horismos_self_iff [IsManifold I 1 M] : C.Horismos p p ↔ ¬ C.ChronoLT p p :=
  and_iff_right (C.causalLE_refl p)

lemma reverse_horismos_iff [IsManifold I 1 M] : C.reverse.Horismos p q ↔ C.Horismos q p :=
  and_congr C.reverse_causalLE_iff (not_congr C.reverse_chronoLT_iff)

lemma horismosFuture_subset_causalFuture [IsManifold I 1 M]
    (A : Set M) : C.horismosFuture A ⊆ C.causalFuture A :=
  sdiff_subset

lemma disjoint_horismosFuture_chronoFuture [IsManifold I 1 M] (A : Set M) :
    Disjoint (C.horismosFuture A) (C.chronoFuture A) :=
  disjoint_sdiff_left

@[simp]
lemma horismosFuture_empty [IsManifold I 1 M] : C.horismosFuture ∅ = ∅ := by
  ext
  simp

/-- The horismos past `E⁻(A) = J⁻(A) \ I⁻(A)` is the future horismos of the reversed structure. -/
lemma reverse_horismosFuture [IsManifold I 1 M] (A : Set M) :
    C.reverse.horismosFuture A = C.causalPast A \ C.chronoPast A := by
  rw [horismosFuture, reverse_causalFuture, reverse_chronoFuture]

/-!
## L. Achronal sets
-/

lemma isAchronal_iff_disjoint [IsManifold I 1 M]
    {A : Set M} : C.IsAchronal A ↔ Disjoint A (C.chronoFuture A) := by
  rw [Set.disjoint_left]
  exact ⟨fun h q hq ⟨p, hp, hpq⟩ ↦ h p hp q hq hpq, fun h p hp q hq hpq ↦ h hq ⟨p, hp, hpq⟩⟩

/-- `A ⊆ E⁺(A)` iff `A` is achronal (O'Neill, text before Definition 14.59). -/
lemma subset_horismosFuture_iff [IsManifold I 1 M]
    {A : Set M} : A ⊆ C.horismosFuture A ↔ C.IsAchronal A :=
  ⟨fun h p hp _ hq hpq ↦ (h hq).2 ⟨p, hp, hpq⟩,
    fun h p hp ↦ ⟨C.subset_causalFuture A hp, fun ⟨q, hq, hqp⟩ ↦ h q hq p hp hqp⟩⟩

@[simp]
lemma isAchronal_empty [IsManifold I 1 M] : C.IsAchronal ∅ :=
  fun _ hp ↦ hp.elim

@[simp]
lemma isAchronal_singleton_iff [IsManifold I 1 M] : C.IsAchronal {p} ↔ ¬ C.ChronoLT p p := by
  refine ⟨fun h ↦ h p rfl p rfl, fun h ↦ ?_⟩
  rintro _ rfl _ rfl
  exact h

@[simp]
lemma isAchronal_reverse_iff [IsManifold I 1 M]
    {A : Set M} : C.reverse.IsAchronal A ↔ C.IsAchronal A :=
  ⟨fun h p hp q hq hpq ↦ h q hq p hp (C.reverse_chronoLT_iff.2 hpq),
    fun h p hp q hq hpq ↦ h q hq p hp (C.reverse_chronoLT_iff.1 hpq)⟩

lemma isAchronal_bot [IsManifold I 1 M] (A : Set M) : (⊥ : ConeStructure I M).IsAchronal A :=
  fun _ _ _ _ h ↦ not_chronoLT_bot h

section Implicit

variable {C} {C' : ConeStructure I M} {A B : Set M}

lemma IsAchronal.mono [IsManifold I 1 M] (h : C.IsAchronal A) (hB : B ⊆ A) : C.IsAchronal B :=
  fun p hp q hq ↦ h p (hB hp) q (hB hq)

/-- A set achronal for wider cones is achronal. -/
lemma IsAchronal.of_le [IsManifold I 1 M] (h : C'.IsAchronal A) (hC : C ≤ C') : C.IsAchronal A :=
  fun p hp q hq hpq ↦ h p hp q hq (hpq.mono_cone hC)

/-- A set achronal in the manifold is achronal in every open subset containing it. -/
lemma IsAchronal.restrict [IsManifold I 1 M] {U : TopologicalSpace.Opens M} {A : Set U}
    (h : C.IsAchronal (Subtype.val '' A)) : (C.restrict U).IsAchronal A :=
  fun p hp q hq hpq ↦ h p ⟨p, hp, rfl⟩ q ⟨q, hq, rfl⟩ hpq.of_restrict

end Implicit

/-!
## M. Constant cone structures
-/

section Const

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ConvexCone ℝ F} (hK : K.Blunt)

/-- The straight segment from `p` to `q` has velocity `q - p`. -/
lemma _root_.hasDerivAt_add_smul_sub (p q : F) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ p + t • (q - p)) (q - p) t := by
  simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p

/-- In a constant cone structure, the straight segment with direction in the cone is causal. -/
lemma const_causalPrec {p q : F} (h : q - p ∈ K) : (const K hK).CausalPrec p q := by
  have hL : LipschitzWith ‖q - p‖₊ fun t : ℝ ↦ p + t • (q - p) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs, coe_nnNorm, mul_comm]
  refine ⟨fun t ↦ p + t • (q - p), ((const K hK).isCausalCurveOn_iff).2 ⟨ordConnected_Icc,
    isLocallyLipschitzCurveOn_iff_locallyLipschitzOn.2 hL.locallyLipschitz.locallyLipschitzOn,
    Eventually.of_forall fun t ↦
      ⟨(hasDerivAt_add_smul_sub p q t).differentiableAt.mdifferentiableAt, ?_⟩⟩, by simp, by simp⟩
  rw [velocity_model_space, (hasDerivAt_add_smul_sub p q t).deriv]
  exact h

/-- In a constant cone structure, the straight segment with direction in the open cone is
timelike. -/
lemma const_chronoLT {p q : F} (h : q - p ∈ interior (K : Set F)) :
    (const K hK).ChronoLT p q := by
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) 1 fun t : ℝ ↦ p + t • (q - p) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  refine ⟨fun t ↦ p + t • (q - p), IsPiecewiseConeCurveOn.of_contMDiffOn ordConnected_Icc
    hs.contMDiffOn le_rfl fun c d _ hsub t ht ↦ ?_, by simp, by simp⟩
  rw [velocityWithin_model_space, (hasDerivAt_add_smul_sub p q t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one t (hsub ht))]
  rw [coe_const_timelike_cone]
  exact h

end Const

end Manifold.ConeStructure
