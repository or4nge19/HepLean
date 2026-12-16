/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TimeOrientation
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Minkowski
public import Mathlib.Order.Comparable

/-!
# Causal separation and the causal complement of a cone structure

Two sets `s`, `t` of a manifold with a cone structure are *causally separated* when no point of
`s` is causally related to a point of `t`, in either direction: every `p ∈ s` and `q ∈ t` are
incomparable for `J` (Mathlib's `IncompRel`).

## i. Overview

The relation is symmetric and antitone in both
arguments, and it is `s ⊆ t′` for the *causal complement* `t′`, the points causally unrelated to
every point of `t`, which is `(J⁺(t) ∪ J⁻(t))ᶜ`. As a polar of a symmetric relation the causal
complement is an antitone Galois connection with itself: `A ⊆ A′′`, `A′′′ = A′`.

These are the fields of a causal orthogonality relation on the regions `Set M` (symmetry and
heredity), for every cone structure: Minkowski space, de Sitter space and every time-oriented
spacetime once its cones are a cone structure.

Since `J` is reflexive, causally separated sets are disjoint, and the relation is the strict one.
In Minkowski space, the constant cone structure of the future causal cone of a Lorentz vector
space, `J` is the closed future cone, `p ≤ q ↔ q - p ∈ V̄⁺` (`const_causalLE_iff`), so causal
separation is strict spacelike separation, `⟪x - y, x - y⟫ < 0`, with no closure taken
(`const_areCausallySeparated_iff`), and the two causal complements agree
(`const_causalComplement`). In coordinates this is lgt's `AreSpacelikeSeparated`,
`(x⁰ - y⁰)² < |x⃗ - y⃗|²` (`areCausallySeparated_fin_one_sum_iff`).

* `Manifold.ConeStructure.AreCausallySeparated C s t`: no point of `s` is causally related to a
  point of `t`.
* `Manifold.ConeStructure.causalComplement C A`: the causal complement `A′`.

## ii. Key results

* `Manifold.ConeStructure.AreCausallySeparated.symm`, `AreCausallySeparated.mono_left`,
  `AreCausallySeparated.mono_right`: symmetry and heredity.
* `Manifold.ConeStructure.areCausallySeparated_iff_subset_causalComplement`,
  `causalComplement_eq_compl`, `gc_causalComplement`.
* `Manifold.ConeStructure.const_causalLE_iff`, `const_areCausallySeparated_iff`,
  `const_causalComplement`, `areCausallySeparated_fin_one_sum_iff`: Minkowski space.

The Minkowski specialization identifies incomparability with negativity of the squared
interval, independently of the choice of future cone.

## iii. Table of contents

- A. Causal separation and the causal complement of a cone structure
- B. Causal separation
- C. The causal complement
- D. Minkowski space

## iv. References

* D. Guido, R. Longo, J. E. Roberts, R. Verch, *Charged sectors, spin and statistics in quantum
  field theory on curved spacetimes*, Rev. Math. Phys. 13 (2001), arXiv:math-ph/9906019, §3.1
  (causal disjointness and causal complements).
* R. Haag, *Local Quantum Physics*, Springer (1996).
-/

/-!
## A. Causal separation and the causal complement of a cone structure
-/

@[expose] public section

open Set OrderDual
open scoped Topology Manifold

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (C : ConeStructure I M)

/-- Two sets are *causally separated*: no point of `s` is causally related to a point of `t`, in
either direction (the points are incomparable for `J`). -/
def AreCausallySeparated (s t : Set M) : Prop :=
  ∀ p ∈ s, ∀ q ∈ t, IncompRel C.CausalLE p q

/-- The *causal complement* `A′`: the points causally unrelated to every point of `A`, the upper
polar of `A` for incomparability in `J`. -/
def causalComplement (A : Set M) : Set M :=
  upperPolar (IncompRel C.CausalLE) A

variable {C} {C' : ConeStructure I M} {s s' t t' A B : Set M} {p q : M}

/-!
## B. Causal separation
-/

lemma areCausallySeparated_iff :
    C.AreCausallySeparated s t ↔ ∀ p ∈ s, ∀ q ∈ t, ¬ C.CausalLE p q ∧ ¬ C.CausalLE q p :=
  Iff.rfl

/-- Causal separation is symmetric. -/
lemma AreCausallySeparated.symm (h : C.AreCausallySeparated s t) : C.AreCausallySeparated t s :=
  fun q hq p hp ↦ (h p hp q hq).symm

lemma areCausallySeparated_comm : C.AreCausallySeparated s t ↔ C.AreCausallySeparated t s :=
  ⟨AreCausallySeparated.symm, AreCausallySeparated.symm⟩

/-- Causal separation is hereditary under shrinking the left set. -/
lemma AreCausallySeparated.mono_left (h : C.AreCausallySeparated s t) (hs : s' ⊆ s) :
    C.AreCausallySeparated s' t :=
  fun p hp q hq ↦ h p (hs hp) q hq

/-- Causal separation is hereditary under shrinking the right set. -/
lemma AreCausallySeparated.mono_right (h : C.AreCausallySeparated s t) (ht : t' ⊆ t) :
    C.AreCausallySeparated s t' :=
  fun p hp q hq ↦ h p hp q (ht hq)

lemma AreCausallySeparated.mono (h : C.AreCausallySeparated s t) (hs : s' ⊆ s) (ht : t' ⊆ t) :
    C.AreCausallySeparated s' t' :=
  (h.mono_left hs).mono_right ht

@[simp]
lemma areCausallySeparated_empty_left : C.AreCausallySeparated ∅ t := fun _ hp ↦ hp.elim

@[simp]
lemma areCausallySeparated_empty_right : C.AreCausallySeparated s ∅ := fun _ _ _ hq ↦ hq.elim

@[simp]
lemma areCausallySeparated_union_left :
    C.AreCausallySeparated (s ∪ s') t ↔ C.AreCausallySeparated s t ∧ C.AreCausallySeparated s' t :=
  forall_mem_union

@[simp]
lemma areCausallySeparated_union_right :
    C.AreCausallySeparated s (t ∪ t') ↔ C.AreCausallySeparated s t ∧ C.AreCausallySeparated s t' :=
  ⟨fun h ↦ ⟨h.mono_right subset_union_left, h.mono_right subset_union_right⟩,
    fun h p hp _ hq ↦ hq.elim (h.1 p hp _) (h.2 p hp _)⟩

@[simp]
lemma areCausallySeparated_singleton_singleton :
    C.AreCausallySeparated {p} {q} ↔ IncompRel C.CausalLE p q := by
  simp [AreCausallySeparated]

/-- Causally separated sets are disjoint: `J` is reflexive. -/
lemma AreCausallySeparated.disjoint (h : C.AreCausallySeparated s t) : Disjoint s t :=
  disjoint_left.2 fun p hp hpt ↦ (h p hp p hpt).1 (C.causalLE_refl p)

/-- Causal separation from `t` is containment in the causal complement of `t`. -/
lemma areCausallySeparated_iff_subset_causalComplement :
    C.AreCausallySeparated s t ↔ s ⊆ C.causalComplement t :=
  ⟨fun h p hp _ hq ↦ (h p hp _ hq).symm, fun h _ hp _ hq ↦ (h hp hq).symm⟩

/-- Causal separation from `t` is disjointness from `J⁺(t) ∪ J⁻(t)`. -/
lemma areCausallySeparated_iff_disjoint :
    C.AreCausallySeparated s t ↔ Disjoint s (C.causalFuture t ∪ C.causalPast t) := by
  simp only [disjoint_left, mem_union, mem_causalFuture, mem_causalPast, not_or, not_exists,
    not_and, AreCausallySeparated, IncompRel]
  exact ⟨fun h p hp ↦ ⟨fun q hq hqp ↦ (h p hp q hq).2 hqp, fun q hq hpq ↦ (h p hp q hq).1 hpq⟩,
    fun h p hp q hq ↦ ⟨(h hp).2 q hq, (h hp).1 q hq⟩⟩

/-- Causal separation does not depend on the time orientation. -/
@[simp]
lemma reverse_areCausallySeparated_iff :
    C.reverse.AreCausallySeparated s t ↔ C.AreCausallySeparated s t := by
  simp only [AreCausallySeparated, IncompRel, reverse_causalLE_iff, and_comm]

/-- Narrower cones separate more: causal separation for `C'` implies it for `C ≤ C'`. -/
lemma AreCausallySeparated.of_le (h : C'.AreCausallySeparated s t) (hC : C ≤ C') :
    C.AreCausallySeparated s t :=
  fun p hp q hq ↦ ⟨fun h' ↦ (h p hp q hq).1 (h'.mono_cone hC),
    fun h' ↦ (h p hp q hq).2 (h'.mono_cone hC)⟩

/-- Sets causally separated in the manifold are causally separated in an open subset with its
intrinsic causality. -/
lemma AreCausallySeparated.restrict {U : TopologicalSpace.Opens M} {s t : Set U}
    (h : C.AreCausallySeparated (Subtype.val '' s) (Subtype.val '' t)) :
    (C.restrict U).AreCausallySeparated s t :=
  fun _ hp _ hq ↦ ⟨fun h' ↦ (h _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq)).1
    (CausalLE.of_restrict h'), fun h' ↦ (h _ (mem_image_of_mem _ hp) _
    (mem_image_of_mem _ hq)).2 (CausalLE.of_restrict h')⟩

/-!
## C. The causal complement
-/

@[simp]
lemma mem_causalComplement : p ∈ C.causalComplement A ↔ ∀ q ∈ A, IncompRel C.CausalLE q p :=
  Iff.rfl

/-- The causal complement is the complement of `J⁺(A) ∪ J⁻(A)`. -/
lemma causalComplement_eq_compl :
    C.causalComplement A = (C.causalFuture A ∪ C.causalPast A)ᶜ := by
  ext p
  simp only [mem_causalComplement, IncompRel, mem_compl_iff, mem_union, mem_causalFuture,
    mem_causalPast, not_or, not_exists, not_and]
  exact ⟨fun h ↦ ⟨fun q hq hqp ↦ (h q hq).1 hqp, fun q hq hpq ↦ (h q hq).2 hpq⟩,
    fun h q hq ↦ ⟨h.1 q hq, h.2 q hq⟩⟩

/-- The lower polar of incomparability is the causal complement too. -/
lemma lowerPolar_eq_causalComplement (A : Set M) :
    lowerPolar (IncompRel C.CausalLE) A = C.causalComplement A := by
  ext p
  exact forall₂_congr fun _ _ ↦ incompRel_comm

/-- `A ⊆ B′` iff `B ⊆ A′`. -/
lemma subset_causalComplement_comm : A ⊆ C.causalComplement B ↔ B ⊆ C.causalComplement A := by
  rw [causalComplement, subset_upperPolar_iff_subset_lowerPolar, lowerPolar_eq_causalComplement]

/-- **The causal complement is a Galois connection with itself.** -/
lemma gc_causalComplement :
    GaloisConnection (toDual ∘ C.causalComplement) (C.causalComplement ∘ ofDual) :=
  fun _ _ ↦ subset_causalComplement_comm

lemma causalComplement_anti : Antitone C.causalComplement :=
  upperPolar_anti _

@[gcongr]
lemma causalComplement_mono (h : A ⊆ B) : C.causalComplement B ⊆ C.causalComplement A :=
  causalComplement_anti h

/-- `A ⊆ A′′`. -/
lemma subset_causalComplement_causalComplement (A : Set M) :
    A ⊆ C.causalComplement (C.causalComplement A) :=
  subset_causalComplement_comm.1 subset_rfl

/-- `A′′′ = A′`. -/
@[simp]
lemma causalComplement_causalComplement_causalComplement (A : Set M) :
    C.causalComplement (C.causalComplement (C.causalComplement A)) = C.causalComplement A :=
  C.gc_causalComplement.l_u_l_eq_l A

@[simp]
lemma causalComplement_empty : C.causalComplement ∅ = univ :=
  upperPolar_empty _

@[simp]
lemma causalComplement_univ : C.causalComplement univ = ∅ :=
  eq_empty_of_forall_notMem fun p hp ↦ (hp (mem_univ p)).1 (C.causalLE_refl p)

@[simp]
lemma causalComplement_union (A B : Set M) :
    C.causalComplement (A ∪ B) = C.causalComplement A ∩ C.causalComplement B :=
  upperPolar_union _ A B

@[simp]
lemma causalComplement_iUnion {ι : Sort*} (A : ι → Set M) :
    C.causalComplement (⋃ i, A i) = ⋂ i, C.causalComplement (A i) :=
  upperPolar_iUnion _ A

/-- A set and its causal complement are disjoint. -/
lemma disjoint_causalComplement (A : Set M) : Disjoint A (C.causalComplement A) :=
  disjoint_left.2 fun p hp hp' ↦ (hp' hp).1 (C.causalLE_refl p)

/-- The causal complement does not depend on the time orientation. -/
@[simp]
lemma reverse_causalComplement (A : Set M) :
    C.reverse.causalComplement A = C.causalComplement A := by
  simp only [causalComplement_eq_compl, reverse_causalFuture, reverse_causalPast, union_comm]

/-- Narrower cones have larger causal complements. -/
lemma causalComplement_subset_of_le (hC : C ≤ C') (A : Set M) :
    C'.causalComplement A ⊆ C.causalComplement A :=
  fun _ hp _ hq ↦ ⟨fun h ↦ (hp hq).1 (h.mono_cone hC), fun h ↦ (hp hq).2 (h.mono_cone hC)⟩

/-!
## D. Minkowski space
-/

end Manifold.ConeStructure

namespace PseudoRiemannian.TimeOrientation

open Manifold PseudoInnerProductSpace

attribute [local instance] tangentPseudoInnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {τ : W}

/-- For a constant timelike field, the cone structure of the metric time orientation is
the constant future cone. This identifies all the curve and separation constructions. -/
lemma coneStructure_ofField_const (hW : PseudoInnerProductSpace.coindex W = 1)
    (hτ : IsTimelike τ) :
    letI := isLorentzian_vectorSpace W hW
    (ofField (I := 𝓘(ℝ, W)) (fun _ ↦ τ) (continuous_mk_const τ)
      fun _ ↦ hτ).coneStructure =
        ConeStructure.const (futureCausalCone hW hτ) (blunt_futureCausalCone hW hτ) := by
  let _ := isLorentzian_vectorSpace W hW
  apply ConeStructure.ext
  funext x
  exact SetLike.ext fun _ ↦ mem_coneStructure_ofField_cone

end PseudoRiemannian.TimeOrientation

namespace Manifold.ConeStructure

section Minkowski

open PseudoInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [PseudoInnerProductSpace ℝ F]
  {τ x y : F} (hF : coindex F = 1) (hτ : IsTimelike τ)
include hF hτ

/-- **Minkowski causality**: in the constant cone structure of the future causal cone of a Lorentz
vector space, `x ≤ y` iff `y - x` lies in the closed future cone. -/
lemma const_causalLE_iff :
    (const (futureCausalCone hF hτ) (blunt_futureCausalCone hF hτ)).CausalLE x y ↔
      y - x ∈ closedFutureCone hF hτ := by
  rw [mem_closedFutureCone_iff_eq_zero_or hF hτ, sub_eq_zero,
    ← PseudoRiemannian.TimeOrientation.causalLE_ofField_const_iff hF hτ,
    PseudoRiemannian.TimeOrientation.coneStructure_ofField_const hF hτ]

/-- In Minkowski space two points are causally unrelated iff they are strictly spacelike
separated. -/
lemma const_incompRel_iff :
    IncompRel (const (futureCausalCone hF hτ) (blunt_futureCausalCone hF hτ)).CausalLE x y ↔
      pseudoInner ℝ (x - y) (x - y) < 0 := by
  rw [IncompRel, const_causalLE_iff hF hτ, const_causalLE_iff hF hτ]
  refine ⟨fun ⟨h1, h2⟩ ↦ not_le.1 fun h ↦ ?_, fun h ↦ ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩⟩
  · rcases le_total 0 (pseudoInner ℝ (x - y) τ) with ht | ht
    · exact h2 ⟨h, ht⟩
    rw [← neg_sub] at h1
    exact h1 ⟨by simpa only [pseudoInner_neg_left, pseudoInner_neg_right, neg_neg] using h,
      by simpa only [pseudoInner_neg_left, neg_nonneg] using ht⟩
  · have hle := h'.1
    rw [← neg_sub, pseudoInner_neg_left, pseudoInner_neg_right, neg_neg] at hle
    exact h.not_ge hle
  · exact h.not_ge h'.1

/-- **Causal separation in Minkowski space is strict spacelike separation**, with no closure. -/
lemma const_areCausallySeparated_iff {s t : Set F} :
    (const (futureCausalCone hF hτ) (blunt_futureCausalCone hF hτ)).AreCausallySeparated s t ↔
      s ⊆ PseudoInnerProductSpace.causalComplement t := by
  simp only [AreCausallySeparated, const_incompRel_iff hF hτ, subset_def,
    PseudoInnerProductSpace.mem_causalComplement]

/-- In Minkowski space the causal complement of the cone structure is the strictly spacelike
causal complement of the Lorentz vector space. -/
lemma const_causalComplement (A : Set F) :
    (const (futureCausalCone hF hτ) (blunt_futureCausalCone hF hτ)).causalComplement A =
      PseudoInnerProductSpace.causalComplement A := by
  ext x
  simp only [mem_causalComplement, PseudoInnerProductSpace.mem_causalComplement]
  refine forall₂_congr fun y _ ↦ ?_
  rw [const_incompRel_iff hF hτ, ← neg_sub x y, pseudoInner_neg_left, pseudoInner_neg_right,
    neg_neg]

end Minkowski

section Coordinates

open PseudoInnerProductSpace

variable {q : Type*} [Fintype q] [DecidableEq q]

attribute [local instance] ofIndefiniteDiagonal

/-- **lgt's `AreSpacelikeSeparated` is causal separation** in the Minkowski cone structure of
`ℝ^{1, q}`: `(x⁰ - y⁰)² < ∑ᵢ (xⁱ - yⁱ)²` for all `x ∈ s`, `y ∈ t`. The space is named in `const`,
so that its instances are elaborated from the normed structure. -/
lemma areCausallySeparated_fin_one_sum_iff {s t : Set (Fin 1 ⊕ q → ℝ)} :
    (const (E := Fin 1 ⊕ q → ℝ) (futureCausalCone coindex_fin_one_sum isTimelike_single)
      (blunt_futureCausalCone _ _)).AreCausallySeparated s t ↔ ∀ x ∈ s, ∀ y ∈ t,
        (x (Sum.inl 0) - y (Sum.inl 0)) ^ 2 < ∑ i, (x (Sum.inr i) - y (Sum.inr i)) ^ 2 := by
  rw [const_areCausallySeparated_iff, subset_causalComplement_fin_one_sum_iff]

end Coordinates

end Manifold.ConeStructure
