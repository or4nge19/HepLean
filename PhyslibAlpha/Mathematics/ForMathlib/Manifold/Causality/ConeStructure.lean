/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convex.Cone.Closure
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Defs

/-!
# Cone structures

Fibrewise cone inclusion orders the causal directions available at every point.

## i. Overview

Basic API for `Manifold.ConeStructure`: cone structures are ordered by inclusion of their cones,
with the empty cones at the bottom and conewise intersection as infimum; the cones and their
interiors are stable under positive scaling, time reversal is an order-preserving involution that
negates the cones and their interiors, `Narrower` is transitive and compatible with the order,
reversal and restriction, and the closed cones of a closed cone structure are salient.

## ii. Key results

* `ConeStructure.instSemilatticeInf`, `ConeStructure.instOrderBot`: `C ≤ C'` when every cone of
  `C` lies in the cone of `C'` at the same point; `⊥` has empty cones and no causal curves.
* `ConvexCone.smul_mem_interior`: the interior of a convex cone is stable under positive scaling.
* `ConeStructure.reverse_reverse`, `ConeStructure.mem_interior_reverse_cone`: reversal is an
  involution, and the open cones of `C.reverse` are the negated open cones of `C`.
* `ConeStructure.Narrower.trans`, `ConeStructure.Narrower.mono_left`,
  `ConeStructure.Narrower.mono_right`: Minguzzi's `C < C'` is transitive and absorbs `≤`.
* `ConeStructure.timelike_le`, `ConeStructure.reverse_timelike`: timelike vectors are causal, and
  reversal negates them.
* `ConeStructure.interior_totalSet_eq_interiorTotalSet_iff`,
  `ConeStructure.timelike_cone_eq_interior`: the timelike cones are the open cones exactly when the
  open cones form an open set, for instance for a continuous or a constant cone structure.
* `ConeStructure.IsClosedConeBundle.salient_closure`: in a closed cone structure the closure of
  every cone is salient, so the sharpness in Minguzzi's notion of a proper cone structure is
  automatic.
* `ConeStructure.const_isContinuous`: a constant cone structure whose closed cone is `K ∪ {0}`, with
  nonempty interior, is continuous.

## iii. Table of contents

- A. Cone structures
- B. Order
- C. The cone bundle
- D. Timelike cones
- E. Reversal
- F. Strictly wider cones
- G. Restriction to open subsets

## iv. References

* E. Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019).
-/

/-!
## A. Cone structures
-/

@[expose] public section

open Set
open scoped Topology Manifold Pointwise

/-- The interior of a convex cone is stable under positive scaling. -/
lemma ConvexCone.smul_mem_interior {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousConstSMul ℝ F] (K : ConvexCone ℝ F) {c : ℝ} (hc : 0 < c) {v : F}
    (hv : v ∈ interior (K : Set F)) : c • v ∈ interior (K : Set F) := by
  obtain ⟨U, hUK, hU, hvU⟩ := mem_interior.1 hv
  refine mem_interior.2 ⟨c • U, ?_, hU.smul₀ hc.ne', smul_mem_smul_set hvU⟩
  rintro _ ⟨u, hu, rfl⟩
  exact K.smul_mem hc (hUK hu)

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (C : ConeStructure I M)

/-!
## B. Order
-/

/-- A cone structure is determined by its cones. -/
lemma cone_injective : Function.Injective (cone : ConeStructure I M → _) :=
  fun _ _ ↦ ConeStructure.ext

/-- `C ≤ C'` when the cone of `C` at every point lies in the cone of `C'` at that point. -/
instance instLE : LE (ConeStructure I M) where
  le C C' := ∀ x, C.cone x ≤ C'.cone x

/-- `C < C'` when `C ≤ C'` and not `C' ≤ C`. -/
instance instLT : LT (ConeStructure I M) where
  lt C C' := C ≤ C' ∧ ¬ C' ≤ C

/-- The conewise intersection of two cone structures. -/
noncomputable instance instMin : Min (ConeStructure I M) where
  min C C' := ⟨fun x ↦ C.cone x ⊓ C'.cone x, fun x ↦ (C.blunt x).anti inf_le_left⟩

/-- Cone structures are ordered by inclusion of their cones at every point; the infimum takes the
intersection of the cones. -/
noncomputable instance instSemilatticeInf : SemilatticeInf (ConeStructure I M) :=
  cone_injective.semilatticeInf _ Iff.rfl Iff.rfl fun _ _ ↦ rfl

/-- The cone structure with empty cones: it has no causal curves. -/
noncomputable instance instOrderBot : OrderBot (ConeStructure I M) where
  bot := ⟨fun _ ↦ ⊥, fun _ ↦ ConvexCone.notMem_bot⟩
  bot_le _ _ := bot_le

variable {C} {C' : ConeStructure I M}

lemma le_def : C ≤ C' ↔ ∀ x, C.cone x ≤ C'.cone x :=
  Iff.rfl

@[simp]
lemma inf_cone (x : M) : (C ⊓ C').cone x = C.cone x ⊓ C'.cone x :=
  rfl

@[simp]
lemma bot_cone (x : M) : (⊥ : ConeStructure I M).cone x = ⊥ :=
  rfl

variable (C)

/-!
## C. The cone bundle
-/

@[simp]
lemma mem_totalSet {v : TangentBundle I M} : v ∈ C.totalSet ↔ v.2 ∈ C.cone v.1 :=
  Iff.rfl

@[simp]
lemma mem_interiorTotalSet {v : TangentBundle I M} :
    v ∈ C.interiorTotalSet ↔ v.2 ∈ interior (C.cone v.1 : Set (TangentSpace I v.1)) :=
  Iff.rfl

lemma interiorTotalSet_subset_totalSet : C.interiorTotalSet ⊆ C.totalSet :=
  fun _ hv ↦ C.mem_totalSet.2 (interior_subset (C.mem_interiorTotalSet.1 hv))

lemma totalSet_mono {C' : ConeStructure I M} (h : C ≤ C') : C.totalSet ⊆ C'.totalSet :=
  fun v hv ↦ C'.mem_totalSet.2 (h v.1 (C.mem_totalSet.1 hv))

lemma interiorTotalSet_mono {C' : ConeStructure I M} (h : C ≤ C') :
    C.interiorTotalSet ⊆ C'.interiorTotalSet :=
  fun v hv ↦ C'.mem_interiorTotalSet.2
    (interior_mono (SetLike.coe_subset_coe.2 (h v.1)) (C.mem_interiorTotalSet.1 hv))

@[simp]
lemma totalSet_bot : (⊥ : ConeStructure I M).totalSet = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦
    ConvexCone.notMem_bot ((⊥ : ConeStructure I M).mem_totalSet.1 h)

@[simp]
lemma interiorTotalSet_bot : (⊥ : ConeStructure I M).interiorTotalSet = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦
    ConvexCone.notMem_bot (interior_subset ((⊥ : ConeStructure I M).mem_interiorTotalSet.1 h))

/-!
## D. Timelike cones
-/

section Timelike

variable [IsManifold I 1 M]

@[simp]
lemma mem_timelike_cone {x : M} {v : TangentSpace I x} :
    v ∈ C.timelike.cone x ↔ (⟨x, v⟩ : TangentBundle I M) ∈ interior C.totalSet :=
  Iff.rfl

/-- The cone bundle of the timelike cone structure is the interior of the cone bundle. -/
lemma totalSet_timelike : C.timelike.totalSet = interior C.totalSet :=
  rfl

/-- Timelike vectors are causal. -/
lemma timelike_le : C.timelike ≤ C :=
  fun _ _ hv ↦ interior_subset (s := C.totalSet) hv

@[gcongr]
lemma timelike_mono {C' : ConeStructure I M} (h : C ≤ C') : C.timelike ≤ C'.timelike :=
  fun _ _ hv ↦ interior_mono (C.totalSet_mono h) hv

@[simp]
lemma timelike_bot : (⊥ : ConeStructure I M).timelike = ⊥ :=
  le_bot_iff.1 (⊥ : ConeStructure I M).timelike_le

@[simp]
lemma timelike_inf {C' : ConeStructure I M} : (C ⊓ C').timelike = C.timelike ⊓ C'.timelike := by
  ext x v
  have h : (C ⊓ C').totalSet = C.totalSet ∩ C'.totalSet := rfl
  simp [h, interior_inter]

/-- The timelike vectors lie in the interiors of the cones. -/
lemma timelike_cone_subset_interior (x : M) :
    (C.timelike.cone x : Set (TangentSpace I x)) ⊆ interior (C.cone x : Set (TangentSpace I x)) :=
  fun _ hv ↦ preimage_interior_subset_interior_preimage
    (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) x) hv

lemma interior_totalSet_subset_interiorTotalSet : interior C.totalSet ⊆ C.interiorTotalSet :=
  fun v hv ↦ C.timelike_cone_subset_interior v.1 hv

/-- **The two notions of timelike vector.** The interior of the cone bundle is the bundle of open
cones exactly when the latter is open. -/
lemma interior_totalSet_eq_interiorTotalSet_iff :
    interior C.totalSet = C.interiorTotalSet ↔ IsOpen C.interiorTotalSet :=
  ⟨fun h ↦ h ▸ isOpen_interior, fun h ↦ C.interior_totalSet_subset_interiorTotalSet.antisymm
    (interior_maximal C.interiorTotalSet_subset_totalSet h)⟩

/-- When the open cones form an open set, the timelike cones are the open cones. -/
lemma timelike_cone_eq_interior (hC : IsOpen C.interiorTotalSet) (x : M) :
    (C.timelike.cone x : Set (TangentSpace I x)) = interior (C.cone x : Set (TangentSpace I x)) :=
  (C.timelike_cone_subset_interior x).antisymm fun _ hv ↦
    interior_maximal C.interiorTotalSet_subset_totalSet hC (C.mem_interiorTotalSet.2 hv)

/-- The timelike cones of a continuous cone structure are its open cones. -/
lemma IsContinuous.timelike_cone_eq_interior {C : ConeStructure I M} (hC : C.IsContinuous)
    (x : M) :
    (C.timelike.cone x : Set (TangentSpace I x)) = interior (C.cone x : Set (TangentSpace I x)) :=
  C.timelike_cone_eq_interior hC.isOpen_interiorTotalSet x

lemma isProper_iff : C.IsProper ↔ C.IsClosedConeBundle ∧
    ∀ x, (C.timelike.cone x : Set (TangentSpace I x)).Nonempty :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- When the open cones form an open set, a cone structure is proper exactly when it is closed
with cones of nonempty interior. -/
lemma isProper_iff_of_isOpen (hC : IsOpen C.interiorTotalSet) :
    C.IsProper ↔ C.IsClosedConeBundle ∧
      ∀ x, (interior (C.cone x : Set (TangentSpace I x))).Nonempty := by
  simp only [isProper_iff, C.timelike_cone_eq_interior hC]

end Timelike

/-!
## E. Reversal
-/

/-- A vector lies in a cone of the reversed structure iff its negative lies in the cone. -/
@[simp]
lemma mem_reverse_cone {x : M} {v : TangentSpace I x} : v ∈ C.reverse.cone x ↔ -v ∈ C.cone x :=
  Iff.rfl

/-- Time reversal is an involution. -/
@[simp]
lemma reverse_reverse : C.reverse.reverse = C := by
  ext x v
  simp

lemma reverse_involutive : Function.Involutive (reverse : ConeStructure I M → _) :=
  reverse_reverse

lemma reverse_injective : Function.Injective (reverse : ConeStructure I M → _) :=
  reverse_involutive.injective

@[simp]
lemma reverse_inj {C' : ConeStructure I M} : C.reverse = C'.reverse ↔ C = C' :=
  reverse_injective.eq_iff

/-- Reversal preserves the order. -/
@[simp]
lemma reverse_le_reverse {C' : ConeStructure I M} : C.reverse ≤ C'.reverse ↔ C ≤ C' := by
  refine ⟨fun h x v hv ↦ ?_, fun h x _ hv ↦ h x hv⟩
  have hv' := h x ((by rwa [mem_reverse_cone, neg_neg]) : -v ∈ C.reverse.cone x)
  rwa [mem_reverse_cone, neg_neg] at hv'

/-- Time reversal as negation: `-C` has the cones `-C x`. -/
noncomputable instance instInvolutiveNeg : InvolutiveNeg (ConeStructure I M) where
  neg := reverse
  neg_neg := reverse_reverse

/-- The simp normal form of `-C` is `C.reverse`. -/
@[simp]
lemma neg_eq_reverse : -C = C.reverse :=
  rfl

@[simp]
lemma reverse_bot : (⊥ : ConeStructure I M).reverse = ⊥ := by
  ext x v
  simp

@[simp]
lemma reverse_inf {C' : ConeStructure I M} : (C ⊓ C').reverse = C.reverse ⊓ C'.reverse := by
  ext x v
  simp

/-- The open cones of the reversed structure are the negated open cones. -/
lemma mem_interior_reverse_cone {x : M} {v : TangentSpace I x} :
    v ∈ interior (C.reverse.cone x : Set (TangentSpace I x)) ↔
      -v ∈ interior (C.cone x : Set (TangentSpace I x)) := by
  have h : (C.reverse.cone x : Set (TangentSpace I x)) =
      Homeomorph.neg (TangentSpace I x) ⁻¹' (C.cone x : Set (TangentSpace I x)) := rfl
  rw [h, ← Homeomorph.preimage_interior]
  rfl

/-- Time reversal negates the timelike cones: fibrewise negation is a homeomorphism of `TM`. -/
@[simp]
lemma reverse_timelike [IsManifold I 1 M] : C.reverse.timelike = C.timelike.reverse := by
  set f : TangentBundle I M → TangentBundle I M := fun w ↦ ⟨w.1, (-1 : ℝ) • w.2⟩
  have hf : Continuous f := Bundle.continuous_fiberSMul E (TangentSpace I : M → Type _) (-1 : ℝ)
  have hff : ∀ w, f (f w) = w := fun w ↦ by simp [f]
  have hrev : C.reverse.totalSet = f ⁻¹' C.totalSet := by
    ext w
    simp [f, totalSet]
  ext x v
  rw [mem_timelike_cone, mem_reverse_cone, mem_timelike_cone, hrev]
  have hv : f ⟨x, v⟩ = ⟨x, -v⟩ := by simp [f]
  have hv' : f ⟨x, -v⟩ = ⟨x, v⟩ := by simp [f]
  have hS : f ⁻¹' (f ⁻¹' C.totalSet) = C.totalSet := by
    ext w
    simp only [mem_preimage, hff]
  constructor
  · intro h
    have h' : (⟨x, -v⟩ : TangentBundle I M) ∈ f ⁻¹' interior (f ⁻¹' C.totalSet) := by
      rwa [mem_preimage, hv']
    simpa only [hS] using preimage_interior_subset_interior_preimage hf h'
  · intro h
    exact preimage_interior_subset_interior_preimage hf (by rwa [mem_preimage, hv])

/-- The open cones are stable under positive scaling. -/
lemma smul_mem_interior_cone {x : M} {c : ℝ} (hc : 0 < c) {v : TangentSpace I x}
    (hv : v ∈ interior (C.cone x : Set (TangentSpace I x))) :
    c • v ∈ interior (C.cone x : Set (TangentSpace I x)) :=
  (C.cone x).smul_mem_interior hc hv

/-!
## F. Strictly wider cones
-/

section Narrower

variable [IsManifold I 1 M] {C} {C' C'' : ConeStructure I M}

lemma narrower_iff : C.Narrower C' ↔
    ∀ x, (C.cone x : Set (TangentSpace I x)) ⊆ C'.timelike.cone x :=
  Iff.rfl

/-- When the open cones of `C'` form an open set, `C < C'` means `C x ⊆ interior (C' x)`. -/
lemma narrower_iff_of_isOpen (hC' : IsOpen C'.interiorTotalSet) : C.Narrower C' ↔
    ∀ x, (C.cone x : Set (TangentSpace I x)) ⊆ interior (C'.cone x : Set (TangentSpace I x)) := by
  simp only [narrower_iff, C'.timelike_cone_eq_interior hC']

/-- Strictly wider cones are wider. -/
lemma Narrower.le (h : C.Narrower C') : C ≤ C' :=
  fun x _ hv ↦ C'.timelike_le x (h x hv)

lemma Narrower.mono_left {C₀ : ConeStructure I M} (h : C₀ ≤ C) (hC : C.Narrower C') :
    C₀.Narrower C' :=
  fun x _ hv ↦ hC x (h x hv)

lemma Narrower.mono_right (hC : C.Narrower C') (h : C' ≤ C'') : C.Narrower C'' :=
  fun x _ hv ↦ timelike_mono C' h x (hC x hv)

lemma Narrower.trans (h : C.Narrower C') (h' : C'.Narrower C'') : C.Narrower C'' :=
  h.mono_right h'.le

lemma bot_narrower : (⊥ : ConeStructure I M).Narrower C :=
  fun _ _ hv ↦ (ConvexCone.notMem_bot hv).elim

/-- `Narrower` is invariant under time reversal. -/
@[simp]
lemma narrower_reverse_iff : C.reverse.Narrower C'.reverse ↔ C.Narrower C' := by
  refine ⟨fun h x v hv ↦ ?_, fun h x v hv ↦ ?_⟩
  · have hv' : -v ∈ (C.reverse.cone x : Set (TangentSpace I x)) := by
      rwa [SetLike.mem_coe, mem_reverse_cone, neg_neg]
    have h' := h x hv'
    rwa [SetLike.mem_coe, reverse_timelike, mem_reverse_cone, neg_neg] at h'
  · rw [SetLike.mem_coe, reverse_timelike, mem_reverse_cone]
    exact h x hv

lemma Narrower.reverse (h : C.Narrower C') : C.reverse.Narrower C'.reverse :=
  narrower_reverse_iff.2 h

end Narrower

/-!
## G. Restriction to open subsets
-/

/-- The cones of the restriction to an open subset are the cones of the structure. -/
@[simp]
lemma restrict_cone (U : TopologicalSpace.Opens M) (x : U) :
    (C.restrict U).cone x = C.cone x :=
  rfl

lemma restrict_mono {C' : ConeStructure I M} (h : C ≤ C') (U : TopologicalSpace.Opens M) :
    C.restrict U ≤ C'.restrict U :=
  fun x ↦ h x

@[simp]
lemma reverse_restrict (U : TopologicalSpace.Opens M) :
    (C.restrict U).reverse = C.reverse.restrict U :=
  rfl

@[simp]
lemma restrict_bot (U : TopologicalSpace.Opens M) :
    (⊥ : ConeStructure I M).restrict U = ⊥ :=
  rfl

/-- In a closed cone structure the closure of every cone is salient: closedness puts it inside the
cone together with `0`, and a blunt convex cone is salient. -/
lemma IsClosedConeBundle.salient_closure [IsManifold I 1 M] (hC : C.IsClosedConeBundle)
    (x : M) :
    (C.cone x).closure.Salient := by
  have hcl : closure (C.cone x : Set (TangentSpace I x)) ⊆ insert 0 (C.cone x) := by
    refine closure_minimal (fun v hv ↦ Or.inr hv) ?_
    have hpre := hC.preimage (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) x)
    convert hpre using 1
    ext v
    simp [totalSet, or_comm]
  intro v hv hv0 hnv
  rw [ConvexCone.mem_closure] at hv hnv
  rcases hcl hv with h | h
  · exact hv0 h
  rcases hcl hnv with h' | h'
  · exact hv0 (neg_eq_zero.1 h')
  exact (C.blunt x).salient v h hv0 h'

section Const

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ConvexCone ℝ F}

@[simp]
lemma const_cone (hK : K.Blunt) (x : F) : (const K hK).cone x = K :=
  rfl

lemma const_mono {K' : ConvexCone ℝ F} (hK : K.Blunt) (hK' : K'.Blunt) (h : K ≤ K') :
    const K hK ≤ const K' hK' :=
  fun _ ↦ h

@[simp]
lemma const_le_const_iff {K' : ConvexCone ℝ F} (hK : K.Blunt) (hK' : K'.Blunt) :
    const K hK ≤ const K' hK' ↔ K ≤ K' :=
  ⟨fun h ↦ h 0, const_mono hK hK'⟩

@[simp]
lemma const_bot : const (⊥ : ConvexCone ℝ F) ConvexCone.notMem_bot = ⊥ :=
  rfl

/-- The open cones of a constant cone structure form an open set. -/
lemma isOpen_interiorTotalSet_const (hK : K.Blunt) : IsOpen (const K hK).interiorTotalSet := by
  have h : (const K hK).interiorTotalSet =
      tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F) ⁻¹' (univ ×ˢ interior (K : Set F)) := by
    ext v
    exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  rw [h]
  exact (isOpen_univ.prod isOpen_interior).preimage
    (tangentBundleModelSpaceHomeomorph _).continuous

/-- The timelike cones of a constant cone structure are the interior of its cone. -/
@[simp]
lemma coe_const_timelike_cone (hK : K.Blunt) (x : F) :
    ((const K hK).timelike.cone x : Set (TangentSpace 𝓘(ℝ, F) x)) = interior (K : Set F) :=
  (const K hK).timelike_cone_eq_interior (isOpen_interiorTotalSet_const hK) x

lemma const_narrower_const_iff {K' : ConvexCone ℝ F} (hK : K.Blunt) (hK' : K'.Blunt) :
    (const K hK).Narrower (const K' hK') ↔ (K : Set F) ⊆ interior (K' : Set F) := by
  rw [narrower_iff_of_isOpen (isOpen_interiorTotalSet_const hK')]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- A constant cone structure is continuous when the cone with `0` is closed and has nonempty
interior. -/
lemma const_isContinuous (hK : K.Blunt) (hcl : IsClosed (insert 0 (K : Set F)))
    (hint : (interior (K : Set F)).Nonempty) : (const K hK).IsContinuous where
  isClosedConeBundle := by
    have h : (const K hK).totalSet ∪ {v : TangentBundle 𝓘(ℝ, F) F | v.2 = 0} =
        tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F) ⁻¹' (univ ×ˢ insert 0 (K : Set F)) := by
      ext v
      exact ⟨fun h ↦ ⟨trivial, h.symm⟩, fun h ↦ h.2.symm⟩
    rw [IsClosedConeBundle, h]
    exact (isClosed_univ.prod hcl).preimage (tangentBundleModelSpaceHomeomorph _).continuous
  nonempty_timelike x := by
    rw [coe_const_timelike_cone]
    exact hint
  isOpen_interiorTotalSet := isOpen_interiorTotalSet_const hK

end Const

end Manifold.ConeStructure
