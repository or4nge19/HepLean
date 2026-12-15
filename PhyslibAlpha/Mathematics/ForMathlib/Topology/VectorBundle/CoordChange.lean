/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.VectorBundle.Constructions

/-!
# Coordinate changes of vector-bundle trivializations

Mathlib's `Bundle.Trivialization.coordChangeL` is the fibrewise transition between two
trivializations of a topological vector bundle.

## i. Overview

This file proves that it is the identity on the
diagonal, satisfies the cocycle identity on triple overlaps, factors through the fibre coordinate
maps, and commutes with pullback; and it rewrites the coordinate readout of a bundle map at two
centres through these transitions.

**Implementation notes**

The lemmas live in the root namespace `Trivialization`, not in `Bundle.Trivialization`, so dot
notation does not reach them. `Trivialization.pullback_symmL` and
`Trivialization.pullback_continuousLinearMapAt` are the unapplied forms of
`Bundle.Trivialization.pullback_symmL` and `Bundle.Trivialization.pullback_continuousLinearMapAt`.

## ii. Key results

* `Trivialization.coordChangeL_refl`, `Trivialization.coordChangeL_self`: the transition from a
  trivialization to itself is the identity.
* `Trivialization.coordChangeL_comp`: the cocycle identity on triple overlaps.
* `Trivialization.coordChangeL_eq_continuousLinearMapAt_comp_symmL`: on an overlap the transition
  is the fibre coordinate map of the target after the inverse one of the source.
* `Trivialization.symmL_comp_coordChangeL`: inverse fibre charts intertwine with transitions.
* `Trivialization.continuousLinearMapAt_apply_of_notMem`: the fibre coordinate map vanishes off
  the base set.
* `Trivialization.pullback_coordChangeL`: pullback preserves transitions.
* `ContinuousLinearMap.inCoordinates_coordChange`: the readout of `ϕ : E x →L E' y` at centres
  `x₀`, `y₀` is its readout at `x`, `y` conjugated by the transitions.

## iii. Table of contents

- A. Coordinate changes of vector-bundle trivializations
- B. Coordinate readouts of bundle maps at two centres

## iv. References

* `Mathlib.Topology.VectorBundle.Constructions`
-/

/-!
## A. Coordinate changes of vector-bundle trivializations
-/

@[expose] public section

noncomputable section

open Bundle

namespace Trivialization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {B : Type*} [TopologicalSpace B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
variable [∀ x : B, TopologicalSpace (V x)] [∀ x : B, AddCommMonoid (V x)]
variable [∀ x : B, Module 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

variable {B' : Type*} [TopologicalSpace B']
variable {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B]

/-- The transition from a trivialization to itself is `1`; `coordChangeL_refl` is the equivalence
form. -/
lemma coordChangeL_self
    (e : Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
    [MemTrivializationAtlas e] (x : B) :
    (e.coordChangeL 𝕜 e x : F →L[𝕜] F) = 1 := by
  classical
  by_cases hx : x ∈ e.baseSet
  · ext v
    show e.coordChangeL 𝕜 e x v = v
    rw [Trivialization.coordChangeL_apply' (e := e) (e' := e) ⟨hx, hx⟩]
    simpa using congrArg Prod.snd
      (e.apply_symm_apply' (b := x) (x := v) hx)
  · rw [Trivialization.coordChangeL]
    simp [hx]
    rfl

/-- The transition from a trivialization to itself is the identity equivalence. -/
@[simp] lemma coordChangeL_refl
    (e : Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
    [MemTrivializationAtlas e] (x : B) :
    e.coordChangeL 𝕜 e x = ContinuousLinearEquiv.refl 𝕜 F := by
  ext v
  show (e.coordChangeL 𝕜 e x : F →L[𝕜] F) v = (ContinuousLinearEquiv.refl 𝕜 F : F →L[𝕜] F) v
  exact congrArg (fun L : F →L[𝕜] F => L v) (Trivialization.coordChangeL_self (e := e) x)

/-- Coordinate changes between bundle trivializations compose on triple overlaps. -/
lemma coordChangeL_comp
    (e₀ e₁ e₂ : Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
    [MemTrivializationAtlas e₀] [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂]
    {x : B} (hx : x ∈ e₀.baseSet ∩ e₁.baseSet ∩ e₂.baseSet) :
    ((e₁.coordChangeL 𝕜 e₂ x : F →L[𝕜] F).comp (e₀.coordChangeL 𝕜 e₁ x : F →L[𝕜] F)) =
      (e₀.coordChangeL 𝕜 e₂ x : F →L[𝕜] F) := by
  have h₀₁ : x ∈ e₀.baseSet ∩ e₁.baseSet := hx.1
  have h₁₂ : x ∈ e₁.baseSet ∩ e₂.baseSet := ⟨hx.1.2, hx.2⟩
  have h₀₂ : x ∈ e₀.baseSet ∩ e₂.baseSet := ⟨hx.1.1, hx.2⟩
  ext v
  show e₁.coordChangeL 𝕜 e₂ x (e₀.coordChangeL 𝕜 e₁ x v) = e₀.coordChangeL 𝕜 e₂ x v
  let y : Bundle.TotalSpace F V := e₀.toOpenPartialHomeomorph.symm (x, v)
  have hyproj : y.proj = x := by
    simpa [y] using e₀.proj_symm_apply' (b := x) (x := v) h₀₁.1
  have hy₁ : y ∈ e₁.source := by
    refine e₁.mem_source.mpr ?_
    simpa [hyproj] using h₀₁.2
  rw [Trivialization.coordChangeL_apply' (e := e₁) (e' := e₂) h₁₂,
    Trivialization.coordChangeL_apply' (e := e₀) (e' := e₂) h₀₂,
    Trivialization.coordChangeL_apply' (e := e₀) (e' := e₁) h₀₁]
  simpa [hyproj] using congrArg Prod.snd (congrArg e₂ <| e₁.symm_apply_mk_proj (x := y) hy₁)

/--
On overlaps, the coordinate change from `e` to `e'` is the forward fiber coordinate map of `e'`
composed with the inverse fiber coordinate map of `e`.
-/
lemma coordChangeL_eq_continuousLinearMapAt_comp_symmL
    (e e' : Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : B}
    (hx : x ∈ e.baseSet ∩ e'.baseSet) :
    (e.coordChangeL 𝕜 e' x : F →L[𝕜] F) =
      (e'.continuousLinearMapAt 𝕜 x).comp (e.symmL 𝕜 x) := by
  ext v
  change e.coordChangeL 𝕜 e' x v = ((e'.continuousLinearMapAt 𝕜 x).comp (e.symmL 𝕜 x)) v
  rw [Trivialization.coordChangeL_apply' (e := e) (e' := e') hx]
  rw [ContinuousLinearMap.comp_apply, Trivialization.symmL_apply e hx.1]
  have hsymm : e.toOpenPartialHomeomorph.symm (x, v) = Bundle.TotalSpace.mk x (e.symm x v) := by
    simpa using ((e.mk_symm hx.1 v).symm)
  rw [Trivialization.continuousLinearMapAt_apply, e'.coe_linearMapAt_of_mem hx.2, hsymm]

/--
The inverse fiber chart of `e` composed with the coordinate change from `e'` to `e`
recovers the inverse fiber chart of `e'`.
-/
lemma symmL_comp_coordChangeL
    (e e' : Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : B}
    (hx : x ∈ e.baseSet ∩ e'.baseSet) :
    (e.symmL 𝕜 x).comp (e'.coordChangeL 𝕜 e x : F →L[𝕜] F) = e'.symmL 𝕜 x := by
  rw [Trivialization.coordChangeL_eq_continuousLinearMapAt_comp_symmL
    (e := e') (e' := e) hx.symm]
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  exact Trivialization.symmL_continuousLinearMapAt e hx.1 _

omit [VectorBundle 𝕜 F V] in
/--
Off the base set the fiber coordinate map of a trivialization vanishes. This is the `notMem`
companion of Mathlib's `Bundle.Trivialization.continuousLinearMapAt_apply_of_mem`.
-/
lemma continuousLinearMapAt_apply_of_notMem
    (e : Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
    [e.IsLinear 𝕜] {x : B} (hx : x ∉ e.baseSet) (v : V x) :
    e.continuousLinearMapAt 𝕜 x v = 0 := by
  rw [Trivialization.continuousLinearMapAt_apply, e.linearMapAt_apply, ite_eq_right hx]

omit [VectorBundle 𝕜 F V] in
omit [(x : B) → TopologicalSpace (V x)] [FiberBundle F V] in
/--
A pullback trivialization reads the fiber exactly as the original trivialization does at the image
point.
-/
lemma pullback_snd_apply
    (e : Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
    (f : K) (x : B') (v : V (f x)) :
    ((e.pullback f) ⟨x, v⟩).2 = (e ⟨f x, v⟩).2 :=
  rfl

omit [VectorBundle 𝕜 F V] in
omit [(x : B) → TopologicalSpace (V x)] [FiberBundle F V] in
/--
On the base set, the fiber inverse of a pullback trivialization is the fiber inverse of the
original trivialization at the image point.
-/
lemma pullback_symm_of_mem
    (e : Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
    (f : K) {x : B'} (hx : f x ∈ e.baseSet) (y : F) :
    (e.pullback f).symm x y = e.symm (f x) y := by
  have hx' : x ∈ (e.pullback f).baseSet := hx
  have hy : ((e.pullback f) ⟨x, e.symm (f x) y⟩).2 = y := by
    rw [pullback_snd_apply, e.apply_mk_symm hx]
  exact (congrArg ((e.pullback f).symm x) hy.symm).trans
    ((e.pullback f).symm_apply_apply_mk hx' _)

omit [VectorBundle 𝕜 F V] in
/-- The inverse fibre chart of a pullback trivialization over `x` is that of the original one over
`f x`. -/
@[simp] lemma pullback_symmL
    (e : Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
    [e.IsLinear 𝕜] (f : K) (x : B') :
    (e.pullback f).symmL 𝕜 x = e.symmL 𝕜 (f x) := by
  apply ContinuousLinearMap.ext
  intro v
  by_cases hx : f x ∈ e.baseSet
  · have hx' : x ∈ (e.pullback f).baseSet := hx
    exact ((e.pullback f).symmL_apply hx' v).trans
      ((pullback_symm_of_mem e f hx v).trans (e.symmL_apply hx v).symm)
  · have hx' : x ∉ (e.pullback f).baseSet := hx
    exact ((e.pullback f).symmL_apply_of_notMem hx' v).trans
      (e.symmL_apply_of_notMem hx v).symm

omit [VectorBundle 𝕜 F V] in
/-- The fibre coordinate map of a pullback trivialization over `x` is that of the original one over
`f x`. -/
@[simp] lemma pullback_continuousLinearMapAt
    (e : Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
    [e.IsLinear 𝕜] (f : K) (x : B') :
    (e.pullback f).continuousLinearMapAt 𝕜 x = e.continuousLinearMapAt 𝕜 (f x) := by
  apply ContinuousLinearMap.ext
  intro v
  by_cases hx : f x ∈ e.baseSet
  · have hx' : x ∈ (e.pullback f).baseSet := hx
    exact (Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 (e.pullback f) hx' v).trans
      ((pullback_snd_apply e f x v).trans
        (Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 e hx v).symm)
  · have hx' : x ∉ (e.pullback f).baseSet := hx
    exact (continuousLinearMapAt_apply_of_notMem (e.pullback f) hx' v).trans
      (continuousLinearMapAt_apply_of_notMem e hx v).symm

omit [VectorBundle 𝕜 F V] in
omit [(x : B) → TopologicalSpace (V x)] [FiberBundle F V] in
/-- The transition between two pullback trivializations over `x` is the transition between the
original ones over `f x`. -/
lemma pullback_coordChangeL
    (e e' : Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
    [e.IsLinear 𝕜] [e'.IsLinear 𝕜]
    (f : K) {x : B'} (hx : x ∈ (e.pullback f).baseSet ∩ (e'.pullback f).baseSet) :
    ((e.pullback f).coordChangeL 𝕜 (e'.pullback f) x : F →L[𝕜] F) =
      e.coordChangeL 𝕜 e' (f x) := by
  ext v
  change (e.pullback f).coordChangeL 𝕜 (e'.pullback f) x v = e.coordChangeL 𝕜 e' (f x) v
  rw [Trivialization.coordChangeL_apply' (e := e.pullback f) (e' := e'.pullback f) hx]
  rw [Trivialization.coordChangeL_apply' (e := e) (e' := e') (by simpa using hx)]
  have hsymm :
      e.toOpenPartialHomeomorph.symm (f x, v) =
        Bundle.TotalSpace.mk (f x) (e.symm (f x) v) := by
    simpa using ((e.mk_symm hx.1 v).symm)
  have hproj : ((e.pullback f).toOpenPartialHomeomorph.symm (x, v)).proj = x :=
    (e.pullback f).proj_symm_apply ⟨hx.1, Set.mem_univ v⟩
  simp [Trivialization.pullback_apply, Bundle.Pullback.lift, hsymm]
  cases hproj
  rfl

end Trivialization

/-!
## B. Coordinate readouts of bundle maps at two centres
-/

open FiberBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {B : Type*} [TopologicalSpace B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
variable {B' : Type*} [TopologicalSpace B']
variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
variable {E' : B' → Type*} [TopologicalSpace (TotalSpace F' E')]
  [∀ y, TopologicalSpace (E' y)] [∀ y, AddCommGroup (E' y)] [∀ y, Module 𝕜 (E' y)]
  [FiberBundle F' E'] [VectorBundle 𝕜 F' E']

/-- The readout of `ϕ` in the preferred trivializations at `x₀` and `y₀` is its readout at `x` and
`y`, conjugated by the coordinate changes between the two pairs of trivializations. -/
lemma ContinuousLinearMap.inCoordinates_coordChange
    {x₀ x : B} (hx : x ∈ (trivializationAt F E x₀).baseSet)
    {y₀ y : B'} (hy : y ∈ (trivializationAt F' E' y₀).baseSet)
    (ϕ : E x →L[𝕜] E' y) :
    inCoordinates F E F' E' x₀ x y₀ y ϕ =
      ((trivializationAt F' E' y).coordChangeL 𝕜 (trivializationAt F' E' y₀) y :
          F' →L[𝕜] F').comp
        ((inCoordinates F E F' E' x x y y ϕ).comp
          ((trivializationAt F E x₀).coordChangeL 𝕜 (trivializationAt F E x) x :
            F →L[𝕜] F)) := by
  set e := trivializationAt F E x₀
  set e' := trivializationAt F E x
  set f := trivializationAt F' E' y₀
  set f' := trivializationAt F' E' y
  have hx' : x ∈ e.baseSet ∩ e'.baseSet := ⟨hx, mem_baseSet_trivializationAt F E x⟩
  have hy' : y ∈ f.baseSet ∩ f'.baseSet := ⟨hy, mem_baseSet_trivializationAt F' E' y⟩
  have hF : (f'.coordChangeL 𝕜 f y : F' →L[𝕜] F') =
      (f.continuousLinearMapAt 𝕜 y).comp (f'.symmL 𝕜 y) :=
    Trivialization.coordChangeL_eq_continuousLinearMapAt_comp_symmL
      (e := f') (e' := f) hy'.symm
  have hE : (e'.symmL 𝕜 x).comp (e.coordChangeL 𝕜 e' x : F →L[𝕜] F) = e.symmL 𝕜 x :=
    Trivialization.symmL_comp_coordChangeL (e := e') (e' := e) hx'.symm
  ext v
  change f.continuousLinearMapAt 𝕜 y (ϕ (e.symmL 𝕜 x v)) =
    (f'.coordChangeL 𝕜 f y : F' →L[𝕜] F')
      (f'.continuousLinearMapAt 𝕜 y (ϕ (e'.symmL 𝕜 x (e.coordChangeL 𝕜 e' x v))))
  rw [hF, ContinuousLinearMap.comp_apply]
  rw [Trivialization.symmL_continuousLinearMapAt f'
    (mem_baseSet_trivializationAt F' E' y)]
  congr 2
  exact (ContinuousLinearMap.ext_iff.mp hE v).symm
