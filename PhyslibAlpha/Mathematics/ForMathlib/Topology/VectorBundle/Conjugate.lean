/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.VectorBundle.Basic

/-!
# Conjugating transition functions

## i. Overview

An equivalence of model fibres intertwining the transition functions induces
a homeomorphism of total spaces over the identity.

## ii. Key results

* `conjMap`
* `conjHomeomorph_apply`
* `conjHomeomorph_symm_apply`
* `comp_continuousLinearMapAt_eq_zero_iff`

## iii. Table of contents

- A. Conjugating transition functions

## iv. References

* `Mathlib.Topology.VectorBundle.Basic`
-/

/-!
## A. Conjugating transition functions
-/

@[expose] public section

noncomputable section

open Bundle

namespace VectorBundleCore

variable {R : Type*} [NontriviallyNormedField R]
variable {B : Type*} [TopologicalSpace B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace R F]
variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace R F']
variable {ι : Type*}
variable (Z : VectorBundleCore R B F ι) (Z' : VectorBundleCore R B F' ι)

/-- **The map of total spaces attached to an equivalence `φ` of model fibres**: the base point is
kept and the fibre coordinate is moved by `φ`. It is a morphism of bundles exactly when `φ`
intertwines the two cocycles, which is the hypothesis of the results below. -/
def conjMap (φ : F ≃L[R] F') : TotalSpace F Z.Fiber → TotalSpace F' Z'.Fiber :=
  fun p => ⟨p.proj, φ p.2⟩

variable {Z Z'}

/-- Conjugation fixes the base point. -/
@[simp] lemma conjMap_proj (φ : F ≃L[R] F') (p : TotalSpace F Z.Fiber) :
    (Z.conjMap Z' φ p).proj = p.proj :=
  rfl

/-- Conjugation acts on the fibre by the given equivalence. -/
@[simp] lemma conjMap_snd (φ : F ≃L[R] F') (p : TotalSpace F Z.Fiber) :
    (Z.conjMap Z' φ p).2 = φ p.2 :=
  rfl

/-- The fibre of `VectorBundleCore.conjMap` at a point of the base. The fibres of a core are its
own coordinates, so the fibre map is `φ` itself. -/
def conjEquivAt (φ : F ≃L[R] F') (x : B) : Z.Fiber x ≃L[R] Z'.Fiber x := φ

/-- The induced fibre equivalence acts by the model equivalence. -/
@[simp] lemma conjEquivAt_apply (φ : F ≃L[R] F') (x : B) (v : Z.Fiber x) :
    conjEquivAt (Z := Z) (Z' := Z') φ x v = φ v :=
  rfl

/-- The total map is given by the induced fibre equivalences. -/
lemma conjMap_eq_conjEquivAt (φ : F ≃L[R] F') (p : TotalSpace F Z.Fiber) :
    Z.conjMap Z' φ p = ⟨p.proj, conjEquivAt (Z := Z) (Z' := Z') φ p.proj p.2⟩ :=
  rfl

/-- The inverse equivalence intertwines the two cocycles the other way. -/
lemma conj_symm {φ : F ≃L[R] F'}
    (hbase : ∀ i, Z'.baseSet i = Z.baseSet i)
    (hconj : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, ∀ v : F,
      φ (Z.coordChange i j x v) = Z'.coordChange i j x (φ v))
    (i j : ι) (x : B) (hx : x ∈ Z'.baseSet i ∩ Z'.baseSet j) (w : F') :
    φ.symm (Z'.coordChange i j x w) = Z.coordChange i j x (φ.symm w) := by
  have hx' : x ∈ Z.baseSet i ∩ Z.baseSet j := ⟨(hbase i) ▸ hx.1, (hbase j) ▸ hx.2⟩
  have := hconj i j x hx' (φ.symm w)
  rw [φ.apply_symm_apply] at this
  rw [← this, φ.symm_apply_apply]

/-- **The reading of `VectorBundleCore.conjMap` in a local trivialization**: on the base set of the
index `i` it is `φ` on the fibre slot, with the base point untouched. -/
lemma localTriv_conjMap {φ : F ≃L[R] F'}
    (hindex : ∀ x, Z'.indexAt x = Z.indexAt x)
    (hconj : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, ∀ v : F,
      φ (Z.coordChange i j x v) = Z'.coordChange i j x (φ v))
    (i : ι) (p : TotalSpace F Z.Fiber) (hp : p.proj ∈ Z.baseSet i) :
    Z'.localTriv i (Z.conjMap Z' φ p) = (p.proj, φ (Z.localTriv i p).2) := by
  have hmem : p.proj ∈ Z.baseSet (Z.indexAt p.proj) ∩ Z.baseSet i :=
    ⟨Z.mem_baseSet_at p.proj, hp⟩
  have hc := hconj (Z.indexAt p.proj) i p.proj hmem p.2
  exact congrArg (Prod.mk p.proj) ((congrArg (fun j => Z'.coordChange j i p.proj (φ p.2))
    (hindex p.proj)).trans hc.symm)

/-- The reading of `VectorBundleCore.conjMap` in the preferred trivializations at a base point. -/
lemma trivializationAt_conjMap {φ : F ≃L[R] F'}
    (hindex : ∀ x, Z'.indexAt x = Z.indexAt x)
    (hconj : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, ∀ v : F,
      φ (Z.coordChange i j x v) = Z'.coordChange i j x (φ v))
    (x₀ : B) (p : TotalSpace F Z.Fiber) (hp : p.proj ∈ Z.baseSet (Z.indexAt x₀)) :
    (trivializationAt F' Z'.Fiber x₀ (Z.conjMap Z' φ p)).2 =
      φ (trivializationAt F Z.Fiber x₀ p).2 := by
  have h1 : trivializationAt F' Z'.Fiber x₀ = Z'.localTriv (Z.indexAt x₀) := by
    exact congrArg Z'.localTriv (hindex x₀)
  rw [h1]
  exact congrArg Prod.snd (localTriv_conjMap hindex hconj (Z.indexAt x₀) p hp)

/-- **`VectorBundleCore.conjMap` is continuous.** In the preferred trivialization at the base point
it is `φ` on the fibre slot, and `φ` is continuous. -/
lemma continuous_conjMap {φ : F ≃L[R] F'}
    (hindex : ∀ x, Z'.indexAt x = Z.indexAt x)
    (hconj : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, ∀ v : F,
      φ (Z.coordChange i j x v) = Z'.coordChange i j x (φ v)) :
    Continuous (Z.conjMap Z' φ) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [FiberBundle.continuousAt_totalSpace F']
  refine ⟨Z.continuous_proj.continuousAt, ?_⟩
  have hread : ContinuousAt
      (fun q : TotalSpace F Z.Fiber => (trivializationAt F Z.Fiber p.proj q).2) p :=
    ((FiberBundle.continuousAt_totalSpace (E := Z.Fiber) F id (x₀ := p)).1 continuousAt_id).2
  have hcomp : ContinuousAt
      (fun q : TotalSpace F Z.Fiber => φ (trivializationAt F Z.Fiber p.proj q).2) p :=
    φ.continuous.continuousAt.comp hread
  refine hcomp.congr ?_
  have hopen : IsOpen (Bundle.TotalSpace.proj ⁻¹' Z.baseSet (Z.indexAt p.proj) :
      Set (TotalSpace F Z.Fiber)) :=
    (Z.isOpen_baseSet _).preimage Z.continuous_proj
  filter_upwards [hopen.mem_nhds (Z.mem_baseSet_at p.proj)] with q hq
  exact (trivializationAt_conjMap hindex hconj p.proj q hq).symm

/-- **Conjugate cores carry the same bundle**: the map of total spaces is a homeomorphism, over
the identity of the base, and `φ` on every fibre. -/
def conjHomeomorph {φ : F ≃L[R] F'}
    (hbase : ∀ i, Z'.baseSet i = Z.baseSet i)
    (hindex : ∀ x, Z'.indexAt x = Z.indexAt x)
    (hconj : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, ∀ v : F,
      φ (Z.coordChange i j x v) = Z'.coordChange i j x (φ v)) :
    TotalSpace F Z.Fiber ≃ₜ TotalSpace F' Z'.Fiber where
  toFun := Z.conjMap Z' φ
  invFun := Z'.conjMap Z φ.symm
  left_inv p := by
    refine Bundle.TotalSpace.ext rfl ?_
    exact heq_of_eq (φ.symm_apply_apply p.2)
  right_inv p := by
    refine Bundle.TotalSpace.ext rfl ?_
    exact heq_of_eq (φ.apply_symm_apply p.2)
  continuous_toFun := continuous_conjMap hindex hconj
  continuous_invFun :=
    continuous_conjMap (fun x => (hindex x).symm)
      (fun i j x hx w => conj_symm hbase hconj i j x hx w)

/-- The forward homeomorphism acts by conjugation. -/
@[simp] lemma conjHomeomorph_apply {φ : F ≃L[R] F'}
    (hbase : ∀ i, Z'.baseSet i = Z.baseSet i)
    (hindex : ∀ x, Z'.indexAt x = Z.indexAt x)
    (hconj : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, ∀ v : F,
      φ (Z.coordChange i j x v) = Z'.coordChange i j x (φ v))
    (p : TotalSpace F Z.Fiber) :
    conjHomeomorph hbase hindex hconj p = Z.conjMap Z' φ p :=
  rfl

/-- The inverse acts by conjugation with the inverse equivalence. -/
@[simp] lemma conjHomeomorph_symm_apply {φ : F ≃L[R] F'}
    (hbase : ∀ i, Z'.baseSet i = Z.baseSet i)
    (hindex : ∀ x, Z'.indexAt x = Z.indexAt x)
    (hconj : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, ∀ v : F,
      φ (Z.coordChange i j x v) = Z'.coordChange i j x (φ v))
    (p : TotalSpace F' Z'.Fiber) :
    (conjHomeomorph hbase hindex hconj).symm p = Z'.conjMap Z φ.symm p :=
  rfl

end VectorBundleCore

namespace Bundle.Trivialization

variable {R : Type*} [NontriviallyNormedField R]
variable {B : Type*} [TopologicalSpace B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace R F]
variable {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)]
variable [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
variable {G : Type*} [TopologicalSpace G] [AddCommMonoid G] [Module R G]

/-- On its base set the fibre map of a linear trivialization is onto the model fibre, so a
continuous linear map on the model fibre vanishes exactly when it vanishes after the fibre map. -/
lemma comp_continuousLinearMapAt_eq_zero_iff (e : Trivialization F (π F E)) [e.IsLinear R]
    {b : B} (hb : b ∈ e.baseSet) (L : F →L[R] G) :
    L.comp (e.continuousLinearMapAt R b) = 0 ↔ L = 0 := by
  refine ⟨fun h => ContinuousLinearMap.ext fun y => ?_, fun h => by
    rw [h, ContinuousLinearMap.zero_comp]⟩
  rw [zero_apply, ← e.continuousLinearMapAt_symmL (R := R) hb y, ← ContinuousLinearMap.comp_apply,
    h, zero_apply]

end Bundle.Trivialization
