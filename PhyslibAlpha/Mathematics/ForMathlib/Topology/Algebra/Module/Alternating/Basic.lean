/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Reindexing and composition laws for continuous alternating maps

A continuous alternating map can be reindexed along an equivalence of index types, and pre- and
post-composed with continuous linear maps.

## i. Overview

This file gives the reindexing, its compatibility with
precomposition, the injectivity of precomposition by a surjection, the compatibility of the
one-slot maps `ContinuousAlternatingMap.ofSubsingleton` with precomposition, and the identity,
zero and associativity laws of pre- and post-composition.

* `ContinuousAlternatingMap.domDomCongr`: transport of the argument indices along an equivalence.
* `ContinuousAlternatingMap.domDomCongrEquiv`: the same, as an equivalence.

## ii. Key results

* `ContinuousAlternatingMap.compContinuousLinearMap_injective`: precomposition by a surjection is
  injective.
* `ContinuousAlternatingMap.ofSubsingleton_compContinuousLinearMap`: filling the single slot of a
  subsingleton index commutes with precomposition.

## iii. Table of contents

- A. Reindexing and composition laws for continuous alternating maps
- B. Identity, zero and associativity laws of pre- and post-composition

## iv. References

* `Mathlib.Topology.Algebra.Module.Alternating.Basic`
-/

/-!
## A. Reindexing and composition laws for continuous alternating maps
-/

@[expose] public section

namespace ContinuousAlternatingMap

variable {R M F ι κ : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid F] [Module R F] [TopologicalSpace F]

/-- Transport the argument indices along an equivalence. -/
def domDomCongr {R M F ι κ : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid F] [Module R F] [TopologicalSpace F]
    (e : ι ≃ κ) (f : M [⋀^ι]→L[R] F) : M [⋀^κ]→L[R] F :=
  { f.toAlternatingMap.domDomCongr e with
    cont := f.cont.comp (continuous_pi fun i => continuous_apply (e i)) }

@[simp] lemma domDomCongr_apply (e : ι ≃ κ) (f : M [⋀^ι]→L[R] F) (v : κ → M) :
    domDomCongr e f v = f (v ∘ e) := rfl

@[simp] lemma toAlternatingMap_domDomCongr (e : ι ≃ κ) (f : M [⋀^ι]→L[R] F) :
    (domDomCongr e f).toAlternatingMap = f.toAlternatingMap.domDomCongr e := rfl

/-- Reindexing along an equivalence is invertible. -/
def domDomCongrEquiv {R M F ι κ : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid F] [Module R F] [TopologicalSpace F]
    (e : ι ≃ κ) : (M [⋀^ι]→L[R] F) ≃ (M [⋀^κ]→L[R] F) where
  toFun := domDomCongr e
  invFun := domDomCongr e.symm
  left_inv f := ext fun v => congrArg f (funext fun i => congrArg v (e.symm_apply_apply i))
  right_inv f := ext fun v => congrArg f (funext fun i => congrArg v (e.apply_symm_apply i))

/-- Reindexing commutes with precomposition on the argument space. -/
lemma domDomCongr_compContinuousLinearMap {M' : Type*}
    [AddCommMonoid M'] [Module R M'] [TopologicalSpace M']
    (e : ι ≃ κ) (f : M [⋀^ι]→L[R] F) (A : M' →L[R] M) :
    domDomCongr e (f.compContinuousLinearMap A) =
      (domDomCongr e f).compContinuousLinearMap A := by
  ext v
  rfl

/-- Precomposition by a surjection is injective: the continuous companion of
`AlternatingMap.compLinearMap_injective`. -/
lemma compContinuousLinearMap_injective {M' : Type*} [AddCommMonoid M'] [Module R M']
    [TopologicalSpace M'] (A : M' →L[R] M) (hA : Function.Surjective A) :
    Function.Injective fun f : M [⋀^ι]→L[R] F => f.compContinuousLinearMap A := fun _f _g hfg =>
  toAlternatingMap_injective <|
    AlternatingMap.compLinearMap_injective (A : M' →ₗ[R] M) hA <|
      AlternatingMap.ext fun v => congrArg (fun h : M' [⋀^ι]→L[R] F => h v) hfg

/-- Filling the single slot of a subsingleton index commutes with precomposition. -/
lemma ofSubsingleton_compContinuousLinearMap {M' N : Type*}
    [AddCommMonoid M'] [Module R M'] [TopologicalSpace M']
    [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    [Subsingleton ι] (i : ι) (f : M →L[R] N) (g : M' →L[R] M) :
    (ofSubsingleton R M N i f).compContinuousLinearMap g =
      ofSubsingleton R M' N i (f.comp g) := by
  ext v
  rfl

/-!
## B. Identity, zero and associativity laws of pre- and post-composition
-/

section Comp

variable {M' N P Q : Type*}
  [AddCommMonoid M'] [Module R M'] [TopologicalSpace M']
  [AddCommMonoid N] [Module R N] [TopologicalSpace N]
  [AddCommMonoid P] [Module R P] [TopologicalSpace P]
  [AddCommMonoid Q] [Module R Q] [TopologicalSpace Q]

@[simp]
lemma compContinuousLinearMap_id (g : M [⋀^ι]→L[R] N) :
    g.compContinuousLinearMap (ContinuousLinearMap.id R M) = g :=
  ext fun _ ↦ rfl

@[simp]
lemma zero_compContinuousLinearMap (f : M' →L[R] M) :
    (0 : M [⋀^ι]→L[R] N).compContinuousLinearMap f = 0 :=
  ext fun _ ↦ rfl

@[simp]
lemma compContinuousLinearMap_zero [Nonempty ι] (g : M [⋀^ι]→L[R] N) :
    g.compContinuousLinearMap (0 : M' →L[R] M) = 0 :=
  ext fun _ ↦ g.map_zero

lemma compContinuousLinearMap_comp (g : M [⋀^ι]→L[R] N) (f : P →L[R] M) (h : Q →L[R] P) :
    (g.compContinuousLinearMap f).compContinuousLinearMap h =
      g.compContinuousLinearMap (f.comp h) :=
  ext fun _ ↦ rfl

@[simp]
lemma _root_.ContinuousLinearMap.id_compContinuousAlternatingMap (g : M [⋀^ι]→L[R] N) :
    (ContinuousLinearMap.id R N).compContinuousAlternatingMap g = g :=
  ext fun _ ↦ rfl

lemma _root_.ContinuousLinearMap.compContinuousAlternatingMap_comp
    (k : N →L[R] P) (g : M →L[R] N) (ϕ : Q [⋀^ι]→L[R] M) :
    k.compContinuousAlternatingMap (g.compContinuousAlternatingMap ϕ) =
      (k.comp g).compContinuousAlternatingMap ϕ :=
  ext fun _ ↦ rfl

lemma _root_.ContinuousLinearMap.compContinuousAlternatingMap_compContinuousLinearMap
    (k : N →L[R] P) (ϕ : M [⋀^ι]→L[R] N) (f : Q →L[R] M) :
    (k.compContinuousAlternatingMap ϕ).compContinuousLinearMap f =
      k.compContinuousAlternatingMap (ϕ.compContinuousLinearMap f) :=
  ext fun _ ↦ rfl

end Comp

end ContinuousAlternatingMap
