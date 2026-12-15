/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.VectorBundle.Constructions

/-!
# Topological module structure on the fibres of a pullback bundle, and its frames

Pullbacks inherit fibrewise continuity of addition and scalar multiplication.

## i. Overview

Mathlib gives the fibres of `f *ᵖ E` a `TopologicalSpace`, an `AddCommMonoid`, an `SMul` and a
`Module`, which is what `VectorBundle.pullback` needs. Since `Bundle.Pullback` is a `def`, instance
search does not unfold `(f *ᵖ E) x` to `E (f x)`, so the further structure that sections of a
pullback bundle and hom bundles into it need is recorded here, definitionally that of the fibre
`E (f x)`. The linear readouts of a pulled-back trivialization at `b` are those of the original one
at `f b`.

* `Bundle.Pullback.instAddCommGroup`, `Bundle.Pullback.instIsTopologicalAddGroup`,
  `Bundle.Pullback.instContinuousSMul`: the fibres of `f *ᵖ E` are topological modules when those
  of `E` are.
* `Bundle.Trivialization.pullback_memTrivializationAtlas`: a pulled-back atlas trivialization
  belongs to the atlas of the pullback bundle.

## ii. Key results

* `Bundle.Trivialization.pullback_continuousLinearMapAt`, `Bundle.Trivialization.pullback_symmL`:
  the readout of `e.pullback f` at `b` and its inverse are those of `e` at `f b`.
* `Bundle.Pullback.continuousLinearMapAt_trivializationAt`,
  `Bundle.Pullback.symmL_trivializationAt`: the same for the preferred trivializations.

## iii. Table of contents

- A. Topological module structure on the fibres of a pullback bundle, and its frames

## iv. References

* `Mathlib.Topology.VectorBundle.Constructions`
-/

/-!
## A. Topological module structure on the fibres of a pullback bundle, and its frames
-/

public section

namespace Bundle

variable {B B' : Type*} (E : B → Type*) (f : B' → B)

instance Pullback.instAddCommGroup [∀ x : B, AddCommGroup (E x)] (x : B') :
    AddCommGroup ((f *ᵖ E) x) :=
  inferInstanceAs <| AddCommGroup (E (f x))

@[expose] instance Pullback.instIsTopologicalAddGroup [∀ x : B, TopologicalSpace (E x)]
    [∀ x : B, AddCommGroup (E x)] [∀ x : B, IsTopologicalAddGroup (E x)] (x : B') :
    IsTopologicalAddGroup ((f *ᵖ E) x) :=
  inferInstanceAs <| IsTopologicalAddGroup (E (f x))

@[expose] instance Pullback.instContinuousSMul {R : Type*} [Semiring R] [TopologicalSpace R]
    [∀ x : B, TopologicalSpace (E x)] [∀ x : B, AddCommMonoid (E x)] [∀ x : B, Module R (E x)]
    [∀ x : B, ContinuousSMul R (E x)] (x : B') :
    ContinuousSMul R ((f *ᵖ E) x) :=
  inferInstanceAs <| ContinuousSMul R (E (f x))

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, Nonempty (E x)] [FiberBundle F E] {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B]

variable {E}

/-- A pulled-back atlas trivialization belongs to the native pullback bundle's atlas. -/
instance Trivialization.pullback_memTrivializationAtlas
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e] (f : K) :
    MemTrivializationAtlas (e.pullback f) :=
  ⟨⟨e, inferInstance, rfl⟩⟩

/-- The linear readout of a pulled-back trivialization at `b` is the readout of the trivialization
at `f b`. -/
lemma Trivialization.pullback_continuousLinearMapAt (e : Trivialization F (π F E)) [e.IsLinear 𝕜]
    (f : K) (b : B') (v : ((f : B' → B) *ᵖ E) b) :
    (e.pullback f).continuousLinearMapAt 𝕜 b v = e.continuousLinearMapAt 𝕜 (f b) v :=
  rfl

/-- The inverse linear readout of a pulled-back trivialization at `b` is the inverse readout of the
trivialization at `f b`. -/
lemma Trivialization.pullback_symmL (e : Trivialization F (π F E)) [e.IsLinear 𝕜] (f : K)
    (b : B') (v : F) : (e.pullback f).symmL 𝕜 b v = e.symmL 𝕜 (f b) v := by
  by_cases hb : f b ∈ e.baseSet
  · exact ((e.pullback f).symmL_apply (R := 𝕜) hb v).trans <|
      ((congrArg ((e.pullback f).symm b) (congrArg Prod.snd (e.apply_mk_symm hb v))).symm.trans
        ((e.pullback f).symm_apply_apply_mk hb _)).trans (e.symmL_apply (R := 𝕜) hb v).symm
  · exact ((e.pullback f).symmL_apply_of_notMem (R := 𝕜) hb v).trans
      (e.symmL_apply_of_notMem (R := 𝕜) hb v).symm

variable [VectorBundle 𝕜 F E]

/-- The preferred trivialization of `f *ᵖ E` at `b₀` reads a fibre element over `b` as the
preferred trivialization of `E` at `f b₀` reads it over `f b`. -/
lemma Pullback.continuousLinearMapAt_trivializationAt (f : K) (b₀ b : B')
    (v : ((f : B' → B) *ᵖ E) b) :
    (trivializationAt F ((f : B' → B) *ᵖ E) b₀).continuousLinearMapAt 𝕜 b v =
      (trivializationAt F E (f b₀)).continuousLinearMapAt 𝕜 (f b) v :=
  Trivialization.pullback_continuousLinearMapAt (trivializationAt F E (f b₀)) f b v

/-- The inverse readout of the preferred trivialization of `f *ᵖ E` at `b₀` over `b` is that of
the preferred trivialization of `E` at `f b₀` over `f b`. -/
lemma Pullback.symmL_trivializationAt (f : K) (b₀ b : B') (v : F) :
    (trivializationAt F ((f : B' → B) *ᵖ E) b₀).symmL 𝕜 b v =
      (trivializationAt F E (f b₀)).symmL 𝕜 (f b) v :=
  Trivialization.pullback_symmL (trivializationAt F E (f b₀)) f b v

end

end Bundle
