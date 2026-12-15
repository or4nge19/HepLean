/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Invertibility of a lower-triangular continuous linear map

A continuous linear map `D : E × F →L[R] E × F'` whose base block is the identity,
`(D p).1 = p.1`, and whose vertical block `v ↦ (D (0, v)).2` is a continuous linear equivalence
`e` is invertible (`ContinuousLinearMap.isInvertible_of_fst_eq_fst`), and conversely `D` is
invertible exactly when its vertical block `snd ∘ D ∘ inr` is
(`ContinuousLinearMap.isInvertible_iff_of_fst_eq_fst`): its inverse is `snd ∘ D⁻¹ ∘ inr`.

## i. Overview

It is
`ContinuousLinearEquiv.skewProd (ContinuousLinearEquiv.refl R E) e C` with `C = snd ∘ D ∘ inl` the
cross block, and `skewProd` already carries the inverse. This is the derivative-level content of
the inverse function theorem for a bundle map over the identity of the base.

**Implementation notes**

Only `IsTopologicalAddGroup F'` enters, through `skewProd`: no norm, no completeness, and no
hypothesis on `E` or `F` beyond a module structure and a topology.

## ii. Key results

* `isInvertible_of_fst_eq_fst`
* `isInvertible_iff_of_fst_eq_fst`

## iii. Table of contents

- A. Invertibility of a lower-triangular continuous linear map

## iv. References

* `Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible`
* `Mathlib.Topology.Algebra.Module.Equiv.Basic`
-/

/-!
## A. Invertibility of a lower-triangular continuous linear map
-/

@[expose] public section

namespace ContinuousLinearMap

variable {R : Type*} [Semiring R] {E F F' : Type*}
  [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]
  [AddCommGroup F'] [Module R F'] [TopologicalSpace F'] [IsTopologicalAddGroup F']

/-- The triangular invertibility criterion: a continuous linear map on a product whose first
component is the first projection and whose vertical block is a continuous linear equivalence is
invertible; the inverse is `ContinuousLinearEquiv.skewProd` of the identity, the vertical block
and the cross block. -/
lemma isInvertible_of_fst_eq_fst {D : (E × F) →L[R] E × F'} (e : F ≃L[R] F')
    (h1 : ∀ p : E × F, (D p).1 = p.1) (h2 : ∀ v : F, (D (0, v)).2 = e v) : D.IsInvertible := by
  refine ⟨(ContinuousLinearEquiv.refl R E).skewProd e ((snd R E F').comp (D.comp (inl R E F))), ?_⟩
  refine ContinuousLinearMap.ext fun p ↦ ?_
  have hsplit : D p = D (p.1, 0) + D (0, p.2) := by
    rw [← map_add]
    congr 1
    ext <;> simp
  refine Prod.ext ?_ ?_
  · rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.skewProd_apply]
    exact (h1 p).symm
  · rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.skewProd_apply, hsplit, Prod.snd_add,
      h2]
    exact add_comm _ _

/-- **The triangular invertibility criterion, both ways**: a continuous linear map on a product
whose first component is the first projection is invertible exactly when its vertical block
`snd ∘ D ∘ inr` is; conversely the inverse of the vertical block is `snd ∘ D⁻¹ ∘ inr`. -/
lemma isInvertible_iff_of_fst_eq_fst {D : (E × F) →L[R] E × F'}
    (h1 : ∀ p : E × F, (D p).1 = p.1) :
    D.IsInvertible ↔ ((snd R E F').comp (D.comp (inr R E F))).IsInvertible := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ isInvertible_of_fst_eq_fst a h1 fun v ↦
    (congrArg (fun L : F →L[R] F' ↦ L v) ha).symm⟩
  have hD (p : E × F) : e p = D p := by rw [← ContinuousLinearEquiv.coe_coe, he]
  have hv (x : E × F) (hx : x.1 = 0) : D x = (0, (D (0, x.2)).2) := by
    have hx' : x = (0, x.2) := Prod.ext hx rfl
    rw [hx']
    exact Prod.ext (h1 _) rfl
  refine ⟨ContinuousLinearEquiv.equivOfInverse ((snd R E F').comp (D.comp (inr R E F)))
    ((snd R E F).comp ((e.symm : E × F' →L[R] E × F).comp (inr R E F'))) (fun v ↦ ?_)
    (fun c ↦ ?_), rfl⟩
  · have h : e.symm (0, (D (0, v)).2) = (0, v) :=
      e.symm_apply_eq.2 ((hD _).trans ((hv (0, v) rfl).trans rfl)).symm
    simp [h]
  · have hx := e.apply_symm_apply (0, c)
    rw [hD] at hx
    have h0 : (e.symm (0, c)).1 = 0 := (h1 _).symm.trans (congrArg Prod.fst hx)
    have h2 := congrArg Prod.snd ((hv _ h0).symm.trans hx)
    exact h2

end ContinuousLinearMap
