/-
Copyright (c) 2026 Kirill Kondrashov. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Nash, Kirill Kondrashov, Masa, Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.BilinForm
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Bilinear forms on exterior powers: duality of bases, the transpose and the discriminant

Ports of the bilinear-form half of Mathlib PR #46148 (merged after this
library's Mathlib pin: `exteriorPower_apply_basis_exteriorPower`, `discr` and its lemmas) and of
Mathlib PR #46705 (open: `bijective_flip`, `flip_exteriorPower`).

## i. Overview

Delete when upstream: they then
live in `Mathlib.LinearAlgebra.ExteriorPower.BilinForm` under these names. The proofs are the PRs',
except `exteriorPower_apply_basis_exteriorPower`, which unfolds `LinearMap.BilinForm.exteriorPower`
there; its body is not exposed at this pin, so the proof here checks the two functionals on
`ιMulti` instead.

* `LinearMap.BilinForm.discr`: the discriminant `B_top(vol⁻¹ 1, vol⁻¹ 1)` of a bilinear form with
  respect to a volume form.

## ii. Key results

* `LinearMap.BilinForm.exteriorPower_apply_basis_exteriorPower`: bases in duality for `B` induce
  bases in duality for `B.exteriorPower n`.
* `LinearMap.BilinForm.discr_mul_vol_mul_vol`, `discr_mul_vol_topVector_mul_vol_topVector`: the
  discriminant on the top exterior power.
* `LinearMap.BilinForm.bijective_flip`, `flip_exteriorPower`: the transpose.

## iii. Table of contents

- A. Bilinear forms on exterior powers

## iv. References

* `Mathlib.LinearAlgebra.ExteriorPower.BilinForm`
* `Mathlib.LinearAlgebra.ExteriorPower.WedgePairing`
-/

/-!
## A. Bilinear forms on exterior powers
-/

@[expose] public section

noncomputable section

namespace LinearMap.BilinForm

open Function exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (B : LinearMap.BilinForm R M) (n : ℕ)

/-- The transpose `B.flip` of a bijective bilinear form on a finite free module is bijective. -/
lemma bijective_flip [Module.Free R M] [Module.Finite R M] (hB : Bijective B) :
    Bijective B.flip := by
  by_cases hR : Nontrivial R
  swap
  · rw [not_nontrivial_iff_subsingleton] at hR
    have := Module.subsingleton R M
    have := Module.subsingleton R (Module.Dual R M)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  let b := Module.Free.chooseBasis R M
  let c := b.dualBasis.map (LinearEquiv.ofBijective B hB).symm
  have hc : ∀ i, B (c i) = b.dualBasis i := fun i ↦ by simp [c]
  let e : M ≃ₗ[R] Module.Dual R M := b.equiv c.dualBasis (Equiv.refl _)
  have h : B.flip = e.toLinearMap := by
    refine b.ext fun i ↦ c.ext fun j ↦ ?_
    simp only [LinearMap.flip_apply, hc, Module.Basis.dualBasis_apply_self,
      LinearEquiv.coe_toLinearMap]
    dsimp only [e]
    rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.dualBasis_apply_self]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [h]
  exact e.bijective

/-- The induced form of the transpose is the transpose of the induced form. -/
@[simp]
lemma flip_exteriorPower (x y : ⋀[R]^n M) :
    LinearMap.BilinForm.exteriorPower B.flip n x y = B.exteriorPower n y x := by
  suffices LinearMap.BilinForm.exteriorPower B.flip n = (B.exteriorPower n).flip from
    LinearMap.congr_fun₂ this x y
  rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (ιMulti_span R n M)]
  rintro ⟨_, ⟨v, rfl⟩⟩
  rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (ιMulti_span R n M)]
  rintro ⟨_, ⟨w, rfl⟩⟩
  simp only [LinearMap.flip_apply, bilinForm_ιMulti_ιMulti]
  rw [← Matrix.det_transpose]
  rfl

/-- Bases in duality for `B` induce bases in duality for `B.exteriorPower n`. -/
lemma exteriorPower_apply_basis_exteriorPower {ι : Type*} [LinearOrder ι] [Finite ι]
    (b c : Module.Basis ι R M) (hc : ∀ i, B (c i) = b.dualBasis i) (s : Set.powersetCard ι n) :
    B.exteriorPower n (c.exteriorPower n s) = (b.exteriorPower n).dualBasis s := by
  rw [← pairingDual_apply_dualBasis_exteriorPower n b s, basis_apply, basis_apply]
  refine (Submodule.linearMap_eq_iff_of_span_eq_top _ _ (ιMulti_span R n M)).2 ?_
  rintro ⟨_, ⟨w, rfl⟩⟩
  simp [ιMulti_family, Function.comp_def, hc]

section Discriminant

open Module

variable (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)

/-- The discriminant of a bilinear form with respect to a volume form. -/
def discr : R := B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1)

lemma discr_def :
    B.discr vol = B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1) := by
  rfl

/-- On the top exterior power, the pairing is the discriminant times the product of the volumes. -/
@[simp]
lemma discr_mul_vol_mul_vol (x y : ⋀[R]^(finrank R M) M) :
    B.discr vol * (vol x * vol y) = B.exteriorPower (finrank R M) x y := by
  calc
    _ = B.exteriorPower _ (vol x • vol.symm 1) (vol y • vol.symm 1) := by
      rw [discr_def, LinearMap.map_smul₂, map_smul]
      ring
    _ = _ := by simp [← map_smul]

/-- For bases in duality under `B`, the product of their volumes is inverse to the discriminant. -/
lemma discr_mul_vol_topVector_mul_vol_topVector [Nontrivial R]
    {ι : Type*} [LinearOrder ι] [Fintype ι]
    (b c : Basis ι R M) (hc : ∀ i, B (c i) = b.dualBasis i) :
    B.discr vol * (vol b.topVector * vol c.topVector) = 1 := by
  have hι : (Finset.univ : Finset ι).card = finrank R M := by simp [finrank_eq_card_basis b]
  rw [mul_comm (vol _), B.discr_mul_vol_mul_vol, ← c.topVector_eq_exteriorPower ⟨_, hι⟩,
    ← b.topVector_eq_exteriorPower ⟨_, hι⟩, B.exteriorPower_apply_basis_exteriorPower _ b c hc,
    Basis.dualBasis_apply_self, ite_eq_left rfl]

end Discriminant

end LinearMap.BilinForm
