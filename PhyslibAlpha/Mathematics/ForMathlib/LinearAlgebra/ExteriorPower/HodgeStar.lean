/-
Copyright (c) 2026 Kirill Kondrashov. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kirill Kondrashov, Oliver Nash, Masa, Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.ExteriorPower.BilinForm
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# The Hodge star on exterior powers: isometry and involution

Ports, with their proofs, of the Hodge-star half of Mathlib PR #46148 (merged after this
library's Mathlib pin: the isometry `discr_mul_exteriorPower_hodgeStar_hodgeStar`) and of Mathlib
PR #46705 (open: the involution `discr_smul_hodgeStar_hodgeStar` and its general and
unit-discriminant forms). Delete when upstream: they then live in
`Mathlib.LinearAlgebra.ExteriorPower.HodgeStar` under these names; `hodgeStar_congr`, private
there, is public here, and so is `exteriorPower_hodgeStar_eq_wedgePairing`, which this pin of
Mathlib declares outside its public section.

## i. Overview

Mathlib's `exteriorPower.hodgeStar` takes any bijective bilinear form `B`, symmetric or not and of
any signature, so the continuous Hodge star of differential forms
(`ContinuousAlternatingMap.hodgeStar`) is built on it rather than beside it.

## ii. Key results

* `exteriorPower.hodgeStar_basis_exteriorPower`: `★ ∧_{i ∈ I} bᵢ = ± vol(b) ∧_{j ∈ Iᶜ} cⱼ` for
  bases `b`, `c` in duality.
* `exteriorPower.discr_mul_exteriorPower_hodgeStar_hodgeStar`: the Hodge star preserves the
  induced form up to the discriminant.
* `exteriorPower.discr_smul_hodgeStar_flip_hodgeStar`, `discr_smul_hodgeStar_hodgeStar`:
  `discr • ★★ = (-1)^(k l)`.

## iii. Table of contents

- A. The Hodge star on exterior powers

## iv. References

* `Mathlib.LinearAlgebra.ExteriorPower.HodgeStar`
-/

/-!
## A. The Hodge star on exterior powers
-/

@[expose] public section

noncomputable section

namespace exteriorPower

open Function Module Set

variable {R M : Type*}
  [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]
  (B : LinearMap.BilinForm R M) (hB : Bijective B)
  (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
  {k l : ℕ} (hkl : k + l = finrank R M)

/-- The defining property of the Hodge star: `B(★x, y) = vol(x ∧ y)`. Mathlib states it at this
pin outside its public section; this is the public copy. -/
lemma exteriorPower_hodgeStar_eq_wedgePairing (x : ⋀[R]^k M) :
    B.exteriorPower l (hodgeStar B hB vol hkl x) = wedgePairing vol hkl x := by
  simp

/-- If `bᵢ` and `cᵢ` are two bases for `M`, in duality wrt `B`, and `I` is a subset of the type
indexing the bases, then `★ ∧_{i ∈ I} bᵢ = ± D ∧_{j ∈ Iᶜ} cⱼ`, where `★` is the Hodge star and `D`
is the volume of the basis `b`. -/
lemma hodgeStar_basis_exteriorPower [Nontrivial R] {ι : Type*} [LinearOrder ι] [Fintype ι]
    (b c : Basis ι R M) (hc : ∀ i, B (c i) = b.dualBasis i)
    (I : powersetCard ι k) (J : powersetCard ι l) (hIJ : (J : Finset ι)ᶜ = I) :
    hodgeStar B hB vol hkl (b.exteriorPower k I) =
      powersetCard.sign I • vol b.topVector • c.exteriorPower l J := by
  apply (B.bijective_exteriorPower l hB).injective
  refine (b.exteriorPower l).ext fun J' ↦ ?_
  have : Disjoint I.val J'.val ↔ J' = J := by
    rw [← hIJ, disjoint_compl_left_iff, powersetCard.eq_iff_subset]
  rw [exteriorPower_hodgeStar_eq_wedgePairing, wedgePairing_basis_exteriorPower]
  simp [-coe_basis, B.exteriorPower_apply_basis_exteriorPower l b c hc, Finsupp.single_apply, this,
    eq_comm]

/-- Up to multiplication by the discriminant, the Hodge star preserves the bilinear form. -/
@[simp↓]
lemma discr_mul_exteriorPower_hodgeStar_hodgeStar (x y : ⋀[R]^k M) :
    letI star := hodgeStar B hB vol hkl
    B.discr vol * B.exteriorPower l (star x) (star y) = B.exteriorPower k x y := by
  nontriviality R
  rw [exteriorPower_hodgeStar_eq_wedgePairing]
  suffices B.discr vol • (wedgePairing vol hkl).compl₂ (hodgeStar B hB vol hkl).toLinearMap =
      B.exteriorPower k from LinearMap.congr_fun₂ this x y
  let b := finBasis R M
  let c := b.dualBasis.map (LinearEquiv.ofBijective B hB).symm
  have hc i : B (c i) = b.dualBasis i := by simp [c]
  have hkl' : l + k = Fintype.card (Fin (finrank R M)) := by simp [hkl, add_comm]
  refine LinearMap.ext_basis (c.exteriorPower k) (b.exteriorPower k) fun I J ↦ ?_
  have : Disjoint I.val J.valᶜ ↔ J = I := by
    rw [disjoint_compl_right_iff, ← powersetCard.eq_iff_subset, eq_comm]
  simp only [LinearMap.smul_apply, LinearMap.compl₂_apply, LinearEquiv.coe_toLinearMap]
  rw [hodgeStar_basis_exteriorPower B hB vol hkl b c hc J (powersetCard.compl hkl' J) (by simp),
    map_zsmul_unit, map_smul, wedgePairing_basis_exteriorPower]
  simp only [B.exteriorPower_apply_basis_exteriorPower k b c hc, Basis.dualBasis_apply_self,
    powersetCard.coe_compl, this]
  split_ifs with hIJ
  · subst hIJ
    simp [← mul_smul_comm, smul_smul, B.discr_mul_vol_topVector_mul_vol_topVector vol b c hc]
  · simp

/-- The Hodge star depends on the bilinear form only through its value. -/
lemma hodgeStar_congr {B₁ B₂ : LinearMap.BilinForm R M} (h : B₁ = B₂)
    (hB₁ : Bijective B₁) (hB₂ : Bijective B₂) (y : ⋀[R]^k M) :
    hodgeStar B₁ hB₁ vol hkl y = hodgeStar B₂ hB₂ vol hkl y := by
  subst h
  rfl

/-- General double Hodge star involution without assuming `B.IsSymm` (using `B.flip` for the
outer Hodge star). -/
lemma discr_smul_hodgeStar_flip_hodgeStar (hlk : l + k = finrank R M) (x : ⋀[R]^k M) :
    B.discr vol • hodgeStar B.flip (B.bijective_flip hB) vol hlk (hodgeStar B hB vol hkl x) =
      (-1 : R) ^ (k * l) • x := by
  apply (LinearMap.BilinForm.bijective_exteriorPower B.flip k (B.bijective_flip hB)).injective
  refine LinearMap.ext fun z ↦ ?_
  calc
    LinearMap.BilinForm.exteriorPower B.flip k
        (B.discr vol •
          hodgeStar B.flip (B.bijective_flip hB) vol hlk (hodgeStar B hB vol hkl x)) z
        = B.discr vol *
            LinearMap.BilinForm.exteriorPower B.flip k
              (hodgeStar B.flip (B.bijective_flip hB) vol hlk (hodgeStar B hB vol hkl x)) z := by
          simp
    _ = B.discr vol * wedgePairing vol hlk (hodgeStar B hB vol hkl x) z := by
          rw [exteriorPower_hodgeStar_eq_wedgePairing]
    _ = (-1 : R) ^ (k * l) *
          (B.discr vol * wedgePairing vol hkl z (hodgeStar B hB vol hkl x)) := by
          rw [wedgePairing_comm vol hkl hlk z (hodgeStar B hB vol hkl x)]
          ring
    _ = (-1 : R) ^ (k * l) *
          (B.discr vol *
            B.exteriorPower l (hodgeStar B hB vol hkl z) (hodgeStar B hB vol hkl x)) := by
          rw [exteriorPower_hodgeStar_eq_wedgePairing]
    _ = (-1 : R) ^ (k * l) * B.exteriorPower k z x := by
          rw [discr_mul_exteriorPower_hodgeStar_hodgeStar]
    _ = (-1 : R) ^ (k * l) * LinearMap.BilinForm.exteriorPower B.flip k x z := by
          rw [B.flip_exteriorPower]
    _ = LinearMap.BilinForm.exteriorPower B.flip k ((-1 : R) ^ (k * l) • x) z := by
          simp

/-- Symmetric double Hodge star involution identity. -/
lemma discr_smul_hodgeStar_hodgeStar (hB_symm : B.IsSymm) (hlk : l + k = finrank R M)
    (x : ⋀[R]^k M) :
    B.discr vol • hodgeStar B hB vol hlk (hodgeStar B hB vol hkl x) = (-1 : R) ^ (k * l) • x := by
  have hflip : B.flip = B := LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ hB_symm.eq v u
  rw [← hodgeStar_congr vol hlk hflip (B.bijective_flip hB) hB]
  exact discr_smul_hodgeStar_flip_hodgeStar B hB vol hkl hlk x

section UnitDiscriminant

/-- In the unit-discriminant case `B.discr vol = 1`, `hodgeStar` preserves the exterior-power
bilinear form. -/
lemma exteriorPower_hodgeStar_hodgeStar_of_discr_eq_one (hΔ : B.discr vol = 1)
    (x y : ⋀[R]^k M) :
    B.exteriorPower l (hodgeStar B hB vol hkl x) (hodgeStar B hB vol hkl y) =
      B.exteriorPower k x y := by
  have h := discr_mul_exteriorPower_hodgeStar_hodgeStar B hB vol hkl x y
  rwa [hΔ, one_mul] at h

/-- General involution in the unit-discriminant case `B.discr vol = 1`. -/
lemma hodgeStar_flip_hodgeStar_of_discr_eq_one (hΔ : B.discr vol = 1)
    (hlk : l + k = finrank R M) (x : ⋀[R]^k M) :
    hodgeStar B.flip (B.bijective_flip hB) vol hlk (hodgeStar B hB vol hkl x) =
      (-1 : R) ^ (k * l) • x := by
  have h := discr_smul_hodgeStar_flip_hodgeStar B hB vol hkl hlk x
  rwa [hΔ, one_smul] at h

/-- Symmetric involution in the unit-discriminant case `B.discr vol = 1`. -/
lemma hodgeStar_hodgeStar_of_discr_eq_one (hΔ : B.discr vol = 1) (hB_symm : B.IsSymm)
    (hlk : l + k = finrank R M) (x : ⋀[R]^k M) :
    hodgeStar B hB vol hlk (hodgeStar B hB vol hkl x) = (-1 : R) ^ (k * l) • x := by
  have h := discr_smul_hodgeStar_hodgeStar B hB vol hkl hB_symm hlk x
  rwa [hΔ, one_smul] at h

/-- Explicit formula for the inverse of `hodgeStar` when `B.IsSymm` and `B.discr vol = 1`. -/
lemma hodgeStar_symm_eq_of_discr_eq_one (hΔ : B.discr vol = 1) (hB_symm : B.IsSymm)
    (hlk : l + k = finrank R M) (x : ⋀[R]^l M) :
    (hodgeStar B hB vol hkl).symm x = (-1 : R) ^ (k * l) • hodgeStar B hB vol hlk x := by
  apply (hodgeStar B hB vol hkl).injective
  rw [(hodgeStar B hB vol hkl).apply_symm_apply, map_smul,
    hodgeStar_hodgeStar_of_discr_eq_one B hB vol hlk hΔ hB_symm hkl x, smul_smul]
  have hsq : (-1 : R) ^ (k * l) * (-1 : R) ^ (l * k) = 1 := by
    rw [Nat.mul_comm l k, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hsq, one_smul]

end UnitDiscriminant

end exteriorPower
