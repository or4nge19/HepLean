/-
Copyright (c) 2026 Kirill Kondrashov. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kirill Kondrashov, Oliver Nash, Masa, Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Wedge pairing on exterior powers: basis values and graded commutativity

Ports, with their proofs, of `exteriorPower.wedgePairing_basis_exteriorPower` from Mathlib PR
#46148 (merged after this library's Mathlib pin) and `exteriorPower.wedgePairing_comm` from Mathlib
PR #46705 (open).

## i. Overview

Delete when upstream: both then live in
`Mathlib.LinearAlgebra.ExteriorPower.WedgePairing` under these names. The two transport lemmas
that are private there are public here (`exteriorPower.apply_eqRec_of_coe_eq`,
`exteriorPower.apply_eqRec_eq_apply_eqRec`), since this library has no private declarations.

## ii. Key results

* `exteriorPower.wedgePairing_basis_exteriorPower`: the wedge pairing of two basis multivectors.
* `exteriorPower.wedgePairing_comm`: graded commutativity of the wedge pairing.

## iii. Table of contents

- A. Wedge pairing on exterior powers

## iv. References

* `Mathlib.LinearAlgebra.ExteriorPower.WedgePairing`
-/

/-!
## A. Wedge pairing on exterior powers
-/

@[expose] public section

noncomputable section

open Function Module Set

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {k l : ℕ}
  (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hkl : k + l = finrank R M)

/-- A linear map transported along `k = l` agrees at elements with the same image in the exterior
algebra (Mathlib's private `apply_eqRec`). -/
lemma apply_eqRec_of_coe_eq {N : Type*} [AddCommGroup N] [Module R N]
    (h : k = l) (f : ⋀[R]^l M →ₗ[R] N)
    {x : ⋀[R]^k M} {y : ⋀[R]^l M} (hxy : (x : ExteriorAlgebra R M) = y) :
    (h ▸ f) x = f y := by
  subst h
  exact congrArg f (Subtype.ext hxy)

/-- Two transports of a linear map on `⋀^n` agree at elements with the same image in the exterior
algebra (Mathlib PR #46705's private `apply_eqRec_equiv`). -/
lemma apply_eqRec_eq_apply_eqRec {N : Type*} [AddCommGroup N] [Module R N] {a b n : ℕ}
    (ha : a = n) (hb : b = n) (f : ⋀[R]^n M →ₗ[R] N)
    {x : ⋀[R]^a M} {y : ⋀[R]^b M} (hxy : (x : ExteriorAlgebra R M) = y) :
    (ha ▸ f) x = (hb ▸ f) y := by
  subst ha hb
  exact congrArg f (Subtype.ext hxy)

/-- Graded commutativity of the wedge pairing in complementary degrees. -/
lemma wedgePairing_comm (hlk : l + k = finrank R M) (x : ⋀[R]^k M) (y : ⋀[R]^l M) :
    wedgePairing vol hlk y x = (-1 : R) ^ (k * l) * wedgePairing vol hkl x y := by
  have hmul : (y : ExteriorAlgebra R M) * x =
      ((-1 : ℤˣ) ^ (k * l)) • ((x : ExteriorAlgebra R M) * y) := by
    have hx : x.val ∈ ⋀[R]^k M := x.property
    have hy : y.val ∈ ⋀[R]^l M := y.property
    rw [← (Submodule.ext_iff.mp (ExteriorAlgebra.ιMulti_span_fixedDegree R _))] at hx hy
    refine Submodule.span_induction₂ (p := fun a b _ _ ↦
      b * a = ((-1 : ℤˣ) ^ (k * l)) • (a * b)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm R v u
    · simp
    · simp
    · intro x₁ x₂ y _ _ _ h₁ h₂
      rw [mul_add, add_mul, h₁, h₂, smul_add]
    · intro x y₁ y₂ _ _ _ h₁ h₂
      rw [add_mul, mul_add, h₁, h₂, smul_add]
    · intro r x y _ _ h
      rw [mul_smul_comm, smul_mul_assoc, h, smul_comm]
    · intro r x y _ _ h
      rw [smul_mul_assoc, mul_smul_comm, h, smul_comm]
  have hcoe : (wedge R M l k y x : ExteriorAlgebra R M) =
      ((((-1 : ℤˣ) ^ (k * l)) • wedge R M k l x y : ⋀[R]^(k + l) M) : ExteriorAlgebra R M) := by
    simp [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, hmul]
  simp only [wedgePairing, LinearMap.compr₂_apply]
  rw [apply_eqRec_eq_apply_eqRec hlk hkl (vol : ⋀[R]^(finrank R M) M →ₗ[R] R) hcoe,
    map_zsmul_unit]
  simp [Units.smul_def, zsmul_eq_mul]

section Basis

variable {ι : Type*} [LinearOrder ι] (b : Basis ι R M) [Fintype ι] [Nontrivial R]

/-- The wedge pairing of two basis multivectors: `±vol(b_ι)` on complementary index sets, else
`0`. -/
lemma wedgePairing_basis_exteriorPower (I : powersetCard ι k) (J : powersetCard ι l) :
    wedgePairing vol hkl (b.exteriorPower k I) (b.exteriorPower l J) =
      powersetCard.sign I • vol b.topVector • if Disjoint I.val J.val then 1 else 0 := by
  have hkl' : k + l = Fintype.card ι := by rw [hkl, finrank_eq_card_basis b]
  by_cases hdisjoint : Disjoint I.val J.val
  · have hIJ : (I : Finset ι) ∪ (J : Finset ι) = Finset.univ :=
      Finset.eq_univ_of_card _ <| by simp [hdisjoint, hkl']
    have : (wedge R M k l (b.exteriorPower k I) (b.exteriorPower l J) : ExteriorAlgebra R M) =
        (powersetCard.sign I • b.topVector : ⋀[R]^(finrank R M) M) := by
      rw [wedge_apply_of_disjoint b hkl' hdisjoint, hIJ, SetLike.val_smul_of_tower,
        b.coe_topVector]
    simp_rw [wedgePairing, LinearMap.compr₂_apply, apply_eqRec_of_coe_eq hkl _ this,
      map_zsmul_unit, LinearEquiv.coe_coe, hdisjoint, reduceIte, smul_eq_mul, mul_one]
  · rw [wedgePairing, LinearMap.compr₂_apply, wedge_apply_of_not_disjoint b hdisjoint, map_zero]
    simp [hdisjoint]

end Basis

end exteriorPower
