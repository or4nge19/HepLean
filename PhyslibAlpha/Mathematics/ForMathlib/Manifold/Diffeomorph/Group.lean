/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The group of diffeomorphisms

The `C^n` diffeomorphisms of a manifold form a group under composition, with
`Φ * Ψ = Ψ.trans Φ`, so that `⇑(Φ * Ψ) = Φ ∘ Ψ`, as for `Homeomorph` and `IsometryEquiv`.

## i. Overview

A
diffeomorphism of class `n` is one of every class `m ≤ n` (`Diffeomorph.ofLE`), and forgetting
regularity is an injective group homomorphism (`Diffeomorph.ofLEHom`).

* `Diffeomorph.instGroup`: the group of `C^n` diffeomorphisms of `M`.
* `Diffeomorph.ofLE`: a `C^n` diffeomorphism as a `C^m` diffeomorphism, for `m ≤ n`.
* `Diffeomorph.ofLEHom`: the injective homomorphism `(M ≃ₘ^n⟮I, I⟯ M) →* (M ≃ₘ^m⟮I, I⟯ M)`.
* `Diffeomorph.toHomeomorphHom`: the injective homomorphism to the homeomorphism group.

**Implementation notes**

The multiplication is `Φ * Ψ = Ψ.trans Φ`, the convention of `Homeomorph`, `IsometryEquiv` and
`Equiv.Perm`; the simp normal form of `Φ⁻¹` is `Φ.symm`.

## ii. Key results

* `ofLE`
* `toHomeomorphHom`
* `toHomeomorphHom_injective`
* `smul_def`

## iii. Table of contents

- A. Forgetting regularity
- B. The group of diffeomorphisms

## iv. References

* `Mathlib.Geometry.Manifold.Diffeomorph`
-/

@[expose] public section

open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {m n : ℕ∞ω}

/-!
## A. Forgetting regularity
-/

/-- A `C^n` diffeomorphism as a `C^m` diffeomorphism, for `m ≤ n`. -/
def ofLE (Φ : M ≃ₘ^n⟮I, J⟯ N) (hmn : m ≤ n) : M ≃ₘ^m⟮I, J⟯ N where
  toEquiv := Φ.toEquiv
  contMDiff_toFun := Φ.contMDiff.of_le hmn
  contMDiff_invFun := Φ.symm.contMDiff.of_le hmn

@[simp]
lemma coe_ofLE (Φ : M ≃ₘ^n⟮I, J⟯ N) (hmn : m ≤ n) : ⇑(Φ.ofLE hmn) = Φ :=
  rfl

@[simp]
lemma ofLE_toEquiv (Φ : M ≃ₘ^n⟮I, J⟯ N) (hmn : m ≤ n) : (Φ.ofLE hmn).toEquiv = Φ.toEquiv :=
  rfl

@[simp]
lemma ofLE_symm (Φ : M ≃ₘ^n⟮I, J⟯ N) (hmn : m ≤ n) : (Φ.ofLE hmn).symm = Φ.symm.ofLE hmn :=
  rfl

@[simp]
lemma ofLE_refl (hmn : m ≤ n) : (Diffeomorph.refl I M n).ofLE hmn = Diffeomorph.refl I M m :=
  rfl

@[simp]
lemma ofLE_rfl (Φ : M ≃ₘ^n⟮I, J⟯ N) : Φ.ofLE le_rfl = Φ :=
  rfl

lemma ofLE_injective (hmn : m ≤ n) :
    Function.Injective fun Φ : M ≃ₘ^n⟮I, J⟯ N ↦ Φ.ofLE hmn :=
  fun _ _ h ↦ coeFn_injective congr(⇑$h)

@[simp]
lemma symm_symm (Φ : M ≃ₘ^n⟮I, J⟯ N) : Φ.symm.symm = Φ :=
  rfl

/-!
## B. The group of diffeomorphisms
-/

/-- The `C^n` diffeomorphisms of `M` form a group under composition, `Φ * Ψ = Ψ.trans Φ`. -/
instance instGroup : Group (M ≃ₘ^n⟮I, I⟯ M) where
  mul Φ Ψ := Ψ.trans Φ
  mul_assoc _ _ _ := rfl
  one := Diffeomorph.refl I M n
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv := Diffeomorph.symm
  inv_mul_cancel := self_trans_symm

lemma mul_def (Φ Ψ : M ≃ₘ^n⟮I, I⟯ M) : Φ * Ψ = Ψ.trans Φ :=
  rfl

lemma one_def : (1 : M ≃ₘ^n⟮I, I⟯ M) = Diffeomorph.refl I M n :=
  rfl

@[simp]
lemma inv_def (Φ : M ≃ₘ^n⟮I, I⟯ M) : Φ⁻¹ = Φ.symm :=
  rfl

@[simp]
lemma coe_one : ⇑(1 : M ≃ₘ^n⟮I, I⟯ M) = id :=
  rfl

@[simp]
lemma coe_mul (Φ Ψ : M ≃ₘ^n⟮I, I⟯ M) : ⇑(Φ * Ψ) = Φ ∘ Ψ :=
  rfl

lemma one_apply (x : M) : (1 : M ≃ₘ^n⟮I, I⟯ M) x = x :=
  rfl

lemma mul_apply (Φ Ψ : M ≃ₘ^n⟮I, I⟯ M) (x : M) : (Φ * Ψ) x = Φ (Ψ x) :=
  rfl

lemma coe_pow (Φ : M ≃ₘ^n⟮I, I⟯ M) (k : ℕ) : ⇑(Φ ^ k) = (⇑Φ)^[k] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, coe_mul, ih, Function.iterate_succ]

/-- Forgetting regularity, `C^n` diffeomorphisms as `C^m` diffeomorphisms for `m ≤ n`, as a
group homomorphism. -/
@[simps]
def ofLEHom (hmn : m ≤ n) : (M ≃ₘ^n⟮I, I⟯ M) →* (M ≃ₘ^m⟮I, I⟯ M) where
  toFun Φ := Φ.ofLE hmn
  map_one' := rfl
  map_mul' _ _ := rfl

lemma ofLEHom_injective (hmn : m ≤ n) :
    Function.Injective (ofLEHom (I := I) (M := M) hmn) :=
  ofLE_injective hmn

/-- Diffeomorphisms as homeomorphisms, as an injective group homomorphism. -/
@[simps]
def toHomeomorphHom : (M ≃ₘ^n⟮I, I⟯ M) →* (M ≃ₜ M) where
  toFun := toHomeomorph
  map_one' := rfl
  map_mul' _ _ := rfl

lemma toHomeomorphHom_injective :
    Function.Injective (toHomeomorphHom : (M ≃ₘ^n⟮I, I⟯ M) →* (M ≃ₜ M)) :=
  fun _ _ h ↦ coeFn_injective congr(⇑$h)

/-- The group of diffeomorphisms acts on the manifold by evaluation. -/
instance applyMulAction : MulAction (M ≃ₘ^n⟮I, I⟯ M) M where
  smul Φ x := Φ x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp]
lemma smul_def (Φ : M ≃ₘ^n⟮I, I⟯ M) (x : M) : Φ • x = Φ x :=
  rfl

/-- The action of the diffeomorphism group is faithful. -/
instance apply_faithfulSMul : FaithfulSMul (M ≃ₘ^n⟮I, I⟯ M) M :=
  ⟨fun h ↦ ext h⟩

end Diffeomorph
