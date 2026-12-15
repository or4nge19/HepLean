/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Independent linear forms are jointly onto

Finitely many linear forms `f i` are linearly independent exactly when the map `x ↦ (f i x)ᵢ` is
surjective, that is when some vector takes any prescribed values on them.

## i. Overview

This is the linear-map
reading of Mathlib's `span_flip_eq_top_iff_linearIndependent`. Separately, an injective map of
a `k`-dimensional space into the kernel of a nonzero form on a `(k + 1)`-dimensional space is onto
the kernel.

## ii. Key results

* `LinearMap.range_pi_eq_top_iff_linearIndependent`: finitely many linear forms are linearly
  independent iff `LinearMap.pi f` is surjective.
* `LinearIndependent.exists_forall_mem_apply_eq`: some vector takes prescribed values on finitely
  many of a family of linearly independent forms.
* `LinearMap.exists_apply_eq_of_injective`: an injective map of the right dimension into a
  hyperplane is onto it.

## iii. Table of contents

- A. Independent linear forms are jointly onto

## iv. References

* `Mathlib.LinearAlgebra.Dual.Lemmas`
-/

/-!
## A. Independent linear forms are jointly onto
-/

@[expose] public section

/-- Finitely many linear forms are linearly independent iff `x ↦ (f i x)_i` is surjective. -/
lemma LinearMap.range_pi_eq_top_iff_linearIndependent {ι K M : Type*} [Finite ι] [Field K]
    [AddCommGroup M] [Module K M] {f : ι → M →ₗ[K] K} :
    LinearMap.range (LinearMap.pi f) = ⊤ ↔ LinearIndependent K f := by
  have := Fintype.ofFinite ι
  rw [← Submodule.span_eq (LinearMap.range (LinearMap.pi f)), LinearMap.coe_range,
    ← (LinearMap.ltoFun K M K K).linearIndependent_iff
      (LinearMap.ker_eq_bot.2 DFunLike.coe_injective)]
  exact span_flip_eq_top_iff_linearIndependent (f := fun i ↦ ⇑(f i))

/-- An injective map into a hyperplane of the right dimension is onto it: for a nonzero form
`ℓ` on a space of dimension `k + 1`, an injective `L` from a space of dimension `k` with
`ℓ ∘ L = 0` reaches every vector of `ker ℓ`. -/
lemma LinearMap.exists_apply_eq_of_injective {K M M₁ : Type*} [Field K] [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] [AddCommGroup M₁] [Module K M₁] {k : ℕ}
    (hk : Module.finrank K M = k + 1) (hk₁ : Module.finrank K M₁ = k) {ℓ : M →ₗ[K] K}
    (hℓ : ℓ ≠ 0) {L : M₁ →ₗ[K] M} (hL : Function.Injective L) (hℓL : ∀ w, ℓ (L w) = 0) {v : M}
    (hv : ℓ v = 0) : ∃ w, L w = v := by
  have : Module.Finite K M₁ := Module.Finite.of_injective L hL
  have hle : LinearMap.range L ≤ LinearMap.ker ℓ := by
    rintro _ ⟨w, rfl⟩
    exact hℓL w
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hℓ
  obtain ⟨w, hw⟩ : v ∈ LinearMap.range L := Submodule.eq_of_le_of_finrank_eq hle
    ((LinearMap.finrank_range_of_inj hL).trans (by omega)) ▸ hv
  exact ⟨w, hw⟩

/-- Independent linear forms are jointly onto: for finitely many indices, some vector takes
any prescribed values on linearly independent forms. -/
lemma LinearIndependent.exists_forall_mem_apply_eq {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] {μ : ι → Module.Dual K V} (hμ : LinearIndependent K μ) (A : Finset ι)
    (c : ι → K) : ∃ y : V, ∀ i ∈ A, μ i y = c i := by
  have hA : LinearIndependent K fun i : A => (μ i : V → K) :=
    Fintype.linearIndependent_iff.mpr fun g hg i =>
      Fintype.linearIndependent_iff.mp (hμ.comp ((↑) : A → ι) Subtype.val_injective) g
        (LinearMap.ext fun y => by simpa using congrFun hg y) i
  have hL : LinearMap.range (LinearMap.pi fun i : A => μ i) = ⊤ := by
    rw [← Submodule.span_eq (LinearMap.range _), LinearMap.coe_range]
    exact span_flip_eq_top_iff_linearIndependent.mpr hA
  obtain ⟨y, hy⟩ := LinearMap.range_eq_top.mp hL fun i => c i
  exact ⟨y, fun i hi => congrFun hy ⟨i, hi⟩⟩
