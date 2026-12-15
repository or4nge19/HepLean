/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Expansion of an alternating map in the exterior-power basis

`AlternatingMap.apply_eq_sum_det_smul`: an alternating map of `n` arguments is determined by its
values on increasing basis tuples, with the minors of the coordinate matrix as coefficients.

## i. Overview

It
is the general-degree companion of `AlternatingMap.eq_smul_basis_det`. It lives here, not under
`LinearAlgebra/Alternating/`, because its proof is the coordinate expansion of `ιMulti v` in
`Module.Basis.exteriorPower`, which `LinearAlgebra/Alternating/` cannot import.

`AlternatingMap.sum_apply_comp_apply_comp`: a bilinear pairing of two alternating maps summed over
all index tuples is `n!` times the sum over increasing tuples, the normalization relating the full
contraction of forms to the pairing of `⋀ⁿ`.

## ii. Key results

* `AlternatingMap.apply_eq_sum_det_smul`
* `AlternatingMap.sum_det_smul_apply_comp`
* `AlternatingMap.sum_apply_comp_apply_comp`

## iii. Table of contents

- A. Expansion of an alternating map in the exterior-power basis

## iv. References

* `Mathlib.LinearAlgebra.ExteriorPower.Basis`
-/

/-!
## A. Expansion of an alternating map in the exterior-power basis
-/

@[expose] public section

variable {R M N I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [LinearOrder I] [Fintype I] {n : ℕ}

open exteriorPower Set.powersetCard in
/-- An alternating map is determined by its values on increasing basis tuples, with the
determinants of the coordinate minors as coefficients: these are the coordinates of `ιMulti v` in
the basis `b.exteriorPower n`. -/
lemma AlternatingMap.apply_eq_sum_det_smul (b : Module.Basis I R M)
    (f : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) :
    f v = ∑ s : Set.powersetCard I n,
      (Matrix.of fun i j ↦ b.coord (ofFinEmbEquiv.symm s j) (v i)).det •
        f (b ∘ ofFinEmbEquiv.symm s) := by
  rw [← alternatingMapLinearEquiv_apply_ιMulti f v,
    ← (b.exteriorPower n).sum_repr (ιMulti R n v), map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, basis_repr_apply, ιMultiDual_apply_ιMulti, basis_apply, ιMulti_family,
    alternatingMapLinearEquiv_apply_ιMulti]

/-- Against the minors `det [J i = t j]`, the sum of an alternating map over all index tuples `J`
is `n!` times its value at `t`. -/
lemma AlternatingMap.sum_det_smul_apply_comp (f : M [⋀^Fin n]→ₗ[R] N) (v : I → M)
    (t : Fin n → I) :
    ∑ J : Fin n → I, (Matrix.of fun i j ↦ if J i = t j then (1 : R) else 0).det • f (v ∘ J) =
      n.factorial • f (v ∘ t) := by
  have hσ (σ : Equiv.Perm (Fin n)) : ∑ J : Fin n → I,
      (Equiv.Perm.sign σ • ∏ i, if J (σ i) = t i then (1 : R) else 0) • f (v ∘ J) =
        f (v ∘ t) := by
    have hJ (J : Fin n → I) : (∏ i, if J (σ i) = t i then (1 : R) else 0) =
        if J = t ∘ σ.symm then 1 else 0 := by
      split_ifs with h
      · simp [h]
      · obtain ⟨i, hi⟩ : ∃ i, J (σ i) ≠ t i := by
          by_contra! h'
          exact h (funext fun i ↦ by simpa using h' (σ.symm i))
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp only [hJ, smul_ite, smul_zero, ite_smul, zero_smul, Fintype.sum_ite_eq']
    rw [← Function.comp_assoc, f.map_perm, Equiv.Perm.sign_symm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [Matrix.det_apply, Matrix.of_apply, Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun σ _ ↦ hσ σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

open Set.powersetCard in
/-- A pairing of alternating maps summed over all index tuples is `n!` times the sum over
increasing tuples: `∑_J Φ(f(v ∘ J), g(b ∘ J)) = n! ∑_s Φ(f(v_s), g(b_s))`. -/
lemma AlternatingMap.sum_apply_comp_apply_comp {N' P : Type*} [AddCommGroup N'] [Module R N']
    [AddCommGroup P] [Module R P] (b : Module.Basis I R M) (Φ : N →ₗ[R] N' →ₗ[R] P)
    (f : M [⋀^Fin n]→ₗ[R] N) (g : M [⋀^Fin n]→ₗ[R] N') (v : I → M) :
    ∑ J : Fin n → I, Φ (f (v ∘ J)) (g (b ∘ J)) = n.factorial • ∑ s : Set.powersetCard I n,
      Φ (f (v ∘ ofFinEmbEquiv.symm s)) (g (b ∘ ofFinEmbEquiv.symm s)) := by
  have hc (J : Fin n → I) (s : Set.powersetCard I n) :
      (Matrix.of fun i j ↦ b.coord (ofFinEmbEquiv.symm s j) ((b ∘ J) i)) =
        Matrix.of fun i j ↦ if J i = ofFinEmbEquiv.symm s j then (1 : R) else 0 := by
    ext i j
    simp [Finsupp.single_apply]
  calc ∑ J : Fin n → I, Φ (f (v ∘ J)) (g (b ∘ J))
      = ∑ J : Fin n → I, ∑ s : Set.powersetCard I n,
          Φ ((Matrix.of fun i j ↦ if J i = ofFinEmbEquiv.symm s j then (1 : R) else 0).det •
            f (v ∘ J)) (g (b ∘ ofFinEmbEquiv.symm s)) := by
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [g.apply_eq_sum_det_smul b, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hc, map_smul, map_smul, LinearMap.smul_apply]
    _ = ∑ s : Set.powersetCard I n,
          Φ (n.factorial • f (v ∘ ofFinEmbEquiv.symm s)) (g (b ∘ ofFinEmbEquiv.symm s)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← f.sum_det_smul_apply_comp v, map_sum, LinearMap.sum_apply]
    _ = _ := by simp [Finset.smul_sum]
