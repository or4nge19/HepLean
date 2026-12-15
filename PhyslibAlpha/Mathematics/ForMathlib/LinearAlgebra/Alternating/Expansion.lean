/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Density.Defs

/-!
# Expansion of an alternating map along a top-degree one

On a vector space of dimension `k + 1`, an alternating map `μ` of degree `k` is determined by its
values on the `k`-subtuples of any `(k + 1)`-tuple, through any form `τ` of top degree:
`τ v • μ w = ∑ i, (-1)^i τ (v_i, w) • μ (v with v_i removed)`.

## i. Overview

At a basis `v` with `τ = det_v`
this reads `μ = ∑ i, (-1)^i μ (v without v_i) • i(v_i) det_v`: every `k`-form is a contraction of
the volume form. The target is any module.

**Implementation notes**

The expansion is proved by cases on `w`: for dependent `w` both sides vanish, and an independent
`w` extends to a basis on which both sides agree.

## ii. Key results

* `AlternatingMap.smul_apply_eq_sum_neg_one_pow_smul`: the expansion along a top-degree form.
* `AlternatingMap.map_vecCons_sum`: additivity in the first slot over a finite sum, extending
  `AlternatingMap.map_vecCons_add`.

## iii. Table of contents

- A. Expansion of an alternating map along a top-degree one

## iv. References

* `Mathlib.LinearAlgebra.Alternating.Uncurry.Fin`
* `Mathlib.LinearAlgebra.Determinant`
* `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas`
-/

/-!
## A. Expansion of an alternating map along a top-degree one
-/

@[expose] public section

open Set Submodule

namespace AlternatingMap

section CommRing

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Additivity in the first slot over a finite sum. -/
lemma map_vecCons_sum {n : ℕ} {α : Type*} (f : M [⋀^Fin (n + 1)]→ₗ[R] N) (v : Fin n → M)
    (s : Finset α) (g : α → M) :
    f (Matrix.vecCons (∑ a ∈ s, g a) v) = ∑ a ∈ s, f (Matrix.vecCons (g a) v) := by
  classical
  simpa only [Fin.update_cons_zero, Matrix.vecCons] using f.map_update_sum s 0 g (Fin.cons 0 v)

end CommRing

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {k : ℕ}

/-- Expansion along a top-degree form: for `τ` of degree `k + 1` and `μ` of degree `k` on a
space of dimension `k + 1`, `τ v • μ w = Σ_i (-1)^i τ (v_i, w) • μ (v with v_i removed)`. -/
lemma smul_apply_eq_sum_neg_one_pow_smul (hM : Module.finrank K M = k + 1)
    (τ : M [⋀^Fin (k + 1)]→ₗ[K] K) (μ : M [⋀^Fin k]→ₗ[K] N) (v : Fin (k + 1) → M)
    (w : Fin k → M) :
    τ v • μ w = ∑ i : Fin (k + 1),
      (-1 : ℤ) ^ (i : ℕ) • τ (Matrix.vecCons (v i) w) • μ (i.removeNth v) := by
  by_cases hw : LinearIndependent K w
  swap
  · rw [μ.map_linearDependent w hw, smul_zero]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [τ.map_linearDependent (Matrix.vecCons (v i) w) fun h =>
      hw (linearIndependent_finCons.mp h).1, zero_smul, smul_zero]
  obtain ⟨x, hx⟩ := exists_linearIndependent_cons_of_lt_finrank hw (by rw [hM]; omega)
  let g : M →ₗ[K] K :=
    { toFun := fun y => τ.curryLeft y w
      map_add' := fun y z => by simp
      map_smul' := fun c y => by simp }
  let e := basisOfLinearIndependentOfCardEqFinrank hx (by rw [Fintype.card_fin, hM])
  calc τ v • μ w = τ.smulRight (μ w) v := rfl
    _ = alternatizeUncurryFin (g.smulRight μ) v := by
      rw [eq_smulRight_basis_det e (τ.smulRight _),
        eq_smulRight_basis_det e (alternatizeUncurryFin _)]
      congr 2
      simp only [e, coe_basisOfLinearIndependentOfCardEqFinrank, smulRight_apply,
        alternatizeUncurryFin_apply, LinearMap.smulRight_apply, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, Fin.removeNth_zero, Fin.tail_cons, Fin.val_zero, pow_zero, one_smul,
        smul_apply]
      rw [Finset.sum_eq_zero, add_zero]
      · rfl
      exact fun j _ => smul_eq_zero_of_right _ (smul_eq_zero_of_left
        (τ.map_eq_zero_of_eq (Matrix.vecCons (w j) w) (i := 0) (j := j.succ) rfl
          (Fin.succ_ne_zero j).symm) _)
    _ = _ := by simp [alternatizeUncurryFin_apply, g]

end AlternatingMap
