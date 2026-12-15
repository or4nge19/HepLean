/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate caps cover the unit sphere of `EuclideanSpace ℝ ι`; extending orthonormal families

A unit vector of `EuclideanSpace ℝ ι` has some coordinate with `|nᵢ| ≥ 1/√(card ι)`, since
`∑ nᵢ² = 1`.

## i. Overview

So the `2 card ι` coordinate caps `{n | c < s nᵢ}`, `s = ±1`, cover the unit
sphere as soon as `c √(card ι) < 1`; on `S²` this is `c < 1/√3`. Separately, an orthonormal
family `Fin k → E` extends to an orthonormal family `Fin n → E` whenever `k ≤ n ≤ rank E`, in any
dimension.

**Implementation notes**

The bound `n ≤ Module.rank 𝕜 E` is necessary, since an orthonormal family is linearly
independent. The cap covering is the counting of
`OrthonormalBasis.norm_le_card_mul_iSup_norm_inner`, in coordinates.

## ii. Key results

* `EuclideanSpace.sphere_subset_iUnion_caps`: the coordinate caps cover the unit sphere when
  `c √(card ι) < 1`.
* `Orthonormal.exists_orthonormal_fin_extension`: orthonormal families extend, through
  `Orthonormal.exists_orthonormalBasis_extension_of_card_eq` in a finite-dimensional subspace.

## iii. Table of contents

- A. Coordinate caps cover the unit sphere of `EuclideanSpace ℝ ι`; extending orthonormal families

## iv. References

* `Mathlib.Analysis.InnerProductSpace.PiL2`
-/

/-!
## A. Coordinate caps cover the unit sphere of `EuclideanSpace ℝ ι`; extending orthonormal families
-/

open Metric Module

public section

/-- An orthonormal family extends to a longer orthonormal family: in a space of rank at least
`n`, finite-dimensional or not, an orthonormal `u : Fin k → E` with `k ≤ n` is the restriction
along `Fin.castLE` of an orthonormal `v : Fin n → E`. The span `W` of `u` and of `n` linearly
independent vectors is finite-dimensional of dimension at least `n`, and an orthonormal basis of
`W` extending `u` (`Orthonormal.exists_orthonormalBasis_extension_of_card_eq`) gives `v`. -/
lemma Orthonormal.exists_orthonormal_fin_extension {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {k n : ℕ}
    {u : Fin k → E} (hu : Orthonormal 𝕜 u) (hk : k ≤ n) (hn : n ≤ Module.rank 𝕜 E) :
    ∃ v : Fin n → E, Orthonormal 𝕜 v ∧ ∀ i, v (Fin.castLE hk i) = u i := by
  classical
  -- a finite-dimensional subspace `W` containing `u`, of dimension at least `n`
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.mp hn
  let W : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range u ∪ s)
  have : FiniteDimensional 𝕜 W :=
    FiniteDimensional.span_of_finite 𝕜 ((Set.finite_range u).union s.finite_toSet)
  have hnW : n ≤ finrank 𝕜 W := by
    rw [← hs, ← finrank_span_finset_eq_card hli]
    exact Submodule.finrank_mono (Submodule.span_mono Set.subset_union_right)
  have huW (i : Fin k) : u i ∈ W := Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  let u' : Fin k → W := Set.codRestrict u W huW
  have hu' : Orthonormal 𝕜 u' := hu.codRestrict W huW
  -- extend `u'` to an orthonormal basis of `W`
  have hkN : k ≤ finrank 𝕜 W := hk.trans hnW
  let w : Fin (finrank 𝕜 W) → W := fun i ↦ if h : (i : ℕ) < k then u' ⟨i, h⟩ else 0
  let t : Set (Fin (finrank 𝕜 W)) := {i | (i : ℕ) < k}
  have hw : t.domRestrict w = u' ∘ fun i : t ↦ ⟨i, i.2⟩ := by
    funext ⟨i, hi⟩
    simp only [Set.domRestrict, Function.comp_apply, w]
    exact dite_eq_left (show (i : ℕ) < k from hi)
  have ht : Orthonormal 𝕜 (t.domRestrict w) := by
    rw [hw]
    exact hu'.comp _ fun i j hij ↦ Subtype.ext (Fin.ext (by simpa using congrArg Fin.val hij))
  obtain ⟨b, hb⟩ := ht.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin (finrank 𝕜 W)) (by rw [Fintype.card_fin])
  refine ⟨W.subtypeₗᵢ ∘ b ∘ Fin.castLE hnW,
    (b.orthonormal.comp _ (Fin.castLE_injective hnW)).comp_linearIsometry W.subtypeₗᵢ,
    fun i ↦ ?_⟩
  rw [Function.comp_apply, Function.comp_apply, Fin.castLE_castLE,
    hb _ (show ((Fin.castLE hkN i : Fin (finrank 𝕜 W)) : ℕ) < k by simp)]
  simp [w, u']

namespace EuclideanSpace

/-- Coordinate caps cover the sphere: some coordinate of a unit vector has
`|nᵢ| ≥ 1/√(card ι)`, since `∑ nᵢ² = 1`; so the caps `{c < s nᵢ}`, `s = ±1`, cover the unit
sphere once `c √(card ι) < 1`. -/
lemma sphere_subset_iUnion_caps {ι : Type*} [Fintype ι] {c : ℝ}
    (hc : c * √(Fintype.card ι) < 1) :
    sphere (0 : EuclideanSpace ℝ ι) 1 ⊆
      ⋃ (i : ι) (s ∈ ({1, -1} : Set ℝ)), {n | c < s * n i} := by
  intro n hn
  rw [mem_sphere_zero_iff_norm] at hn
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_prop, not_exists, not_and, not_lt] at h
  have habs (i : ι) : |n i| ≤ c :=
    abs_le.2 ⟨by linarith [h i (-1) (Or.inr rfl)], by linarith [h i 1 (Or.inl rfl)]⟩
  have hsum : (1 : ℝ) ≤ Fintype.card ι * c ^ 2 :=
    calc (1 : ℝ) = ∑ i, n i ^ 2 := by rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
      _ ≤ ∑ _i : ι, c ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (habs i) 2
      _ = Fintype.card ι * c ^ 2 := by simp
  obtain ⟨i⟩ : Nonempty ι :=
    Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h0 => by norm_num [h0] at hsum)
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (habs i)
  have hsq : (c * √(Fintype.card ι)) ^ 2 = Fintype.card ι * c ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  nlinarith [mul_nonneg hc0 (Real.sqrt_nonneg (Fintype.card ι : ℝ))]

end EuclideanSpace

end
