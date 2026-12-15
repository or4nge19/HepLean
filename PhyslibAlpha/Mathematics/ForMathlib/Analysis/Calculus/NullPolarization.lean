/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Polarization
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

/-!
# Divisibility of a homogeneous polynomial by an indefinite quadratic form

Division in a non-null direction gives a remainder affine in that direction.

## i. Overview

If the polynomial vanishes on the null cone, two distinct real roots on an
open family of lines kill the remainder. No regularity or dimension assumption
on the real vector space is needed.

## ii. Key results

* `exists_diag_sub_smul`
* `exists_mulBilin_add_remainder`
* `exists_mulBilin_of_eq_zero_on_null`
* `exists_symmMulBilin_iff_eq_zero_on_null`

## iii. Table of contents

- A. Divisibility of a homogeneous polynomial by an indefinite quadratic form

## iv. References

* `Mathlib.Analysis.Real.Sqrt`
* `Mathlib.Tactic.LinearCombination`
-/

/-!
## A. Divisibility of a homogeneous polynomial by an indefinite quadratic form
-/

public noncomputable section

open Filter
open scoped Topology

namespace MultilinearMap

variable {n : ℕ}

section Division

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- Difference of diagonal evaluations along a rank-one perturbation.
Changing one argument at a time gives a homogeneous divided difference. -/
lemma exists_diag_sub_smul (T : (Fin (n + 1) → V) →ₘₗ[R] W)
    (l : V →ₗ[R] R) (e : V) :
    ∃ G : (Fin n → V) →ₘₗ[R] W, ∀ x, T (fun _ ↦ x) =
      T (fun _ ↦ x - l x • e) + l x • G (fun _ ↦ x) := by
  let P := LinearMap.id (M := V) (R := R) - l.smulRight e
  let f (s : Finset (Fin (n + 1))) (i : Fin (n + 1)) := if i ∈ s then LinearMap.id else P
  have h (s : Finset (Fin (n + 1))) : ∃ G : (Fin n → V) →ₘₗ[R] W, ∀ x,
      T (fun i ↦ f s i x) = T (fun _ ↦ P x) + l x • G (fun _ ↦ x) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun x ↦ by simp [f]⟩
    | @insert i s hi ih =>
      obtain ⟨G, hG⟩ := ih
      let U := (T.curryMid i e).compLinearMap fun j ↦ f s (i.succAbove j)
      refine ⟨G + U, fun x ↦ ?_⟩
      have ha : (fun j ↦ f (insert i s) j x) =
          Function.update (fun j ↦ f s j x) i (P x + l x • e) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [f, P]
        · simp [f, hj]
      have hb : Function.update (fun j ↦ f s j x) i (P x) = fun j ↦ f s j x := by
        exact (congrArg (Function.update (fun j ↦ f s j x) i)
          (by simp [f, hi] : P x = f s i x)).trans (Function.update_eq_self _ _)
      have hu : U (fun _ ↦ x) = T (Function.update (fun j ↦ f s j x) i e) := by
        apply congrArg T
        funext j
        cases j using Fin.succAboveCases i <;> simp
      rw [ha, T.map_update_add, hb, T.map_update_smul, hG, add_apply, smul_add, hu, add_assoc,
        RingHom.id_apply]
  simpa [f, P] using h Finset.univ

/-- Division by a quadratic along a transverse coordinate, with affine remainder.
The scalar `c` is the reciprocal of the leading coefficient in that coordinate. -/
lemma exists_mulBilin_add_remainder (T : (Fin (n + 2) → V) →ₘₗ[R] R)
    (B : V →ₗ[R] V →ₗ[R] R) (l : V →ₗ[R] R) (e : V) (c : R)
    (hq : ∀ x, l x ^ 2 = c * (B x x - B (x - l x • e) (x - l x • e))) :
    ∃ (A : (Fin n → V) →ₘₗ[R] R) (U : (Fin (n + 2) → V) →ₘₗ[R] R)
      (S : (Fin (n + 1) → V) →ₘₗ[R] R), ∀ x, T (fun _ ↦ x) =
        B x x * A (fun _ ↦ x) + U (fun _ ↦ x - l x • e) +
          l x * S (fun _ ↦ x - l x • e) := by
  let P := LinearMap.id (M := V) (R := R) - l.smulRight e
  induction n with
  | zero =>
    obtain ⟨G, hG⟩ := T.exists_diag_sub_smul l e
    obtain ⟨S, hS⟩ := G.exists_diag_sub_smul l e
    refine ⟨c • S, T - c • S.mulBilin B, G, fun x ↦ ?_⟩
    have hu : S (fun _ ↦ x - l x • e) = S (fun _ ↦ x) :=
      congrArg S (Subsingleton.elim _ _)
    rw [hG x, hS x, sub_apply, smul_apply, smul_apply]
    have hm : S.mulBilin B (fun _ ↦ x - l x • e) =
        B (x - l x • e) (x - l x • e) * S (fun _ ↦ x - l x • e) := rfl
    simp only [hm, hu, smul_eq_mul]
    linear_combination S (fun _ ↦ x) * hq x
  | succ n ih =>
    obtain ⟨G, hG⟩ := T.exists_diag_sub_smul l e
    obtain ⟨A, U, S, hS⟩ := ih G
    let L := LinearMap.uncurryLeft (M := fun _ ↦ V) (l.smulRight A)
    refine ⟨L + c • S.compLinearMap (fun _ ↦ P), T - c • S.mulBilin B, U, fun x ↦ ?_⟩
    have hm : S.mulBilin B (fun _ ↦ x - l x • e) =
        B (x - l x • e) (x - l x • e) * S (fun _ ↦ x - l x • e) := rfl
    have ha : L (fun _ ↦ x) = l x * A (fun _ ↦ x) := rfl
    have hs : S.compLinearMap (fun _ ↦ P) (fun _ ↦ x) = S (fun _ ↦ x - l x • e) := rfl
    rw [hG x, hS x, sub_apply, add_apply, smul_apply, smul_apply, hm, ha, hs, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    linear_combination S (fun _ ↦ x - l x • e) * hq x

end Division

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A real homogeneous polynomial of degree at least two vanishing on the null
cone of an indefinite form is divisible by that form. Only the diagonal of
the form enters, so neither symmetry nor nondegeneracy is required. -/
lemma exists_mulBilin_of_eq_zero_on_null (T : (Fin (n + 2) → V) →ₘₗ[ℝ] ℝ)
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hp : ∃ e, 0 < B e e) (hn : ∃ w, B w w < 0)
    (h : ∀ x, B x x = 0 → T (fun _ ↦ x) = 0) :
    ∃ A : (Fin n → V) →ₘₗ[ℝ] ℝ, ∀ x, T (fun _ ↦ x) = B x x * A (fun _ ↦ x) := by
  obtain ⟨e, he⟩ := hp
  obtain ⟨w, hw⟩ := hn
  let l := (2 * B e e)⁻¹ • (B e + B.flip e)
  have hl (x : V) : 2 * B e e * l x = B e x + B x e := by
    exact mul_inv_cancel_left₀ (by positivity : 2 * B e e ≠ 0) _
  have hle : l e = 1 := by
    apply mul_left_cancel₀ (by positivity : 2 * B e e ≠ 0)
    rw [hl, mul_one, two_mul]
  let P := LinearMap.id (M := V) (R := ℝ) - l.smulRight e
  have hb (x : V) : B x x = B (P x) (P x) + B e e * l x ^ 2 := by
    simp only [P, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul]
    linear_combination -l x * hl x
  have hq (x : V) : l x ^ 2 = (B e e)⁻¹ * (B x x - B (P x) (P x)) := by
    rw [hb x, add_sub_cancel_left, inv_mul_cancel_left₀ he.ne']
  obtain ⟨A, U, S, hd⟩ := T.exists_mulBilin_add_remainder B l e _ hq
  have hh (x : V) (hx : B x x < 0) : T (fun _ ↦ x) = A.mulBilin B (fun _ ↦ x) := by
    have hneg : B (P x) (P x) < 0 := by
      linarith [hb x, mul_nonneg he.le (sq_nonneg (l x))]
    let r := Real.sqrt (-B (P x) (P x) / B e e)
    have hr : 0 < r := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hneg) he)
    have hr' : r ^ 2 = -B (P x) (P x) / B e e :=
      Real.sq_sqrt (div_pos (neg_pos.mpr hneg) he).le
    have hroot (t : ℝ) (ht : t ^ 2 = r ^ 2) :
        U (fun _ ↦ P x) + t * S (fun _ ↦ P x) = 0 := by
      let z := P x + t • e
      have hz : l z = t := by
        simp [z, P, hle]
      have hP : z - l z • e = P x := by rw [hz, add_sub_cancel_right]
      have hzero : B z z = 0 := by
        have hpz : P z = P x := hP
        rw [hb z, hz, ht, hr', hpz, mul_div_cancel₀ _ he.ne']
        exact add_neg_cancel _
      have h₀ := hd z
      rw [h z hzero, hzero, zero_mul, zero_add, hP, hz] at h₀
      exact h₀.symm
    have h₁ := hroot r rfl
    have h₂ := hroot (-r) (neg_sq r)
    have hs : S (fun _ ↦ P x) = 0 := by
      apply mul_left_cancel₀ hr.ne'
      linarith
    rw [hs, mul_zero, add_zero] at h₁
    have hd' : T (fun _ ↦ x) =
        B x x * A (fun _ ↦ x) + U (fun _ ↦ P x) + l x * S (fun _ ↦ P x) := hd x
    rw [hd', hs, h₁, mul_zero, add_zero, add_zero]
    rfl
  refine ⟨A, fun x ↦ ?_⟩
  obtain ⟨p, hp⟩ := T.exists_polynomial_diag_line w (x - w)
  obtain ⟨q, hq⟩ := (A.mulBilin B).exists_polynomial_diag_line w (x - w)
  have heq : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (0 : ℝ)
    have hc : Continuous (fun t : ℝ ↦ B (w + t • (x - w)) (w + t • (x - w))) := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
      (by simpa using hw : B (w + (0 : ℝ) • (x - w)) (w + (0 : ℝ) • (x - w)) < 0))]
      with t ht
    exact (hp t).trans ((hh _ ht).trans (hq t).symm)
  rw [heq] at hp
  have h₁ : T (fun _ ↦ x) = A.mulBilin B (fun _ ↦ x) := by
    simpa only [one_smul, add_sub_cancel] using (hp 1).symm.trans (hq 1)
  exact h₁

/-- On an indefinite real vector space the ideal of the null cone in
the symmetric algebra is generated by the metric square in degrees ≥ 2. -/
lemma exists_symmMulBilin_iff_eq_zero_on_null
    {T : (Fin (n + 2) → V) →ₘₗ[ℝ] ℝ} (hs : ∀ σ, T.domDomCongr σ = T)
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hp : ∃ e, 0 < B e e) (hn : ∃ w, B w w < 0) :
    (∃ A : (Fin n → V) →ₘₗ[ℝ] ℝ, (∀ σ, A.domDomCongr σ = A) ∧ T = A.symmMulBilin B) ↔
      ∀ x, B x x = 0 → T (fun _ ↦ x) = 0 := by
  constructor
  · rintro ⟨A, -, rfl⟩ x hx
    rw [symmMulBilin_diag, hx, zero_mul]
  intro h
  obtain ⟨A, hA⟩ := T.exists_mulBilin_of_eq_zero_on_null hp hn h
  refine ⟨A.symmetrize, A.domDomCongr_symmetrize,
    ext_of_diagonal hs (domDomCongr_symmetrize _) fun x ↦ ?_⟩
  rw [symmMulBilin_diag, symmetrize_diag, hA]

end MultilinearMap
