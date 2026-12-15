/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Polarization of symmetric multilinear forms

`MultilinearMap.symmetrize_eq_iff` identifies equality after averaging with equality
  on the diagonal, including degree zero.

## i. Overview

Only the factorial of the rank needs to be invertible.

## ii. Key results

* `MultilinearMap.symmMulBilin` is multiplication by a quadratic form in the symmetric
  algebra, normalized so that diagonal evaluation is multiplicative.

The finite-difference formula holds over every commutative ring. In the multilinear
expansion, subsets differing by an unused index cancel. Only permutations survive.

## iii. Table of contents

- A. Polarization of symmetric multilinear forms

## iv. References

* `Mathlib.Algebra.BigOperators.Group.Finset.Powerset`
* `Mathlib.Algebra.Polynomial.Roots`
* `Mathlib.Analysis.Analytic.IteratedFDeriv`
-/

/-!
## A. Polarization of symmetric multilinear forms
-/
public noncomputable section

open Equiv Filter
open scoped Topology

namespace MultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ}

/-- Multilinear maps on finite-dimensional normed spaces over a complete field are
continuous, by successive currying. -/
lemma continuous_of_finiteDimensional [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
    (T : (Fin n → E) →ₘₗ[𝕜] F) : Continuous T := by
  induction n with
  | zero =>
    have h : ⇑T = fun _ ↦ T 0 := funext fun v ↦ congrArg T (Subsingleton.elim v 0)
    rw [h]
    exact continuous_const
  | succ n ih =>
    let L : E →ₗ[𝕜] E [×n]→L[𝕜] F :=
      { toFun := fun x ↦ ⟨T.curryLeft x, ih _⟩
        map_add' := fun x y ↦ by
          ext v
          exact DFunLike.congr_fun (map_add T.curryLeft x y) v
        map_smul' := fun c x ↦ by
          ext v
          exact DFunLike.congr_fun (map_smul T.curryLeft c x) v }
    let U : E [×n + 1]→L[𝕜] F :=
      ContinuousLinearMap.uncurryLeft (Ei := fun _ ↦ E) L.toContinuousLinearMap
    have hu : ⇑T = ⇑U := by
      funext v
      exact congrArg T (Fin.cons_self_tail v).symm
    rw [hu]
    exact U.cont

section Algebra

open Finset

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- In a mixed finite difference, the coefficient of a tuple vanishes if it
omits any direction. This also computes the empty difference. -/
lemma sum_powerset_smul_of_surjective (f : Fin n → Fin n) (w : W)
    [Decidable (Function.Surjective f)] :
    (∑ s ∈ (univ : Finset (Fin n)).powerset,
      if ∀ i, f i ∈ s then (-1 : R) ^ (n - s.card) • w else 0) =
      if Function.Surjective f then w else 0 := by
  by_cases hf : Function.Surjective f
  · rw [ite_eq_left hf, sum_eq_single_of_mem univ (mem_powerset.mpr (Subset.rfl))]
    · simp
    intro s _ hs
    refine ite_eq_right fun h ↦ hs (eq_univ_of_forall fun j ↦ ?_)
    obtain ⟨i, rfl⟩ := hf j
    exact h i
  rw [ite_eq_right hf]
  unfold Function.Surjective at hf
  push Not at hf
  obtain ⟨j, hj⟩ := hf
  have he := notMem_erase j (univ : Finset (Fin n))
  rw [← insert_erase (mem_univ j), sum_powerset_insert he, ← sum_add_distrib]
  refine sum_eq_zero fun s hs ↦ ?_
  have hjs := notMem_of_mem_powerset_of_notMem hs he
  have hn : s.card < n := by
    have hs' : s ≠ univ := fun h ↦ hjs (h.symm ▸ mem_univ j)
    simpa using card_lt_card (ssubset_univ_iff.mpr hs')
  simp only [mem_insert, hj, false_or, card_insert_of_notMem hjs]
  have hk : n - s.card = n - (s.card + 1) + 1 := by omega
  rw [hk, pow_succ, mul_neg_one, neg_smul]
  split <;> simp

/-- **Polarization without division.** Over any commutative ring, the mixed
finite difference of the diagonal equals the sum over slot permutations. -/
lemma sum_powerset_diag (T : (Fin n → V) →ₘₗ[R] W) (v : Fin n → V) :
    (∑ s ∈ (univ : Finset (Fin n)).powerset,
      (-1 : R) ^ (n - s.card) • T (fun _ ↦ ∑ i ∈ s, v i)) =
      ∑ σ : Perm (Fin n), T (fun i ↦ v (σ i)) := by
  classical
  have h (s : Finset (Fin n)) :
      (-1 : R) ^ (n - s.card) • T (fun _ ↦ ∑ i ∈ s, v i) =
      ∑ f : Fin n → Fin n,
        if ∀ i, f i ∈ s then (-1 : R) ^ (n - s.card) • T (v ∘ f) else 0 := by
    rw [T.map_sum_finset (fun _ ↦ v) (fun _ ↦ s), Finset.smul_sum, ← sum_filter]
    have he : Fintype.piFinset (fun _ : Fin n ↦ s) =
        univ.filter (fun f : Fin n → Fin n ↦ ∀ i, f i ∈ s) := by
      ext f
      simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
    rw [he]
    rfl
  simp_rw [h]
  rw [sum_comm]
  simp_rw [sum_powerset_smul_of_surjective (R := R)]
  rw [← sum_filter]
  symm
  refine sum_bij (fun σ _ ↦ ⇑σ) (fun σ _ ↦ mem_filter.mpr ⟨mem_univ _, σ.surjective⟩)
    (fun σ _ τ _ e ↦ Equiv.ext (congrFun e)) ?_ (fun _ _ ↦ rfl)
  intro f hf
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp (mem_filter.mp hf).2),
    mem_univ _, rfl⟩

/-- Diagonal extensionality needs only cancellation of the factorial on
the target module. No topology or division in the scalar ring is needed. -/
lemma ext_of_diagonal_of_factorial_smul_injective
    (hc : Function.Injective (fun w : W ↦ (n.factorial : R) • w))
    {T U : (Fin n → V) →ₘₗ[R] W}
    (hT : ∀ σ : Perm (Fin n), T.domDomCongr σ = T)
    (hU : ∀ σ : Perm (Fin n), U.domDomCongr σ = U)
    (h : ∀ x, T (fun _ ↦ x) = U (fun _ ↦ x)) : T = U := by
  ext v
  apply hc
  have he (A : (Fin n → V) →ₘₗ[R] W)
      (ha : ∀ σ : Perm (Fin n), A.domDomCongr σ = A) :
      (n.factorial : R) • A v =
        ∑ s ∈ (univ : Finset (Fin n)).powerset,
          (-1 : R) ^ (n - s.card) • A (fun _ ↦ ∑ i ∈ s, v i) := by
    rw [sum_powerset_diag]
    have e (σ : Perm (Fin n)) : A (fun i ↦ v (σ i)) = A v :=
      DFunLike.congr_fun (ha σ) v
    simp only [e, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  dsimp only
  rw [he T hT, he U hU]
  simp_rw [h]

open Polynomial in
/-- Restricting the diagonal to an affine line gives a polynomial over the
scalar ring, even when the module has no topology. -/
lemma exists_polynomial_diag_line (T : (Fin n → V) →ₘₗ[R] R) (v w : V) :
    ∃ p : R[X], ∀ t, p.eval t = T (fun _ ↦ v + t • w) := by
  induction n with
  | zero =>
    exact ⟨C (T 0), fun _ ↦ (eval_C.trans (congrArg T (Subsingleton.elim _ _)))⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (T.curryLeft v)
    obtain ⟨q, hq⟩ := ih (T.curryLeft w)
    refine ⟨p + X * q, fun t ↦ ?_⟩
    rw [eval_add, eval_mul, eval_X, hp, hq, ← smul_eq_mul, ← smul_apply, ← add_apply,
      ← map_smul, ← map_add, curryLeft_apply]
    exact congrArg T (Fin.cons_self_tail (fun _ ↦ v + t • w))

end Algebra

/-- A nonempty open family of directions determines the diagonal everywhere.
On the line to a given point, polynomial uniqueness extends equality to that point. -/
lemma diag_eq_of_mem_nhds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T U : (Fin n → V) →ₘₗ[ℝ] ℝ} {w : V}
    (h : ∀ᶠ x in 𝓝 w, T (fun _ ↦ x) = U (fun _ ↦ x)) (v : V) :
    T (fun _ ↦ v) = U (fun _ ↦ v) := by
  obtain ⟨p, hp⟩ := T.exists_polynomial_diag_line w (v - w)
  obtain ⟨q, hq⟩ := U.exists_polynomial_diag_line w (v - w)
  have he : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (0 : ℝ)
    have ht : Filter.Tendsto (fun t : ℝ ↦ w + t • (v - w)) (𝓝 0) (𝓝 w) := by
      have ht : Continuous (fun t : ℝ ↦ w + t • (v - w)) := by fun_prop
      simpa using ht.tendsto 0
    filter_upwards [ht.eventually h] with t ht'
    exact (hp t).trans (ht'.trans (hq t).symm)
  rw [he] at hp
  simpa using (hp 1).symm.trans (hq 1)

section Symmetrization

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- The normalized sum over all permutations of the arguments.
Use the ring inverse so that this is zero when the factorial is a nonunit. -/
@[expose] def symmetrize (T : (Fin n → V) →ₘₗ[R] W) : (Fin n → V) →ₘₗ[R] W :=
  Ring.inverse (n.factorial : R) • ∑ σ : Perm (Fin n), T.domDomCongr σ

/-- Evaluation of the Reynolds operator. -/
lemma symmetrize_apply (T : (Fin n → V) →ₘₗ[R] W) (v : Fin n → V) :
    T.symmetrize v =
      Ring.inverse (n.factorial : R) • ∑ σ : Perm (Fin n), T (fun i ↦ v (σ i)) := by
  rw [symmetrize, smul_apply, sum_apply]
  rfl

/-- The average is invariant under every permutation of the slots. -/
lemma domDomCongr_symmetrize (T : (Fin n → V) →ₘₗ[R] W) (σ : Perm (Fin n)) :
    T.symmetrize.domDomCongr σ = T.symmetrize := by
  ext v
  rw [domDomCongr_apply, symmetrize_apply, symmetrize_apply]
  exact congrArg (Ring.inverse (n.factorial : R) • ·)
    (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl)

/-- The Reynolds operator is linear. -/
@[expose] def symmetrizeLinear (R V W : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (n : ℕ) :
    Module.End R ((Fin n → V) →ₘₗ[R] W) where
  toFun := symmetrize
  map_add' T U := by
    ext v
    simp [symmetrize_apply, Finset.sum_add_distrib, smul_add]
  map_smul' c T := by
    ext v
    simp only [symmetrize_apply, smul_apply, RingHom.id_apply, ← Finset.smul_sum]
    exact smul_comm _ _ _

/-- Evaluation of the bundled symmetrization operator. -/
@[simp] lemma symmetrizeLinear_apply (T : (Fin n → V) →ₘₗ[R] W) :
    symmetrizeLinear R V W n T = T.symmetrize := rfl

/-- Averaging commutes with addition. -/
@[simp] lemma symmetrize_add (T U : (Fin n → V) →ₘₗ[R] W) :
    (T + U).symmetrize = T.symmetrize + U.symmetrize :=
  map_add (symmetrizeLinear R V W n) T U

/-- Averaging commutes with scalar multiplication. -/
@[simp] lemma symmetrize_smul (c : R) (T : (Fin n → V) →ₘₗ[R] W) :
    (c • T).symmetrize = c • T.symmetrize := map_smul (symmetrizeLinear R V W n) c T

/-- Pullback by the same linear map in every slot commutes with averaging. -/
lemma symmetrize_compLinearMap {U : Type*} [AddCommGroup U] [Module R U]
    (T : (Fin n → V) →ₘₗ[R] W) (f : U →ₗ[R] V) :
    (T.compLinearMap (fun _ ↦ f)).symmetrize = T.symmetrize.compLinearMap (fun _ ↦ f) := by
  ext v
  simp [symmetrize_apply]

/-- Over a ring where the factorial is a unit the fixed points are exactly
the symmetric tensors. -/
lemma symmetrize_eq_self_iff (hu : IsUnit (n.factorial : R)) (T : (Fin n → V) →ₘₗ[R] W) :
    T.symmetrize = T ↔ ∀ σ : Perm (Fin n), T.domDomCongr σ = T := by
  refine ⟨fun h σ ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, domDomCongr_symmetrize]
  simp only [symmetrize, h, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, Ring.inverse_mul_cancel _ hu, one_smul]

/-- The normalized operator is idempotent. -/
lemma symmetrize_symmetrize (hu : IsUnit (n.factorial : R)) (T : (Fin n → V) →ₘₗ[R] W) :
    T.symmetrize.symmetrize = T.symmetrize :=
  (symmetrize_eq_self_iff hu _).mpr T.domDomCongr_symmetrize

/-- Averaging leaves every pure power unchanged when the factorial is a unit. -/
lemma symmetrize_diag_of_isUnit (hu : IsUnit (n.factorial : R)) (T : (Fin n → V) →ₘₗ[R] W)
    (x : V) : T.symmetrize (fun _ ↦ x) = T (fun _ ↦ x) := by
  rw [symmetrize_apply, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, Ring.inverse_mul_cancel _ hu, one_smul]

/-- **Normalized polarization** over a commutative ring. -/
lemma symmetrize_eq_iff_of_isUnit (hu : IsUnit (n.factorial : R))
    {T U : (Fin n → V) →ₘₗ[R] W} :
    T.symmetrize = U.symmetrize ↔ ∀ x, T (fun _ ↦ x) = U (fun _ ↦ x) := by
  constructor
  · intro h x
    simpa only [symmetrize_diag_of_isUnit hu] using DFunLike.congr_fun h (fun _ ↦ x)
  intro h
  ext v
  rw [symmetrize_apply, symmetrize_apply, ← sum_powerset_diag, ← sum_powerset_diag]
  simp_rw [h]

/-- Tensor product with a bilinear form, in the first two slots. -/
@[expose] def mulBilin (B : V →ₗ[R] V →ₗ[R] R) (T : (Fin n → V) →ₘₗ[R] R) :
    (Fin (n + 2) → V) →ₘₗ[R] R :=
  LinearMap.uncurryLeft (M := fun _ ↦ V)
    { toFun := fun u ↦ LinearMap.uncurryLeft (M := fun _ ↦ V) ((B u).smulRight T)
      map_add' := fun u v ↦ by ext w; simp [add_smul]
      map_smul' := fun c v ↦ by ext w; simp [mul_assoc] }

/-- The bilinear factor occupies slots zero and one. -/
@[simp] lemma mulBilin_apply (B : V →ₗ[R] V →ₗ[R] R) (T : (Fin n → V) →ₘₗ[R] R)
    (v : Fin (n + 2) → V) :
    T.mulBilin B v = B (v 0) (v 1) * T (Fin.tail (Fin.tail v)) := rfl

/-- Symmetric multiplication by a quadratic form. -/
@[expose] def symmMulBilin (B : V →ₗ[R] V →ₗ[R] R) (T : (Fin n → V) →ₘₗ[R] R) :
    (Fin (n + 2) → V) →ₘₗ[R] R :=
  (T.mulBilin B).symmetrize

/-- The normalized product restricts to the product of the two diagonals. -/
lemma symmMulBilin_diag_of_isUnit (hu : IsUnit ((n + 2).factorial : R))
    (B : V →ₗ[R] V →ₗ[R] R) (T : (Fin n → V) →ₘₗ[R] R) (x : V) :
    T.symmMulBilin B (fun _ ↦ x) = B x x * T (fun _ ↦ x) := by
  rw [symmMulBilin, symmetrize_diag_of_isUnit hu]
  rfl

/-- **Cancellation on an infinite domain.** Restrict to a line through a
non-null direction, cancel in the polynomial ring, then evaluate at the other
endpoint. Only the factorial of the product rank needs to be a unit. -/
lemma symmMulBilin_inj_of_isUnit [IsDomain R] [Infinite R]
    (hu : IsUnit ((n + 2).factorial : R)) {B : V →ₗ[R] V →ₗ[R] R} (hB : ∃ w, B w w ≠ 0)
    {T U : (Fin n → V) →ₘₗ[R] R}
    (hT : ∀ σ : Perm (Fin n), T.domDomCongr σ = T)
    (hU : ∀ σ : Perm (Fin n), U.domDomCongr σ = U)
    (h : T.symmMulBilin B = U.symmMulBilin B) : T = U := by
  obtain ⟨w, hw⟩ := hB
  have hn : (n.factorial : R) ≠ 0 := by
    intro he
    have hh := hu.ne_zero
    simp [Nat.factorial_succ, he] at hh
  apply ext_of_diagonal_of_factorial_smul_injective (fun _ _ ↦ mul_left_cancel₀ hn) hT hU
  intro v
  obtain ⟨p, hp⟩ := T.exists_polynomial_diag_line v (w - v)
  obtain ⟨q, hq⟩ := U.exists_polynomial_diag_line v (w - v)
  let A : (Fin 0 → V) →ₘₗ[R] R := MultilinearMap.constOfIsEmpty (RingHom.id R) _ 1
  obtain ⟨r, hr⟩ := (A.mulBilin B).exists_polynomial_diag_line v (w - v)
  have he (t : R) : r.eval t = B (v + t • (w - v)) (v + t • (w - v)) := by
    rw [hr, mulBilin_apply]
    simp [A, MultilinearMap.constOfIsEmpty]
  have hr' : r ≠ 0 := fun h₀ ↦ hw (by simpa [h₀] using (he 1).symm)
  have hpq : r * p = r * q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono fun t _ ↦ ?_
    have ht := DFunLike.congr_fun h (fun _ ↦ v + t • (w - v))
    rw [symmMulBilin_diag_of_isUnit hu, symmMulBilin_diag_of_isUnit hu] at ht
    simpa only [Set.mem_ofPred, Polynomial.eval_mul, he, hp, hq] using ht
  rw [mul_left_cancel₀ hr' hpq] at hp
  simpa using (hp 0).symm.trans (hq 0)

end Symmetrization

section Field

variable {K V W : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Averaging fixes symmetric tensors over any field of characteristic zero. -/
lemma symmetrize_eq_self (T : (Fin n → V) →ₘₗ[K] W)
    (h : ∀ σ : Perm (Fin n), T.domDomCongr σ = T) : T.symmetrize = T :=
  (symmetrize_eq_self_iff
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.factorial_ne_zero)) T).mpr h

/-- Averaging preserves diagonal values in characteristic zero. -/
@[simp] lemma symmetrize_diag (T : (Fin n → V) →ₘₗ[K] W) (x : V) :
    T.symmetrize (fun _ ↦ x) = T (fun _ ↦ x) :=
  symmetrize_diag_of_isUnit (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.factorial_ne_zero)) T x

/-- Polarization on arbitrary vector spaces over a field of characteristic zero. -/
lemma symmetrize_eq_iff {T U : (Fin n → V) →ₘₗ[K] W} :
    T.symmetrize = U.symmetrize ↔ ∀ x, T (fun _ ↦ x) = U (fun _ ↦ x) :=
  symmetrize_eq_iff_of_isUnit (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.factorial_ne_zero))

/-- Symmetric tensors agreeing on the diagonal coincide. -/
lemma ext_of_diagonal {T U : (Fin n → V) →ₘₗ[K] W}
    (hT : ∀ σ : Perm (Fin n), T.domDomCongr σ = T)
    (hU : ∀ σ : Perm (Fin n), U.domDomCongr σ = U)
    (h : ∀ x, T (fun _ ↦ x) = U (fun _ ↦ x)) : T = U := by
  simpa only [symmetrize_eq_self T hT, symmetrize_eq_self U hU] using
    symmetrize_eq_iff.mpr h

/-- Evaluation of a symmetric product on a pure power. -/
@[simp] lemma symmMulBilin_diag (B : V →ₗ[K] V →ₗ[K] K) (T : (Fin n → V) →ₘₗ[K] K)
    (x : V) : T.symmMulBilin B (fun _ ↦ x) = B x x * T (fun _ ↦ x) := by
  rw [symmMulBilin, symmetrize_diag]
  rfl

/-- Cancellation over any characteristic-zero field. -/
lemma symmMulBilin_inj {B : V →ₗ[K] V →ₗ[K] K} (hB : ∃ w, B w w ≠ 0)
    {T U : (Fin n → V) →ₘₗ[K] K}
    (hT : ∀ σ : Perm (Fin n), T.domDomCongr σ = T)
    (hU : ∀ σ : Perm (Fin n), U.domDomCongr σ = U)
    (h : T.symmMulBilin B = U.symmMulBilin B) : T = U := by
    let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    exact symmMulBilin_inj_of_isUnit
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (n + 2).factorial_ne_zero)) hB hT hU h

end Field

section Cancellation

open Filter
open scoped Topology

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Diagonal evaluation is continuous on every affine line, even in a vector space
with no topology. -/
lemma continuous_diag_line (T : (Fin n → W) →ₘₗ[ℝ] ℝ) (v w : W) :
    Continuous (fun t : ℝ ↦ T (fun _ ↦ v + t • w)) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] W :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight v + (LinearMap.snd ℝ ℝ ℝ).smulRight w
  have h := (T.compLinearMap (fun _ ↦ L)).continuous_of_finiteDimensional.comp
    (continuous_pi fun _ ↦ (continuous_const (y := (1 : ℝ))).prodMk (continuous_id' (X := ℝ)))
  simpa [Function.comp_def, L] using h

end Cancellation

end MultilinearMap
