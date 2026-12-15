/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Int.GCD
public import PhyslibAlpha.Mathematics.ForMathlib.Algebra.MvPolynomial.Derivation
public import PhyslibAlpha.Mathematics.ForMathlib.Algebra.MvPolynomial.Expand

/-!
# Chain rule and kernels of partial derivatives

The chain rule separates coefficient and variable contributions.

## i. Overview

Coefficientwise criteria
identify the common kernel in torsion-free and prime characteristic cases.

## ii. Key results

* `pderiv_pderiv_X`
* `pderiv_eq_zero_iff_dvd`
* `forall_pderiv_eq_zero_iff_mem_range_expand`
* `mvMapCoeffs_pderiv_sumAlgEquiv`

## iii. Table of contents

- A. Chain rule and kernels of partial derivatives

## iv. References

* `Mathlib.Algebra.CharP.Defs`
* `Mathlib.Algebra.MvPolynomial.PDeriv`
* `Mathlib.Data.Int.GCD`
-/

/-!
## A. Chain rule and kernels of partial derivatives
-/

@[expose] public section

open MvPolynomial

namespace MvPolynomial

section Comm

variable {R σ : Type*} [CommSemiring R]

/-- A second partial derivative kills every variable. -/
@[simp]
lemma pderiv_pderiv_X (i j k : σ) : pderiv i (pderiv j (X k : MvPolynomial σ R)) = 0 := by
  classical
  rw [pderiv_X, Pi.single_apply]
  split_ifs <;> simp

end Comm

section ChainRule

variable {R σ N : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N]
  [Module (MvPolynomial σ R) N] [IsScalarTower R (MvPolynomial σ R) N]

/-- The chain rule for `mkDerivation`, summed over any finite set containing the variables. -/
lemma mkDerivation_eq_sum_pderiv_smul_of_vars_subset (f : σ → N) {p : MvPolynomial σ R}
    {s : Finset σ} (hs : p.vars ⊆ s) : mkDerivation R f p = ∑ i ∈ s, pderiv i p • f i := by
  calc mkDerivation R f p
      = (∑ i ∈ s, (LinearMap.toSpanSingleton (MvPolynomial σ R) N (f i)).compDer (pderiv i)) p :=
        derivation_eqOn_supported (fun j hj => ?_) (mem_supported.2 hs)
    _ = ∑ i ∈ s, pderiv i p • f i := _root_.sum_apply _ _ _
  rw [Function.comp_apply, Function.comp_apply, mkDerivation_X, _root_.sum_apply,
    Finset.sum_eq_single_of_mem j hj fun i _ hij => by simp [pderiv_X_of_ne hij.symm]]
  simp

/-- The chain rule for a derivation of `MvPolynomial σ R`, summed over any finite set containing
the variables. -/
lemma derivation_eq_sum_pderiv_smul_of_vars_subset (D : Derivation R (MvPolynomial σ R) N)
    {p : MvPolynomial σ R} {s : Finset σ} (hs : p.vars ⊆ s) :
    D p = ∑ i ∈ s, pderiv i p • D (X i) := by
  rw [← mkDerivation_eq_sum_pderiv_smul_of_vars_subset _ hs]
  exact DFunLike.congr_fun (derivation_ext fun i => by simp) p

/-- The chain rule for derivations of a polynomial ring: `D p = ∑ i ∈ p.vars, ∂ᵢ p • D (X i)`. -/
lemma derivation_eq_sum_pderiv_smul (D : Derivation R (MvPolynomial σ R) N)
    (p : MvPolynomial σ R) : D p = ∑ i ∈ p.vars, pderiv i p • D (X i) :=
  derivation_eq_sum_pderiv_smul_of_vars_subset D subset_rfl

end ChainRule

section Base

variable {R K σ N : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K] [AddCommMonoid N]
  [Module K N] [Module R N] [Module (MvPolynomial σ K) N]
  [IsScalarTower K (MvPolynomial σ K) N] [SMulCommClass (MvPolynomial σ K) R N]

/-- The chain rule for an `R`-derivation of `MvPolynomial σ K`: the coefficients move by the
restriction of `D` to `K`, the variables by `D (X i)`. -/
lemma derivation_apply_eq_mvMapCoeffs_add_sum_pderiv_smul
    (D : Derivation R (MvPolynomial σ K) N) (p : MvPolynomial σ K) :
    D p = (D.compAlgebraMap K).mvMapCoeffs p + ∑ i ∈ p.vars, pderiv i p • D (X i) := by
  rw [derivation_apply_eq_mvMapCoeffs_add_mkDerivation D p,
    mkDerivation_eq_sum_pderiv_smul_of_vars_subset _ subset_rfl]

end Base

section Kernel

variable {R σ : Type*} [CommSemiring R]

/-- `∂ᵢ p = 0` iff every exponent of `x_i` annihilates its coefficient. -/
lemma pderiv_eq_zero_iff (i : σ) (p : MvPolynomial σ R) :
    pderiv i p = 0 ↔ ∀ m : σ →₀ ℕ, m i • p.coeff m = 0 := by
  classical
  refine ⟨fun h m => ?_, fun h => ext _ _ fun m => ?_⟩
  · obtain hm | hm := Nat.eq_zero_or_pos (m i)
    · rw [hm, zero_smul]
    · calc m i • p.coeff m = (pderiv i p).coeff (m - Finsupp.single i 1) := by
            rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hm),
              Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_succ, Nat.succ_eq_add_one,
              Nat.sub_add_cancel hm, nsmul_eq_mul, mul_comm]
        _ = 0 := by rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_comm, ← Nat.cast_succ,
      ← nsmul_eq_mul,
      ← h (m + Finsupp.single i 1), Finsupp.add_apply, Finsupp.single_eq_same]

/-- A variable whose partial derivative vanishes does not occur, once each exponent of it in the
support cancels from the coefficients. -/
lemma notMem_vars_of_pderiv_eq_zero {i : σ} {p : MvPolynomial σ R} (hp : pderiv i p = 0)
    (h : ∀ m ∈ p.support, m i ≠ 0 → ∀ c : R, m i • c = 0 → c = 0) : i ∉ p.vars := by
  classical
  rw [mem_vars_iff_mem_support]
  rintro ⟨m, hm, hi⟩
  exact mem_support_iff.1 hm (h m hm (Finsupp.mem_support_iff.1 hi) _
    ((pderiv_eq_zero_iff i p).1 hp m))

/-- Without `ℕ`-torsion, `∂ᵢ p = 0` iff `x_i` does not occur in `p`. -/
lemma pderiv_eq_zero_iff_notMem_vars (hR : ∀ n : ℕ, n ≠ 0 → ∀ c : R, n • c = 0 → c = 0)
    (i : σ) (p : MvPolynomial σ R) : pderiv i p = 0 ↔ i ∉ p.vars :=
  ⟨fun hp => notMem_vars_of_pderiv_eq_zero hp fun m _ hm => hR (m i) hm,
    pderiv_eq_zero_of_notMem_vars⟩

/-- Without `ℕ`-torsion, the polynomials killed by every partial derivative are the constants. -/
lemma forall_pderiv_eq_zero_iff_eq_C (hR : ∀ n : ℕ, n ≠ 0 → ∀ c : R, n • c = 0 → c = 0)
    (p : MvPolynomial σ R) : (∀ i, pderiv i p = 0) ↔ p = C (p.coeff 0) := by
  rw [← vars_eq_empty_iff_eq_C, Finset.eq_empty_iff_forall_notMem]
  exact forall_congr' fun i => pderiv_eq_zero_iff_notMem_vars hR i p

/-- The common kernel of the partial derivatives is the constants exactly when `n • c = 0` with
`n ≠ 0` forces `c = 0`; the witness is `c • x_i ^ n`. -/
lemma setOf_forall_pderiv_eq_zero_eq_range_C_iff [Nonempty σ] :
    {p : MvPolynomial σ R | ∀ i, pderiv i p = 0} = Set.range C ↔
      ∀ n : ℕ, n ≠ 0 → ∀ c : R, n • c = 0 → c = 0 := by
  classical
  refine ⟨fun h n hn c hc => ?_, fun hR => Set.ext fun p => ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty σ›
    obtain ⟨a, ha⟩ := (Set.ext_iff.1 h (monomial (Finsupp.single i n) c)).1
      fun j => (pderiv_eq_zero_iff j _).2 fun m => by
        rw [coeff_monomial]
        split_ifs with hm
        · rw [← hm, Finsupp.single_apply]
          split_ifs <;> simp [hc]
        · rw [smul_zero]
    calc c = (monomial (Finsupp.single i n) c).coeff (Finsupp.single i n) := by
          rw [coeff_monomial, ite_eq_left rfl]
      _ = (C a).coeff (Finsupp.single i n) := by rw [ha]
      _ = 0 := by rw [coeff_C, ite_eq_right (Ne.symm (Finsupp.single_ne_zero.2 hn))]
  · rw [Set.mem_ofPred_eq, forall_pderiv_eq_zero_iff_eq_C hR]
    exact ⟨fun h => ⟨_, h.symm⟩, fun ⟨a, ha⟩ => by rw [← ha, coeff_C, ite_eq_left rfl]⟩

/-- In prime characteristic `p`, `∂ᵢ f = 0` iff `p` divides the exponent of `x_i` in every monomial
of `f`. -/
lemma pderiv_eq_zero_iff_dvd (p : ℕ) [CharP R p] [Fact p.Prime] (i : σ)
    (f : MvPolynomial σ R) : pderiv i f = 0 ↔ ∀ m ∈ f.support, p ∣ m i := by
  rw [pderiv_eq_zero_iff]
  refine ⟨fun h m hm => by_contra fun hpm => mem_support_iff.1 hm ?_, fun h m => ?_⟩
  · exact (nsmul_eq_zero_iff_of_coprime
      (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpm))).1
      ⟨h m, by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]⟩
  · by_cases hm : m ∈ f.support
    · obtain ⟨k, hk⟩ := h m hm
      rw [hk, mul_nsmul', nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    · rw [notMem_support_iff.1 hm, smul_zero]

/-- In prime characteristic `p`, the common kernel of the partial derivatives is the range of
`expand p`. -/
lemma forall_pderiv_eq_zero_iff_mem_range_expand (p : ℕ) [CharP R p] [Fact p.Prime]
    (f : MvPolynomial σ R) : (∀ i, pderiv i f = 0) ↔ f ∈ Set.range (expand p) := by
  simp only [pderiv_eq_zero_iff_dvd p, mem_range_expand_iff]
  exact forall_comm.trans (forall_congr' fun m => forall_comm)

end Kernel

section SumAlgEquiv

/-- Under `sumAlgEquiv`, the partial derivative in a variable `Sum.inr b` of the coefficient ring
is the coefficient-wise extension of `pderiv b`. -/
lemma mvMapCoeffs_pderiv_sumAlgEquiv {R S₁ S₂ : Type*} [CommSemiring R] (b : S₂)
    (p : MvPolynomial (S₁ ⊕ S₂) R) :
    ((Algebra.linearMap (MvPolynomial S₂ R) (MvPolynomial S₁ (MvPolynomial S₂ R))).compDer
        (pderiv b)).mvMapCoeffs (sumAlgEquiv R S₁ S₂ p) =
      sumAlgEquiv R S₁ S₂ (pderiv (Sum.inr b) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [sumAlgEquiv_C_inl, mvMapCoeffs_compDer_C, pderiv_C, pderiv_C, C_0, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p v hp =>
    cases v with
    | inl s => simp [Derivation.leibniz, sumAlgEquiv_X_inl, hp, pderiv_X]
    | inr s => simp [Derivation.leibniz, sumAlgEquiv_X_inr, hp, pderiv_X, Pi.single_apply,
        apply_ite]

end SumAlgEquiv

end MvPolynomial
