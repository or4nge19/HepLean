/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# Iterated derivatives of the partial sums of a formal multilinear series

The partial sum `p.partialSum m x = ∑ j < m, p j (x, …, x)` is a polynomial of degree less than
`m`, with no completeness assumption on the target.

## i. Overview

Its `k`-th derivative at `x` has norm at most
`∑ j < m, j.descFactorial k * ‖p j‖ * ‖x‖ ^ (j - k)`; it vanishes for `m ≤ k`; at `0`, and at
every point when `k + 1 = m`, it is the symmetrization `∑ σ, p k (v ∘ σ)` of the `k`-th term.

For the Taylor coefficients `(j !)⁻¹ • q j` of a family `q` whose terms are symmetric, the
`k`-th derivative at `0` of the partial sum is `q k`: the Taylor polynomial of a jet has that jet
as its derivatives at the base point.

## ii. Key results

* `ContinuousMultilinearMap.norm_iteratedFDeriv_comp_diagonal_le`: the bound for one monomial.
* `FormalMultilinearSeries.norm_iteratedFDeriv_partialSum_le`: the bound for a partial sum.
* `FormalMultilinearSeries.iteratedFDeriv_partialSum_eq_zero`: derivatives above the degree vanish.
* `FormalMultilinearSeries.iteratedFDeriv_partialSum_zero_apply`,
  `FormalMultilinearSeries.iteratedFDeriv_partialSum_succ_apply`: the symmetrized coefficients.
* `FormalMultilinearSeries.iteratedFDeriv_partialSum_factorial_zero`,
  `FormalMultilinearSeries.iteratedFDeriv_partialSum_factorial_succ`: the Taylor polynomial of a
  symmetric jet recovers the jet.

## iii. Table of contents

- A. Iterated derivatives of the partial sums of a formal multilinear series

## iv. References

* `Mathlib.Analysis.Analytic.IteratedFDeriv`
* `Mathlib.Analysis.Calculus.ContDiff.CPolynomial`
-/

/-!
## A. Iterated derivatives of the partial sums of a formal multilinear series
-/

public section

open Finset Equiv
open scoped Nat

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace ContinuousMultilinearMap

/-- The `k`-th derivative of the diagonal `x ↦ f (x, …, x)` of an `n`-linear map has norm at most
`n.descFactorial k * ‖f‖ * ‖x‖ ^ (n - k)`. -/
lemma norm_iteratedFDeriv_comp_diagonal_le {n : ℕ} (f : E [×n]→L[𝕜] F) (k : ℕ) (x : E) :
    ‖iteratedFDeriv 𝕜 k (fun x ↦ f fun _ ↦ x) x‖ ≤ n.descFactorial k * ‖f‖ * ‖x‖ ^ (n - k) := by
  let g : E →L[𝕜] Fin n → E := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id 𝕜 E
  have hgx : ‖g x‖ ≤ ‖x‖ := pi_norm_const_le x
  have hg : ‖g‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦
      (pi_norm_const_le (ι := Fin n) y).trans_eq (one_mul _).symm
  have hfg : (fun x ↦ f fun _ ↦ x) = f ∘ g := rfl
  rw [hfg, g.iteratedFDeriv_comp_right (f.contDiff (n := k)) x le_rfl]
  calc ‖(iteratedFDeriv 𝕜 k f (g x)).compContinuousLinearMap fun _ ↦ g‖
      ≤ ‖iteratedFDeriv 𝕜 k f (g x)‖ * ∏ _i : Fin k, ‖g‖ := norm_compContinuousLinearMap_le _ _
    _ ≤ (n.descFactorial k * ‖f‖ * ‖g x‖ ^ (n - k)) * 1 := by
        gcongr
        · exact (f.norm_iteratedFDeriv_le k (g x)).trans_eq (by rw [Fintype.card_fin])
        · rw [prod_const, card_univ, Fintype.card_fin]
          exact pow_le_one₀ (norm_nonneg _) hg
    _ ≤ n.descFactorial k * ‖f‖ * ‖x‖ ^ (n - k) := by
        rw [mul_one]
        gcongr

/-- The diagonal of an `n`-linear map is a polynomial of degree `n`: its derivatives of order
greater than `n` vanish. -/
lemma iteratedFDeriv_comp_diagonal_eq_zero_of_lt {n k : ℕ} (f : E [×n]→L[𝕜] F) (h : n < k)
    (x : E) : iteratedFDeriv 𝕜 k (fun x ↦ f fun _ ↦ x) x = 0 :=
  norm_le_zero_iff.1 ((f.norm_iteratedFDeriv_comp_diagonal_le k x).trans_eq (by
    rw [Nat.descFactorial_eq_zero_iff_lt.2 h, Nat.cast_zero, zero_mul, zero_mul]))

/-- The diagonal of an `n`-linear map is homogeneous of degree `n`: its derivatives of order less
than `n` vanish at `0`. -/
lemma iteratedFDeriv_comp_diagonal_zero_of_lt {n k : ℕ} (f : E [×n]→L[𝕜] F) (h : k < n) :
    iteratedFDeriv 𝕜 k (fun x ↦ f fun _ ↦ x) 0 = 0 :=
  norm_le_zero_iff.1 ((f.norm_iteratedFDeriv_comp_diagonal_le k 0).trans_eq (by
    rw [norm_zero, zero_pow (Nat.sub_ne_zero_of_lt h), mul_zero]))

end ContinuousMultilinearMap

namespace FormalMultilinearSeries

/-- The partial sums of a formal multilinear series are polynomials, hence smooth. -/
lemma contDiff_partialSum (p : FormalMultilinearSeries 𝕜 E F) (m : ℕ) {n : WithTop ℕ∞} :
    ContDiff 𝕜 n (p.partialSum m) :=
  ContDiff.sum fun j _ ↦ (p j).contDiff.comp (contDiff_pi.2 fun _ ↦ contDiff_id)

/-- The `k`-th derivative of a partial sum is the sum of the `k`-th derivatives of its terms. -/
lemma iteratedFDeriv_partialSum (p : FormalMultilinearSeries 𝕜 E F) (m k : ℕ) (x : E) :
    iteratedFDeriv 𝕜 k (p.partialSum m) x =
      ∑ j ∈ range m, iteratedFDeriv 𝕜 k (fun x ↦ p j fun _ ↦ x) x :=
  iteratedFDeriv_fun_sum_apply fun j _ ↦
    ((p j).contDiff.comp (contDiff_pi.2 fun _ ↦ contDiff_id)).contDiffAt

/-- The `k`-th derivative of the partial sum `p.partialSum m` at `x` has norm at most
`∑ j < m, j.descFactorial k * ‖p j‖ * ‖x‖ ^ (j - k)`. -/
lemma norm_iteratedFDeriv_partialSum_le (p : FormalMultilinearSeries 𝕜 E F) (m k : ℕ) (x : E) :
    ‖iteratedFDeriv 𝕜 k (p.partialSum m) x‖ ≤
      ∑ j ∈ range m, j.descFactorial k * ‖p j‖ * ‖x‖ ^ (j - k) := by
  rw [iteratedFDeriv_partialSum]
  exact (norm_sum_le _ _).trans
    (sum_le_sum fun j _ ↦ (p j).norm_iteratedFDeriv_comp_diagonal_le k x)

/-- The partial sum `p.partialSum m` is a polynomial of degree less than `m`: its derivatives of
order at least `m` vanish. -/
lemma iteratedFDeriv_partialSum_eq_zero (p : FormalMultilinearSeries 𝕜 E F) {m k : ℕ}
    (h : m ≤ k) : iteratedFDeriv 𝕜 k (p.partialSum m) = 0 :=
  funext fun x ↦ by
    rw [iteratedFDeriv_partialSum]
    exact sum_eq_zero fun j hj ↦
      (p j).iteratedFDeriv_comp_diagonal_eq_zero_of_lt ((mem_range.1 hj).trans_le h) x

/-- At `0`, the `k`-th derivative of a partial sum containing the `k`-th term is the
symmetrization of that term. -/
lemma iteratedFDeriv_partialSum_zero_apply (p : FormalMultilinearSeries 𝕜 E F) {m k : ℕ}
    (hk : k < m) (v : Fin k → E) :
    iteratedFDeriv 𝕜 k (p.partialSum m) 0 v = ∑ σ : Perm (Fin k), p k fun i ↦ v (σ i) := by
  rw [iteratedFDeriv_partialSum, sum_eq_single_of_mem k (mem_range.2 hk) fun j _ hjk ↦ ?_]
  · exact (p k).iteratedFDeriv_comp_diagonal 0 v
  · rcases lt_or_gt_of_ne hjk with h | h
    · exact (p j).iteratedFDeriv_comp_diagonal_eq_zero_of_lt h 0
    · exact (p j).iteratedFDeriv_comp_diagonal_zero_of_lt h

/-- The top derivative of a partial sum is constant: at every point, the `m`-th derivative of
`p.partialSum (m + 1)` is the symmetrization of `p m`. -/
lemma iteratedFDeriv_partialSum_succ_apply (p : FormalMultilinearSeries 𝕜 E F) (m : ℕ) (x : E)
    (v : Fin m → E) :
    iteratedFDeriv 𝕜 m (p.partialSum (m + 1)) x v = ∑ σ : Perm (Fin m), p m fun i ↦ v (σ i) := by
  rw [iteratedFDeriv_partialSum,
    sum_eq_single_of_mem m (self_mem_range_succ m) fun j hj hjm ↦ ?_]
  · exact (p m).iteratedFDeriv_comp_diagonal x v
  · exact (p j).iteratedFDeriv_comp_diagonal_eq_zero_of_lt
      ((Nat.lt_succ_iff.1 (mem_range.1 hj)).lt_of_ne hjm) x

end FormalMultilinearSeries

/-- Averaging a symmetric `k`-linear map over the permutations of its arguments returns it. -/
lemma ContinuousMultilinearMap.sum_perm_inv_factorial_smul_apply [CharZero 𝕜] {k : ℕ}
    (f : E [×k]→L[𝕜] F) (hf : ∀ σ : Perm (Fin k), f.domDomCongr σ = f) (v : Fin k → E) :
    ∑ σ : Perm (Fin k), ((k ! : 𝕜)⁻¹ • f) (fun i ↦ v (σ i)) = f v := by
  have h (σ : Perm (Fin k)) : f (fun i ↦ v (σ i)) = f v := by
    simpa using DFunLike.congr_fun (hf σ) v
  simp only [smul_apply, h, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero), one_smul]

namespace FormalMultilinearSeries

/-- The Taylor polynomial of a jet has the jet as its derivatives at the base point: if `q k` is
symmetric and `k < m`, the `k`-th derivative at `0` of the partial sum of the Taylor coefficients
`(j !)⁻¹ • q j` is `q k`. -/
lemma iteratedFDeriv_partialSum_factorial_zero [CharZero 𝕜] (q : FormalMultilinearSeries 𝕜 E F)
    {m k : ℕ} (hk : k < m) (hq : ∀ σ : Perm (Fin k), (q k).domDomCongr σ = q k) :
    iteratedFDeriv 𝕜 k (partialSum (fun j ↦ (j ! : 𝕜)⁻¹ • q j) m) 0 = q k := by
  ext v
  exact (iteratedFDeriv_partialSum_zero_apply (fun j ↦ (j ! : 𝕜)⁻¹ • q j) hk v).trans
    (ContinuousMultilinearMap.sum_perm_inv_factorial_smul_apply (q k) hq v)

/-- The top derivative of the Taylor polynomial of order `m` of a jet is the `m`-th term of the
jet, at every point, when that term is symmetric. -/
lemma iteratedFDeriv_partialSum_factorial_succ [CharZero 𝕜] (q : FormalMultilinearSeries 𝕜 E F)
    (m : ℕ) (hq : ∀ σ : Perm (Fin m), (q m).domDomCongr σ = q m) (x : E) :
    iteratedFDeriv 𝕜 m (partialSum (fun j ↦ (j ! : 𝕜)⁻¹ • q j) (m + 1)) x = q m := by
  ext v
  exact (iteratedFDeriv_partialSum_succ_apply (fun j ↦ (j ! : 𝕜)⁻¹ • q j) m x v).trans
    (ContinuousMultilinearMap.sum_perm_inv_factorial_smul_apply (q m) hq v)

end FormalMultilinearSeries
