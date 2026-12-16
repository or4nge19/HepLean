/-
Copyright (c) 2026 OpenAI, Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Matteo Cipollina
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.FiniteType
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PhyslibAlpha.Mathematics.ForMathlib.Algebra.MvPolynomial.PDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Harmonic polynomials

This file develops the algebraic layer of spherical harmonics in any finite number `d = card σ`
of variables: the polynomial Laplacian `Δ = ∑ᵢ ∂ᵢ²`, the squared norm `|x|² = ∑ᵢ Xᵢ²`, the
angular-momentum derivations `Lᵢⱼ = Xᵢ ∂ⱼ − Xⱼ ∂ᵢ`, and the space `Hₙ = Pₙ ⊓ ker Δ` of harmonic
homogeneous polynomials of degree `n` inside the space `Pₙ` of homogeneous ones.

## i. Overview

Restricted to
the unit sphere, `Hₙ` is the space of spherical harmonics of degree `n`; this file stays purely
algebraic.

* `MvPolynomial.laplacian σ R`: the Laplacian `Δ = ∑ᵢ ∂ᵢ²`, an `R`-linear endomorphism.
* `MvPolynomial.normSq σ R`: the polynomial `|x|² = ∑ᵢ Xᵢ²`.
* `MvPolynomial.harmonicSubmodule σ R n`: `Hₙ = Pₙ ⊓ ker Δ`.
* `MvPolynomial.angularMomentum R i j`: the derivation `Lᵢⱼ = Xᵢ ∂ⱼ − Xⱼ ∂ᵢ`.

**Implementation notes**

The index type `σ` is any `Fintype` and the coefficients any commutative semiring: a commutative
ring for `Lᵢⱼ`, a `ℚ`-algebra for the decompositions, and a field of characteristic zero for the
dimension count. Surjectivity of `Δ (|x|² ·)` is proved by a strong induction on the degree that
peels off one harmonic component at a time.

## ii. Key results

Over any commutative semiring:
* `MvPolynomial.laplacian_normSq_mul`: `Δ (|x|² p) = |x|² Δ p + (4n + 2d) p` for `p ∈ Pₙ`, and
  its iterate `MvPolynomial.laplacian_normSq_pow_succ_mul`.
* `MvPolynomial.harmonicSubmodule_of_lt_two`: `Hₙ = Pₙ` for `n < 2`.

Over any commutative ring:
* `MvPolynomial.laplacian_angularMomentum`: each `Lᵢⱼ` commutes with `Δ`.
* `MvPolynomial.sum_angularMomentum_angularMomentum`: the **Casimir identity**
  `∑ᵢⱼ Lᵢⱼ² = 2 (|x|² Δ − E² − (d − 2) E)` with `E = ∑ᵢ Xᵢ ∂ᵢ`, and its eigenvalue
  `−2n(n + d − 2)` on `Hₙ`
  (`MvPolynomial.sum_angularMomentum_angularMomentum_of_mem_harmonicSubmodule`).
* `MvPolynomial.laplacian_aeval_mulVec`: `Δ` commutes with an orthogonal change of variables
  `p ↦ p (A x)`, so `Hₙ` is invariant under it
  (`MvPolynomial.aeval_mulVec_mem_harmonicSubmodule`).

Over a `ℚ`-algebra (so over every field of characteristic zero):
* `MvPolynomial.homogeneousSubmodule_le_map_laplacian_comp_mulLeft_normSq`: `Δ (|x|² ·)` maps
  `Pₙ` onto `Pₙ` (`d ≥ 1`).
* `MvPolynomial.homogeneousSubmodule_eq_harmonicSubmodule_sup`: the **Fischer decomposition**
  `Pₙ₊₂ = Hₙ₊₂ + |x|² Pₙ`, with disjoint summands by
  `MvPolynomial.disjoint_harmonicSubmodule_map_mulLeft_normSq`.
* `MvPolynomial.homogeneousSubmodule_le_map_laplacian`: `Δ : Pₙ₊₂ → Pₙ` is onto (`d ≥ 1`).
* `MvPolynomial.homogeneousSubmodule_le_iSup_normSq_pow_mul_harmonic`: every `p ∈ Pₙ` is a sum
  of `|x|^{2j} hⱼ` with `hⱼ ∈ H_{n−2j}`.

Over a field of characteristic zero:
* `MvPolynomial.finrank_harmonicSubmodule_add_finrank`:
  `dim Hₙ₊₂ + dim Pₙ = dim Pₙ₊₂` (`d ≥ 1`).
* `MvPolynomial.finrank_harmonicSubmodule`: `dim Hₗ = C(ℓ + n, n) − C(ℓ + n − 2, n)` for
  `d = n + 1 ≥ 2` variables; in one variable `Hₙ₊₂ = 0`
  (`MvPolynomial.finrank_harmonicSubmodule_add_two_of_card_eq_one`).

## iii. Table of contents

- A. Harmonic polynomials

## iv. References

* The harmonic polynomial material adapts OpenAI's `openai/math` at `fd4aeeb2`,
  `lean/OAI/Geometry/Relativity/CKS/HeatBase.lean`.
* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd ed., ch. 5.
* E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, ch. IV §2.
-/

/-!
## A. Harmonic polynomials
-/

@[expose] public section

namespace MvPolynomial

variable {σ R : Type*}

section Fintype

variable [Fintype σ] [CommSemiring R]

variable (σ R) in
/-- The Euclidean Laplacian `Δ = ∑ᵢ ∂ᵢ²` on polynomials: a sum of squares of the formal partial
derivatives, so it is `R`-linear but not a derivation. -/
noncomputable def laplacian : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ∑ i, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

variable (σ R) in
/-- The squared Euclidean norm `|x|² = ∑ᵢ Xᵢ²`, the polynomial whose powers are the radial
factors of the decomposition into harmonics. -/
noncomputable def normSq : MvPolynomial σ R := ∑ i, X i ^ 2

variable (σ R) in
/-- Harmonic homogeneous polynomials of degree `n`, `Hₙ = Pₙ ⊓ ker Δ`: the polynomial
models of the degree-`n` spherical harmonics. -/
noncomputable def harmonicSubmodule (n : ℕ) : Submodule R (MvPolynomial σ R) :=
  homogeneousSubmodule σ R n ⊓ LinearMap.ker (laplacian σ R)

end Fintype

variable (R) in
/-- The angular-momentum derivation `Lᵢⱼ = Xᵢ ∂ⱼ − Xⱼ ∂ᵢ`, the infinitesimal rotation in the
`(i, j)`-plane. It preserves degree and commutes with `Δ`. -/
noncomputable def angularMomentum [CommRing R] (i j : σ) :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  (X i : MvPolynomial σ R) • pderiv j - (X j : MvPolynomial σ R) • pderiv i

end MvPolynomial

end

public section

namespace MvPolynomial

variable {σ R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- Formal partial derivatives commute (**Schwarz's theorem** for polynomials): by induction
through `p * Xₖ`, where the Leibniz rule leaves the symmetric `∂ᵢXₖ ∂ⱼp + ∂ⱼXₖ ∂ᵢp`. -/
lemma pderiv_pderiv_comm (i j : σ) (p : MvPolynomial σ R) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, Pi.single_apply, hp]
    by_cases hi : k = i <;> by_cases hj : k = j <;> subst_vars <;> simp_all <;> ring

variable [Fintype σ]

/-- The defining sum of composites `∂ᵢ ∘ ∂ᵢ`, evaluated pointwise. -/
lemma laplacian_apply (p : MvPolynomial σ R) :
    laplacian σ R p = ∑ i, pderiv i (pderiv i p) := by
  simp [laplacian]

/-- Membership in `Hₙ` splits into its two defining conditions, as for
`mem_homogeneousSubmodule`. -/
@[simp]
lemma mem_harmonicSubmodule {n : ℕ} {p : MvPolynomial σ R} :
    p ∈ harmonicSubmodule σ R n ↔ p.IsHomogeneous n ∧ laplacian σ R p = 0 :=
  Iff.rfl

/-- `|x|²` is a quadratic form: a sum of the degree-two monomials `Xᵢ²`. -/
lemma isHomogeneous_normSq : (normSq σ R).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2

/-- `Δ` lowers the degree by two. For `n < 2` the target degree `n - 2 = 0` is truncated, and
`Δ p = 0` (`harmonicSubmodule_of_lt_two`). -/
lemma IsHomogeneous.laplacian {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) :
    (laplacian σ R p).IsHomogeneous (n - 2) := by
  rw [laplacian_apply]
  exact IsHomogeneous.sum _ _ _ fun i _ => by simpa [Nat.sub_sub] using hp.pderiv.pderiv (i := i)

/-- `Δ` commutes with every `∂ᵢ`, by `pderiv_pderiv_comm`. -/
lemma laplacian_pderiv (i : σ) (p : MvPolynomial σ R) :
    laplacian σ R (pderiv i p) = pderiv i (laplacian σ R p) := by
  simp only [laplacian_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [pderiv_pderiv_comm j i p, pderiv_pderiv_comm j i]

/-- The commutator `[Δ, Xᵢ] = 2 ∂ᵢ`. -/
lemma laplacian_X_mul (i : σ) (p : MvPolynomial σ R) :
    laplacian σ R (X i * p) = X i * laplacian σ R p + 2 * pderiv i p := by
  classical
  have h : ∀ j, pderiv j (pderiv j (X i * p)) =
      X i * pderiv j (pderiv j p) + if i = j then 2 * pderiv i p else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp only [pderiv_mul, pderiv_X_self, map_add, one_mul, ↓reduceIte]
      ring
    · simp [pderiv_X_of_ne hij, hij]
  simp only [laplacian_apply, h, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- `Δ (|x|² p) = |x|² Δ p + (4 n + 2 d) p` for `p ∈ Pₙ`: expand `|x|² p = ∑ᵢ Xᵢ (Xᵢ p)` with
`laplacian_X_mul` and close with **Euler's identity** `∑ᵢ Xᵢ ∂ᵢ p = n p`. -/
lemma laplacian_normSq_mul {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) :
    laplacian σ R (normSq σ R * p) =
      normSq σ R * laplacian σ R p + (4 * n + 2 * Fintype.card σ : R) • p := by
  have h : ∀ i, laplacian σ R (X i * (X i * p)) =
      X i ^ 2 * laplacian σ R p + 4 * (X i * pderiv i p) + 2 * p := by
    intro i
    rw [laplacian_X_mul, laplacian_X_mul, pderiv_mul, pderiv_X_self]
    ring
  have hsq : normSq σ R * p = ∑ i, X i * (X i * p) := by
    simp only [normSq, Finset.sum_mul, pow_two, mul_assoc]
  rw [hsq, map_sum]
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp.sum_X_mul_pderiv,
    Finset.sum_const, Finset.card_univ, normSq]
  simp only [smul_eq_C_mul, nsmul_eq_mul, map_add, map_mul, map_natCast, map_ofNat]
  ring

/-- Iterating `laplacian_normSq_mul`:
`Δ (|x|^{2(j+1)} p) = |x|^{2(j+1)} Δ p + (2j + 2)(2l + 2j + d) |x|^{2j} p` for `p ∈ Pₗ`. On
`Hₗ`, `Δ` sends `|x|^{2(j+1)} h` to a scalar multiple of `|x|^{2j} h`, by a unit over a
`ℚ`-algebra when `d ≥ 1`. -/
lemma laplacian_normSq_pow_succ_mul {l : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous l)
    (j : ℕ) :
    laplacian σ R (normSq σ R ^ (j + 1) * p) =
      normSq σ R ^ (j + 1) * laplacian σ R p +
        ((2 * j + 2) * (2 * l + 2 * j + Fintype.card σ) : R) • (normSq σ R ^ j * p) := by
  induction j with
  | zero =>
    rw [zero_add, pow_one, laplacian_normSq_mul hp, pow_zero, one_mul]
    congr 2
    push_cast
    ring
  | succ j ih =>
    have hj : (normSq σ R ^ (j + 1) * p).IsHomogeneous (2 * (j + 1) + l) :=
      (isHomogeneous_normSq.pow (j + 1)).mul hp
    rw [pow_succ', mul_assoc, laplacian_normSq_mul hj, ih]
    simp only [smul_eq_C_mul, map_add, map_mul, map_natCast, map_ofNat]
    push_cast
    ring

/-- In degrees `0` and `1` every homogeneous polynomial is harmonic: its first partial
derivatives are constants. -/
lemma harmonicSubmodule_of_lt_two {n : ℕ} (hn : n < 2) :
    harmonicSubmodule σ R n = homogeneousSubmodule σ R n := by
  refine inf_eq_left.2 fun p (hp : p.IsHomogeneous n) => ?_
  rw [LinearMap.mem_ker, laplacian_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hd : (pderiv i p).IsHomogeneous 0 := by
    simpa [show n - 1 = 0 by omega] using hp.pderiv (i := i)
  rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous σ).2 hd), pderiv_C]

end CommSemiring

section CommRing

variable [CommRing R]

/-- The `Derivation` difference defining `Lᵢⱼ`, evaluated pointwise (`rfl`). -/
lemma angularMomentum_apply (i j : σ) (p : MvPolynomial σ R) :
    angularMomentum R i j p = X i * pderiv j p - X j * pderiv i p :=
  rfl

/-- `Lᵢⱼ` preserves the degree: `Xᵢ ∂ⱼ` lowers it by one and raises it by one. -/
lemma IsHomogeneous.angularMomentum {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n)
    (i j : σ) : (angularMomentum R i j p).IsHomogeneous n := by
  have h : ∀ k l : σ, (X k * pderiv l p).IsHomogeneous n := by
    intro k l
    rcases n with _ | n
    · rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous σ).2 hp), pderiv_C,
        mul_zero]
      exact isHomogeneous_zero _ _ _
    · simpa [add_comm] using (isHomogeneous_X R k).mul (hp.pderiv (i := l))
  exact (h i j).sub (h j i)

variable [Fintype σ]

/-- `Lᵢⱼ` commutes with `Δ`: the Laplacian is rotation invariant. -/
lemma laplacian_angularMomentum (i j : σ) (p : MvPolynomial σ R) :
    laplacian σ R (angularMomentum R i j p) = angularMomentum R i j (laplacian σ R p) := by
  rw [angularMomentum_apply, map_sub, laplacian_X_mul, laplacian_X_mul, laplacian_pderiv,
    laplacian_pderiv, angularMomentum_apply, pderiv_pderiv_comm i j p]
  ring

/-- **Casimir identity**: `∑ᵢⱼ Lᵢⱼ² = 2 (|x|² Δ − E² − (d − 2) E)` with the Euler operator
`E = ∑ᵢ Xᵢ ∂ᵢ`. The sum runs over ordered pairs (`Lᵢᵢ = 0`), whence the factor `2`. Expand
`Lᵢⱼ²` termwise; the mixed terms `Xᵢ Xⱼ ∂ᵢ ∂ⱼ` assemble into `E² − E`. -/
lemma sum_angularMomentum_angularMomentum (p : MvPolynomial σ R) :
    ∑ i, ∑ j, angularMomentum R i j (angularMomentum R i j p) =
      2 * (normSq σ R * laplacian σ R p - ∑ i, X i * pderiv i (∑ j, X j * pderiv j p)
        - ((Fintype.card σ : R) - 2) • ∑ i, X i * pderiv i p) := by
  classical
  have hL : ∀ i j, angularMomentum R i j (angularMomentum R i j p) =
      (X i ^ 2 * pderiv j (pderiv j p) + X j ^ 2 * pderiv i (pderiv i p))
        - (X i * pderiv i p + X j * pderiv j p) - 2 * (X i * X j * pderiv i (pderiv j p))
        + 2 * (if i = j then X i * pderiv i p else 0) := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [angularMomentum_apply, sub_self, map_zero, ↓reduceIte]
      ring
    · simp only [angularMomentum_apply, map_sub, Derivation.leibniz, pderiv_X_self,
        pderiv_X_of_ne h, pderiv_X_of_ne (Ne.symm h), smul_eq_mul, ite_eq_right h]
      rw [pderiv_pderiv_comm j i p]
      ring
  have hE : ∀ i, X i * pderiv i (∑ j, X j * pderiv j p) =
      X i * pderiv i p + ∑ j, X i * X j * pderiv i (pderiv j p) := by
    intro i
    simp only [map_sum, Derivation.leibniz, pderiv_X, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [mul_add, add_comm, Finset.mul_sum]
    simp only [mul_assoc]
  have hA : ∑ i, ∑ j, X i ^ 2 * pderiv j (pderiv j p) = normSq σ R * laplacian σ R p := by
    rw [normSq, laplacian_apply, Finset.sum_mul_sum]
  have hA' : ∑ i, ∑ j, X j ^ 2 * pderiv i (pderiv i p) = normSq σ R * laplacian σ R p := by
    rw [Finset.sum_comm, hA]
  have hB : ∑ i : σ, ∑ _j : σ, X i * pderiv i p =
      (Fintype.card σ : MvPolynomial σ R) * ∑ i, X i * pderiv i p := by
    simp [Finset.mul_sum]
  have hB' : ∑ _i : σ, ∑ j : σ, X j * pderiv j p =
      (Fintype.card σ : MvPolynomial σ R) * ∑ i, X i * pderiv i p := by
    simp
  have hC : ∑ i, ∑ j, 2 * (X i * X j * pderiv i (pderiv j p)) =
      2 * (∑ i, X i * pderiv i (∑ j, X j * pderiv j p) - ∑ i, X i * pderiv i p) := by
    simp only [hE, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hD : ∑ i, ∑ j, 2 * (if i = j then X i * pderiv i p else 0) =
      2 * ∑ i, X i * pderiv i p := by
    simp [← Finset.mul_sum]
  simp only [hL, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hA, hA', hB, hB', hC, hD]
  simp only [smul_eq_C_mul, map_sub, map_natCast, map_ofNat]
  ring

/-- On `Hₙ` the Casimir `∑ᵢⱼ Lᵢⱼ²` acts by `−2n(n + d − 2)`, twice the classical
spherical-harmonic eigenvalue `−n(n + d − 2)` since ordered pairs count each plane twice: put
`Δ p = 0` and **Euler's identity** `E p = n p` into `sum_angularMomentum_angularMomentum`. -/
lemma sum_angularMomentum_angularMomentum_of_mem_harmonicSubmodule {n : ℕ}
    {p : MvPolynomial σ R} (hp : p ∈ harmonicSubmodule σ R n) :
    ∑ i, ∑ j, angularMomentum R i j (angularMomentum R i j p) =
      (-(2 * (n : R) * ((n : R) + Fintype.card σ - 2))) • p := by
  obtain ⟨hh, hΔ⟩ := mem_harmonicSubmodule.1 hp
  rw [sum_angularMomentum_angularMomentum, hΔ, hh.sum_X_mul_pderiv]
  simp only [map_nsmul, mul_smul_comm, ← Finset.smul_sum, hh.sum_X_mul_pderiv]
  simp only [smul_eq_C_mul, nsmul_eq_mul, map_neg, map_sub, map_mul, map_add, map_natCast,
    map_ofNat]
  ring

end CommRing

section Orthogonal

open Matrix

variable [Fintype σ] [DecidableEq σ] [CommRing R] {A : Matrix σ σ R}

/-- The `i`-th coordinate `∑ⱼ Aᵢⱼ Xⱼ` of the linear substitution `x ↦ A x` has constant
partial derivatives `∂ₖ = Aᵢₖ`. -/
lemma pderiv_mulVec_X (i k : σ) :
    pderiv k ((A.map C *ᵥ X) i : MvPolynomial σ R) = C (A i k) := by
  simp [mulVec, dotProduct, pderiv_X, Pi.single_apply]

omit [DecidableEq σ] in
/-- The substitution `aeval (A.map C *ᵥ X)` is the polynomial `x ↦ p (A x)`. -/
lemma eval_aeval_mulVec (x : σ → R) (p : MvPolynomial σ R) :
    eval x (aeval (A.map C *ᵥ X) p) = eval (A *ᵥ x) p := by
  change aeval x (aeval (A.map C *ᵥ X) p) = aeval (A *ᵥ x) p
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1
  ext i
  simp [mulVec, dotProduct]

/-- Rotation invariance of the Laplacian: for `A` orthogonal, `Δ (p ∘ A) = (Δ p) ∘ A`. The
chain rule (`pderiv_aeval`) gives `∑ₖ ∂ₖ² (p ∘ A) = ∑ᵢⱼ (∂ᵢ∂ⱼ p ∘ A) ∑ₖ Aⱼₖ Aᵢₖ`, and
`A Aᵀ = 1` keeps the diagonal. -/
lemma laplacian_aeval_mulVec (hA : A ∈ orthogonalGroup σ R) (p : MvPolynomial σ R) :
    laplacian σ R (aeval (A.map C *ᵥ X) p) = aeval (A.map C *ᵥ X) (laplacian σ R p) := by
  have h1 : ∀ (q : MvPolynomial σ R) k, pderiv k (aeval (A.map C *ᵥ X) q) =
      ∑ i, aeval (A.map C *ᵥ X) (pderiv i q) * C (A i k) := by
    intro q k
    simp only [pderiv_aeval, pderiv_mulVec_X]
  have hAA : ∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun ((mem_orthogonalGroup_iff σ R).1 hA) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  rw [laplacian_apply, laplacian_apply, map_sum]
  simp only [h1, map_sum, pderiv_C, mul_zero, smul_eq_mul, Derivation.leibniz, zero_add,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have h2 : ∀ i, ∑ k, C (A j k) * (aeval (A.map C *ᵥ X) (pderiv i (pderiv j p)) * C (A i k)) =
      aeval (A.map C *ᵥ X) (pderiv i (pderiv j p)) * C (∑ k, A j k * A i k) := by
    intro i
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
  simp [h2, hAA]

/-- `Hₙ` is invariant under orthogonal changes of variables: `p ∘ A` stays homogeneous of
degree `n` (`IsHomogeneous.aeval` with linear coordinates) and harmonic
(`laplacian_aeval_mulVec`). -/
lemma aeval_mulVec_mem_harmonicSubmodule (hA : A ∈ orthogonalGroup σ R) {n : ℕ}
    {p : MvPolynomial σ R} (hp : p ∈ harmonicSubmodule σ R n) :
    aeval (A.map C *ᵥ X) p ∈ harmonicSubmodule σ R n := by
  obtain ⟨hh, hΔ⟩ := mem_harmonicSubmodule.1 hp
  refine mem_harmonicSubmodule.2 ⟨?_, by rw [laplacian_aeval_mulVec hA, hΔ, map_zero]⟩
  have hg : ∀ i, ((A.map C *ᵥ X) i : MvPolynomial σ R).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => by simpa using isHomogeneous_C_mul_X (A i j) j
  simpa using hh.aeval _ hg

end Orthogonal

/-- Over a Noetherian ring `Hₙ` is a finite module, as a submodule of the finite module `Pₙ`. -/
instance instFiniteHarmonicSubmodule [Fintype σ] [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    Module.Finite R (harmonicSubmodule σ R n) :=
  Module.Finite.iff_fg.2 ((homogeneousSubmodule_fg σ R n).of_le inf_le_left)

section Rat

variable [Fintype σ] [CommRing R] [Algebra ℚ R]

/-- `Δ (|x|² ·)` maps `Pₙ` onto `Pₙ` (`d ≥ 1`, `R` a `ℚ`-algebra). Strong induction on `n`,
for every `k` at once: `Δ (|x|^{2(k+1)} ·)` maps `Pₙ` onto `|x|^{2k} Pₙ`. Split `p ∈ Pₙ` as
`h + |x|² q₀` with `h ∈ Hₙ` (case `k = 0` in degree `n - 2`); `laplacian_normSq_pow_succ_mul`
inverts the harmonic part by the unit `(2k + 2)(2n + 2k + d)`, and case `k + 1` in degree
`n - 2` inverts the radial part. Over `ℤ` it fails: `Δ (|x|² · 1) = 2d`. -/
lemma homogeneousSubmodule_le_map_laplacian_comp_mulLeft_normSq [Nonempty σ] (n : ℕ) :
    homogeneousSubmodule σ R n ≤
      (homogeneousSubmodule σ R n).map (laplacian σ R ∘ₗ LinearMap.mulLeft R (normSq σ R)) := by
  have hd := Fintype.card_pos (α := σ)
  -- the harmonic part is inverted by a unit scalar
  have harm : ∀ n k, ∀ h ∈ harmonicSubmodule σ R n, ∃ q ∈ homogeneousSubmodule σ R n,
      laplacian σ R (normSq σ R ^ (k + 1) * q) = normSq σ R ^ k * h := by
    intro n k h hh
    obtain ⟨hh, hΔ⟩ := mem_harmonicSubmodule.1 hh
    have hc : IsUnit ((2 * k + 2) * (2 * n + 2 * k + Fintype.card σ) : R) := by
      have hq : (((2 * k + 2) * (2 * n + 2 * k + Fintype.card σ) : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      have hu := hq.isUnit.map (algebraMap ℚ R)
      rw [map_natCast] at hu
      exact_mod_cast hu
    refine ⟨_, Submodule.smul_mem _ (↑hc.unit⁻¹ : R) hh, ?_⟩
    rw [mul_smul_comm, map_smul, laplacian_normSq_pow_succ_mul hh, hΔ, mul_zero, zero_add,
      smul_smul, hc.val_inv_mul, one_smul]
  have key : ∀ n k, ∀ p ∈ homogeneousSubmodule σ R n, ∃ q ∈ homogeneousSubmodule σ R n,
      laplacian σ R (normSq σ R ^ (k + 1) * q) = normSq σ R ^ k * p := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k p hp
      rcases lt_or_ge n 2 with hn | hn
      · have hh : p ∈ harmonicSubmodule σ R n := by rwa [harmonicSubmodule_of_lt_two hn]
        exact harm n k p hh
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have hΔp : laplacian σ R p ∈ homogeneousSubmodule σ R m := by
          simpa using (show p.IsHomogeneous (m + 2) from hp).laplacian
        obtain ⟨q₀, hq₀, hq₀Δ⟩ := ih m (by omega) 0 _ hΔp
        rw [zero_add, pow_one, pow_zero, one_mul] at hq₀Δ
        obtain ⟨q₁, hq₁, hq₁Δ⟩ := ih m (by omega) (k + 1) q₀ hq₀
        have hr : normSq σ R * q₀ ∈ homogeneousSubmodule σ R (m + 2) := by
          simpa [add_comm] using isHomogeneous_normSq.mul (show q₀.IsHomogeneous m from hq₀)
        have hh : p - normSq σ R * q₀ ∈ harmonicSubmodule σ R (m + 2) :=
          mem_harmonicSubmodule.2 ⟨Submodule.sub_mem _ hp hr, by rw [map_sub, hq₀Δ, sub_self]⟩
        obtain ⟨q₂, hq₂, hq₂Δ⟩ := harm _ k _ hh
        refine ⟨q₂ + normSq σ R * q₁, Submodule.add_mem _ hq₂ ?_, ?_⟩
        · simpa [add_comm] using isHomogeneous_normSq.mul (show q₁.IsHomogeneous m from hq₁)
        · rw [mul_add, map_add, hq₂Δ, ← mul_assoc, ← pow_succ, hq₁Δ, pow_succ,
            mul_assoc, ← mul_add, sub_add_cancel]
  intro p hp
  obtain ⟨q, hq, hqΔ⟩ := key n 0 p hp
  exact ⟨q, hq, by simpa using hqΔ⟩

/-- Fischer decomposition: `Pₙ₊₂ = Hₙ₊₂ + |x|² Pₙ`, with disjoint summands by
`MvPolynomial.disjoint_harmonicSubmodule_map_mulLeft_normSq`. Subtract from `p` a preimage
`|x|² q` of `Δ p` under `Δ (|x|² ·)`; for `d = 0`, `Δ = 0` and `Pₙ₊₂ = Hₙ₊₂`. -/
lemma homogeneousSubmodule_eq_harmonicSubmodule_sup (n : ℕ) :
    homogeneousSubmodule σ R (n + 2) =
      harmonicSubmodule σ R (n + 2) ⊔
        (homogeneousSubmodule σ R n).map (LinearMap.mulLeft R (normSq σ R)) := by
  refine le_antisymm (fun p hp => ?_) (sup_le inf_le_left ?_)
  · rcases isEmpty_or_nonempty σ with hσ | hσ
    · exact Submodule.mem_sup_left (mem_harmonicSubmodule.2 ⟨hp, by simp [laplacian_apply]⟩)
    · have hΔp : laplacian σ R p ∈ homogeneousSubmodule σ R n := by
        simpa using (show p.IsHomogeneous (n + 2) from hp).laplacian
      obtain ⟨q, hq, hqΔ⟩ := homogeneousSubmodule_le_map_laplacian_comp_mulLeft_normSq n hΔp
      have hr : normSq σ R * q ∈ homogeneousSubmodule σ R (n + 2) := by
        simpa [add_comm] using isHomogeneous_normSq.mul (show q.IsHomogeneous n from hq)
      refine Submodule.mem_sup.2 ⟨p - normSq σ R * q, mem_harmonicSubmodule.2
        ⟨Submodule.sub_mem _ hp hr, ?_⟩, normSq σ R * q, ⟨q, hq, rfl⟩, sub_add_cancel _ _⟩
      rw [map_sub, ← hqΔ, LinearMap.comp_apply, LinearMap.mulLeft_apply, sub_self]
  · rintro _ ⟨q, hq, rfl⟩
    simpa [add_comm] using isHomogeneous_normSq.mul (show q.IsHomogeneous n from hq)

/-- `Δ : Pₙ₊₂ → Pₙ` is onto when `d ≥ 1`, already on `|x|² Pₙ`
(`homogeneousSubmodule_le_map_laplacian_comp_mulLeft_normSq`). -/
lemma homogeneousSubmodule_le_map_laplacian [Nonempty σ] (n : ℕ) :
    homogeneousSubmodule σ R n ≤ (homogeneousSubmodule σ R (n + 2)).map (laplacian σ R) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := homogeneousSubmodule_le_map_laplacian_comp_mulLeft_normSq n hp
  exact ⟨normSq σ R * q, by
    simpa [add_comm] using isHomogeneous_normSq.mul (show q.IsHomogeneous n from hq), rfl⟩

/-- Every homogeneous polynomial of degree `n` is a sum of `|x|^{2j} hⱼ`, `hⱼ ∈ H_{n−2j}`,
`j ≤ n / 2`: iterate the Fischer decomposition `homogeneousSubmodule_eq_harmonicSubmodule_sup`.
Over `ℝ` this is the expansion of a polynomial restricted to the sphere into spherical
harmonics. -/
lemma homogeneousSubmodule_le_iSup_normSq_pow_mul_harmonic (n : ℕ) :
    homogeneousSubmodule σ R n ≤
      ⨆ j ∈ Finset.range (n / 2 + 1),
        (harmonicSubmodule σ R (n - 2 * j)).map (LinearMap.mulLeft R (normSq σ R ^ j)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    have base : ∀ m, harmonicSubmodule σ R m ≤ ⨆ j ∈ Finset.range (m / 2 + 1),
        (harmonicSubmodule σ R (m - 2 * j)).map (LinearMap.mulLeft R (normSq σ R ^ j)) := by
      intro m h hh
      refine (le_iSup₂ (f := fun j (_ : j ∈ Finset.range (m / 2 + 1)) =>
        (harmonicSubmodule σ R (m - 2 * j)).map (LinearMap.mulLeft R (normSq σ R ^ j))) 0
          (by simp)) ⟨h, by simpa using hh, by simp⟩
    rcases lt_or_ge n 2 with hn | hn
    · exact base n (by rwa [harmonicSubmodule_of_lt_two hn])
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [homogeneousSubmodule_eq_harmonicSubmodule_sup] at hp
      obtain ⟨h, hh, _, ⟨q, hq, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hp
      refine Submodule.add_mem _ (base _ hh) ?_
      have hshift : ⨆ j ∈ Finset.range (m / 2 + 1),
          (harmonicSubmodule σ R (m - 2 * j)).map (LinearMap.mulLeft R (normSq σ R ^ j)) ≤
            (⨆ j ∈ Finset.range ((m + 2) / 2 + 1), (harmonicSubmodule σ R (m + 2 - 2 * j)).map
              (LinearMap.mulLeft R (normSq σ R ^ j))).comap
                (LinearMap.mulLeft R (normSq σ R)) := by
        refine iSup₂_le fun j hj => ?_
        rintro _ ⟨g, hg, rfl⟩
        refine (le_iSup₂ (f := fun j (_ : j ∈ Finset.range ((m + 2) / 2 + 1)) =>
          (harmonicSubmodule σ R (m + 2 - 2 * j)).map
            (LinearMap.mulLeft R (normSq σ R ^ j))) (j + 1) ?_) ⟨g, ?_, ?_⟩
        · simp only [Finset.mem_range] at hj ⊢
          omega
        · rwa [show m + 2 - 2 * (j + 1) = m - 2 * j by omega]
        · simp [pow_succ']
      exact hshift (ih m (by omega) hq)

/-- The Laplacian maps the degree-`n + 2` component onto degree `n`. -/
lemma map_laplacian_homogeneousSubmodule [Nonempty σ] (n : ℕ) :
    (homogeneousSubmodule σ R (n + 2)).map (laplacian σ R) = homogeneousSubmodule σ R n := by
  refine le_antisymm ?_ (homogeneousSubmodule_le_map_laplacian n)
  rintro _ ⟨p, hp, rfl⟩
  simpa using (show p.IsHomogeneous (n + 2) from hp).laplacian

/-- Direct Fischer decomposition: a harmonic polynomial divisible by `|x|²` with a
homogeneous quotient vanishes. On each finite module `Pₙ`, the surjective endomorphism
`Δ (|x|² ·)` is injective by the Orzech property of commutative rings. -/
lemma disjoint_harmonicSubmodule_map_mulLeft_normSq (n : ℕ) :
    Disjoint (harmonicSubmodule σ R (n + 2))
      ((homogeneousSubmodule σ R n).map (LinearMap.mulLeft R (normSq σ R))) := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · rw [Submodule.disjoint_def]
    rintro _ - ⟨q, hq, rfl⟩
    have : (normSq σ R) = 0 := by simp [normSq]
    simp [this]
  · rw [Submodule.disjoint_def]
    rintro _ hh ⟨q, hq, rfl⟩
    -- Δ(|x|² ·) restricted to Pₙ is a surjective endomorphism of a f.g. module, hence injective
    have : Module.Finite R (homogeneousSubmodule σ R n) :=
      Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ _)
    let f : homogeneousSubmodule σ R n →ₗ[R] homogeneousSubmodule σ R n :=
      (laplacian σ R ∘ₗ LinearMap.mulLeft R (normSq σ R)).restrict fun p hp => by
        have := (isHomogeneous_normSq (σ := σ) (R := R)).mul
          (show p.IsHomogeneous n from hp)
        simpa [add_comm] using (show (normSq σ R * p).IsHomogeneous (n + 2) by
          simpa [add_comm] using this).laplacian
    have hs : Function.Surjective f := fun y => by
      obtain ⟨x, hx, hxy⟩ := homogeneousSubmodule_le_map_laplacian_comp_mulLeft_normSq n y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    have hi := OrzechProperty.injective_of_surjective_endomorphism f hs
    have h0 : f ⟨q, hq⟩ = 0 := Subtype.ext (by
      simpa [f, LinearMap.restrict_apply] using (mem_harmonicSubmodule.1 hh).2)
    have : (⟨q, hq⟩ : homogeneousSubmodule σ R n) = 0 := hi (h0.trans (map_zero f).symm)
    simp [show q = 0 from congrArg Subtype.val this]

/-- Multiplication by `|x|²` followed by the Laplacian maps `Pₙ` onto itself. -/
lemma map_laplacian_comp_mulLeft_normSq_homogeneousSubmodule [Nonempty σ] (n : ℕ) :
    (homogeneousSubmodule σ R n).map
      (laplacian σ R ∘ₗ LinearMap.mulLeft R (normSq σ R)) = homogeneousSubmodule σ R n := by
  refine le_antisymm ?_ (homogeneousSubmodule_le_map_laplacian_comp_mulLeft_normSq n)
  rintro _ ⟨p, hp, rfl⟩
  have h := (isHomogeneous_normSq (σ := σ) (R := R)).mul
    (show p.IsHomogeneous n from hp)
  simpa [add_comm] using h.laplacian

/-- Iterated Fischer decomposition as an equality of submodules. The reverse inclusion
uses homogeneity of each radial power times its harmonic component. -/
lemma homogeneousSubmodule_eq_iSup_normSq_pow_mul_harmonic (n : ℕ) :
    homogeneousSubmodule σ R n = ⨆ j ∈ Finset.range (n / 2 + 1),
      (harmonicSubmodule σ R (n - 2 * j)).map (LinearMap.mulLeft R (normSq σ R ^ j)) := by
  refine le_antisymm (homogeneousSubmodule_le_iSup_normSq_pow_mul_harmonic n) ?_
  refine iSup₂_le fun j hj => ?_
  rintro _ ⟨p, hp, rfl⟩
  have hjn : 2 * j ≤ n := by simp only [Finset.mem_range] at hj; omega
  have h := ((isHomogeneous_normSq (σ := σ) (R := R)).pow j).mul
    (mem_harmonicSubmodule.1 hp).1
  simpa [Nat.add_sub_of_le hjn] using h

end Rat

section Field

variable [Fintype σ] {K : Type*} [Field K] [CharZero K]

/-- Dimension count `dim Hₙ₊₂ + dim Pₙ = dim Pₙ₊₂` for `d ≥ 1`: rank–nullity for
`Δ : Pₙ₊₂ → Pₙ`, which is onto (`homogeneousSubmodule_le_map_laplacian`) with kernel `Hₙ₊₂`. -/
lemma finrank_harmonicSubmodule_add_finrank [Nonempty σ] (n : ℕ) :
    Module.finrank K (harmonicSubmodule σ K (n + 2)) +
        Module.finrank K (homogeneousSubmodule σ K n) =
      Module.finrank K (homogeneousSubmodule σ K (n + 2)) := by
  have : FiniteDimensional K (homogeneousSubmodule σ K (n + 2)) :=
    Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ _)
  let f := (laplacian σ K).restrict (p := homogeneousSubmodule σ K (n + 2))
    (q := homogeneousSubmodule σ K n) fun p hp => by
      simpa using (show p.IsHomogeneous (n + 2) from hp).laplacian
  have hf : LinearMap.range f = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ?_
    obtain ⟨x, hx, hxy⟩ := homogeneousSubmodule_le_map_laplacian n y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hk : Module.finrank K (LinearMap.ker f) =
      Module.finrank K (harmonicSubmodule σ K (n + 2)) := by
    rw [LinearMap.ker_restrict, (Submodule.equivSubtypeMap _ _).finrank_eq,
      Submodule.map_comap_subtype]
    rfl
  rw [← f.finrank_range_add_finrank_ker, hf, finrank_top, hk, add_comm]

/-- Dimension of the spherical harmonics of degree `ℓ` in `d = n + 1 ≥ 2` variables:
`dim Hₗ = C(ℓ + n, n) − C(ℓ + n − 2, n)`, that is `dim Pₗ − dim Pₗ₋₂`
(`finrank_harmonicSubmodule_add_finrank`, `finrank_homogeneousSubmodule`). For `ℓ < 2` the
subtracted binomial is `0`, matching `Hₗ = Pₗ`. The hypothesis `n ≠ 0` is needed: in one variable
`H₀` is the line of constants, while the formula gives `1 − 1 = 0`. -/
lemma finrank_harmonicSubmodule {n : ℕ} (hσ : Fintype.card σ = n + 1) (hn : n ≠ 0) (ℓ : ℕ) :
    Module.finrank K (harmonicSubmodule σ K ℓ) = (ℓ + n).choose n - (ℓ + n - 2).choose n := by
  have : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  rcases lt_or_ge ℓ 2 with hℓ | hℓ
  · rw [harmonicSubmodule_of_lt_two hℓ, finrank_homogeneousSubmodule, hσ,
      Nat.choose_eq_zero_of_lt (by omega : ℓ + n - 2 < n), Nat.sub_zero,
      show n + 1 + ℓ - 1 = ℓ + n by omega, Nat.choose_symm_add]
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
    have h := finrank_harmonicSubmodule_add_finrank (σ := σ) (K := K) m
    rw [finrank_homogeneousSubmodule, finrank_homogeneousSubmodule, hσ,
      show n + 1 + m - 1 = m + n by omega, show n + 1 + (m + 2) - 1 = m + 2 + n by omega,
      Nat.choose_symm_add, Nat.choose_symm_add] at h
    rw [show m + 2 + n - 2 = m + n by omega]
    omega

/-- In one variable there are no harmonic polynomials of degree `n + 2`: `Δ = ∂²` maps the line
`Pₙ₊₂` onto the line `Pₙ` (`finrank_harmonicSubmodule_add_finrank`), so only `H₀` and `H₁` are
nonzero. -/
lemma finrank_harmonicSubmodule_add_two_of_card_eq_one (hσ : Fintype.card σ = 1) (n : ℕ) :
    Module.finrank K (harmonicSubmodule σ K (n + 2)) = 0 := by
  have : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have h := finrank_harmonicSubmodule_add_finrank (σ := σ) (K := K) n
  rw [finrank_homogeneousSubmodule, finrank_homogeneousSubmodule, hσ,
    show 1 + n - 1 = n by omega, show 1 + (n + 2) - 1 = n + 2 by omega, Nat.choose_self,
    Nat.choose_self] at h
  omega

end Field

end MvPolynomial

end
