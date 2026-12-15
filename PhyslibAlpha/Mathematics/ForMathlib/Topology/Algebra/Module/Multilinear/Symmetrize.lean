/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Polarization

/-!
# Symmetric continuous multilinear maps

Symmetry is invariance under reindexing.

## i. Overview

It is preserved by linear combinations and
postcomposition with a continuous linear map. Averaging over permutations fixes a
symmetric map whenever the order of the permutation group is invertible. Forgetting
continuity recovers the algebraic symmetrization on `Fin n`.

## ii. Key results

* `IsSymmetric`
* `_root_.ContinuousLinearMap.compContinuousMultilinearMap_symmetrize`
* `isSymmetric_of_symmetrize_eq_self`
* `toMultilinearMap_symmetrize`

## iii. Table of contents

- A. Symmetric continuous multilinear maps

## iv. References

* `Mathlib.Data.Fintype.Perm`
* `Mathlib.GroupTheory.Perm.Basic`
* `Mathlib.Topology.Algebra.Module.Multilinear.Basic`
-/

/-!
## A. Symmetric continuous multilinear maps
-/

@[expose] public section

noncomputable section

namespace ContinuousMultilinearMap

section IsSymmetric

variable {R ι M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N]

/-- A continuous multilinear map is symmetric if permuting its arguments leaves it unchanged. -/
def IsSymmetric (f : ContinuousMultilinearMap R (fun _ : ι ↦ M) N) : Prop :=
  ∀ e : Equiv.Perm ι, f.domDomCongr e = f

variable {f : ContinuousMultilinearMap R (fun _ : ι ↦ M) N}

/-- Permuting the inputs leaves the value unchanged. -/
lemma IsSymmetric.apply_comp (hf : IsSymmetric f) (e : Equiv.Perm ι) (v : ι → M) :
    f (fun i ↦ v (e i)) = f v := by
  rw [← ContinuousMultilinearMap.domDomCongr_apply e f v, hf e]

/-- Every multilinear map of arity at most one is symmetric. -/
lemma isSymmetric_of_subsingleton [Subsingleton ι]
    (f : ContinuousMultilinearMap R (fun _ : ι ↦ M) N) : IsSymmetric f := fun e ↦ by
  ext v
  exact congrArg f (funext fun i ↦ congrArg v (Subsingleton.elim _ _))

/-- The zero map is symmetric. -/
lemma IsSymmetric.zero : IsSymmetric (0 : ContinuousMultilinearMap R (fun _ : ι ↦ M) N) :=
  fun _ ↦ rfl

/-- Sums of symmetric maps are symmetric. -/
lemma IsSymmetric.add [ContinuousAdd N] {g : ContinuousMultilinearMap R (fun _ : ι ↦ M) N}
    (hf : IsSymmetric f) (hg : IsSymmetric g) : IsSymmetric (f + g) := fun e ↦ by
  ext v
  simp [hf.apply_comp, hg.apply_comp]

end IsSymmetric

section IsSymmetricNeg

variable {R ι M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  {f g : ContinuousMultilinearMap R (fun _ : ι ↦ M) N}

/-- Negation preserves symmetry. -/
lemma IsSymmetric.neg (hf : IsSymmetric f) : IsSymmetric (-f) := fun e ↦ by
  ext v
  simp [hf.apply_comp]

/-- Differences of symmetric maps are symmetric. -/
lemma IsSymmetric.sub (hf : IsSymmetric f) (hg : IsSymmetric g) : IsSymmetric (f - g) :=
  fun e ↦ by
    ext v
    simp [hf.apply_comp, hg.apply_comp]

end IsSymmetricNeg

section IsSymmetricSMul

variable {R S ι M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [Monoid S] [DistribMulAction S N]
  [SMulCommClass R S N] [ContinuousConstSMul S N]

/-- Scalar multiplication preserves symmetry. -/
lemma IsSymmetric.smul {f : ContinuousMultilinearMap R (fun _ : ι ↦ M) N}
    (hf : IsSymmetric f) (c : S) : IsSymmetric (c • f) := fun e ↦ by
  ext v
  simp only [ContinuousMultilinearMap.domDomCongr_apply, smul_apply]
  exact congrArg (c • ·) (hf.apply_comp e v)

end IsSymmetricSMul

/-- Postcomposition by a continuous linear map keeps a map symmetric. -/
lemma IsSymmetric.compContinuousMultilinearMap {R ι M N N' : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M] [AddCommMonoid N] [Module R N]
    [TopologicalSpace N] [AddCommMonoid N'] [Module R N'] [TopologicalSpace N'] (L : N →L[R] N')
    {f : ContinuousMultilinearMap R (fun _ : ι ↦ M) N} (hf : f.IsSymmetric) :
    (L.compContinuousMultilinearMap f).IsSymmetric := fun e ↦
  ext fun v ↦ congrArg L (hf.apply_comp e v)

section Symmetrize

variable {𝕜 ι M N : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
  [AddCommGroup N] [Module 𝕜 N] [TopologicalSpace N] [ContinuousAdd N]
  [ContinuousConstSMul 𝕜 N]

/-- The symmetrization of a continuous multilinear map: the average of `f.domDomCongr e` over all
permutations `e` of its arguments. -/
def symmetrize (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N) :
    ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N :=
  (Fintype.card (Equiv.Perm ι) : 𝕜)⁻¹ • ∑ e : Equiv.Perm ι, f.domDomCongr e

/-- Evaluation of the permutation average. -/
lemma symmetrize_apply (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N) (v : ι → M) :
    symmetrize f v =
      (Fintype.card (Equiv.Perm ι) : 𝕜)⁻¹ • ∑ e : Equiv.Perm ι, f (fun i ↦ v (e i)) := by
  simp only [symmetrize, smul_apply, sum_apply, domDomCongr_apply]

/-- The permutation average of zero is zero. -/
@[simp]
lemma symmetrize_zero : symmetrize (0 : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N) = 0 := by
  ext v
  simp [symmetrize_apply]

/-- Symmetrization preserves sums. -/
lemma symmetrize_add (f g : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N) :
    symmetrize (f + g) = symmetrize f + symmetrize g := by
  ext v
  simp [symmetrize_apply, Finset.sum_add_distrib]

/-- Symmetrization commutes with scalar multiplication. -/
lemma symmetrize_smul (c : 𝕜) (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N) :
    symmetrize (c • f) = c • symmetrize f := by
  ext v
  simp [symmetrize_apply, Finset.smul_sum, smul_comm c]

/-- The permutation average is invariant under reindexing. -/
lemma isSymmetric_symmetrize (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N) :
    IsSymmetric (symmetrize f) := by
  intro τ
  ext v
  simp only [ContinuousMultilinearMap.domDomCongr_apply, symmetrize_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun e ↦ by simp

/-- **Symmetrization fixes symmetric maps when `(card ι)!` is invertible**, in every
characteristic. -/
lemma symmetrize_eq_self_of_factorial_ne_zero (hι : ((Fintype.card ι).factorial : 𝕜) ≠ 0)
    {f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N} (hf : IsSymmetric f) :
    symmetrize f = f := by
  ext v
  rw [symmetrize_apply]
  simp only [hf.apply_comp, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    ← Nat.cast_smul_eq_nsmul 𝕜]
  exact inv_smul_smul₀ hι _

/-- In characteristic zero the average fixes each symmetric map. -/
lemma symmetrize_eq_self_of_isSymmetric [CharZero 𝕜]
    {f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N} (hf : IsSymmetric f) :
    symmetrize f = f :=
  symmetrize_eq_self_of_factorial_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hf

/-- Unlike `symmetrize_eq_self_of_isSymmetric`, this holds in every characteristic. -/
lemma symmetrize_of_subsingleton [Subsingleton ι]
    (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N) : symmetrize f = f := by
  ext v
  have hcard : Fintype.card (Equiv.Perm ι) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨1, fun e ↦ Subsingleton.elim _ _⟩
  rw [symmetrize_apply, hcard, Nat.cast_one, inv_one, one_smul,
    Fintype.sum_subsingleton _ (1 : Equiv.Perm ι)]
  simp

/-- The permutation average preserves diagonal values in characteristic zero. -/
@[simp]
lemma symmetrize_apply_const [CharZero 𝕜] (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N)
    (v : M) : symmetrize f (fun _ ↦ v) = f (fun _ ↦ v) := by
  rw [symmetrize_apply]
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜]
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- Symmetrization commutes with postcomposition by a continuous linear map. -/
lemma _root_.ContinuousLinearMap.compContinuousMultilinearMap_symmetrize {N' : Type*}
    [AddCommGroup N'] [Module 𝕜 N'] [TopologicalSpace N'] [ContinuousAdd N']
    [ContinuousConstSMul 𝕜 N'] (L : N →L[𝕜] N') (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N) :
    L.compContinuousMultilinearMap (symmetrize f) =
      symmetrize (L.compContinuousMultilinearMap f) := by
  ext v
  simp [symmetrize_apply]

/-- Every fixed point of the average is symmetric, in any characteristic. -/
lemma isSymmetric_of_symmetrize_eq_self {f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N}
    (h : symmetrize f = f) : IsSymmetric f := h ▸ isSymmetric_symmetrize f

end Symmetrize

/-- On `Fin n` the underlying multilinear map is the algebraic symmetrization. -/
lemma toMultilinearMap_symmetrize {𝕜 V F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ} (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ V) F) :
    f.symmetrize.toMultilinearMap = f.toMultilinearMap.symmetrize := by
  ext v
  simp only [coe_coe, symmetrize_apply, MultilinearMap.symmetrize_apply,
    Fintype.card_perm, Fintype.card_fin, Ring.inverse_eq_inv']

end ContinuousMultilinearMap
