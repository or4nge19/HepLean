/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.RingTheory.Idempotents
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.Algebra.Module.Torsion.Field

/-!
# The splitting of alternating maps induced by a splitting of vectors

A pair of continuous linear maps `h v : M' →L[R] M` splits every argument of an alternating form
into two pieces.

## i. Overview

Expanding `θ (h x + v x)` by multilinearity indexes the resulting terms by the
subsets `S ⊆ ι` recording which slots took the `v` piece: `mixedComp h v S θ` applies `v` in the
slots of `S` and `h` off `S`.  Grouping those terms by `#S` gives the decomposition

`θ ∘ (h + v) = ∑ s, splitProj h v s θ`

into homogeneous components, and each component is again *alternating* — a transposition of two
equal arguments is an involution of `Finset.powersetCard s` that reverses the sign of each term.
When `h` and `v` are complete orthogonal idempotents of `M →L[R] M`, the components are complete
orthogonal idempotents of `Module.End R (M [⋀^ι]→L[R] N)`. On a jet bundle, the splitting of
tangent vectors into horizontal and vertical parts induces in this way the bigrading of
differential forms by vertical degree.

* `ContinuousMultilinearMap.mixedComp`: `v` in the slots of `S`, `h` off `S`.
* `ContinuousAlternatingMap.splitProj`: the `s`-th homogeneous component, as a linear map.

**Implementation notes**

The construction is **division free**: the components are cut out by summing over subsets of a
fixed cardinality, not by interpolating the one-parameter family `θ ∘ (h + t • v)` at `#ι + 1`
distinct scalars and inverting a Vandermonde matrix.  Consequently there is no hypothesis on the
characteristic of `R`, and no finite-dimensionality, norm or completeness of the spaces anywhere
in the construction; `R` is not even required to be a field. The one statement about rank,
`ContinuousAlternatingMap.eq_zero_of_splitProj_of_finrank_add_lt`, asks the rank of the module
through which the horizontal half factors, a domain for scalars and a torsion-free target: the
hypotheses of `AlternatingMap.map_linearDependent`.

Except in the idempotent statements, `h` and `v` are maps `M' →L[R] M` whose source may differ
from their target. On a tower of jet bundles this generality is used: the components of a form at
one order are evaluated on vectors of the next.

## ii. Key results

* `ContinuousMultilinearMap.sum_mixedComp`: summing over all subsets recovers `θ ∘ (h + v)`.
* `ContinuousAlternatingMap.sum_mixedComp_powersetCard_eq_zero`: a sum over the subsets of a fixed
  cardinality kills a repeated argument; this makes `splitProj` land in alternating maps.
* `ContinuousAlternatingMap.sum_splitProj`: the components sum to `θ ∘ (h + v)`.
* `ContinuousAlternatingMap.splitProj_eq_zero_of_card_lt`: there is no component above the top
  vertical degree `card ι`.
* `ContinuousAlternatingMap.splitProj_apply_eq_zero_of_lt_card`,
  `ContinuousAlternatingMap.compContinuousLinearMap_add_apply_eq_zero_of_lt_card`: the degree-`s`
  component, and a form with no component above `s`, vanish on more than `s` slots killed by `h`.
* `ContinuousAlternatingMap.splitProj_swap`: the degree-`s` component for `(v, h)` is the
  degree-`(card ι - s)` component for `(h, v)`, by complementing the subset of slots.
* `ContinuousAlternatingMap.sum_right_slot_eq_sum_nsmul_splitProj`: the number operator;
  replacing the split argument by its `v` half in one slot and summing over the slots multiplies
  the component of degree `s` by `s`.
* `ContinuousAlternatingMap.splitProj_compContinuousLinearMap`,
  `ContinuousAlternatingMap.splitProj_compContinuousAlternatingMap`: components commute with
  precomposition, which moves into the splitting, and with post-composition of values.
* `ContinuousAlternatingMap.completeOrthogonalIdempotents_splitProj`: for `h`, `v` complete
  orthogonal idempotents the components are complete orthogonal idempotents.
* `ContinuousMultilinearMap.sum_mixedComp_powersetCard_succ_cons`,
  `ContinuousAlternatingMap.splitProj_apply_cons`: a slot on which `h` vanishes drops the degree
  by one.
* `ContinuousAlternatingMap.splitProj_splitProj`: for a splitting of the source intertwined with
  one of the target (`d ∘ a = 0`, `c ∘ b = 0`), the `t`-th component of the `s`-th component is
  the `s`-th component of the composite splitting when `t = s`, and zero otherwise.
* `ContinuousAlternatingMap.eq_zero_of_splitProj_of_finrank_add_lt`: a form of pure type `t`
  whose horizontal half factors through a module `E` of finite rank vanishes once it has more than
  `finrank E` horizontal slots.

## iii. Table of contents

- A. The splitting of alternating maps induced by a splitting of vectors

## iv. References

* I. Anderson, *The Variational Bicomplex*, §1C (the projections (1.22) onto forms of type
  `(r, s)`).
* D. J. Saunders, *The Geometry of Jet Bundles*, §6.3.
-/

/-!
## A. The splitting of alternating maps induced by a splitting of vectors
-/

@[expose] public section

open Finset

namespace ContinuousMultilinearMap

section Mixed

variable {R M M' N ι : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid M'] [Module R M'] [TopologicalSpace M']
  [AddCommMonoid N] [Module R N] [TopologicalSpace N]
  [DecidableEq ι]

/-- The slotwise composite applying `v` in the slots of `S` and `h` in the slots off `S`. -/
def mixedComp (h v : M' →L[R] M) (S : Finset ι)
    (θ : ContinuousMultilinearMap R (fun _ : ι => M) N) :
    ContinuousMultilinearMap R (fun _ : ι => M') N :=
  θ.compContinuousLinearMap fun j => if j ∈ S then v else h

lemma mixedComp_apply (h v : M' →L[R] M) (S : Finset ι)
    (θ : ContinuousMultilinearMap R (fun _ : ι => M) N) (X : ι → M') :
    mixedComp h v S θ X = θ fun j => if j ∈ S then v (X j) else h (X j) := by
  rw [mixedComp, compContinuousLinearMap_apply]
  congr 1 with j
  split <;> rfl

lemma mixedComp_apply_piecewise (h v : M' →L[R] M) (S : Finset ι)
    (θ : ContinuousMultilinearMap R (fun _ : ι => M) N) (X : ι → M') :
    mixedComp h v S θ X = θ (S.piecewise (fun j => v (X j)) fun j => h (X j)) := by
  rw [mixedComp_apply]
  congr 1 with j

/-- Summing the mixed composites over all subsets of the slots expands `θ ∘ (h + v)`. -/
lemma sum_mixedComp [Fintype ι] (h v : M' →L[R] M)
    (θ : ContinuousMultilinearMap R (fun _ : ι => M) N) (X : ι → M') :
    ∑ S : Finset ι, mixedComp h v S θ X = θ fun j => h (X j) + v (X j) := by
  have key := θ.toMultilinearMap.map_add_univ (fun j => v (X j)) fun j => h (X j)
  have hcoe : ∀ Y : ι → M, θ.toMultilinearMap Y = θ Y := fun _ => rfl
  simp only [hcoe] at key
  have hadd : ((fun j => v (X j)) + fun j => h (X j)) = fun j => h (X j) + v (X j) := by
    funext j; exact add_comm _ _
  rw [hadd] at key
  rw [key]
  exact sum_congr rfl fun S _ => mixedComp_apply_piecewise h v S θ X

lemma mixedComp_sum {κ : Type*} [ContinuousAdd N] (h v : M' →L[R] M) (S : Finset ι)
    (t : Finset κ) (θ : κ → ContinuousMultilinearMap R (fun _ : ι => M) N) :
    mixedComp h v S (∑ i ∈ t, θ i) = ∑ i ∈ t, mixedComp h v S (θ i) := by
  ext X
  simp [mixedComp_apply, _root_.sum_apply]

end Mixed

section Cons

variable {R M M' N : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid M'] [Module R M'] [TopologicalSpace M']
  [AddCommMonoid N] [Module R N] [TopologicalSpace N]
  {r c : ℕ}

/-- A subset missing slot `0` makes its composite vanish on `Fin.cons w X` when `h w = 0`:
that slot then carries `h w`. -/
lemma mixedComp_cons_eq_zero (h v : M' →L[R] M) {w : M'} (hw : h w = 0)
    {S : Finset (Fin (r + 1))} (hS : (0 : Fin (r + 1)) ∉ S)
    (θ : ContinuousMultilinearMap R (fun _ : Fin (r + 1) => M) N) (X : Fin r → M') :
    mixedComp h v S θ (Fin.cons w X) = 0 := by
  rw [mixedComp_apply]
  exact θ.map_coord_zero 0 (by simp [hS, hw])

/-- Adjoining slot `0` to a subset of the later slots feeds `v w` to slot `0`, which is exactly
what `θ'` absorbs. -/
lemma mixedComp_insert_zero_map_succ (h v : M' →L[R] M) (w : M')
    (θ : ContinuousMultilinearMap R (fun _ : Fin (r + 1) => M) N)
    (θ' : ContinuousMultilinearMap R (fun _ : Fin r => M) N)
    (hθ' : ∀ Y, θ' Y = θ (Fin.cons (v w) Y)) (S : Finset (Fin r)) (X : Fin r → M') :
    mixedComp h v (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective r⟩)) θ (Fin.cons w X)
      = mixedComp h v S θ' X := by
  rw [mixedComp_apply, mixedComp_apply, hθ']
  refine congrArg θ (funext fun j => ?_)
  induction j using Fin.cases with
  | zero => simp
  | succ i => simp [Fin.succ_ne_zero]

/-- Peeling a slot killed by `h`.  The subsets missing slot `0` vanish one by one, and those
containing it are `insert 0` of the `c`-subsets of the later slots, where they reindex. -/
lemma sum_mixedComp_powersetCard_succ_cons (h v : M' →L[R] M) {w : M'} (hw : h w = 0)
    (θ : ContinuousMultilinearMap R (fun _ : Fin (r + 1) => M) N)
    (θ' : ContinuousMultilinearMap R (fun _ : Fin r => M) N)
    (hθ' : ∀ Y, θ' Y = θ (Fin.cons (v w) Y)) (X : Fin r → M') :
    ∑ S ∈ Finset.univ.powersetCard (c + 1), mixedComp h v S θ (Fin.cons w X)
      = ∑ S ∈ Finset.univ.powersetCard c, mixedComp h v S θ' X := by
  rw [Fin.sum_powersetCard_succ_univ_succAbove 0, Finset.sum_eq_zero fun S _ =>
    mixedComp_cons_eq_zero h v hw (by simp) θ X, zero_add]
  exact Finset.sum_congr rfl fun S _ => mixedComp_insert_zero_map_succ h v w θ θ' hθ' S X

/-- A subset containing slot `0` makes its composite vanish on `Fin.cons w X` when `v w = 0`:
that slot then carries `v w`. -/
lemma mixedComp_cons_eq_zero_of_mem (h v : M' →L[R] M) {w : M'} (hw : v w = 0)
    {S : Finset (Fin (r + 1))} (hS : (0 : Fin (r + 1)) ∈ S)
    (θ : ContinuousMultilinearMap R (fun _ : Fin (r + 1) => M) N) (X : Fin r → M') :
    mixedComp h v S θ (Fin.cons w X) = 0 := by
  rw [mixedComp_apply]
  exact θ.map_coord_zero 0 (by simp [hS, hw])

/-- Reindexing a subset of the later slots feeds `h w` to slot `0`, which is exactly what `θ'`
absorbs. -/
lemma mixedComp_map_succ (h v : M' →L[R] M) (w : M')
    (θ : ContinuousMultilinearMap R (fun _ : Fin (r + 1) => M) N)
    (θ' : ContinuousMultilinearMap R (fun _ : Fin r => M) N)
    (hθ' : ∀ Y, θ' Y = θ (Fin.cons (h w) Y)) (S : Finset (Fin r)) (X : Fin r → M') :
    mixedComp h v (S.map ⟨Fin.succ, Fin.succ_injective r⟩) θ (Fin.cons w X)
      = mixedComp h v S θ' X := by
  rw [mixedComp_apply, mixedComp_apply, hθ']
  refine congrArg θ (funext fun j => ?_)
  induction j using Fin.cases with
  | zero => simp [Fin.succ_ne_zero]
  | succ i => simp

/-- Peeling a slot killed by `v`.  The subsets containing slot `0` vanish one by one, and those
missing it are the `c`-subsets of the later slots, where they reindex: the degree is kept. -/
lemma sum_mixedComp_powersetCard_cons (h v : M' →L[R] M) {w : M'} (hw : v w = 0)
    (θ : ContinuousMultilinearMap R (fun _ : Fin (r + 1) => M) N)
    (θ' : ContinuousMultilinearMap R (fun _ : Fin r => M) N)
    (hθ' : ∀ Y, θ' Y = θ (Fin.cons (h w) Y)) (X : Fin r → M') :
    ∑ S ∈ Finset.univ.powersetCard c, mixedComp h v S θ (Fin.cons w X)
      = ∑ S ∈ Finset.univ.powersetCard c, mixedComp h v S θ' X := by
  cases c with
  | zero =>
    simp only [Finset.powersetCard_zero, Finset.sum_singleton]
    exact (congrArg (fun S => mixedComp h v S θ (Fin.cons w X)) (Finset.map_empty _).symm).trans
      (mixedComp_map_succ h v w θ θ' hθ' ∅ X)
  | succ c =>
    rw [Fin.sum_powersetCard_succ_univ_succAbove 0, Finset.sum_eq_zero fun S _ =>
      mixedComp_cons_eq_zero_of_mem h v hw (Finset.mem_insert_self _ _) θ X, add_zero]
    exact Finset.sum_congr rfl fun S _ => mixedComp_map_succ h v w θ θ' hθ' S X

end Cons

section Idempotent

variable {R M M₁ M₂ N ι : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid M₁] [Module R M₁] [TopologicalSpace M₁]
  [AddCommMonoid M₂] [Module R M₂] [TopologicalSpace M₂]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N]
  [DecidableEq ι]

/-- Composites indexed by distinct subsets annihilate each other: some slot then carries
`h ∘ v` or `v ∘ h`. -/
lemma mixedComp_mixedComp_of_ne {h v : M →L[R] M} (hhv : h ∘L v = 0) (hvh : v ∘L h = 0)
    {S T : Finset ι} (hST : S ≠ T) (θ : ContinuousMultilinearMap R (fun _ : ι => M) N) :
    mixedComp h v S (mixedComp h v T θ) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, ¬(a ∈ S ↔ a ∈ T) := by
    by_contra hc
    exact hST (Finset.ext fun a => not_not.1 fun hi => hc ⟨a, hi⟩)
  ext X
  rw [mixedComp_apply, mixedComp_apply]
  refine (θ.map_coord_zero a ?_).trans (by simp)
  rcases Classical.em (a ∈ S) with hS | hS
  · have hT : a ∉ T := fun hT => ha ⟨fun _ => hT, fun _ => hS⟩
    simpa [hS, hT] using congrArg (fun f : M →L[R] M => f (X a)) hhv
  · have hT : a ∈ T := by
      by_contra hT
      exact ha ⟨fun hi => absurd hi hS, fun hi => absurd hi hT⟩
    simpa [hS, hT] using congrArg (fun f : M →L[R] M => f (X a)) hvh

/-- A composite indexed by one subset is idempotent when `h` and `v` are. -/
lemma mixedComp_mixedComp_self {h v : M →L[R] M} (hh : h ∘L h = h) (hv : v ∘L v = v)
    (S : Finset ι) (θ : ContinuousMultilinearMap R (fun _ : ι => M) N) :
    mixedComp h v S (mixedComp h v S θ) = mixedComp h v S θ := by
  ext X
  rw [mixedComp_apply, mixedComp_apply, mixedComp_apply]
  congr 1 with j
  by_cases hj : j ∈ S
  · simpa [hj] using congrArg (fun f : M →L[R] M => f (X j)) hv
  · simpa [hj] using congrArg (fun f : M →L[R] M => f (X j)) hh

/-- Composites indexed by distinct subsets annihilate each other, for a splitting of the
source intertwined with one of the target: some slot then carries `d ∘ a` or `c ∘ b`. -/
lemma mixedComp_mixedComp_of_ne' {a b : M₂ →L[R] M₁} {c d : M₁ →L[R] M}
    (hda : d ∘L a = 0) (hcb : c ∘L b = 0) {S T : Finset ι} (hST : S ≠ T)
    (θ : ContinuousMultilinearMap R (fun _ : ι => M) N) :
    mixedComp a b T (mixedComp c d S θ) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, ¬(j ∈ S ↔ j ∈ T) := by
    by_contra hc
    exact hST (Finset.ext fun j => not_not.1 fun hi => hc ⟨j, hi⟩)
  ext X
  rw [mixedComp_apply, mixedComp_apply]
  refine (θ.map_coord_zero j ?_).trans (by simp)
  rcases Classical.em (j ∈ S) with hS | hS
  · have hT : j ∉ T := fun hT => hj ⟨fun _ => hT, fun _ => hS⟩
    simpa [hS, hT] using congrArg (fun f : M₂ →L[R] M => f (X j)) hda
  · have hT : j ∈ T := by
      by_contra hT
      exact hj ⟨fun hi => absurd hi hS, fun hi => absurd hi hT⟩
    simpa [hS, hT] using congrArg (fun f : M₂ →L[R] M => f (X j)) hcb

/-- Composites indexed by the same subset compose slotwise. -/
lemma mixedComp_mixedComp_self' (a b : M₂ →L[R] M₁) (c d : M₁ →L[R] M) (S : Finset ι)
    (θ : ContinuousMultilinearMap R (fun _ : ι => M) N) :
    mixedComp a b S (mixedComp c d S θ) = mixedComp (c ∘L a) (d ∘L b) S θ := by
  ext X
  rw [mixedComp_apply, mixedComp_apply, mixedComp_apply]
  congr 1 with j
  split <;> rfl

end Idempotent

end ContinuousMultilinearMap

namespace ContinuousAlternatingMap

open ContinuousMultilinearMap

section Split

variable {R M M' N ι : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid M'] [Module R M'] [TopologicalSpace M']
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul R N]
  [DecidableEq ι] [Fintype ι]

omit [ContinuousAdd N] [ContinuousConstSMul R N] [Fintype ι] in
/-- Transporting a mixed composite along a transposition of two slots reindexes the subset by that
transposition; on arguments equal in the two slots this reverses the sign. -/
lemma mixedComp_image_swap (h v : M' →L[R] M) (θ : M [⋀^ι]→L[R] N) (S : Finset ι) (X : ι → M')
    {a b : ι} (hab : a ≠ b) (hX : X a = X b) :
    mixedComp h v (S.image (Equiv.swap a b)) θ.toContinuousMultilinearMap X
      = -mixedComp h v S θ.toContinuousMultilinearMap X := by
  rw [mixedComp_apply, mixedComp_apply]
  have hmem : ∀ j, (Equiv.swap a b) j ∈ S ↔ j ∈ S.image (Equiv.swap a b) := fun j =>
    ⟨fun hj => Finset.mem_image.mpr ⟨_, hj, by simp⟩, fun hj => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj; simpa using ht⟩
  have hXswap : ∀ j, X ((Equiv.swap a b) j) = X j := by
    intro j
    rcases eq_or_ne j a with rfl | hja
    · simp [hX]
    rcases eq_or_ne j b with rfl | hjb
    · simp [hX]
    · simp [Equiv.swap_apply_of_ne_of_ne hja hjb]
  have hfun : ((fun j => if j ∈ S then v (X j) else h (X j)) ∘ Equiv.swap a b)
      = fun j => if j ∈ S.image (Equiv.swap a b) then v (X j) else h (X j) := by
    funext j
    simp only [Function.comp_apply, hXswap j]
    by_cases hj : (Equiv.swap a b) j ∈ S
    · simp [hj, (hmem j).mp hj]
    · have hj' : j ∉ S.image (Equiv.swap a b) := fun hc => hj ((hmem j).mpr hc)
      simp [hj, hj']
  rw [← hfun]
  exact θ.toAlternatingMap.map_swap _ hab

omit [ContinuousAdd N] [ContinuousConstSMul R N] in
/-- The alternating law of the homogeneous components.  Summing the mixed composites over the
subsets of a *fixed* cardinality annihilates a repeated argument: the transposition of the two
equal slots is a sign-reversing involution of `Finset.powersetCard s`, whose only fixed points are
the subsets containing both or neither slot, where the form itself vanishes. -/
lemma sum_mixedComp_powersetCard_eq_zero (h v : M' →L[R] M) (θ : M [⋀^ι]→L[R] N) (s : ℕ)
    (X : ι → M') {a b : ι} (hab : a ≠ b) (hX : X a = X b) :
    ∑ S ∈ Finset.univ.powersetCard s,
      ContinuousMultilinearMap.mixedComp h v S θ.toContinuousMultilinearMap X = 0 := by
  refine Finset.sum_involution (fun S _ => S.image (Equiv.swap a b)) ?_ ?_ ?_ ?_
  · intro S _
    rw [mixedComp_image_swap h v θ S X hab hX]
    exact add_neg_cancel _
  · intro S _ hne heq
    refine absurd ?_ hne
    rw [mixedComp_apply]
    refine θ.map_eq_zero_of_eq _ ?_ hab
    have hiff : a ∈ S ↔ b ∈ S := by
      constructor
      · intro hmem
        have : (Equiv.swap a b) a ∈ S.image (Equiv.swap a b) :=
          Finset.mem_image.mpr ⟨a, hmem, rfl⟩
        rw [heq] at this; simpa using this
      · intro hmem
        have : (Equiv.swap a b) b ∈ S.image (Equiv.swap a b) :=
          Finset.mem_image.mpr ⟨b, hmem, rfl⟩
        rw [heq] at this; simpa using this
    by_cases hA : a ∈ S
    · simp [hA, hiff.mp hA, hX]
    · have hB : b ∉ S := fun hB => hA (hiff.mpr hB)
      simp [hA, hB, hX]
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (Equiv.injective _)]; exact hS.2⟩
  · intro S _
    rw [Finset.image_image]
    simp [Function.comp_def]

/-- The `s`-th homogeneous component of the splitting of alternating forms induced by the splitting
`h + v` of vectors: the sum of the mixed composites over the subsets of `s` slots.  It is
alternating by `sum_mixedComp_powersetCard_eq_zero` and linear in the form. -/
def splitProj (h v : M' →L[R] M) (s : ℕ) : (M [⋀^ι]→L[R] N) →ₗ[R] (M' [⋀^ι]→L[R] N) where
  toFun θ :=
    { toContinuousMultilinearMap :=
        ∑ S ∈ Finset.univ.powersetCard s,
          ContinuousMultilinearMap.mixedComp h v S θ.toContinuousMultilinearMap
      map_eq_zero_of_eq' := fun X _ _ hX hab =>
        (_root_.sum_apply _ _ X).trans (sum_mixedComp_powersetCard_eq_zero h v θ s X hab hX) }
  map_add' θ₁ θ₂ := ext fun X =>
    (_root_.sum_apply (Finset.univ.powersetCard s)
      (fun S => ContinuousMultilinearMap.mixedComp h v S (θ₁ + θ₂).toContinuousMultilinearMap)
      X).trans <|
      (Finset.sum_add_distrib
        (f := fun S => ContinuousMultilinearMap.mixedComp h v S θ₁.toContinuousMultilinearMap X)
        (g := fun S =>
          ContinuousMultilinearMap.mixedComp h v S θ₂.toContinuousMultilinearMap X)).trans <|
        congrArg₂ (· + ·) (_root_.sum_apply _ _ X).symm (_root_.sum_apply _ _ X).symm
  map_smul' c θ := ext fun X =>
    (_root_.sum_apply (Finset.univ.powersetCard s)
      (fun S => ContinuousMultilinearMap.mixedComp h v S (c • θ).toContinuousMultilinearMap)
      X).trans <|
      (Finset.smul_sum (r := c)
        (f := fun S =>
          ContinuousMultilinearMap.mixedComp h v S θ.toContinuousMultilinearMap X)).symm.trans <|
        congrArg (c • ·) (_root_.sum_apply _ _ X).symm

lemma splitProj_apply (h v : M' →L[R] M) (s : ℕ) (θ : M [⋀^ι]→L[R] N) (X : ι → M') :
    splitProj h v s θ X
      = ∑ S ∈ Finset.univ.powersetCard s, mixedComp h v S θ.toContinuousMultilinearMap X := by
  show (∑ S ∈ Finset.univ.powersetCard s, mixedComp h v S θ.toContinuousMultilinearMap) X = _
  simp [_root_.sum_apply]

/-- The component of vertical degree `0` is the form pulled back along the horizontal half: no
slot takes the `v` part. -/
lemma splitProj_zero (h v : M' →L[R] M) (θ : M [⋀^ι]→L[R] N) :
    splitProj h v 0 θ = θ.compContinuousLinearMap h := by
  ext X
  rw [splitProj_apply, Finset.powersetCard_zero, Finset.sum_singleton,
    ContinuousMultilinearMap.mixedComp_apply, compContinuousLinearMap_apply]
  simp [Function.comp_def]

/-- The component of top vertical degree is the form pulled back along the vertical half: every
slot takes the `v` part. -/
lemma splitProj_card (h v : M' →L[R] M) (θ : M [⋀^ι]→L[R] N) :
    splitProj h v (Fintype.card ι) θ = θ.compContinuousLinearMap v := by
  ext X
  rw [splitProj_apply, ← Finset.card_univ, Finset.powersetCard_self, Finset.sum_singleton,
    ContinuousMultilinearMap.mixedComp_apply, compContinuousLinearMap_apply]
  simp [Function.comp_def]

/-- A splitting with no vertical half has no component of positive vertical degree: each such
component feeds the `0` of the vertical half into some slot. -/
lemma splitProj_zero_right_succ (h : M' →L[R] M) (s : ℕ) (θ : M [⋀^ι]→L[R] N) :
    splitProj h 0 (s + 1) θ = 0 := by
  ext X
  rw [splitProj_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun S hS => ?_
  obtain ⟨j, hj⟩ : S.Nonempty :=
    Finset.card_pos.mp ((Finset.mem_powersetCard.mp hS).2.symm ▸ Nat.succ_pos s)
  rw [ContinuousMultilinearMap.mixedComp_apply]
  exact θ.toContinuousMultilinearMap.map_coord_zero j (by simp [hj])

/-- No component above the top vertical degree: a component of vertical degree `s` chooses
`s` slots among `card ι`, so there is none once `card ι < s`. -/
lemma splitProj_eq_zero_of_card_lt (h v : M' →L[R] M) {s : ℕ} (hs : Fintype.card ι < s)
    (θ : M [⋀^ι]→L[R] N) : splitProj h v s θ = 0 := by
  ext X
  rw [splitProj_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
    Finset.powersetCard_eq_empty.mpr (by simpa using hs), Finset.sum_empty]

/-- A component sees at most its degree of `h`-null slots: the degree-`s` component vanishes on
an argument with more than `s` slots killed by `h`, since every subset of `s` slots misses one of
them and that term vanishes by `ContinuousMultilinearMap.map_coord_zero`. -/
lemma splitProj_apply_eq_zero_of_lt_card (h v : M' →L[R] M) {s : ℕ} (θ : M [⋀^ι]→L[R] N)
    {X : ι → M'} {T : Finset ι} (hT : s < T.card) (hX : ∀ i ∈ T, h (X i) = 0) :
    splitProj h v s θ X = 0 := by
  rw [splitProj_apply]
  refine Finset.sum_eq_zero fun S hS => ?_
  obtain ⟨i, hiT, hiS⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((Finset.mem_powersetCard.mp hS).2.trans_lt hT)
  rw [ContinuousMultilinearMap.mixedComp_apply]
  exact θ.toContinuousMultilinearMap.map_coord_zero i (by simp [hiS, hX i hiT])

/-- The swap law: the degree-`s` component for the pair `(v, h)` is the degree-`(card ι - s)`
component for `(h, v)`, through the complement bijection of the subsets of `s` slots onto those of
`card ι - s` slots. `s ≤ card ι` is forced: above the top degree the left side is `0` and the
right side is the degree-`0` component. -/
lemma splitProj_swap (h v : M' →L[R] M) {s : ℕ} (hs : s ≤ Fintype.card ι)
    (θ : M [⋀^ι]→L[R] N) : splitProj v h s θ = splitProj h v (Fintype.card ι - s) θ := by
  ext X
  rw [splitProj_apply, splitProj_apply]
  refine Finset.sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) (fun S hS => ?_) (fun S hS => ?_)
    (fun S _ => compl_compl S) (fun S _ => compl_compl S) fun S _ => ?_
  · rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, hS.2]⟩
  · rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, hS.2, Nat.sub_sub_self hs]⟩
  · rw [ContinuousMultilinearMap.mixedComp_apply, ContinuousMultilinearMap.mixedComp_apply]
    refine congrArg _ (funext fun j => ?_)
    by_cases hj : j ∈ S
    · simp [hj]
    · simp [hj]

lemma toContinuousMultilinearMap_splitProj (h v : M' →L[R] M) (s : ℕ) (θ : M [⋀^ι]→L[R] N) :
    (splitProj h v s θ).toContinuousMultilinearMap
      = ∑ S ∈ Finset.univ.powersetCard s, mixedComp h v S θ.toContinuousMultilinearMap := rfl

section Comp

variable {M₀ M₂ : Type*}
  [AddCommMonoid M₀] [Module R M₀] [TopologicalSpace M₀]
  [AddCommMonoid M₂] [Module R M₂] [TopologicalSpace M₂]

/-- Precomposing a component with `L` is the component of the splitting precomposed with `L`:
`L` enters every slot, so it enters the `v` slots and the `h` slots alike. -/
lemma compContinuousLinearMap_splitProj (h v : M' →L[R] M) (s : ℕ) (θ : M [⋀^ι]→L[R] N)
    (L : M₀ →L[R] M') :
    (splitProj h v s θ).compContinuousLinearMap L = splitProj (h ∘L L) (v ∘L L) s θ := by
  ext X
  rw [compContinuousLinearMap_apply, splitProj_apply, splitProj_apply]
  exact Finset.sum_congr rfl fun S _ => by
    rw [ContinuousMultilinearMap.mixedComp_apply, ContinuousMultilinearMap.mixedComp_apply]
    exact congrArg θ (funext fun j => by split <;> rfl)

/-- Taking the component of a form already precomposed with `A` is the component of the splitting
postcomposed with `A`. -/
lemma splitProj_compContinuousLinearMap (h v : M' →L[R] M) (s : ℕ) (θ : M₂ [⋀^ι]→L[R] N)
    (A : M →L[R] M₂) :
    splitProj h v s (θ.compContinuousLinearMap A) = splitProj (A ∘L h) (A ∘L v) s θ := by
  ext X
  rw [splitProj_apply, splitProj_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [ContinuousMultilinearMap.mixedComp_apply, ContinuousMultilinearMap.mixedComp_apply,
    show ((θ.compContinuousLinearMap A).toContinuousMultilinearMap
        fun j => if j ∈ S then v (X j) else h (X j)) =
      θ (fun j => A (if j ∈ S then v (X j) else h (X j))) from rfl]
  exact congrArg θ (funext fun j => by split <;> rfl)

/-- Taking a component commutes with post-composition by `L`, which acts on values only. -/
lemma splitProj_compContinuousAlternatingMap {N₂ : Type*} [AddCommGroup N₂] [Module R N₂]
    [TopologicalSpace N₂] [ContinuousAdd N₂] [ContinuousConstSMul R N₂]
    (h v : M' →L[R] M) (s : ℕ) (θ : M [⋀^ι]→L[R] N) (L : N →L[R] N₂) :
    splitProj h v s (L.compContinuousAlternatingMap θ) =
      L.compContinuousAlternatingMap (splitProj h v s θ) := by
  ext X
  rw [splitProj_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    splitProj_apply, _root_.map_sum]
  rfl

end Comp

omit [ContinuousAdd N] [ContinuousConstSMul R N] in
/-- Replacing the split argument by its `v` half in one slot sums the mixed composites over the
subsets containing that slot: the subsets missing it feed a zero argument to that slot. -/
lemma apply_right_slot_eq_sum_mixedComp (h v : M' →L[R] M) (θ : M [⋀^ι]→L[R] N)
    (X : ι → M') (i : ι) :
    θ (fun j => if j = i then v (X j) else h (X j) + v (X j)) =
      ∑ S ∈ Finset.univ.filter fun S : Finset ι => i ∈ S,
        mixedComp h v S θ.toContinuousMultilinearMap X := by
  have hsplit : (fun j => if j = i then v (X j) else h (X j) + v (X j)) =
      fun j => v (X j) + (if j = i then (0 : M) else h (X j)) := by
    funext j; by_cases hj : j = i <;> simp [hj, add_comm]
  have hall := θ.toMultilinearMap.map_add_univ
    (fun j => v (X j)) (fun j => (if j = i then (0 : M) else h (X j)))
  rw [hsplit]
  refine hall.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι => i ∈ S)]
  have hzero : ∑ S ∈ Finset.univ.filter fun S : Finset ι => ¬ i ∈ S,
      θ.toMultilinearMap (S.piecewise (fun j => v (X j))
        fun j => (if j = i then (0 : M) else h (X j))) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    have hiS : i ∉ S := by simpa using (Finset.mem_filter.mp hS).2
    refine θ.toContinuousMultilinearMap.map_coord_zero i ?_
    rw [Finset.piecewise_eq_of_notMem _ _ _ hiS]
    simp
  have hpos : ∀ S ∈ Finset.univ.filter fun S : Finset ι => i ∈ S,
      θ.toMultilinearMap (S.piecewise (fun j => v (X j))
        fun j => (if j = i then (0 : M) else h (X j))) =
      mixedComp h v S θ.toContinuousMultilinearMap X := by
    intro S hS
    have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
    rw [mixedComp_apply_piecewise]
    refine congrArg _ (funext fun j => ?_)
    by_cases hj : j ∈ S
    · rw [Finset.piecewise_eq_of_mem _ _ _ hj, Finset.piecewise_eq_of_mem _ _ _ hj]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hj, Finset.piecewise_eq_of_notMem _ _ _ hj]
      have hji : j ≠ i := fun hji => hj (hji ▸ hiS)
      simp [hji]
  rw [Finset.sum_congr rfl hpos, hzero, add_zero]

/-- The number operator.  Summing the one-slot replacements over the slots counts each mixed
composite once for every slot of its subset, so the sum acts on the component of degree `s` by
the scalar `s`.  This is Anderson's `s ω = ∑_{α,I} θ^α_I ∧ (∂^I_α ⌟ ω)`: the left-hand side is the
radial contraction along the `v` half, which is division free, and the division by `s` that
Anderson writes belongs only to the *inversion* of this identity. -/
lemma sum_right_slot_eq_sum_nsmul_splitProj (h v : M' →L[R] M) (θ : M [⋀^ι]→L[R] N)
    (X : ι → M') :
    ∑ i : ι, θ (fun j => if j = i then v (X j) else h (X j) + v (X j)) =
      ∑ s ∈ Finset.range (Fintype.card ι + 1), s • splitProj h v s θ X := by
  rw [Finset.sum_congr rfl fun i _ => apply_right_slot_eq_sum_mixedComp h v θ X i]
  rw [Finset.sum_comm' (s := (Finset.univ : Finset ι))
    (t := fun i => Finset.univ.filter fun S : Finset ι => i ∈ S)
    (t' := (Finset.univ : Finset (Finset ι))) (s' := fun S : Finset ι => S)
    (f := fun _ S => mixedComp h v S θ.toContinuousMultilinearMap X)
    (fun i S => by simp)]
  have hcard : ∀ S : Finset ι,
      ∑ _i ∈ S, mixedComp h v S θ.toContinuousMultilinearMap X =
        S.card • mixedComp h v S θ.toContinuousMultilinearMap X :=
    fun S => Finset.sum_const _
  rw [Finset.sum_congr rfl fun S _ => hcard S, ← Finset.powerset_univ, Finset.sum_powerset,
    Finset.card_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [splitProj_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [(Finset.mem_powersetCard.mp hS).2]

variable [ContinuousAdd M]

/-- The components are complete: they sum to the pullback of `θ` along `h + v`. -/
lemma sum_splitProj (h v : M' →L[R] M) (θ : M [⋀^ι]→L[R] N) :
    ∑ s ∈ Finset.range (Fintype.card ι + 1), splitProj h v s θ
      = θ.compContinuousLinearMap (h + v) := by
  ext X
  rw [ContinuousAlternatingMap.sum_apply, compContinuousLinearMap_apply]
  have hcard : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  calc ∑ s ∈ Finset.range (Fintype.card ι + 1), splitProj h v s θ X
      = ∑ s ∈ Finset.range ((Finset.univ : Finset ι).card + 1),
          ∑ S ∈ Finset.univ.powersetCard s,
            mixedComp h v S θ.toContinuousMultilinearMap X := by
        rw [hcard]; exact Finset.sum_congr rfl fun s _ => splitProj_apply h v s θ X
    _ = ∑ S ∈ (Finset.univ : Finset ι).powerset,
          mixedComp h v S θ.toContinuousMultilinearMap X :=
        (Finset.sum_powerset _ _).symm
    _ = ∑ S : Finset ι, mixedComp h v S θ.toContinuousMultilinearMap X := by
        rw [Finset.powerset_univ]
    _ = θ fun j => h (X j) + v (X j) := sum_mixedComp h v _ X

/-- A form of degree at most `s` kills more than `s` `h`-null slots: if every component of `θ`
above degree `s` vanishes, `θ ∘ (h + v)` vanishes on an argument with more than `s` slots killed
by `h` — each component of degree `≤ s` does by `splitProj_apply_eq_zero_of_lt_card`. -/
lemma compContinuousLinearMap_add_apply_eq_zero_of_lt_card (h v : M' →L[R] M) {s : ℕ}
    (θ : M [⋀^ι]→L[R] N) (hθ : ∀ t, s < t → splitProj h v t θ = 0) {X : ι → M'}
    {T : Finset ι} (hT : s < T.card) (hX : ∀ i ∈ T, h (X i) = 0) :
    θ.compContinuousLinearMap (h + v) X = 0 := by
  rw [← sum_splitProj, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rcases lt_or_ge s t with hst | hts
  · rw [hθ t hst, coe_zero, Pi.zero_apply]
  · exact splitProj_apply_eq_zero_of_lt_card h v θ (hts.trans_lt hT) hX

/-- A form whose components other than the `t₀`-th all vanish is its own `t₀`-th component, for a
splitting `h + v = id` of the source. -/
lemma splitProj_eq_self_of_forall_ne {h v : M →L[R] M} (hhv : h + v = ContinuousLinearMap.id R M)
    (θ : M [⋀^ι]→L[R] N) {t₀ : ℕ} (hθ : ∀ t, t ≠ t₀ → splitProj h v t θ = 0) :
    splitProj h v t₀ θ = θ := by
  by_cases ht₀ : t₀ ∈ Finset.range (Fintype.card ι + 1)
  · rw [← Finset.sum_eq_single_of_mem t₀ ht₀ fun t _ ht => hθ t ht, sum_splitProj, hhv]
    exact ext fun _ => rfl
  · suffices hθ0 : θ = 0 by rw [hθ0]; exact (splitProj h v t₀).map_zero
    calc θ = θ.compContinuousLinearMap (h + v) := by rw [hhv]; exact ext fun _ => rfl
      _ = ∑ s ∈ Finset.range (Fintype.card ι + 1), splitProj h v s θ := (sum_splitProj h v θ).symm
      _ = 0 := Finset.sum_eq_zero fun t ht => hθ t fun het => ht₀ (het ▸ ht)

end Split

section Cons

variable {R M M' N : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid M'] [Module R M'] [TopologicalSpace M']
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul R N]
  {r c : ℕ}

/-- A slot killed by `h` drops the degree by one.  Evaluating the degree-`(c + 1)` component
on `Fin.cons w X` with `h w = 0` is evaluating the degree-`c` component of any form `θ'` that
restricts `θ` along `v w` in slot `0`.  The hypothesis on `θ'` replaces a currying operation,
which for continuous alternating maps is available only over normed spaces. -/
lemma splitProj_apply_cons (h v : M' →L[R] M) {w : M'} (hw : h w = 0)
    (θ : M [⋀^Fin (r + 1)]→L[R] N) (θ' : M [⋀^Fin r]→L[R] N)
    (hθ' : ∀ Y, θ' Y = θ (Fin.cons (v w) Y)) (X : Fin r → M') :
    splitProj h v (c + 1) θ (Fin.cons w X) = splitProj h v c θ' X := by
  rw [splitProj_apply, splitProj_apply]
  exact sum_mixedComp_powersetCard_succ_cons h v hw _ _ hθ' X

/-- A slot killed by `v` keeps the degree.  Evaluating the degree-`c` component on
`Fin.cons w X` with `v w = 0` is evaluating the degree-`c` component of any form `θ'` that
restricts `θ` along `h w` in slot `0`: the slot is spent on the `h` side. -/
lemma splitProj_apply_cons_left (h v : M' →L[R] M) {w : M'} (hw : v w = 0)
    (θ : M [⋀^Fin (r + 1)]→L[R] N) (θ' : M [⋀^Fin r]→L[R] N)
    (hθ' : ∀ Y, θ' Y = θ (Fin.cons (h w) Y)) (X : Fin r → M') :
    splitProj h v c θ (Fin.cons w X) = splitProj h v c θ' X := by
  rw [splitProj_apply, splitProj_apply]
  exact sum_mixedComp_powersetCard_cons h v hw _ _ hθ' X

/-- The component of degree one vanishes when the form does on one `v`-slot followed by
`h`-slots: each term of `splitProj h v 1` takes `v` in one slot and `h` in the others, and a
transposition brings that slot to the front. -/
lemma splitProj_one_eq_zero (h v : M' →L[R] M) {θ : M [⋀^Fin (r + 1)]→L[R] N}
    (hθ : ∀ (w : M') (X : Fin r → M'), θ (Fin.cons (v w) fun j => h (X j)) = 0) :
    splitProj h v 1 θ = 0 := by
  ext X
  rw [splitProj_apply, Finset.powersetCard_one, Finset.sum_map]
  refine (Finset.sum_eq_zero fun i _ => ?_).trans rfl
  rw [ContinuousMultilinearMap.mixedComp_apply]
  set Y : Fin (r + 1) → M := fun j => if j ∈ ({i} : Finset (Fin (r + 1))) then v (X j) else h (X j)
  calc θ Y = Equiv.Perm.sign (Equiv.swap 0 i) • Equiv.Perm.sign (Equiv.swap 0 i) • θ Y := by
        rw [smul_smul, Int.units_mul_self, one_smul]
    _ = Equiv.Perm.sign (Equiv.swap 0 i) • θ (Y ∘ Equiv.swap 0 i) :=
        congrArg (Equiv.Perm.sign (Equiv.swap 0 i) • ·)
          (θ.toAlternatingMap.map_perm Y (Equiv.swap 0 i)).symm
    _ = 0 := by
        rw [(funext fun j => Fin.cases (by simp [Y]) (fun j => by
          simp [Y, Equiv.swap_apply_eq_iff, Fin.succ_ne_zero]) j :
          Y ∘ Equiv.swap 0 i = Fin.cons (v (X i)) fun j => h (X (Equiv.swap 0 i j.succ))), hθ,
          smul_zero]

end Cons

section Rank

variable {K M M' N ι : Type*} [Field K]
  [AddCommGroup M] [Module K M] [TopologicalSpace M]
  [AddCommGroup M'] [Module K M'] [TopologicalSpace M']
  [AddCommGroup N] [Module K N] [TopologicalSpace N] [Fintype ι]

/-- More slots than the rank kill an alternating map: its arguments are linearly dependent,
`AlternatingMap.map_linearDependent`, of which this is the continuous twin. -/
lemma eq_zero_of_rank_lt (f : M [⋀^ι]→L[K] N) (h : Module.rank K M < Fintype.card ι) :
    f = 0 :=
  ext fun v => by
    rw [coe_zero, Pi.zero_apply]
    refine f.toAlternatingMap.map_linearDependent v fun hli => h.not_ge ?_
    have hcard := hli.cardinal_lift_le_rank
    rwa [Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.nat_le_lift_iff] at hcard

variable [ContinuousAdd N] [ContinuousConstSMul K N] [DecidableEq ι]

/-- A component whose horizontal slots outnumber the rank of the horizontal half vanishes: the
`s`-th component fills `card ι - s` slots from the range of `h`, and if that range has smaller
rank those slots are linearly dependent. -/
lemma splitProj_eq_zero_of_rank_range_lt (h v : M' →L[K] M) (s : ℕ) (θ : M [⋀^ι]→L[K] N)
    (hh : Module.rank K (LinearMap.range (h : M' →ₗ[K] M)) <
      ((Fintype.card ι - s : ℕ) : Cardinal)) :
    splitProj h v s θ = 0 := by
  ext X
  rw [splitProj_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [ContinuousMultilinearMap.mixedComp_apply]
  refine θ.toAlternatingMap.map_linearDependent _ fun hli => hh.not_ge ?_
  have hoff : LinearIndependent K fun j : ↥(Sᶜ) =>
      (⟨h (X j), LinearMap.mem_range_self _ _⟩ : LinearMap.range (h : M' →ₗ[K] M)) := by
    refine LinearIndependent.of_comp (LinearMap.range (h : M' →ₗ[K] M)).subtype ?_
    have hfun : (fun j => if j ∈ S then v (X j) else h (X j)) ∘ ((↑) : ↥(Sᶜ) → ι) =
        (LinearMap.range (h : M' →ₗ[K] M)).subtype ∘
          fun j : ↥(Sᶜ) => ⟨h (X j), LinearMap.mem_range_self _ _⟩ :=
      funext fun j => by simp [Finset.mem_compl.mp j.2]
    exact hfun ▸ hli.comp ((↑) : ↥(Sᶜ) → ι) Subtype.val_injective
  have hcard := hoff.cardinal_lift_le_rank
  rwa [Cardinal.mk_coe_finset, Cardinal.lift_natCast, Finset.card_compl,
    (Finset.mem_powersetCard.mp hS).2, Cardinal.nat_le_lift_iff] at hcard

end Rank

section Intertwined

variable {R M M₁ M₂ N ι : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid M₁] [Module R M₁] [TopologicalSpace M₁]
  [AddCommMonoid M₂] [Module R M₂] [TopologicalSpace M₂]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul R N]
  [DecidableEq ι] [Fintype ι]

/-- The components of a component. For a splitting of the source intertwined with one of the
target — `d ∘ a = 0` and `c ∘ b = 0` — the `t`-th component of the `s`-th component is the `s`-th
component of the composite splitting when `t = s`, and zero otherwise. -/
lemma splitProj_splitProj {a b : M₂ →L[R] M₁} {c d : M₁ →L[R] M}
    (hda : d ∘L a = 0) (hcb : c ∘L b = 0) (s t : ℕ) (θ : M [⋀^ι]→L[R] N) :
    splitProj a b t (splitProj c d s θ) =
      if s = t then splitProj (c ∘L a) (d ∘L b) s θ else 0 := by
  have hcomp : (splitProj a b t (splitProj c d s θ)).toContinuousMultilinearMap
      = ∑ T ∈ Finset.univ.powersetCard t, ∑ S ∈ Finset.univ.powersetCard s,
          mixedComp a b T (mixedComp c d S θ.toContinuousMultilinearMap) := by
    rw [toContinuousMultilinearMap_splitProj]
    exact Finset.sum_congr rfl fun T _ => by
      rw [toContinuousMultilinearMap_splitProj, mixedComp_sum]
  rcases eq_or_ne s t with rfl | hst
  · rw [ite_eq_left rfl]
    apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
    rw [hcomp, toContinuousMultilinearMap_splitProj]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.sum_eq_single T (fun S hS hSne => mixedComp_mixedComp_of_ne' hda hcb hSne _)
      fun hTn => absurd hT hTn]
    exact mixedComp_mixedComp_self' a b c d T _
  · rw [ite_eq_right hst]
    apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
    rw [hcomp]
    refine (Finset.sum_eq_zero fun T hT => Finset.sum_eq_zero fun S hS => ?_).trans rfl
    refine mixedComp_mixedComp_of_ne' hda hcb (fun hTS => hst ?_) _
    rw [Finset.mem_powersetCard] at hT hS
    rw [← hS.2, ← hT.2, hTS]

end Intertwined

section Projectors

variable {R M N ι : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M] [ContinuousAdd M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul R N]
  [DecidableEq ι] [Fintype ι]

omit [ContinuousAdd M] in
/-- The homogeneous components of a splitting into orthogonal idempotents are orthogonal: the
composite of two is a double sum of mixed composites indexed by pairs of subsets, and only the
diagonal pairs survive. -/
lemma splitProj_comp_splitProj_apply {h v : M →L[R] M} (hh : h ∘L h = h) (hv : v ∘L v = v)
    (hhv : h ∘L v = 0) (hvh : v ∘L h = 0) (s t : ℕ) (θ : M [⋀^ι]→L[R] N) :
    splitProj h v t (splitProj h v s θ) = if s = t then splitProj h v s θ else 0 := by
  have hcomp : (splitProj h v t (splitProj h v s θ)).toContinuousMultilinearMap
      = ∑ T ∈ Finset.univ.powersetCard t, ∑ S ∈ Finset.univ.powersetCard s,
          mixedComp h v T (mixedComp h v S θ.toContinuousMultilinearMap) := by
    rw [toContinuousMultilinearMap_splitProj]
    exact Finset.sum_congr rfl fun T _ => by
      rw [toContinuousMultilinearMap_splitProj, mixedComp_sum]
  rcases eq_or_ne s t with rfl | hst
  · rw [ite_eq_left rfl]
    apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
    rw [hcomp, toContinuousMultilinearMap_splitProj]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.sum_eq_single T (fun S hS hSne => mixedComp_mixedComp_of_ne hhv hvh hSne.symm _)
      fun hTn => absurd hT hTn]
    exact mixedComp_mixedComp_self hh hv T _
  · rw [ite_eq_right hst]
    apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
    rw [hcomp]
    refine (Finset.sum_eq_zero fun T hT => Finset.sum_eq_zero fun S hS => ?_).trans rfl
    refine mixedComp_mixedComp_of_ne hhv hvh (fun hTS => hst ?_) _
    rw [Finset.mem_powersetCard] at hT hS
    rw [← hS.2, ← hT.2, hTS]

/-- The homogeneous components are complete orthogonal idempotents of the endomorphism ring of
alternating forms, indexed by the possible vertical degrees `0, …, #ι`.  This is the projector
family a first-quadrant bigrading of forms is read off from; the degree bound is supplied as an
equation so that the index type is the `Fin (r + 1)` such a bigrading uses.

Idempotency of `h` and `v` is not assumed: it follows from orthogonality and `h + v = 1`. -/
lemma completeOrthogonalIdempotents_splitProj {n : ℕ} (hn : Fintype.card ι = n)
    {h v : M →L[R] M} (hhv : h ∘L v = 0) (hvh : v ∘L h = 0)
    (hsum : h + v = ContinuousLinearMap.id R M) :
    CompleteOrthogonalIdempotents
      (fun s : Fin (n + 1) => (splitProj h v s.val : Module.End R (M [⋀^ι]→L[R] N))) := by
  have hh : h ∘L h = h := by
    simpa [ContinuousLinearMap.comp_add, hhv] using
      congrArg (fun f : M →L[R] M => h ∘L f) hsum
  have hv : v ∘L v = v := by
    simpa [ContinuousLinearMap.comp_add, hvh] using
      congrArg (fun f : M →L[R] M => v ∘L f) hsum
  refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨fun s t hst => ?_, ?_⟩
  · refine LinearMap.ext fun θ => ?_
    have hdiag := splitProj_comp_splitProj_apply hh hv hhv hvh t.val s.val θ
    rw [ite_eq_right fun hc => hst (Fin.val_injective hc.symm)] at hdiag
    simpa [mul_apply_eq_comp] using hdiag
  · refine LinearMap.ext fun θ => ?_
    have hone : ∑ s : Fin (n + 1), splitProj h v s.val θ
        = ∑ s ∈ Finset.range (n + 1), splitProj h v s θ :=
      Fin.sum_univ_eq_sum_range (fun k => splitProj h v k θ) (n + 1)
    have hfull := sum_splitProj (N := N) (ι := ι) h v θ
    rw [hsum] at hfull
    simp only [LinearMap.sum_apply, one_apply_eq_self]
    rw [hone, ← hn, hfull]
    ext X
    simp [compContinuousLinearMap_apply]

end Projectors

section FiniteRank

variable {R M E N ι : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [ContinuousAdd M]
  [AddCommGroup E] [Module R E] [TopologicalSpace E] [Module.Finite R E]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul R N]
  [Module.IsTorsionFree R N] [DecidableEq ι] [Fintype ι]

/-- Top degree. A form of pure type `t` for a splitting `h + v = 1` whose horizontal half
factors through a module `E` of finite rank vanishes once it has more than `finrank E` horizontal
slots: every mixed composite of the pure component evaluates the form on a family whose
`#ι - t > finrank E` horizontal members lie in the image of `E`, hence is linearly dependent. -/
lemma eq_zero_of_splitProj_of_finrank_add_lt {h v : M →L[R] M}
    (hsum : h + v = ContinuousLinearMap.id R M) (p : M →L[R] E) (j : E →L[R] M)
    (hjp : h = j ∘L p) {t : ℕ} {γ : M [⋀^ι]→L[R] N}
    (hγ : ∀ t', t' ≠ t → splitProj h v t' γ = 0)
    (hcard : Module.finrank R E + t < Fintype.card ι) : γ = 0 := by
  ext X
  have hX : γ X = ∑ S ∈ univ.powersetCard t, mixedComp h v S γ.toContinuousMultilinearMap X := by
    have h1 := congrArg (fun θ : M [⋀^ι]→L[R] N => θ X) (sum_splitProj h v γ)
    simp only [ContinuousAlternatingMap.sum_apply, hsum, compContinuousLinearMap_apply,
      ContinuousLinearMap.coe_id', Function.id_comp] at h1
    rw [← h1, Finset.sum_eq_single t (fun s _ hs => by rw [hγ s hs]; rfl)
      (fun ht => absurd (Finset.mem_range.mpr (by omega)) ht)]
    exact splitProj_apply h v t γ X
  refine hX.trans ((Finset.sum_eq_zero fun S hS => ?_).trans rfl)
  rw [mixedComp_apply]
  refine γ.toAlternatingMap.map_linearDependent _ fun hli => ?_
  have hli' : LinearIndependent R fun i : (Sᶜ : Finset ι) => p (X i) := by
    refine LinearIndependent.of_comp j.toLinearMap ?_
    have hcomp : ((fun i => if i ∈ S then v (X i) else h (X i)) ∘
        fun i : (Sᶜ : Finset ι) => (i : ι)) =
          ⇑j.toLinearMap ∘ fun i : (Sᶜ : Finset ι) => p (X i) := by
      funext i
      have hi : (i : ι) ∉ S := Finset.mem_compl.mp i.2
      simp [Function.comp, hi, hjp]
    have := hli.comp (fun i : (Sᶜ : Finset ι) => (i : ι)) Subtype.val_injective
    rwa [hcomp] at this
  have := hli'.fintype_card_le_finrank
  rw [Fintype.card_coe, Finset.card_compl, (Finset.mem_powersetCard.mp hS).2] at this
  omega

end FiniteRank

end ContinuousAlternatingMap
