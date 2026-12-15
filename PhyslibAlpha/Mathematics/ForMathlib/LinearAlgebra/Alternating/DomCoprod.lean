/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Sort
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import PhyslibAlpha.Mathematics.ForMathlib.GroupTheory.Perm.Subgroup

/-!
# The exterior product of alternating maps: bilinearity, shuffles, and the graded algebra

The tensor-valued exterior product is Mathlib's `AlternatingMap.domCoprod`.

## i. Overview

It is bilinear, and
an empty block contributes a single shuffle, so the product is then the tensor of the two values.
With a one-slot left factor the shuffles are the positions of that slot, represented by
`Fin.cycleRange`, and the product is the alternating sum of Bourbaki, *Variétés* 7.8.2, in the
determinant convention of 7.8.3 (2).

On `Fin`-indexed maps with coefficients paired by a bilinear map `B`, the exterior product is
`AlternatingMap.wedgeₗ`. At arbitrary degrees the cosets of `Equiv.Perm.ModSumCongr (Fin a) (Fin b)`
are the `a`-element subsets of `Fin (a + b)`, each carrying the sign of the block-monotone
permutation `Finset.shufflePerm`. Splitting the resulting shuffle expansion by whether slot `0`
lands in the left block gives the Koszul rule (Bourbaki 7.8.4 (6)), the graded Leibniz identities
behind `d (ω ∧ η) = d ω ∧ η + (-1) ^ a • ω ∧ d η` (Bourbaki 8.3.5 (10)), associativity, graded
commutativity and the unit laws.

* `AlternatingMap.wedgeₗ`: the exterior product of alternating maps on `Fin a` and `Fin b` with
  coefficients paired by `B`, linear in `B` and in each factor.
* `Finset.shufflePerm`: the block-monotone permutation of `Fin n` named by an `(a, b)`-shuffle.
* `Equiv.Perm.modSumCongrEquivFinsetCard`: the cosets of `Equiv.Perm.ModSumCongr (Fin a) (Fin b)`
  as the `a`-element subsets of `Fin n`.

**Implementation notes**

Everything is division-free: the shuffle sum weights by a sign, so `CommSemiring` suffices for the
product and its laws, and the Leibniz identities ask `CommRing` only because Mathlib defines
`alternatizeUncurryFin` over a ring. Bourbaki's 7.8 assumes characteristic `0` or finite rank;
here neither enters. Associativity is an induction on the total degree, peeling slot `0` by the
Koszul rule; commutativity pairs each shuffle with its complement, whose signs differ by
`Finset.sign_shufflePerm_compl`.

## ii. Key results

* `AlternatingMap.domCoprod_ofSubsingleton_apply`: the `(1, k)`-shuffle sum.
* `AlternatingMap.domCoprod_ofSubsingleton_curryLeft`: the Koszul rule at left degree one, for an
  arbitrary coefficient pairing.
* `AlternatingMap.domDomCongr_finCongr_wedgeₗ_apply`: the shuffle expansion of `wedgeₗ`.
* `AlternatingMap.curryLeft_wedgeₗ`: the Koszul rule at arbitrary degrees.
* `AlternatingMap.alternatizeUncurryFin_wedgeₗ_left`,
  `AlternatingMap.alternatizeUncurryFin_wedgeₗ_right`: the graded Leibniz identities, which
  alternatize partial applications of `wedgeₗ`.
* `AlternatingMap.wedgeₗ_assoc`: associativity, for four pairings with
  `B₁₂₃ (B₁₂ x y) z = B₁₂₃' x (B₂₃ y z)`; no pairing is assumed associative.
* `AlternatingMap.wedgeₗ_comm`: graded commutativity with the Koszul sign `(-1) ^ (a * b)`.
* `AlternatingMap.wedgeₗ_fin_zero_left`, `AlternatingMap.wedgeₗ_fin_zero_right`: the unit laws.

## iii. Table of contents

- A. The exterior product of alternating maps
- B. Shuffles of `Fin n` as subsets
- C. `ModSumCongr` cosets are shuffles
- D. Contractions and alternatization of `Fin`-indexed alternating maps
- E. The exterior product

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 7.8.2–7.8.4
  and 8.3.5.
-/

/-!
## A. The exterior product of alternating maps
-/

@[expose] public section

namespace AlternatingMap

open Equiv

variable {R M F G ι κ : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

@[simp] lemma domCoprod_add_left (f₁ f₂ : M [⋀^ι]→ₗ[R] F) (g : M [⋀^κ]→ₗ[R] G) :
    (f₁ + f₂).domCoprod g = f₁.domCoprod g + f₂.domCoprod g := by
  rw [← domCoprod'_apply, ← domCoprod'_apply, ← domCoprod'_apply,
    TensorProduct.add_tmul, map_add]

@[simp] lemma domCoprod_add_right (f : M [⋀^ι]→ₗ[R] F) (g₁ g₂ : M [⋀^κ]→ₗ[R] G) :
    f.domCoprod (g₁ + g₂) = f.domCoprod g₁ + f.domCoprod g₂ := by
  rw [← domCoprod'_apply, ← domCoprod'_apply, ← domCoprod'_apply,
    TensorProduct.tmul_add, map_add]

@[simp] lemma domCoprod_smul_left (c : R) (f : M [⋀^ι]→ₗ[R] F) (g : M [⋀^κ]→ₗ[R] G) :
    (c • f).domCoprod g = c • f.domCoprod g := by
  rw [← domCoprod'_apply, ← domCoprod'_apply, ← TensorProduct.smul_tmul', map_smul]

@[simp] lemma domCoprod_smul_right (c : R) (f : M [⋀^ι]→ₗ[R] F) (g : M [⋀^κ]→ₗ[R] G) :
    f.domCoprod (c • g) = c • f.domCoprod g := by
  rw [← domCoprod'_apply, ← domCoprod'_apply, TensorProduct.tmul_smul, map_smul]

/-- An empty right block contributes one shuffle, so the product is the tensor of the values. -/
lemma domCoprod_apply_of_isEmpty_right [IsEmpty κ] (f : M [⋀^ι]→ₗ[R] F)
    (g : M [⋀^κ]→ₗ[R] G) (v : ι ⊕ κ → M) :
    f.domCoprod g v = f (v ∘ Sum.inl) ⊗ₜ[R] g (v ∘ Sum.inr) := by
  have : Subsingleton (Perm.ModSumCongr ι κ) :=
    Fintype.card_le_one_iff_subsingleton.mp (by simp [Perm.sumCongrHom.card_quotient])
  rw [domCoprod_apply, _root_.sum_apply,
    Fintype.sum_subsingleton (ι := Perm.ModSumCongr ι κ) _ (Quotient.mk'' 1),
    domCoprod.summand_mk'']
  simp [Function.comp_def]

/-- An empty left block contributes one shuffle, so the product is the tensor of the values. -/
lemma domCoprod_apply_of_isEmpty_left [IsEmpty ι] (f : M [⋀^ι]→ₗ[R] F)
    (g : M [⋀^κ]→ₗ[R] G) (v : ι ⊕ κ → M) :
    f.domCoprod g v = f (v ∘ Sum.inl) ⊗ₜ[R] g (v ∘ Sum.inr) := by
  have : Subsingleton (Perm.ModSumCongr ι κ) :=
    Fintype.card_le_one_iff_subsingleton.mp (by simp [Perm.sumCongrHom.card_quotient])
  rw [domCoprod_apply, _root_.sum_apply,
    Fintype.sum_subsingleton (ι := Perm.ModSumCongr ι κ) _ (Quotient.mk'' 1),
    domCoprod.summand_mk'']
  simp [Function.comp_def]

variable {k : ℕ}

/-- The `(1, k)`-shuffle sum: with a one-slot left factor the cosets of `Perm.ModSumCongr` are
indexed by the position of that slot, and exterior multiplication is the alternating sum over it
(Bourbaki, *Variétés* 7.8.2, in the determinant convention of 7.8.3 (2)). -/
lemma domCoprod_ofSubsingleton_apply (a : M →ₗ[R] F) (g : M [⋀^Fin k]→ₗ[R] G)
    (w : Fin (k + 1) → M) :
    (ofSubsingleton R M F (0 : Fin 1) a).domCoprod g
        (w ∘ finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))) =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • (a (w i) ⊗ₜ[R] g (i.removeNth w)) := by
  set e : Fin 1 ⊕ Fin k ≃ Fin (k + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))
    with he
  have hel (z : Fin 1) : e (Sum.inl z) = 0 := by
    rw [Subsingleton.elim z 0]; ext; simp [he]
  have her (j : Fin k) : e (Sum.inr j) = j.succ := by ext; simp [he]
  set σ : Fin (k + 1) → Perm (Fin 1 ⊕ Fin k) := fun i => e.symm.permCongr (i.cycleRange)⁻¹
    with hσ
  have hσl (i : Fin (k + 1)) (z : Fin 1) : σ i (Sum.inl z) = e.symm i := by
    have h : i.cycleRange.symm (0 : Fin (k + 1)) = i := Fin.cycleRange_symm_zero i
    simp [hσ, hel z, h]
  have hσr (i : Fin (k + 1)) (j : Fin k) : σ i (Sum.inr j) = e.symm (i.succAbove j) := by
    have h : i.cycleRange.symm j.succ = i.succAbove j := Fin.cycleRange_symm_succ i j
    simp [hσ, her j, h]
  have hsign (i : Fin (k + 1)) : Perm.sign (σ i) = (-1 : ℤˣ) ^ (i : ℕ) := by
    simp [hσ, Fin.sign_cycleRange]
  have hinj : Function.Injective
      fun i => (Quotient.mk'' (σ i) : Perm.ModSumCongr (Fin 1) (Fin k)) := by
    intro i j hij
    rw [Quotient.eq'', QuotientGroup.leftRel_apply] at hij
    obtain ⟨⟨τ₁, τ₂⟩, hτ⟩ := hij
    have h0 := congrArg (fun p : Perm (Fin 1 ⊕ Fin k) => p (Sum.inl 0)) hτ
    simp only [Perm.sumCongrHom_apply, Perm.sumCongr_apply, Sum.map_inl,
      Subsingleton.elim (τ₁ 0) 0, Perm.mul_apply, hσl] at h0
    have h1 : σ i (Sum.inl 0) = e.symm j := by
      rw [h0, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rw [hσl] at h1
    exact e.symm.injective h1
  have hcard : Fintype.card (Fin (k + 1)) =
      Fintype.card (Perm.ModSumCongr (Fin 1) (Fin k)) := by
    simp [Perm.sumCongrHom.card_quotient, Nat.add_comm]
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩
  rw [AlternatingMap.domCoprod_apply, _root_.sum_apply]
  refine (Fintype.sum_bijective _ hbij _ _ fun i => ?_).symm
  have hleft : w (e (σ i (Sum.inl 0))) = w i := by rw [hσl, Equiv.apply_symm_apply]
  have hright : (fun j : Fin k => w (e (σ i (Sum.inr j)))) = i.removeNth w := by
    funext j; rw [hσr, Equiv.apply_symm_apply]; rfl
  have hconv (x : TensorProduct R F G) : Perm.sign (σ i) • x = (-1 : ℤ) ^ (i : ℕ) • x := by
    rw [hsign, Units.smul_def, Units.val_pow_eq_pow_val]
    simp
  rw [domCoprod.summand_mk'']
  simp [Function.comp_def, hleft, hright, hconv]

/-- Koszul rule at left degree one, for an arbitrary coefficient pairing: contracting a product
whose left factor is a one-form splits off the value of that form and pushes the contraction
into the right factor (Bourbaki, *Variétés* 7.8.4 (6) with `d = 1`). -/
lemma domCoprod_ofSubsingleton_curryLeft (a : M →ₗ[R] F) (g : M [⋀^Fin (k + 1)]→ₗ[R] G)
    (x : M) (u : Fin (k + 1) → M) :
    (ofSubsingleton R M F (0 : Fin 1) a).domCoprod g
        (Fin.cons x u ∘ finSumFinEquiv.trans (finCongr (Nat.add_comm 1 (k + 1)))) =
      a x ⊗ₜ[R] g u -
        ((ofSubsingleton R M F (0 : Fin 1) a).domCoprod (g.curryLeft x))
          (u ∘ finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))) := by
  rw [domCoprod_ofSubsingleton_apply, domCoprod_ofSubsingleton_apply, Fin.sum_univ_succ]
  have hs (j : Fin (k + 1)) :
      Fin.removeNth (α := fun _ : Fin (k + 2) => M) j.succ (Fin.cons x u) =
        Fin.cons x (Fin.removeNth j u) :=
    Fin.cons_comp_succ_succAbove x u j
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.removeNth_zero, Fin.tail_cons, hs, Fin.val_zero,
    Fin.val_succ, pow_zero, one_smul, pow_succ, curryLeft_apply_apply, neg_smul, mul_neg, mul_one]
  simp only [sub_eq_add_neg, Finset.sum_neg_distrib]
  rfl

end AlternatingMap

/-!
## B. Shuffles of `Fin n` as subsets

An `(a, b)`-shuffle of `Fin n` (`a + b = n`) is recorded by the subset `s` of cardinality `a`
occupied by the first block; `Finset.shufflePerm` is the block-monotone permutation it names.
These are the cosets of `Equiv.Perm.ModSumCongr` indexing `AlternatingMap.domCoprod`, made
concrete enough to reindex by `Finset.sum_bij'`.
-/

namespace Finset

variable {n a b : ℕ}

lemma card_compl_of_card_eq {s : Finset (Fin n)} (ha : s.card = a) (hab : a + b = n) :
    sᶜ.card = b := by
  have h := card_add_card_compl s
  rw [ha, Fintype.card_fin] at h
  omega

lemma _root_.finSumEquivOfFinset_symm_mem {α : Type*} [DecidableEq α] [Fintype α]
    [LinearOrder α] {m k : ℕ} {s : Finset α} {hm : s.card = m} {hk : sᶜ.card = k} {x : α}
    (hx : x ∈ s) : ∃ i, (finSumEquivOfFinset hm hk).symm x = Sum.inl i := by
  rcases h : (finSumEquivOfFinset hm hk).symm x with i | j
  · exact ⟨i, rfl⟩
  · refine absurd hx ?_
    have := (finSumEquivOfFinset hm hk).apply_symm_apply x
    rw [h, finSumEquivOfFinset_inr] at this
    exact mem_compl.mp (this ▸ sᶜ.orderEmbOfFin_mem hk j)

/-- The block-monotone permutation of `Fin n` named by an `(a, b)`-shuffle: it sends the first
`a` indices increasingly onto `s` and the last `b` indices increasingly onto `sᶜ`. -/
noncomputable def shufflePerm (s : Finset (Fin n)) (ha : s.card = a) (hab : a + b = n) :
    Equiv.Perm (Fin n) :=
  ((finCongr hab.symm).trans finSumFinEquiv.symm).trans
    (finSumEquivOfFinset ha (card_compl_of_card_eq ha hab))

lemma shufflePerm_apply_of_lt {s : Finset (Fin n)} (ha : s.card = a) (hab : a + b = n)
    {z : Fin n} (h : (z : ℕ) < a) :
    s.shufflePerm ha hab z = s.orderEmbOfFin ha ⟨z, h⟩ := by
  have hz : finCongr hab.symm z = Fin.castAdd b ⟨(z : ℕ), h⟩ := Fin.ext rfl
  rw [shufflePerm, Equiv.trans_apply, Equiv.trans_apply, hz,
    finSumFinEquiv_symm_apply_castAdd, finSumEquivOfFinset_inl]

lemma shufflePerm_apply_of_le {s : Finset (Fin n)} (ha : s.card = a) (hab : a + b = n)
    {z : Fin n} (h : a ≤ (z : ℕ)) :
    s.shufflePerm ha hab z =
      sᶜ.orderEmbOfFin (card_compl_of_card_eq ha hab) ⟨(z : ℕ) - a, by omega⟩ := by
  have hz : finCongr hab.symm z = Fin.natAdd a ⟨(z : ℕ) - a, by omega⟩ := Fin.ext (by simp; omega)
  rw [shufflePerm, Equiv.trans_apply, Equiv.trans_apply, hz,
    finSumFinEquiv_symm_apply_natAdd, finSumEquivOfFinset_inr]

/-!
Splitting a shuffle of `Fin (n + 1)` by whether the distinguished index `0` lies in the left
or the right block. This is the combinatorial kernel of the graded Leibniz rules.
-/

lemma map_succEmb_preimage_succ (S : Finset (Fin (n + 1))) :
    (S.preimage Fin.succ (Fin.succ_injective n).injOn).map (Fin.succEmb n) = S.erase 0 := by
  ext z
  induction z using Fin.cases with
  | zero => simp [Fin.succ_ne_zero, Fin.succEmb]
  | succ k => simp [Fin.succ_ne_zero, Fin.succEmb]

lemma card_preimage_succ_of_mem {S : Finset (Fin (n + 1))} (h0 : 0 ∈ S) :
    (S.preimage Fin.succ (Fin.succ_injective n).injOn).card = S.card - 1 := by
  have h := congrArg Finset.card (map_succEmb_preimage_succ S)
  rwa [card_map, card_erase_of_mem h0] at h

lemma card_preimage_succ_of_notMem {S : Finset (Fin (n + 1))} (h0 : 0 ∉ S) :
    (S.preimage Fin.succ (Fin.succ_injective n).injOn).card = S.card := by
  have h := congrArg Finset.card (map_succEmb_preimage_succ S)
  rwa [card_map, erase_eq_of_notMem h0] at h

lemma insert_zero_map_succEmb_preimage {S : Finset (Fin (n + 1))} (h0 : 0 ∈ S) :
    insert 0 ((S.preimage Fin.succ (Fin.succ_injective n).injOn).map (Fin.succEmb n)) = S := by
  rw [map_succEmb_preimage_succ, insert_erase h0]

lemma map_succEmb_preimage_of_notMem {S : Finset (Fin (n + 1))} (h0 : 0 ∉ S) :
    (S.preimage Fin.succ (Fin.succ_injective n).injOn).map (Fin.succEmb n) = S := by
  rw [map_succEmb_preimage_succ, erase_eq_of_notMem h0]

lemma preimage_succ_insert_zero_map (s : Finset (Fin n)) :
    (insert 0 (s.map (Fin.succEmb n))).preimage Fin.succ (Fin.succ_injective n).injOn = s := by
  ext k
  simp [Fin.succ_ne_zero, Fin.succEmb]

lemma compl_insert_zero_map_succEmb (s : Finset (Fin n)) :
    (insert (0 : Fin (n + 1)) (s.map (Fin.succEmb n)))ᶜ = sᶜ.map (Fin.succEmb n) := by
  ext z
  induction z using Fin.cases with
  | zero => simp [Fin.succEmb]
  | succ k => simp [Fin.succ_ne_zero, Fin.succEmb]

lemma compl_map_succEmb (s : Finset (Fin n)) :
    ((s.map (Fin.succEmb n))ᶜ : Finset (Fin (n + 1))) = insert 0 (sᶜ.map (Fin.succEmb n)) := by
  ext z
  induction z using Fin.cases with
  | zero => simp [Fin.succEmb]
  | succ k => simp [Fin.succ_ne_zero, Fin.succEmb]

/-- Prepending zero to the successors of a strictly increasing tuple preserves strict
monotonicity. -/
lemma _root_.StrictMono.fin_cons_zero_succ {k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) :
    StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ f) : Fin (k + 1) → Fin (n + 1)) := by
  intro i j hij
  induction j using Fin.cases with
  | zero => exact absurd hij (Fin.not_lt_zero i)
  | succ j' =>
    induction i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, Fin.cons_succ]
      exact Fin.succ_pos _
    | succ i' =>
      rw [Fin.cons_succ, Fin.cons_succ]
      exact Fin.strictMono_succ (hf (Fin.succ_lt_succ_iff.mp hij))

lemma orderEmbOfFin_map_succEmb (s : Finset (Fin n)) (ha : s.card = a)
    (h₁ : (s.map (Fin.succEmb n)).card = a) :
    ⇑((s.map (Fin.succEmb n)).orderEmbOfFin h₁) = Fin.succ ∘ ⇑(s.orderEmbOfFin ha) :=
  (orderEmbOfFin_unique h₁ (fun x => mem_map_of_mem _ (orderEmbOfFin_mem s ha x))
    (Fin.strictMono_succ.comp (s.orderEmbOfFin ha).strictMono)).symm

lemma orderEmbOfFin_insert_zero_map_succEmb (s : Finset (Fin n)) (ha : s.card = a)
    (h₁ : (insert 0 (s.map (Fin.succEmb n))).card = a + 1) :
    ⇑((insert 0 (s.map (Fin.succEmb n))).orderEmbOfFin h₁) =
      Fin.cons 0 (Fin.succ ∘ ⇑(s.orderEmbOfFin ha)) :=
  (orderEmbOfFin_unique h₁
    (fun x => by
      induction x using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact mem_insert_self _ _
      | succ k =>
        rw [Fin.cons_succ]
        exact mem_insert_of_mem (mem_map_of_mem _ (orderEmbOfFin_mem s ha k)))
    ((s.orderEmbOfFin ha).strictMono.fin_cons_zero_succ)).symm

lemma orderEmbOfFin_compl_insert_zero_map_succEmb (s : Finset (Fin n)) (hb : sᶜ.card = b)
    (h₁ : ((insert 0 (s.map (Fin.succEmb n)))ᶜ).card = b) :
    ⇑(((insert 0 (s.map (Fin.succEmb n)))ᶜ).orderEmbOfFin h₁) =
      Fin.succ ∘ ⇑(sᶜ.orderEmbOfFin hb) :=
  (orderEmbOfFin_unique h₁
    (fun x => by
      rw [compl_insert_zero_map_succEmb]
      exact mem_map_of_mem _ (orderEmbOfFin_mem _ hb x))
    (Fin.strictMono_succ.comp ((sᶜ).orderEmbOfFin hb).strictMono)).symm

lemma orderEmbOfFin_compl_map_succEmb (s : Finset (Fin n)) (hb : sᶜ.card = b)
    (h₁ : ((s.map (Fin.succEmb n))ᶜ).card = b + 1) :
    ⇑(((s.map (Fin.succEmb n))ᶜ).orderEmbOfFin h₁) =
      Fin.cons 0 (Fin.succ ∘ ⇑(sᶜ.orderEmbOfFin hb)) :=
  (orderEmbOfFin_unique h₁
    (fun x => by
      rw [compl_map_succEmb]
      induction x using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact mem_insert_self _ _
      | succ k =>
        rw [Fin.cons_succ]
        exact mem_insert_of_mem (mem_map_of_mem _ (orderEmbOfFin_mem _ hb k)))
    (((sᶜ).orderEmbOfFin hb).strictMono.fin_cons_zero_succ)).symm

section ConsComp

variable {α : Type*} (x : α) (v : Fin n → α)

lemma cons_comp_orderEmbOfFin_insert_zero_map_succEmb (s : Finset (Fin n)) (ha : s.card = a)
    (h₁ : (insert 0 (s.map (Fin.succEmb n))).card = a + 1) :
    Fin.cons x v ∘ ⇑((insert 0 (s.map (Fin.succEmb n))).orderEmbOfFin h₁) =
      Fin.cons x (v ∘ ⇑(s.orderEmbOfFin ha)) := by
  rw [orderEmbOfFin_insert_zero_map_succEmb s ha h₁]
  funext i
  induction i using Fin.cases with
  | zero => rw [Function.comp_apply, Fin.cons_zero, Fin.cons_zero, Fin.cons_zero]
  | succ k =>
    rw [Function.comp_apply, Fin.cons_succ, Fin.cons_succ, Function.comp_apply, Fin.cons_succ]
    rfl

lemma cons_comp_orderEmbOfFin_map_succEmb (s : Finset (Fin n)) (ha : s.card = a)
    (h₁ : (s.map (Fin.succEmb n)).card = a) :
    Fin.cons x v ∘ ⇑((s.map (Fin.succEmb n)).orderEmbOfFin h₁) = v ∘ ⇑(s.orderEmbOfFin ha) := by
  rw [orderEmbOfFin_map_succEmb s ha h₁]
  funext i
  rw [Function.comp_apply, Function.comp_apply, Fin.cons_succ, Function.comp_apply]

lemma cons_comp_orderEmbOfFin_compl_insert_zero_map_succEmb (s : Finset (Fin n))
    (hb : sᶜ.card = b) (h₁ : ((insert 0 (s.map (Fin.succEmb n)))ᶜ).card = b) :
    Fin.cons x v ∘ ⇑(((insert 0 (s.map (Fin.succEmb n)))ᶜ).orderEmbOfFin h₁) =
      v ∘ ⇑((sᶜ).orderEmbOfFin hb) := by
  rw [orderEmbOfFin_compl_insert_zero_map_succEmb s hb h₁]
  funext i
  rw [Function.comp_apply, Function.comp_apply, Fin.cons_succ, Function.comp_apply]

lemma cons_comp_orderEmbOfFin_compl_map_succEmb (s : Finset (Fin n)) (hb : sᶜ.card = b)
    (h₁ : ((s.map (Fin.succEmb n))ᶜ).card = b + 1) :
    Fin.cons x v ∘ ⇑(((s.map (Fin.succEmb n))ᶜ).orderEmbOfFin h₁) =
      Fin.cons x (v ∘ ⇑((sᶜ).orderEmbOfFin hb)) := by
  rw [orderEmbOfFin_compl_map_succEmb s hb h₁]
  funext i
  induction i using Fin.cases with
  | zero => rw [Function.comp_apply, Fin.cons_zero, Fin.cons_zero, Fin.cons_zero]
  | succ k =>
    rw [Function.comp_apply, Fin.cons_succ, Fin.cons_succ, Function.comp_apply, Fin.cons_succ]
    rfl

end ConsComp

/-- Adding the distinguished index `0` to the left block extends the shuffle permutation by
fixing `0`. -/
lemma shufflePerm_insert_zero_map_succEmb (s : Finset (Fin n)) (ha : s.card = a)
    (hab : a + b = n) (h₁ : (insert 0 (s.map (Fin.succEmb n))).card = a + 1)
    (h₂ : (a + 1) + b = n + 1) :
    Finset.shufflePerm (insert 0 (s.map (Fin.succEmb n))) h₁ h₂ =
      Equiv.Perm.decomposeFin.symm (0, s.shufflePerm ha hab) := by
  refine Equiv.ext fun z => ?_
  induction z using Fin.cases with
  | zero =>
    rw [Equiv.Perm.decomposeFin_symm_apply_zero,
      shufflePerm_apply_of_lt h₁ h₂ (Nat.succ_pos a : ((0 : Fin (n + 1)) : ℕ) < a + 1),
      orderEmbOfFin_insert_zero_map_succEmb s ha h₁]
    simp
  | succ k =>
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
    rcases lt_or_ge ((k : ℕ)) a with hk | hk
    · have hlt : ((Fin.succ k : Fin (n + 1)) : ℕ) < a + 1 := by
        rw [Fin.val_succ]; omega
      rw [shufflePerm_apply_of_lt h₁ h₂ hlt, orderEmbOfFin_insert_zero_map_succEmb s ha h₁,
        shufflePerm_apply_of_lt ha hab hk]
      have hidx : (⟨((Fin.succ k : Fin (n + 1)) : ℕ), hlt⟩ : Fin (a + 1)) =
          Fin.succ ⟨(k : ℕ), hk⟩ := Fin.ext (by simp)
      rw [hidx, Fin.cons_succ]
      rfl
    · have hle : a + 1 ≤ ((Fin.succ k : Fin (n + 1)) : ℕ) := by
        rw [Fin.val_succ]; omega
      rw [shufflePerm_apply_of_le h₁ h₂ hle, shufflePerm_apply_of_le ha hab hk,
        orderEmbOfFin_compl_insert_zero_map_succEmb s (card_compl_of_card_eq ha hab)
          (card_compl_of_card_eq h₁ h₂)]
      exact congrArg (fun i => Fin.succ ((sᶜ).orderEmbOfFin (card_compl_of_card_eq ha hab) i))
        (Fin.ext (show (k : ℕ) + 1 - (a + 1) = (k : ℕ) - a by omega))

/-- Adding the distinguished index `0` to the right block extends the shuffle permutation by
fixing `0` and cyclically moving the marked input from position `a` to position `0`. -/
lemma shufflePerm_map_succEmb (s : Finset (Fin n)) (ha : s.card = a) (hab : a + b = n)
    (h₁ : (s.map (Fin.succEmb n)).card = a) (h₂ : a + (b + 1) = n + 1) :
    Finset.shufflePerm (s.map (Fin.succEmb n)) h₁ h₂ =
      Equiv.Perm.decomposeFin.symm (0, s.shufflePerm ha hab) *
        Fin.cycleRange (⟨a, by omega⟩ : Fin (n + 1)) := by
  refine Equiv.ext fun z => ?_
  rw [Equiv.Perm.mul_apply]
  rcases lt_trichotomy ((z : ℕ)) a with hz | hz | hz
  · rw [Fin.cycleRange_of_lt (Fin.lt_def.mpr (by simpa using hz))]
    have hz1 : z + 1 = Fin.succ ⟨(z : ℕ), by omega⟩ := by
      refine Fin.ext ?_
      rw [Fin.val_add_one_of_lt (Fin.lt_def.mpr (by simp; omega)), Fin.val_succ]
    rw [hz1, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
      shufflePerm_apply_of_lt h₁ h₂ hz, orderEmbOfFin_map_succEmb s ha h₁,
      shufflePerm_apply_of_lt ha hab (show ((⟨(z : ℕ), by omega⟩ : Fin n) : ℕ) < a from hz)]
    rfl
  · have hza : z = ⟨a, by omega⟩ := Fin.ext hz
    rw [hza, Fin.cycleRange_self, Equiv.Perm.decomposeFin_symm_apply_zero,
      shufflePerm_apply_of_le h₁ h₂ (le_refl a),
      orderEmbOfFin_compl_map_succEmb s (card_compl_of_card_eq ha hab)
        (card_compl_of_card_eq h₁ h₂)]
    simp
  · rw [Fin.cycleRange_of_gt (Fin.lt_def.mpr (by simpa using hz))]
    have hz1 : z = Fin.succ ⟨(z : ℕ) - 1, by omega⟩ :=
      Fin.ext (show (z : ℕ) = (z : ℕ) - 1 + 1 by omega)
    rw [shufflePerm_apply_of_le h₁ h₂ (by omega),
      orderEmbOfFin_compl_map_succEmb s (card_compl_of_card_eq ha hab)
        (card_compl_of_card_eq h₁ h₂)]
    conv_rhs => rw [hz1]
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
      shufflePerm_apply_of_le ha hab (show a ≤ (z : ℕ) - 1 by omega)]
    have hidx : (⟨(z : ℕ) - a, by omega⟩ : Fin (b + 1)) =
        Fin.succ ⟨(z : ℕ) - 1 - a, by omega⟩ :=
      Fin.ext (show (z : ℕ) - a = (z : ℕ) - 1 - a + 1 by omega)
    rw [hidx, Fin.cons_succ]
    exact congrArg (fun i => Fin.succ ((sᶜ).orderEmbOfFin (card_compl_of_card_eq ha hab) i))
      (Fin.ext (show (z : ℕ) - 1 - a = (z : ℕ) - 1 - a from rfl))

lemma sign_shufflePerm_insert_zero_map_succEmb (s : Finset (Fin n)) (ha : s.card = a)
    (hab : a + b = n) (h₁ : (insert 0 (s.map (Fin.succEmb n))).card = a + 1)
    (h₂ : (a + 1) + b = n + 1) :
    Equiv.Perm.sign (Finset.shufflePerm (insert 0 (s.map (Fin.succEmb n))) h₁ h₂) =
      Equiv.Perm.sign (s.shufflePerm ha hab) := by
  rw [shufflePerm_insert_zero_map_succEmb s ha hab h₁ h₂, Equiv.Perm.decomposeFin.symm_sign,
    ite_eq_left rfl, one_mul]

lemma sign_shufflePerm_map_succEmb (s : Finset (Fin n)) (ha : s.card = a) (hab : a + b = n)
    (h₁ : (s.map (Fin.succEmb n)).card = a) (h₂ : a + (b + 1) = n + 1) :
    Equiv.Perm.sign (Finset.shufflePerm (s.map (Fin.succEmb n)) h₁ h₂) =
      (-1) ^ a * Equiv.Perm.sign (s.shufflePerm ha hab) := by
  rw [shufflePerm_map_succEmb s ha hab h₁ h₂, map_mul, Equiv.Perm.decomposeFin.symm_sign,
    ite_eq_left rfl, one_mul, Fin.sign_cycleRange, mul_comm]

/-- The signs of the shuffles of a subset and its complement multiply to the sign of
the block swap. -/
lemma sign_shufflePerm_mul_sign_compl : ∀ (n a b : ℕ) (s : Finset (Fin n))
    (ha : s.card = a) (hab : a + b = n),
    Equiv.Perm.sign (s.shufflePerm ha hab) *
      Equiv.Perm.sign (sᶜ.shufflePerm (card_compl_of_card_eq ha hab) ((Nat.add_comm b a).trans hab))
        = (-1) ^ (a * b) := by
  have shuffle_congr {n a b : ℕ} {s t : Finset (Fin n)} (h : s = t)
      (hs : s.card = a) (hab : a + b = n) :
      s.shufflePerm hs hab = t.shufflePerm (h ▸ hs) hab := by
    subst t
    rfl
  intro n
  induction n with
  | zero =>
    intro a b s ha hab
    have hb := card_compl_of_card_eq ha hab
    have h₂ := (Nat.add_comm b a).trans hab
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    rw [Subsingleton.elim (s.shufflePerm ha hab) 1,
      Subsingleton.elim (sᶜ.shufflePerm hb h₂) 1]
    simp
  | succ m ih =>
    intro a b s ha hab
    have hb := card_compl_of_card_eq ha hab
    have h₂ := (Nat.add_comm b a).trans hab
    by_cases h0 : (0 : Fin (m + 1)) ∈ s
    · obtain ⟨a₀, rfl⟩ : ∃ a₀, a = a₀ + 1 :=
        ⟨a - 1, by have := Finset.card_pos.mpr ⟨0, h0⟩; omega⟩
      set s₀ := s.preimage Fin.succ (Fin.succ_injective m).injOn with hs₀
      have hs : insert 0 (s₀.map (Fin.succEmb m)) = s :=
        Finset.insert_zero_map_succEmb_preimage h0
      have ha₀ : s₀.card = a₀ := by
        rw [hs₀, Finset.card_preimage_succ_of_mem h0, ha]
        omega
      have hab₀ : a₀ + b = m := by omega
      have hb₀ : s₀ᶜ.card = b := Finset.card_compl_of_card_eq ha₀ hab₀
      have hsc : sᶜ = (s₀ᶜ).map (Fin.succEmb m) := by
        rw [← hs, Finset.compl_insert_zero_map_succEmb]
      rw [shuffle_congr hs.symm ha hab,
        Finset.sign_shufflePerm_insert_zero_map_succEmb s₀ ha₀ hab₀ _ _,
        shuffle_congr hsc hb h₂,
        Finset.sign_shufflePerm_map_succEmb (s₀ᶜ) hb₀ (by omega) _ _,
        ← mul_assoc, mul_comm (Equiv.Perm.sign (s₀.shufflePerm ha₀ hab₀)) ((-1) ^ b),
        mul_assoc, ih a₀ b s₀ ha₀ hab₀, ← pow_add]
      congr 1
      ring
    · obtain ⟨b₀, rfl⟩ : ∃ b₀, b = b₀ + 1 :=
        ⟨b - 1, by
          have h0c : (0 : Fin (m + 1)) ∈ sᶜ := Finset.mem_compl.mpr h0
          have := Finset.card_pos.mpr ⟨0, h0c⟩
          omega⟩
      set s₀ := s.preimage Fin.succ (Fin.succ_injective m).injOn with hs₀
      have hs : s₀.map (Fin.succEmb m) = s := Finset.map_succEmb_preimage_of_notMem h0
      have ha₀ : s₀.card = a := by
        rw [hs₀, Finset.card_preimage_succ_of_notMem h0, ha]
      have hab₀ : a + b₀ = m := by omega
      have hb₀ : s₀ᶜ.card = b₀ := Finset.card_compl_of_card_eq ha₀ hab₀
      have hsc : sᶜ = insert 0 ((s₀ᶜ).map (Fin.succEmb m)) := by
        rw [← hs, Finset.compl_map_succEmb]
      rw [shuffle_congr hs.symm ha hab,
        Finset.sign_shufflePerm_map_succEmb s₀ ha₀ hab₀ _ _,
        shuffle_congr hsc hb h₂,
        Finset.sign_shufflePerm_insert_zero_map_succEmb (s₀ᶜ) hb₀ (by omega) _ _,
        mul_assoc, ih a b₀ s₀ ha₀ hab₀, ← pow_add]
      congr 1
      ring

/-- The signs of an `(a, b)`-shuffle and of its complementary `(b, a)`-shuffle differ by the
Koszul sign `(-1) ^ (a * b)`: peeling the index `0` swaps which block absorbs it. -/
lemma sign_shufflePerm_compl (s : Finset (Fin (a + b))) (ha : s.card = a) :
    Equiv.Perm.sign (sᶜ.shufflePerm (card_compl_of_card_eq ha rfl) (Nat.add_comm b a)) =
      (-1) ^ (a * b) * Equiv.Perm.sign (s.shufflePerm ha rfl) := by
  have hb : sᶜ.card = b := card_compl_of_card_eq ha rfl
  have h₂ := Nat.add_comm b a
  have h := sign_shufflePerm_mul_sign_compl (a + b) a b s ha rfl
  calc Equiv.Perm.sign (sᶜ.shufflePerm hb h₂)
      = Equiv.Perm.sign (s.shufflePerm ha rfl) * Equiv.Perm.sign (s.shufflePerm ha rfl) *
          Equiv.Perm.sign (sᶜ.shufflePerm hb h₂) := by
        rw [Int.units_mul_self, one_mul]
    _ = Equiv.Perm.sign (s.shufflePerm ha rfl) * (-1) ^ (a * b) := by
        rw [mul_assoc, h]
    _ = (-1) ^ (a * b) * Equiv.Perm.sign (s.shufflePerm ha rfl) := mul_comm _ _

end Finset

/-!
## C. `ModSumCongr` cosets are shuffles
-/

namespace Equiv.Perm

variable {n a b : ℕ}

/-- The coset space `ModSumCongr (Fin a) (Fin b)` indexing the summands of
`AlternatingMap.domCoprod` is the set of `a`-element subsets of `Fin n` (`a + b = n`): a coset is
recorded by the image of the left block. -/
noncomputable def modSumCongrEquivFinsetCard (hab : a + b = n) :
    ModSumCongr (Fin a) (Fin b) ≃ {s : Finset (Fin n) // s.card = a} where
  toFun σ :=
    Quotient.liftOn' σ
      (fun σ =>
        ⟨Finset.univ.image fun i => finSumFinEquiv.trans (finCongr hab) (σ (Sum.inl i)), by
          rw [Finset.card_image_of_injective _ fun i j hij =>
            Sum.inl_injective (σ.injective ((finSumFinEquiv.trans (finCongr hab)).injective hij)),
            Finset.card_univ, Fintype.card_fin]⟩)
      (by
        intro σ₁ σ₂ H
        rw [QuotientGroup.leftRel_apply] at H
        obtain ⟨⟨sl, sr⟩, h⟩ := H
        have h' : Equiv.sumCongr sl sr = σ₁⁻¹ * σ₂ := h
        have hσ₂ : σ₂ = σ₁ * Equiv.sumCongr sl sr := by
          rw [h', mul_inv_cancel_left]
        refine Subtype.ext ?_
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨sl.symm i, by simp [hσ₂, Perm.mul_apply]⟩
        · rintro ⟨i, rfl⟩
          exact ⟨sl i, by simp [hσ₂, Perm.mul_apply]⟩)
  invFun s :=
    Quotient.mk''
      ((finSumEquivOfFinset s.2 (Finset.card_compl_of_card_eq s.2 hab)).trans
        (finSumFinEquiv.trans (finCongr hab)).symm)
  left_inv := by
    intro σ
    induction σ using Quotient.inductionOn' with
    | h σ =>
      refine Quotient.sound' (QuotientGroup.leftRel_apply.mpr ?_)
      set e : Fin a ⊕ Fin b ≃ Fin n := finSumFinEquiv.trans (finCongr hab) with he
      set s : Finset (Fin n) := Finset.univ.image fun i => e (σ (Sum.inl i)) with hs
      have hs' : s.card = a := by
        rw [hs, Finset.card_image_of_injective _ fun i j hij =>
          Sum.inl_injective (σ.injective (e.injective hij)),
          Finset.card_univ, Fintype.card_fin]
      apply mem_sumCongrHom_range_of_perm_mapsTo_inl
      rintro x ⟨i, rfl⟩
      have hmem : e (σ (Sum.inl i)) ∈ s := by
        rw [hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, hj⟩ := finSumEquivOfFinset_symm_mem
        (hm := hs') (hk := Finset.card_compl_of_card_eq hs' hab) hmem
      refine ⟨j, ?_⟩
      show Sum.inl j =
        (((finSumEquivOfFinset hs' (Finset.card_compl_of_card_eq hs' hab)).trans e.symm)⁻¹ * σ)
          (Sum.inl i)
      rw [Perm.mul_apply, Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_symm]
      exact hj.symm
  right_inv := by
    rintro ⟨s, hs⟩
    refine Subtype.ext ?_
    have h : ∀ i : Fin a,
        (finSumFinEquiv.trans (finCongr hab))
          (((finSumEquivOfFinset hs (Finset.card_compl_of_card_eq hs hab)).trans
            (finSumFinEquiv.trans (finCongr hab)).symm) (Sum.inl i)) =
          s.orderEmbOfFin hs i := by
      intro i
      simp [Equiv.trans_apply]
    calc Finset.univ.image (fun i =>
          (finSumFinEquiv.trans (finCongr hab))
            (((finSumEquivOfFinset hs (Finset.card_compl_of_card_eq hs hab)).trans
              (finSumFinEquiv.trans (finCongr hab)).symm) (Sum.inl i)))
        = Finset.univ.image ⇑(s.orderEmbOfFin hs) := Finset.image_congr fun i _ => h i
      _ = s := s.image_orderEmbOfFin_univ hs

@[simp] lemma modSumCongrEquivFinsetCard_symm_apply (hab : a + b = n)
    (s : {s : Finset (Fin n) // s.card = a}) :
    (modSumCongrEquivFinsetCard hab).symm s =
      Quotient.mk''
        ((finSumEquivOfFinset s.2 (Finset.card_compl_of_card_eq s.2 hab)).trans
          (finSumFinEquiv.trans (finCongr hab)).symm) :=
  rfl

end Equiv.Perm

/-!
## D. Contractions and alternatization of `Fin`-indexed alternating maps
-/

namespace AlternatingMap

open Equiv Fin Function

section CurryLeft

variable {R : Type*} [CommSemiring R] {M N : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] {m : ℕ}

/-- An alternating form in `n + 1` arguments is determined by its contractions. -/
lemma curryLeft_injective :
    Function.Injective (curryLeft : M [⋀^Fin (m + 1)]→ₗ[R] N → M →ₗ[R] M [⋀^Fin m]→ₗ[R] N) := by
  intro f g h
  ext v
  have hv : v = Matrix.vecCons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
  rw [hv, ← curryLeft_apply_apply, ← curryLeft_apply_apply, h]

lemma curryLeft_domDomCongr_finCongr {c : ℕ} (g : M [⋀^Fin (m + 1)]→ₗ[R] N)
    (h : m + 1 = c + 1) (x : M) :
    curryLeft (g.domDomCongr (finCongr h)) x =
      (curryLeft g x).domDomCongr (finCongr (Nat.succ_injective h)) := by
  ext v
  simp only [curryLeft_apply_apply, domDomCongr_apply]
  congr 1
  funext i
  induction i using Fin.cases with
  | zero =>
    simp only [Function.comp_apply]
    rw [show (finCongr h) (0 : Fin (m + 1)) = 0 from Fin.ext rfl]
    rfl
  | succ j =>
    simp only [Function.comp_apply]
    rw [show (finCongr h) j.succ = (finCongr (Nat.succ_injective h) j).succ from Fin.ext rfl]
    rfl

end CurryLeft

section AlternatizeUncurryFin

-- `alternatizeUncurryFin` subtracts, so Mathlib states it over a ring.
variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {m : ℕ}

/-- Contracting `alternatizeUncurryFin F` with `x` recovers `F x` up to the alternatization of
the contracted family. -/
lemma curryLeft_alternatizeUncurryFin (F : M →ₗ[R] M [⋀^Fin (m + 1)]→ₗ[R] N) (x : M) :
    curryLeft (alternatizeUncurryFin F) x =
      F x - alternatizeUncurryFin ((curryLeftLinearMap.flip x) ∘ₗ F) := by
  ext v
  have hs (j : Fin (m + 1)) : Fin.removeNth j.succ (Fin.cons (α := fun _ => M) x v) =
      Fin.cons x (Fin.removeNth j v) :=
    Fin.cons_comp_succ_succAbove x v j
  rw [curryLeft_apply_apply,
    show (Matrix.vecCons x v : Fin (m + 2) → M) = Fin.cons x v from rfl,
    alternatizeUncurryFin_apply, Fin.sum_univ_succ, sub_apply, alternatizeUncurryFin_apply,
    Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons,
    sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.val_succ, pow_succ, mul_smul, Fin.cons_succ, hs, neg_one_smul, smul_neg]
  rfl

/-- For a family of `0`-forms the tail of `curryLeft_alternatizeUncurryFin` vanishes. -/
lemma curryLeft_alternatizeUncurryFin_fin_zero (F : M →ₗ[R] M [⋀^Fin 0]→ₗ[R] N) (x : M) :
    curryLeft (alternatizeUncurryFin F) x = F x := by
  ext v
  rw [curryLeft_apply_apply, alternatizeUncurryFin_apply, Fin.sum_univ_one, Fin.val_zero,
    pow_zero, one_smul]
  exact congrArg (F ((Matrix.vecCons x v) 0)) (Subsingleton.elim _ _)

lemma alternatizeUncurryFin_compAlternatingMapₗ_comp {N' : Type*} [AddCommGroup N']
    [Module R N'] (L : N →ₗ[R] N') (F : M →ₗ[R] M [⋀^Fin m]→ₗ[R] N) :
    alternatizeUncurryFin ((L.compAlternatingMapₗ R) ∘ₗ F) =
      L.compAlternatingMap (alternatizeUncurryFin F) := by
  ext v
  rw [LinearMap.compAlternatingMap_apply, alternatizeUncurryFin_apply,
    alternatizeUncurryFin_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  rfl

lemma alternatizeUncurryFin_domDomCongrₗ_finCongr_comp {c : ℕ} (h : m = c)
    (h₂ : m + 1 = c + 1) (F : M →ₗ[R] M [⋀^Fin m]→ₗ[R] N) :
    alternatizeUncurryFin ((domDomCongrₗ R (finCongr h)).toLinearMap ∘ₗ F) =
      (alternatizeUncurryFin F).domDomCongr (finCongr h₂) := by
  subst h
  ext v
  rw [domDomCongr_apply, alternatizeUncurryFin_apply, alternatizeUncurryFin_apply]
  exact Finset.sum_congr rfl fun i _ => rfl

end AlternatizeUncurryFin

/-!
## E. The exterior product

`wedgeₗ` is Mathlib's tensor-valued `domCoprod` of alternating maps on `Fin a` and `Fin b`,
reindexed by `finSumFinEquiv` and paired by a bilinear map `B`, bundled once as a map linear in
`B` and in each factor, so its bilinearity is `map_add` and `map_smul` and
`alternatizeUncurryFin` consumes its partial applications directly. The degrees are implicit,
read off the factors. Every degree mismatch below is an explicit `domDomCongr (finCongr _)`;
nothing is divided, so no characteristic, rank or finiteness hypothesis appears.
-/

section Wedge

variable {R : Type*} [CommSemiring R] {M N₁ N₂ N₃ : Type*} [AddCommMonoid M] [Module R M]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]

/-- Transport along two equalities of finite cardinalities agrees with transport
along their composite. -/
lemma _root_.finCongr_trans {p q d : ℕ} (h₁ : p = q) (h₂ : q = d) :
    (finCongr h₁).trans (finCongr h₂) = finCongr (h₁.trans h₂) :=
  Equiv.ext fun _ => Fin.ext rfl

section AddCommMonoid

variable [AddCommMonoid N₃] [Module R N₃] {a b : ℕ}

/-- The exterior product of alternating maps on `Fin a` and `Fin b`, with coefficients paired by
`B` (Bourbaki, *Variétés* 7.8.2): `domCoprod` reindexed by `finSumFinEquiv` and paired by `B`,
linear in the pairing and in each factor. -/
def wedgeₗ :
    (N₁ →ₗ[R] N₂ →ₗ[R] N₃) →ₗ[R]
      (M [⋀^Fin a]→ₗ[R] N₁) →ₗ[R] (M [⋀^Fin b]→ₗ[R] N₂) →ₗ[R] M [⋀^Fin (a + b)]→ₗ[R] N₃ where
  toFun B := TensorProduct.curry <| (TensorProduct.lift B).compAlternatingMapₗ R ∘ₗ
    (domDomCongrₗ R finSumFinEquiv).toLinearMap ∘ₗ domCoprod'
  map_add' B C := by
    ext f g v
    exact LinearMap.congr_fun (map_add (TensorProduct.uncurry (.id R) N₁ N₂ N₃) B C) _
  map_smul' c B := by
    ext f g v
    exact LinearMap.congr_fun (map_smul (TensorProduct.uncurry (.id R) N₁ N₂ N₃) c B) _

lemma wedgeₗ_apply (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃) (f : M [⋀^Fin a]→ₗ[R] N₁)
    (g : M [⋀^Fin b]→ₗ[R] N₂) :
    wedgeₗ B f g =
      (TensorProduct.lift B).compAlternatingMap ((f.domCoprod g).domDomCongr finSumFinEquiv) :=
  rfl

variable (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)

/-- A `0`-form on the right pairs into the coefficients; `a + 0` reduces, so nothing is
reindexed. -/
lemma wedgeₗ_fin_zero_right (f : M [⋀^Fin a]→ₗ[R] N₁) (g : M [⋀^Fin 0]→ₗ[R] N₂) :
    wedgeₗ B f g = (B.flip (g ![])).compAlternatingMap f := by
  ext v
  show TensorProduct.lift B ((f.domCoprod g) (v ∘ finSumFinEquiv)) = B (f v) (g ![])
  rw [domCoprod_apply_of_isEmpty_right, TensorProduct.lift.tmul]
  exact congrArg₂ (fun x y => B (f x) (g y)) (funext fun i => congrArg v (Fin.ext rfl))
    (Subsingleton.elim _ _)

/-- A `0`-form on the left pairs into the coefficients, after `Fin (0 + b) ≃ Fin b`. -/
lemma wedgeₗ_fin_zero_left (f : M [⋀^Fin 0]→ₗ[R] N₁) (g : M [⋀^Fin b]→ₗ[R] N₂) :
    wedgeₗ B f g =
      (B (f ![])).compAlternatingMap (g.domDomCongr (finCongr (Nat.zero_add b).symm)) := by
  ext v
  show TensorProduct.lift B ((f.domCoprod g) (v ∘ finSumFinEquiv)) =
    B (f ![]) (g (v ∘ finCongr (Nat.zero_add b).symm))
  rw [domCoprod_apply_of_isEmpty_left, TensorProduct.lift.tmul]
  exact congrArg₂ (fun x y => B (f x) (g y)) (Subsingleton.elim _ _)
    (funext fun j => congrArg v (Fin.ext (Nat.zero_add (j : ℕ))))

/-- Postcomposing the product is absorbed into the pairing. -/
lemma compAlternatingMap_wedgeₗ {N' : Type*} [AddCommMonoid N'] [Module R N']
    (L : N₃ →ₗ[R] N') (f : M [⋀^Fin a]→ₗ[R] N₁) (g : M [⋀^Fin b]→ₗ[R] N₂) :
    L.compAlternatingMap (wedgeₗ B f g) = wedgeₗ (B.compr₂ L) f g := by
  rw [wedgeₗ_apply, wedgeₗ_apply, TensorProduct.lift_compr₂]
  rfl

/-- Postcomposing the factors is absorbed into the pairing. -/
lemma wedgeₗ_compAlternatingMap {N₁' N₂' : Type*} [AddCommGroup N₁'] [Module R N₁']
    [AddCommGroup N₂'] [Module R N₂'] (L₁ : N₁ →ₗ[R] N₁') (L₂ : N₂ →ₗ[R] N₂')
    (B' : N₁' →ₗ[R] N₂' →ₗ[R] N₃) (f : M [⋀^Fin a]→ₗ[R] N₁) (g : M [⋀^Fin b]→ₗ[R] N₂) :
    wedgeₗ B' (L₁.compAlternatingMap f) (L₂.compAlternatingMap g) =
      wedgeₗ ((B' ∘ₗ L₁).compl₂ L₂) f g := by
  ext v
  show TensorProduct.lift B'
      ((L₁.compAlternatingMap f).domCoprod (L₂.compAlternatingMap g) (v ∘ finSumFinEquiv)) =
    TensorProduct.lift ((B' ∘ₗ L₁).compl₂ L₂) (f.domCoprod g (v ∘ finSumFinEquiv))
  simp only [domCoprod_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  induction σ using Quotient.inductionOn' with | h σ =>
  rw [domCoprod.summand_mk'', domCoprod.summand_mk'', _root_.smul_apply, _root_.smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, MultilinearMap.domCoprod_apply, Units.smul_def,
    Units.smul_def, TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.lift.tmul,
    TensorProduct.lift.tmul]
  simp only [coe_multilinearMap, LinearMap.coe_compAlternatingMap, Function.comp_apply,
    LinearMap.compl₂_apply, LinearMap.comp_apply, map_zsmul]

/-- Postcomposing the left factor is absorbed into the pairing. -/
lemma wedgeₗ_compAlternatingMap_left {N' : Type*} [AddCommGroup N'] [Module R N']
    (L : N₁ →ₗ[R] N') (B' : N' →ₗ[R] N₂ →ₗ[R] N₃) (f : M [⋀^Fin a]→ₗ[R] N₁)
    (g : M [⋀^Fin b]→ₗ[R] N₂) :
    wedgeₗ B' (L.compAlternatingMap f) g = wedgeₗ (B' ∘ₗ L) f g :=
  wedgeₗ_compAlternatingMap L LinearMap.id B' f g

/-- Postcomposing the right factor is absorbed into the pairing. -/
lemma wedgeₗ_compAlternatingMap_right {N' : Type*} [AddCommGroup N'] [Module R N']
    (L : N₂ →ₗ[R] N') (B' : N₁ →ₗ[R] N' →ₗ[R] N₃) (f : M [⋀^Fin a]→ₗ[R] N₁)
    (g : M [⋀^Fin b]→ₗ[R] N₂) :
    wedgeₗ B' f (L.compAlternatingMap g) = wedgeₗ (B'.compl₂ L) f g :=
  wedgeₗ_compAlternatingMap LinearMap.id L B' f g

/-- Reindexing the left factor along `finCongr` reindexes the product. -/
lemma wedgeₗ_domDomCongr_finCongr_left {p q : ℕ} (h : p = q) (f : M [⋀^Fin p]→ₗ[R] N₁)
    (g : M [⋀^Fin b]→ₗ[R] N₂) :
    wedgeₗ B (f.domDomCongr (finCongr h)) g =
      (wedgeₗ B f g).domDomCongr (finCongr (congrArg (· + b) h)) := by
  subst h
  rfl

/-- Reindexing the right factor along `finCongr` reindexes the product. -/
lemma wedgeₗ_domDomCongr_finCongr_right {p q : ℕ} (h : p = q) (f : M [⋀^Fin a]→ₗ[R] N₁)
    (g : M [⋀^Fin p]→ₗ[R] N₂) :
    wedgeₗ B f (g.domDomCongr (finCongr h)) =
      (wedgeₗ B f g).domDomCongr (finCongr (congrArg (a + ·) h)) := by
  subst h
  rfl

/-- The Koszul rule with a `0`-form on the left: contraction passes to the right factor. -/
lemma curryLeft_wedgeₗ_fin_zero_left (f : M [⋀^Fin 0]→ₗ[R] N₁)
    (g : M [⋀^Fin (b + 1)]→ₗ[R] N₂) (x : M) :
    curryLeft (wedgeₗ B f g) x = wedgeₗ B f (g.curryLeft x) := by
  rw [wedgeₗ_fin_zero_left, wedgeₗ_fin_zero_left, curryLeft_compAlternatingMap,
    curryLeft_domDomCongr_finCongr]

/-- The Koszul rule with a `0`-form on the right: contraction passes to the left factor. -/
lemma curryLeft_wedgeₗ_fin_zero_right (f : M [⋀^Fin (a + 1)]→ₗ[R] N₁)
    (g : M [⋀^Fin 0]→ₗ[R] N₂) (x : M) :
    curryLeft (wedgeₗ B f g) x = wedgeₗ B (f.curryLeft x) g := by
  rw [wedgeₗ_fin_zero_right, wedgeₗ_fin_zero_right, curryLeft_compAlternatingMap]

end AddCommMonoid

variable [AddCommGroup N₃] [Module R N₃] {a b c n : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)

/-- The shuffle expansion of the exterior product, transported along `finCongr hab`: a sum over
the `a`-element subsets `s` of `Fin n` of the shuffle-signed pairings of the two factors on the
increasing enumerations of `s` and `sᶜ`. At `hab = rfl` it is the value of `wedgeₗ B f g`. -/
lemma domDomCongr_finCongr_wedgeₗ_apply (f : M [⋀^Fin a]→ₗ[R] N₁) (g : M [⋀^Fin b]→ₗ[R] N₂)
    (hab : a + b = n) (v : Fin n → M) :
    (wedgeₗ B f g).domDomCongr (finCongr hab) v =
      ∑ s : {s : Finset (Fin n) // s.card = a},
        Perm.sign (Finset.shufflePerm s.1 s.2 hab) •
          B (f (v ∘ s.1.orderEmbOfFin s.2))
            (g (v ∘ s.1ᶜ.orderEmbOfFin (Finset.card_compl_of_card_eq s.2 hab))) := by
  classical
  set e : Fin a ⊕ Fin b ≃ Fin n := finSumFinEquiv.trans (finCongr hab) with he
  have hLHS : (wedgeₗ B f g).domDomCongr (finCongr hab) v =
      ∑ σ : Perm.ModSumCongr (Fin a) (Fin b),
        TensorProduct.lift B (domCoprod.summand f g σ fun z => v (e z)) := by
    show TensorProduct.lift B ((f.domCoprod g) fun z => v (e z)) = _
    rw [domCoprod_apply, _root_.sum_apply, map_sum]
  rw [hLHS, ← Equiv.sum_comp (Perm.modSumCongrEquivFinsetCard hab).symm
    (fun σ => TensorProduct.lift B (domCoprod.summand f g σ fun z => v (e z)))]
  refine Finset.sum_congr rfl fun s _ => ?_
  set hb : (s.1ᶜ).card = b := Finset.card_compl_of_card_eq s.2 hab
  set σs : Perm (Fin a ⊕ Fin b) := (finSumEquivOfFinset s.2 hb).trans e.symm with hσs
  have harg : ∀ z, v (e (σs z)) = Sum.elim (v ∘ s.1.orderEmbOfFin s.2)
      (v ∘ (s.1ᶜ).orderEmbOfFin hb) z := by
    rintro (i | j) <;> simp [hσs, Equiv.trans_apply]
  have hsign : Perm.sign σs = Perm.sign (Finset.shufflePerm s.1 s.2 hab) := by
    have hperm : Finset.shufflePerm s.1 s.2 hab = Equiv.permCongr e σs :=
      Equiv.ext fun z => (e.apply_symm_apply _).symm
    rw [hperm, Perm.sign_permCongr]
  rw [Perm.modSumCongrEquivFinsetCard_symm_apply, ← hσs, domCoprod.summand_mk'',
    _root_.smul_apply, MultilinearMap.domDomCongr_apply, hsign, Units.smul_def, Units.smul_def,
    map_zsmul]
  congr 1
  have e₁ : (fun i => v (e (σs (Sum.inl i)))) = v ∘ ⇑(s.1.orderEmbOfFin s.2) :=
    funext fun i => harg (Sum.inl i)
  have e₂ : (fun j => v (e (σs (Sum.inr j)))) = v ∘ ⇑((s.1ᶜ).orderEmbOfFin hb) :=
    funext fun j => harg (Sum.inr j)
  simp only [MultilinearMap.domCoprod_apply, coe_multilinearMap, TensorProduct.lift.tmul]
  rw [e₁, e₂]

/-- **The Koszul rule for the exterior product** (Bourbaki, *Variétés* 7.8.4 (6)), at arbitrary
degrees and for an arbitrary coefficient pairing: contraction of a product is a graded
derivation. Only the term whose left degree was lowered needs a reindexing. -/
lemma curryLeft_wedgeₗ (f : M [⋀^Fin (a + 1)]→ₗ[R] N₁) (g : M [⋀^Fin (b + 1)]→ₗ[R] N₂)
    (x : M) :
    curryLeft (n := (a + 1) + b) (wedgeₗ B f g) x =
      (wedgeₗ B (f.curryLeft x) g).domDomCongr
          (finCongr (by omega : a + (b + 1) = (a + 1) + b)) +
        (-1 : ℤ) ^ (a + 1) • wedgeₗ B f (g.curryLeft x) := by
  classical
  ext v
  rw [curryLeft_apply_apply,
    show (Matrix.vecCons x v : Fin ((a + 1) + (b + 1)) → M) = Fin.cons x v from rfl,
    show wedgeₗ B f g (Fin.cons x v) = _ from
      domDomCongr_finCongr_wedgeₗ_apply (n := (a + 1) + (b + 1)) B f g rfl (Fin.cons x v),
    add_apply,
    domDomCongr_finCongr_wedgeₗ_apply B (f.curryLeft x) g
      (by omega : a + (b + 1) = (a + 1) + b) v,
    smul_apply,
    show wedgeₗ B f (g.curryLeft x) v = _ from
      domDomCongr_finCongr_wedgeₗ_apply B f (g.curryLeft x) rfl v, Finset.smul_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun S : {S : Finset (Fin ((a + 1) + (b + 1))) // S.card = a + 1} => (0 : Fin _) ∈ S.1)]
  congr 1
  · -- shuffles putting `0` in the left block ↔ shuffles of the contracted left factor
    refine (Finset.sum_bij'
      (i := fun (s : {s : Finset (Fin ((a + 1) + b)) // s.card = a}) _ =>
        (⟨insert 0 (s.1.map (Fin.succEmb ((a + 1) + b))), by
          rw [Finset.card_insert_of_notMem (by simp [Fin.succEmb, Fin.succ_ne_zero]),
            Finset.card_map, s.2]⟩ :
          {S : Finset (Fin ((a + 1) + (b + 1))) // S.card = a + 1}))
      (j := fun S hS =>
        ⟨S.1.preimage Fin.succ (Fin.succ_injective _).injOn, by
          rw [Finset.card_preimage_succ_of_mem (Finset.mem_filter.mp hS).2, S.2]
          omega⟩)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro s _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    · intro S _
      exact Finset.mem_univ _
    · intro s _
      exact Subtype.ext (Finset.preimage_succ_insert_zero_map s.1)
    · intro S hS
      exact Subtype.ext (Finset.insert_zero_map_succEmb_preimage (Finset.mem_filter.mp hS).2)
    · intro s _
      dsimp only
      rw [Finset.sign_shufflePerm_insert_zero_map_succEmb s.1 s.2 (by omega) _ _,
        Finset.cons_comp_orderEmbOfFin_insert_zero_map_succEmb x v s.1 s.2 _,
        Finset.cons_comp_orderEmbOfFin_compl_insert_zero_map_succEmb x v s.1
          (Finset.card_compl_of_card_eq s.2 (by omega)) _]
      rfl
  · -- shuffles putting `0` in the right block ↔ shuffles of the contracted right factor
    refine (Finset.sum_bij'
      (i := fun (t : {t : Finset (Fin ((a + 1) + b)) // t.card = a + 1}) _ =>
        (⟨t.1.map (Fin.succEmb ((a + 1) + b)), by rw [Finset.card_map, t.2]⟩ :
          {S : Finset (Fin ((a + 1) + (b + 1))) // S.card = a + 1}))
      (j := fun S hS =>
        ⟨S.1.preimage Fin.succ (Fin.succ_injective _).injOn, by
          rw [Finset.card_preimage_succ_of_notMem (Finset.mem_filter.mp hS).2, S.2]⟩)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro t _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [Fin.succEmb]
    · intro S _
      exact Finset.mem_univ _
    · intro t _
      exact Subtype.ext (Finset.preimage_map _ _)
    · intro S hS
      exact Subtype.ext (Finset.map_succEmb_preimage_of_notMem (Finset.mem_filter.mp hS).2)
    · intro t _
      dsimp only
      rw [Finset.sign_shufflePerm_map_succEmb t.1 t.2 rfl _ _,
        Finset.cons_comp_orderEmbOfFin_map_succEmb x v t.1 t.2 _,
        Finset.cons_comp_orderEmbOfFin_compl_map_succEmb x v t.1
          (Finset.card_compl_of_card_eq t.2 rfl) _,
        mul_smul, Units.smul_def ((-1 : ℤˣ) ^ (a + 1)), Units.val_pow_eq_pow_val,
        Units.val_neg, Units.val_one]
      rfl

/-- Graded commutativity of the exterior product (Bourbaki, *Variétés* 7.8.3): swapping the
factors, and the pairing with them, costs the Koszul sign `(-1) ^ (a * b)` and the reindexing
`Fin (b + a) ≃ Fin (a + b)`. -/
lemma wedgeₗ_comm (f : M [⋀^Fin a]→ₗ[R] N₁) (g : M [⋀^Fin b]→ₗ[R] N₂) :
    wedgeₗ B f g =
      (-1 : ℤ) ^ (a * b) • (wedgeₗ B.flip g f).domDomCongr (finCongr (Nat.add_comm b a)) := by
  ext v
  rw [smul_apply, domDomCongr_finCongr_wedgeₗ_apply B.flip g f (Nat.add_comm b a) v,
    show wedgeₗ B f g v = _ from domDomCongr_finCongr_wedgeₗ_apply B f g rfl v,
    Finset.smul_sum]
  refine Finset.sum_nbij' (i := fun s => ⟨s.1ᶜ, Finset.card_compl_of_card_eq s.2 rfl⟩)
    (j := fun t => ⟨t.1ᶜ, Finset.card_compl_of_card_eq t.2 (Nat.add_comm b a)⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun s _ => Subtype.ext (compl_compl s.1)) (fun t _ => Subtype.ext (compl_compl t.1))
    (fun s _ => ?_)
  dsimp only
  have henumerate {s t : Finset (Fin (a + b))} (h : s = t) (ht : t.card = a) :
      ⇑(s.orderEmbOfFin (h.symm ▸ ht)) = ⇑(t.orderEmbOfFin ht) := by
    subst t
    rfl
  rw [Finset.sign_shufflePerm_compl s.1 s.2, henumerate (compl_compl s.1) s.2,
    mul_smul, Units.smul_def ((-1 : ℤˣ) ^ (a * b)), Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, smul_smul ((-1 : ℤ) ^ (a * b)), ← pow_add,
    Even.neg_one_pow ⟨a * b, by ring⟩, one_smul]
  rfl

section Assoc

variable {N₁₂ N₂₃ N₄ : Type*}
  [AddCommGroup N₁₂] [Module R N₁₂] [AddCommGroup N₂₃] [Module R N₂₃]
  [AddCommGroup N₄] [Module R N₄]

/-- Associativity of the exterior product (Bourbaki, *Variétés* 7.8.3), at the honest
pairing generality: four pairings whose two composites agree on elements give the two triple
products, up to the reindexing `Fin (a + (b + c)) ≃ Fin ((a + b) + c)`. Proved by induction on the
total degree, peeling slot `0` with the Koszul rule; no pairing is assumed associative, and
nothing is divided. -/
lemma wedgeₗ_assoc (B₁₂ : N₁ →ₗ[R] N₂ →ₗ[R] N₁₂) (B₁₂₃ : N₁₂ →ₗ[R] N₃ →ₗ[R] N₄)
    (B₂₃ : N₂ →ₗ[R] N₃ →ₗ[R] N₂₃) (B₁₂₃' : N₁ →ₗ[R] N₂₃ →ₗ[R] N₄)
    (hB : ∀ (x : N₁) (y : N₂) (z : N₃), B₁₂₃ (B₁₂ x y) z = B₁₂₃' x (B₂₃ y z))
    (f : M [⋀^Fin a]→ₗ[R] N₁) (g : M [⋀^Fin b]→ₗ[R] N₂) (h : M [⋀^Fin c]→ₗ[R] N₃) :
    wedgeₗ B₁₂₃ (wedgeₗ B₁₂ f g) h =
      (wedgeₗ B₁₂₃' f (wedgeₗ B₂₃ g h)).domDomCongr
        (finCongr (add_assoc a b c).symm) := by
  suffices H : ∀ (N : ℕ) {a b c : ℕ} (f : M [⋀^Fin a]→ₗ[R] N₁) (g : M [⋀^Fin b]→ₗ[R] N₂)
      (h : M [⋀^Fin c]→ₗ[R] N₃), a + b + c = N →
      wedgeₗ B₁₂₃ (wedgeₗ B₁₂ f g) h =
        (wedgeₗ B₁₂₃' f (wedgeₗ B₂₃ g h)).domDomCongr
          (finCongr (add_assoc a b c).symm) from
    H (a + b + c) f g h rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro a b c f g h hN
    rcases a with _ | a
    · -- a `0`-form on the left
      have hpair : B₁₂₃ ∘ₗ B₁₂ (f ![]) = B₂₃.compr₂ (B₁₂₃' (f ![])) :=
        LinearMap.ext₂ fun y z => hB (f ![]) y z
      rw [wedgeₗ_fin_zero_left B₁₂ f g, wedgeₗ_compAlternatingMap_left,
        wedgeₗ_domDomCongr_finCongr_left, hpair, ← compAlternatingMap_wedgeₗ,
        wedgeₗ_fin_zero_left B₁₂₃' f]
      rfl
    rcases b with _ | b
    · -- a `0`-form in the middle
      have hpair : B₁₂₃ ∘ₗ B₁₂.flip (g ![]) = B₁₂₃'.compl₂ (B₂₃ (g ![])) :=
        LinearMap.ext₂ fun x z => hB x (g ![]) z
      rw [wedgeₗ_fin_zero_right B₁₂ f g, wedgeₗ_compAlternatingMap_left,
        wedgeₗ_fin_zero_left B₂₃ g h, wedgeₗ_compAlternatingMap_right,
        wedgeₗ_domDomCongr_finCongr_right, hpair]
      rfl
    rcases c with _ | c
    · -- a `0`-form on the right
      have hpair : B₁₂.compr₂ (B₁₂₃.flip (h ![])) = B₁₂₃'.compl₂ (B₂₃.flip (h ![])) :=
        LinearMap.ext₂ fun x y => hB x y (h ![])
      rw [wedgeₗ_fin_zero_right B₁₂₃ (wedgeₗ B₁₂ f g) h, compAlternatingMap_wedgeₗ,
        wedgeₗ_fin_zero_right B₂₃ g h, wedgeₗ_compAlternatingMap_right, hpair]
      rfl
    refine curryLeft_injective (LinearMap.ext fun x => ?_)
    rw [curryLeft_domDomCongr_finCongr, curryLeft_wedgeₗ (B := B₁₂₃),
      curryLeft_wedgeₗ (B := B₁₂), curryLeft_wedgeₗ (B := B₁₂₃'), curryLeft_wedgeₗ (B := B₂₃)]
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, domDomCongr_add,
      domDomCongr_smul, wedgeₗ_domDomCongr_finCongr_left, wedgeₗ_domDomCongr_finCongr_right]
    rw [IH (a + (b + 1) + (c + 1)) (by omega) (curryLeft f x) g h rfl,
      IH (a + 1 + b + (c + 1)) (by omega) f (curryLeft g x) h rfl,
      IH (a + 1 + (b + 1) + c) (by omega) f g (curryLeft h x) rfl]
    simp only [← domDomCongr_trans, finCongr_trans, Nat.add_eq, pow_succ, pow_add]
    module

end Assoc

end Wedge

section UncurryLeibniz

-- `alternatizeUncurryFin` subtracts, so Mathlib states it over a ring.
variable {R : Type*} [CommRing R] {M N₁ N₂ N₃ : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃] [Module R N₃]
  {a b : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)

/-- **Graded Leibniz rule**, right factor. Alternatizing the family `u ↦ f ∧ A u` gives
`(-1) ^ a • f ∧ alternatizeUncurryFin A`: no reindexing, since `a + (b + 1)` is `(a + b) + 1`. -/
lemma alternatizeUncurryFin_wedgeₗ_right (f : M [⋀^Fin a]→ₗ[R] N₁)
    (A : M →ₗ[R] M [⋀^Fin b]→ₗ[R] N₂) :
    alternatizeUncurryFin (wedgeₗ B f ∘ₗ A) =
      (-1 : ℤ) ^ a • wedgeₗ B f (alternatizeUncurryFin A) := by
  have h₀ {b : ℕ} (f : M [⋀^Fin 0]→ₗ[R] N₁) (A : M →ₗ[R] M [⋀^Fin b]→ₗ[R] N₂) :
      alternatizeUncurryFin (wedgeₗ B f ∘ₗ A) =
        wedgeₗ B f (alternatizeUncurryFin A) := by
    have hfam : wedgeₗ B f ∘ₗ A = ((B (f ![])).compAlternatingMapₗ R) ∘ₗ
        ((domDomCongrₗ R (finCongr (Nat.zero_add b).symm)).toLinearMap ∘ₗ A) :=
      LinearMap.ext fun u => wedgeₗ_fin_zero_left B f (A u)
    rw [hfam, alternatizeUncurryFin_compAlternatingMapₗ_comp,
      alternatizeUncurryFin_domDomCongrₗ_finCongr_comp (Nat.zero_add b).symm (by omega),
      wedgeₗ_fin_zero_left B f (alternatizeUncurryFin A)]
  have hz {m : ℕ} (z : ℤ) (F : M [⋀^Fin (m + 1)]→ₗ[R] N₃) (x : M) :
      curryLeft (z • F) x = z • curryLeft F x :=
    LinearMap.congr_fun (map_zsmul curryLeftLinearMap z F) x
  have hsq (k : ℕ) : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨k, rfl⟩
  induction b generalizing a f with
  | zero =>
    induction a generalizing A with
    | zero => rw [h₀, pow_zero, one_smul]
    | succ a iha =>
      refine curryLeft_injective (LinearMap.ext fun x => ?_)
      rw [curryLeft_alternatizeUncurryFin]
      have hfam : (curryLeftLinearMap.flip x) ∘ₗ (wedgeₗ B f ∘ₗ A) =
          wedgeₗ B (f.curryLeft x) ∘ₗ A :=
        LinearMap.ext fun u => curryLeft_wedgeₗ_fin_zero_right B f (A u) x
      rw [hfam, iha, hz, curryLeft_wedgeₗ B f (alternatizeUncurryFin A) x,
        curryLeft_alternatizeUncurryFin_fin_zero]
      have hcast : ∀ (p : a + (0 + 1) = (a + 1) + 0),
          (wedgeₗ B (f.curryLeft x) (alternatizeUncurryFin A)).domDomCongr (finCongr p) =
            wedgeₗ B (f.curryLeft x) (alternatizeUncurryFin A) := fun p => rfl
      rw [hcast]
      simp only [smul_add, smul_smul, hsq, one_smul, LinearMap.comp_apply]
      module
  | succ b ihb =>
    induction a generalizing A with
    | zero => rw [h₀, pow_zero, one_smul]
    | succ a iha =>
      refine curryLeft_injective (LinearMap.ext fun x => ?_)
      have hp : (a + (b + 1)) + 1 = ((a + 1) + b) + 1 := by omega
      rw [curryLeft_alternatizeUncurryFin]
      have hfam : (curryLeftLinearMap.flip x) ∘ₗ (wedgeₗ B f ∘ₗ A) =
          ((domDomCongrₗ R (finCongr (by omega : a + (b + 1) = (a + 1) + b))).toLinearMap ∘ₗ
            (wedgeₗ B (f.curryLeft x) ∘ₗ A)) +
          (-1 : ℤ) ^ (a + 1) •
            (wedgeₗ B f ∘ₗ ((curryLeftLinearMap.flip x) ∘ₗ A)) :=
        LinearMap.ext fun u => curryLeft_wedgeₗ B f (A u) x
      rw [hfam, alternatizeUncurryFin_add, alternatizeUncurryFin_smul,
        alternatizeUncurryFin_domDomCongrₗ_finCongr_comp (by omega) hp, iha, ihb,
        hz, curryLeft_wedgeₗ B f (alternatizeUncurryFin A) x,
        curryLeft_alternatizeUncurryFin A x, map_sub (wedgeₗ B f), domDomCongr_smul]
      have hC : ∀ (p : a + ((b + 1) + 1) = (a + 1) + (b + 1)),
          (wedgeₗ B (f.curryLeft x) (alternatizeUncurryFin A)).domDomCongr (finCongr p) =
            (wedgeₗ B (f.curryLeft x) (alternatizeUncurryFin A)).domDomCongr
              (finCongr hp) :=
        fun p => rfl
      rw [hC]
      simp only [smul_add, smul_sub, smul_smul, hsq, one_smul, LinearMap.comp_apply]
      module

/-- **Graded Leibniz rule**, left factor. Alternatizing the family `u ↦ A u ∧ g` gives
`alternatizeUncurryFin A ∧ g`, reindexed: the raised degree sits on the left summand, where
`Nat.add` does not reduce. -/
lemma alternatizeUncurryFin_wedgeₗ_left (A : M →ₗ[R] M [⋀^Fin a]→ₗ[R] N₁)
    (g : M [⋀^Fin b]→ₗ[R] N₂) :
    alternatizeUncurryFin ((wedgeₗ B).flip g ∘ₗ A) =
      (wedgeₗ B (alternatizeUncurryFin A) g).domDomCongr
        (finCongr (by omega : (a + 1) + b = (a + b) + 1)) := by
  have hsub {p q : ℕ} (σ : Fin p ≃ Fin q) (F G : M [⋀^Fin p]→ₗ[R] N₃) :
      (F - G).domDomCongr σ = F.domDomCongr σ - G.domDomCongr σ :=
    map_sub (domDomCongrₗ R σ) F G
  induction b generalizing a A with
  | zero =>
    have hfam : (wedgeₗ B).flip g ∘ₗ A = ((B.flip (g ![])).compAlternatingMapₗ R) ∘ₗ A :=
      LinearMap.ext fun u => wedgeₗ_fin_zero_right B (A u) g
    rw [hfam, alternatizeUncurryFin_compAlternatingMapₗ_comp,
      ← wedgeₗ_fin_zero_right B (alternatizeUncurryFin A) g]
    rfl
  | succ b ihb =>
    induction a with
    | zero =>
      refine curryLeft_injective (LinearMap.ext fun x => ?_)
      rw [curryLeft_alternatizeUncurryFin]
      have hfam : (curryLeftLinearMap.flip x) ∘ₗ ((wedgeₗ B).flip g ∘ₗ A) =
          (wedgeₗ B).flip (g.curryLeft x) ∘ₗ A :=
        LinearMap.ext fun u => curryLeft_wedgeₗ_fin_zero_left B (A u) g x
      rw [hfam, ihb, curryLeft_domDomCongr_finCongr,
        curryLeft_wedgeₗ B (alternatizeUncurryFin A) g x,
        curryLeft_alternatizeUncurryFin_fin_zero, domDomCongr_add, domDomCongr_smul,
        ← domDomCongr_trans, finCongr_trans]
      have hX : ∀ (p : 0 + (b + 1) = 0 + (b + 1)),
          (wedgeₗ B (A x) g).domDomCongr (finCongr p) = wedgeₗ B (A x) g :=
        fun p => rfl
      have hq : (0 + 1) + b = (0 + b) + 1 := by omega
      have hY : ∀ (p : (0 + 1) + b = 0 + (b + 1)),
          (wedgeₗ B (alternatizeUncurryFin A) (g.curryLeft x)).domDomCongr (finCongr p) =
            (wedgeₗ B (alternatizeUncurryFin A) (g.curryLeft x)).domDomCongr
              (finCongr hq) :=
        fun p => rfl
      have hY' : ∀ (p : (0 + 1) + b = (0 + b) + 1),
          (wedgeₗ B (alternatizeUncurryFin A) (g.curryLeft x)).domDomCongr (finCongr p) =
            (wedgeₗ B (alternatizeUncurryFin A) (g.curryLeft x)).domDomCongr
              (finCongr hq) :=
        fun p => rfl
      rw [hX, hY, hY']
      simp only [LinearMap.comp_apply, LinearMap.flip_apply]
      module
    | succ a iha =>
      refine curryLeft_injective (LinearMap.ext fun x => ?_)
      rw [curryLeft_alternatizeUncurryFin]
      have hfam : (curryLeftLinearMap.flip x) ∘ₗ ((wedgeₗ B).flip g ∘ₗ A) =
          ((domDomCongrₗ R (finCongr (by omega : a + (b + 1) = (a + 1) + b))).toLinearMap ∘ₗ
            ((wedgeₗ B).flip g ∘ₗ ((curryLeftLinearMap.flip x) ∘ₗ A))) +
          (-1 : ℤ) ^ (a + 1) • ((wedgeₗ B).flip (g.curryLeft x) ∘ₗ A) :=
        LinearMap.ext fun u => curryLeft_wedgeₗ B (A u) g x
      have hpa : (a + (b + 1)) + 1 = ((a + 1) + b) + 1 := by omega
      rw [hfam, alternatizeUncurryFin_add, alternatizeUncurryFin_smul,
        alternatizeUncurryFin_domDomCongrₗ_finCongr_comp (by omega) hpa, iha, ihb,
        curryLeft_domDomCongr_finCongr, curryLeft_wedgeₗ B (alternatizeUncurryFin A) g x,
        curryLeft_alternatizeUncurryFin A x, LinearMap.map_sub₂ (wedgeₗ B), domDomCongr_add,
        domDomCongr_smul, ← domDomCongr_trans, finCongr_trans, ← domDomCongr_trans,
        finCongr_trans, hsub]
      have e₁ : ∀ (p : (a + 1) + (b + 1) = (a + 1) + b + 1),
          domDomCongr (finCongr p)
              (wedgeₗ B (alternatizeUncurryFin (curryLeftLinearMap.flip x ∘ₗ A)) g) =
            wedgeₗ B (alternatizeUncurryFin (curryLeftLinearMap.flip x ∘ₗ A)) g :=
        fun p => rfl
      have hq : (a + 1) + 1 + b = (a + 1) + b + 1 := by omega
      have e₂ : ∀ (p : (a + 1) + 1 + b = (a + 1) + b + 1),
          domDomCongr (finCongr p)
              (wedgeₗ B (alternatizeUncurryFin A) (g.curryLeft x)) =
            domDomCongr (finCongr hq)
              (wedgeₗ B (alternatizeUncurryFin A) (g.curryLeft x)) :=
        fun p => rfl
      have e₃ : ∀ (p : (a + 1) + (b + 1) = (a + 1) + (b + 1)),
          domDomCongr (finCongr p) (wedgeₗ B (A x) g) = wedgeₗ B (A x) g :=
        fun p => rfl
      have e₅ : ∀ (p : (a + 1) + 1 + b = (a + 1) + (b + 1)),
          domDomCongr (finCongr p)
              (wedgeₗ B (alternatizeUncurryFin A) (g.curryLeft x)) =
            domDomCongr (finCongr hq)
              (wedgeₗ B (alternatizeUncurryFin A) (g.curryLeft x)) :=
        fun p => rfl
      rw [e₁, e₂, e₃, e₅]
      simp only [LinearMap.comp_apply, LinearMap.flip_apply]
      module

end UncurryLeibniz

end AlternatingMap
