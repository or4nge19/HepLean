/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.FutureCone
public import Mathlib.Order.Concept
public import Mathlib.Topology.Bases

/-!
# Double cones and the causal complement of a Lorentz vector space

In a Lorentz vector space `E` time-oriented by a timelike `t`, the *double cone*
`D(x, y) = (x + V⁺) ∩ (y - V⁺)` is the set of points in the chronological future of `x` and the
chronological past of `y`.

## i. Overview

Double cones are open and convex, nonempty iff `x ≪ y`, and, in a
Hausdorff topological vector space, the double cones `D(z - ε t, z + ε t)` form a basis of
neighbourhoods of `z`, so the double cones form a basis of the topology.

The *causal complement* `O′` of a set `O` is the set of points strictly spacelike to every point
of `O`, `⟪x - y, x - y⟫ < 0`. It is the polar of `O` for a symmetric relation (Mathlib's
`upperPolar`), so `O ↦ O′` is an antitone Galois connection with itself: `O ⊆ O′′` and
`O′′′ = O′`. Double cones are **causally complete** in dimension at least `2`, that is,
`D(x, y)′′ = D(x, y)`. The proof separates a point outside `x + V⁺` from it by a future
null vector `k` (`exists_isNull_inner_nonpos`) and slides along `k` to a point of `D(x, y)′`
lightlike to it. In dimension `1` no two points are strictly spacelike separated.
For nonempty `D` this gives `D′ = ∅` and `D′′ = E`. For `D = ∅` we have `D′ = E` and `D′′ = ∅`.

The causal complement needs no time orientation. Spacelike separation is strict, as in lgt's
`AreSpacelikeSeparated` (`(x⁰ - y⁰)² < |x⃗ - y⃗|²`): no point is in its own causal complement.

* `PseudoInnerProductSpace.doubleCone t x y`: the double cone `D(x, y)`.
* `PseudoInnerProductSpace.causalComplement O`: the causal complement `O′`.

## ii. Key results

* `PseudoInnerProductSpace.nonempty_doubleCone_iff`, `isOpen_doubleCone`, `convex_doubleCone`.
* `PseudoInnerProductSpace.hasBasis_nhds_doubleCone`, `isTopologicalBasis_doubleCone`: the double
  cones form a basis of the topology.
* `PseudoInnerProductSpace.gc_causalComplement`,
  `PseudoInnerProductSpace.subset_causalComplement_causalComplement`,
  `PseudoInnerProductSpace.causalComplement_causalComplement_causalComplement`: the Galois
  connection.
* `PseudoInnerProductSpace.causalComplement_doubleCone`: `D(x, y)′` is the complement of
  `(x + V⁺) ∪ (y - V⁺)` when `x ≪ y`.
* `PseudoInnerProductSpace.causalComplement_causalComplement_doubleCone`: causal completeness
  `D(x, y)′′ = D(x, y)`.

Beats lgt's `AreSpacelikeSeparated` on `ℝ^{1+d}` (a relation on one coordinate space, with no
complement or Galois connection) by proving causal completeness in every Lorentz vector space of
dimension at least two. The line witnesses the dimension bound (`Counterexample.DoubleCone`).

## iii. Table of contents

- A. Two identities on future null vectors
- B. Double cones
- C. The topology
- D. The causal complement
- E. Causal completeness

## iv. References

* R. Haag, *Local Quantum Physics*, Springer (1996) (causal complements and double cones).
* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 5 (timecones).
-/

@[expose] public section

open Module Set Filter Topology OrderDual Pointwise

namespace PseudoInnerProductSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E] {t k u v w x x' y y' z : E}

/-!
## A. Two identities on future null vectors
-/

/-- Sliding along a null vector does not change the pairing with it. -/
lemma pseudoInner_add_smul_of_isNull (hk : pseudoInner ℝ k k = 0) (c : ℝ) :
    pseudoInner ℝ (v + c • k) k = pseudoInner ℝ v k := by
  rw [pseudoInner_add_left, real_pseudoInner_smul_left, hk, mul_zero, add_zero]

/-- Sliding `v` along a null `k` by `c`, `2 c ⟪v, k⟫ = ⟪v, v⟫`, reaches the null cone. -/
lemma pseudoInner_sub_smul_self_of_isNull (hk : pseudoInner ℝ k k = 0) {c : ℝ}
    (hc : c * (2 * pseudoInner ℝ v k) = pseudoInner ℝ v v) :
    pseudoInner ℝ (v - c • k) (v - c • k) = 0 := by
  simp only [pseudoInner_sub_left, pseudoInner_sub_right, real_pseudoInner_smul_left,
    pseudoInner_smul_right, hk, real_pseudoInner_comm v k]
  linear_combination -hc

/-!
## B. Double cones
-/

/-- The double cone `D(x, y) = (x + V⁺) ∩ (y - V⁺)` of the time orientation of `t`: the points
`z` with `z - x` and `y - z` future timelike. -/
def doubleCone (t x y : E) : Set E :=
  {z | IsFutureTimelike t (z - x) ∧ IsFutureTimelike t (y - z)}

@[simp]
lemma mem_doubleCone :
    z ∈ doubleCone t x y ↔ IsFutureTimelike t (z - x) ∧ IsFutureTimelike t (y - z) :=
  Iff.rfl

section Lorentz

variable (hE : coindex E = 1) (ht : IsTimelike t)
include hE ht

/-- The double cone is the intersection of a translated future cone and a translated past
cone. -/
lemma doubleCone_eq_inter : doubleCone t x y =
    (x +ᵥ (futureTimelikeCone hE ht : Set E)) ∩ (y +ᵥ -(futureTimelikeCone hE ht : Set E)) := by
  ext z
  simp only [mem_doubleCone, mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    neg_add_eq_sub, Set.mem_neg, SetLike.mem_coe, mem_futureTimelikeCone, neg_sub]

/-- A double cone is nonempty iff its vertices are chronologically related. -/
lemma nonempty_doubleCone_iff : (doubleCone t x y).Nonempty ↔ IsFutureTimelike t (y - x) := by
  refine ⟨fun ⟨z, hzx, hyz⟩ ↦ ?_, fun h ↦ ⟨x + (1 / 2 : ℝ) • (y - x), ?_, ?_⟩⟩
  · rw [← sub_add_sub_cancel y z x]
    exact hyz.add hE ht hzx
  · rw [add_sub_cancel_left]
    exact h.smul (by norm_num)
  · rw [(by module : y - (x + (1 / 2 : ℝ) • (y - x)) = (1 / 2 : ℝ) • (y - x))]
    exact h.smul (by norm_num)

lemma doubleCone_eq_empty_iff : doubleCone t x y = ∅ ↔ ¬ IsFutureTimelike t (y - x) := by
  rw [← not_nonempty_iff_eq_empty, nonempty_doubleCone_iff hE ht]

/-- A double cone is convex. -/
lemma convex_doubleCone : Convex ℝ (doubleCone t x y) := by
  rw [doubleCone_eq_inter hE ht]
  exact ((futureTimelikeCone hE ht).convex.vadd x).inter
    ((futureTimelikeCone hE ht).convex.neg.vadd y)

/-- Double cones grow when their vertices move to the causal past, resp. future. -/
lemma doubleCone_mono (hx : x - x' ∈ closedFutureCone hE ht)
    (hy : y' - y ∈ closedFutureCone hE ht) : doubleCone t x y ⊆ doubleCone t x' y' := by
  rintro z ⟨hzx, hyz⟩
  refine ⟨?_, ?_⟩
  · rw [← sub_add_sub_cancel z x x', add_comm]
    exact add_mem_futureTimelikeCone_of_mem_closedFutureCone hE ht hx hzx
  · rw [← sub_add_sub_cancel y' y z]
    exact add_mem_futureTimelikeCone_of_mem_closedFutureCone hE ht hy hyz

/-- The double cones of two timelike vectors in the same time orientation agree. -/
lemma doubleCone_congr {t' : E} (ht' : IsFutureTimelike t t') :
    doubleCone t x y = doubleCone t' x y := by
  ext z
  simp only [mem_doubleCone, isFutureTimelike_congr hE ht.isCausal ht']

end Lorentz

/-- Translation of a double cone. -/
@[simp]
lemma vadd_doubleCone (a : E) : a +ᵥ doubleCone t x y = doubleCone t (a + x) (a + y) := by
  ext z
  simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_doubleCone]
  rw [(by abel : -a + z - x = z - (a + x)), (by abel : y - (-a + z) = a + y - z)]

/-- A double cone `D(z - ε t, z + ε t)` contains `z` for `ε > 0`. -/
lemma self_mem_doubleCone (ht : IsTimelike t) {ε : ℝ} (hε : 0 < ε) :
    z ∈ doubleCone t (z - ε • t) (z + ε • t) := by
  rw [mem_doubleCone, sub_sub_cancel, add_sub_cancel_left]
  exact ⟨ht.isFutureTimelike_self.smul hε, ht.isFutureTimelike_self.smul hε⟩

/-!
## C. The topology
-/

section Topology

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
variable (hE : coindex E = 1) (ht : IsTimelike t)
include hE ht

/-- A double cone is open. -/
lemma isOpen_doubleCone : IsOpen (doubleCone t x y) :=
  ((isOpen_futureTimelikeCone hE ht).preimage (continuous_id.sub continuous_const)).inter
    ((isOpen_futureTimelikeCone hE ht).preimage (continuous_const.sub continuous_id))

/-- Every continuous linear functional is `O(ε)` on the double cone `D(-ε t, ε t)`. Write
`φ = ⟪u, ·⟫` and `u = s⁻¹ (p - t)` with `p` future timelike; a future timelike `p` satisfies
`|⟪p, w⟫| < ε ⟪p, t⟫` on `D(-ε t, ε t)`. -/
lemma exists_abs_le_of_mem_doubleCone (φ : E →L[ℝ] ℝ) :
    ∃ C, ∀ ε w, w ∈ doubleCone t (-(ε • t)) (ε • t) → |φ w| ≤ ε * C := by
  have := finiteDimensional_of_coindex_eq_one hE
  obtain ⟨s, hs, hp⟩ := exists_isFutureTimelike_add_smul hE ht (sharpL E φ)
  refine ⟨s⁻¹ * (pseudoInner ℝ (t + s • sharpL E φ) t + pseudoInner ℝ t t),
    fun ε w ⟨hwx, hyw⟩ ↦ ?_⟩
  rw [sub_neg_eq_add] at hwx
  have hpos : ∀ {a b : E}, IsFutureTimelike t a → IsFutureTimelike t b →
      0 < pseudoInner ℝ a b := fun ha hb ↦ ha.inner_pos_of_isFutureCausal hE ht hb.isFutureCausal
  have h1 := hpos hp hwx
  have h2 := hpos hp hyw
  have h3 := hpos ht.isFutureTimelike_self hwx
  have h4 := hpos ht.isFutureTimelike_self hyw
  have hφ : φ w = s⁻¹ * (pseudoInner ℝ (t + s • sharpL E φ) w - pseudoInner ℝ t w) := by
    rw [pseudoInner_add_left, real_pseudoInner_smul_left, pseudoInner_sharpL_left,
      add_sub_cancel_left, inv_mul_cancel_left₀ hs.ne']
  simp only [pseudoInner_add_right, pseudoInner_sub_right, pseudoInner_smul_right] at h1 h2 h3 h4
  rw [hφ, abs_mul, abs_of_pos (inv_pos.2 hs), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hs.le)
  rw [abs_le, mul_add]
  constructor <;> linarith

/-- **The double cones `D(z - ε t, z + ε t)`, `ε > 0`, form a basis of neighbourhoods of `z`.** -/
lemma hasBasis_nhds_doubleCone (z : E) :
    (𝓝 z).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ doubleCone t (z - ε • t) (z + ε • t) := by
  have := finiteDimensional_of_coindex_eq_one hE
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨ε, hε, hεU⟩ ↦
    mem_of_superset ((isOpen_doubleCone hE ht).mem_nhds (self_mem_doubleCone ht hε)) hεU⟩⟩
  let φ := (Module.finBasis ℝ E).equivFunL
  have hg : Continuous fun v ↦ z + φ.symm v := continuous_const.add φ.symm.continuous
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1
    (hg.continuousAt.preimage_mem_nhds (by simpa using hU) : (fun v ↦ z + φ.symm v) ⁻¹' U ∈ 𝓝 0)
  choose C hC using fun i ↦ exists_abs_le_of_mem_doubleCone hE ht
    ((ContinuousLinearMap.proj i).comp (φ : E →L[ℝ] (Fin (finrank ℝ E) → ℝ)))
  set K := ∑ i, |C i| + 1 with hKdef
  have hK : 0 < K := by rw [hKdef]; positivity
  have hεpos : 0 < δ / (2 * K) := div_pos hδ (mul_pos two_pos hK)
  refine ⟨δ / (2 * K), hεpos, fun w hw ↦ ?_⟩
  have hw' : w - z ∈ doubleCone t (-((δ / (2 * K)) • t)) ((δ / (2 * K)) • t) := by
    obtain ⟨h1, h2⟩ := hw
    refine ⟨?_, ?_⟩
    · rwa [(by abel : w - z - -((δ / (2 * K)) • t) = w - (z - (δ / (2 * K)) • t))]
    · rwa [(by abel : (δ / (2 * K)) • t - (w - z) = z + (δ / (2 * K)) • t - w)]
  have hball : φ (w - z) ∈ Metric.ball 0 δ := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ]
    intro i
    have hi := hC i _ _ hw'
    have hCi : |C i| ≤ ∑ j, |C j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i)
    calc ‖φ (w - z) i‖ = |φ (w - z) i| := Real.norm_eq_abs _
      _ ≤ δ / (2 * K) * C i := hi
      _ ≤ δ / (2 * K) * K :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (C i)]) hεpos.le
      _ = δ / 2 := by
        rw [div_mul_eq_mul_div, mul_comm 2 K, ← div_div, mul_div_cancel_right₀ _ hK.ne']
      _ < δ := half_lt_self hδ
  simpa using hδU hball

/-- **The double cones form a basis of the topology** of a Lorentz vector space. -/
lemma isTopologicalBasis_doubleCone :
    TopologicalSpace.IsTopologicalBasis
      {D : Set E | ∃ x y, IsFutureTimelike t (y - x) ∧ doubleCone t x y = D} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun a U ha hU ↦ ?_
  · rintro _ ⟨x, y, -, rfl⟩
    exact isOpen_doubleCone hE ht
  obtain ⟨ε, hε, hεU⟩ := (hasBasis_nhds_doubleCone hE ht a).mem_iff.1 (hU.mem_nhds ha)
  refine ⟨_, ⟨a - ε • t, a + ε • t, ?_, rfl⟩, self_mem_doubleCone ht hε, hεU⟩
  rw [add_sub_sub_cancel, ← two_smul ℝ, smul_smul]
  exact ht.isFutureTimelike_self.smul (mul_pos two_pos hε)

end Topology

/-!
## D. The causal complement
-/

/-- The *causal complement* `O′` of a set `O`: the points strictly spacelike to every point of `O`,
`⟪x - y, x - y⟫ < 0`. It is Mathlib's upper polar of `O` for this (symmetric) relation. -/
def causalComplement (O : Set E) : Set E :=
  upperPolar (fun y x : E ↦ pseudoInner ℝ (x - y) (x - y) < 0) O

variable {O P : Set E}

@[simp]
lemma mem_causalComplement :
    x ∈ causalComplement O ↔ ∀ y ∈ O, pseudoInner ℝ (x - y) (x - y) < 0 :=
  Iff.rfl

/-- The lower polar of the spacelike relation is the causal complement too. -/
lemma lowerPolar_eq_causalComplement (O : Set E) :
    lowerPolar (fun y x : E ↦ pseudoInner ℝ (x - y) (x - y) < 0) O = causalComplement O := by
  ext x
  simp only [mem_lowerPolar_iff, mem_causalComplement]
  refine forall₂_congr fun y _ ↦ ?_
  rw [← neg_sub x y, pseudoInner_neg_left, pseudoInner_neg_right, neg_neg]

/-- `O ⊆ P′` iff `P ⊆ O′`: spacelike separation is symmetric. -/
lemma subset_causalComplement_comm : O ⊆ causalComplement P ↔ P ⊆ causalComplement O := by
  rw [causalComplement, subset_upperPolar_iff_subset_lowerPolar, lowerPolar_eq_causalComplement]

/-- **The causal complement is a Galois connection with itself.** -/
lemma gc_causalComplement :
    GaloisConnection (toDual ∘ causalComplement (E := E)) (causalComplement ∘ ofDual) :=
  fun _ _ ↦ subset_causalComplement_comm

/-- The causal complement is antitone. -/
lemma causalComplement_anti : Antitone (causalComplement (E := E)) :=
  upperPolar_anti _

@[gcongr]
lemma causalComplement_mono (h : O ⊆ P) : causalComplement P ⊆ causalComplement O :=
  causalComplement_anti h

/-- `O ⊆ O′′`. -/
lemma subset_causalComplement_causalComplement (O : Set E) :
    O ⊆ causalComplement (causalComplement O) :=
  subset_causalComplement_comm.1 subset_rfl

/-- `O′′′ = O′`. -/
@[simp]
lemma causalComplement_causalComplement_causalComplement (O : Set E) :
    causalComplement (causalComplement (causalComplement O)) = causalComplement O :=
  (gc_causalComplement (E := E)).l_u_l_eq_l O

@[simp]
lemma causalComplement_empty : causalComplement (∅ : Set E) = univ :=
  upperPolar_empty _

/-- No point is strictly spacelike to itself. -/
@[simp]
lemma causalComplement_univ : causalComplement (univ : Set E) = ∅ :=
  eq_empty_of_forall_notMem fun x hx ↦ by simpa using mem_causalComplement.1 hx x (mem_univ x)

@[simp]
lemma causalComplement_union (O P : Set E) :
    causalComplement (O ∪ P) = causalComplement O ∩ causalComplement P :=
  upperPolar_union _ O P

@[simp]
lemma causalComplement_iUnion {ι : Sort*} (O : ι → Set E) :
    causalComplement (⋃ i, O i) = ⋂ i, causalComplement (O i) :=
  upperPolar_iUnion _ O

lemma mem_causalComplement_singleton :
    x ∈ causalComplement {y} ↔ pseudoInner ℝ (x - y) (x - y) < 0 :=
  mem_upperPolar_singleton _

/-- A set and its causal complement are disjoint. -/
lemma disjoint_causalComplement (O : Set E) : Disjoint O (causalComplement O) :=
  disjoint_left.2 fun x hx hx' ↦ by simpa using mem_causalComplement.1 hx' x hx

/-- Translation commutes with the causal complement. -/
@[simp]
lemma vadd_causalComplement (a : E) (O : Set E) :
    a +ᵥ causalComplement O = causalComplement (a +ᵥ O) := by
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem, mem_causalComplement, mem_causalComplement, ← image_vadd,
    forall_mem_image]
  refine forall₂_congr fun y _ ↦ ?_
  rw [vadd_eq_add, vadd_eq_add, (by abel : -a + x - y = x - (a + y))]

/-- On a timelike line the causal complement is empty exactly for nonempty sets. -/
lemma causalComplement_eq_empty_iff_of_finrank_eq_one (ht : IsTimelike t)
    (hdim : finrank ℝ E = 1) : causalComplement O = ∅ ↔ O.Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ ↦ eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
  · by_contra hO
    rw [not_nonempty_iff_eq_empty.mp hO, causalComplement_empty] at h
    exact univ_nonempty.ne_empty h
  · have h := mem_causalComplement.1 hx y hy
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' t ht.ne_zero).1 hdim (x - y)
    rw [← ha, pseudoInner_smul_self] at h
    exact (mul_nonneg (mul_self_nonneg a) ht.le).not_gt h

/-!
## E. Causal completeness
-/

section CausalCompleteness

variable (hE : coindex E = 1) (ht : IsTimelike t)
include hE ht

/-- The points outside `x + V⁺` and `y - V⁺` are in the causal complement of `D(x, y)`: a point
causally related to `w ∈ D(x, y)` would lie in `x + V⁺` or in `y - V⁺`. -/
lemma mem_causalComplement_doubleCone (hx : ¬ IsFutureTimelike t (z - x))
    (hy : ¬ IsFutureTimelike t (y - z)) : z ∈ causalComplement (doubleCone t x y) := by
  rintro w ⟨hwx, hyw⟩
  by_contra h
  have h' : 0 ≤ pseudoInner ℝ (z - w) (z - w) := not_lt.1 h
  rcases le_or_gt 0 (pseudoInner ℝ (z - w) t) with hzt | hzt
  · rcases eq_zero_or_isFutureCausal hE ht h' hzt with h0 | hzw
    · rw [sub_eq_zero] at h0
      subst h0
      exact hx hwx
    · refine hx ?_
      rw [← sub_add_sub_cancel z w x]
      exact add_mem_futureTimelikeCone_of_mem_closedFutureCone hE ht ⟨hzw.1.1, hzw.2.le⟩ hwx
  · have hww : 0 ≤ pseudoInner ℝ (w - z) (w - z) := by
      rwa [← neg_sub, pseudoInner_neg_left, pseudoInner_neg_right, neg_neg]
    have hwt : 0 ≤ pseudoInner ℝ (w - z) t := by
      rw [← neg_sub, pseudoInner_neg_left]
      linarith
    rcases eq_zero_or_isFutureCausal hE ht hww hwt with h0 | hwz
    · rw [sub_eq_zero] at h0
      subst h0
      exact hy hyw
    · refine hy ?_
      rw [← sub_add_sub_cancel y w z]
      exact add_mem_futureTimelikeCone_of_mem_closedFutureCone' hE ht hyw ⟨hwz.1.1, hwz.2.le⟩

/-- The causal complement of a nonempty double cone is the complement of
`(x + V⁺) ∪ (y - V⁺)`. -/
lemma causalComplement_doubleCone [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (hxy : IsFutureTimelike t (y - x)) : causalComplement (doubleCone t x y) =
      {z | ¬ IsFutureTimelike t (z - x) ∧ ¬ IsFutureTimelike t (y - z)} := by
  refine subset_antisymm (fun z hz ↦ ⟨fun hzx ↦ ?_, fun hyz ↦ ?_⟩)
    fun z hz ↦ mem_causalComplement_doubleCone hE ht hz.1 hz.2
  · -- a point `x + s (z - x)` of `D(x, y)` near `x` is in the chronological past of `z`
    have hc : Tendsto (fun s : ℝ ↦ y - x - s • (z - x)) (𝓝[>] 0) (𝓝 (y - x)) :=
      ((Continuous.tendsto' (by fun_prop) 0 _ (by simp))).mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := ((hc.eventually ((isOpen_futureTimelikeCone hE ht).mem_nhds hxy)).and
      (Ioo_mem_nhdsGT one_pos)).exists
    have hw : x + s • (z - x) ∈ doubleCone t x y := by
      refine ⟨by rw [add_sub_cancel_left]; exact hzx.smul hs0.1, ?_⟩
      rw [(by abel : y - (x + s • (z - x)) = y - x - s • (z - x))]
      exact hs
    have := mem_causalComplement.1 hz _ hw
    rw [(by module : z - (x + s • (z - x)) = (1 - s) • (z - x))] at this
    exact lt_asymm (hzx.smul (sub_pos.2 hs0.2)).1 this
  · have hc : Tendsto (fun s : ℝ ↦ y - x - s • (y - z)) (𝓝[>] 0) (𝓝 (y - x)) :=
      ((Continuous.tendsto' (by fun_prop) 0 _ (by simp))).mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := ((hc.eventually ((isOpen_futureTimelikeCone hE ht).mem_nhds hxy)).and
      (Ioo_mem_nhdsGT one_pos)).exists
    have hw : y - s • (y - z) ∈ doubleCone t x y := by
      refine ⟨?_, by rw [sub_sub_cancel]; exact hyz.smul hs0.1⟩
      rw [(by abel : y - s • (y - z) - x = y - x - s • (y - z))]
      exact hs
    have := mem_causalComplement.1 hz _ hw
    rw [(by module : z - (y - s • (y - z)) = -((1 - s) • (y - z))), pseudoInner_neg_left,
      pseudoInner_neg_right, neg_neg] at this
    exact lt_asymm (hyz.smul (sub_pos.2 hs0.2)).1 this

/-- **Causal completeness of double cones**. `D(x, y)′′ = D(x, y)` in every Lorentz vector space of
dimension at least `2`. A point `z ∉ D(x, y)` is lightlike to a point of `D(x, y)′`: if
`z - x ∉ V⁺` and `y - z ∈ V⁺`, a future null `k` with `⟪z - x, k⟫ ≤ 0` carries `z` along `k` to
the null cone of `y`, and symmetrically. The dimension hypothesis is forced: in dimension `1`,
every nonempty double cone has empty causal complement
(`Counterexample.DoubleCone.causalComplement_causalComplement_ne`). -/
lemma causalComplement_causalComplement_doubleCone (hdim : 2 ≤ finrank ℝ E) (x y : E) :
    causalComplement (causalComplement (doubleCone t x y)) = doubleCone t x y := by
  refine subset_antisymm (fun z hz ↦ by_contra fun hzD ↦ ?_)
    (subset_causalComplement_causalComplement _)
  obtain ⟨w, hw, hzw⟩ : ∃ w ∈ causalComplement (doubleCone t x y),
      pseudoInner ℝ (z - w) (z - w) = 0 := by
    by_cases hzx : IsFutureTimelike t (z - x)
    · have hyz : ¬ IsFutureTimelike t (y - z) := fun h ↦ hzD ⟨hzx, h⟩
      obtain ⟨k, hk, hkk, hyzk⟩ := exists_isNull_inner_nonpos hE ht hdim hyz
      have hzxk := hzx.inner_pos_of_isFutureCausal hE ht hk
      obtain ⟨c, hc⟩ : ∃ c : ℝ,
          c * (2 * pseudoInner ℝ (z - x) k) = pseudoInner ℝ (z - x) (z - x) :=
        ⟨_, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hzxk.ne')⟩
      refine ⟨z - c • k, mem_causalComplement_doubleCone hE ht (fun h ↦ ?_) (fun h ↦ ?_), ?_⟩
      · have := h.1
        rw [IsTimelike, (by abel : z - c • k - x = z - x - c • k),
          pseudoInner_sub_smul_self_of_isNull hkk hc] at this
        exact lt_irrefl _ this
      · have := h.inner_pos_of_isFutureCausal hE ht hk
        rw [(by abel : y - (z - c • k) = y - z + c • k),
          pseudoInner_add_smul_of_isNull hkk] at this
        linarith
      · simp [pseudoInner_smul_right, hkk]
    · by_cases hyz : IsFutureTimelike t (y - z)
      · obtain ⟨k, hk, hkk, hzxk⟩ := exists_isNull_inner_nonpos hE ht hdim hzx
        have hyzk := hyz.inner_pos_of_isFutureCausal hE ht hk
        obtain ⟨c, hc⟩ : ∃ c : ℝ,
            c * (2 * pseudoInner ℝ (y - z) k) = pseudoInner ℝ (y - z) (y - z) :=
          ⟨_, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hyzk.ne')⟩
        refine ⟨z + c • k, mem_causalComplement_doubleCone hE ht (fun h ↦ ?_) (fun h ↦ ?_), ?_⟩
        · have := h.inner_pos_of_isFutureCausal hE ht hk
          rw [(by abel : z + c • k - x = z - x + c • k),
            pseudoInner_add_smul_of_isNull hkk] at this
          linarith
        · have := h.1
          rw [IsTimelike, (by abel : y - (z + c • k) = y - z - c • k),
            pseudoInner_sub_smul_self_of_isNull hkk hc] at this
          exact lt_irrefl _ this
        · simp [pseudoInner_smul_right, hkk]
      · exact ⟨z, mem_causalComplement_doubleCone hE ht hzx hyz, by simp⟩
  exact (mem_causalComplement.1 hz w hw).ne hzw

end CausalCompleteness

end PseudoInnerProductSpace
