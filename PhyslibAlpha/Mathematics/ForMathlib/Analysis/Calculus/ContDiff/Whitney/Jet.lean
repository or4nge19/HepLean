/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.BumpFunction.Whitney
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.Gluing
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.Symmetric
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Taylor

/-!
# Whitney jets on a subset

Taylor remainders for pairs of nearby points give a compatibility condition on the jet.

## i. Overview

The condition can be checked locally. A Taylor series defined on a neighbourhood satisfies
it on the subset, which gives the necessary direction of the extension theorem.

## ii. Key results

* `HasWhitneyJetOn` expresses the compatibility of the prescribed derivatives.
* `HasFTaylorSeriesUpToOn.hasWhitneyJetOn` gives the condition for Taylor coefficients.

## iii. Table of contents

- A. Compatibility of the Taylor coefficients

## iv. References

* H. Whitney, *Analytic extensions of differentiable functions defined in closed sets*,
  Trans. Amer. Math. Soc. 36 (1934), 63–89, Theorem I, p. 65.
* B. Malgrange, *Ideals of differentiable functions*, Oxford University Press, 1966, chapter I.
* A. Chang, *The Whitney extension theorem in high dimensions*, arXiv:1508.01779 (2015).
-/

/-!
## A. Compatibility of the Taylor coefficients
-/

public section

open Set Filter Asymptotics Topology Uniformity
open scoped Nat ContDiff

/-- Little-o along the filter of pairs of nearby points of `L`, in `ε`-`δ` form. -/
lemma isLittleO_uniformity_inf_principal_prod_iff {α F' : Type*} [PseudoMetricSpace α]
    [SeminormedAddCommGroup F'] {f : α × α → F'} {g : α × α → ℝ} {L : Set α} :
    f =o[𝓤 α ⊓ 𝓟 (L ×ˢ L)] g ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ L, ∀ y ∈ L, dist x y < δ → ‖f (x, y)‖ ≤ ε * ‖g (x, y)‖ := by
  rw [isLittleO_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [(Metric.uniformity_basis_dist.inf_principal (L ×ˢ L)).eventually_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x hx y hy hxy ↦ h ⟨hxy, hx, hy⟩⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun xy hxy ↦ h xy.1 hxy.2.1 xy.2 hxy.2.2 hxy.1⟩

section Definition

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- `p` is a **Whitney jet** of order `n` on `K`.
For every finite `m ≤ n` and `k ≤ m`, the difference between `p y k` and the
`k`-th derivative at `y` of the Taylor polynomial of order `m` of the jet at `x` is
`o(‖y - x‖ ^ (m - k))`, uniformly for `x, y` in each compact subset of `K`. -/
structure HasWhitneyJetOn (n : ℕ∞) (p : E → FormalMultilinearSeries 𝕜 E F) (K : Set E) :
    Prop where
  /-- Whitney's remainder condition, uniform on the compact subsets of `K`. -/
  isLittleO : ∀ m : ℕ, m ≤ n → ∀ k ≤ m, ∀ L ⊆ K, IsCompact L →
    (fun xy : E × E ↦ p xy.2 k - iteratedFDeriv 𝕜 k
      (FormalMultilinearSeries.partialSum (fun j ↦ (j ! : 𝕜)⁻¹ • p xy.1 j) (m + 1))
        (xy.2 - xy.1)) =o[𝓤 E ⊓ 𝓟 (L ×ˢ L)] fun xy ↦ ‖xy.2 - xy.1‖ ^ (m - k)

variable {n m : ℕ∞} {p q : E → FormalMultilinearSeries 𝕜 E F} {K L : Set E}

namespace HasWhitneyJetOn

/-- On the diagonal, the order-`k` remainder of the degree-`k` polynomial vanishes.
Its top derivative is constant, so it recovers the coefficient at every displacement. -/
lemma iteratedFDeriv_partialSum_eq (h : HasWhitneyJetOn n p K) (k : ℕ) (hk : k ≤ n)
    (x : E) (hx : x ∈ K) (v : E) :
    iteratedFDeriv 𝕜 k
      (FormalMultilinearSeries.partialSum (fun j ↦ (j ! : 𝕜)⁻¹ • p x j) (k + 1)) v = p x k := by
  let q : FormalMultilinearSeries 𝕜 E F := fun j ↦ (j ! : 𝕜)⁻¹ • p x j
  have he : p x k = iteratedFDeriv 𝕜 k (q.partialSum (k + 1)) 0 := by
    refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
    obtain ⟨δ, hδ, hle⟩ := isLittleO_uniformity_inf_principal_prod_iff.mp
      (h.isLittleO k hk k le_rfl {x} (singleton_subset_iff.mpr hx) isCompact_singleton) ε hε
    simpa only [q, sub_self, Nat.sub_self, pow_zero, norm_one, mul_one, zero_add] using
      hle x rfl x rfl (by rwa [dist_self])
  refine Eq.trans ?_ he.symm
  ext w
  rw [q.iteratedFDeriv_partialSum_succ_apply, q.iteratedFDeriv_partialSum_succ_apply]

/-- Every coefficient through the specified order is symmetric. -/
lemma domDomCongr (h : HasWhitneyJetOn n p K) (k : ℕ) (hk : k ≤ n) (x : E) (hx : x ∈ K)
    (σ : Equiv.Perm (Fin k)) : (p x k).domDomCongr σ = p x k := by
  rw [← h.iteratedFDeriv_partialSum_eq k hk x hx 0]
  exact (FormalMultilinearSeries.contDiff_partialSum _ _).contDiffAt.domDomCongr_iteratedFDeriv σ

/-- Each coefficient through order `n` is uniformly continuous on every compact subset. -/
lemma uniformContinuousOn (h : HasWhitneyJetOn n p K) (k : ℕ) (hk : k ≤ n)
    (hLK : L ⊆ K) (hL : IsCompact L) : UniformContinuousOn (p · k) L := by
  refine Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hle⟩ := isLittleO_uniformity_inf_principal_prod_iff.mp
    (h.isLittleO k hk k le_rfl L hLK hL) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [dist_comm, dist_eq_norm]
  simpa only [h.iteratedFDeriv_partialSum_eq k hk x (hLK hx), Nat.sub_self, pow_zero, norm_one,
    mul_one] using hle x hx y hy hxy

/-- Each coefficient through order `n` is continuous on the whole set. -/
lemma continuousOn (h : HasWhitneyJetOn n p K) (k : ℕ) (hk : k ≤ n) :
    ContinuousOn (p · k) K := by
  rw [continuousOn_iff_continuous_domRestrict, CompactlyCoherentSpace.isCoherentWith.continuous_iff]
  intro L hL
  have hc : IsCompact L := hL
  exact (h.uniformContinuousOn k hk (image_subset_iff.mpr fun x _ ↦ x.property)
    (hc.image continuous_subtype_val)).continuousOn.comp continuous_subtype_val.continuousOn
      (mapsTo_image _ _)

@[gcongr]
lemma mono (h : HasWhitneyJetOn n p K) (hLK : L ⊆ K) : HasWhitneyJetOn n p L where
  isLittleO m hm k hk L' hL' hc := h.isLittleO m hm k hk L' (hL'.trans hLK) hc

@[gcongr]
lemma of_le (h : HasWhitneyJetOn n p K) (hmn : m ≤ n) : HasWhitneyJetOn m p K where
  isLittleO m' hm' := h.isLittleO m' (hm'.trans hmn)

/-- Whitney jets only see their terms of order at most `n` at the points of `K`. -/
lemma congr (h : HasWhitneyJetOn n p K) (hpq : ∀ x ∈ K, ∀ k : ℕ, k ≤ n → q x k = p x k) :
    HasWhitneyJetOn n q K where
  isLittleO m hm k hkm L hLK hL := by
    refine (h.isLittleO m hm k hkm L hLK hL).congr' ?_ EventuallyEq.rfl
    filter_upwards [mem_inf_of_right (mem_principal_self (L ×ˢ L))] with xy hxy
    have hT : FormalMultilinearSeries.partialSum (fun j ↦ (j ! : 𝕜)⁻¹ • q xy.1 j) (m + 1) =
        FormalMultilinearSeries.partialSum (fun j ↦ (j ! : 𝕜)⁻¹ • p xy.1 j) (m + 1) :=
      funext fun v ↦ Finset.sum_congr rfl fun j hj ↦ by
        simp only [hpq xy.1 (hLK hxy.1) j
          ((Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans hm)]
    rw [hT, hpq xy.2 (hLK hxy.2) k ((Nat.cast_le.2 hkm).trans hm)]

end HasWhitneyJetOn

/-- Characterization with symmetry and continuity made explicit. Both follow from the
remainder condition alone. -/
lemma hasWhitneyJetOn_iff (n : ℕ∞) (p : E → FormalMultilinearSeries 𝕜 E F) (K : Set E) :
    HasWhitneyJetOn n p K ↔
    (∀ k : ℕ, k ≤ n → ∀ x ∈ K, ∀ σ : Equiv.Perm (Fin k), (p x k).domDomCongr σ = p x k) ∧
    (∀ k : ℕ, k ≤ n → ContinuousOn (p · k) K) ∧
    ∀ m : ℕ, m ≤ n → ∀ k ≤ m, ∀ L ⊆ K, IsCompact L →
      (fun xy : E × E ↦ p xy.2 k - iteratedFDeriv 𝕜 k
        (FormalMultilinearSeries.partialSum (fun j ↦ (j ! : 𝕜)⁻¹ • p xy.1 j) (m + 1))
          (xy.2 - xy.1)) =o[𝓤 E ⊓ 𝓟 (L ×ˢ L)] fun xy ↦ ‖xy.2 - xy.1‖ ^ (m - k) :=
  ⟨fun h ↦ ⟨h.domDomCongr, h.continuousOn, h.isLittleO⟩, fun h ↦ ⟨h.2.2⟩⟩

lemma hasWhitneyJetOn_congr (hpq : ∀ x ∈ K, ∀ k : ℕ, k ≤ n → q x k = p x k) :
    HasWhitneyJetOn n q K ↔ HasWhitneyJetOn n p K :=
  ⟨fun h ↦ h.congr fun x hx k hk ↦ (hpq x hx k hk).symm, fun h ↦ h.congr hpq⟩

@[simp]
lemma hasWhitneyJetOn_empty : HasWhitneyJetOn n p ∅ where
  isLittleO _ _ _ _ L hL _ := by
    simp [subset_empty_iff.1 hL]

/-- Whitney jets of order `⊤` are Whitney jets of every finite order. -/
lemma hasWhitneyJetOn_top_iff : HasWhitneyJetOn ⊤ p K ↔ ∀ n : ℕ, HasWhitneyJetOn n p K :=
  ⟨fun h _ ↦ h.of_le le_top, fun h ↦
    ⟨fun m _ ↦ (h m).isLittleO m le_rfl⟩⟩

/-- On a singleton, a Whitney jet is a family of symmetric terms: the remainder vanishes. -/
lemma hasWhitneyJetOn_singleton [CharZero 𝕜] {x : E} :
    HasWhitneyJetOn n p {x} ↔
      ∀ k : ℕ, k ≤ n → ∀ σ : Equiv.Perm (Fin k), (p x k).domDomCongr σ = p x k := by
  refine ⟨fun h k hk ↦ h.domDomCongr k hk x rfl, fun h ↦
    ⟨fun m hm k hkm L hL _ ↦ ?_⟩⟩
  refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [mem_inf_of_right (mem_principal_self (L ×ˢ L))] with xy hxy
  rw [mem_singleton_iff.1 (hL hxy.1), mem_singleton_iff.1 (hL hxy.2), sub_self,
    FormalMultilinearSeries.iteratedFDeriv_partialSum_factorial_zero _ (Nat.lt_succ_of_le hkm)
      (h k ((Nat.cast_le.2 hkm).trans hm)), sub_self]

/-- A Whitney jet of order `0` is a continuous function on `K`. -/
lemma hasWhitneyJetOn_zero_iff [CharZero 𝕜] :
    HasWhitneyJetOn 0 p K ↔ ContinuousOn (p · 0) K := by
  refine ⟨fun h ↦ h.continuousOn 0 le_rfl, fun h ↦ ⟨fun m hm k hkm L hLK hL ↦ ?_⟩⟩
  obtain rfl : m = 0 := by exact_mod_cast nonpos_iff_eq_zero.1 hm
  obtain rfl : k = 0 := Nat.le_zero.1 hkm
  rw [isLittleO_uniformity_inf_principal_prod_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (hL.uniformContinuousOn_of_continuous (h.mono hLK)) ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  rw [FormalMultilinearSeries.iteratedFDeriv_partialSum_factorial_succ _ 0
    (fun σ ↦ by ext v; simp [Subsingleton.elim (fun i ↦ v (σ i)) v]), pow_zero, norm_one,
    mul_one, ← dist_eq_norm, dist_comm]
  exact (hδ' x hx y hy hxy).le

namespace HasWhitneyJetOn

/-- Composing a Whitney jet with a continuous linear map on the left gives a Whitney jet. -/
lemma continuousLinearMap_comp (h : HasWhitneyJetOn n p K) (g : F →L[𝕜] G) :
    HasWhitneyJetOn n (fun x ↦ g.compFormalMultilinearSeries (p x)) K where
  isLittleO m hm k hkm L hLK hL := by
    refine ((ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : Fin k ↦ E) F G
      g).isBigO_comp _ _).trans_isLittleO (h.isLittleO m hm k hkm L hLK hL) |>.congr_left
        fun xy ↦ ?_
    have hT : FormalMultilinearSeries.partialSum
        (fun j ↦ (j ! : 𝕜)⁻¹ • g.compFormalMultilinearSeries (p xy.1) j) (m + 1) =
        g ∘ FormalMultilinearSeries.partialSum (fun j ↦ (j ! : 𝕜)⁻¹ • p xy.1 j) (m + 1) :=
      funext fun v ↦ by simp [FormalMultilinearSeries.partialSum]
    rw [hT, g.iteratedFDeriv_comp_left (f := FormalMultilinearSeries.partialSum
      (fun j ↦ (j ! : 𝕜)⁻¹ • p xy.1 j) (m + 1))
      (FormalMultilinearSeries.contDiff_partialSum _ _ (n := k)).contDiffAt le_rfl]
    ext v
    simp

/-- The sum of two Whitney jets is a Whitney jet. -/
lemma add (hp : HasWhitneyJetOn n p K) (hq : HasWhitneyJetOn n q K) :
    HasWhitneyJetOn n (p + q) K where
  isLittleO m hm k hkm L hLK hL := by
    refine ((hp.isLittleO m hm k hkm L hLK hL).add
      (hq.isLittleO m hm k hkm L hLK hL)).congr_left fun xy ↦ ?_
    have hT : FormalMultilinearSeries.partialSum
        (fun j ↦ (j ! : 𝕜)⁻¹ • (p + q) xy.1 j) (m + 1) =
        FormalMultilinearSeries.partialSum (fun j ↦ (j ! : 𝕜)⁻¹ • p xy.1 j) (m + 1) +
          FormalMultilinearSeries.partialSum (fun j ↦ (j ! : 𝕜)⁻¹ • q xy.1 j) (m + 1) :=
      funext fun v ↦ by
        simp [FormalMultilinearSeries.partialSum, smul_add, Finset.sum_add_distrib]
    rw [hT, iteratedFDeriv_add_apply
      (f := FormalMultilinearSeries.partialSum (fun j ↦ (j ! : 𝕜)⁻¹ • p xy.1 j) (m + 1))
      (g := FormalMultilinearSeries.partialSum (fun j ↦ (j ! : 𝕜)⁻¹ • q xy.1 j) (m + 1))
      (FormalMultilinearSeries.contDiff_partialSum _ _ (n := k)).contDiffAt
      (FormalMultilinearSeries.contDiff_partialSum _ _ (n := k)).contDiffAt]
    simp only [Pi.add_apply, FormalMultilinearSeries.add_apply]
    abel

/-- A scalar multiple of a Whitney jet is a Whitney jet. -/
lemma smul (h : HasWhitneyJetOn n p K) (c : 𝕜) : HasWhitneyJetOn n (c • p) K :=
  (h.continuousLinearMap_comp (c • ContinuousLinearMap.id 𝕜 F)).congr fun x _ k _ ↦ by
    ext v
    simp

lemma neg (h : HasWhitneyJetOn n p K) : HasWhitneyJetOn n (-p) K :=
  (h.smul (-1)).congr fun x _ k _ ↦ by
    ext v
    simp

lemma sub (hp : HasWhitneyJetOn n p K) (hq : HasWhitneyJetOn n q K) :
    HasWhitneyJetOn n (p - q) K :=
  (hp.add hq.neg).congr fun x _ k _ ↦ by rw [sub_eq_add_neg]

end HasWhitneyJetOn

lemma hasWhitneyJetOn_zero : HasWhitneyJetOn n (0 : E → FormalMultilinearSeries 𝕜 E F) K where
  isLittleO _ _ _ _ _ _ _ :=
    (isLittleO_zero _ _).congr' (Eventually.of_forall fun xy ↦ by
      have h0 : ∀ N, FormalMultilinearSeries.partialSum
          (fun _ ↦ 0 : FormalMultilinearSeries 𝕜 E F) N = 0 := fun N ↦
        funext fun v ↦ by simp [FormalMultilinearSeries.partialSum]
      simp [h0]) EventuallyEq.rfl

variable (𝕜 F) in
/-- The Whitney jets of order `n` on `K`, a submodule of the families of formal multilinear
series. -/
def whitneyJets (n : ℕ∞) (K : Set E) : Submodule 𝕜 (E → FormalMultilinearSeries 𝕜 E F) where
  carrier := {p | HasWhitneyJetOn n p K}
  zero_mem' := hasWhitneyJetOn_zero
  add_mem' := HasWhitneyJetOn.add
  smul_mem' c _ h := h.smul c

@[simp]
lemma mem_whitneyJets : p ∈ whitneyJets 𝕜 F n K ↔ HasWhitneyJetOn n p K :=
  Iff.rfl

/-- The submodule of Whitney jets shrinks as the order or the set grows. -/
@[gcongr]
lemma whitneyJets_anti (hmn : m ≤ n) (hLK : L ⊆ K) :
    whitneyJets 𝕜 F n K ≤ whitneyJets 𝕜 F m L :=
  fun _ h ↦ ((mem_whitneyJets.1 h).of_le hmn).mono hLK

@[simp]
lemma whitneyJets_empty : whitneyJets 𝕜 F n (∅ : Set E) = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ hasWhitneyJetOn_empty

/-- Composing a Whitney jet with a continuous linear map on the right gives a Whitney jet on the
preimage. -/
lemma HasWhitneyJetOn.compContinuousLinearMap (h : HasWhitneyJetOn n p K) (e : G →L[𝕜] E) :
    HasWhitneyJetOn n (fun x ↦ (p (e x)).compContinuousLinearMap e) (e ⁻¹' K) where
  isLittleO m hm k hkm L' hL'K hL' := by
    have htend : Tendsto (fun xy : G × G ↦ (e xy.1, e xy.2)) (𝓤 G ⊓ 𝓟 (L' ×ˢ L'))
        (𝓤 E ⊓ 𝓟 ((e '' L') ×ˢ (e '' L'))) :=
      tendsto_inf.2 ⟨e.uniformContinuous.mono_left inf_le_left, tendsto_principal.2
        (eventually_inf_principal.2 (Eventually.of_forall fun xy hxy ↦
          ⟨mem_image_of_mem e hxy.1, mem_image_of_mem e hxy.2⟩))⟩
    have h1 := (h.isLittleO m hm k hkm (e '' L') (image_subset_iff.2 hL'K)
      (hL'.image e.continuous)).comp_tendsto htend
    have h2 : (fun xy : G × G ↦ ‖e xy.2 - e xy.1‖ ^ (m - k)) =O[𝓤 G ⊓ 𝓟 (L' ×ˢ L')]
        fun xy ↦ ‖xy.2 - xy.1‖ ^ (m - k) := by
      refine IsBigO.of_bound (‖e‖ ^ (m - k)) (Eventually.of_forall fun xy ↦ ?_)
      simp only [norm_pow, norm_norm]
      rw [← mul_pow, ← map_sub]
      exact pow_le_pow_left₀ (norm_nonneg _) (e.le_opNorm _) _
    refine (((ContinuousMultilinearMap.compContinuousLinearMapL fun _ : Fin k ↦ e).isBigO_comp
      _ _).trans_isLittleO (h1.trans_isBigO h2)).congr_left fun xy ↦ ?_
    have hT : FormalMultilinearSeries.partialSum
        (fun j ↦ (j ! : 𝕜)⁻¹ • (p (e xy.1)).compContinuousLinearMap e j) (m + 1) =
        FormalMultilinearSeries.partialSum (fun j ↦ (j ! : 𝕜)⁻¹ • p (e xy.1) j) (m + 1) ∘ e :=
      funext fun v ↦ by simp [FormalMultilinearSeries.partialSum, Function.comp_def]
    rw [hT, e.iteratedFDeriv_comp_right (f := FormalMultilinearSeries.partialSum
      (fun j ↦ (j ! : 𝕜)⁻¹ • p (e xy.1) j) (m + 1))
      (FormalMultilinearSeries.contDiff_partialSum _ _ (n := k)) _ le_rfl, map_sub]
    ext v
    simp [Function.comp_def]

end Definition

section Necessity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ∞} {f : E → F} {p : E → FormalMultilinearSeries ℝ E F} {K U : Set E}

/-- **Taylor's theorem, uniform on compacts**: the Taylor series of a `C^n` map on an open set `U`
is a Whitney jet of order `n` on every subset of `U`. Neither completeness, nor finite dimension,
nor closedness of `K` is needed. -/
lemma HasFTaylorSeriesUpToOn.hasWhitneyJetOn (hf : HasFTaylorSeriesUpToOn n f p U)
    (hU : IsOpen U) (hKU : K ⊆ U) : HasWhitneyJetOn n p K := by
  have hsymm : ∀ k : ℕ, k ≤ n → ∀ x ∈ U, ∀ σ : Equiv.Perm (Fin k),
      (p x k).domDomCongr σ = p x k := fun k hk x hx σ ↦ by
    have hk' : ((k : ℕ∞) : ℕ∞ω) ≤ n := by exact_mod_cast hk
    rw [hf.eq_iteratedFDerivWithin_of_uniqueDiffOn hk' hU.uniqueDiffOn hx]
    exact hf.contDiffOn.domDomCongr_iteratedFDerivWithin_of_le hU.uniqueDiffOn
      (by rwa [minSmoothness_of_isRCLikeNormedField]) hx
      (by rw [hU.interior_eq]; exact subset_closure hx) σ
  refine ⟨fun m hm k hkm L hLK hL ↦ ?_⟩
  have hm' : ((m : ℕ∞) : ℕ∞ω) ≤ n := by exact_mod_cast hm
  rw [isLittleO_uniformity_inf_principal_prod_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := hL.exists_thickening_subset_open hU (hLK.trans hKU)
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.mem_uniformity_dist.1
    (hL.uniformContinuousAt_of_continuousAt (p · m) (fun x hx ↦ (hf.cont m hm').continuousAt
      (hU.mem_nhds (hKU (hLK hx)))) (Metric.dist_mem_uniformity hε))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx y hy hxy ↦ ?_⟩
  have hball : Metric.ball x δ₁ ⊆ U := (Metric.ball_subset_thickening hx δ₁).trans hδ₁U
  have hyb : y ∈ Metric.ball x δ₁ := by
    rw [Metric.mem_ball, dist_comm]
    exact hxy.trans_le (min_le_left _ _)
  have hT := ((hf.of_le hm').mono hball).norm_sub_iteratedFDeriv_partialSum_le (convex_ball x δ₁)
    (Metric.mem_ball_self hδ₁) hyb
    (fun k hk ↦ hsymm k ((Nat.cast_le.2 hk).trans hm) x (hball (Metric.mem_ball_self hδ₁)))
    (C := ε) (fun z hz ↦ ?_) hkm
  · simpa only [norm_pow, norm_norm] using hT
  · rw [← dist_eq_norm, dist_comm]
    refine (hδ₂' ?_ hx).le
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    exact (norm_sub_le_of_mem_segment hz).trans_lt
      ((by rw [← dist_eq_norm, dist_comm]; exact hxy.trans_le (min_le_right _ _)))

/-- The iterated derivatives of a `C^n` map form a Whitney jet of order `n` on every set. -/
lemma ContDiff.hasWhitneyJetOn_iteratedFDeriv (hf : ContDiff ℝ n f) (K : Set E) :
    HasWhitneyJetOn n (fun x k ↦ iteratedFDeriv ℝ k f x) K :=
  ((contDiff_iff_ftaylorSeries.1 hf).hasFTaylorSeriesUpToOn univ).hasWhitneyJetOn isOpen_univ
    (subset_univ K)

/-- A Taylor series within a convex set whose terms are symmetric is a Whitney jet: Taylor's
theorem along the segments of `K`, with the uniform continuity of the top term on the compact
union of the segments between points of a compact subset. No closedness, interior, completeness
or finite dimension is needed. -/
lemma HasFTaylorSeriesUpToOn.hasWhitneyJetOn_of_convex (hf : HasFTaylorSeriesUpToOn n f p K)
    (hK : Convex ℝ K)
    (hp : ∀ k : ℕ, k ≤ n → ∀ x ∈ K, ∀ σ : Equiv.Perm (Fin k), (p x k).domDomCongr σ = p x k) :
    HasWhitneyJetOn n p K := by
  refine ⟨fun m hm k hkm L hLK hL ↦ ?_⟩
  have hm' : ((m : ℕ∞) : ℕ∞ω) ≤ n := by exact_mod_cast hm
  set L' := (fun t : (E × E) × ℝ ↦ t.1.1 + t.2 • (t.1.2 - t.1.1)) '' ((L ×ˢ L) ×ˢ Icc 0 1)
    with hL'
  have hL'c : IsCompact L' := ((hL.prod hL).prod isCompact_Icc).image (by fun_prop)
  have hL'K : L' ⊆ K := by
    rintro _ ⟨⟨⟨x, y⟩, t⟩, ⟨⟨hx, hy⟩, ht⟩, rfl⟩
    exact hK.add_smul_sub_mem (hLK hx) (hLK hy) ht
  have hsegL' : ∀ x ∈ L, ∀ y ∈ L, segment ℝ x y ⊆ L' := by
    intro x hx y hy z hz
    rw [segment_eq_image'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨((x, y), t), ⟨⟨hx, hy⟩, ht⟩, rfl⟩
  rw [isLittleO_uniformity_inf_principal_prod_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (hL'c.uniformContinuousOn_of_continuous ((hf.cont m hm').mono hL'K)) ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  have hT := (hf.of_le hm').norm_sub_iteratedFDeriv_partialSum_le hK (hLK hx) (hLK hy)
    (fun k hk ↦ hp k ((Nat.cast_le.2 hk).trans hm) x (hLK hx)) (C := ε) (fun z hz ↦ ?_) hkm
  · simpa only [norm_pow, norm_norm] using hT
  · rw [← dist_eq_norm, dist_comm]
    refine (hδ' x (hsegL' x hx y hy (left_mem_segment ℝ x y)) z (hsegL' x hx y hy hz) ?_).le
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    exact (norm_sub_le_of_mem_segment hz).trans_lt
      (by rw [← dist_eq_norm, dist_comm]; exact hxy)

/-- A map `C^n` within a convex set with nonempty interior has its Taylor series within that set as
a Whitney jet: symmetry is automatic there. -/
lemma ContDiffOn.hasWhitneyJetOn_ftaylorSeriesWithin (hf : ContDiffOn ℝ n f K)
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) :
    HasWhitneyJetOn n (ftaylorSeriesWithin ℝ f K) K := by
  have hu := uniqueDiffOn_convex hK hKi
  refine (hf.ftaylorSeriesWithin hu).hasWhitneyJetOn_of_convex hK fun k hk x hx σ ↦
    hf.domDomCongr_iteratedFDerivWithin_of_le hu
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast hk) hx ?_ σ
  rw [hK.closure_interior_eq_closure_of_nonempty_interior hKi]
  exact subset_closure hx

end Necessity
