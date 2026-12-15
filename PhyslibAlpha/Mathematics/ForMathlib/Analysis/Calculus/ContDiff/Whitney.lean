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
# Whitney jets and Whitney's extension theorem

A family `p : E → FormalMultilinearSeries 𝕜 E F` is a *Whitney jet of order `n`* on a set `K`
(`HasWhitneyJetOn n p K`) if, with the conventions of `HasFTaylorSeriesUpToOn` (`p x k` is the
`k`-th derivative), for every finite `m ≤ n` and `k ≤ m`, Whitney's remainder
`R_k (x, y) = p y k - D^k T_x (y - x)`, `T_x h = ∑ j ≤ m, (j !)⁻¹ • p x j (h, …, h)`,
is `o(‖y - x‖ ^ (m - k))` as `y - x → 0`, uniformly for `x, y` in each compact subset of `K`.
`D^k T_x (y - x)` is the `k`-th derivative at `y` of the Taylor polynomial of order `m` of the jet
at `x`, so this is Whitney's condition `(R_x^m F)^k (y) = o(|x - y| ^ (m - k))`.

## i. Overview

The restriction of the Taylor series of a `C^n` map on an open set `U` to any `K ⊆ U` is a Whitney
jet (Taylor's theorem, uniform on compacts), and so is a Taylor series within a convex set whose
terms are symmetric. Whitney's extension theorem is the converse for closed sets in finite
dimension: a Whitney jet of order `r ≤ ∞` on a closed `K` is the jet on `K` of a `C^r` map,
smooth off `K`. Its corollary for closed convex sets, with no interior hypothesis, is that a map
`C^n` (`n ≤ ∞`) within such a set agrees near each point with a map `C^n` at that point; the
ranges of real models with corners are such sets.

* `HasWhitneyJetOn n p K`: `p` is a Whitney jet of order `n : ℕ∞` on `K`.
* `whitneyJets 𝕜 F n K`: the Whitney jets of order `n` on `K`, as a submodule.

**Implementation notes**

Uniformity on compacts is the filter `𝓤 E ⊓ 𝓟 (L ×ˢ L)` of pairs of nearby points of `L`
(`isLittleO_uniformity_inf_principal_prod_iff` unfolds it). The Taylor polynomial of the jet is
Mathlib's `FormalMultilinearSeries.partialSum` of the coefficients `(j !)⁻¹ • p x j`, a polynomial
in the displacement. At `m = k` the comparison function is one, even on the diagonal. Thus
`p x k` equals the constant top derivative of the Taylor polynomial, giving symmetry. The same
estimate on pairs gives uniform continuity on compacts. The remainder conditions for every finite
`m ≤ n` are included, so that `HasWhitneyJetOn.of_le` is immediate and `n = ⊤` means Whitney jets
of every finite order.

The extension is `x ↦ ∑ χ i x • T_{a i} x` off `K`, for the Whitney partition of unity of
`exists_whitney_partitionOfUnity` on `ι → ℝ` and Taylor polynomials at points `a i ∈ K` within a
fixed multiple of `infDist x K`; a general finite-dimensional space is reached through a basis. Two
Taylor polynomials of the jet differ by the Taylor polynomial of the remainders
(`norm_iteratedFDeriv_taylor_sub_le`), and the derivative bounds `infDist x K ^ (-m)` of the
partition are compensated by the powers of `infDist x K` in the remainders. For `C^∞` the order
of the Taylor polynomial attached to a cube grows as the cube shrinks, slowly enough that on each
compact piece of `K` the jet of that order is Whitney with constant one and its terms are at most
the inverse cube size. Local finiteness avoids any completeness assumption on `F`.

For the pointwise convex extension at order `∞`, the neighbourhoods of `C^m` regularity can
shrink with `m`. The finite-order extensions are glued at the point. In the global agreement
theorem, projection onto the affine span reduces the case of empty interior to one with
nonempty interior. The convex extension criterion can fail without a closed convex representative
(`Counterexample.ContDiffExtension.not_exists_contDiffAt`,
`Counterexample.ContDiffExtension.not_exists_contDiffAt_slit`), and the remainder condition is
forced beyond continuity of the jet (`Counterexample.WhitneyJet.not_hasWhitneyJetOn`), and its
uniformity on compacts beyond the pointwise condition
(`Counterexample.WhitneyJet.not_hasWhitneyJetOn_oscJet`).

## ii. Key results

* `HasWhitneyJetOn.exists_contDiff`: **Whitney's extension theorem**, of every order `n ≤ ∞`, in
  a finite-dimensional real normed space, with any real normed target.
* `hasWhitneyJetOn_iff_exists_contDiff`: on a closed set, the Whitney jets of order `n ≤ ∞` are
  the jets of the `C^n` maps.
* `HasFTaylorSeriesUpToOn.hasWhitneyJetOn`: the Taylor series of a `C^n` map on an open set is a
  Whitney jet on every subset.
* `HasFTaylorSeriesUpToOn.hasWhitneyJetOn_of_convex`: a Taylor series within a convex set with
  symmetric terms is a Whitney jet; `ContDiffOn.hasWhitneyJetOn_ftaylorSeriesWithin`, its form for
  convex sets with nonempty interior, where symmetry is automatic.
* `ContDiffOn.exists_contDiff_eqOn_of_isClosed_convex` gives a global extension on any closed
  convex set. With nonempty interior, `ContDiffOn.exists_contDiff_of_convex` also prescribes the
  derivatives within the set.
* `Convex.contDiffWithinAt_iff_exists_contDiffAt_of_eventuallyEq` gives the pointwise criterion
  whenever the punctured germ has a closed convex representative.
* `hasWhitneyJetOn_zero_iff`, `hasWhitneyJetOn_top_iff`, `hasWhitneyJetOn_singleton`,
  `hasWhitneyJetOn_empty`; `HasWhitneyJetOn.mono`, `HasWhitneyJetOn.of_le`,
  `HasWhitneyJetOn.congr`, `HasWhitneyJetOn.add`, `HasWhitneyJetOn.smul`,
  `HasWhitneyJetOn.continuousLinearMap_comp`, `HasWhitneyJetOn.compContinuousLinearMap`.

Whitney's Theorem I, part (3), says “`F(x)` is analytic in `E-A`.” The partition of unity
argument here gives smoothness off the closed set. It works for all finite orders and infinite
order, with any norm on a finite-dimensional real source and an arbitrary real normed target,
including incomplete targets. Necessity holds without finite dimension.

## iii. Table of contents

- A. Whitney jets and Whitney's extension theorem

## iv. References

* H. Whitney, *Analytic extensions of differentiable functions defined in closed sets*,
  Trans. Amer. Math. Soc. 36 (1934), 63–89, Theorem I, p. 65.
* B. Malgrange, *Ideals of differentiable functions*, Oxford University Press, 1966, chapter I.
* A. Chang, *The Whitney extension theorem in high dimensions*, arXiv:1508.01779 (2015).
-/

/-!
## A. Whitney jets and Whitney's extension theorem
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

section Extension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Taylor polynomials of two terms of a Whitney jet differ, with their derivatives, by the
Whitney remainders at the second point: if `‖R_j (a, b)‖ ≤ ε ‖b - a‖ ^ (r - j)` for `j ≤ r`, and
`‖b - a‖, ‖y - b‖ ≤ t`, then the `k`-th derivatives at `y` of the Taylor polynomials of order `r` at
`b` and at `a` differ by at most `(∑ j ≤ r, j.descFactorial k / j !) ε t ^ (r - k)`. -/
lemma norm_iteratedFDeriv_taylor_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → FormalMultilinearSeries ℝ E F} {r k : ℕ} (hk : k ≤ r) {a b y : E}
    (hpa : ∀ j ≤ r, ∀ σ : Equiv.Perm (Fin j), (p a j).domDomCongr σ = p a j)
    (hpb : ∀ j ≤ r, ∀ σ : Equiv.Perm (Fin j), (p b j).domDomCongr σ = p b j) {ε t : ℝ}
    (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hR : ∀ j ≤ r, ‖p b j - iteratedFDeriv ℝ j (fun z ↦ FormalMultilinearSeries.partialSum
      (fun i ↦ (i ! : ℝ)⁻¹ • p a i) (r + 1) (z - a)) b‖ ≤ ε * ‖b - a‖ ^ (r - j))
    (hba : ‖b - a‖ ≤ t) (hyb : ‖y - b‖ ≤ t) :
    ‖iteratedFDeriv ℝ k (fun z ↦ FormalMultilinearSeries.partialSum
        (fun i ↦ (i ! : ℝ)⁻¹ • p b i) (r + 1) (z - b)) y -
      iteratedFDeriv ℝ k (fun z ↦ FormalMultilinearSeries.partialSum
        (fun i ↦ (i ! : ℝ)⁻¹ • p a i) (r + 1) (z - a)) y‖ ≤
      (∑ j ∈ Finset.range (r + 1), (j.descFactorial k : ℝ) * (j ! : ℝ)⁻¹) * ε * t ^ (r - k) := by
  set Pa := fun z ↦ FormalMultilinearSeries.partialSum (fun i ↦ (i ! : ℝ)⁻¹ • p a i) (r + 1)
    (z - a) with hPa
  set Pb := fun z ↦ FormalMultilinearSeries.partialSum (fun i ↦ (i ! : ℝ)⁻¹ • p b i) (r + 1)
    (z - b) with hPb
  have hPas : ContDiff ℝ ∞ Pa :=
    (FormalMultilinearSeries.contDiff_partialSum _ _).comp (contDiff_id.sub contDiff_const)
  have hPbs : ContDiff ℝ ∞ Pb :=
    (FormalMultilinearSeries.contDiff_partialSum _ _).comp (contDiff_id.sub contDiff_const)
  set Q := fun z ↦ Pb z - Pa z with hQ
  have hQs : ContDiff ℝ ∞ Q := hPbs.sub hPas
  have hDQ : ∀ j z, iteratedFDeriv ℝ j Q z =
      iteratedFDeriv ℝ j Pb z - iteratedFDeriv ℝ j Pa z := fun j z ↦
    fun_iteratedFDeriv_sub_apply ((hPbs.of_le (mod_cast le_top)).contDiffAt)
      ((hPas.of_le (mod_cast le_top)).contDiffAt)
  have hPtop : ∀ c, (∀ σ : Equiv.Perm (Fin r), (p c r).domDomCongr σ = p c r) → ∀ z,
      iteratedFDeriv ℝ r (fun z ↦ FormalMultilinearSeries.partialSum
        (fun i ↦ (i ! : ℝ)⁻¹ • p c i) (r + 1) (z - c)) z = p c r := fun c hc z ↦ by
    rw [iteratedFDeriv_comp_sub]
    exact FormalMultilinearSeries.iteratedFDeriv_partialSum_factorial_succ _ r hc _
  have hT := (((hQs.ftaylorSeries).of_le (m := r) (mod_cast le_top)).hasFTaylorSeriesUpToOn
    univ).norm_sub_iteratedFDeriv_partialSum_le convex_univ (mem_univ b) (mem_univ y)
    (fun j _ σ ↦ hQs.contDiffAt.domDomCongr_iteratedFDeriv_of_le
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast le_top) σ) (C := 0)
    (fun z _ ↦ by
      simp only [ftaylorSeries, hDQ, hPb, hPa, hPtop b (hpb r le_rfl), hPtop a (hpa r le_rfl),
        sub_self, norm_zero, le_refl]) hk
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hT
  have hT' : iteratedFDeriv ℝ k Q y = iteratedFDeriv ℝ k (FormalMultilinearSeries.partialSum
      (fun j ↦ (j ! : ℝ)⁻¹ • ftaylorSeries ℝ Q b j) (r + 1)) (y - b) := hT
  rw [← hDQ, hT']
  refine (FormalMultilinearSeries.norm_iteratedFDeriv_partialSum_le _ _ _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rcases lt_or_ge j k with hjk | hjk
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 hjk]
    simp
  · have hpow : t ^ (r - j) * t ^ (j - k) = t ^ (r - k) := by
      rw [← pow_add, Nat.sub_add_sub_cancel hjr hjk]
    have hQb : ftaylorSeries ℝ Q b j = p b j - iteratedFDeriv ℝ j Pa b := by
      simp only [ftaylorSeries, hDQ, hPb, iteratedFDeriv_comp_sub, sub_self]
      rw [FormalMultilinearSeries.iteratedFDeriv_partialSum_factorial_zero _ (Nat.lt_succ_of_le hjr)
        (hpb j hjr)]
    rw [norm_smul, hQb, Real.norm_of_nonneg (by positivity)]
    calc (j.descFactorial k : ℝ) * ((j ! : ℝ)⁻¹ * ‖p b j - iteratedFDeriv ℝ j Pa b‖) *
          ‖y - b‖ ^ (j - k)
        ≤ j.descFactorial k * ((j ! : ℝ)⁻¹ * (ε * t ^ (r - j))) * t ^ (j - k) := by
          have h1 : ‖p b j - iteratedFDeriv ℝ j Pa b‖ ≤ ε * t ^ (r - j) := (hR j hjr).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hba _) hε)
          have h2 : ‖y - b‖ ^ (j - k) ≤ t ^ (j - k) := pow_le_pow_left₀ (norm_nonneg _) hyb _
          gcongr
      _ = j.descFactorial k * (j ! : ℝ)⁻¹ * ε * (t ^ (r - j) * t ^ (j - k)) := by ring
      _ = j.descFactorial k * (j ! : ℝ)⁻¹ * ε * t ^ (r - k) := by rw [hpow]

/-- **Whitney's extension theorem** on `ι → ℝ` with the sup norm: a Whitney jet of finite order
`r` on a closed set `K` is the restriction to `K` of the derivatives of a `C^r` map, smooth off `K`.
The extension is `∑ χ i • T_{a i}` off `K`, for the Whitney partition of unity
`exists_whitney_partitionOfUnity` and the Taylor polynomials `T_{a i}` of the jet at points
`a i ∈ K` near the supports. -/
lemma HasWhitneyJetOn.exists_contDiff_pi {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {r : ℕ}
    {p : (ι → ℝ) → FormalMultilinearSeries ℝ (ι → ℝ) F} (h : HasWhitneyJetOn r p K)
    (hK : IsClosed K) :
    ∃ G : (ι → ℝ) → F, ContDiff ℝ r G ∧ ContDiffOn ℝ ∞ G Kᶜ ∧
      ∀ x ∈ K, ∀ k ≤ r, iteratedFDeriv ℝ k G x = p x k := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, contDiff_const, contDiffOn_const, fun x hx ↦ absurd hx (notMem_empty x)⟩
  obtain ⟨J, χ, a, ρ, N, hχs, -, ha, -, hχsupp', hχloc, hχover, hχsum, hχderiv⟩ :=
    exists_whitney_partitionOfUnity hK hne
  have hχsupp : ∀ i, ∀ x ∈ tsupport (χ i), x ∉ K ∧ dist x (a i) ≤ 5 * Metric.infDist x K :=
    fun i x hx ↦ ⟨(hχsupp' i x hx).1, (hχsupp' i x hx).2.1⟩
  choose Cχ hCχ using hχderiv
  have hpos : ∀ x, x ∉ K → 0 < Metric.infDist x K := fun x hx ↦
    (hK.notMem_iff_infDist_pos hne).1 hx
  have hsymm : ∀ x ∈ K, ∀ j ≤ r, ∀ σ : Equiv.Perm (Fin j), (p x j).domDomCongr σ = p x j :=
    fun x hx j hj ↦ h.domDomCongr j (by exact_mod_cast hj) x hx
  -- The Taylor polynomials of the jet.
  set P : (ι → ℝ) → (ι → ℝ) → F := fun b z ↦ FormalMultilinearSeries.partialSum
    (fun i ↦ (i ! : ℝ)⁻¹ • p b i) (r + 1) (z - b) with hP
  have hPs : ∀ b, ContDiff ℝ ∞ (P b) := fun b ↦
    (FormalMultilinearSeries.contDiff_partialSum _ _).comp (contDiff_id.sub contDiff_const)
  have hDP : ∀ b k y, iteratedFDeriv ℝ k (P b) y = iteratedFDeriv ℝ k
      (FormalMultilinearSeries.partialSum (fun i ↦ (i ! : ℝ)⁻¹ • p b i) (r + 1)) (y - b) :=
    fun b k y ↦ iteratedFDeriv_comp_sub k b y
  have hPself : ∀ b ∈ K, ∀ k ≤ r, iteratedFDeriv ℝ k (P b) b = p b k := fun b hb k hk ↦ by
    rw [hDP, sub_self]
    exact FormalMultilinearSeries.iteratedFDeriv_partialSum_factorial_zero _ (Nat.lt_succ_of_le hk)
      (hsymm b hb k hk)
  -- Whitney's condition in `ε`-`δ` form on a compact subset.
  have hWeps : ∀ L ⊆ K, IsCompact L → ∀ ε > 0, ∃ δ > 0, ∀ x ∈ L, ∀ y ∈ L, dist x y < δ →
      ∀ j ≤ r, ‖p y j - iteratedFDeriv ℝ j (P x) y‖ ≤ ε * ‖y - x‖ ^ (r - j) := by
    intro L hLK hL ε hε
    have hev := (Filter.eventually_all_finset (Finset.range (r + 1))).2 fun j hj ↦
      (h.isLittleO r le_rfl j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) L hLK hL).def hε
    obtain ⟨δ, hδ, hδ'⟩ :=
      (Metric.uniformity_basis_dist.inf_principal (L ×ˢ L)).eventually_iff.1 hev
    refine ⟨δ, hδ, fun x hx y hy hxy j hj ↦ ?_⟩
    have h1 := @hδ' (x, y) ⟨hxy, hx, hy⟩ j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    rw [hDP]
    simpa only [norm_pow, norm_norm] using h1
  -- The extension.
  set G : (ι → ℝ) → F := fun x ↦ if x ∈ K then (p x 0).curry0 else ∑ᶠ i, χ i x • P (a i) x
    with hG
  have hGloc : ∀ x, x ∉ K → ∃ s : Finset J, ∀ᶠ y in 𝓝 x, y ∉ K ∧ ∀ i, i ∉ s → χ i y = 0 := by
    intro x hx
    obtain ⟨V, hV, s, hs⟩ := hχloc x hx
    refine ⟨s, ?_⟩
    filter_upwards [hK.isOpen_compl.mem_nhds hx, hV] with y hy1 hy2
    exact ⟨hy1, hs y hy2⟩
  have hGsum : ∀ y, y ∉ K → ∀ s : Finset J, (∀ i, i ∉ s → χ i y = 0) →
      G y = ∑ i ∈ s, χ i y • P (a i) y ∧ ∑ i ∈ s, χ i y = 1 := by
    intro y hy s hs
    constructor
    · simp only [hG, ite_eq_right hy]
      exact finsum_eq_sum_of_support_subset _ fun i hi ↦ by
        by_contra h'
        exact hi (by simp [hs i h'])
    · rw [← hχsum y hy]
      exact (finsum_eq_sum_of_support_subset _ fun i hi ↦ by
        by_contra h'
        exact hi (hs i h')).symm
  have hGsmooth : ∀ x, x ∉ K → ContDiffAt ℝ ∞ G x := by
    intro x hx
    obtain ⟨s, hs⟩ := hGloc x hx
    exact (ContDiff.sum fun i _ ↦ (hχs i).smul (hPs (a i))).contDiffAt.congr_of_eventuallyEq
      (hs.mono fun y hy ↦ (hGsum y hy.1 s hy.2).1)
  -- The main estimate off `K`, against the Taylor polynomial at a nearest point.
  set Cw : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (r + 1), (j.descFactorial k : ℝ) * (j ! : ℝ)⁻¹
    with hCw
  have hCw0 : ∀ k, 0 ≤ Cw k := fun k ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  have hC2 : ∀ k ≤ r, ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ x, x ∉ K → ∀ a₀ ∈ K,
      dist x a₀ = Metric.infDist x K →
      (∀ i : J, x ∈ tsupport (χ i) → ∀ j ≤ r,
        ‖p (a i) j - iteratedFDeriv ℝ j (P a₀) (a i)‖ ≤ ε * ‖a i - a₀‖ ^ (r - j)) →
      ‖iteratedFDeriv ℝ k G x - iteratedFDeriv ℝ k (P a₀) x‖ ≤
        M * ε * Metric.infDist x K ^ (r - k) := by
    intro k hk
    set c : ℕ → ℝ := fun l ↦ k.choose l * |Cχ l| * Cw (k - l) * 6 ^ (r - (k - l)) with hc
    have hc0 : ∀ l, 0 ≤ c l := fun l ↦ by have := hCw0 (k - l); positivity
    refine ⟨N * ∑ l ∈ Finset.range (k + 1), c l,
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun l _ ↦ hc0 l),
      fun ε hε x hx a₀ ha₀ hxa₀ hR ↦ ?_⟩
    have hdx := hpos x hx
    obtain ⟨s, hs⟩ := hGloc x hx
    obtain ⟨s', hs', hmem⟩ := hχover x
    have heq : (fun y ↦ G y - P a₀ y) =ᶠ[𝓝 x]
        fun y ↦ ∑ i ∈ s, χ i y • (P (a i) y - P a₀ y) := by
      filter_upwards [hs] with y hy
      obtain ⟨h1, h2⟩ := hGsum y hy.1 s hy.2
      rw [h1]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h2, one_smul]
    have hterm : ∀ i : J, ContDiff ℝ ∞ fun y ↦ χ i y • (P (a i) y - P a₀ y) := fun i ↦
      (hχs i).smul ((hPs (a i)).sub (hPs a₀))
    rw [← fun_iteratedFDeriv_sub_apply ((hGsmooth x hx).of_le (mod_cast le_top))
      (((hPs a₀).of_le (mod_cast le_top)).contDiffAt), (heq.iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply fun i _ ↦ ((hterm i).of_le (mod_cast le_top)).contDiffAt]
    calc ‖∑ i ∈ s, iteratedFDeriv ℝ k (fun y ↦ χ i y • (P (a i) y - P a₀ y)) x‖
        ≤ ∑ i ∈ s, ‖iteratedFDeriv ℝ k (fun y ↦ χ i y • (P (a i) y - P a₀ y)) x‖ :=
          norm_sum_le _ _
      _ = ∑ i ∈ s with x ∈ tsupport (χ i),
            ‖iteratedFDeriv ℝ k (fun y ↦ χ i y • (P (a i) y - P a₀ y)) x‖ := by
          refine (Finset.sum_filter_of_ne fun i _ hne ↦ ?_).symm
          by_contra hxi
          exact hne (by rw [Function.notMem_support.1 fun h' ↦ hxi
            ((tsupport_smul_subset_left _ _) (support_iteratedFDeriv_subset k h')), norm_zero])
      _ ≤ (s.filter fun i ↦ x ∈ tsupport (χ i)).card •
            ((∑ l ∈ Finset.range (k + 1), c l) * ε * Metric.infDist x K ^ (r - k)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ ?_
          have hxi := (Finset.mem_filter.1 hi).2
          obtain ⟨-, hxa⟩ := hχsupp i x hxi
          refine (norm_iteratedFDeriv_smul_le (hχs i) ((hPs (a i)).sub (hPs a₀)) x (n := k)
            (mod_cast le_top)).trans ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hlk : l ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
          have hle' : ∀ j : ℕ, (j : ℕ∞ω) ≤ ∞ := fun j ↦ by exact_mod_cast le_top
          have hle := hle' (k - l)
          rw [fun_iteratedFDeriv_sub_apply (((hPs (a i)).of_le hle).contDiffAt)
            (((hPs a₀).of_le hle).contDiffAt)]
          have hai : dist (a i) a₀ ≤ 6 * Metric.infDist x K := by
            have := dist_triangle (a i) x a₀
            rw [dist_comm (a i) x] at this
            linarith
          have hW : ‖iteratedFDeriv ℝ (k - l) (P (a i)) x - iteratedFDeriv ℝ (k - l) (P a₀) x‖ ≤
              Cw (k - l) * ε * (6 * Metric.infDist x K) ^ (r - (k - l)) :=
            norm_iteratedFDeriv_taylor_sub_le (p := p) (k := k - l) (by omega)
            (hsymm a₀ ha₀) (hsymm (a i) (ha i)) hε (t := 6 * Metric.infDist x K)
            (by positivity) (hR i hxi) (by rw [← dist_eq_norm]; exact hai)
            (by rw [← dist_eq_norm]; linarith)
          have hχl : ‖iteratedFDeriv ℝ l (χ i) x‖ ≤ |Cχ l| * (Metric.infDist x K)⁻¹ ^ l :=
            (hCχ l i x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
          have hexp : r - (k - l) = (r - k) + l := by omega
          have hd' : Metric.infDist x K ^ (r - (k - l)) * (Metric.infDist x K)⁻¹ ^ l =
              Metric.infDist x K ^ (r - k) := by
            rw [hexp, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hdx.ne', one_pow, mul_one]
          have hCl := hCw0 (k - l)
          calc (k.choose l : ℝ) * ‖iteratedFDeriv ℝ l (χ i) x‖ *
                ‖iteratedFDeriv ℝ (k - l) (P (a i)) x - iteratedFDeriv ℝ (k - l) (P a₀) x‖
              ≤ k.choose l * (|Cχ l| * (Metric.infDist x K)⁻¹ ^ l) *
                  (Cw (k - l) * ε * (6 * Metric.infDist x K) ^ (r - (k - l))) := by
                gcongr
            _ = c l * ε * (Metric.infDist x K ^ (r - (k - l)) * (Metric.infDist x K)⁻¹ ^ l) := by
                rw [hc]
                ring
            _ = c l * ε * Metric.infDist x K ^ (r - k) := by rw [hd']
      _ ≤ (N * ∑ l ∈ Finset.range (k + 1), c l) * ε * Metric.infDist x K ^ (r - k) := by
          have hA : 0 ≤ (∑ l ∈ Finset.range (k + 1), c l) * ε * Metric.infDist x K ^ (r - k) :=
            mul_nonneg (mul_nonneg (Finset.sum_nonneg fun l _ ↦ hc0 l) hε)
              (pow_nonneg Metric.infDist_nonneg _)
          have hcard : (((s.filter fun i ↦ x ∈ tsupport (χ i)).card : ℕ) : ℝ) ≤ N := by
            exact_mod_cast (Finset.card_le_card fun i hi ↦
              hmem i (Finset.mem_filter.1 hi).2).trans hs'
          rw [nsmul_eq_mul]
          calc _ ≤ (N : ℝ) * ((∑ l ∈ Finset.range (k + 1), c l) * ε *
                Metric.infDist x K ^ (r - k)) := mul_le_mul_of_nonneg_right hcard hA
            _ = _ := by ring
  -- The key estimate at a point of `K`.
  have hKEY : ∀ b ∈ K, ∀ k ≤ r, (fun y ↦ (if y ∈ K then p y k else iteratedFDeriv ℝ k G y) -
      iteratedFDeriv ℝ k (P b) y) =o[𝓝 b] fun y ↦ ‖y - b‖ ^ (r - k) := by
    intro b hb k hk
    obtain ⟨M, hM0, hM⟩ := hC2 k hk
    rw [isLittleO_iff]
    intro c hc
    set B : ℝ := 1 + M + Cw k * 2 ^ (r - k) with hB
    have hB1 : 1 ≤ B := by
      have := mul_nonneg (hCw0 k) (pow_nonneg (zero_le_two (α := ℝ)) (r - k))
      linarith
    set ε := c / B with hε
    have hε0 : 0 < ε := div_pos hc (by linarith)
    have hεc : ε ≤ c := div_le_self hc.le hB1
    have hBε : B * ε = c := by rw [hε]; field_simp
    obtain ⟨δ, hδ, hδ'⟩ := hWeps (K ∩ Metric.closedBall b 1) inter_subset_left
      ((isCompact_closedBall b 1).inter_left hK) ε hε0
    filter_upwards [Metric.ball_mem_nhds b (lt_min (by norm_num : (0 : ℝ) < 1 / 7)
      (div_pos hδ (by norm_num : (0 : ℝ) < 7)))] with y hy
    have hyb : dist y b < min (1 / 7) (δ / 7) := hy
    have hy1 : dist y b < 1 / 7 := hyb.trans_le (min_le_left _ _)
    have hy2 : dist y b < δ / 7 := hyb.trans_le (min_le_right _ _)
    have hbL : b ∈ K ∩ Metric.closedBall b 1 := ⟨hb, Metric.mem_closedBall_self zero_le_one⟩
    rw [Real.norm_of_nonneg (by positivity), ← dist_eq_norm y b]
    by_cases hyK : y ∈ K
    · rw [ite_eq_left hyK]
      have h1 := hδ' b hbL y ⟨hyK, by rw [Metric.mem_closedBall]; linarith⟩
        (by rw [dist_comm]; linarith) k hk
      rw [← dist_eq_norm y b] at h1
      calc _ ≤ ε * dist y b ^ (r - k) := h1
        _ ≤ c * dist y b ^ (r - k) := by gcongr
    · rw [ite_eq_right hyK]
      obtain ⟨a₀, ha₀, hya₀⟩ := hK.exists_infDist_eq_dist hne y
      have hdy := hpos y hyK
      have hdyb : Metric.infDist y K ≤ dist y b := Metric.infDist_le_dist_of_mem hb
      have ha₀b : dist a₀ b ≤ 2 * dist y b := by
        have := dist_triangle a₀ y b
        rw [dist_comm a₀ y, ← hya₀] at this
        linarith
      have ha₀L : a₀ ∈ K ∩ Metric.closedBall b 1 := ⟨ha₀, by
        rw [Metric.mem_closedBall]
        linarith⟩
      have hRi : ∀ i : J, y ∈ tsupport (χ i) → ∀ j ≤ r,
          ‖p (a i) j - iteratedFDeriv ℝ j (P a₀) (a i)‖ ≤ ε * ‖a i - a₀‖ ^ (r - j) := by
        intro i hi j hj
        obtain ⟨-, hya⟩ := hχsupp i y hi
        have haib : dist (a i) b ≤ 6 * dist y b := by
          have := dist_triangle (a i) y b
          rw [dist_comm (a i) y] at this
          linarith
        have ha₀ai : dist a₀ (a i) ≤ 6 * dist y b := by
          have := dist_triangle a₀ y (a i)
          rw [dist_comm a₀ y, ← hya₀] at this
          linarith
        exact hδ' a₀ ha₀L (a i) ⟨ha i, by rw [Metric.mem_closedBall]; linarith⟩
          (by linarith) j hj
      have h1 := hM ε hε0.le y hyK a₀ ha₀ hya₀.symm hRi
      have h2 := norm_iteratedFDeriv_taylor_sub_le (p := p) hk (hsymm b hb) (hsymm a₀ ha₀)
        hε0.le (t := 2 * dist y b) (by positivity)
        (hδ' b hbL a₀ ha₀L (by rw [dist_comm]; linarith))
        (by rw [← dist_eq_norm]; exact ha₀b)
        (by rw [← dist_eq_norm, ← hya₀]; linarith [dist_nonneg (x := y) (y := b)])
      have h3 : Metric.infDist y K ^ (r - k) ≤ dist y b ^ (r - k) :=
        pow_le_pow_left₀ Metric.infDist_nonneg hdyb _
      calc ‖iteratedFDeriv ℝ k G y - iteratedFDeriv ℝ k (P b) y‖
          ≤ ‖iteratedFDeriv ℝ k G y - iteratedFDeriv ℝ k (P a₀) y‖ +
              ‖iteratedFDeriv ℝ k (P a₀) y - iteratedFDeriv ℝ k (P b) y‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ M * ε * Metric.infDist y K ^ (r - k) + Cw k * ε * (2 * dist y b) ^ (r - k) :=
            add_le_add h1 h2
        _ ≤ M * ε * dist y b ^ (r - k) + Cw k * ε * (2 * dist y b) ^ (r - k) := by gcongr
        _ = (M + Cw k * 2 ^ (r - k)) * ε * dist y b ^ (r - k) := by rw [mul_pow]; ring
        _ ≤ B * ε * dist y b ^ (r - k) := by gcongr; linarith
        _ = c * dist y b ^ (r - k) := by rw [hBε]
  -- The Taylor series of the extension.
  set P' : (ι → ℝ) → FormalMultilinearSeries ℝ (ι → ℝ) F :=
    fun y k ↦ if y ∈ K then p y k else iteratedFDeriv ℝ k G y with hP'
  have hTaylor : HasFTaylorSeriesUpToOn r G P' univ := by
    refine ⟨fun x _ ↦ ?_, fun m hm x _ ↦ ?_, fun m hm ↦ ?_⟩
    · by_cases hx : x ∈ K
      · simp only [hP', hG, ite_eq_left hx]
      · simp only [hP', ite_eq_right hx]
        rw [ContinuousMultilinearMap.curry0_apply, iteratedFDeriv_zero_apply]
    · have hm' : m < r := by exact_mod_cast hm
      have hfd : HasFDerivAt (fun y ↦ P' y m) (P' x (m + 1)).curryLeft x := by
        by_cases hx : x ∈ K
        · have hE := hKEY x hx m hm'.le
          have hD : HasFDerivAt (iteratedFDeriv ℝ m (P x))
              (iteratedFDeriv ℝ (m + 1) (P x) x).curryLeft x :=
            (hPs x).contDiffAt.hasFDerivAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top m)
          have h0 : (if x ∈ K then p x m else iteratedFDeriv ℝ m G x) -
              iteratedFDeriv ℝ m (P x) x = 0 := by
            rw [ite_eq_left hx, hPself x hx m hm'.le, sub_self]
          have hB : (fun y ↦ ‖y - x‖ ^ (r - m)) =O[𝓝 x] fun y ↦ y - x := by
            refine IsBigO.of_bound 1 ?_
            filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
            rw [Metric.mem_ball, dist_eq_norm] at hy
            rw [norm_pow, norm_norm, one_mul]
            exact pow_le_of_le_one (norm_nonneg _) hy.le (by omega)
          have hE' : HasFDerivAt (fun y ↦ (if y ∈ K then p y m else iteratedFDeriv ℝ m G y) -
              iteratedFDeriv ℝ m (P x) y) (0 : (ι → ℝ) →L[ℝ] ((ι → ℝ) [×m]→L[ℝ] F)) x :=
            HasFDerivAt.of_isLittleO ((hE.trans_isBigO hB).congr_left fun y ↦ by
              simp only [h0, sub_zero, zero_apply])
          have hsum := hD.add hE'
          rw [add_zero] at hsum
          have hfun : (fun y ↦ P' y m) = fun y ↦ iteratedFDeriv ℝ m (P x) y +
              ((if y ∈ K then p y m else iteratedFDeriv ℝ m G y) -
                iteratedFDeriv ℝ m (P x) y) := funext fun y ↦ by
            simp only [hP']
            abel
          have hder : (P' x (m + 1)).curryLeft =
              (iteratedFDeriv ℝ (m + 1) (P x) x).curryLeft := by
            simp only [hP', ite_eq_left hx, hPself x hx (m + 1) hm']
          rw [hfun, hder]
          exact hsum
        · have hev : (fun y ↦ P' y m) =ᶠ[𝓝 x] iteratedFDeriv ℝ m G := by
            filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
            simp only [hP', ite_eq_right hy]
          have hder : (P' x (m + 1)).curryLeft = (iteratedFDeriv ℝ (m + 1) G x).curryLeft := by
            simp only [hP', ite_eq_right hx]
          rw [hder]
          exact ((hGsmooth x hx).hasFDerivAt_iteratedFDeriv
            (by exact_mod_cast ENat.natCast_lt_top m)).congr_of_eventuallyEq hev
      exact hfd.hasFDerivWithinAt
    · have hm' : m ≤ r := by exact_mod_cast hm
      refine continuousOn_univ.2 (continuous_iff_continuousAt.2 fun x ↦ ?_)
      by_cases hx : x ∈ K
      · have hE := hKEY x hx m hm'
        have hB : (fun y ↦ ‖y - x‖ ^ (r - m)) =O[𝓝 x] fun _ ↦ (1 : ℝ) := by
          refine IsBigO.of_bound 1 ?_
          filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
          rw [Metric.mem_ball, dist_eq_norm] at hy
          rw [norm_pow, norm_norm, norm_one, one_mul]
          exact pow_le_one₀ (norm_nonneg _) hy.le
        have hT0 := (isLittleO_one_iff ℝ).1 (hE.trans_isBigO hB)
        have hc := (((hPs x).continuous_iteratedFDeriv (m := m)
          (mod_cast le_top)).continuousAt (x := x)).tendsto.add hT0
        rw [hPself x hx m hm', add_zero] at hc
        have hval : P' x m = p x m := by simp only [hP', ite_eq_left hx]
        have h2 : Tendsto (fun y ↦ P' y m) (𝓝 x) (𝓝 (P' x m)) := by
          rw [hval]
          exact hc.congr fun y ↦ by
            simp only [hP']
            abel
        exact h2
      · have hev : iteratedFDeriv ℝ m G =ᶠ[𝓝 x] fun y ↦ P' y m := by
          filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
          simp only [hP', ite_eq_right hy]
        exact ((hGsmooth x hx).continuousAt_iteratedFDeriv (mod_cast le_top)).congr hev
  refine ⟨G, contDiffOn_univ.1 hTaylor.contDiffOn, fun x hx ↦ (hGsmooth x hx).contDiffWithinAt,
    fun x hx k hk ↦ ?_⟩
  rw [← (hasFTaylorSeriesUpToOn_univ_iff.1 hTaylor).eq_iteratedFDeriv (by exact_mod_cast hk) x]
  simp only [hP', ite_eq_left hx]

end Extension

section ExtensionTop

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The constants of the Taylor estimates do not grow with the order:
`∑ j < n, j.descFactorial l / j ! ≤ 3`. -/
lemma sum_descFactorial_mul_inv_factorial_le_three (n l : ℕ) :
    ∑ j ∈ Finset.range n, (j.descFactorial l : ℝ) * (j ! : ℝ)⁻¹ ≤ 3 := by
  rcases le_or_gt n l with hnl | hln
  · refine (Finset.sum_eq_zero fun j hj ↦ ?_).le.trans (by norm_num)
    rw [Nat.descFactorial_eq_zero_iff_lt.2 ((Finset.mem_range.1 hj).trans_le hnl), Nat.cast_zero,
      zero_mul]
  · rw [← Finset.sum_range_add_sum_Ico _ hln.le, Finset.sum_eq_zero fun j hj ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hj), Nat.cast_zero, zero_mul],
      zero_add, Finset.sum_Ico_eq_sum_range]
    have h (i : ℕ) : ((l + i).descFactorial l : ℝ) * ((l + i) ! : ℝ)⁻¹ = 1 ^ i / i ! := by
      have hf := Nat.factorial_mul_descFactorial (n := l + i) (k := l) (Nat.le_add_right l i)
      rw [Nat.add_sub_cancel_left] at hf
      have hd : ((l + i).descFactorial l : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.2 (by omega))
      rw [one_pow, ← hf, Nat.cast_mul]
      field_simp
    simp_rw [h]
    exact (Real.sum_le_exp_of_nonneg zero_le_one _).trans Real.exp_one_lt_three.le

/-- Two Taylor polynomials of one jet, of orders `M ≤ m`, differ by the terms of order above `M`:
if `‖q j‖ * d ≤ 1` for `M < j ≤ m`, `‖h‖ ≤ d ≤ 1` and `l ≤ M`, their `l`-th derivatives at `h`
differ by at most `3 * d ^ (M - l)`. -/
lemma norm_iteratedFDeriv_partialSum_sub_partialSum_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q : FormalMultilinearSeries ℝ E F) {M m l : ℕ} (hMm : M ≤ m) (hl : l ≤ M)
    {h : E} {d : ℝ} (hhd : ‖h‖ ≤ d) (hd1 : d ≤ 1) (hq : ∀ j, M < j → j ≤ m → ‖q j‖ * d ≤ 1) :
    ‖iteratedFDeriv ℝ l (FormalMultilinearSeries.partialSum (fun j ↦ (j ! : ℝ)⁻¹ • q j) (m + 1))
        h - iteratedFDeriv ℝ l
          (FormalMultilinearSeries.partialSum (fun j ↦ (j ! : ℝ)⁻¹ • q j) (M + 1)) h‖ ≤
      3 * d ^ (M - l) := by
  classical
  have hd0 : 0 ≤ d := (norm_nonneg h).trans hhd
  set q' : FormalMultilinearSeries ℝ E F := fun j ↦ if M < j then (j ! : ℝ)⁻¹ • q j else 0
    with hq'
  have hsplit : FormalMultilinearSeries.partialSum (fun j ↦ (j ! : ℝ)⁻¹ • q j) (m + 1) =
      FormalMultilinearSeries.partialSum (fun j ↦ (j ! : ℝ)⁻¹ • q j) (M + 1) +
        q'.partialSum (m + 1) := by
    funext v
    simp only [FormalMultilinearSeries.partialSum, Pi.add_apply]
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : M + 1 ≤ m + 1),
      ← Finset.sum_range_add_sum_Ico (fun j ↦ q' j fun _ ↦ v) (by omega : M + 1 ≤ m + 1)]
    have h1 : ∑ j ∈ Finset.range (M + 1), q' j (fun _ ↦ v) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [hq', not_lt.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
    have h2 : ∑ j ∈ Finset.Ico (M + 1) (m + 1), q' j (fun _ ↦ v) =
        ∑ j ∈ Finset.Ico (M + 1) (m + 1), ((j ! : ℝ)⁻¹ • q j) fun _ ↦ v :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [hq', (Nat.lt_of_succ_le (Finset.mem_Ico.1 hj).1)]
    rw [h1, h2, zero_add]
  rw [hsplit, iteratedFDeriv_add_apply
    (f := FormalMultilinearSeries.partialSum (fun j ↦ (j ! : ℝ)⁻¹ • q j) (M + 1))
    (g := q'.partialSum (m + 1))
    (FormalMultilinearSeries.contDiff_partialSum _ _ (n := l)).contDiffAt
    (FormalMultilinearSeries.contDiff_partialSum _ _ (n := l)).contDiffAt, add_sub_cancel_left]
  refine (FormalMultilinearSeries.norm_iteratedFDeriv_partialSum_le _ _ _ _).trans ?_
  calc ∑ j ∈ Finset.range (m + 1), (j.descFactorial l : ℝ) * ‖q' j‖ * ‖h‖ ^ (j - l)
      ≤ ∑ j ∈ Finset.range (m + 1), (j.descFactorial l : ℝ) * (j ! : ℝ)⁻¹ * d ^ (M - l) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        by_cases hMj : M < j
        · have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have hqj : ‖q' j‖ = (j ! : ℝ)⁻¹ * ‖q j‖ := by simp [hq', hMj, norm_smul]
          rw [hqj]
          have hpow : ‖h‖ ^ (j - l) ≤ d ^ (j - l) := pow_le_pow_left₀ (norm_nonneg _) hhd _
          have hsplitpow : d ^ (j - l) = d ^ (M - l) * d ^ (j - l - (M - l) - 1) * d := by
            rw [← pow_add, ← pow_succ]
            congr 1
            omega
          have hrest : d ^ (j - l - (M - l) - 1) ≤ 1 := pow_le_one₀ hd0 hd1
          calc (j.descFactorial l : ℝ) * ((j ! : ℝ)⁻¹ * ‖q j‖) * ‖h‖ ^ (j - l)
              ≤ (j.descFactorial l : ℝ) * ((j ! : ℝ)⁻¹ * ‖q j‖) * d ^ (j - l) := by gcongr
            _ = (j.descFactorial l : ℝ) * (j ! : ℝ)⁻¹ * d ^ (M - l) *
                  (d ^ (j - l - (M - l) - 1) * (‖q j‖ * d)) := by rw [hsplitpow]; ring
            _ ≤ (j.descFactorial l : ℝ) * (j ! : ℝ)⁻¹ * d ^ (M - l) * (1 * 1) := by
                gcongr
                exact hq j hMj hjm
            _ = _ := by ring
        · simp only [hq', hMj, ↓reduceIte, norm_zero, mul_zero, zero_mul]
          positivity
    _ = (∑ j ∈ Finset.range (m + 1), (j.descFactorial l : ℝ) * (j ! : ℝ)⁻¹) * d ^ (M - l) := by
        rw [Finset.sum_mul]
    _ ≤ 3 * d ^ (M - l) := by
        gcongr
        exact sum_descFactorial_mul_inv_factorial_le_three _ _

end ExtensionTop

section ExtensionTopMain

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Assembling a Taylor series from a jet on a closed set `K` and a map smooth off `K`: if near
each `b ∈ K` the `k`-th term differs by `o(‖y - b‖)` from the `k`-th derivative of a smooth map
`Q b k` with the jet at `b` up to order `k + 1`, the jet on `K` and the derivatives off `K` form a
Taylor series of every order on the whole space. -/
lemma hasFTaylorSeriesUpToOn_top_of_isLittleO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} [DecidablePred (· ∈ K)] (hK : IsClosed K) {G : E → F}
    {p : E → FormalMultilinearSeries ℝ E F} (hG : ∀ x, x ∉ K → ContDiffAt ℝ ∞ G x)
    (hG0 : ∀ x ∈ K, (p x 0).curry0 = G x) (Q : E → ℕ → E → F)
    (hQ : ∀ b k, ContDiff ℝ ∞ (Q b k))
    (hQb : ∀ b ∈ K, ∀ k j : ℕ, j ≤ k + 1 → iteratedFDeriv ℝ j (Q b k) b = p b j)
    (hkey : ∀ b ∈ K, ∀ k : ℕ, (fun y ↦ (if y ∈ K then p y k else iteratedFDeriv ℝ k G y) -
      iteratedFDeriv ℝ k (Q b k) y) =o[𝓝 b] fun y ↦ y - b) :
    HasFTaylorSeriesUpToOn ∞ G
      (fun y k ↦ if y ∈ K then p y k else iteratedFDeriv ℝ k G y) univ := by
  have hle' : ∀ j : ℕ, (j : ℕ∞ω) ≤ ∞ := fun j ↦ by exact_mod_cast le_top
  set P' : E → FormalMultilinearSeries ℝ E F :=
    fun y k ↦ if y ∈ K then p y k else iteratedFDeriv ℝ k G y with hP'
  refine ⟨fun x _ ↦ ?_, fun m _ x _ ↦ ?_, fun m _ ↦ ?_⟩
  · by_cases hx : x ∈ K
    · simp only [hP', ite_eq_left hx]
      exact hG0 x hx
    · simp only [hP', ite_eq_right hx]
      rw [ContinuousMultilinearMap.curry0_apply, iteratedFDeriv_zero_apply]
  · have hfd : HasFDerivAt (fun y ↦ P' y m) (P' x (m + 1)).curryLeft x := by
      by_cases hx : x ∈ K
      · have hE := hkey x hx m
        have hD : HasFDerivAt (iteratedFDeriv ℝ m (Q x m))
            (iteratedFDeriv ℝ (m + 1) (Q x m) x).curryLeft x :=
          (hQ x m).contDiffAt.hasFDerivAt_iteratedFDeriv
            (by exact_mod_cast ENat.natCast_lt_top m)
        have h0 : (if x ∈ K then p x m else iteratedFDeriv ℝ m G x) -
            iteratedFDeriv ℝ m (Q x m) x = 0 := by
          rw [ite_eq_left hx, hQb x hx m m (by omega), sub_self]
        have hE' : HasFDerivAt (fun y ↦ (if y ∈ K then p y m else iteratedFDeriv ℝ m G y) -
            iteratedFDeriv ℝ m (Q x m) y) (0 : E →L[ℝ] (E [×m]→L[ℝ] F)) x :=
          HasFDerivAt.of_isLittleO (hE.congr_left fun y ↦ by
            simp only [h0, sub_zero, zero_apply])
        have hsum := hD.add hE'
        rw [add_zero] at hsum
        have hfun : (fun y ↦ P' y m) = fun y ↦ iteratedFDeriv ℝ m (Q x m) y +
            ((if y ∈ K then p y m else iteratedFDeriv ℝ m G y) -
              iteratedFDeriv ℝ m (Q x m) y) := funext fun y ↦ by
          simp only [hP']
          abel
        have hder : (P' x (m + 1)).curryLeft = (iteratedFDeriv ℝ (m + 1) (Q x m) x).curryLeft := by
          simp only [hP', ite_eq_left hx, hQb x hx m (m + 1) le_rfl]
        rw [hfun, hder]
        exact hsum
      · have hev : (fun y ↦ P' y m) =ᶠ[𝓝 x] iteratedFDeriv ℝ m G := by
          filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
          simp only [hP', ite_eq_right hy]
        have hder : (P' x (m + 1)).curryLeft = (iteratedFDeriv ℝ (m + 1) G x).curryLeft := by
          simp only [hP', ite_eq_right hx]
        rw [hder]
        exact ((hG x hx).hasFDerivAt_iteratedFDeriv
          (by exact_mod_cast ENat.natCast_lt_top m)).congr_of_eventuallyEq hev
    exact hfd.hasFDerivWithinAt
  · refine continuousOn_univ.2 (continuous_iff_continuousAt.2 fun x ↦ ?_)
    by_cases hx : x ∈ K
    · have hT0 := (hkey x hx m).trans_tendsto (tendsto_sub_nhds_zero_iff.2 tendsto_id)
      have hc := (((hQ x m).continuous_iteratedFDeriv (m := m)
        (hle' m)).continuousAt (x := x)).tendsto.add hT0
      rw [hQb x hx m m (by omega), add_zero] at hc
      have hval : P' x m = p x m := by simp only [hP', ite_eq_left hx]
      have h2 : Tendsto (fun y ↦ P' y m) (𝓝 x) (𝓝 (P' x m)) := by
        rw [hval]
        exact hc.congr fun y ↦ by
          simp only [hP']
          abel
      exact h2
    · have hev : iteratedFDeriv ℝ m G =ᶠ[𝓝 x] fun y ↦ P' y m := by
        filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
        simp only [hP', ite_eq_right hy]
      exact ((hG x hx).continuousAt_iteratedFDeriv (hle' m)).congr hev

/-- **Whitney's extension theorem for `C^∞`** on `ι → ℝ` with the sup norm: Whitney jets of every
finite order on a closed set are the jets of a smooth map. The Taylor polynomial attached to a cube
has an order growing as the cube shrinks, slowly enough for the jet to stay controlled on the
compact pieces of `K`. -/
lemma HasWhitneyJetOn.exists_contDiff_top_pi {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    {p : (ι → ℝ) → FormalMultilinearSeries ℝ (ι → ℝ) F} (h : HasWhitneyJetOn ⊤ p K)
    (hK : IsClosed K) :
    ∃ G : (ι → ℝ) → F, ContDiff ℝ ∞ G ∧ ∀ x ∈ K, ∀ k : ℕ, iteratedFDeriv ℝ k G x = p x k := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, contDiff_const, fun x hx ↦ absurd hx (notMem_empty x)⟩
  obtain ⟨J, χ, a, ρ, N, hχs, -, ha, hρ0, hχsupp, hχloc, hχover, hχsum, hχderiv⟩ :=
    exists_whitney_partitionOfUnity hK hne
  choose Cχ hCχ using hχderiv
  have hpos : ∀ x, x ∉ K → 0 < Metric.infDist x K := fun x hx ↦
    (hK.notMem_iff_infDist_pos hne).1 hx
  have hsymm : ∀ x ∈ K, ∀ j : ℕ, ∀ σ : Equiv.Perm (Fin j), (p x j).domDomCongr σ = p x j :=
    fun x hx j ↦ h.domDomCongr j le_top x hx
  have hle' : ∀ j : ℕ, (j : ℕ∞ω) ≤ ∞ := fun j ↦ by exact_mod_cast le_top
  -- The Taylor polynomials of the jet, of every order.
  set P : ℕ → (ι → ℝ) → (ι → ℝ) → F := fun m b z ↦ FormalMultilinearSeries.partialSum
    (fun i ↦ (i ! : ℝ)⁻¹ • p b i) (m + 1) (z - b) with hP
  have hPs : ∀ m b, ContDiff ℝ ∞ (P m b) := fun m b ↦
    (FormalMultilinearSeries.contDiff_partialSum _ _).comp (contDiff_id.sub contDiff_const)
  have hDP : ∀ m b k y, iteratedFDeriv ℝ k (P m b) y = iteratedFDeriv ℝ k
      (FormalMultilinearSeries.partialSum (fun i ↦ (i ! : ℝ)⁻¹ • p b i) (m + 1)) (y - b) :=
    fun m b k y ↦ iteratedFDeriv_comp_sub k b y
  have hPself : ∀ m, ∀ b ∈ K, ∀ k ≤ m, iteratedFDeriv ℝ k (P m b) b = p b k := fun m b hb k hk ↦ by
    rw [hDP, sub_self]
    exact FormalMultilinearSeries.iteratedFDeriv_partialSum_factorial_zero _ (Nat.lt_succ_of_le hk)
      (hsymm b hb k)
  -- Whitney's condition in `ε`-`δ` form at every order.
  have hWeps : ∀ m : ℕ, ∀ L ⊆ K, IsCompact L → ∀ ε > 0, ∃ δ > 0, ∀ x ∈ L, ∀ y ∈ L,
      dist x y < δ → ∀ j ≤ m, ‖p y j - iteratedFDeriv ℝ j (P m x) y‖ ≤ ε * ‖y - x‖ ^ (m - j) := by
    intro m L hLK hL ε hε
    have hev := (Filter.eventually_all_finset (Finset.range (m + 1))).2 fun j hj ↦
      (h.isLittleO m le_top j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) L hLK hL).def hε
    obtain ⟨δ, hδ, hδ'⟩ :=
      (Metric.uniformity_basis_dist.inf_principal (L ×ˢ L)).eventually_iff.1 hev
    refine ⟨δ, hδ, fun x hx y hy hxy j hj ↦ ?_⟩
    have h1 := @hδ' (x, y) ⟨hxy, hx, hy⟩ j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    rw [hDP]
    simpa only [norm_pow, norm_norm] using h1
  -- Scales: on the compact pieces `L R`, a radius `δ m R` below which the jet of order `m` is
  -- Whitney with constant one and its terms of order at most `m` are at most `1 / δ m R`.
  set L : ℕ → Set (ι → ℝ) := fun R ↦ K ∩ Metric.closedBall 0 R with hL
  have hLc : ∀ R, IsCompact (L R) := fun R ↦ (isCompact_closedBall 0 _).inter_left hK
  choose δW hδW0 hδW using fun m R ↦ hWeps m (L R) inter_subset_left (hLc R) 1 one_pos
  choose Bd hBd using fun j R ↦
    (hLc R).exists_bound_of_continuousOn ((h.continuousOn j le_top).mono inter_subset_left)
  set δ0 : ℕ → ℕ → ℝ := fun m R ↦ min (min (δW m R)
    (1 / (1 + ∑ j ∈ Finset.range (m + 1), |Bd j R|))) (1 / ((m : ℝ) + 1)) with hδ0
  have hδ0pos : ∀ m R, 0 < δ0 m R := fun m R ↦
    lt_min (lt_min (hδW0 m R) (by positivity)) (by positivity)
  set δ : ℕ → ℕ → ℝ := fun m R ↦ ((Finset.range (m + 1)) ×ˢ (Finset.range (R + 1))).inf'
    ⟨(0, 0), by simp⟩ fun q ↦ δ0 q.1 q.2 with hδ
  have hδpos : ∀ m R, 0 < δ m R := fun m R ↦ (Finset.lt_inf'_iff _).2 fun q _ ↦ hδ0pos _ _
  have hδle : ∀ m R m' R', m' ≤ m → R' ≤ R → δ m R ≤ δ0 m' R' := fun m R m' R' hm hR ↦
    Finset.inf'_le (fun q ↦ δ0 q.1 q.2) (b := (m', R')) (Finset.mem_product.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hm), Finset.mem_range.2 (Nat.lt_succ_of_le hR)⟩)
  have hδanti : ∀ m R m' R', m' ≤ m → R' ≤ R → δ m R ≤ δ m' R' := fun m R m' R' hm hR ↦
    (Finset.le_inf'_iff _ _).2 fun q hq ↦ hδle m R q.1 q.2
      ((Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hq).1)).trans hm)
      ((Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hq).2)).trans hR)
  -- The order of the Taylor polynomial attached to each cube.
  set Rg : J → ℕ := fun i ↦ ⌈‖a i‖⌉₊ + 1 with hRg
  have hex : ∀ i : J, ∃ m : ℕ, δ m (Rg i) < 50 * ρ i := fun i ↦ by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by have := hρ0 i; positivity : (0 : ℝ) < 50 * ρ i)
    exact ⟨m, (hδle m (Rg i) m (Rg i) le_rfl le_rfl).trans_lt ((min_le_right _ _).trans_lt hm)⟩
  set μ : J → ℕ := fun i ↦ Nat.find (hex i) with hμ
  have hμmin : ∀ i : J, ∀ m, m < μ i → 50 * ρ i ≤ δ m (Rg i) := fun i m hm ↦
    not_lt.1 (Nat.find_min (hex i) hm)
  have hμlarge : ∀ i : J, ∀ M : ℕ, 50 * ρ i ≤ δ M (Rg i) → M < μ i := fun i M hM ↦ by
    by_contra hc
    rw [not_lt] at hc
    exact absurd ((hδanti M (Rg i) (μ i) (Rg i) hc le_rfl).trans_lt (Nat.find_spec (hex i)))
      (not_lt.2 hM)
  set o : J → ℕ := fun i ↦ μ i - 1 with ho
  -- The extension.
  set G : (ι → ℝ) → F :=
    fun x ↦ if x ∈ K then (p x 0).curry0 else ∑ᶠ i, χ i x • P (o i) (a i) x with hG
  have hGloc : ∀ x, x ∉ K → ∃ s : Finset J, ∀ᶠ y in 𝓝 x, y ∉ K ∧ ∀ i, i ∉ s → χ i y = 0 := by
    intro x hx
    obtain ⟨V, hV, s, hs⟩ := hχloc x hx
    refine ⟨s, ?_⟩
    filter_upwards [hK.isOpen_compl.mem_nhds hx, hV] with y hy1 hy2
    exact ⟨hy1, hs y hy2⟩
  have hGsum : ∀ y, y ∉ K → ∀ s : Finset J, (∀ i, i ∉ s → χ i y = 0) →
      G y = ∑ i ∈ s, χ i y • P (o i) (a i) y ∧ ∑ i ∈ s, χ i y = 1 := by
    intro y hy s hs
    constructor
    · simp only [hG, ite_eq_right hy]
      exact finsum_eq_sum_of_support_subset _ fun i hi ↦ by
        by_contra h'
        exact hi (by simp [hs i h'])
    · rw [← hχsum y hy]
      exact (finsum_eq_sum_of_support_subset _ fun i hi ↦ by
        by_contra h'
        exact hi (hs i h')).symm
  have hGsmooth : ∀ x, x ∉ K → ContDiffAt ℝ ∞ G x := by
    intro x hx
    obtain ⟨s, hs⟩ := hGloc x hx
    have hsum : ContDiff ℝ ∞ fun y ↦ ∑ i ∈ s, χ i y • P (o i) (a i) y :=
      ContDiff.sum fun i _ ↦ (hχs i).smul (hPs (o i) (a i))
    exact hsum.contDiffAt.congr_of_eventuallyEq (hs.mono fun y hy ↦ (hGsum y hy.1 s hy.2).1)
  -- The main estimate off `K`: against the Taylor polynomial of order `k + 2` at a nearest point,
  -- the `k`-th derivative of the extension is `O(infDist ^ 2)` near each point of `K`.
  have hC2 : ∀ k : ℕ, ∃ C : ℝ, ∀ B : ℕ, ∀ x, x ∉ K →
      100 * Metric.infDist x K ≤ δ (k + 3) B → 6 * Metric.infDist x K ≤ 1 →
      ∀ a₀ ∈ K, dist x a₀ = Metric.infDist x K →
      (∀ i : J, x ∈ tsupport (χ i) → Rg i ≤ B) →
      ‖iteratedFDeriv ℝ k G x - iteratedFDeriv ℝ k (P (k + 2) a₀) x‖ ≤
        C * Metric.infDist x K ^ 2 := by
    intro k
    set c : ℕ → ℝ := fun l ↦ k.choose l * |Cχ l| * (3 * 6 ^ (2 + l) + 3) with hc
    have hc0 : ∀ l, 0 ≤ c l := fun l ↦ by positivity
    refine ⟨N * ∑ l ∈ Finset.range (k + 1), c l, fun B x hx hδx h6 a₀ ha₀ hxa₀ hRB ↦ ?_⟩
    have hdx := hpos x hx
    obtain ⟨s, hs⟩ := hGloc x hx
    obtain ⟨s', hs', hmem⟩ := hχover x
    have heq : (fun y ↦ G y - P (k + 2) a₀ y) =ᶠ[𝓝 x]
        fun y ↦ ∑ i ∈ s, χ i y • (P (o i) (a i) y - P (k + 2) a₀ y) := by
      filter_upwards [hs] with y hy
      obtain ⟨h1, h2⟩ := hGsum y hy.1 s hy.2
      rw [h1]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h2, one_smul]
    have hterm : ∀ i : J, ContDiff ℝ ∞ fun y ↦ χ i y • (P (o i) (a i) y - P (k + 2) a₀ y) :=
      fun i ↦ (hχs i).smul ((hPs (o i) (a i)).sub (hPs (k + 2) a₀))
    rw [← fun_iteratedFDeriv_sub_apply ((hGsmooth x hx).of_le (hle' k))
      (((hPs (k + 2) a₀).of_le (hle' k)).contDiffAt), (heq.iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply fun i _ ↦ ((hterm i).of_le (hle' k)).contDiffAt]
    calc ‖∑ i ∈ s, iteratedFDeriv ℝ k (fun y ↦ χ i y • (P (o i) (a i) y - P (k + 2) a₀ y)) x‖
        ≤ ∑ i ∈ s, ‖iteratedFDeriv ℝ k (fun y ↦ χ i y • (P (o i) (a i) y - P (k + 2) a₀ y)) x‖ :=
          norm_sum_le _ _
      _ = ∑ i ∈ s with x ∈ tsupport (χ i),
            ‖iteratedFDeriv ℝ k (fun y ↦ χ i y • (P (o i) (a i) y - P (k + 2) a₀ y)) x‖ := by
          refine (Finset.sum_filter_of_ne fun i _ hne ↦ ?_).symm
          by_contra hxi
          exact hne (by rw [Function.notMem_support.1 fun h' ↦ hxi
            ((tsupport_smul_subset_left _ _) (support_iteratedFDeriv_subset k h')), norm_zero])
      _ ≤ (s.filter fun i ↦ x ∈ tsupport (χ i)).card •
            ((∑ l ∈ Finset.range (k + 1), c l) * Metric.infDist x K ^ 2) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ ?_
          have hxi := (Finset.mem_filter.1 hi).2
          obtain ⟨-, hxa, hρx, hxρ⟩ := hχsupp i x hxi
          have hRi := hRB i hxi
          -- the order is large
          have hoi : k + 3 ≤ o i := by
            have := hμlarge i (k + 3) (by
              calc 50 * ρ i ≤ 100 * Metric.infDist x K := by linarith
                _ ≤ δ (k + 3) B := hδx
                _ ≤ δ (k + 3) (Rg i) := hδanti _ _ _ _ le_rfl hRi)
            have hoeq : o i = μ i - 1 := rfl
            omega
          have hoμ : o i < μ i := by
            have hoeq : o i = μ i - 1 := rfl
            omega
          have hδo := hμmin i (o i) hoμ
          have hai : dist (a i) a₀ ≤ 6 * Metric.infDist x K := by
            have := dist_triangle (a i) x a₀
            rw [dist_comm (a i) x] at this
            linarith
          have hceil := Nat.le_ceil ‖a i‖
          have hRgi : ((Rg i : ℕ) : ℝ) = (⌈‖a i‖⌉₊ : ℝ) + 1 := by simp [hRg]
          have haiL : a i ∈ L (Rg i) := ⟨ha i, by
            rw [Metric.mem_closedBall, dist_zero_right, hRgi]
            linarith⟩
          have ha₀L : a₀ ∈ L (Rg i) := ⟨ha₀, by
            rw [Metric.mem_closedBall, dist_zero_right, hRgi]
            have h1 := norm_sub_norm_le a₀ (a i)
            rw [← dist_eq_norm, dist_comm] at h1
            linarith⟩
          have hδWo : δ (o i) (Rg i) ≤ δW (o i) (Rg i) :=
            (hδle _ _ _ _ le_rfl le_rfl).trans ((min_le_left _ _).trans (min_le_left _ _))
          have hWi : ∀ j ≤ o i, ‖p (a i) j - iteratedFDeriv ℝ j (P (o i) a₀) (a i)‖ ≤
              ‖a i - a₀‖ ^ (o i - j) := fun j hj ↦ by
            exact (hδW (o i) (Rg i) a₀ ha₀L (a i) haiL (by
              rw [dist_comm]
              linarith [hρ0 i]) j hj).trans_eq (one_mul _)
          have hBdi : ∀ j, k + 2 < j → j ≤ o i → ‖p a₀ j‖ * Metric.infDist x K ≤ 1 := by
            intro j _ hj
            have hδ0o : δ (o i) (Rg i) ≤ 1 / (1 + ∑ j ∈ Finset.range (o i + 1), |Bd j (Rg i)|) :=
              (hδle _ _ _ _ le_rfl le_rfl).trans ((min_le_left _ _).trans (min_le_right _ _))
            have hsum : |Bd j (Rg i)| ≤ ∑ j ∈ Finset.range (o i + 1), |Bd j (Rg i)| :=
              Finset.single_le_sum (f := fun j ↦ |Bd j (Rg i)|) (fun _ _ ↦ abs_nonneg _)
                (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
            have hd : Metric.infDist x K ≤ 1 / (1 + ∑ j ∈ Finset.range (o i + 1), |Bd j (Rg i)|) :=
              by linarith
            have hpos' : (0 : ℝ) < 1 + ∑ j ∈ Finset.range (o i + 1), |Bd j (Rg i)| := by positivity
            rw [le_div_iff₀ hpos'] at hd
            calc ‖p a₀ j‖ * Metric.infDist x K ≤ |Bd j (Rg i)| * Metric.infDist x K := by
                  gcongr
                  exact (hBd j (Rg i) a₀ ha₀L).trans (le_abs_self _)
              _ ≤ (1 + ∑ j ∈ Finset.range (o i + 1), |Bd j (Rg i)|) * Metric.infDist x K := by
                  gcongr
                  linarith
              _ ≤ 1 := by linarith
          refine (norm_iteratedFDeriv_smul_le (hχs i) ((hPs (o i) (a i)).sub (hPs (k + 2) a₀)) x
            (n := k) (hle' k)).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hlk : l ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
          rw [fun_iteratedFDeriv_sub_apply (((hPs (o i) (a i)).of_le (hle' (k - l))).contDiffAt)
            (((hPs (k + 2) a₀).of_le (hle' (k - l))).contDiffAt)]
          -- the two Taylor estimates
          have hA : ‖iteratedFDeriv ℝ (k - l) (P (o i) (a i)) x -
              iteratedFDeriv ℝ (k - l) (P (o i) a₀) x‖ ≤
                3 * 6 ^ (2 + l) * Metric.infDist x K ^ (2 + l) := by
            have hW := norm_iteratedFDeriv_taylor_sub_le (p := p) (r := o i) (k := k - l)
              (by omega) (fun j _ ↦ hsymm a₀ ha₀ j) (fun j _ ↦ hsymm (a i) (ha i) j) zero_le_one
              (t := 6 * Metric.infDist x K) (by positivity)
              (fun j hj ↦ (hWi j hj).trans_eq (one_mul _).symm)
              (by rw [← dist_eq_norm]; exact hai) (by rw [← dist_eq_norm]; linarith)
            have hcw := sum_descFactorial_mul_inv_factorial_le_three (o i + 1) (k - l)
            have hpow : (6 * Metric.infDist x K) ^ (o i - (k - l)) ≤
                (6 * Metric.infDist x K) ^ (2 + l) :=
              pow_le_pow_of_le_one (by positivity) h6 (by omega)
            calc _ ≤ (∑ j ∈ Finset.range (o i + 1), (j.descFactorial (k - l) : ℝ) *
                  (j ! : ℝ)⁻¹) * 1 * (6 * Metric.infDist x K) ^ (o i - (k - l)) := hW
              _ ≤ 3 * 1 * (6 * Metric.infDist x K) ^ (2 + l) := by gcongr
              _ = 3 * 6 ^ (2 + l) * Metric.infDist x K ^ (2 + l) := by ring
          have hB : ‖iteratedFDeriv ℝ (k - l) (P (o i) a₀) x -
              iteratedFDeriv ℝ (k - l) (P (k + 2) a₀) x‖ ≤ 3 * Metric.infDist x K ^ (2 + l) := by
            rw [hDP, hDP]
            have := norm_iteratedFDeriv_partialSum_sub_partialSum_le (p a₀) (M := k + 2)
              (m := o i) (l := k - l) (by omega) (by omega) (h := x - a₀)
              (d := Metric.infDist x K) (by rw [← dist_eq_norm]; exact hxa₀.le)
              (by linarith) hBdi
            have he : k + 2 - (k - l) = 2 + l := by omega
            rw [he] at this
            exact this
          have hD : ‖iteratedFDeriv ℝ (k - l) (P (o i) (a i)) x -
              iteratedFDeriv ℝ (k - l) (P (k + 2) a₀) x‖ ≤
                (3 * 6 ^ (2 + l) + 3) * Metric.infDist x K ^ (2 + l) := by
            calc _ ≤ ‖iteratedFDeriv ℝ (k - l) (P (o i) (a i)) x -
                  iteratedFDeriv ℝ (k - l) (P (o i) a₀) x‖ +
                  ‖iteratedFDeriv ℝ (k - l) (P (o i) a₀) x -
                    iteratedFDeriv ℝ (k - l) (P (k + 2) a₀) x‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ _ := by linarith
          have hχl : ‖iteratedFDeriv ℝ l (χ i) x‖ ≤ |Cχ l| * (Metric.infDist x K)⁻¹ ^ l :=
            (hCχ l i x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
          have hd' : (Metric.infDist x K)⁻¹ ^ l * Metric.infDist x K ^ (2 + l) =
              Metric.infDist x K ^ 2 := by
            rw [pow_add, mul_comm (Metric.infDist x K ^ 2), ← mul_assoc, ← mul_pow,
              inv_mul_cancel₀ hdx.ne', one_pow, one_mul]
          calc (k.choose l : ℝ) * ‖iteratedFDeriv ℝ l (χ i) x‖ *
                ‖iteratedFDeriv ℝ (k - l) (P (o i) (a i)) x -
                  iteratedFDeriv ℝ (k - l) (P (k + 2) a₀) x‖
              ≤ k.choose l * (|Cχ l| * (Metric.infDist x K)⁻¹ ^ l) *
                  ((3 * 6 ^ (2 + l) + 3) * Metric.infDist x K ^ (2 + l)) := by gcongr
            _ = c l * ((Metric.infDist x K)⁻¹ ^ l * Metric.infDist x K ^ (2 + l)) := by
                rw [hc]
                ring
            _ = c l * Metric.infDist x K ^ 2 := by rw [hd']
      _ ≤ (N * ∑ l ∈ Finset.range (k + 1), c l) * Metric.infDist x K ^ 2 := by
          have hA : 0 ≤ (∑ l ∈ Finset.range (k + 1), c l) * Metric.infDist x K ^ 2 :=
            mul_nonneg (Finset.sum_nonneg fun l _ ↦ hc0 l) (by positivity)
          have hcard : (((s.filter fun i ↦ x ∈ tsupport (χ i)).card : ℕ) : ℝ) ≤ N := by
            exact_mod_cast (Finset.card_le_card fun i hi ↦
              hmem i (Finset.mem_filter.1 hi).2).trans hs'
          rw [nsmul_eq_mul]
          calc _ ≤ (N : ℝ) * ((∑ l ∈ Finset.range (k + 1), c l) * Metric.infDist x K ^ 2) :=
                mul_le_mul_of_nonneg_right hcard hA
            _ = _ := by ring
  -- The key estimate at a point of `K`.
  have hKEY : ∀ b ∈ K, ∀ k : ℕ, (fun y ↦ (if y ∈ K then p y k else iteratedFDeriv ℝ k G y) -
      iteratedFDeriv ℝ k (P (k + 2) b) y) =o[𝓝 b] fun y ↦ y - b := by
    intro b hb k
    obtain ⟨C, hC⟩ := hC2 k
    set B : ℕ := ⌈‖b‖⌉₊ + 3 with hB
    rw [isLittleO_iff]
    intro c hc
    set Cw : ℝ := ∑ j ∈ Finset.range (k + 2 + 1), (j.descFactorial k : ℝ) * (j ! : ℝ)⁻¹ with hCw
    have hCw0 : 0 ≤ Cw := Finset.sum_nonneg fun j _ ↦ by positivity
    set ε : ℝ := c / (2 * (1 + 4 * Cw)) with hε
    have hε0 : 0 < ε := by positivity
    have hεeq : ε * (2 * (1 + 4 * Cw)) = c := by
      rw [hε]
      field_simp
    have hCwε : 0 ≤ Cw * ε := mul_nonneg hCw0 hε0.le
    have hεCw : 4 * Cw * ε ≤ c / 2 := by linarith
    have hεc : ε ≤ c / 2 := by linarith
    obtain ⟨δε, hδε, hδε'⟩ := hWeps (k + 2) (K ∩ Metric.closedBall b 1) inter_subset_left
      ((isCompact_closedBall b 1).inter_left hK) ε hε0
    set ρ₀ : ℝ := min (min (1 / 7) (δ (k + 3) B / 100)) (min (δε / 2) (c / (2 * (|C| + 1))))
      with hρ₀
    have hρ₀pos : 0 < ρ₀ := lt_min (lt_min (by norm_num) (by have := hδpos (k + 3) B; positivity))
      (lt_min (by positivity) (by positivity))
    filter_upwards [Metric.ball_mem_nhds b hρ₀pos] with y hy
    have hyb : dist y b < ρ₀ := hy
    have hy1 : dist y b < 1 / 7 := hyb.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hy2 : dist y b ≤ δ (k + 3) B / 100 :=
      hyb.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hy3 : dist y b < δε / 2 := hyb.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hy4 : dist y b ≤ c / (2 * (|C| + 1)) :=
      hyb.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hbL : b ∈ K ∩ Metric.closedBall b 1 := ⟨hb, Metric.mem_closedBall_self zero_le_one⟩
    rw [← dist_eq_norm y b]
    by_cases hyK : y ∈ K
    · rw [ite_eq_left hyK]
      have h1 := hδε' b hbL y ⟨hyK, by rw [Metric.mem_closedBall]; linarith⟩
        (by rw [dist_comm]; linarith) k (by omega)
      rw [← dist_eq_norm y b, Nat.add_sub_cancel_left] at h1
      have h2 : dist y b ^ 2 ≤ dist y b := by
        rw [sq]
        exact mul_le_of_le_one_left dist_nonneg (by linarith)
      calc _ ≤ ε * dist y b ^ 2 := h1
        _ ≤ (c / 2) * dist y b := by gcongr
        _ ≤ c * dist y b := by linarith [mul_nonneg hc.le (dist_nonneg (x := y) (y := b))]
    · rw [ite_eq_right hyK]
      obtain ⟨a₀, ha₀, hya₀⟩ := hK.exists_infDist_eq_dist hne y
      have hdy := hpos y hyK
      have hdyb : Metric.infDist y K ≤ dist y b := Metric.infDist_le_dist_of_mem hb
      have ha₀b : dist a₀ b ≤ 2 * dist y b := by
        have := dist_triangle a₀ y b
        rw [dist_comm a₀ y, ← hya₀] at this
        linarith
      have ha₀L : a₀ ∈ K ∩ Metric.closedBall b 1 := ⟨ha₀, by
        rw [Metric.mem_closedBall]
        linarith⟩
      have hRB : ∀ i : J, y ∈ tsupport (χ i) → Rg i ≤ B := by
        intro i hi
        obtain ⟨-, hya, -⟩ := hχsupp i y hi
        have hnorm : ‖a i‖ ≤ ‖b‖ + 1 := by
          have h1 := norm_sub_norm_le (a i) b
          rw [← dist_eq_norm] at h1
          have := dist_triangle (a i) y b
          rw [dist_comm (a i) y] at this
          linarith
        have hceil : ⌈‖a i‖⌉₊ ≤ ⌈‖b‖⌉₊ + 1 := by
          rw [← Nat.ceil_add_one (norm_nonneg b)]
          exact Nat.ceil_mono hnorm
        have hRgi : Rg i = ⌈‖a i‖⌉₊ + 1 := rfl
        rw [hRgi, hB]
        omega
      have h1 := hC B y hyK (by linarith) (by linarith) a₀ ha₀ hya₀.symm hRB
      have h2 := norm_iteratedFDeriv_taylor_sub_le (p := p) (r := k + 2) (k := k) (by omega)
        (fun j _ ↦ hsymm b hb j) (fun j _ ↦ hsymm a₀ ha₀ j) hε0.le (t := 2 * dist y b)
        (by positivity) (hδε' b hbL a₀ ha₀L (by rw [dist_comm]; linarith))
        (by rw [← dist_eq_norm]; exact ha₀b)
        (by rw [← dist_eq_norm, ← hya₀]; linarith [dist_nonneg (x := y) (y := b)])
      rw [Nat.add_sub_cancel_left] at h2
      have h3 : Metric.infDist y K ^ 2 ≤ dist y b ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg hdyb _
      have h4 : (|C| + 1) * dist y b ≤ c / 2 := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|C| + 1))] at hy4
        linarith
      have hdb : 0 ≤ dist y b := dist_nonneg
      calc ‖iteratedFDeriv ℝ k G y - iteratedFDeriv ℝ k (P (k + 2) b) y‖
          ≤ ‖iteratedFDeriv ℝ k G y - iteratedFDeriv ℝ k (P (k + 2) a₀) y‖ +
              ‖iteratedFDeriv ℝ k (P (k + 2) a₀) y - iteratedFDeriv ℝ k (P (k + 2) b) y‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C * Metric.infDist y K ^ 2 + Cw * ε * (2 * dist y b) ^ 2 := add_le_add h1 h2
        _ ≤ |C| * dist y b ^ 2 + 4 * Cw * ε * dist y b ^ 2 := by
            have h5 : C * Metric.infDist y K ^ 2 ≤ |C| * dist y b ^ 2 :=
              (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
                (mul_le_mul_of_nonneg_left h3 (abs_nonneg C))
            have h6 : Cw * ε * (2 * dist y b) ^ 2 = 4 * Cw * ε * dist y b ^ 2 := by ring
            rw [h6]
            linarith
        _ ≤ (c / 2) * dist y b + (c / 2) * dist y b := by
            have hC' : |C| * dist y b ≤ c / 2 := by linarith
            have hd1 : dist y b ≤ 1 := by linarith
            have e1 : |C| * dist y b ^ 2 ≤ c / 2 * dist y b := by
              have h7 := mul_le_mul_of_nonneg_right hC' hdb
              rw [sq, ← mul_assoc]
              exact h7
            have h4C : 0 ≤ 4 * Cw * ε := by positivity
            have e2 : 4 * Cw * ε * dist y b ^ 2 ≤ c / 2 * dist y b := by
              have hsq : dist y b ^ 2 ≤ dist y b := pow_le_of_le_one hdb hd1 two_ne_zero
              exact (mul_le_mul_of_nonneg_left hsq h4C).trans
                (mul_le_mul_of_nonneg_right hεCw hdb)
            linarith
        _ = c * dist y b := by ring
  -- The Taylor series of the extension.
  have hTaylor := hasFTaylorSeriesUpToOn_top_of_isLittleO hK hGsmooth
    (fun x hx ↦ by simp only [hG, ite_eq_left hx]) (fun b k ↦ P (k + 2) b)
    (fun b k ↦ hPs (k + 2) b) (fun b hb k j hj ↦ hPself (k + 2) b hb j (by omega)) hKEY
  refine ⟨G, contDiffOn_univ.1 hTaylor.contDiffOn, fun x hx k ↦ ?_⟩
  rw [← (hasFTaylorSeriesUpToOn_univ_iff.1 hTaylor).eq_iteratedFDeriv (hle' k) x]
  simp only [ite_eq_left hx]

end ExtensionTopMain

section ExtensionMain

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {n : ℕ∞}
  {p : E → FormalMultilinearSeries ℝ E F}

/-- **Whitney's extension theorem.** In a finite-dimensional real normed space, a Whitney jet of
order `n ≤ ∞` on a closed set `K` is the restriction to `K` of the derivatives of a `C^n` map,
which may be taken smooth off `K`. No completeness of the real normed target is required.
The conclusion off `K` is `ContDiffOn ℝ ∞`, including for scalar targets. -/
lemma HasWhitneyJetOn.exists_contDiff (h : HasWhitneyJetOn n p K) (hK : IsClosed K) :
    ∃ G : E → F, ContDiff ℝ n G ∧ ContDiffOn ℝ ∞ G Kᶜ ∧
      ∀ x ∈ K, ∀ k : ℕ, k ≤ n → iteratedFDeriv ℝ k G x = p x k := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFunL
  have h' := h.compContinuousLinearMap (e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)
  have hK' := hK.preimage e.symm.continuous
  -- Extend on `Fin d → ℝ`, at finite order and at order `∞`.
  obtain ⟨G', hG', hG'K, hG'p⟩ : ∃ G' : (Fin (Module.finrank ℝ E) → ℝ) → F, ContDiff ℝ n G' ∧
      ContDiffOn ℝ ∞ G' (e.symm ⁻¹' K)ᶜ ∧ ∀ y ∈ e.symm ⁻¹' K, ∀ k : ℕ, k ≤ n →
        iteratedFDeriv ℝ k G' y = (p (e.symm y)).compContinuousLinearMap
          (e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E) k := by
    induction n using ENat.recTopCoe with
    | top =>
      obtain ⟨G', hG', hG'p⟩ := h'.exists_contDiff_top_pi hK'
      exact ⟨G', hG', hG'.contDiffOn, fun y hy k _ ↦ hG'p y hy k⟩
    | coe r =>
      obtain ⟨G', hG', hG'K, hG'p⟩ := h'.exists_contDiff_pi hK'
      exact ⟨G', hG', hG'K, fun y hy k hk ↦ hG'p y hy k (by exact_mod_cast hk)⟩
  refine ⟨G' ∘ (e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)),
    hG'.comp (e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).contDiff,
    hG'K.comp (e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).contDiff.contDiffOn
      fun x hx ↦ by simpa using hx, fun x hx k hk ↦ ?_⟩
  rw [(e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).iteratedFDeriv_comp_right hG' x
    (by exact_mod_cast hk),
    hG'p ((e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)) x) (by simpa using hx) k hk]
  ext v
  simp [Function.comp_def]

/-- **Whitney jets are the jets of `C^n` maps.** On a closed subset of a finite-dimensional real
normed space, a family is a Whitney jet of order `n ≤ ∞` iff it is the family of derivatives up
to order `n` of a `C^n` map. -/
lemma hasWhitneyJetOn_iff_exists_contDiff (hK : IsClosed K) :
    HasWhitneyJetOn n p K ↔ ∃ G : E → F, ContDiff ℝ n G ∧
      ∀ x ∈ K, ∀ k : ℕ, k ≤ n → iteratedFDeriv ℝ k G x = p x k := by
  refine ⟨fun h ↦ ?_, fun ⟨G, hG, hGp⟩ ↦ ?_⟩
  · obtain ⟨G, hG, -, hGp⟩ := h.exists_contDiff hK
    exact ⟨G, hG, hGp⟩
  · exact (hG.hasWhitneyJetOn_iteratedFDeriv K).congr fun x hx k hk ↦ (hGp x hx k hk).symm

end ExtensionMain

section Convex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {n : ℕ∞} {f : E → F} {x : E}

/-- A map `C^n` (`n ≤ ∞`) on a closed convex set with nonempty interior in finite dimension is the
restriction of a `C^n` map on the whole space, smooth off the set, which has there the
derivatives within the set. -/
lemma ContDiffOn.exists_contDiff_of_convex (hf : ContDiffOn ℝ n f K) (hK : Convex ℝ K)
    (hKc : IsClosed K) (hKi : (interior K).Nonempty) :
    ∃ g : E → F, ContDiff ℝ n g ∧ ContDiffOn ℝ ∞ g Kᶜ ∧
      ∀ y ∈ K, ∀ k : ℕ, k ≤ n → iteratedFDeriv ℝ k g y = iteratedFDerivWithin ℝ k f K y :=
  (hf.hasWhitneyJetOn_ftaylorSeriesWithin hK hKi).exists_contDiff hKc

/-- A nonempty convex set in finite dimension has a continuous affine projection onto its
affine span under which its preimage has nonempty ambient interior. -/
lemma Convex.exists_continuousAffineMap_preimage_nonempty_interior (hK : Convex ℝ K)
    (hne : K.Nonempty) :
    ∃ π : E →ᴬ[ℝ] E, EqOn π id (affineSpan ℝ K) ∧ (∀ y, π y ∈ affineSpan ℝ K) ∧
      (interior (π ⁻¹' K)).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  -- Project along a complement of the direction of the affine span of `K`.
  obtain ⟨W, hVW⟩ := (affineSpan ℝ K).direction.exists_isCompl
  set Pr : E →L[ℝ] E := LinearMap.toContinuousLinearMap
    ((affineSpan ℝ K).direction.projection W hVW) with hPr
  let π : E →ᴬ[ℝ] E :=
    Pr.toContinuousAffineMap.comp (.id ℝ E - .const ℝ E x) + .const ℝ E x
  have hπ (y : E) : π y = Pr (y - x) + x := rfl
  have hπA : ∀ z ∈ affineSpan ℝ K, π z = z := fun z hz ↦ by
    have hv : z - x ∈ (affineSpan ℝ K).direction := by
      simpa only [vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction hz (subset_affineSpan (k := ℝ) K hx)
    simp only [hπ, hPr, LinearMap.coe_toContinuousLinearMap',
      Submodule.projection_apply_of_mem_left hVW hv, sub_add_cancel]
  have hπmem : ∀ y, π y ∈ affineSpan ℝ K := fun y ↦ by
    have hv : Pr (y - x) ∈ (affineSpan ℝ K).direction := by
      simp only [hPr, LinearMap.coe_toContinuousLinearMap', Submodule.projection_apply_mem]
    simpa only [vadd_eq_add, hπ] using
      AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan (k := ℝ) K hx)
  refine ⟨π, fun z hz ↦ hπA z hz, hπmem, ?_⟩
  obtain ⟨z, hz⟩ := Set.Nonempty.intrinsicInterior hK ⟨x, hx⟩
  obtain ⟨w, hw, rfl⟩ := mem_intrinsicInterior.1 hz
  set ρ : E → affineSpan ℝ K := fun y ↦ ⟨π y, hπmem y⟩ with hρ
  have hρc : Continuous ρ := π.continuous.subtype_mk _
  refine ⟨w, mem_interior.2 ⟨ρ ⁻¹' interior ((↑) ⁻¹' K), fun y hy ↦ ?_,
    isOpen_interior.preimage hρc, ?_⟩⟩
  · exact interior_subset (s := (Subtype.val : affineSpan ℝ K → E) ⁻¹' K) hy
  · have hρw : ρ w = w := Subtype.ext (hπA w w.2)
    rw [mem_preimage, hρw]
    exact hw

/-- In the setting of `ContDiffOn.exists_contDiff_of_convex`, the extension agrees with the map on
the set. -/
lemma ContDiffOn.exists_contDiff_eqOn_of_convex (hf : ContDiffOn ℝ n f K) (hK : Convex ℝ K)
    (hKc : IsClosed K) (hKi : (interior K).Nonempty) :
    ∃ g : E → F, ContDiff ℝ n g ∧ EqOn g f K := by
  obtain ⟨g, hg, -, hgp⟩ := hf.exists_contDiff_of_convex hK hKc hKi
  refine ⟨g, hg, fun y hy ↦ ?_⟩
  have h0 := congrArg (fun q ↦ q 0) (hgp y hy 0 (by simp))
  simpa only [iteratedFDeriv_zero_apply, iteratedFDerivWithin_zero_apply] using h0

/-- A map of class `C^n` on any closed convex set in finite dimension extends to the whole
space, including when the set lies in a proper affine subspace. -/
lemma ContDiffOn.exists_contDiff_eqOn_of_isClosed_convex (hf : ContDiffOn ℝ n f K)
    (hKc : IsClosed K) (hK : Convex ℝ K) :
    ∃ g : E → F, ContDiff ℝ n g ∧ EqOn g f K := by
  obtain rfl | hne := K.eq_empty_or_nonempty
  · exact ⟨fun _ ↦ 0, contDiff_const, eqOn_empty _ _⟩
  obtain ⟨π, hπ, -, hi⟩ := hK.exists_continuousAffineMap_preimage_nonempty_interior hne
  have hf' : ContDiffOn ℝ n (f ∘ π) (π ⁻¹' K) :=
    hf.comp π.contDiff.contDiffOn (mapsTo_preimage _ _)
  obtain ⟨g, hg, hgf⟩ := hf'.exists_contDiff_eqOn_of_convex (hK.affine_preimage π.toAffineMap)
    (hKc.preimage π.continuous) hi
  refine ⟨g, hg, fun y hy ↦ ?_⟩
  have he : π y = y := hπ (subset_affineSpan (k := ℝ) K hy)
  exact (hgf (by rwa [mem_preimage, he] : y ∈ π ⁻¹' K)).trans (congrArg f he)

open Metric in
/-- In finite dimension, a map `C^n` (`n ≤ ∞`) within a closed convex set with nonempty interior
at one of its points agrees near the point, on the set, with a map `C^n` at the point. -/
lemma ContDiffWithinAt.exists_contDiffAt_of_convex (hf : ContDiffWithinAt ℝ n f K x)
    (hK : Convex ℝ K) (hKc : IsClosed K) (hKi : (interior K).Nonempty) (hx : x ∈ K) :
    ∃ g, f =ᶠ[𝓝[K] x] g ∧ ContDiffAt ℝ n g x := by
  have key : ∀ r : ℕ, ContDiffWithinAt ℝ r f K x → ∃ g, f =ᶠ[𝓝[K] x] g ∧ ContDiffAt ℝ r g x := by
    intro r hr
    obtain ⟨u, hu, hxu, hfu⟩ := hr.contDiffOn' le_rfl (by simp)
    rw [insert_eq_of_mem hx] at hfu
    obtain ⟨δ, hδ, hδu⟩ := Metric.isOpen_iff.1 hu x hxu
    have hLu : K ∩ closedBall x (δ / 2) ⊆ K ∩ u := fun y hy ↦
      ⟨hy.1, hδu (closedBall_subset_ball (half_lt_self hδ) hy.2)⟩
    obtain ⟨g, hg, hgL⟩ := (hfu.mono hLu).exists_contDiff_eqOn_of_isClosed_convex
      (n := r) (hKc.inter isClosed_closedBall) (hK.inter (convex_closedBall x _))
    refine ⟨g, ?_, hg.contDiffAt⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hδ))] with y hyK hyb
    exact (hgL ⟨hyK, ball_subset_closedBall hyb⟩).symm
  induction n using ENat.recTopCoe with
  | top =>
    exact (uniqueDiffOn_convex hK hKi).exists_eventuallyEq_contDiffAt_top hx fun m ↦
      key m (hf.of_le (by exact_mod_cast le_top))
  | coe r => exact key r hf

/-- **`C^n` within a closed convex set is the restriction of a `C^n` map**, in finite dimension,
for every `n ≤ ∞` and with no interior hypothesis: a map is `C^n` within `K` at `x` iff it agrees
near `x` on `insert x K` with a map `C^n` at `x`. A set with empty interior is first projected
along a complement of the direction of its affine span, where its intrinsic interior becomes an
interior. See the counterexamples
(`Counterexample.ContDiffExtension.not_exists_contDiffAt`,
`Counterexample.ContDiffExtension.not_exists_contDiffAt_slit`). -/
lemma Convex.contDiffWithinAt_iff_exists_contDiffAt (hK : Convex ℝ K) (hKc : IsClosed K) :
    ContDiffWithinAt ℝ n f K x ↔ ∃ g, f =ᶠ[𝓝[insert x K] x] g ∧ ContDiffAt ℝ n g x := by
  refine ⟨fun hf ↦ ?_, fun ⟨g, hfg, hg⟩ ↦ hg.contDiffWithinAt.congr_of_eventuallyEq_insert hfg⟩
  by_cases hx : x ∈ K
  swap
  · refine ⟨fun _ ↦ f x, mem_nhdsWithin.2 ⟨Kᶜ, hKc.isOpen_compl, hx, fun y hy ↦ ?_⟩,
      contDiffAt_const⟩
    rcases hy.2 with rfl | hyK
    · rfl
    · exact absurd hyK hy.1
  rw [insert_eq_of_mem hx]
  obtain ⟨π, hπA, -, hK'i⟩ := hK.exists_continuousAffineMap_preimage_nonempty_interior ⟨x, hx⟩
  have hπK : ∀ z ∈ K, π z = z := fun z hz ↦ hπA (subset_affineSpan (k := ℝ) K hz)
  set K' := π ⁻¹' K with hK'
  have hK'c : IsClosed K' := hKc.preimage π.continuous
  have hK'conv : Convex ℝ K' := hK.affine_preimage π.toAffineMap
  have hxK' : x ∈ K' := by rwa [hK', mem_preimage, hπK x hx]
  have hfx : ContDiffWithinAt ℝ n f K (π x) := by
    rw [hπK x hx]
    exact hf
  have hf' : ContDiffWithinAt ℝ n (f ∘ π) K' x :=
    hfx.comp x π.contDiff.contDiffWithinAt (fun y hy ↦ hy)
  obtain ⟨g, hg, hgx⟩ := hf'.exists_contDiffAt_of_convex hK'conv hK'c hK'i hxK'
  refine ⟨g, ?_, hgx⟩
  have hKK' : K ⊆ K' := fun y hy ↦ by rw [hK', mem_preimage, hπK y hy]; exact hy
  filter_upwards [nhdsWithin_mono x hKK' hg, self_mem_nhdsWithin] with y hy hyK
  rw [← hy, Function.comp_apply, hπK y hyK]

/-- The extension criterion depends only on the punctured germ. It suffices that `S` agree
with a closed convex set in a punctured neighbourhood of the point. -/
lemma Convex.contDiffWithinAt_iff_exists_contDiffAt_of_eventuallyEq {S : Set E}
    (hK : Convex ℝ K) (hKc : IsClosed K) (hSK : S =ᶠ[𝓝[≠] x] K) :
    ContDiffWithinAt ℝ n f S x ↔ ∃ g, f =ᶠ[𝓝[insert x S] x] g ∧ ContDiffAt ℝ n g x := by
  have he := eventuallyEqSet_insert hSK
  rw [← contDiffWithinAt_insert_self, contDiffWithinAt_congr_set he,
    contDiffWithinAt_insert_self, nhdsWithin_eq_iff_eventuallyEqSet.mpr he]
  exact hK.contDiffWithinAt_iff_exists_contDiffAt hKc

end Convex
