/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Data.Int.Log
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# A Whitney partition of unity

The complement of a nonempty closed set `K` of `ι → ℝ` (`ι` finite, sup norm) carries a smooth
partition of unity `(χ i)` indexed by dyadic cubes, with the scaling of Whitney's decomposition:

## i. Overview

* `χ i` is smooth on the whole space, nonnegative, and its support avoids `K`;
* a point `x ∉ K` lies in the support of at most `N` of the `χ i` (`N` depends on `#ι` only),
  and only finitely many `χ i` are nonzero near `x`;
* the support of `χ i` lies within `5 * infDist x K` of a point `a i ∈ K`, and `infDist · K` is
  comparable on it to the side `ρ i` of the cube;
* `‖D^m χ i (x)‖ ≤ C_m * infDist x K ^ (-m)`.

These are the properties Whitney's extension theorem uses. The cubes have side `2 ^ (-j)` and
centres in `2 ^ (-j) ℤ^ι`; a cube is kept when its centre lies at distance between `3/2` and
`9/2` sides from `K`, and its bump is a rescaled `ContDiffBump` equal to one on the half-size cube.
Normalizing the sum of the bumps costs the derivatives of `t ↦ t⁻¹` on the compact interval
`[1, N]`, by the Faà di Bruno bound `norm_iteratedFDerivWithin_comp_le`.

## ii. Key results

* `exists_finset_dyadic_index`: the dyadic indices at bounded scale near a point form a finite set
  of bounded size.
* `norm_iteratedFDeriv_comp_smul_sub_le`: derivatives of a rescaled map.
* `exists_whitney_partitionOfUnity`: the partition of unity.

## iii. Table of contents

- A. A Whitney partition of unity

## iv. References

* H. Whitney, *Analytic extensions of differentiable functions defined in closed sets*,
  Trans. Amer. Math. Soc. 36 (1934), 63–89.
* E. M. Stein, *Singular integrals and differentiability properties of functions*, Princeton
  University Press, 1970, chapter VI.
-/

/-!
## A. A Whitney partition of unity
-/

public section

open Set Filter Metric Topology
open scoped ContDiff Nat

variable {ι : Type*} [Fintype ι]

/-- The dyadic indices `(j, k)` with `j₁ ≤ j ≤ j₂` and `‖2 ^ j • y - k‖ ≤ R` (sup norm) lie in a
finite set with at most `(j₂ + 1 - j₁).toNat * (2 * R + 1) ^ #ι` elements. -/
lemma exists_finset_dyadic_index (y : ι → ℝ) (j₁ j₂ : ℤ) (R : ℕ) :
    ∃ s : Finset (ℤ × (ι → ℤ)), s.card ≤ (j₂ + 1 - j₁).toNat * (2 * R + 1) ^ Fintype.card ι ∧
      ∀ j k, j₁ ≤ j → j ≤ j₂ → ‖(2 : ℝ) ^ j • y - (fun l ↦ (k l : ℝ))‖ ≤ R → (j, k) ∈ s := by
  classical
  refine ⟨(Finset.Icc j₁ j₂).biUnion fun j ↦ {j} ×ˢ Fintype.piFinset fun l ↦
    Finset.Icc (⌊(2 : ℝ) ^ j * y l⌋ - R) (⌊(2 : ℝ) ^ j * y l⌋ + R), ?_, ?_⟩
  · refine Finset.card_biUnion_le.trans (le_of_eq ?_)
    calc ∑ j ∈ Finset.Icc j₁ j₂, ({j} ×ˢ Fintype.piFinset fun l ↦
          Finset.Icc (⌊(2 : ℝ) ^ j * y l⌋ - R) (⌊(2 : ℝ) ^ j * y l⌋ + R)).card
        = ∑ _j ∈ Finset.Icc j₁ j₂, (2 * R + 1) ^ Fintype.card ι := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.card_product, Finset.card_singleton, one_mul, Fintype.card_piFinset]
          calc ∏ l, (Finset.Icc (⌊(2 : ℝ) ^ j * y l⌋ - R) (⌊(2 : ℝ) ^ j * y l⌋ + R)).card
              = ∏ _l : ι, (2 * R + 1) :=
                Finset.prod_congr rfl fun l _ ↦ by rw [Int.card_Icc]; omega
            _ = (2 * R + 1) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
      _ = (j₂ + 1 - j₁).toNat * (2 * R + 1) ^ Fintype.card ι := by
          rw [Finset.sum_const, Int.card_Icc, smul_eq_mul]
  · intro j k hj₁ hj₂ hk
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_Icc.2 ⟨hj₁, hj₂⟩, Finset.mem_product.2
      ⟨Finset.mem_singleton_self j, Fintype.mem_piFinset.2 fun l ↦ ?_⟩⟩
    have hl : |(2 : ℝ) ^ j * y l - k l| ≤ R := by
      simpa [Real.norm_eq_abs] using
        (norm_le_pi_norm ((2 : ℝ) ^ j • y - fun l ↦ (k l : ℝ)) l).trans hk
    rw [abs_le] at hl
    obtain ⟨hl1, hl2⟩ := hl
    rw [Finset.mem_Icc]
    constructor
    · have h1 := Int.floor_le ((2 : ℝ) ^ j * y l)
      have h2 : ((⌊(2 : ℝ) ^ j * y l⌋ : ℤ) : ℝ) - R ≤ k l := by linarith
      exact_mod_cast h2
    · have h1 := Int.lt_floor_add_one ((2 : ℝ) ^ j * y l)
      have h2 : (k l : ℝ) < ((⌊(2 : ℝ) ^ j * y l⌋ : ℤ) : ℝ) + R + 1 := by linarith
      exact Int.lt_add_one_iff.1 (by exact_mod_cast h2)

/-- The derivatives of `x ↦ θ (c • x - v)` are those of `θ`, scaled by `|c| ^ m`. -/
lemma norm_iteratedFDeriv_comp_smul_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : E → F}
    (hθ : ContDiff ℝ ∞ θ) (c : ℝ) (v : E) (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m (fun x ↦ θ (c • x - v)) x‖ ≤
      ‖iteratedFDeriv ℝ m θ (c • x - v)‖ * |c| ^ m := by
  let L : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ |c| := (norm_smul_le c (ContinuousLinearMap.id ℝ E)).trans (by
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg c) ContinuousLinearMap.norm_id_le)
  have hfun : (fun x ↦ θ (c • x - v)) = (fun z ↦ θ (z - v)) ∘ L := funext fun x ↦ by simp [L]
  rw [hfun, L.iteratedFDeriv_comp_right (f := fun z ↦ θ (z - v))
    (hθ.comp (contDiff_id.sub contDiff_const)) x (mod_cast le_top)]
  calc ‖(iteratedFDeriv ℝ m (fun z ↦ θ (z - v)) (L x)).compContinuousLinearMap fun _ ↦ L‖
      ≤ ‖iteratedFDeriv ℝ m (fun z ↦ θ (z - v)) (L x)‖ * ∏ _i : Fin m, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ m θ (c • x - v)‖ * |c| ^ m := by
        rw [iteratedFDeriv_comp_sub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        gcongr
        simp [L]

/-- **Whitney's partition of unity.** The complement of a nonempty closed set `K ⊆ ι → ℝ` carries a
locally finite smooth partition of unity, at most `N` of whose functions are nonzero near a point,
each supported within `5 * infDist x K` of a point of `K` where `infDist · K` is comparable to a
scale `ρ i`, whose `m`-th derivatives at `x ∉ K` are `O(infDist x K ^ (-m))`. -/
lemma exists_whitney_partitionOfUnity {K : Set (ι → ℝ)} (hK : IsClosed K) (hne : K.Nonempty) :
    ∃ (J : Set (ℤ × (ι → ℤ))) (χ : J → (ι → ℝ) → ℝ) (a : J → ι → ℝ) (ρ : J → ℝ) (N : ℕ),
      (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i x, 0 ≤ χ i x) ∧ (∀ i, a i ∈ K) ∧ (∀ i, 0 < ρ i) ∧
      (∀ i, ∀ x ∈ tsupport (χ i), x ∉ K ∧ dist x (a i) ≤ 5 * infDist x K ∧
        ρ i ≤ 2 * infDist x K ∧ infDist x K ≤ 6 * ρ i) ∧
      (∀ x ∉ K, ∃ V ∈ 𝓝 x, ∃ s : Finset J, ∀ y ∈ V, ∀ i ∉ s, χ i y = 0) ∧
      (∀ x, ∃ s : Finset J, s.card ≤ N ∧ ∀ i, x ∈ tsupport (χ i) → i ∈ s) ∧
      (∀ x ∉ K, ∑ᶠ i, χ i x = 1) ∧
      ∀ m : ℕ, ∃ C, ∀ i, ∀ x ∉ K, ‖iteratedFDeriv ℝ m (χ i) x‖ ≤ C * (infDist x K)⁻¹ ^ m := by
  classical
  have hlog₁ : ∀ {α : ℝ} {j : ℤ}, 0 < α → α ≤ 2 ^ j → Int.log 2 α ≤ j := fun {α j} hα h ↦
    (zpow_le_zpow_iff_right₀ one_lt_two).1
      ((by exact_mod_cast Int.zpow_log_le_self one_lt_two hα :
        (2 : ℝ) ^ Int.log 2 α ≤ α).trans h)
  have hlog₂ : ∀ {β : ℝ} {j : ℤ}, 0 < β → (2 : ℝ) ^ j ≤ β → j ≤ Int.log 2 β := fun hβ h ↦
    (Int.zpow_le_iff_le_log one_lt_two hβ).1 (by exact_mod_cast h)
  have hpos : ∀ x, x ∉ K → 0 < infDist x K := fun x hx ↦ (hK.notMem_iff_infDist_pos hne).1 hx
  have hlip : ∀ x y : ι → ℝ, infDist x K ≤ infDist y K + dist x y := fun x y ↦
    infDist_le_infDist_add_dist
  -- The bump: one on the cube of half side, zero off the cube of side one.
  let θ : ContDiffBump (0 : ι → ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hθ : ContDiff ℝ ∞ θ := θ.contDiff
  choose Cθ' hCθ' using fun m : ℕ ↦ (hθ.continuous_iteratedFDeriv (m := m)
    (mod_cast le_top)).bounded_above_of_compact_support (θ.hasCompactSupport.iteratedFDeriv m)
  set Cθ : ℕ → ℝ := fun m ↦ |Cθ' m| with hCθdef
  have hCθ : ∀ m y, ‖iteratedFDeriv ℝ m θ y‖ ≤ Cθ m := fun m y ↦
    (hCθ' m y).trans (le_abs_self _)
  have hCθ0 : ∀ m, 0 ≤ Cθ m := fun m ↦ abs_nonneg _
  -- Dyadic cubes, admissible ones, and their bumps.
  set κ : (ι → ℤ) → ι → ℝ := fun k l ↦ (k l : ℝ) with hκ
  set ctr : ℤ × (ι → ℤ) → ι → ℝ := fun i ↦ ((2 : ℝ) ^ i.1)⁻¹ • κ i.2 with hctr
  set J : Set (ℤ × (ι → ℤ)) := {i | 3 / 2 ≤ (2 : ℝ) ^ i.1 * infDist (ctr i) K ∧
    (2 : ℝ) ^ i.1 * infDist (ctr i) K ≤ 9 / 2} with hJ
  set ψ : ℤ × (ι → ℤ) → (ι → ℝ) → ℝ := fun i x ↦ θ ((2 : ℝ) ^ i.1 • x - κ i.2) with hψ
  have hψs : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i ↦
    hθ.comp (by fun_prop : ContDiff ℝ ∞ fun x : ι → ℝ ↦ (2 : ℝ) ^ i.1 • x - κ i.2)
  have hψ0 : ∀ i x, 0 ≤ ψ i x := fun i x ↦ θ.nonneg
  have hψ1 : ∀ i x, ψ i x ≤ 1 := fun i x ↦ θ.le_one
  have hψsupp : ∀ i x, x ∈ tsupport (ψ i) → ‖(2 : ℝ) ^ i.1 • x - κ i.2‖ ≤ 1 := by
    intro i x hx
    have h := tsupport_comp_subset_preimage (θ : (ι → ℝ) → ℝ)
      (f := fun x ↦ (2 : ℝ) ^ i.1 • x - κ i.2) (by fun_prop) hx
    rw [mem_preimage, θ.tsupport_eq, mem_closedBall_zero_iff] at h
    exact h
  have hctr_eq : ∀ i x, (2 : ℝ) ^ i.1 * dist x (ctr i) = ‖(2 : ℝ) ^ i.1 • x - κ i.2‖ := by
    intro i x
    have hs : (0 : ℝ) < 2 ^ i.1 := by positivity
    have h : (2 : ℝ) ^ i.1 • (x - ctr i) = (2 : ℝ) ^ i.1 • x - κ i.2 := by
      rw [smul_sub]
      congr 1
      exact smul_inv_smul₀ hs.ne' (κ i.2)
    rw [← h, norm_smul, Real.norm_of_nonneg hs.le, dist_eq_norm]
  -- On the support of an admissible bump, the scale is comparable to the distance to `K`.
  have hscale : ∀ i ∈ J, ∀ x, ‖(2 : ℝ) ^ i.1 • x - κ i.2‖ ≤ 1 →
      1 / 2 ≤ (2 : ℝ) ^ i.1 * infDist x K ∧ (2 : ℝ) ^ i.1 * infDist x K ≤ 11 / 2 := by
    intro i hi x h
    have hs : (0 : ℝ) < 2 ^ i.1 := by positivity
    have h1 : (2 : ℝ) ^ i.1 * dist x (ctr i) ≤ 1 := (hctr_eq i x).trans_le h
    have h2 := mul_le_mul_of_nonneg_left (hlip x (ctr i)) hs.le
    have h3 := mul_le_mul_of_nonneg_left (hlip (ctr i) x) hs.le
    rw [mul_add] at h2 h3
    rw [dist_comm] at h3
    obtain ⟨hJ1, hJ2⟩ := hi
    constructor <;> linarith
  have hnotK : ∀ i ∈ J, ∀ x, ‖(2 : ℝ) ^ i.1 • x - κ i.2‖ ≤ 1 → x ∉ K := by
    intro i hi x h hxK
    have h1 := (hscale i hi x h).1
    rw [infDist_zero_of_mem hxK, mul_zero] at h1
    norm_num at h1
  choose a ha hda using fun i : ℤ × (ι → ℤ) ↦ hK.exists_infDist_eq_dist hne (ctr i)
  have hdist_a : ∀ i ∈ J, ∀ x, ‖(2 : ℝ) ^ i.1 • x - κ i.2‖ ≤ 1 →
      dist x (a i) ≤ 5 * infDist x K := by
    intro i hi x h
    have hs : (0 : ℝ) < 2 ^ i.1 := by positivity
    have h1 : (2 : ℝ) ^ i.1 * dist x (ctr i) ≤ 1 := (hctr_eq i x).trans_le h
    have h4 := (hscale i hi x h).1
    have h5 := hlip (ctr i) x
    rw [dist_comm] at h5
    have h6 : dist x (a i) ≤ dist x (ctr i) + dist (ctr i) (a i) := dist_triangle _ _ _
    rw [← hda i] at h6
    have h7 : dist x (ctr i) ≤ 2 * infDist x K := by
      by_contra hc
      rw [not_le] at hc
      nlinarith [mul_lt_mul_of_pos_left hc hs]
    linarith
  -- Every point off `K` is in the half-size cube of an admissible bump.
  have hcover : ∀ x, x ∉ K → ∃ i : J, ψ i x = 1 := by
    intro x hx
    have hdx := hpos x hx
    set j := Int.log 2 (4 / infDist x K) with hj
    have hj1 : (2 : ℝ) ^ j ≤ 4 / infDist x K := by
      exact_mod_cast Int.zpow_log_le_self one_lt_two (div_pos (by norm_num) hdx)
    have hj2 : 4 / infDist x K < (2 : ℝ) ^ (j + 1) := by
      exact_mod_cast Int.lt_zpow_succ_log_self one_lt_two (4 / infDist x K)
    have hs : (0 : ℝ) < 2 ^ j := by positivity
    rw [zpow_add_one₀ two_ne_zero, div_lt_iff₀ hdx] at hj2
    rw [le_div_iff₀ hdx] at hj1
    let k : ι → ℤ := fun l ↦ round ((2 : ℝ) ^ j * x l)
    have hk : ‖(2 : ℝ) ^ j • x - κ k‖ ≤ 1 / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun l ↦ ?_
      rw [Real.norm_eq_abs]
      simpa [hκ, k] using abs_sub_round ((2 : ℝ) ^ j * x l)
    have h1 : (2 : ℝ) ^ j * dist x (ctr (j, k)) ≤ 1 / 2 := (hctr_eq (j, k) x).trans_le hk
    have h2 := mul_le_mul_of_nonneg_left (hlip x (ctr (j, k))) hs.le
    have h3 := mul_le_mul_of_nonneg_left (hlip (ctr (j, k)) x) hs.le
    rw [mul_add] at h2 h3
    rw [dist_comm] at h3
    have hjk : (j, k) ∈ J := by
      rw [hJ, Set.mem_ofPred_eq]
      dsimp only
      constructor <;> linarith
    exact ⟨⟨(j, k), hjk⟩, θ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hk)⟩
  -- At most `5 * 3 ^ #ι` admissible bumps are nonzero at a point.
  have hoverlap : ∀ x, ∃ s : Finset (ℤ × (ι → ℤ)), s.card ≤ 5 * 3 ^ Fintype.card ι ∧
      ∀ i ∈ J, x ∈ tsupport (ψ i) → i ∈ s := by
    intro x
    by_cases hx : x ∈ K
    · exact ⟨∅, by simp, fun i hi hxi ↦ absurd hx (hnotK i hi x (hψsupp i x hxi))⟩
    have hdx := hpos x hx
    set j₁ := Int.log 2 (1 / (2 * infDist x K)) with hj₁
    obtain ⟨s, hs, hmem⟩ := exists_finset_dyadic_index x j₁ (j₁ + 4) 1
    have hcard : (j₁ + 4 + 1 - j₁).toNat = 5 := by omega
    refine ⟨s, by simpa [hcard] using hs, fun i hi hxi ↦ ?_⟩
    have hsupp := hψsupp i x hxi
    obtain ⟨h1, h2⟩ := hscale i hi x hsupp
    have hs0 : (0 : ℝ) < 2 ^ i.1 := by positivity
    refine hmem i.1 i.2 (hlog₁ (div_pos one_pos (mul_pos two_pos hdx)) ?_) ?_
      (by exact_mod_cast hsupp)
    · rw [div_le_iff₀ (mul_pos two_pos hdx)]
      linarith
    · have hj : 1 / (2 * infDist x K) < (2 : ℝ) ^ (j₁ + 1) := by
        exact_mod_cast Int.lt_zpow_succ_log_self one_lt_two (1 / (2 * infDist x K))
      have he : j₁ + 5 = (j₁ + 1) + ((4 : ℕ) : ℤ) := by push_cast; ring
      have hlt : (2 : ℝ) ^ i.1 < 2 ^ (j₁ + 5) := by
        calc (2 : ℝ) ^ i.1 ≤ 11 * (1 / (2 * infDist x K)) := by
              rw [← mul_div_assoc, le_div_iff₀ (mul_pos two_pos hdx)]
              linarith
          _ < 11 * 2 ^ (j₁ + 1) := by gcongr
          _ ≤ 2 ^ 4 * 2 ^ (j₁ + 1) := by gcongr; norm_num
          _ = 2 ^ (j₁ + 5) := by
              rw [he, zpow_add₀ two_ne_zero (j₁ + 1) ((4 : ℕ) : ℤ), zpow_natCast, mul_comm]
      have := (zpow_lt_zpow_iff_right₀ one_lt_two).1 hlt
      omega
  -- Near a point off `K`, finitely many admissible bumps are nonzero.
  have hlocfin : ∀ x, x ∉ K → ∃ s : Finset (ℤ × (ι → ℤ)),
      ∀ y ∈ ball x (infDist x K / 2), ∀ i ∈ J, y ∈ tsupport (ψ i) → i ∈ s := by
    intro x hx
    have hdx := hpos x hx
    obtain ⟨s, -, hmem⟩ := exists_finset_dyadic_index x (Int.log 2 (1 / (3 * infDist x K)))
      (Int.log 2 (11 / infDist x K)) 7
    refine ⟨s, fun y hy i hi hyi ↦ ?_⟩
    have hsupp := hψsupp i y hyi
    obtain ⟨h1, h2⟩ := hscale i hi y hsupp
    have hs0 : (0 : ℝ) < 2 ^ i.1 := by positivity
    have hxy : dist y x < infDist x K / 2 := hy
    have hdy1 := hlip y x
    have hdy2 := hlip x y
    rw [dist_comm] at hdy2
    have h3 := mul_le_mul_of_nonneg_left hdy1 hs0.le
    have h4 := mul_le_mul_of_nonneg_left hdy2 hs0.le
    have h5 := mul_lt_mul_of_pos_left hxy hs0
    rw [mul_add] at h3 h4
    refine hmem i.1 i.2 (hlog₁ (div_pos one_pos (mul_pos three_pos hdx)) ?_)
      (hlog₂ (div_pos (by norm_num) hdx) ?_) ?_
    · rw [div_le_iff₀ (mul_pos three_pos hdx)]
      linarith
    · rw [le_div_iff₀ hdx]
      linarith
    · calc ‖(2 : ℝ) ^ i.1 • x - κ i.2‖
          = ‖((2 : ℝ) ^ i.1 • y - κ i.2) + (2 : ℝ) ^ i.1 • (x - y)‖ := by
            congr 1
            rw [smul_sub]
            abel
        _ ≤ ‖(2 : ℝ) ^ i.1 • y - κ i.2‖ + (2 : ℝ) ^ i.1 * dist y x := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg hs0.le, ← dist_eq_norm x y, dist_comm x y]
        _ ≤ ((7 : ℕ) : ℝ) := by push_cast; linarith
  -- The sum of the admissible bumps.
  set S : (ι → ℝ) → ℝ := fun x ↦ ∑ᶠ i : J, ψ i x with hS
  have hSloc : ∀ x, x ∉ K → ∃ s : Finset J,
      ∀ y ∈ ball x (infDist x K / 2), ∀ i : J, i ∉ s → ψ i y = 0 := by
    intro x hx
    obtain ⟨s, hs⟩ := hlocfin x hx
    refine ⟨s.subtype (· ∈ J), fun y hy i hi ↦ ?_⟩
    by_contra h
    exact hi (Finset.mem_subtype.2 (hs y hy i i.2 (subset_tsupport _ h)))
  have hSover : ∀ x, ∃ s : Finset J, s.card ≤ 5 * 3 ^ Fintype.card ι ∧
      ∀ i : J, x ∈ tsupport (ψ i) → i ∈ s := by
    intro x
    obtain ⟨s, hs, hmem⟩ := hoverlap x
    exact ⟨s.subtype (· ∈ J), (Finset.card_subtype _ _).trans_le
      ((Finset.card_filter_le _ _).trans hs), fun i hi ↦ Finset.mem_subtype.2 (hmem i i.2 hi)⟩
  set N : ℕ := 5 * 3 ^ Fintype.card ι with hN
  have hSeq : ∀ x, x ∉ K → ∃ s : Finset J, ∀ᶠ y in 𝓝 x, S y = ∑ i ∈ s, ψ i y ∧
      ∀ i : J, i ∉ s → ψ i y = 0 := by
    intro x hx
    obtain ⟨s, hs⟩ := hSloc x hx
    refine ⟨s, Filter.mem_of_superset (ball_mem_nhds x (half_pos (hpos x hx)))
      fun y hy ↦ ⟨?_, hs y hy⟩⟩
    simp only [hS]
    exact finsum_eq_sum_of_support_subset _ fun i hi ↦ by
      by_contra h
      exact hi (hs y hy i h)
  have hScd : ∀ x, x ∉ K → ContDiffAt ℝ ∞ S x := by
    intro x hx
    obtain ⟨s, hs⟩ := hSeq x hx
    have hsum : ContDiff ℝ ∞ fun y ↦ ∑ i ∈ s, ψ i y := ContDiff.sum fun i _ ↦ hψs i
    exact hsum.contDiffAt.congr_of_eventuallyEq (hs.mono fun y hy ↦ hy.1)
  have hS1 : ∀ x, x ∉ K → 1 ≤ S x := by
    intro x hx
    obtain ⟨i, h1⟩ := hcover x hx
    obtain ⟨s, hs⟩ := hSeq x hx
    obtain ⟨-, hzero⟩ := hs.self_of_nhds
    have hfin : (Function.support fun i : J ↦ ψ i x).Finite :=
      (s.finite_toSet).subset fun i hi' ↦ by
        by_contra h
        exact hi' (hzero i h)
    simp only [hS]
    calc (1 : ℝ) = ψ i x := h1.symm
      _ ≤ ∑ᶠ i : J, ψ i x := single_le_finsum (f := fun i : J ↦ ψ i x) i hfin
          fun i ↦ hψ0 i x
  have hSN : ∀ x, S x ≤ N := by
    intro x
    obtain ⟨s, hs, hmem⟩ := hSover x
    calc S x = ∑ i ∈ s, ψ i x := by
          simp only [hS]
          exact finsum_eq_sum_of_support_subset _ fun i hi ↦ hmem i (subset_tsupport _ hi)
      _ ≤ s.card • (1 : ℝ) := Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hψ1 i x
      _ ≤ N := by
          rw [nsmul_eq_mul, mul_one]
          exact_mod_cast hs
  -- Derivatives of the bumps and of their sum.
  have hψderiv : ∀ (m : ℕ) (i : ℤ × (ι → ℤ)), i ∈ J → ∀ x, x ∉ K →
      ‖iteratedFDeriv ℝ m (ψ i) x‖ ≤ Cθ m * (11 / 2) ^ m * (infDist x K)⁻¹ ^ m := by
    intro m i hi x hx
    have hdx := hpos x hx
    have hCm := hCθ0 m
    by_cases hxi : x ∈ tsupport (ψ i)
    · obtain ⟨-, h2⟩ := hscale i hi x (hψsupp i x hxi)
      have hs0 : (0 : ℝ) < 2 ^ i.1 := by positivity
      calc ‖iteratedFDeriv ℝ m (ψ i) x‖
          ≤ ‖iteratedFDeriv ℝ m θ ((2 : ℝ) ^ i.1 • x - κ i.2)‖ * |(2 : ℝ) ^ i.1| ^ m :=
            norm_iteratedFDeriv_comp_smul_sub_le hθ _ _ m x
        _ ≤ Cθ m * (11 / 2 * (infDist x K)⁻¹) ^ m := by
            gcongr
            · exact hCθ m _
            · rw [abs_of_pos hs0, ← div_eq_mul_inv, le_div_iff₀ hdx]
              exact h2
        _ = Cθ m * (11 / 2) ^ m * (infDist x K)⁻¹ ^ m := by ring
    · rw [Function.notMem_support.1 fun h ↦ hxi (support_iteratedFDeriv_subset m h), norm_zero]
      exact mul_nonneg (mul_nonneg hCm (pow_nonneg (by norm_num) m))
        (pow_nonneg (inv_nonneg.2 infDist_nonneg) m)
  have hSderiv : ∀ (m : ℕ) x, x ∉ K →
      ‖iteratedFDeriv ℝ m S x‖ ≤ N * (Cθ m * (11 / 2) ^ m) * (infDist x K)⁻¹ ^ m := by
    intro m x hx
    obtain ⟨s, hs⟩ := hSeq x hx
    obtain ⟨s', hs', hmem⟩ := hSover x
    have heq : S =ᶠ[𝓝 x] fun y ↦ ∑ i ∈ s, ψ i y := hs.mono fun y hy ↦ hy.1
    rw [(heq.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply (f := fun (i : J) ↦ ψ i)
        fun i _ ↦ ((hψs i).of_le (mod_cast le_top)).contDiffAt]
    calc ‖∑ i ∈ s, iteratedFDeriv ℝ m (ψ i) x‖
        ≤ ∑ i ∈ s, ‖iteratedFDeriv ℝ m (ψ i) x‖ := norm_sum_le _ _
      _ = ∑ i ∈ s.filter (fun i : J ↦ x ∈ tsupport (ψ i)), ‖iteratedFDeriv ℝ m (ψ i) x‖ := by
          refine (Finset.sum_filter_of_ne fun i _ h ↦ ?_).symm
          by_contra hxi
          exact h (by rw [Function.notMem_support.1 fun h' ↦ hxi
            (support_iteratedFDeriv_subset m h'), norm_zero])
      _ ≤ (s.filter fun i : J ↦ x ∈ tsupport (ψ i)).card •
            (Cθ m * (11 / 2) ^ m * (infDist x K)⁻¹ ^ m) :=
          Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hψderiv m i.1 i.2 x hx
      _ ≤ N * (Cθ m * (11 / 2) ^ m) * (infDist x K)⁻¹ ^ m := by
          have hA : 0 ≤ Cθ m * (11 / 2) ^ m * (infDist x K)⁻¹ ^ m :=
            mul_nonneg (mul_nonneg (hCθ0 m) (pow_nonneg (by norm_num) m))
              (pow_nonneg (inv_nonneg.2 infDist_nonneg) m)
          rw [nsmul_eq_mul, mul_assoc (N : ℝ)]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card fun i hi ↦
            hmem i (Finset.mem_filter.1 hi).2).trans hs') hA
  -- Derivatives of `1 / S`, by Faà di Bruno on the compact range `[1, N]`.
  have hinvC : ∀ i : ℕ, ∃ C, ∀ t ∈ Icc (1 : ℝ) N,
      ‖iteratedFDerivWithin ℝ i (fun t : ℝ ↦ t⁻¹) (Ioi (1 / 2)) t‖ ≤ C := fun i ↦
    isCompact_Icc.exists_bound_of_continuousOn
      (((ContDiffOn.mono (contDiffOn_inv (𝕜 := ℝ)) fun t (ht : t ∈ Ioi (1 / 2 : ℝ)) ↦
        ne_of_gt (lt_trans (by norm_num) ht)).continuousOn_iteratedFDerivWithin
          (mod_cast le_top) isOpen_Ioi.uniqueDiffOn).mono fun t ht ↦
            lt_of_lt_of_le (by norm_num) ht.1)
  choose Ci hCi using hinvC
  have hΩ : IsOpen Kᶜ := hK.isOpen_compl
  have hSon : ContDiffOn ℝ ∞ S Kᶜ := fun x hx ↦ (hScd x hx).contDiffWithinAt
  have hSinv : ∀ m : ℕ, ∃ C, ∀ x, x ∉ K →
      ‖iteratedFDeriv ℝ m (fun y ↦ (S y)⁻¹) x‖ ≤ C * (infDist x K)⁻¹ ^ m := by
    intro m
    set B : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), N * (Cθ i * (11 / 2) ^ i) with hB
    have hBS : ∀ i ≤ m, (N : ℝ) * (Cθ i * (11 / 2) ^ i) ≤ B := fun i hi ↦ by
      have := Finset.single_le_sum (f := fun i ↦ (N : ℝ) * (Cθ i * (11 / 2) ^ i))
        (fun j _ ↦ by have := hCθ0 j; positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      linarith
    have hB1 : 1 ≤ B := by
      have : 0 ≤ ∑ i ∈ Finset.range (m + 1), (N : ℝ) * (Cθ i * (11 / 2) ^ i) :=
        Finset.sum_nonneg fun j _ ↦ by have := hCθ0 j; positivity
      linarith
    refine ⟨m ! * (∑ i ∈ Finset.range (m + 1), |Ci i|) * B ^ m, fun x hx ↦ ?_⟩
    have hdx := hpos x hx
    have h := norm_iteratedFDerivWithin_comp_le (g := fun t : ℝ ↦ t⁻¹) (f := S) (n := m)
      (s := Kᶜ) (t := Ioi (1 / 2)) (N := ∞)
      (ContDiffOn.mono (contDiffOn_inv (𝕜 := ℝ)) fun t (ht : t ∈ Ioi (1 / 2 : ℝ)) ↦
        ne_of_gt (lt_trans (by norm_num) ht))
      hSon (mod_cast le_top) isOpen_Ioi.uniqueDiffOn hΩ.uniqueDiffOn
      (fun y hy ↦ (lt_of_lt_of_le (by norm_num) (hS1 y hy) : (1 / 2 : ℝ) < S y)) hx
      (C := ∑ i ∈ Finset.range (m + 1), |Ci i|) (D := B * (infDist x K)⁻¹)
      (fun i hi ↦ (hCi i (S x) ⟨hS1 x hx, hSN x⟩).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i ↦ |Ci i|) (fun j _ ↦ abs_nonneg _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))))
      (fun i hi1 hi ↦ by
        rw [iteratedFDerivWithin_of_isOpen i hΩ hx]
        refine (hSderiv i x hx).trans ?_
        rw [mul_pow]
        gcongr
        exact (hBS i hi).trans (le_self_pow₀ hB1 (by omega)))
    rw [iteratedFDerivWithin_of_isOpen m hΩ hx] at h
    calc ‖iteratedFDeriv ℝ m (fun y ↦ (S y)⁻¹) x‖
        ≤ m ! * (∑ i ∈ Finset.range (m + 1), |Ci i|) * (B * (infDist x K)⁻¹) ^ m := h
      _ = m ! * (∑ i ∈ Finset.range (m + 1), |Ci i|) * B ^ m * (infDist x K)⁻¹ ^ m := by
          rw [mul_pow, ← mul_assoc]
  choose CS hCS using hSinv
  -- The partition of unity.
  set χ : J → (ι → ℝ) → ℝ := fun i x ↦ ψ i x * (S x)⁻¹ with hχ
  have hχsupp : ∀ i : J, tsupport (χ i) ⊆ tsupport (ψ i) := fun i ↦ tsupport_mul_subset_left
  refine ⟨J, χ, fun i ↦ a i, fun i ↦ ((2 : ℝ) ^ i.1.1)⁻¹, N, fun i ↦ ?_, fun i x ↦ ?_,
    fun i ↦ ha i, fun i ↦ by positivity, fun i x hx ↦ ?_,
    fun x hx ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun m ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : x ∈ K
    · have hxi : x ∉ tsupport (ψ i) := fun h ↦ hnotK i i.2 x (hψsupp i x h) hx
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 hxi).mono fun y hy ↦ by simp [hχ, hy])
    · exact (hψs i).contDiffAt.mul ((hScd x hx).inv (lt_of_lt_of_le one_pos (hS1 x hx)).ne')
  · exact mul_nonneg (hψ0 i x) (inv_nonneg.2 (finsum_nonneg fun j ↦ hψ0 j x))
  · have hxψ := hψsupp i x (hχsupp i hx)
    obtain ⟨h1, h2⟩ := hscale i i.2 x hxψ
    have hs0 : (0 : ℝ) < 2 ^ i.1.1 := by positivity
    refine ⟨hnotK i i.2 x hxψ, hdist_a i i.2 x hxψ, ?_, ?_⟩
    · rw [inv_le_iff_one_le_mul₀ hs0]
      linarith
    · rw [← div_eq_mul_inv, le_div_iff₀ hs0]
      linarith
  · obtain ⟨s, hs⟩ := hSloc x hx
    exact ⟨ball x (infDist x K / 2), ball_mem_nhds x (half_pos (hpos x hx)), s, fun y hy i hi ↦ by
      simp [hχ, hs y hy i hi]⟩
  · obtain ⟨s, hs, hmem⟩ := hSover x
    exact ⟨s, hs, fun i hi ↦ hmem i (hχsupp i hi)⟩
  · have h1 := hS1 x hx
    simp only [hS] at h1
    simp only [hχ, hS]
    rw [← finsum_mul]
    exact mul_inv_cancel₀ (lt_of_lt_of_le one_pos h1).ne'
  · refine ⟨∑ l ∈ Finset.range (m + 1), m.choose l * (Cθ l * (11 / 2) ^ l) * |CS (m - l)|,
      fun i x hx ↦ ?_⟩
    have hdx := hpos x hx
    have hSinvon : ContDiffOn ℝ ∞ (fun y ↦ (S y)⁻¹) Kᶜ := fun y hy ↦
      ((hScd y hy).inv (lt_of_lt_of_le one_pos (hS1 y hy)).ne').contDiffWithinAt
    have h := norm_iteratedFDerivWithin_mul_le (f := ψ i) (g := fun y ↦ (S y)⁻¹)
      (hψs i).contDiffOn hSinvon hΩ.uniqueDiffOn hx (n := m) (mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen m hΩ hx] at h
    refine h.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hlm : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hpow : (infDist x K)⁻¹ ^ l * (infDist x K)⁻¹ ^ (m - l) = (infDist x K)⁻¹ ^ m := by
      rw [← pow_add, Nat.add_sub_cancel' hlm]
    have hC0 := hCθ0 l
    rw [iteratedFDerivWithin_of_isOpen l hΩ hx, iteratedFDerivWithin_of_isOpen (m - l) hΩ hx]
    calc (m.choose l : ℝ) * ‖iteratedFDeriv ℝ l (ψ i) x‖ *
          ‖iteratedFDeriv ℝ (m - l) (fun y ↦ (S y)⁻¹) x‖
        ≤ m.choose l * (Cθ l * (11 / 2) ^ l * (infDist x K)⁻¹ ^ l) *
            (|CS (m - l)| * (infDist x K)⁻¹ ^ (m - l)) := by
          gcongr
          · exact hψderiv l i.1 i.2 x hx
          · exact (hCS (m - l) x hx).trans
              (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      _ = m.choose l * (Cθ l * (11 / 2) ^ l) * |CS (m - l)| *
            ((infDist x K)⁻¹ ^ l * (infDist x K)⁻¹ ^ (m - l)) := by ring
      _ = m.choose l * (Cθ l * (11 / 2) ^ l) * |CS (m - l)| * (infDist x K)⁻¹ ^ m := by
          rw [hpow]
