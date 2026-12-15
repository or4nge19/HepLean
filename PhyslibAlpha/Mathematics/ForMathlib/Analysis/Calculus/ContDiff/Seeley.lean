/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.Extension

/-!
# Seeley's continuous linear extension operator on a closed half-space

We realize smooth functions on a set of unique differentiability as the image of the full
derivative map in the product of compact-open function spaces.

## i. Overview

Order zero records the values.
This gives the topology of uniform convergence of each derivative on compact subsets.

## ii. Key results

* `exists_continuousLinearMap_extension_of_nonneg` gives a continuous linear extension to the
  whole space. The proof uses the segment estimate of `exists_linearMap_extension_of_nonneg`.
  Adding a fixed compact segment to a compact set gives a compact set in any normed space.

## iii. Table of contents

- A. Seeley's continuous linear extension operator on a closed half-space

## iv. References

* R. T. Seeley, *Extension of `C^∞` functions defined in a half space*, Proc. Amer. Math. Soc.
  15 (1964), 625–626.
-/

/-!
## A. Seeley's continuous linear extension operator on a closed half-space
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}

variable (F) in
/-- Smooth functions on `K`, realized by all their derivatives within `K` with the product of
the compact-open topologies. Two representatives agreeing on `K` give the same element. -/
noncomputable def smoothJetsOn (hK : UniqueDiffOn ℝ K) :
    Submodule ℝ (∀ j : ℕ, C(K, E [×j]→L[ℝ] F)) where
  carrier := {p | ∃ f : E → F, ContDiffOn ℝ ∞ f K ∧
    ∀ (j : ℕ) (x : K), p j x = iteratedFDerivWithin ℝ j f K x}
  zero_mem' := ⟨fun _ ↦ 0, contDiffOn_const, fun j x ↦ by
    rw [iteratedFDerivWithin_fun_zero]; rfl⟩
  add_mem' := by
    rintro p q ⟨f, hf, hp⟩ ⟨g, hg, hq⟩
    refine ⟨f + g, hf.add hg, fun j x ↦ ?_⟩
    rw [Pi.add_apply, ContinuousMap.add_apply, hp, hq,
      iteratedFDerivWithin_add_apply (i := j) ((hf x x.2).of_le (by exact_mod_cast le_top))
        ((hg x x.2).of_le (by exact_mod_cast le_top)) hK x.2]
  smul_mem' := by
    rintro a p ⟨f, hf, hp⟩
    refine ⟨a • f, hf.const_smul a, fun j x ↦ ?_⟩
    rw [Pi.smul_apply, ContinuousMap.smul_apply, hp,
      iteratedFDerivWithin_const_smul_apply (a := a) (i := j)
        ((hf x x.2).of_le (by exact_mod_cast le_top)) hK x.2]

/-- The compact-open derivative coordinates of a smooth map within `K`. -/
noncomputable def ContDiffOn.smoothJet {f : E → F} (hf : ContDiffOn ℝ ∞ f K)
    (hK : UniqueDiffOn ℝ K) : smoothJetsOn F hK :=
  ⟨fun j ↦ ⟨_, (hf.continuousOn_iteratedFDerivWithin (m := j)
    (by exact_mod_cast le_top) hK).domRestrict⟩, f, hf, fun _ _ ↦ rfl⟩

/-- Order zero identifies smooth functions on `K` up to equality on `K`. -/
lemma ContDiffOn.smoothJet_eq_iff {f g : E → F} (hf : ContDiffOn ℝ ∞ f K)
    (hg : ContDiffOn ℝ ∞ g K) (hK : UniqueDiffOn ℝ K) :
    hf.smoothJet hK = hg.smoothJet hK ↔ EqOn f g K := by
  constructor
  · intro h x hx
    have he := congrArg (fun p : smoothJetsOn F hK ↦ p.val 0 ⟨x, hx⟩ 0) h
    simpa only [smoothJet, ContinuousMap.coe_mk, Set.domRestrict_apply,
      iteratedFDerivWithin_zero_apply] using he
  · intro he
    exact Subtype.ext (funext fun j ↦ ContinuousMap.ext fun x ↦
      iteratedFDerivWithin_congr he x.2 j)

/-- Every compact set controls finitely many derivative coordinates near the zero function. -/
lemma smoothJetsOn.eventually_sum_norm_le (hK : UniqueDiffOn ℝ K) {L : Set K}
    (hL : IsCompact L) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0 : smoothJetsOn F hK), ∀ x ∈ L,
      ∑ i ∈ Finset.range (j + 1), ‖p.val i x‖ ≤ ε := by
  let δ := ε / (j + 1 : ℝ)
  have he (i : ℕ) : ∀ᶠ p in 𝓝 (0 : smoothJetsOn F hK), ∀ x ∈ L, ‖p.val i x‖ < δ := by
    have ht : Tendsto (fun p : smoothJetsOn F hK ↦ p.val i) (𝓝 0) (𝓝 0) :=
      ((continuous_apply i).comp continuous_subtype_val).tendsto _
    have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht L hL
    simpa only [ContinuousMap.zero_apply, dist_zero_left] using
      Metric.tendstoUniformlyOn_iff.mp hu δ (by unfold δ; positivity)
  filter_upwards [(eventually_all_finset (Finset.range (j + 1))).mpr fun i _ ↦ he i]
    with p hp x hx
  refine (Finset.sum_le_sum fun i hi ↦ (hp i hi x hx).le).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel₀ _ (by positivity)

/-- The closed half-space is a set of unique differentiability. -/
lemma uniqueDiffOn_halfSpace_nonneg (ℓ : E →L[ℝ] ℝ) :
    UniqueDiffOn ℝ {y | 0 ≤ ℓ y} := by
  by_cases h : ∀ y, 0 ≤ ℓ y
  · rw [eq_univ_of_forall (s := {y | 0 ≤ ℓ y}) h]
    exact uniqueDiffOn_univ
  push Not at h
  obtain ⟨y, hy⟩ := h
  have hsub : {z | 0 < ℓ z} ⊆ {z | 0 ≤ ℓ z} := by
    intro z hz
    rw [Set.mem_ofPred_eq] at hz ⊢
    exact hz.le
  have hneg : -y ∈ {z | 0 < ℓ z} := by simpa using hy
  exact uniqueDiffOn_convex (convex_halfSpace_ge (.mk (map_add ℓ) (map_smul ℓ)) 0)
    ⟨-y, interior_maximal hsub (isOpen_lt continuous_const ℓ.continuous) hneg⟩

/-- **Seeley's extension operator** for a closed half-space in a real normed space.
It is linear and continuous for uniform convergence of every derivative on compact sets.
The extension is smooth on all of `E` and agrees with the input on the closed half-space. -/
lemma exists_continuousLinearMap_extension_of_nonneg (ℓ : E →L[ℝ] ℝ) :
    ∃ T : smoothJetsOn F (uniqueDiffOn_halfSpace_nonneg ℓ) →L[ℝ]
        smoothJetsOn F (uniqueDiffOn_univ (𝕜 := ℝ) (E := E)),
      ∀ (f : E → F) (hf : ContDiffOn ℝ ∞ f {y | 0 ≤ ℓ y}),
        ∃ (g : E → F) (hg : ContDiff ℝ ∞ g), EqOn g f {y | 0 ≤ ℓ y} ∧
          T (hf.smoothJet (uniqueDiffOn_halfSpace_nonneg ℓ)) =
            hg.contDiffOn.smoothJet uniqueDiffOn_univ := by
  let H := {y | 0 ≤ ℓ y}
  have hH : UniqueDiffOn ℝ H := uniqueDiffOn_halfSpace_nonneg ℓ
  have hE : UniqueDiffOn ℝ (univ : Set E) := uniqueDiffOn_univ
  by_cases hv : ∃ v, 0 < ℓ v
  swap
  · have h : {y | 0 ≤ ℓ y} = univ := eq_univ_of_forall fun y ↦
      le_of_not_gt fun hy ↦ hv ⟨-y, by simpa using hy⟩
    have hid (s : Set E) (hs : UniqueDiffOn ℝ s) (he : s = univ) :
        ∃ T : smoothJetsOn F hs →L[ℝ] smoothJetsOn F hE,
          ∀ (f : E → F) (hf : ContDiffOn ℝ ∞ f s),
            ∃ (g : E → F) (hg : ContDiff ℝ ∞ g), EqOn g f s ∧
              T (hf.smoothJet hs) = hg.contDiffOn.smoothJet hE := by
      subst s
      exact ⟨ContinuousLinearMap.id ℝ _, fun f hf ↦
        ⟨f, contDiffOn_univ.mp hf, fun _ _ ↦ rfl, rfl⟩⟩
    exact hid H hH h
  obtain ⟨v, hv⟩ := hv
  obtain ⟨R, c, hc, hR⟩ := exists_linearMap_extension_of_nonneg (F := F)
    (A := univ) (V := univ) hv (fun _ _ _ _ ↦ trivial) isOpen_univ (subset_univ _)
    ((hE.inter (isOpen_lt ℓ.continuous continuous_const)).inter isOpen_univ)
  let u := (ℓ v)⁻¹ • v
  have hreg (f : E → F) (hf : ContDiffOn ℝ ∞ f H) :
      ContDiff ℝ ∞ (R f) ∧ ∀ (j : ℕ) (y : E) (B : ℝ), 0 ≤ B →
        (∀ t ∈ Icc (0 : ℝ) 4, y + t • u ∈ H →
          ∑ i ∈ Finset.range (j + 1), ‖iteratedFDerivWithin ℝ i f H (y + t • u)‖ ≤ B) →
        ‖iteratedFDerivWithin ℝ j (R f) univ y‖ ≤ c j * B := by
    obtain ⟨W, -, -, hall, q, hq, hb⟩ := (hR f).2.2 ⊤ univ _ isOpen_univ
      ((hf.ftaylorSeriesWithin hH).mono fun _ hz ↦ hz.1.2)
    rw [hall rfl, inter_univ] at hq hb
    refine ⟨contDiffOn_univ.mp hq.contDiffOn, fun j y B hB h ↦ ?_⟩
    have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    rw [← hq.eq_iteratedFDerivWithin_of_uniqueDiffOn hj hE (mem_univ y)]
    exact hb j hj y (mem_univ _) B hB fun t ht hy ↦ h t ht hy.1.2
  have rep (p : smoothJetsOn F hH) : ∃ (f : E → F) (hf : ContDiffOn ℝ ∞ f H),
      hf.smoothJet hH = p := by
    obtain ⟨f, hf, he⟩ := p.property
    exact ⟨f, hf, Subtype.ext (funext fun j ↦ ContinuousMap.ext fun x ↦ (he j x).symm)⟩
  choose f hf he using fun p ↦ rep p
  let T (p : smoothJetsOn F hH) := (hreg _ (hf p)).1.contDiffOn.smoothJet hE
  have hT (g : E → F) (hg : ContDiffOn ℝ ∞ g H) :
      T (hg.smoothJet hH) = (hreg g hg).1.contDiffOn.smoothJet hE := by
    apply (ContDiffOn.smoothJet_eq_iff _ _ _).mpr
    exact fun x _ ↦ congrFun ((hR _).2.1 g
      ((ContDiffOn.smoothJet_eq_iff _ _ _).mp (he _))) x
  have hadd {s : Set E} (hs : UniqueDiffOn ℝ s) {g k : E → F}
      (hg : ContDiffOn ℝ ∞ g s) (hk : ContDiffOn ℝ ∞ k s) :
      (hg.add hk).smoothJet hs = hg.smoothJet hs + hk.smoothJet hs :=
    Subtype.ext (funext fun j ↦ ContinuousMap.ext fun x ↦ iteratedFDerivWithin_add_apply
      ((hg x x.2).of_le (by exact_mod_cast le_top)) ((hk x x.2).of_le (by exact_mod_cast le_top))
      hs x.2)
  have hsmul {s : Set E} (hs : UniqueDiffOn ℝ s) {g : E → F}
      (hg : ContDiffOn ℝ ∞ g s) (a : ℝ) :
      (hg.const_smul a).smoothJet hs = a • hg.smoothJet hs :=
    Subtype.ext (funext fun j ↦ ContinuousMap.ext fun x ↦
      iteratedFDerivWithin_const_smul_apply (a := a) (i := j)
        ((hg x x.2).of_le (by exact_mod_cast le_top)) hs x.2)
  let L : smoothJetsOn F hH →ₗ[ℝ] smoothJetsOn F hE :=
    { toFun := T
      map_add' := fun p q ↦ by
        obtain ⟨g, hg, rfl⟩ := rep p
        obtain ⟨k, hk, rfl⟩ := rep q
        rw [← hadd, hT, hT, hT, ← hadd]
        exact (ContDiffOn.smoothJet_eq_iff _ _ _).mpr fun x _ ↦ congrFun (map_add R g k) x
      map_smul' := fun a p ↦ by
        obtain ⟨g, hg, rfl⟩ := rep p
        rw [RingHom.id_apply, ← hsmul, hT, hT, ← hsmul]
        exact (ContDiffOn.smoothJet_eq_iff _ _ _).mpr fun x _ ↦ congrFun (map_smul R a g) x }
  have : ContinuousAdd (smoothJetsOn F hE) :=
    @IsTopologicalAddGroup.toContinuousAdd _ _ _
      (Submodule.isTopologicalAddGroup (smoothJetsOn F hE))
  refine ⟨⟨L, continuous_of_tendsto_nhds_zero L ?_⟩,
    fun g hg ↦ ⟨R g, (hreg g hg).1, (hR g).1, hT g hg⟩⟩
  refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun j ↦
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun K hK ↦
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_)
  let shift (z : ↥(univ : Set E) × ℝ) := z.1.val + z.2 • u
  have hshift : Continuous shift := by unfold shift; fun_prop
  have hS := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 4))).image hshift
  have hclosed : IsClosed H := isClosed_le continuous_const ℓ.continuous
  have hcj := zero_lt_one.trans_le (hc j)
  have hB := div_pos (half_pos hε) hcj
  filter_upwards [smoothJetsOn.eventually_sum_norm_le (F := F) hH
    (hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hS) j hB] with p hp y hy
  obtain ⟨g, hg, rfl⟩ := rep p
  have hl : L (hg.smoothJet hH) = _ := hT g hg
  rw [hl, Submodule.coe_zero, Pi.zero_apply, ContinuousMap.zero_apply, dist_zero_left]
  refine lt_of_le_of_lt ((hreg g hg).2 j y _ hB.le fun t ht hyt ↦
    hp ⟨_, hyt⟩ ⟨(y, t), ⟨hy, ht⟩, rfl⟩) ?_
  rw [mul_div_cancel₀ _ hcj.ne']
  exact half_lt_self hε
