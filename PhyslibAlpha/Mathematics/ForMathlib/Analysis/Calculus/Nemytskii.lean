/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The Nemytskii (superposition) operator on spaces of continuous maps

For a compact topological space `K` and a map `f : E → F`, the *Nemytskii operator* (also called
the *superposition* or *composition operator*) sends `γ : C(K, E)` to the pointwise composition
`f ∘ γ : C(K, F)`.

## i. Overview

This file develops its differential calculus on the open set
`{γ : C(K, E) | range γ ⊆ U}` of curves with values in an open set `U` on which `f` is regular.
This operator is the fundamental nonlinearity of ODE/PDE solution operators: smoothness of
`γ ↦ f ∘ γ` is the key step in proving smooth dependence of ODE solutions on initial conditions
via the implicit function theorem.

* `ContinuousMap.nemytskii`: the operator itself, sending `γ` to `f ∘ γ` bundled as a continuous
  map whenever `f ∘ γ` is continuous (and to the junk value `0` otherwise).
* `ContinuousMap.clmApplyL`: pointwise application
  `C(K, E →L[𝕜] F) →L[𝕜] C(K, E) →L[𝕜] C(K, F)`, `(clmApplyL g) h = fun t => g t (h t)`.

**Implementation notes**

The scalar field is any `[NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]` (so `ℝ` or `ℂ`
after unfolding), with `[NormedSpace ℝ E]` used for the segments along which the mean value
inequality is applied; this matches the hypotheses of
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`.

Since `f` is only assumed regular on `U`, the composition `f ∘ γ` need not be continuous for
every `γ`, so `nemytskii f γ` is defined by cases with junk value `0`; all lemmas are stated on
the set where the honest value is taken.  Within a convex set `s` the derivatives are taken within
`s`: convexity puts the segments of the mean value inequality inside the domain, so the calculus
covers corners (the range of a model with corners is convex) without extending `f`.  The
infinite-dimensional subtlety in the proofs is that the `δ`-tube around the compact range of a
curve is *not* compact; uniform estimates are instead obtained from
`IsCompact.uniformContinuousAt_of_continuousAt`.

## ii. Key results

* `IsCompact.exists_forall_dist_lt_of_continuousAt`: uniform continuity *near* a compact set: a
  map continuous at every point of a compact set `s` admits, for every `ε > 0`, a single `δ > 0`
  such that `dist (f x) (f y) < ε` whenever `x ∈ s` and `dist x y < δ` (note `y` need not lie
  in `s`); `IsCompact.exists_forall_dist_lt_of_continuousOn` is its form within a set.
* `ContinuousMap.continuousOn_nemytskii`: if `f` is continuous on `U`, then `nemytskii f` is
  continuous on `{γ | range γ ⊆ U}`; this set is open in `C(K, E)` when `U` is, by
  `ContinuousMap.isOpen_setOfPred_range_subset`.
* `ContDiffOn.exists_forall_norm_sub_fderivWithin_le`: **uniform first-order Taylor estimate**
  near a compact subset of `s ∩ U`, `s` convex and `U` open, for `f` `C¹` within `s ∩ U`;
  `ContDiffOn.exists_forall_norm_sub_fderiv_le` is the open case.
* `ContinuousMap.hasFDerivWithinAt_nemytskii`: if `f` is `C¹` within `s ∩ U`, then `nemytskii f`
  is differentiable within `{γ | range γ ⊆ s ∩ U}`, with derivative the pointwise application of
  `fderivWithin 𝕜 f s`; `ContinuousMap.hasFDerivAt_nemytskii` is the open case, with the readout
  `fderiv 𝕜 (nemytskii f) γ₀ h t = fderiv 𝕜 f (γ₀ t) (h t)`
  (`ContinuousMap.fderiv_nemytskii_apply`).
* `ContinuousMap.hasFDerivAt_nemytskii_const`: at a constant curve, `nemytskii f` is differentiable
  as soon as `f` is differentiable at its value and continuous nearby.
* `ContinuousMap.contDiffOn_nemytskii`: for every smoothness exponent `n ≠ ω`, if `f` is `C^n`
  within `s ∩ U`, then the Nemytskii operator of `f` is `C^n` within `{γ | range γ ⊆ s ∩ U}`; the
  derivative of `nemytskii f` is `clmApplyL ∘ nemytskii (fderivWithin 𝕜 f s)`, and the proof is an
  induction along this identity (`ContinuousMap.contDiffOn_succ_nemytskii`).
  `ContinuousMap.contDiffOn_nemytskii_of_isOpen` and `ContinuousMap.contDiffAt_nemytskii` are the
  open case.

## iii. Table of contents

- A. The Nemytskii (superposition) operator on spaces of continuous maps

## iv. References

* `Mathlib.Analysis.Calculus.ContDiff.Basic`
* `Mathlib.Analysis.Calculus.ContDiff.Comp`
* `Mathlib.Analysis.Calculus.MeanValue`
-/

/-!
## A. The Nemytskii (superposition) operator on spaces of continuous maps
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff NNReal

section UniformContinuity

variable {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

/-- Uniform continuity near a compact set, metric version: if `f` is continuous at every
point of a compact set `s`, then for every `ε > 0` there is a single `δ > 0` such that
`dist (f x) (f y) < ε` whenever `x ∈ s` and `dist x y < δ`.  The point `y` is *not* assumed to
lie in `s`, so this is stronger than uniform continuity on `s`. -/
lemma IsCompact.exists_forall_dist_lt_of_continuousAt {s : Set α} (hs : IsCompact s)
    {f : α → β} (hf : ∀ a ∈ s, ContinuousAt f a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ y, dist x y < δ → dist (f x) (f y) < ε := by
  obtain ⟨δ, hδ, H⟩ := mem_uniformity_dist.1
    (hs.uniformContinuousAt_of_continuousAt f hf (dist_mem_uniformity hε))
  exact ⟨δ, hδ, fun x hx y hxy => H hxy hx⟩

/-- Uniform continuity near a compact set, within a set: if `f` is continuous on `t` and `s ⊆ t`
is compact, then for every `ε > 0` there is a single `δ > 0` such that `dist (f x) (f y) < ε`
whenever `x ∈ s`, `y ∈ t` and `dist x y < δ`. -/
lemma IsCompact.exists_forall_dist_lt_of_continuousOn {s t : Set α} (hs : IsCompact s)
    (hst : s ⊆ t) {f : α → β} (hf : ContinuousOn f t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ y ∈ t, dist x y < δ → dist (f x) (f y) < ε := by
  have hs' : IsCompact (((↑) : t → α) ⁻¹' s) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hst]
    exact hs
  obtain ⟨δ, hδ, H⟩ := hs'.exists_forall_dist_lt_of_continuousAt
    (fun x _ => hf.domRestrict.continuousAt) hε
  exact ⟨δ, hδ, fun x hx y hy hxy => H ⟨x, hst hx⟩ hx ⟨y, hy⟩ hxy⟩

end UniformContinuity

section UniformTaylor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Uniform first-order Taylor estimate near a compact set, within a convex set.  If `f` is `C¹`
within `s ∩ U`, `s` convex with unique derivatives and `U` open, and `c ⊆ s ∩ U` is compact, then
for every `ε > 0` there is `δ > 0` such that for all `x ∈ c` and all increments `v` with `‖v‖ < δ`
and `x + v ∈ s`, the point `x + v` stays in `U` and
`‖f (x + v) - f x - fderivWithin 𝕜 f s x v‖ ≤ ε * ‖v‖`.

The proof runs the mean value inequality for `w ↦ f w - fderivWithin 𝕜 f s x w` along the segment
from `x` to `x + v`, which lies in `s` by convexity and in a `cthickening` of `c` inside `U`; the
uniform bound on the derivative comes from
`IsCompact.exists_forall_dist_lt_of_continuousOn` (the tube around `c` is not compact in infinite
dimension). -/
lemma ContDiffOn.exists_forall_norm_sub_fderivWithin_le {f : E → F} {s U : Set E}
    (hs : Convex ℝ s) (hs' : UniqueDiffOn 𝕜 s) (hU : IsOpen U) (hf : ContDiffOn 𝕜 1 f (s ∩ U))
    {c : Set E} (hc : IsCompact c) (hcsU : c ⊆ s ∩ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ c, ∀ v : E, x + v ∈ s → ‖v‖ < δ →
      x + v ∈ U ∧ ‖f (x + v) - f x - fderivWithin 𝕜 f s x v‖ ≤ ε * ‖v‖ := by
  have heq {z : E} (hz : z ∈ s ∩ U) : fderivWithin 𝕜 f (s ∩ U) z = fderivWithin 𝕜 f s z :=
    fderivWithin_inter (hU.mem_nhds hz.2)
  have hf' : ContinuousOn (fderivWithin 𝕜 f s) (s ∩ U) :=
    (hf.continuousOn_fderivWithin (hs'.inter hU) le_rfl).congr fun z hz => (heq hz).symm
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := hc.exists_cthickening_subset_open hU (hcsU.trans inter_subset_right)
  obtain ⟨δ₂, hδ₂, hkey⟩ := hc.exists_forall_dist_lt_of_continuousOn hcsU hf' hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx v hxv hv => ?_⟩
  have hseg : segment ℝ x (x + v) ⊆ closedBall x ‖v‖ :=
    (convex_closedBall x ‖v‖).segment_subset (mem_closedBall_self (norm_nonneg v))
      (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  have hsegU : segment ℝ x (x + v) ⊆ U := hseg.trans (((closedBall_subset_cthickening
    hx ‖v‖ |>.trans (cthickening_mono (hv.trans_le (min_le_left _ _)).le c))).trans hδ₁U)
  have hsegs : segment ℝ x (x + v) ⊆ s ∩ U :=
    subset_inter (hs.segment_subset (hcsU hx).1 hxv) hsegU
  refine ⟨hsegU (right_mem_segment ℝ x (x + v)), ?_⟩
  have hder : ∀ z ∈ segment ℝ x (x + v),
      HasFDerivWithinAt (fun w => f w - fderivWithin 𝕜 f s x w)
        (fderivWithin 𝕜 f s z - fderivWithin 𝕜 f s x) (segment ℝ x (x + v)) z := fun z hz =>
    ((heq (hsegs hz) ▸ (hf.differentiableOn_one z (hsegs hz)).hasFDerivWithinAt).mono
      hsegs).sub (fderivWithin 𝕜 f s x).hasFDerivWithinAt
  have hbound : ∀ z ∈ segment ℝ x (x + v), ‖fderivWithin 𝕜 f s z - fderivWithin 𝕜 f s x‖ ≤ ε :=
    fun z hz => by
      have hxz : dist x z < δ₂ := by
        rw [dist_comm]
        exact (mem_closedBall.1 (hseg hz)).trans_lt (hv.trans_le (min_le_right _ _))
      rw [← dist_eq_norm, dist_comm]
      exact (hkey x hx z (hsegs hz) hxz).le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound
    (convex_segment x (x + v)) (left_mem_segment ℝ x (x + v)) (right_mem_segment ℝ x (x + v))
  rw [map_add, add_sub_cancel_left] at hmvt
  calc ‖f (x + v) - f x - fderivWithin 𝕜 f s x v‖
      = ‖f (x + v) - (fderivWithin 𝕜 f s x x + fderivWithin 𝕜 f s x v) -
          (f x - fderivWithin 𝕜 f s x x)‖ := by congr 1; abel
    _ ≤ ε * ‖v‖ := hmvt

/-- Uniform Lipschitz bound near a compact set, within a convex set: a map `C¹` within `s ∩ U`,
`s` convex with unique derivatives and `U` open, is Lipschitz with one constant `L` between each
point of a compact `c ⊆ s ∩ U` and the points of `s` closer than some `δ > 0` to it, and these
points lie in `U`. -/
lemma ContDiffOn.exists_forall_norm_sub_le_mul {f : E → F} {s U : Set E}
    (hs : Convex ℝ s) (hs' : UniqueDiffOn 𝕜 s) (hU : IsOpen U) (hf : ContDiffOn 𝕜 1 f (s ∩ U))
    {c : Set E} (hc : IsCompact c) (hcsU : c ⊆ s ∩ U) :
    ∃ δ > 0, ∃ L : ℝ≥0, ∀ x ∈ c, ∀ y ∈ s, ‖y - x‖ < δ → y ∈ U ∧ ‖f y - f x‖ ≤ L * ‖y - x‖ := by
  obtain ⟨δ, hδ, H⟩ := hf.exists_forall_norm_sub_fderivWithin_le hs hs' hU hc hcsU one_pos
  have hf' : ContinuousOn (fderivWithin 𝕜 f s) c :=
    ((hf.continuousOn_fderivWithin (hs'.inter hU) le_rfl).congr fun z hz =>
      (fderivWithin_inter (hU.mem_nhds hz.2)).symm).mono hcsU
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf'
  refine ⟨δ, hδ, (max M 0 + 1).toNNReal, fun x hx y hy hxy => ?_⟩
  obtain ⟨hyU, hb⟩ := H x hx (y - x) (by rwa [add_sub_cancel]) hxy
  rw [add_sub_cancel] at hyU hb
  have hD : ‖fderivWithin 𝕜 f s x (y - x)‖ ≤ max M 0 * ‖y - x‖ :=
    ((fderivWithin 𝕜 f s x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left _ _)) (norm_nonneg _))
  refine ⟨hyU, ?_⟩
  calc ‖f y - f x‖
      = ‖(f y - f x - fderivWithin 𝕜 f s x (y - x)) + fderivWithin 𝕜 f s x (y - x)‖ := by
        rw [sub_add_cancel]
    _ ≤ 1 * ‖y - x‖ + max M 0 * ‖y - x‖ := (norm_add_le _ _).trans (add_le_add hb hD)
    _ = (max M 0 + 1).toNNReal * ‖y - x‖ := by
        rw [Real.coe_toNNReal _ (by positivity)]; ring

/-- Uniform first-order Taylor estimate on compact sets.  If `f` is `C¹` on an open set `U`
and `s ⊆ U` is compact, then for every `ε > 0` there is `δ > 0` such that for all `x ∈ s` and all
increments `v` with `‖v‖ < δ` the point `x + v` stays in `U` and
`‖f (x + v) - f x - fderiv 𝕜 f x v‖ ≤ ε * ‖v‖`.  This is
`ContDiffOn.exists_forall_norm_sub_fderivWithin_le` for the convex set `univ`. -/
lemma ContDiffOn.exists_forall_norm_sub_fderiv_le {f : E → F} {U : Set E}
    (hf : ContDiffOn 𝕜 1 f U) (hU : IsOpen U) {s : Set E} (hs : IsCompact s) (hsU : s ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ v : E, ‖v‖ < δ →
      x + v ∈ U ∧ ‖f (x + v) - f x - fderiv 𝕜 f x v‖ ≤ ε * ‖v‖ := by
  obtain ⟨δ, hδ, H⟩ := ContDiffOn.exists_forall_norm_sub_fderivWithin_le convex_univ
    uniqueDiffOn_univ hU (by rwa [univ_inter]) hs (by rwa [univ_inter]) hε
  exact ⟨δ, hδ, fun x hx v hv => by simpa [fderivWithin_univ] using H x hx v (mem_univ _) hv⟩

end UniformTaylor

namespace ContinuousMap

variable {K : Type*} [TopologicalSpace K]

section Operator

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [Zero F]

open scoped Classical in
/-- The Nemytskii (superposition) operator: postcomposition of continuous maps `γ : C(K, E)` by a
(possibly only partially regular) map `f : E → F`.  When `f ∘ γ` is continuous — for instance
when `f` is continuous on a set containing the range of `γ` — the value is `f ∘ γ` bundled as a
continuous map; otherwise the junk value `0` is returned.  For globally continuous `f` this is
`ContinuousMap.comp`; see `ContinuousMap.nemytskii_eq_comp`. -/
noncomputable def nemytskii (f : E → F) (γ : C(K, E)) : C(K, F) :=
  if h : Continuous (f ∘ γ) then ⟨f ∘ γ, h⟩ else 0

lemma nemytskii_apply {f : E → F} {γ : C(K, E)} (h : Continuous (f ∘ γ)) (t : K) :
    nemytskii f γ t = f (γ t) := by
  simp [nemytskii, h]

lemma nemytskii_apply_of_range_subset {f : E → F} {U : Set E} (hf : ContinuousOn f U)
    {γ : C(K, E)} (hγ : range γ ⊆ U) (t : K) : nemytskii f γ t = f (γ t) :=
  nemytskii_apply (hf.comp_continuous γ.continuous fun t => hγ (mem_range_self t)) t

/-- For a globally continuous `f`, the Nemytskii operator is plain postcomposition. -/
lemma nemytskii_eq_comp {f : E → F} (hf : Continuous f) (γ : C(K, E)) :
    nemytskii f γ = (⟨f, hf⟩ : C(E, F)).comp γ :=
  ext fun t => by rw [nemytskii_apply (hf.comp γ.continuous) t]; rfl

end Operator

section Continuity

variable [CompactSpace K] {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [Zero F]

/-- Continuity of the Nemytskii operator.  If `f` is continuous on a set `U`, then the Nemytskii
operator is continuous on the set of continuous maps with range inside `U` (an open subset of
`C(K, E)` when `U` is open, by `ContinuousMap.isOpen_setOfPred_range_subset`). -/
lemma continuousOn_nemytskii {f : E → F} {U : Set E} (hf : ContinuousOn f U) :
    ContinuousOn (nemytskii f) {γ : C(K, E) | range γ ⊆ U} := by
  rw [Metric.continuousOn_iff]
  intro γ₀ hγ₀ ε hε
  obtain ⟨δ, hδ, hkey⟩ :=
    (isCompact_range γ₀.continuous).exists_forall_dist_lt_of_continuousOn hγ₀ hf (half_pos hε)
  refine ⟨δ, hδ, fun γ hγ hd => lt_of_le_of_lt ((dist_le (half_pos hε).le).2 fun t => ?_)
    (half_lt_self hε)⟩
  rw [nemytskii_apply_of_range_subset hf hγ t, nemytskii_apply_of_range_subset hf hγ₀ t]
  have h1 : dist (γ₀ t) (γ t) < δ := by
    rw [dist_comm]
    exact lt_of_le_of_lt (dist_apply_le_dist t) hd
  have h2 := hkey (γ₀ t) (mem_range_self t) (γ t) (hγ (mem_range_self t)) h1
  rw [dist_comm] at h2
  exact h2.le

end Continuity

section PointwiseApplication

variable [CompactSpace K] {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Pointwise application of a continuous family of continuous linear maps, as a continuous
bilinear map: `clmApplyL g h = fun t => g t (h t)` with `‖clmApplyL g h‖ ≤ ‖g‖ * ‖h‖`.
The derivative of the Nemytskii operator of `f` at `γ₀` is `clmApplyL` applied to the Nemytskii
operator of `fderiv 𝕜 f` at `γ₀`; see `ContinuousMap.hasFDerivAt_nemytskii`. -/
noncomputable def clmApplyL : C(K, E →L[𝕜] F) →L[𝕜] C(K, E) →L[𝕜] C(K, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜
      (fun (g : C(K, E →L[𝕜] F)) (h : C(K, E)) =>
        (⟨fun t => g t (h t), g.continuous.clm_apply h.continuous⟩ : C(K, F)))
      (fun g₁ g₂ h => by ext t; simp) (fun c g h => by ext t; simp)
      (fun g h₁ h₂ => by ext t; simp) (fun c g h => by ext t; simp)) 1 fun g h => by
    simp only [one_mul, LinearMap.mk₂_apply]
    refine (norm_le _ (mul_nonneg (norm_nonneg g) (norm_nonneg h))).2 fun t => ?_
    simp only [coe_mk]
    exact ((g t).le_opNorm (h t)).trans (mul_le_mul (g.norm_coe_le_norm t)
      (h.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

@[simp]
lemma clmApplyL_apply (g : C(K, E →L[𝕜] F)) (h : C(K, E)) (t : K) :
    (clmApplyL g h : C(K, F)) t = g t (h t) :=
  rfl

/-- The Nemytskii operator of a map continuous near `x₀` and differentiable at `x₀` is
differentiable at the constant curve `x₀`, with derivative the pointwise application of the
derivative at `x₀`. -/
lemma hasFDerivAt_nemytskii_const {f : E → F} {f' : E →L[𝕜] F} {x₀ : E} {U : Set E}
    (hU : U ∈ 𝓝 x₀) (hfU : ContinuousOn f U) (hf : HasFDerivAt f f' x₀) :
    HasFDerivAt (nemytskii f) (clmApplyL (const K f')) (const K x₀) := by
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.1 (hf.isLittleO.def hε)
  have hU₀ : range (const K x₀) ⊆ U := by
    rintro _ ⟨t, rfl⟩
    exact mem_of_mem_nhds hU
  filter_upwards [ball_mem_nhds (const K x₀) (lt_min hr hδ)] with γ hγ
  have hγt (t : K) : dist (γ t) x₀ < min r δ :=
    (dist_apply_le_dist (f := γ) (g := const K x₀) t).trans_lt hγ
  have hγU : range γ ⊆ U := by
    rintro _ ⟨t, rfl⟩
    exact hrU ((hγt t).trans_le (min_le_left _ _))
  refine (norm_le _ (by positivity)).2 fun t => ?_
  simp only [sub_apply, nemytskii_apply_of_range_subset hfU hγU,
    nemytskii_apply_of_range_subset hfU hU₀, clmApplyL_apply, const_apply]
  refine (hδf ((hγt t).trans_le (min_le_right _ _))).trans
    (mul_le_mul_of_nonneg_left ?_ hε.le)
  simpa using (γ - const K x₀).norm_coe_le_norm t

end PointwiseApplication

universe uE uF

section Calculus

variable [CompactSpace K] {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s U : Set E}
  {γ₀ : C(K, E)}

/-- Differentiability of the Nemytskii operator within a convex set.  If `f` is `C¹` within
`s ∩ U`, `s` convex with unique derivatives and `U` open, then the Nemytskii operator of `f` is
differentiable within the curves with range in `s ∩ U` at each of them, with derivative the
pointwise application of `fderivWithin 𝕜 f s` along the curve. -/
lemma hasFDerivWithinAt_nemytskii (hs : Convex ℝ s) (hs' : UniqueDiffOn 𝕜 s) (hU : IsOpen U)
    (hf : ContDiffOn 𝕜 1 f (s ∩ U)) (hγ₀ : range γ₀ ⊆ s ∩ U) :
    HasFDerivWithinAt (nemytskii f) (clmApplyL (nemytskii (fderivWithin 𝕜 f s) γ₀))
      {γ : C(K, E) | range γ ⊆ s ∩ U} γ₀ := by
  have hf' : ContinuousOn (fderivWithin 𝕜 f s) (s ∩ U) :=
    (hf.continuousOn_fderivWithin (hs'.inter hU) le_rfl).congr fun z hz =>
      (fderivWithin_inter (hU.mem_nhds hz.2)).symm
  refine HasFDerivWithinAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, hkey⟩ := hf.exists_forall_norm_sub_fderivWithin_le hs hs' hU
    (isCompact_range γ₀.continuous) hγ₀ hε
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds γ₀ hδ)] with γ ⟨hγ, hγδ⟩
  rw [mem_ball_iff_norm] at hγδ
  refine (norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2 fun t => ?_
  have hv : γ₀ t + (γ - γ₀) t = γ t := by rw [sub_apply, add_sub_cancel]
  have hs₁ : γ₀ t + (γ - γ₀) t ∈ s := hv ▸ (hγ (mem_range_self t)).1
  have hb := (hkey (γ₀ t) (mem_range_self t) _ hs₁
    (((γ - γ₀).norm_coe_le_norm t).trans_lt hγδ)).2
  rw [hv] at hb
  rw [sub_apply, sub_apply, nemytskii_apply_of_range_subset hf.continuousOn hγ t,
    nemytskii_apply_of_range_subset hf.continuousOn hγ₀ t, clmApplyL_apply,
    nemytskii_apply_of_range_subset hf' hγ₀ t]
  exact hb.trans (mul_le_mul_of_nonneg_left ((γ - γ₀).norm_coe_le_norm t) hε.le)

/-- Differentiability of the Nemytskii operator.  If `f` is `C¹` on an open set `U`, then the
Nemytskii operator of `f` is Fréchet differentiable at every `γ₀` with range inside `U`, with
derivative the pointwise application of `fderiv 𝕜 f` along `γ₀`:
`(fderiv 𝕜 (nemytskii f) γ₀ h) t = fderiv 𝕜 f (γ₀ t) (h t)`. -/
lemma hasFDerivAt_nemytskii (hU : IsOpen U) (hf : ContDiffOn 𝕜 1 f U)
    (hγ₀ : range γ₀ ⊆ U) :
    HasFDerivAt (nemytskii f) (clmApplyL (nemytskii (fderiv 𝕜 f) γ₀)) γ₀ := by
  have h := hasFDerivWithinAt_nemytskii (K := K) convex_univ uniqueDiffOn_univ hU
    (by rwa [univ_inter]) (by rwa [univ_inter])
  rw [univ_inter, fderivWithin_univ] at h
  exact h.hasFDerivAt ((isOpen_setOfPred_range_subset hU).mem_nhds hγ₀)

/-- The Fréchet derivative of the Nemytskii operator is the Nemytskii operator of the derivative,
applied pointwise. -/
lemma fderiv_nemytskii (hU : IsOpen U) (hf : ContDiffOn 𝕜 1 f U) (hγ₀ : range γ₀ ⊆ U) :
    fderiv 𝕜 (nemytskii f) γ₀ = clmApplyL (nemytskii (fderiv 𝕜 f) γ₀) :=
  (hasFDerivAt_nemytskii hU hf hγ₀).fderiv

/-- Pointwise readout of `ContinuousMap.fderiv_nemytskii`:
`fderiv 𝕜 (nemytskii f) γ₀ h t = fderiv 𝕜 f (γ₀ t) (h t)`. -/
lemma fderiv_nemytskii_apply (hU : IsOpen U) (hf : ContDiffOn 𝕜 1 f U)
    (hγ₀ : range γ₀ ⊆ U) (h : C(K, E)) (t : K) :
    fderiv 𝕜 (nemytskii f) γ₀ h t = fderiv 𝕜 f (γ₀ t) (h t) := by
  rw [fderiv_nemytskii hU hf hγ₀, clmApplyL_apply,
    nemytskii_apply_of_range_subset (hf.continuousOn_fderiv_of_isOpen hU le_rfl) hγ₀ t]

/-- Auxiliary induction step for `ContinuousMap.contDiffOn_nemytskii`: the Nemytskii operator of
a map `C^(n+1)` within `s ∩ U` is `C^(n+1)` as soon as the Nemytskii operator of its derivative
within `s` is `C^n`, since that derivative is `clmApplyL ∘ nemytskii (fderivWithin 𝕜 f s)`. -/
lemma contDiffOn_succ_nemytskii {n : ℕ} (hs : Convex ℝ s) (hs' : UniqueDiffOn 𝕜 s)
    (hU : IsOpen U) (hf : ContDiffOn 𝕜 (n + 1) f (s ∩ U))
    (ih : ContDiffOn 𝕜 n (nemytskii (fderivWithin 𝕜 f s)) {γ : C(K, E) | range γ ⊆ s ∩ U}) :
    ContDiffOn 𝕜 (n + 1) (nemytskii f) {γ : C(K, E) | range γ ⊆ s ∩ U} := by
  have h1 : (1 : ℕ∞ω) ≤ (n : ℕ∞ω) + 1 := le_add_self
  refine (contDiffOn_succ_iff_hasFDerivWithinAt (by simp)).2 fun γ hγ =>
    ⟨_, by rw [insert_eq_of_mem hγ]; exact self_mem_nhdsWithin, fun hω => absurd hω (by simp),
      fun γ' => clmApplyL (nemytskii (fderivWithin 𝕜 f s) γ'),
      fun γ' hγ' => hasFDerivWithinAt_nemytskii hs hs' hU (hf.of_le h1) hγ',
      by exact ih.continuousLinearMap_comp clmApplyL⟩

/-- Universe-monomorphic auxiliary version of `ContinuousMap.contDiffOn_nemytskii`.  The
induction on `n` replaces `f : E → F'` by `fderivWithin 𝕜 f s : E → (E →L[𝕜] F')`, whose target
lives in `Type (max uE uF)`; since `max uE (max uE uF) = max uE uF`, targets in
`Type (max uE uF)` are stable under this replacement and the induction goes through with a fixed
universe. -/
lemma contDiffOn_nemytskii_aux (hs : Convex ℝ s) (hs' : UniqueDiffOn 𝕜 s) (hU : IsOpen U)
    (n : ℕ) : ∀ {F' : Type (max uE uF)} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {f : E → F'},
      ContDiffOn 𝕜 n f (s ∩ U) →
        ContDiffOn 𝕜 n (nemytskii f) {γ : C(K, E) | range γ ⊆ s ∩ U} := by
  induction n with
  | zero =>
    intro F' _ _ f hf
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_nemytskii hf.continuousOn
  | succ n ih =>
    intro F' _ _ f hf
    have hf' : ContDiffOn 𝕜 ((n : ℕ∞ω) + 1) f (s ∩ U) := by exact_mod_cast hf
    exact_mod_cast contDiffOn_succ_nemytskii hs hs' hU hf' (ih (((hf'.fderivWithin
      (hs'.inter hU) le_rfl).congr fun z hz => (fderivWithin_inter (hU.mem_nhds hz.2)).symm)))

/-- `C^n` smoothness of the Nemytskii operator within a convex set, finite order: if `f` is `C^n`
within `s ∩ U`, `s` convex with unique derivatives and `U` open, then the Nemytskii operator of
`f` is `C^n` within the curves with range in `s ∩ U`. -/
lemma contDiffOn_nemytskii_nat {n : ℕ} (hs : Convex ℝ s) (hs' : UniqueDiffOn 𝕜 s)
    (hU : IsOpen U) (hf : ContDiffOn 𝕜 n f (s ∩ U)) :
    ContDiffOn 𝕜 n (nemytskii f) {γ : C(K, E) | range γ ⊆ s ∩ U} := by
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_nemytskii hf.continuousOn
  | succ n =>
    have hf' : ContDiffOn 𝕜 ((n : ℕ∞ω) + 1) f (s ∩ U) := by exact_mod_cast hf
    exact_mod_cast contDiffOn_succ_nemytskii hs hs' hU hf'
      (contDiffOn_nemytskii_aux hs hs' hU n ((hf'.fderivWithin (hs'.inter hU) le_rfl).congr
        fun z hz => (fderivWithin_inter (hU.mem_nhds hz.2)).symm))

/-- `C^n` smoothness of the Nemytskii operator within a convex set, for every smoothness exponent
`n ≠ ω`: if `f` is `C^n` within `s ∩ U`, `s` convex with unique derivatives and `U` open, then the
Nemytskii operator of `f` is `C^n` within the curves with range in `s ∩ U`.  Corners are
allowed: `s` may be the range of a model with corners. -/
lemma contDiffOn_nemytskii {n : ℕ∞ω} (hn : n ≠ ω) (hs : Convex ℝ s) (hs' : UniqueDiffOn 𝕜 s)
    (hU : IsOpen U) (hf : ContDiffOn 𝕜 n f (s ∩ U)) :
    ContDiffOn 𝕜 n (nemytskii f) {γ : C(K, E) | range γ ⊆ s ∩ U} := by
  lift n to ℕ∞ using hn
  induction n using ENat.recTopCoe with
  | top => exact contDiffOn_infty.2 fun n =>
      contDiffOn_nemytskii_nat hs hs' hU (hf.of_le (by exact_mod_cast le_top))
  | coe m => exact_mod_cast contDiffOn_nemytskii_nat hs hs' hU (by exact_mod_cast hf)

/-- `C^n` smoothness of the Nemytskii operator on an open set, for every `n ≠ ω`: if `f` is `C^n`
on an open set `U`, then the Nemytskii operator of `f` is `C^n` on the open set
`{γ | range γ ⊆ U}`. -/
lemma contDiffOn_nemytskii_of_isOpen {n : ℕ∞ω} (hn : n ≠ ω) (hU : IsOpen U)
    (hf : ContDiffOn 𝕜 n f U) : ContDiffOn 𝕜 n (nemytskii f) {γ : C(K, E) | range γ ⊆ U} := by
  simpa using contDiffOn_nemytskii hn convex_univ uniqueDiffOn_univ hU (by rwa [univ_inter])

/-- Pointed version of `ContinuousMap.contDiffOn_nemytskii_of_isOpen`: if `f` is `C^n` on an open
set `U` with `n ≠ ω`, then the Nemytskii operator of `f` is `C^n` at every `γ₀` with range inside
`U`. -/
lemma contDiffAt_nemytskii {n : ℕ∞ω} (hn : n ≠ ω) (hU : IsOpen U)
    (hf : ContDiffOn 𝕜 n f U) (hγ₀ : range γ₀ ⊆ U) : ContDiffAt 𝕜 n (nemytskii f) γ₀ :=
  (contDiffOn_nemytskii_of_isOpen hn hU hf).contDiffAt
    ((isOpen_setOfPred_range_subset hU).mem_nhds hγ₀)

end Calculus

end ContinuousMap
