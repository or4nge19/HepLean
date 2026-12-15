/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.BumpFunction.Convolution
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# `C¹` approximation by smooth maps

`Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox` approximates in `C⁰` only.

## i. Overview

Here a map `C¹`
on an open set of a finite-dimensional real space, or within a convex set with interior, is
approximated on a compact set together with its derivative by `C^∞` maps whose values stay in the
closed convex hull of its own values.

**Implementation notes**

In the extension lemma `n : ℕ∞` cannot rise to `ω`: on a nonzero space an analytic compactly
supported map vanishes.

## ii. Key results

* `ContDiffOn.exists_contDiff_hasCompactSupport_eqOn`: a `C^n` map on an open set agrees near a
  compact subset with a compactly supported `C^n` map on the whole space.
* `ContDiffOn.exists_contDiff_approx_of_isOpen`: `C¹` approximation on an open set, by convolving
  that extension with a normed bump of small radius.
* `ContDiffOn.exists_contDiff_approx_of_convex`: `C¹` approximation within a convex set with
  interior, after pushing into the interior by a homothety towards an interior point.

## iii. Table of contents

- A. `C¹` approximation by smooth maps

## iv. References

* `Mathlib.Analysis.Calculus.BumpFunction.Convolution`
* `Mathlib.Analysis.Calculus.TangentCone.Real`
* `Mathlib.Geometry.Manifold.PartitionOfUnity`
-/

/-!
## A. `C¹` approximation by smooth maps
-/

@[expose] public section

open Set Metric Filter Function MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compactly supported extension: a `C^n` map on an open set `W` agrees on a thickening of a
compact `K ⊆ W` with a compactly supported `C^n` map on the whole space. -/
lemma ContDiffOn.exists_contDiff_hasCompactSupport_eqOn {n : ℕ∞} {W K : Set E} {h : E → F}
    (hh : ContDiffOn ℝ n h W) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ r > 0, thickening r K ⊆ W ∧ ∃ k : E → F, ContDiff ℝ n k ∧ HasCompactSupport k ∧
      EqOn k h (thickening r K) := by
  obtain ⟨R, hR, hRW⟩ := hK.exists_cthickening_subset_open hW hKW
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, E) (n := n)
    isOpen_thickening isClosed_cthickening (cthickening_subset_thickening' hR (half_lt_self hR) K)
  have hsub : tsupport χ ⊆ cthickening R K := by
    rw [tsupport, hχs]
    exact closure_thickening_subset_cthickening R K
  refine ⟨R / 2, half_pos hR, (thickening_subset_cthickening_of_le (half_lt_self hR).le K).trans
    hRW, χ • h, contDiff_iff_contDiffAt.2 fun x ↦ ?_,
    HasCompactSupport.smul_right
      (hK.cthickening.of_isClosed_subset (isClosed_tsupport χ) hsub : HasCompactSupport χ),
    fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ W
    · exact (contMDiff_iff_contDiff.1 hχ).contDiffAt.smul (hh.contDiffAt (hW.mem_nhds hx))
    · exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hRW (hsub h))).mono fun y hy ↦ by
          simp [hy])
  · simp [(hχ1 x).1 (thickening_subset_cthickening _ _ hx)]

variable [CompleteSpace F]

/-- `C¹` approximation on an open set: a map `C¹` on an open `W` is approximated with its
derivative on a compact `K ⊆ W` by `C^∞` maps with values in the closed convex hull of `h '' W`. -/
lemma ContDiffOn.exists_contDiff_approx_of_isOpen {W K : Set E} {h : E → F}
    (hh : ContDiffOn ℝ 1 h W) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ (∀ x ∈ K, g x ∈ closure (convexHull ℝ (h '' W))) ∧
      ∀ x ∈ K, ‖g x - h x‖ < ε ∧ ‖fderiv ℝ g x - fderiv ℝ h x‖ < ε := by
  borelize E
  obtain ⟨r, hr, hrW, k, hk, hkc, hkh⟩ :=
    hh.exists_contDiff_hasCompactSupport_eqOn (n := 1) hW hK hKW
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.uniformContinuous_iff.1
    (hkc.uniformContinuous_of_continuous hk.continuous) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.uniformContinuous_iff.1
    ((hkc.fderiv ℝ).uniformContinuous_of_continuous (hk.continuous_fderiv one_ne_zero)) (ε / 2)
    (half_pos hε)
  let φ : ContDiffBump (0 : E) :=
    ⟨min r (min δ₁ δ₂) / 2, min r (min δ₁ δ₂), by positivity, half_lt_self (by positivity)⟩
  refine ⟨φ.normed .addHaar ⋆[lsmul ℝ ℝ, .addHaar] k,
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hk.continuous.locallyIntegrable, fun x hx ↦ ?_, fun x hx ↦ ⟨?_, ?_⟩⟩
  · exact φ.normed_convolution_mem (convex_convexHull ℝ _).closure isClosed_closure
      (φ.hasCompactSupport_normed.convolutionExists_left _ φ.continuous_normed
        hk.continuous.locallyIntegrable x) fun y hy ↦
      hkh (ball_subset_thickening hx r (ball_subset_ball (min_le_left _ _) hy)) ▸
      subset_closure (subset_convexHull ℝ _ (mem_image_of_mem h
        (hrW (ball_subset_thickening hx r (ball_subset_ball (min_le_left _ _) hy)))))
  · rw [← dist_eq_norm, ← hkh (self_subset_thickening hr K hx)]
    exact (φ.dist_normed_convolution_le hk.continuous.aestronglyMeasurable fun y hy ↦
      (h₁ ((mem_ball.1 hy).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le).trans_lt
      (half_lt_self hε)
  · rw [(hkc.hasFDerivAt_lsmul_convolution_right φ.integrable_normed.locallyIntegrable hk
      x).fderiv, ← dist_eq_norm, ← (hkh.eventuallyEq_of_mem
      (isOpen_thickening.mem_nhds (self_subset_thickening hr K hx))).fderiv_eq]
    exact (φ.dist_normed_convolution_le (hk.continuous_fderiv one_ne_zero).aestronglyMeasurable
      fun y hy ↦ (h₂ ((mem_ball.1 hy).trans_le
        ((min_le_right _ _).trans (min_le_right _ _)))).le).trans_lt (half_lt_self hε)

/-- `C¹` approximation on a convex set: a map `C¹` within a convex set with interior is
approximated, with its derivative, on compacts by `C^∞` maps whose values stay in the closed convex
hull of its values. -/
lemma ContDiffOn.exists_contDiff_approx_of_convex {s U K : Set E} (hs : Convex ℝ s)
    (hs' : (interior s).Nonempty) (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ 1 f (s ∩ U))
    (hK : IsCompact K) (hKs : K ⊆ s ∩ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ (∀ x ∈ K, g x ∈ closure (convexHull ℝ (f '' (s ∩ U)))) ∧
      ∀ x ∈ K, ‖g x - f x‖ < ε ∧ ‖fderiv ℝ g x - fderivWithin ℝ f s x‖ < ε := by
  obtain ⟨a, ha⟩ := hs'
  have hΦ : ∀ y : E, Tendsto (fun z : ℝ × E ↦ (1 - z.1) • a + z.1 • z.2)
      (𝓝[Icc 0 1 ×ˢ s] (1, y)) (𝓝[s] y) := fun y ↦
    ((by fun_prop : Continuous fun z : ℝ × E ↦ (1 - z.1) • a + z.1 • z.2).continuousWithinAt
      |>.tendsto_nhdsWithin fun z (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ s) ↦ hs (interior_subset ha) hz.2
        (sub_nonneg.2 hz.1.2) hz.1.1 (sub_add_cancel 1 z.1)).mono_right (by simp)
  have hsnd : ∀ y : E, Tendsto Prod.snd (𝓝[Icc (0 : ℝ) 1 ×ˢ s] (1, y)) (𝓝[s] y) := fun y ↦
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun z hz ↦ hz.2
  have hfc : ∀ y ∈ K, ContinuousWithinAt f s y := fun y hy ↦
    (continuousWithinAt_inter (hU.mem_nhds (hKs hy).2)).1 (hf.continuousOn y (hKs hy))
  have hf'c : ∀ y ∈ K, ContinuousWithinAt (fderivWithin ℝ f s) s y := fun y hy ↦
    (continuousWithinAt_inter (hU.mem_nhds (hKs hy).2)).1
      ((hf.continuousOn_fderivWithin ((uniqueDiffOn_convex hs ⟨a, ha⟩).inter hU) le_rfl y
        (hKs hy)).congr (fun w hw ↦ (fderivWithin_inter (hU.mem_nhds hw.2)).symm)
        (fderivWithin_inter (hU.mem_nhds (hKs hy).2)).symm)
  obtain ⟨t, ht, ht01⟩ := (((hK.eventually_forall_of_forall_eventually
    (P := fun t x ↦ (t, x) ∈ Icc (0 : ℝ) 1 ×ˢ s → (1 - t) • a + t • x ∈ U ∧
      ‖f ((1 - t) • a + t • x) - f x‖ < ε / 2 ∧
      ‖t • fderivWithin ℝ f s ((1 - t) • a + t • x) - fderivWithin ℝ f s x‖ < ε / 2)
    fun y hy ↦ eventually_nhdsWithin_iff.1 <|
      (((hΦ y).mono_right nhdsWithin_le_nhds).eventually (hU.mem_nhds (hKs hy).2)).and <|
      ((((hfc y hy).tendsto.comp (hΦ y)).sub ((hfc y hy).tendsto.comp (hsnd y))).norm.eventually
        (gt_mem_nhds (by simpa using half_pos hε))).and <|
      ((((continuous_fst.tendsto (1, y)).mono_left nhdsWithin_le_nhds).smul
        ((hf'c y hy).tendsto.comp (hΦ y))).sub
        ((hf'c y hy).tendsto.comp (hsnd y))).norm.eventually
        (gt_mem_nhds (by simpa using half_pos hε))).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hQ := fun x (hx : x ∈ K) ↦ ht x hx ⟨⟨ht01.1.le, ht01.2.le⟩, (hKs hx).1⟩
  have hint : ∀ x ∈ K, (1 - t) • a + t • x ∈ interior s := fun x hx ↦
    hs.combo_interior_self_mem_interior ha (hKs hx).1 (sub_pos.2 ht01.2) ht01.1.le
      (sub_add_cancel 1 t)
  have hd : ∀ x ∈ K, fderiv ℝ (f ∘ fun x ↦ (1 - t) • a + t • x) x =
      t • fderivWithin ℝ f s ((1 - t) • a + t • x) := fun x hx ↦ by
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hint x hx))]
    exact (((hf.differentiableOn one_ne_zero _ ⟨interior_subset (hint x hx), (hQ x hx).1⟩)
      |>.differentiableAt (inter_mem (mem_interior_iff_mem_nhds.1 (hint x hx))
        (hU.mem_nhds (hQ x hx).1))).hasFDerivAt.comp x
      (((hasFDerivAt_id x).const_smul t).const_add ((1 - t) • a))).fderiv.trans (by ext v; simp)
  obtain ⟨g, hg, hgC, hgK⟩ := (hf.comp (by fun_prop : ContDiff ℝ 1 fun x : E ↦
    (1 - t) • a + t • x).contDiffOn fun x (hx : x ∈ (fun x : E ↦ (1 - t) • a + t • x) ⁻¹'
      (interior s ∩ U)) ↦ ⟨interior_subset hx.1, hx.2⟩).exists_contDiff_approx_of_isOpen
    ((isOpen_interior.inter hU).preimage (by fun_prop)) hK (fun x hx ↦ ⟨hint x hx, (hQ x hx).1⟩)
    (half_pos hε)
  refine ⟨g, hg, fun x hx ↦ closure_mono (convexHull_mono ((image_comp f _ _).trans_subset
    (image_mono ((image_preimage_subset _ _).trans (inter_subset_inter_left U interior_subset)))))
    (hgC x hx), fun x hx ↦ ⟨?_, ?_⟩⟩
  · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add (hgK x hx).1 (hQ x hx).2.1).trans_eq (add_halves ε))
  · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add (hgK x hx).2 (by rw [hd x hx]; exact (hQ x hx).2.2)).trans_eq (add_halves ε))
