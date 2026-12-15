/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Convex.Cone.Blunt
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.BumpEmbedding
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Openness
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.ChainRule
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Local time functions in charts

In a closed cone structure the cones vary upper semicontinuously, so a linear functional of the
chart at `x` that is strictly positive on the cone at `x` stays positive, uniformly in the norm, on
the cones at nearby points (`ConeStructure.IsClosedConeBundle.exists_eventually_mul_norm_le`). Along
a causal curve that stays there, the functional of the chart then increases at least as fast as the
chart moves: `c ‖φ (γ b) - φ (γ a)‖ ≤ l (φ (γ b) - φ (γ a))`, and the variation of the curve in the
chart is at most `(l (φ (γ b)) - l (φ (γ a))) / c`. These are the local time functions of the
limit-curve theorems (Minguzzi's locally anti-Lipschitz functions): they bound the length of causal
curves in a chart, and they pass the cone condition to uniform limits.

## i. Overview

A causal curve is only locally Lipschitz and differentiable almost everywhere, so the increase is
proved with the fundamental theorem of calculus for absolutely continuous functions. The same
argument shows that time functions, `C¹` functions whose differential is non-negative on the cones,
do not decrease along causal curves. A locally
Lipschitz curve in a finite-dimensional manifold is differentiable almost everywhere (Rademacher).

## ii. Key results

* `IsLocallyLipschitzCurveOn.ae_mdifferentiableWithinAt`: a locally Lipschitz curve is
  differentiable almost everywhere.
* `ConeStructure.IsClosedConeBundle.isClosed_insert_zero_cone`: each cone of a closed cone
  structure is closed once `0` is added.
* `ConeStructure.IsClosedConeBundle.exists_eventually_mul_norm_le`: a functional of the chart at
  `x` strictly positive on the cone at `x` bounds the chart norm on the cones near `x`.
* `ConeStructure.IsCausalCurveOn.mul_norm_sub_le`: along a causal curve the functional increases at
  least as fast as the chart moves.
* `ConeStructure.IsCausalCurveOn.eVariationOn_le`,
  `ConeStructure.IsCausalCurveOn.mul_eVariationOn_le`: the variation of a causal curve in the chart
  is bounded by the increase of the functional.
* `ConeStructure.IsCausalCurveOn.monotoneOn_comp_of_ae`,
  `ConeStructure.IsCausalCurveOn.strictMonoOn_comp_of_ae` use the differential only on the
  actual velocity almost everywhere and require regularity only along the curve.
* `ConeStructure.IsCausalCurveOn.monotoneOn_comp`,
  `ConeStructure.IsCausalCurveOn.strictMonoOn_comp`, `ConeStructure.CausalLE.le_of_mvfderiv_nonneg`,
  `ConeStructure.CausalPrec.lt_of_mvfderiv_pos`: a `C¹` function whose differential is
  non-negative (positive) on the cones does not decrease (increases) along causal curves and `J`
  (`<`). O'Neill proves it for smooth timelike curves; here it holds for the Lipschitz causal curves
  of every cone structure.

## iii. Table of contents

- A. Local time functions in charts
- B. Time functions along causal curves

## iv. References

* E. Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019) 1930001, arXiv:1709.06494: Theorem 2.10 (p. 27; locally anti-Lipschitz functions) and
  Theorem 2.12 (p. 27; the cone condition passes to uniform limits).
-/

/-!
## A. Local time functions in charts
-/

@[expose] public section

open Set Filter MeasureTheory
open Bundle (TotalSpace Trivialization)
open scoped Topology Manifold NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {γ : ℝ → M} {s : Set ℝ}

namespace IsLocallyLipschitzCurveOn

variable [IsManifold I 1 M] [FiniteDimensional ℝ E]

/-- A curve locally Lipschitz in charts on an interval is differentiable within the interval at
almost every parameter (Rademacher's theorem in charts). -/
lemma ae_mdifferentiableWithinAt (hs : s.OrdConnected) (h : IsLocallyLipschitzCurveOn I γ s) :
    ∀ᵐ t ∂(volume.restrict s), MDifferentiableWithinAt 𝓘(ℝ) I γ s t := by
  have hloc : ∀ t ∈ s, ∃ ε > 0, ∀ᵐ u ∂volume, u ∈ s ∩ Metric.ball t ε →
      MDifferentiableWithinAt 𝓘(ℝ) I γ s u := by
    intro t ht
    obtain ⟨U, hU, K, hmaps, hlip⟩ := h t ht
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hU
    refine ⟨ε, hε, ?_⟩
    filter_upwards [(hlip.mono hball).ae_differentiableWithinAt_of_mem] with u hu hus
    have hsub : Metric.ball t ε ∩ s ∈ 𝓝[s] u :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hus.2))
        self_mem_nhdsWithin
    have hsrc : γ u ∈ (chartAt H (γ t)).source := by
      rw [← extChartAt_source (I := I)]
      exact hmaps (hball ⟨hus.2, hus.1⟩)
    rw [mdifferentiableWithinAt_iff_target_of_mem_source hsrc,
      mdifferentiableWithinAt_iff_differentiableWithinAt]
    refine ⟨h.continuousOn _ hus.1, ?_⟩
    exact ((hu ⟨hus.2, hus.1⟩).mono_of_mem_nhdsWithin hsub)
  choose! ε hε hae using hloc
  obtain ⟨T, hTs, hTc, hcover⟩ : ∃ T ⊆ s, T.Countable ∧
      s ⊆ ⋃ t ∈ T, Metric.ball t (ε t) := by
    obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun t : s ↦ Metric.ball (t : ℝ) (ε t)) fun _ ↦ Metric.isOpen_ball
    refine ⟨Subtype.val '' T, fun _ ⟨t, _, ht⟩ ↦ ht ▸ t.2, hTc.image _, fun u hu ↦ ?_⟩
    have hu' : u ∈ ⋃ t : s, Metric.ball (t : ℝ) (ε t) :=
      mem_iUnion.2 ⟨⟨u, hu⟩, Metric.mem_ball_self (hε u hu)⟩
    rw [← hT] at hu'
    obtain ⟨t, htT, hut⟩ := mem_iUnion₂.1 hu'
    exact mem_iUnion₂.2 ⟨t, mem_image_of_mem _ htT, hut⟩
  rw [ae_restrict_iff' hs.measurableSet]
  have hall := (ae_ball_iff hTc).2 fun t ht ↦ hae t (hTs ht)
  filter_upwards [hall] with u hu hus
  obtain ⟨t, htT, hut⟩ := mem_iUnion₂.1 (hcover hus)
  exact hu t htT ⟨hus, hut⟩

end IsLocallyLipschitzCurveOn

namespace Manifold.ConeStructure

variable [IsManifold I 1 M] {C : ConeStructure I M}

/-- Each cone of a closed cone structure is closed once `0` is added. -/
lemma IsClosedConeBundle.isClosed_insert_zero_cone (hC : C.IsClosedConeBundle) (x : M) :
    IsClosed (insert (0 : TangentSpace I x) (C.cone x : Set (TangentSpace I x))) := by
  have hpre := hC.preimage (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) x)
  convert hpre using 1
  ext v
  simp [totalSet, or_comm]

/-- The derivative of a curve read in the chart at `x`, at a parameter where the curve is
differentiable within an interval with nonempty interior: the coordinates of its velocity in the
trivialization of `TM` at `x`. -/
lemma _root_.MDifferentiableWithinAt.hasDerivWithinAt_extChartAt_of_mem {x : M} {a b t : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ (Icc a b) t)
    (hsrc : γ t ∈ (chartAt H x).source) :
    HasDerivWithinAt (extChartAt I x ∘ γ) (Trivialization.continuousLinearMapAt ℝ
      (trivializationAt E (TangentSpace I) x) (γ t) (velocityWithin I γ (Icc a b) t).2)
      (Icc a b) t := by
  have hφ : MDifferentiableWithinAt I 𝓘(ℝ, E) (extChartAt I x) univ (γ t) :=
    (mdifferentiableAt_extChartAt hsrc).mdifferentiableWithinAt
  have hvel := velocityWithin_comp_mdifferentiableWithinAt (I := 𝓘(ℝ, E)) hφ hγ
    (mapsTo_univ _ _) (uniqueDiffOn_Icc hab t ht)
  rw [velocityWithin_model_space, mfderivWithin_univ,
    ← TangentBundle.continuousLinearMapAt_trivializationAt hsrc] at hvel
  have hdiff : DifferentiableWithinAt ℝ (extChartAt I x ∘ γ) (Icc a b) t :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.1 (hφ.comp t hγ (mapsTo_univ _ _))
  exact hdiff.hasDerivWithinAt.congr_deriv hvel

/-- **A local time function in a chart.** If a functional `l` of the chart at `x` satisfies
`c ‖w‖ ≤ l w` on the chart coordinates `w` of the cones over `W`, it increases along every causal
curve in `W` at least as fast as the chart moves:
`c ‖φ (γ b) - φ (γ a)‖ ≤ l (φ (γ b) - φ (γ a))`. -/
lemma IsCausalCurveOn.mul_norm_sub_le {x : M} {l : StrongDual ℝ E} {c : ℝ} (hc : 0 ≤ c)
    {W : Set M} (hW : W ⊆ (chartAt H x).source)
    (hl : ∀ y ∈ W, ∀ v ∈ C.cone y,
      c * ‖(trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y v‖ ≤
        l ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y v))
    {a b : ℝ} (hab : a ≤ b) (hγ : C.IsCausalCurveOn γ (Icc a b)) (hγW : MapsTo γ (Icc a b) W) :
    c * ‖extChartAt I x (γ b) - extChartAt I x (γ a)‖ ≤
      l (extChartAt I x (γ b) - extChartAt I x (γ a)) := by
  set e := trivializationAt E (TangentSpace I) x
  have hloc : LocallyLipschitzOn (Icc a b) (extChartAt I x ∘ γ) := by
    intro t ht
    obtain ⟨U, hU, K, -, hlip⟩ := hγ.isLocallyLipschitzCurveOn t ht
    have hsrc : γ t ∈ (extChartAt I x).source := by
      rw [extChartAt_source]
      exact hW (hγW ht)
    obtain ⟨N, hN, A, hA⟩ := (contMDiffAt_id (I := I) (n := 1) (x := γ t)).exists_dist_extChartAt_le
      le_rfl (mem_extChartAt_source (γ t)) hsrc
    refine ⟨A * K, U ∩ γ ⁻¹' N, inter_mem hU
      ((hγ.isLocallyLipschitzCurveOn.continuousOn _ ht).preimage_mem_nhdsWithin hN),
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
    calc dist (extChartAt I x (γ u)) (extChartAt I x (γ v))
        ≤ A * dist (extChartAt I (γ t) (γ u)) (extChartAt I (γ t) (γ v)) :=
          hA (γ u) hu.2 (γ v) hv.2
      _ ≤ A * (K * dist u v) := by
          gcongr
          exact hlip.dist_le_mul u hu.1 v hv.1
      _ = (A * K : ℝ≥0) * dist u v := by push_cast; ring
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact isCompact_Icc
  rcases eq_or_ne (extChartAt I x (γ b) - extChartAt I x (γ a)) 0 with h0 | h0
  · rw [h0, norm_zero, mul_zero, map_zero]
  obtain ⟨μ, hμ1, hμΔ⟩ := exists_dual_vector ℝ (extChartAt I x (γ b) - extChartAt I x (γ a))
    (norm_ne_zero_iff.2 h0)
  have hμΔ' : μ (extChartAt I x (γ b) - extChartAt I x (γ a)) =
      ‖extChartAt I x (γ b) - extChartAt I x (γ a)‖ := by simpa using hμΔ
  set L : StrongDual ℝ E := l - c • μ
  have hL : ∀ w : E, L w = l w - c * μ w := fun w ↦ by simp [L]
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ L (extChartAt I x (γ t))) a b := by
    rw [← uIcc_of_le hab] at hK
    exact (L.lipschitzWith.comp_lipschitzOnWith hK).absolutelyContinuousOnInterval
  have hint := hac.integral_deriv_eq_sub
  have hnonneg : 0 ≤ ∫ t in a..b, deriv (fun t ↦ L (extChartAt I x (γ t))) t := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
    filter_upwards [hγ.ae_mem_cone, ordConnected_Icc.ae_restrict_mem_interior,
      ae_restrict_mem measurableSet_Icc] with t ⟨hmd, hv⟩ hti htI
    rw [interior_Icc] at hti
    have hab' : a < b := hti.1.trans hti.2
    have hd := (hmd.hasDerivWithinAt_extChartAt_of_mem hab' htI (hW (hγW htI))).hasDerivAt
      (Icc_mem_nhds hti.1 hti.2)
    have hdL : HasDerivAt (fun t ↦ L (extChartAt I x (γ t)))
        (L (e.continuousLinearMapAt ℝ (γ t) (velocityWithin I γ (Icc a b) t).2)) t :=
      L.hasFDerivAt.comp_hasDerivAt t hd
    rw [Pi.zero_apply, hdL.deriv]
    have hbound := hl (γ t) (hγW htI) _ hv
    have hμle : μ (e.continuousLinearMapAt ℝ (γ t) (velocityWithin I γ (Icc a b) t).2) ≤
        ‖e.continuousLinearMapAt ℝ (γ t) (velocityWithin I γ (Icc a b) t).2‖ := by
      refine (le_abs_self _).trans ((μ.le_opNorm _).trans ?_)
      rw [hμ1, one_mul]
    have hcμ := mul_le_mul_of_nonneg_left hμle hc
    rw [hL]
    linarith
  rw [hint] at hnonneg
  rw [hL, hL] at hnonneg
  rw [map_sub, ← hμΔ', map_sub]
  linarith

/-- The variation in the chart at `x` of a causal curve in `W` is bounded by the increase of a
local time function `l` there: `var(φ ∘ γ, [a, b]) ≤ (l (φ (γ b)) - l (φ (γ a))) / c`. -/
lemma IsCausalCurveOn.eVariationOn_le {x : M} {l : StrongDual ℝ E} {c : ℝ} (hc : 0 < c)
    {W : Set M} (hW : W ⊆ (chartAt H x).source)
    (hl : ∀ y ∈ W, ∀ v ∈ C.cone y,
      c * ‖(trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y v‖ ≤
        l ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y v))
    {a b : ℝ} (hab : a ≤ b) (hγ : C.IsCausalCurveOn γ (Icc a b)) (hγW : MapsTo γ (Icc a b) W) :
    eVariationOn (extChartAt I x ∘ γ) (Icc a b) ≤
      ENNReal.ofReal ((l (extChartAt I x (γ b)) - l (extChartAt I x (γ a))) / c) := by
  rw [sub_div]
  refine eVariationOn.Icc_le_ofReal_sub (g := fun t ↦ l (extChartAt I x (γ t)) / c) hab
    fun u hu v hv huv ↦ ?_
  have h := (hγ.mono (Icc_subset_Icc hu.1 hv.2) ordConnected_Icc).mul_norm_sub_le hc.le hW hl
    huv (hγW.mono_left (Icc_subset_Icc hu.1 hv.2))
  rw [map_sub] at h
  rw [Function.comp_apply, Function.comp_apply, dist_comm, dist_eq_norm, ← sub_div,
    le_div_iff₀ hc]
  linarith [mul_comm c ‖extChartAt I x (γ v) - extChartAt I x (γ u)‖]

/-- The variation in the chart at `x` of a causal curve in `W` is bounded by the increase of a
local time function `l` there: `c · var(φ ∘ γ, [a, b]) ≤ l (φ (γ b)) - l (φ (γ a))`. -/
lemma IsCausalCurveOn.mul_eVariationOn_le {x : M} {l : StrongDual ℝ E} {c : ℝ} (hc : 0 < c)
    {W : Set M} (hW : W ⊆ (chartAt H x).source)
    (hl : ∀ y ∈ W, ∀ v ∈ C.cone y,
      c * ‖(trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y v‖ ≤
        l ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y v))
    {a b : ℝ} (hab : a ≤ b) (hγ : C.IsCausalCurveOn γ (Icc a b)) (hγW : MapsTo γ (Icc a b) W) :
    ENNReal.ofReal c * eVariationOn (extChartAt I x ∘ γ) (Icc a b) ≤
      ENNReal.ofReal (l (extChartAt I x (γ b)) - l (extChartAt I x (γ a))) := by
  calc ENNReal.ofReal c * eVariationOn (extChartAt I x ∘ γ) (Icc a b)
      ≤ ENNReal.ofReal c * ENNReal.ofReal
          ((l (extChartAt I x (γ b)) - l (extChartAt I x (γ a))) / c) := by
        gcongr
        exact hγ.eVariationOn_le hc hW hl hab hγW
    _ = ENNReal.ofReal (l (extChartAt I x (γ b)) - l (extChartAt I x (γ a))) := by
      rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne']

variable [FiniteDimensional ℝ E]

/-- In a closed cone structure, a functional of the chart at `x` strictly positive on the cone at
`x` is bounded below by a positive multiple of the chart norm on the cones at all points near `x`
(upper semicontinuity of the cones, through the compactness of the unit sphere). -/
lemma IsClosedConeBundle.exists_eventually_mul_norm_le (hC : C.IsClosedConeBundle) {x : M}
    {l : StrongDual ℝ E}
    (hl : ∀ v ∈ C.cone x, 0 < l v) :
    ∃ c > 0, ∀ᶠ y in 𝓝 x, ∀ v ∈ C.cone y,
      c * ‖(trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y v‖ ≤
        l ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y v) := by
  set e := trivializationAt E (TangentSpace I) x
  obtain ⟨c₀, hc₀, hmin⟩ := (C.cone x).exists_mul_norm_le_of_pos (E := E)
    (hC.isClosed_insert_zero_cone x) hl
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hsymm : ∀ w : E, e.symm x w = w := fun w ↦ by
    rw [← e.symmL_apply (R := ℝ) hx, TangentBundle.symmL_trivializationAt_eq_core
      (mem_chart_source H x)]
    exact tangentCoordChange_self (I := I) (v := w) (mem_extChartAt_source x)
  have hG : IsOpen (e.baseSet ×ˢ univ ∩ (fun z : M × E ↦
      (TotalSpace.mk' E z.1 (e.symm z.1 z.2) : TangentBundle I M)) ⁻¹'
        (C.totalSet ∪ {v : TangentBundle I M | v.2 = 0})ᶜ) :=
    e.continuousOn_symm.isOpen_inter_preimage (e.open_baseSet.prod isOpen_univ) hC.isOpen_compl
  have hP : ∀ w ∈ Metric.sphere (0 : E) 1, ∀ᶠ z : M × E in 𝓝 (x, w),
      (TotalSpace.mk' E z.1 (e.symm z.1 z.2) : TangentBundle I M) ∈
        C.totalSet ∪ {v : TangentBundle I M | v.2 = 0} → c₀ / 2 < l z.2 := by
    intro w hw
    have hw1 : ‖w‖ = 1 := by simpa using hw
    by_cases hZ : (TotalSpace.mk' E x (e.symm x w) : TangentBundle I M) ∈
        C.totalSet ∪ {v : TangentBundle I M | v.2 = 0}
    · have hwC : w ∈ C.cone x := by
        rcases hZ with h | h
        · have h' : e.symm x w ∈ C.cone x := h
          rwa [hsymm] at h'
        · have h' : e.symm x w = 0 := h
          rw [hsymm] at h'
          have h'' : w = (0 : E) := h'
          rw [h'', norm_zero] at hw1
          exact absurd hw1 zero_ne_one
      have hlt : c₀ / 2 < l w := by
        have := hmin w hwC
        rw [hw1, mul_one] at this
        linarith
      filter_upwards [(isOpen_lt continuous_const (l.continuous.comp continuous_snd)).mem_nhds
        (by exact hlt)] with z hz _
      exact hz
    · filter_upwards [hG.mem_nhds ⟨⟨hx, mem_univ _⟩, hZ⟩] with z hz hzZ
      exact absurd hzZ hz.2
  have hev := (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun y w ↦ (TotalSpace.mk' E y (e.symm y w) : TangentBundle I M) ∈
      C.totalSet ∪ {v : TangentBundle I M | v.2 = 0} → c₀ / 2 < l w) hP
  refine ⟨c₀ / 2, half_pos hc₀, ?_⟩
  filter_upwards [hev, e.open_baseSet.mem_nhds hx] with y hy hyb v hv
  rcases eq_or_ne (e.continuousLinearMapAt ℝ y v) 0 with h0 | h0
  · rw [h0, norm_zero, mul_zero, map_zero]
  have hn : 0 < ‖e.continuousLinearMapAt ℝ y v‖ := norm_pos_iff.2 h0
  have hu : ‖e.continuousLinearMapAt ℝ y v‖⁻¹ • e.continuousLinearMapAt ℝ y v ∈
      Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hsy : e.symm y (‖e.continuousLinearMapAt ℝ y v‖⁻¹ • e.continuousLinearMapAt ℝ y v) =
      ‖e.continuousLinearMapAt ℝ y v‖⁻¹ • v := by
    rw [← e.symmL_apply (R := ℝ) hyb, map_smul, e.symmL_continuousLinearMapAt hyb]
  have hmem : e.symm y (‖e.continuousLinearMapAt ℝ y v‖⁻¹ • e.continuousLinearMapAt ℝ y v) ∈
      C.cone y := by
    rw [hsy]
    exact (C.cone y).smul_mem (inv_pos.2 hn) hv
  have hlt := hy _ hu (Or.inl hmem)
  rw [map_smul, smul_eq_mul, lt_inv_mul_iff₀ hn, mul_comm] at hlt
  exact hlt.le

end Manifold.ConeStructure

/-!
## B. Time functions along causal curves
-/

section TimeFunction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Manifold.ConeStructure

variable [IsManifold I 1 M] {C : ConeStructure I M} {f : M → F}

/-- To test monotonicity on one causal curve it suffices to have a first derivative
continuous at its points and nonnegative on its velocity almost everywhere. -/
lemma IsCausalCurveOn.monotoneOn_comp_of_ae
    (hf : ∀ t ∈ s, ContMDiffAt I 𝓘(ℝ, F) 1 f (γ t)) (L : StrongDual ℝ F)
    (hL : ∀ᵐ t ∂(volume.restrict s), 0 ≤ L (mvfderiv I f (γ t) (velocity I γ t).2))
    (hγ : C.IsCausalCurveOn γ s) :
    MonotoneOn (fun t ↦ L (f (γ t))) s := by
  intro a ha b hb hab
  have hs : Icc a b ⊆ s := hγ.ordConnected.out ha hb
  have hγ' : C.IsCausalCurveOn γ (Icc a b) := hγ.mono hs ordConnected_Icc
  have hloc : LocallyLipschitzOn (Icc a b) (f ∘ γ) := by
    intro t ht
    obtain ⟨U, hU, K, -, hlip⟩ := hγ'.isLocallyLipschitzCurveOn t ht
    obtain ⟨N, hN, A, hA⟩ := (hf t (hs ht)).exists_dist_le le_rfl (mem_extChartAt_source (γ t))
    refine ⟨A * K, U ∩ γ ⁻¹' N, inter_mem hU
      ((hγ'.isLocallyLipschitzCurveOn.continuousOn _ ht).preimage_mem_nhdsWithin hN),
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
    calc dist (f (γ u)) (f (γ v))
        ≤ A * dist (extChartAt I (γ t) (γ u)) (extChartAt I (γ t) (γ v)) :=
          hA (γ u) hu.2 (γ v) hv.2
      _ ≤ A * (K * dist u v) := by
          gcongr
          exact hlip.dist_le_mul u hu.1 v hv.1
      _ = (A * K : ℝ≥0) * dist u v := by push_cast; ring
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact isCompact_Icc
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ L (f (γ t))) a b := by
    rw [← uIcc_of_le hab] at hK
    exact (L.lipschitzWith.comp_lipschitzOnWith hK).absolutelyContinuousOnInterval
  have hnonneg : 0 ≤ ∫ t in a..b, deriv (fun t ↦ L (f (γ t))) t := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
    filter_upwards [hγ'.ae_velocity_mem, ae_restrict_of_ae_restrict_of_subset hs hL,
      ae_restrict_mem measurableSet_Icc] with t ⟨hmd, _⟩ hdt hts
    have hd : HasDerivAt (fun t ↦ L (f (γ t))) (L (mvfderiv I f (γ t) (velocity I γ t).2)) t :=
      L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_comp_velocity
        ((hf t (hs hts)).mdifferentiableAt one_ne_zero) hmd)
    rw [Pi.zero_apply, hd.deriv]
    exact hdt
  rw [hac.integral_deriv_eq_sub] at hnonneg
  exact sub_nonneg.1 hnonneg

/-- **Time functions do not decrease along causal curves.** If a continuous linear functional `L`
of the differential of a `C¹` map `f` into a normed space is non-negative on the cones, `L ∘ f` does
not decrease along any causal curve: it is locally Lipschitz, and its derivative is non-negative
almost everywhere. -/
lemma IsCausalCurveOn.monotoneOn_comp (hf : ContMDiff I 𝓘(ℝ, F) 1 f) (L : StrongDual ℝ F)
    (hL : ∀ x, ∀ v ∈ C.cone x, 0 ≤ L (mvfderiv I f x v)) (hγ : C.IsCausalCurveOn γ s) :
    MonotoneOn (fun t ↦ L (f (γ t))) s := by
  refine hγ.monotoneOn_comp_of_ae (fun t _ ↦ hf (γ t)) L ?_
  filter_upwards [hγ.ae_velocity_mem] with t ht
  exact hL _ _ ht.2

/-- Positivity on the velocity almost everywhere suffices for strict increase.
A constant subinterval of positive length would contain a point of positive derivative. -/
lemma IsCausalCurveOn.strictMonoOn_comp_of_ae
    (hf : ∀ t ∈ s, ContMDiffAt I 𝓘(ℝ, F) 1 f (γ t)) (L : StrongDual ℝ F)
    (hL : ∀ᵐ t ∂(volume.restrict s), 0 < L (mvfderiv I f (γ t) (velocity I γ t).2))
    (hγ : C.IsCausalCurveOn γ s) :
    StrictMonoOn (fun t ↦ L (f (γ t))) s := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ s := hγ.ordConnected.out ha hb
  have hmono := hγ.monotoneOn_comp_of_ae hf L (hL.mono fun _ h ↦ h.le)
  refine (hmono ha hb hab.le).lt_of_ne fun heq ↦ ?_
  have heq' : L (f (γ a)) = L (f (γ b)) := heq
  have hconst : ∀ t ∈ Icc a b, L (f (γ t)) = L (f (γ a)) := fun t ht ↦
    le_antisymm ((hmono (hsub ht) hb ht.2).trans heq'.ge) (hmono ha (hsub ht) ht.1)
  have hne : (ae (volume.restrict (Icc a b))).NeBot := ae_restrict_neBot.2 (by simp [hab])
  obtain ⟨t, ⟨hmd, -⟩, hti, hv⟩ := ((hγ.mono hsub ordConnected_Icc).ae_velocity_mem.and
    (ordConnected_Icc.ae_restrict_mem_interior.and
      (ae_restrict_of_ae_restrict_of_subset hsub hL))).exists
  have hd : HasDerivAt (fun t ↦ L (f (γ t))) (L (mvfderiv I f (γ t) (velocity I γ t).2)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_comp_velocity
      ((hf t (hsub (interior_subset hti))).mdifferentiableAt one_ne_zero) hmd)
  have h0 : HasDerivAt (fun t ↦ L (f (γ t))) 0 t :=
    (hasDerivAt_const t (L (f (γ a)))).congr_of_eventuallyEq
      (Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hti) hconst)
  exact hv.ne' (hd.unique h0)

/-- **Time functions increase along causal curves.** If a continuous linear functional `L` of the
differential of a `C¹` map `f` is positive on the cones, `L ∘ f` increases strictly along every
causal curve: on a subinterval where it were constant its derivative would vanish, while the
velocity lies in the cones almost everywhere. -/
lemma IsCausalCurveOn.strictMonoOn_comp (hf : ContMDiff I 𝓘(ℝ, F) 1 f) (L : StrongDual ℝ F)
    (hL : ∀ x, ∀ v ∈ C.cone x, 0 < L (mvfderiv I f x v)) (hγ : C.IsCausalCurveOn γ s) :
    StrictMonoOn (fun t ↦ L (f (γ t))) s := by
  refine hγ.strictMonoOn_comp_of_ae (fun t _ ↦ hf (γ t)) L ?_
  filter_upwards [hγ.ae_velocity_mem] with t ht
  exact hL _ _ ht.2

/-- **Time functions do not decrease along `J`.** -/
lemma CausalLE.le_of_mvfderiv_nonneg (hf : ContMDiff I 𝓘(ℝ, F) 1 f) (L : StrongDual ℝ F)
    (hL : ∀ x, ∀ v ∈ C.cone x, 0 ≤ L (mvfderiv I f x v)) {p q : M} (h : C.CausalLE p q) :
    L (f p) ≤ L (f q) := by
  unfold CausalLE at h
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨γ, hγ, rfl, rfl⟩ := h
    exact ih.trans (hγ.monotoneOn_comp hf L hL ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      zero_le_one)

/-- **Time functions increase along O'Neill's `<`.** -/
lemma CausalPrec.lt_of_mvfderiv_pos (hf : ContMDiff I 𝓘(ℝ, F) 1 f) (L : StrongDual ℝ F)
    (hL : ∀ x, ∀ v ∈ C.cone x, 0 < L (mvfderiv I f x v)) {p q : M} (h : C.CausalPrec p q) :
    L (f p) < L (f q) := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  exact hγ.strictMonoOn_comp hf L hL ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one

end Manifold.ConeStructure

end TimeFunction
