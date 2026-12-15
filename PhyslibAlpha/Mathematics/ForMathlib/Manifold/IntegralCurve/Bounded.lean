/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.FlowSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Riemannian.Length

/-!
# Bounded vector fields on complete Riemannian manifolds

An orbit of a bounded field is Lipschitz in the intrinsic distance.

## i. Overview

At a finite
boundary point of its time domain it therefore has a limit. Local existence on a
common time interval near that limit lets the orbit continue. This works with corners.

## ii. Key results

* `IsMIntegralCurveOn.lipschitzOnWith_of_bound` needs no continuity of the field.
* `isMComplete_of_bounded_of_unique` separates continuation from the local ODE theory.
* `isMComplete_iff_isTangentToBoundary_of_bounded` characterizes completeness for
  bounded continuously differentiable fields.
* `IsMComplete.eq_zero_of_tendsto` identifies limits of complete orbits as equilibria.

## iii. Table of contents

- A. Bounded vector fields on complete Riemannian manifolds

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.FlowSmooth`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.Riemannian.Length`
-/

/-!
## A. Bounded vector fields on complete Riemannian manifolds
-/

@[expose] public section

open Set Filter MeasureTheory Manifold Bundle
open scoped Topology Manifold NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {v : (x : M) → TangentSpace I x} {γ : ℝ → M} {s : Set ℝ} {K : ℝ≥0}

open scoped ContDiff

/-- The metric derivative bounds endpoint distance by comparison with an affine
function. This estimate does not require finite dimension. -/
lemma edist_le_mul_of_norm_velocity_le {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn γ (Icc a b))
    (hd : ∀ t ∈ Ico a b, MDifferentiableAt 𝓘(ℝ) I γ t)
    (hb : ∀ t ∈ Ico a b, ‖(velocity I γ t).2‖ ≤ K) :
    edist (γ a) (γ b) ≤ K * edist a b := by
  let f : M → ℝ := fun x ↦ (edist (γ a) x).toReal
  have him := isPreconnected_Icc.image γ hc
  have ha := mem_image_of_mem γ (left_mem_Icc.2 hab)
  have hf : LipschitzOnWith 1 f (γ '' Icc a b) := lipschitzOnWith_toReal_edist him ha
  have hfc := hf.continuousOn.comp hc (mapsTo_image _ _)
  have hB : ∀ x ∈ Ico a b, HasDerivWithinAt (fun t ↦ (K : ℝ) * (t - a)) K (Ici x) x := by
    intro x _
    simpa using (((hasDerivAt_id' x).sub_const a).const_mul (K : ℝ)).hasDerivWithinAt
      (s := Ici x)
  have hbound : f (γ b) ≤ K * (b - a) := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary hfc (B' := fun _ ↦ K)
      (B := fun t ↦ (K : ℝ) * (t - a)) (by simp [f]) (by fun_prop) hB
      (fun x hx r hr ↦ ?_) (right_mem_Icc.2 hab)
    have ht := (hd x hx).tendsto_edist_div.mono_left (nhdsGT_le_nhdsNE x)
    refine Eventually.frequently ?_
    filter_upwards [Ioc_mem_nhdsGT hx.2, ht.eventually (gt_mem_nhds ((hb x hx).trans_lt hr))]
      with y hy hlt
    have hy' := mem_image_of_mem γ (mem_Icc.2 ⟨hx.1.trans hy.1.le, hy.2⟩)
    have hx' := mem_image_of_mem γ (Ico_subset_Icc_self hx)
    have he := hf hy' hx'
    rw [ENNReal.coe_one, one_mul] at he
    have hle := ENNReal.toReal_mono (him.edist_ne_top hy' hx') he
    rw [← dist_edist, Real.dist_eq] at hle
    rw [slope_def_field]
    rw [abs_of_pos (sub_pos.2 hy.1)] at hlt
    exact (div_le_div_of_nonneg_right ((le_abs_self _).trans hle)
      (sub_nonneg.2 hy.1.le)).trans_lt hlt
  rw [edist_dist a, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
  have he := ENNReal.ofReal_le_ofReal hbound
  unfold f at he
  rwa [ENNReal.ofReal_toReal (him.edist_ne_top ha (mem_image_of_mem γ (right_mem_Icc.2 hab))),
    ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal] at he

/-- A bound along the orbit is enough for intrinsic Lipschitz continuity. -/
lemma IsMIntegralCurveOn.lipschitzOnWith_of_bound (h : IsMIntegralCurveOn γ v s)
    (hs : s.OrdConnected) (ho : IsOpen s) (hb : ∀ t ∈ s, ‖v (γ t)‖ ≤ K) :
    LipschitzOnWith K γ s := by
  intro a ha b hb'
  wlog hab : a ≤ b generalizing a b
  · rw [edist_comm, edist_comm a]
    exact this hb' ha (le_of_not_ge hab)
  have hsub := hs.out ha hb'
  have hat : ∀ t ∈ Ico a b, IsMIntegralCurveAt γ v t := fun _ ht ↦
    h.isMIntegralCurveAt (ho.mem_nhds (hsub (Ico_subset_Icc_self ht)))
  refine edist_le_mul_of_norm_velocity_le hab (h.continuousOn.mono hsub)
    (fun t ht ↦ (hat t ht).mdifferentiableAt.self_of_nhds) fun t ht ↦ ?_
  rw [(hat t ht).velocity_eventuallyEq.self_of_nhds]
  exact hb _ (hsub (Ico_subset_Icc_self ht))

/-- Uniform local existence near every point and uniqueness on intervals suffice for
continuation of bounded fields. The time bound may depend on the neighbourhood. -/
lemma isMComplete_of_bounded_of_unique [CompleteSpace M] (hb : ∀ x, ‖v x‖ ≤ K)
    (hu : ∀ {A : Set ℝ} {f g : ℝ → M} {t}, IsPreconnected A → t ∈ A →
      IsMIntegralCurveOn f v A → IsMIntegralCurveOn g v A → f t = g t → EqOn f g A)
    (hl : ∀ y, ∃ ε > (0 : ℝ), ∀ᶠ z in 𝓝 y,
      ∃ η : ℝ → M, η 0 = z ∧ IsMIntegralCurveOn η v (Ioo (-ε) ε)) : IsMComplete v := by
  classical
  intro x
  let D := maximalIntegralCurveDomain v x
  let g := maximalIntegralCurve v x
  have h0 : 0 ∈ D := zero_mem_maximalIntegralCurveDomain v x
  have he : ∀ {A : Set ℝ} {f : ℝ → M}, IsPreconnected A → 0 ∈ A → f 0 = x →
      IsMIntegralCurveOn f v A → EqOn g f A := by
    intro A f hA ha hx hf t ht
    have h : t ∈ maximalIntegralCurveDomain v x := ⟨f, A, hA, ha, ht, hx, hf⟩
    unfold g
    rw [maximalIntegralCurve, dite_eq_left h]
    obtain ⟨B, hB, hB0, hBt, hy, hg⟩ := h.choose_spec
    exact hu (isPreconnected_iff_ordConnected.2 (hB.ordConnected.inter hA.ordConnected))
      ⟨hB0, ha⟩ (hg.mono inter_subset_left) (hf.mono inter_subset_right)
      (hy.trans hx.symm) ⟨hBt, ht⟩
  have hstep : ∀ t ∈ D, ∀ ε > (0 : ℝ), ∀ η : ℝ → M, η 0 = g t →
      IsMIntegralCurveOn η v (Ioo (-ε) ε) →
      let B := {u | u - t ∈ Ioo (-ε) ε}
      B ⊆ D ∧ IsMIntegralCurveOn g v B := by
    rintro t ⟨f, A, hA, h0A, htA, hx, hf⟩ ε hε η hη0 hη B
    have htB : t ∈ B := by simp [B, hε]
    have hB : B.OrdConnected := ⟨fun a ha b hb c hc ↦
      ordConnected_Ioo.out ha hb ⟨by linarith [hc.1], by linarith [hc.2]⟩⟩
    have hηB : IsMIntegralCurveOn (η ∘ (· - t)) v B := isMIntegralCurveOn_comp_sub.2 hη
    have hfg : f t = (η ∘ (· - t)) t := by
      rw [Function.comp_apply, sub_self, hη0]
      exact (he hA h0A hx hf htA).symm
    have heq := hu (isPreconnected_iff_ordConnected.2 (hA.ordConnected.inter hB))
      ⟨htA, htB⟩ (hf.mono inter_subset_left) (hηB.mono inter_subset_right) hfg
    have hgl := hf.piecewise hA.ordConnected hB hηB ⟨t, htA, htB⟩ heq
    have hAB := hA.union t htA htB (isPreconnected_iff_ordConnected.2 hB)
    have hx' := (A.piecewise_eq_of_mem f (η ∘ (· - t)) h0A).trans hx
    exact ⟨fun u hu ↦ ⟨_, _, hAB, Or.inl h0A, Or.inr hu, hx', hgl⟩,
      (hgl.congr (he hAB (Or.inl h0A) hx' hgl)).mono subset_union_right⟩
  have hopen : ∀ t ∈ D, D ∈ 𝓝 t ∧ IsMIntegralCurveAt g v t := by
    intro t ht
    obtain ⟨ε, hε, hloc⟩ := hl (g t)
    obtain ⟨η, hη0, hη⟩ := hloc.self_of_nhds
    obtain ⟨hsub, hη'⟩ := hstep t ht ε hε η hη0 hη
    have hn : {u | u - t ∈ Ioo (-ε) ε} ∈ 𝓝 t :=
      (isOpen_Ioo.preimage (continuous_id.sub continuous_const)).mem_nhds (by simp [hε])
    exact ⟨mem_of_superset hn hsub, hη'.isMIntegralCurveAt hn⟩
  have ho : IsOpen D := isOpen_iff_mem_nhds.2 fun t ht ↦ (hopen t ht).1
  have hg : IsMIntegralCurveOn g v D :=
    IsMIntegralCurveAt.isMIntegralCurveOn (fun t ht ↦ (hopen t ht).2)
  have hL := hg.lipschitzOnWith_of_bound (ordConnected_maximalIntegralCurveDomain v x)
    ho (fun _ _ ↦ hb _)
  have hclosed : IsClosed D := by
    refine isClosed_of_closure_subset fun t ht ↦ ?_
    have hn := mem_closure_iff_nhdsWithin_neBot.1 ht
    have hc : Cauchy (𝓝[D] t) := cauchy_nhds.mono nhdsWithin_le_nhds
    obtain ⟨y, hy⟩ := cauchy_map_iff_exists_tendsto.1
      (hc.map_of_le hL.uniformContinuousOn inf_le_right)
    obtain ⟨ε, hε, hloc⟩ := hl y
    have hnear : ∀ᶠ u in 𝓝[D] t, t - u ∈ Ioo (-ε) ε :=
      mem_nhdsWithin_of_mem_nhds
        ((isOpen_Ioo.preimage (continuous_const.sub continuous_id)).mem_nhds (by simp [hε]))
    obtain ⟨u, ⟨hu, hu'⟩, η, hη0, hη⟩ :=
      ((hnear.and (eventually_mem_nhdsWithin)).and (hy.eventually hloc)).exists
    exact (hstep u hu' ε hε η hη0 hη).1 hu
  have hD := (IsClopen.eq_univ (s := D) ⟨hclosed, ho⟩ ⟨0, h0⟩)
  exact ⟨g, maximalIntegralCurve_zero v x, isMIntegralCurve_iff_isMIntegralCurveOn.2 (hD ▸ hg)⟩

/-- For a bounded `C¹` field on a complete manifold, tangency to the boundary is
necessary and sufficient for completeness. -/
lemma isMComplete_iff_isTangentToBoundary_of_bounded [CompleteSpace M] [CompleteSpace E]
    (hv : CMDiff 1 (T% v)) (hb : ∀ x, ‖v x‖ ≤ K) :
    IsMComplete v ↔ IsTangentToBoundary v := by
  refine ⟨isTangentToBoundary_of_isMComplete hv, fun ht ↦
    isMComplete_of_bounded_of_unique hb (fun hs h0 ↦
      isMIntegralCurveOn_eqOn_of_contMDiffAt hs h0 (fun _ _ ↦ hv _)) ?_⟩
  intro y
  obtain ⟨ε, hε, U, hU, hy, hD, _⟩ := exists_continuousOn_maximalIntegralCurve hv ht y
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hU.mem_nhds hy] with z hz
  exact ⟨_, maximalIntegralCurve_zero v z, (isMIntegralCurveOn_maximalIntegralCurve hv z).mono
    (fun t ht ↦ hD (by exact ⟨ht, hz⟩ : (t, z) ∈ Ioo (-ε) ε ×ˢ U))⟩

/-- Bounded smooth fields on complete boundaryless manifolds generate smooth global
flows. The differentiability order may be any positive natural number or infinity. -/
lemma contMDiff_maximalIntegralCurve_of_bounded [CompleteSpace M] [CompleteSpace E]
    [BoundarylessManifold I M] {n : ℕ∞} [IsManifold I n M] (hn : 1 ≤ n)
    (hv : CMDiff n (T% v)) (hb : ∀ x, ‖v x‖ ≤ K) :
    IsMComplete v ∧ ContMDiff (𝓘(ℝ, ℝ).prod I) I n
      (fun p : ℝ × M ↦ maximalIntegralCurve v p.2 p.1) := by
  have hv1 : CMDiff 1 (T% v) := hv.of_le (by exact_mod_cast hn)
  have hc := (isMComplete_iff_isTangentToBoundary_of_bounded hv1 hb).2
    (isTangentToBoundary_of_boundaryless v)
  exact ⟨hc, hc.contMDiff_maximalIntegralCurve hn hv⟩

/-- A unit field gives a one-Lipschitz orbit of length exactly elapsed time. -/
lemma IsMIntegralCurve.lipschitzWith_and_pathELength_eq (h : IsMIntegralCurve γ v)
    (hu : ∀ t, ‖v (γ t)‖ = 1) :
    LipschitzWith 1 γ ∧ ∀ a b, pathELength I γ a b = ENNReal.ofReal (b - a) := by
  have hat := h.isMIntegralCurveOn univ
  refine ⟨lipschitzOnWith_univ.1 (hat.lipschitzOnWith_of_bound ordConnected_univ isOpen_univ
    (fun t _ ↦ (hu t).le)), fun a b ↦ ?_⟩
  have he : ∀ t, ‖mfderiv 𝓘(ℝ) I γ t (1 : ℝ)‖ₑ = 1 := by
    intro t
    rw [(hat.isMIntegralCurveAt (t₀ := t) univ_mem).mfderiv.self_of_nhds, ← ofReal_norm,
      hu, ENNReal.ofReal_one]
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  calc
    _ = ∫⁻ _ in Icc a b, (1 : ℝ≥0∞) := lintegral_congr (fun t ↦ he t)
    _ = _ := by simp

section Equilibria

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [T2Space N] [CompleteSpace E] {w : (x : N) → TangentSpace I x} {x y : N}

/-- Every limit along a translation-invariant filter of a complete orbit is fixed by
all time maps, hence is a zero of the field. No auxiliary metric is needed. -/
lemma IsMComplete.eq_zero_of_tendsto (hc : IsMComplete w) (hw : CMDiff 1 (T% w))
    {l : Filter ℝ} [l.NeBot] (hl : ∀ s : ℝ, Tendsto (s + ·) l l)
    (hy : Tendsto (maximalIntegralCurve w x) l (𝓝 y)) : w y = 0 := by
  refine (hc.forall_maximalIntegralCurve_eq_self_iff hw).1 fun s ↦ ?_
  have hflow : Continuous (fun z ↦ maximalIntegralCurve w z s) :=
    (hc.toFlow hw).cont'.comp (continuous_const.prodMk continuous_id)
  have hlim := (hflow.tendsto y).comp hy
  exact tendsto_nhds_unique hlim ((hy.comp (hl s)).congr
    (fun t ↦ hc.maximalIntegralCurve_add hw s t x))

/-- A complete orbit cannot have a future endpoint where the field is nonzero. -/
lemma IsMComplete.not_tendsto_atTop (hc : IsMComplete w) (hw : CMDiff 1 (T% w))
    (hne : w y ≠ 0) : ¬ Tendsto (maximalIntegralCurve w x) atTop (𝓝 y) := fun h ↦
  hne (hc.eq_zero_of_tendsto hw (fun s ↦ tendsto_atTop_add_const_left _ s tendsto_id) h)

/-- A complete orbit cannot have a past endpoint where the field is nonzero. -/
lemma IsMComplete.not_tendsto_atBot (hc : IsMComplete w) (hw : CMDiff 1 (T% w))
    (hne : w y ≠ 0) : ¬ Tendsto (maximalIntegralCurve w x) atBot (𝓝 y) := fun h ↦
  hne (hc.eq_zero_of_tendsto hw (fun s ↦ tendsto_atBot_add_const_left _ s tendsto_id) h)

end Equilibria
