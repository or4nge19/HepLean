/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.LimitCurve
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Riemannian.ArcLength

/-!
# Fixed-parameter limits of causal curves

A common intrinsic Lipschitz bound upgrades pointwise convergence to uniform convergence
on compact intervals.

## i. Overview

A common positive lower bound for speed prevents collapse.

## ii. Key results

* `IsLocallyLipschitzCurveOn.mul_le_eVariationOn_of_le_speed` integrates a lower speed bound.
* `Manifold.ConeStructure.IsClosedConeBundle.isCausalCurveOn_of_tendstoLocallyUniformlyOn`
  requires local Lipschitz regularity of the limit and a lower bound for approximating speeds.
* `Manifold.ConeStructure.IsClosedConeBundle.isCausalCurveOn_of_tendsto_of_le_speed`
  gives causality of the prescribed limit, without passing to a subsequence or reparametrizing.
* `Manifold.ConeStructure.IsCausalCurveOn.exists_orderIso_unitSpeed` preserves causality and
  absence of endpoints when passing to arc length.

## iii. Table of contents

- A. Fixed-parameter limits of causal curves

## iv. References

* `Mathlib.Topology.MetricSpace.UniformConvergence`
* `Mathlib.Topology.UniformSpace.Ascoli`
* `Mathlib.Topology.UniformSpace.CompactConvergence`
-/

/-!
## A. Fixed-parameter limits of causal curves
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
  [FiniteDimensional ℝ E] {s : Set ℝ} {a b κ : ℝ}

/-- The quantitative noncollapse estimate on every compact subinterval. -/
lemma IsLocallyLipschitzCurveOn.mul_le_eVariationOn_of_le_speed {γ : ℝ → M}
    (h : IsLocallyLipschitzCurveOn I γ s) (hsub : Icc a b ⊆ s) (hκ : 0 ≤ κ)
    (hv : ∀ᵐ t ∂volume.restrict s, κ ≤ ‖(velocity I γ t).2‖) :
    ENNReal.ofReal (κ * (b - a)) ≤ eVariationOn γ (Icc a b) := by
  rw [(h.mono hsub).eVariationOn_eq_pathELength, pathELength_eq_lintegral_mfderiv_Icc,
    ENNReal.ofReal_mul hκ, ← Real.volume_Icc]
  calc
    _ = ∫⁻ _ in Icc a b, ENNReal.ofReal κ := by simp
    _ ≤ _ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hv] with t ht
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ht

/-- A common Lipschitz bound upgrades pointwise convergence to uniform convergence
on every compact subset of the domain. -/
lemma LipschitzOnWith.tendstoUniformlyOn_of_tendsto {A X ι : Type*}
    [PseudoEMetricSpace A] [PseudoEMetricSpace X] {l : Filter ι} {U : Set A}
    {f : ι → A → X} {g : A → X} {K : ℝ≥0}
    (hf : ∀ i, LipschitzOnWith K (f i) U) (hc : IsCompact U)
    (hp : ∀ x ∈ U, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) : TendstoUniformlyOn f g l U := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 hc
  let F : ι → U → X := fun i ↦ U.domRestrict (f i)
  have he : Equicontinuous F :=
    (LipschitzWith.uniformEquicontinuous F K fun i ↦ (hf i).to_restrict).equicontinuous
  have hpt : Tendsto F l (𝓝 (U.domRestrict g)) := tendsto_pi_nhds.2 fun u ↦ hp u u.2
  exact tendstoUniformlyOn_iff_restrict.2
    (UniformFun.tendsto_iff_tendstoUniformly.1 ((he.tendsto_uniformFun_iff_pi _ _).2 hpt))

/-- The locally uniform limit of causal curves with a common lower speed bound is
causal if it is locally Lipschitz. No upper bound on the approximating speeds is needed. -/
lemma Manifold.ConeStructure.IsClosedConeBundle.isCausalCurveOn_of_tendstoLocallyUniformlyOn
    {C : ConeStructure I M} (hC : C.IsClosedConeBundle) {γ : ℕ → ℝ → M} {Γ : ℝ → M}
    (hγ : ∀ n, C.IsCausalCurveOn (γ n) s) (hLL : IsLocallyLipschitzCurveOn I Γ s)
    (hκ : 0 < κ) (hv : ∀ n, ∀ᵐ t ∂volume.restrict s, κ ≤ ‖(velocity I (γ n) t).2‖)
    (hp : TendstoLocallyUniformlyOn γ Γ atTop s) : C.IsCausalCurveOn Γ s := by
  have hs := (hγ 0).ordConnected
  refine hC.isCausalCurveOn_of_tendsto_edist (Ψ := id) (σ := fun _ ↦ id) (fun x ↦ ?_)
    hs (Eventually.of_forall hγ) (fun _ ↦ monotoneOn_id) (fun _ ↦ continuousOn_id)
    (fun _ ↦ mapsTo_id _) hLL hκ (fun a ha b hb _ ↦ Eventually.of_forall fun n ↦ ?_)
    (fun _ hx ↦ hp.tendsto_at hx) (fun a b hsub W hW hm ↦ ?_)
  · obtain ⟨U, hU, A, _B, hu⟩ := exists_edist_extChartAt_bounds I x
    exact ⟨U, hU, A, fun y hy z hz ↦ (hu y hy z hz).1⟩
  · exact (hγ n).isLocallyLipschitzCurveOn.mul_le_eVariationOn_of_le_speed
      (hs.out ha hb) hκ.le (hv n)
  · let G : C(Icc a b, M) := ⟨_, (hLL.continuousOn.mono hsub).domRestrict⟩
    let F : ℕ → C(Icc a b, M) := fun n ↦ ⟨_, ((hγ n).continuousOn.mono hsub).domRestrict⟩
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      isCompact_Icc).1 (hp.mono hsub)
    have hlim : Tendsto F atTop (𝓝 G) := ContinuousMap.tendsto_iff_tendstoUniformly.2
      (tendstoUniformlyOn_iff_restrict.1 hu)
    have hG : MapsTo G univ W := fun x _ ↦ hm x.2
    filter_upwards [hlim.eventually (ContinuousMap.eventually_mapsTo isCompact_univ hW hG)]
      with n hn x hx
    exact hn (x := ⟨x, hx⟩) trivial

/-- **Fixed-parameter limit theorem.** Pointwise limits of uniformly Lipschitz causal
curves of uniformly positive almost everywhere speed are causal for closed cones. -/
lemma Manifold.ConeStructure.IsClosedConeBundle.isCausalCurveOn_of_tendsto_of_le_speed
    {C : ConeStructure I M} (hC : C.IsClosedConeBundle) {γ : ℕ → ℝ → M} {Γ : ℝ → M}
    (hγ : ∀ n, C.IsCausalCurveOn (γ n) s) {L : ℝ≥0} (hL : ∀ n, LipschitzOnWith L (γ n) s)
    (hκ : 0 < κ) (hv : ∀ n, ∀ᵐ t ∂volume.restrict s, κ ≤ ‖(velocity I (γ n) t).2‖)
    (hp : ∀ t ∈ s, Tendsto (fun n ↦ γ n t) atTop (𝓝 (Γ t))) :
    C.IsCausalCurveOn Γ s := by
  have hs := (hγ 0).ordConnected
  have hΓ : LipschitzOnWith L Γ s := fun x hx y hy ↦
    le_of_tendsto ((hp x hx).edist (hp y hy)) (Eventually.of_forall fun n ↦ hL n hx hy)
  have hLL : IsLocallyLipschitzCurveOn I Γ s :=
    isLocallyLipschitzCurveOn_iff_locallyLipschitzOn_edist.2
      (fun _ _ ↦ ⟨L, s, self_mem_nhdsWithin, hΓ⟩)
  refine hC.isCausalCurveOn_of_tendstoLocallyUniformlyOn hγ hLL hκ hv
    (tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx ↦ ?_)
  obtain ⟨a, b, hsub, hab⟩ := hs.exists_Icc_mem_nhdsWithin hx
  exact ⟨_, hab, LipschitzOnWith.tendstoUniformlyOn_of_tendsto (fun n ↦ (hL n).mono hsub)
    isCompact_Icc (fun t ht ↦ hp t (hsub ht))⟩

/-- Arc length reparametrization for closed cones, preserving both inextendible ends.
The increasing inverse need not be Lipschitz. -/
lemma Manifold.ConeStructure.IsCausalCurveOn.exists_orderIso_unitSpeed
    {C : ConeStructure I M} {γ : ℝ → M} {t : ℝ}
    (h : C.IsCausalCurveOn γ s) (hC : C.IsClosedConeBundle) (ht : t ∈ s) :
    let V := variationOnFromTo γ s t
    ∃ (σ : (V '' s) ≃o s) (η : ℝ → M), (∀ u, V (σ u) = (u : ℝ)) ∧
      (∀ u : V '' s, η (u : ℝ) = γ (σ u)) ∧ C.IsCausalCurveOn η (V '' s) ∧
      LipschitzOnWith 1 η (V '' s) ∧
      (∀ a ∈ V '' s, ∀ b ∈ V '' s, a ≤ b → pathELength I η a b = ENNReal.ofReal (b - a)) ∧
      (∀ᵐ u ∂volume.restrict (V '' s), ‖(velocity I η u).2‖ = 1) ∧
      (IsFutureInextendibleOn γ s → IsFutureInextendibleOn η (V '' s)) ∧
      (IsPastInextendibleOn γ s → IsPastInextendibleOn η (V '' s)) := by
  classical
  intro V
  have hs := h.ordConnected
  have hγ := h.isLocallyLipschitzCurveOn
  have hv := hγ.locallyBoundedVariationOn hs
  have hn : ∀ᵐ u ∂volume.restrict s, (velocity I γ u).2 ≠ 0 := by
    filter_upwards [h.ae_velocity_mem] with u hu he
    exact C.blunt _ (he ▸ hu.2)
  obtain ⟨σ, η, he, heη, hL, hlen, hu⟩ := hγ.exists_orderIso_unitSpeed hs ht hn
  have hS : (V '' s).OrdConnected := ((isPreconnected_iff_ordConnected.2 hs).image V
    (hv.continuousOn_variationOnFromTo hs h.continuousOn ht)).ordConnected
  let τ := fun r : ℝ ↦ if hr : r ∈ V '' s then (σ ⟨r, hr⟩ : ℝ) else t
  have hτ : ∀ u : V '' s, τ u = σ u := fun u ↦ dite_eq_left u.2
  have hm : MonotoneOn τ (V '' s) := by
    intro x hx y hy hxy
    rw [hτ ⟨x, hx⟩, hτ ⟨y, hy⟩]
    exact σ.monotone hxy
  have hc : ContinuousOn τ (V '' s) := by
    rw [continuousOn_iff_continuous_domRestrict,
      (funext hτ : (V '' s).domRestrict τ = Subtype.val ∘ σ)]
    exact continuous_subtype_val.comp σ.continuous
  have hmap : MapsTo τ (V '' s) s := fun x hx ↦ (hτ ⟨x, hx⟩).symm ▸ (σ ⟨x, hx⟩).2
  have heq : EqOn (γ ∘ τ) η (V '' s) := fun x hx ↦
    (congrArg γ (hτ ⟨x, hx⟩)).trans (heη ⟨x, hx⟩).symm
  have hLL : IsLocallyLipschitzCurveOn I η (V '' s) :=
    isLocallyLipschitzCurveOn_iff_locallyLipschitzOn_edist.2
      (fun _ _ ↦ ⟨1, _, self_mem_nhdsWithin, hL⟩)
  refine ⟨σ, η, he, heη, ?_, hL, hlen, hu, ?_, ?_⟩
  · refine hC.isCausalCurveOn_of_tendsto_edist (Ψ := id) (σ := fun _ ↦ τ) (γ := fun _ ↦ γ)
      (fun x ↦ ?_) hS (Eventually.of_forall fun _ ↦ h) (fun _ ↦ hm) (fun _ ↦ hc)
      (fun _ ↦ hmap) hLL zero_lt_one (fun a ha b hb hab ↦ Eventually.of_forall fun _ ↦ ?_)
      (fun x hx ↦ ?_) (fun a b hsub W _ hW ↦ Eventually.of_forall fun _ x hx ↦ ?_)
    · obtain ⟨U, hU, A, _B, hU'⟩ := exists_edist_extChartAt_bounds I x
      exact ⟨U, hU, A, fun y hy z hz ↦ (hU' y hy z hz).1⟩
    · have hV : ∀ x ∈ V '' s, variationOnFromTo γ s t (τ x) = x := fun x hx ↦
        (congrArg V (hτ ⟨x, hx⟩)).trans (he ⟨x, hx⟩)
      rw [Function.id_comp, hv.eVariationOn_eq_ofReal_sub hs ht (hmap ha) (hmap hb)
        (hm ha hb hab), hV a ha, hV b hb, one_mul]
    · rw [← heq hx]
      exact tendsto_const_nhds
    · exact (congrArg (· ∈ W) (heq (hsub hx))).mpr (hW hx)
  · intro hin x hx hlim
    have htop := tendsto_atTop_atTop_of_monotone σ.symm.monotone
      (fun u ↦ ⟨σ u, (σ.symm_apply_apply u).ge⟩)
    exact hin x hx ((hlim.comp htop).congr (fun u ↦
      (heη (σ.symm u)).trans (congrArg (fun y : s ↦ γ y) (σ.apply_symm_apply u))))
  · intro hin x hx hlim
    have hbot := tendsto_atBot_atBot_of_monotone σ.symm.monotone
      (fun u ↦ ⟨σ u, (σ.symm_apply_apply u).le⟩)
    exact hin x hx ((hlim.comp hbot).congr (fun u ↦
      (heη (σ.symm u)).trans (congrArg (fun y : s ↦ γ y) (σ.apply_symm_apply u))))
