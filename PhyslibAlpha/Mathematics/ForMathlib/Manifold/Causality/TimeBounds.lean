/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Steep

/-!
# Local metric estimates for time functions

The endpoints in the local bounds are compared by the ambient causal relation.

## i. Overview

A connector can leave the coordinate neighbourhood. We stop it at the first time
its distance from the starting point equals the endpoint distance.

## ii. Key results

* `IsTemporalFunction.exists_eventually_mul_norm_le` proves coercivity by compactness
  of the model sphere for a closed cone bundle, including at a corner.
* `IsTemporalFunction.isLocallyAntiLipschitz` gives the lower bound on causal pairs.
  The upper bound on all nearby pairs is Mathlib's `LocallyLipschitz`, obtained from
  `ContMDiff.locallyLipschitz_of_normedSpace` applied to the temporal function.

## iii. Table of contents

- A. Local metric estimates for time functions

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Steep`
-/

/-!
## A. Local metric estimates for time functions
-/

@[expose] public section

open Set Filter Manifold Bundle
open scoped Topology Manifold NNReal ENNReal

namespace Manifold.ConeStructure

section Coercivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {C : ConeStructure I M} {T : M → ℝ}

/-- The differential controls the auxiliary norm on all nearby cones. Only closedness
of the cone bundle with the zero section is needed, even for empty fibres. -/
lemma IsTemporalFunction.exists_eventually_mul_norm_le [FiniteDimensional ℝ E]
    (h : C.IsTemporalFunction T) (hC : C.IsClosedConeBundle) (x : M) :
    ∃ c > 0, ∀ᶠ y in 𝓝 x, ∀ v ∈ C.cone y, c * ‖v‖ ≤ mvfderiv I T y v := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  let K := C.totalSet ∪ {v : TangentBundle I M | v.2 = 0}
  let D : TangentBundle I M → ℝ := fun v ↦ mvfderiv I T v.1 v.2
  have hD : Continuous D :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := 0)).continuous.comp
      (h.1.continuous_tangentMap le_rfl)
  let N : TangentBundle I M → ℝ := fun v ↦ ‖v.2‖
  have hN : Continuous N := by
    have hc := Continuous.inner_bundle (F := E) (E := TangentSpace I)
      (b := fun p : TangentBundle I M ↦ p.1) (v := fun p ↦ p.2) (w := fun p ↦ p.2)
      continuous_id continuous_id
    simpa only [N, ← norm_eq_sqrt_real_inner] using hc.sqrt
  let σ : M × E → TangentBundle I M := fun q ↦ ⟨q.1, e.symm q.1 q.2⟩
  let P : ℝ × M → E → Prop := fun z w ↦
    σ (z.2, w) ∈ K → z.1 * N (σ (z.2, w)) < D (σ (z.2, w))
  have hp : ∀ w ∈ Metric.sphere (0 : E) 1, ∀ᶠ z : (ℝ × M) × E in 𝓝 ((0, x), w),
      P z.1 z.2 := by
    intro w hw
    have hc : ContinuousAt σ (x, w) := e.continuousOn_symm.continuousAt
      (prod_mem_nhds (e.open_baseSet.mem_nhds hx) univ_mem)
    have ht : Tendsto (fun z : (ℝ × M) × E ↦ σ (z.1.2, z.2)) (𝓝 ((0, x), w)) (𝓝 (σ (x, w))) :=
      hc.tendsto.comp ((continuous_fst.snd.prodMk continuous_snd).tendsto _)
    by_cases hk : σ (x, w) ∈ K
    · have hpos : 0 < D (σ (x, w)) := by
        rcases hk with hk | hz
        · exact h.2 x _ hk
        · have hz' : e.symm x w = 0 := hz
          have he := congrArg Prod.snd (e.apply_mk_symm hx w)
          rw [hz'] at he
          have hw0 : w = 0 := he.symm.trans (map_zero (e.continuousLinearEquivAt ℝ x hx))
          simp [hw0] at hw
      have hl := (continuous_fst.fst.tendsto (((0 : ℝ), x), w)).mul ((hN.tendsto _).comp ht)
      have hr := (hD.tendsto _).comp ht
      filter_upwards [hl.eventually_lt hr (by simpa using hpos)] with z hz _
      exact hz
    · filter_upwards [ht (hC.isOpen_compl.mem_nhds hk)] with z hz hzK
      exact False.elim (hz hzK)
  have he := (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    (x₀ := (0, x)) (P := P) hp
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp he
  have hpos : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
  have hu' : ∀ᶠ c in 𝓝[>] (0 : ℝ), c ∈ U := mem_nhdsWithin_of_mem_nhds hU
  obtain ⟨c, hc, hcU⟩ := (hpos.and hu').exists
  refine ⟨c, hc, ?_⟩
  filter_upwards [hV, e.open_baseSet.mem_nhds hx] with y hy hyb v hv
  let L := e.continuousLinearMapAt ℝ y
  have hn : 0 < ‖L v‖ := by
    refine norm_pos_iff.mpr fun hz ↦ C.blunt y ?_
    have heq : e.symmL ℝ y (L v) = v := e.symmL_continuousLinearMapAt hyb v
    rw [hz, map_zero] at heq
    exact heq.symm ▸ hv
  have hu : ‖L v‖⁻¹ • L v ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hs : e.symm y (‖L v‖⁻¹ • L v) = ‖L v‖⁻¹ • v := by
    rw [← e.symmL_apply (R := ℝ) hyb, map_smul]
    exact congrArg _ (e.symmL_continuousLinearMapAt hyb v)
  have hle : P (c, y) (‖L v‖⁻¹ • L v) := hUV (a := (c, y)) ⟨hcU, hy⟩ _ hu
  simp only [P, N, D, σ, hs] at hle
  have ht := hle (Or.inl ((C.cone y).smul_mem (inv_pos.mpr hn) hv))
  rw [norm_smul, norm_inv, norm_norm, map_smul, smul_eq_mul, mul_left_comm] at ht
  exact (lt_of_mul_lt_mul_left ht (inv_nonneg.mpr hn.le)).le

end Coercivity

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M]
  {C : ConeStructure I M} {T : M → ℝ}

/-- The local lower bound on ambient causally related pairs, for the given distance. -/
def IsLocallyAntiLipschitz (C : ConeStructure I M) (T : M → ℝ) : Prop :=
  ∀ x : M, ∃ U ∈ 𝓝 x, ∃ c : ℝ, 0 < c ∧ ∀ p ∈ U, ∀ q ∈ U, C.CausalLE p q →
    ENNReal.ofReal c * edist p q ≤ ENNReal.ofReal (T q - T p)

/-- A continuous clock with a local lower bound on causal pairs is a time function.
A maximum on a causal connector can occur only at the final parameter. -/
lemma IsLocallyAntiLipschitz.isTimeFunction (h : C.IsLocallyAntiLipschitz T)
    (hc : Continuous T) : C.IsTimeFunction T := by
  refine ⟨hc, ?_⟩
  rintro _ _ ⟨γ, hγ, rfl, rfl⟩
  have h₀ := left_mem_Icc.mpr (zero_le_one' ℝ)
  have last (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hm : IsMaxOn (T ∘ γ) (Icc 0 1) t) :
      t = 1 := by
    by_contra hn
    have ht1 := ht.2.lt_of_ne hn
    obtain ⟨U, hU, c, hc', he⟩ := h (γ t)
    have hevent : (γ ⁻¹' U) ∩ Icc t 1 ∈ 𝓝[≥] t := by
      have hh := (hγ.continuousOn.mono (Icc_subset_Icc_left ht.1)) t (left_mem_Icc.mpr ht.2)
      rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE ht1] at hh
      exact inter_mem (hh hU) (Icc_mem_nhdsGE ht1)
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hevent
    have hb' := (hsub (right_mem_Icc.mpr hb.le)).2.2
    have hs := Icc_subset_Icc ht.1 hb'
    obtain ⟨u, hu, hne⟩ := (hγ.mono hs ordConnected_Icc).exists_ne hb
    have hbnd := he _ (mem_of_mem_nhds hU) _ (hsub hu).1 (hγ.causalLE_of_le ht (hs hu) hu.1)
    have hpos := (pos_of_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr hc').ne'
      (edist_pos.mpr hne.symm).ne')).trans_le hbnd
    exact (sub_pos.mp (ENNReal.ofReal_pos.mp hpos)).not_ge (hm (hs hu))
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h₀⟩
    (hc.comp_continuousOn hγ.continuousOn)
  obtain rfl := last t ht hm
  refine lt_of_not_ge fun hle ↦ zero_ne_one (last 0 h₀ ?_)
  exact fun _ hx ↦ (hm hx).trans hle

/-- A continuous arc reaches the sphere through its endpoint while staying in the
corresponding closed ball up to the first hit. -/
lemma _root_.ContinuousOn.exists_first_edist_eq {X : Type*} [PseudoEMetricSpace X]
    {γ : ℝ → X} {a b : ℝ} (h : ContinuousOn γ (Icc a b)) (hab : a ≤ b) :
    ∃ t ∈ Icc a b, edist (γ a) (γ t) = edist (γ a) (γ b) ∧
      ∀ u ∈ Icc a t, edist (γ a) (γ u) ≤ edist (γ a) (γ b) := by
  let f := fun u ↦ edist (γ a) (γ u)
  have hc : ContinuousOn f (Icc a b) := (continuous_const.edist continuous_id).comp_continuousOn h
  have hk : IsCompact (Icc a b ∩ f ⁻¹' {f b}) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ⟨ht, he⟩, hmin⟩ := hk.exists_isLeast ⟨b, right_mem_Icc.mpr hab, rfl⟩
  refine ⟨t, ht, he, fun u hu ↦ ?_⟩
  have hub := hu.2.trans ht.2
  by_contra! hlt
  have h₀ : f a ≤ f b := by simp [f]
  obtain ⟨v, hv, hvb⟩ := intermediate_value_Icc hu.1
    (hc.mono (Icc_subset_Icc_right hub)) ⟨h₀, hlt.le⟩
  have htv : t ≤ v := hmin ⟨⟨hv.1, hv.2.trans hub⟩, hvb⟩
  have hvu := le_antisymm hv.2 (hu.2.trans htv)
  subst v
  exact hlt.ne hvb.symm

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [FiniteDimensional ℝ E]

/-- For nearby endpoints, even a connector leaving the neighbourhood spends enough
time to pay for their distance. -/
lemma IsTemporalFunction.isLocallyAntiLipschitz (h : C.IsTemporalFunction T)
    (hC : C.IsClosedConeBundle) : C.IsLocallyAntiLipschitz T := by
  intro x
  obtain ⟨c, hc, hbound⟩ := h.exists_eventually_mul_norm_le hC x
  obtain ⟨ε, hε, hsub⟩ := EMetric.mem_nhds_iff.mp hbound
  have hpair : ∀ᶠ p : M × M in 𝓝 (x, x), edist x p.1 + edist p.1 p.2 < ε := by
    have hc' : Continuous (fun p : M × M ↦ edist x p.1 + edist p.1 p.2) :=
      (continuous_const.edist continuous_fst).add (continuous_fst.edist continuous_snd)
    exact hc'.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hpair
  refine ⟨U ∩ V, inter_mem hU hV, c, hc, fun p hp q hq hpq ↦ ?_⟩
  have hlt : edist x p + edist p q < ε := hUV (a := (p, q)) ⟨hp.1, hq.2⟩
  rcases C.causalLE_iff.mp hpq with rfl | ⟨γ, hγ, rfl, rfl⟩
  · simp
  obtain ⟨t, ht, he, hstay⟩ := hγ.continuousOn.exists_first_edist_eq zero_le_one
  have hs := hγ.mono (Icc_subset_Icc_right ht.2) ordConnected_Icc
  have hlen := hs.mul_length_le ht.1 h.1 (c := c) fun u hu ↦ hsub (by
    rw [Metric.mem_eball']
    exact (edist_triangle _ (γ 0) _).trans_lt ((add_le_add le_rfl (hstay u hu)).trans_lt hlt))
  have hm := h.isTimeFunction.le (hγ.causalLE_of_le ht (right_mem_Icc.mpr zero_le_one) ht.2)
  have hd := eVariationOn.edist_le γ (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  rw [← he]
  refine (mul_le_mul_right hd _).trans ?_
  have hfin := hs.isLocallyLipschitzCurveOn.boundedVariationOn
  have hb := ENNReal.ofReal_le_ofReal (hlen.trans (sub_le_sub hm le_rfl))
  rwa [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal hfin] at hb

omit [FiniteDimensional ℝ E] in
/-- Steepness gives the local lower estimate with constant one, without closedness. -/
lemma IsSteep.isLocallyAntiLipschitz (h : C.IsSteep T) : C.IsLocallyAntiLipschitz T :=
  fun _ ↦ ⟨univ, univ_mem, 1, one_pos, fun _ _ _ _ hpq ↦ by
    rw [ENNReal.ofReal_one, one_mul]
    exact h.edist_le hpq⟩

end Bounds

end Manifold.ConeStructure
