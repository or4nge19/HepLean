/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.LimitCurve
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TimeSeparation

/-!
# Upper semicontinuity of proper time

A linear functional strictly dominating the Lorentzian speed on one future cone
dominates speed throughout a smaller chart.

## i. Overview

Integration bounds the length of every
causal arc in that chart by a linear functional of its chord.

The dual inequality recovers length from these local bounds on increments.
It includes null velocities and uses no differentiability of the metric.

## ii. Key results

* `sqrt_inner_lt_dual`
* `exists_sqrt_inner_lt`
* `sub_le_lorentzianLength_of_local_le`
* `eventually_lorentzianLength_lt_of_tendsto`

## iii. Table of contents

- A. Upper semicontinuity of proper time

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.LimitCurve`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TimeSeparation`
-/

/-!
## A. Upper semicontinuity of proper time
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral Manifold Manifold.ConeStructure
open scoped Manifold Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {γ δ : ℝ → M} {a b c : ℝ}

open Bundle (TotalSpace)
open PseudoInnerProductSpace

namespace PseudoRiemannian.TimeOrientation

variable [IsManifold I 1 M] [IsLorentzian I M]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  (o : TimeOrientation I M) {x : M}

omit [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)] in
/-- Each future timelike vector gives strict linear upper bounds for proper time,
by dividing its metric dual by a positive number below its proper time. -/
lemma sqrt_inner_lt_dual {u : TangentSpace I x} (hu : u ∈ o.timecone x)
    {r : ℝ} (hr : 0 < r) (hs : r < √(pseudoInner ℝ u u))
    {v : TangentSpace I x} (hv : v ∈ o.coneStructure.cone x) :
    √(pseudoInner ℝ v v) <
      (r⁻¹ • (pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I x) u : StrongDual ℝ E)) v := by
  have ht := o.isTimelike_of_mem_timecone hu
  have hc := (o.mem_coneStructure_cone_iff hu).1 hv
  have he : (r⁻¹ • (pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I x) u : StrongDual ℝ E)) v =
      r⁻¹ * pseudoInner ℝ v u := by
    rw [real_pseudoInner_comm u v]
    exact congrArg (r⁻¹ * ·) (pseudoInnerSL_apply (𝕜 := ℝ) u v)
  rw [he, lt_inv_mul_iff₀ hr, mul_comm]
  rcases (Real.sqrt_nonneg (pseudoInner ℝ v v)).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact hc.2
  exact (mul_lt_mul_of_pos_left hs h).trans_le
    (hc.sqrt_mul_sqrt_le_inner (coindex_eq_one x) ht ht.isFutureTimelike_self.isFutureCausal)

/-- Strict domination of the speed at a point persists as weak domination in a chart.
Compactness is applied only to the coordinate unit sphere. -/
lemma eventually_sqrt_inner_le {l : StrongDual ℝ E}
    (hl : ∀ v ∈ o.coneStructure.cone x, √(pseudoInner ℝ v v) < l v) :
    ∀ᶠ y in 𝓝 x, ∀ v ∈ o.coneStructure.cone y, √(pseudoInner ℝ v v) ≤
      l ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y v) := by
  have := finiteDimensional_of_isLorentzian (I := I) x
  let e := trivializationAt E (TangentSpace I) x
  let g := fun z : M × E ↦ (TotalSpace.mk' E z.1 (e.symm z.1 z.2) : TangentBundle I M)
  let S := o.coneStructure.totalSet ∪ {v : TangentBundle I M | v.2 = 0}
  have hs : IsClosed S := o.isClosedConeBundle_coneStructure
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hsymm : ∀ w : E, e.symm x w = w := fun w ↦ by
    rw [← e.symmL_apply (R := ℝ) hx, TangentBundle.symmL_trivializationAt_eq_core
      (mem_chart_source H x)]
    exact tangentCoordChange_self (I := I) (v := w) (mem_extChartAt_source x)
  have he : ∀ w ∈ Metric.sphere (0 : E) 1, ∀ᶠ z : M × E in 𝓝 (x, w),
      g z ∈ S → √(pseudoInner ℝ (g z).2 (g z).2) < l z.2 := by
    intro w hw
    have hg : ContinuousAt g (x, w) :=
      e.continuousOn_symm.continuousAt (prod_mem_nhds (e.open_baseSet.mem_nhds hx) univ_mem)
    by_cases hz : g (x, w) ∈ S
    · have hlt : √(pseudoInner ℝ (g (x, w)).2 (g (x, w)).2) < l w := by
        rcases hz with hz | hz
        · exact (hl _ hz).trans_eq (congrArg l (hsymm w))
        have hw' : ‖w‖ = 1 := by simpa using hw
        have h0 : e.symm x w = 0 := hz
        have hw0 : w = (0 : E) := (hsymm w).symm.trans h0
        rw [hw0, norm_zero] at hw'
        exact (zero_ne_one hw').elim
      have hh := continuous_pseudoInner_self_tangentBundle.sqrt.continuousAt.comp hg
      exact ((hh.eventually_lt (l.continuous.comp continuous_snd).continuousAt hlt).mono
        fun _ h _ ↦ h)
    filter_upwards [hg.preimage_mem_nhds (hs.isOpen_compl.mem_nhds hz)] with z hz' h
    exact (hz' h).elim
  have hall := (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun y w ↦ g (y, w) ∈ S → √(pseudoInner ℝ (g (y, w)).2 (g (y, w)).2) < l w) he
  filter_upwards [hall, e.open_baseSet.mem_nhds hx] with y hy hyb v hv
  let w := e.continuousLinearMapAt ℝ y v
  have hw : w ≠ 0 := fun h ↦ o.coneStructure.blunt y (by
    have hz : v = 0 := (e.symmL_continuousLinearMapAt (R := ℝ) hyb v).symm.trans
      ((congrArg (e.symmL ℝ y) h).trans (map_zero _))
    exact hz ▸ hv)
  have hn := norm_pos_iff.2 hw
  have hu : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hsy : e.symm y (‖w‖⁻¹ • w) = ‖w‖⁻¹ • v := by
    unfold w
    rw [← e.symmL_apply (R := ℝ) hyb, map_smul, e.symmL_continuousLinearMapAt hyb]
  have hmem : e.symm y (‖w‖⁻¹ • w) ∈ o.coneStructure.cone y := by
    rw [hsy]
    exact (o.coneStructure.cone y).smul_mem (inv_pos.2 hn) hv
  have hlt := hy _ hu (Or.inl hmem)
  dsimp only [g, TotalSpace.mk'] at hlt
  rw [hsy, sqrt_inner_smul, abs_of_pos (inv_pos.2 hn), map_smul, smul_eq_mul] at hlt
  exact ((mul_lt_mul_iff_right₀ (inv_pos.2 hn)).1 hlt).le

/-- A strict upper bound on one cone controls the lengths of all nearby causal arcs by
the increment of the same linear functional in coordinates. -/
lemma exists_open_lorentzianLength_le {l : StrongDual ℝ E}
    (hl : ∀ v ∈ o.coneStructure.cone x, √(pseudoInner ℝ v v) < l v) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ (extChartAt I x).source ∧
      ∀ (γ : ℝ → M) (a b : ℝ), a ≤ b → o.coneStructure.IsCausalCurveOn γ (Icc a b) →
        MapsTo γ (Icc a b) U →
        lorentzianLength I γ a b ≤ l (extChartAt I x (γ b)) - l (extChartAt I x (γ a)) := by
  have := finiteDimensional_of_isLorentzian (I := I) x
  obtain ⟨U, hU, ho, hx⟩ := eventually_nhds_iff.1
    ((eventually_mem_nhds_iff.2 (extChartAt_source_mem_nhds (I := I) x)).and
      (o.eventually_sqrt_inner_le hl))
  refine ⟨U, ho, hx, fun _ hy ↦ mem_of_mem_nhds (hU _ hy).1, fun γ a b hab h hm ↦ ?_⟩
  have hs : MapsTo γ (Icc a b) (chartAt H x).source := by
    rw [← extChartAt_source (I := I)]
    exact fun _ ht ↦ mem_of_mem_nhds (hU _ (hm ht)).1
  obtain ⟨K, hK⟩ := (h.isLocallyLipschitzCurveOn.locallyLipschitzOn_extChartAt
    hs).exists_lipschitzOnWith_of_compact isCompact_Icc
  have hd := h.isLocallyLipschitzCurveOn.ae_deriv_extChartAt hs
  have hlip := l.lipschitzWith.comp_lipschitzOnWith hK
  rw [← uIcc_of_le hab] at hlip
  have ha := hlip.absolutelyContinuousOnInterval
  refine (integral_mono_ae_restrict hab
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      h.isLocallyLipschitzCurveOn.integrableOn_sqrt_inner_velocity)
    ha.intervalIntegrable_deriv ?_).trans_eq ha.integral_deriv_eq_sub
  filter_upwards [hd, h.ae_velocity_mem, ae_restrict_mem measurableSet_Icc,
    ordConnected_Icc.ae_restrict_mem_interior] with t ht ⟨hmd, hv⟩ hm' hi
  rw [interior_Icc] at hi
  have hz := (hmd.mdifferentiableWithinAt.hasDerivWithinAt_extChartAt_of_mem
    (hi.1.trans hi.2) hm' (hs hm')).hasDerivAt (Icc_mem_nhds hi.1 hi.2)
  rw [(l.hasFDerivAt.comp_hasDerivAt t hz.differentiableAt.hasDerivAt).deriv, ht]
  exact (hU _ (hm hm')).2 _ hv

omit [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)] in
/-- The infimum of all strict linear majorants on the future cone equals proper time,
including at null vectors. -/
lemma le_sqrt_inner_of_forall_lt {v : TangentSpace I x} (hv : v ∈ o.coneStructure.cone x)
    {d : ℝ} (hd : ∀ l : StrongDual ℝ E,
      (∀ w ∈ o.coneStructure.cone x, √(pseudoInner ℝ w w) < l w) → d ≤ l v) :
    d ≤ √(pseudoInner ℝ v v) := by
  obtain ⟨t, ht, hc⟩ := o.mem_coneStructure_cone.1 hv
  apply hc.le_sqrt_inner_of_forall (o.isTimelike_of_mem_timecone ht)
  intro u hu
  have hu' : u ∈ o.timecone x := by rw [o.timecone_eq_of_mem ht]; exact hu
  have hp := Real.sqrt_pos.2 hu.1
  refine le_of_tendsto ((tendsto_const_nhds (x := d)).mul
    (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Iio (√(pseudoInner ℝ u u))) tendsto_id)) ?_
  filter_upwards [Ioo_mem_nhdsLT hp] with r hr
  have he := hd _ fun _ hw ↦ o.sqrt_inner_lt_dual hu' hr.1 hr.2 hw
  have he' : d ≤ r⁻¹ * pseudoInner ℝ u v := he.trans_eq
    (congrArg (r⁻¹ * ·) (pseudoInnerSL_apply (𝕜 := ℝ) u v))
  rw [real_pseudoInner_comm u v, mul_comm]
  exact (le_inv_mul_iff₀ hr.1).1 he'

omit [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)] in
/-- Every future cone admits a strict linear upper bound for proper time. -/
lemma exists_sqrt_inner_lt (x : M) :
    ∃ l : StrongDual ℝ E, ∀ v ∈ o.coneStructure.cone x, √(pseudoInner ℝ v v) < l v := by
  obtain ⟨u, hu⟩ := o.nonempty_timecone x
  have hp := Real.sqrt_pos.2 (o.isTimelike_of_mem_timecone hu)
  exact ⟨_, fun _ hv ↦ o.sqrt_inner_lt_dual hu (half_pos hp) (half_lt_self hp) hv⟩

/-- If an increasing function satisfies every local chord bound along a causal curve,
its increment is at most the length. The chord bounds first yield local Lipschitz
regularity, then bound the derivative by duality at almost every parameter. -/
lemma sub_le_lorentzianLength_of_local_le (hab : a ≤ b)
    (hγ : o.coneStructure.IsCausalCurveOn γ (Icc a b))
    {f : ℝ → ℝ} (hf : MonotoneOn f (Icc a b))
    (h : ∀ t ∈ Icc a b, ∀ l : StrongDual ℝ E,
      (∀ v ∈ o.coneStructure.cone (γ t), √(pseudoInner ℝ v v) < l v) →
      ∃ V ∈ 𝓝[Icc a b] t, ∀ u ∈ V, ∀ w ∈ V, u ≤ w →
        f w - f u ≤ l (extChartAt I (γ t) (γ w)) - l (extChartAt I (γ t) (γ u))) :
    f b - f a ≤ lorentzianLength I γ a b := by
  have := finiteDimensional_of_isLorentzian (I := I) (γ a)
  have hlip : LocallyLipschitzOn (Icc a b) f := by
    intro t ht
    obtain ⟨l, hl⟩ := o.exists_sqrt_inner_lt (γ t)
    obtain ⟨V, hV, hle⟩ := h t ht l hl
    obtain ⟨U, hU, K, -, hK⟩ := hγ.isLocallyLipschitzCurveOn t ht
    have hc := l.lipschitzWith.comp_lipschitzOnWith hK
    refine ⟨_, Icc a b ∩ (U ∩ V), inter_mem self_mem_nhdsWithin (inter_mem hU hV),
      LipschitzOnWith.of_dist_le_mul fun u hu w hw ↦ le_trans ?_
        (hc.dist_le_mul u hu.2.1 w hw.2.1)⟩
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total u w with huw | hwu
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hf hu.1 hw.1 huw)), abs_sub_comm]
      exact (hle u hu.2.2 w hw.2.2 huw).trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.2 (hf hw.1 hu.1 hwu))]
      exact (hle w hw.2.2 u hu.2.2 hwu).trans (le_abs_self _)
  obtain ⟨K, hK⟩ := hlip.exists_lipschitzOnWith_of_compact isCompact_Icc
  rw [← uIcc_of_le hab] at hK
  have ha := hK.absolutelyContinuousOnInterval
  rw [← ha.integral_deriv_eq_sub]
  refine integral_mono_ae_restrict hab ha.intervalIntegrable_deriv
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      hγ.isLocallyLipschitzCurveOn.integrableOn_sqrt_inner_velocity) ?_
  filter_upwards [hγ.ae_velocity_mem, ordConnected_Icc.ae_restrict_mem_interior,
    ae_restrict_of_ae ha.ae_differentiableAt] with t ⟨hd, hv⟩ hi ht
  have hn := mem_interior_iff_mem_nhds.1 hi
  have ht' := interior_subset hi
  have hdf := (ht (by rwa [uIcc_of_le hab])).hasDerivAt
  have hdγ := hd.mdifferentiableWithinAt.hasDerivWithinAt_extChartAt (s := univ)
  rw [velocityWithin_univ] at hdγ
  refine o.le_sqrt_inner_of_forall_lt hv fun l hl ↦ ?_
  obtain ⟨V, hV, hle⟩ := h t ht' l hl
  rw [nhdsWithin_eq_nhds.2 hn] at hV
  have hdl := l.hasFDerivAt.comp_hasDerivAt t (hasDerivWithinAt_univ.1 hdγ)
  refine le_of_tendsto_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.1 hdf).mono_left (nhdsGT_le_nhdsNE t))
    ((hasDerivAt_iff_tendsto_slope.1 hdl).mono_left (nhdsGT_le_nhdsNE t)) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hV, self_mem_nhdsWithin] with w hw htw
  simp only [slope_def_module, smul_eq_mul, Function.comp_apply]
  exact mul_le_mul_of_nonneg_left (hle t (mem_of_mem_nhds hV) w hw (le_of_lt htw))
    (inv_nonneg.2 (sub_nonneg.2 (le_of_lt htw)))

/-- **Upper semicontinuity of length under reparametrized compact-open convergence.**
The parameters need only be continuous nondecreasing surjections. The lengths are
measured *before* reparametrizing, so singular parameter changes are allowed.

For each proposed excess, truncate accumulated length at that value. A pointwise
ultrafilter limit of the truncated functions inherits all local chord bounds. -/
lemma eventually_lorentzianLength_lt_of_tendsto
    {ι : Type*} {L : Filter ι} {c : ι → C(unitInterval, M)}
    {σ : ι → C(unitInterval, unitInterval)} {Γ : C(unitInterval, M)}
    (hc : ∀ i, o.coneStructure.IsCausalPath (c i))
    (hσ : ∀ i, Monotone (σ i) ∧ σ i 0 = 0 ∧ σ i 1 = 1)
    (hΓ : o.coneStructure.IsCausalPath Γ)
    (hlim : Tendsto (fun i ↦ (c i).comp (σ i)) L (𝓝 Γ)) {r : ℝ}
    (hr : lorentzianLength I (IccExtend zero_le_one Γ) 0 1 < r) :
    ∀ᶠ i in L, lorentzianLength I (IccExtend zero_le_one (c i)) 0 1 < r := by
  let G : ℝ → M := IccExtend zero_le_one Γ
  let g : ι → ℝ → M := fun i ↦ IccExtend zero_le_one (c i)
  let s : ι → ℝ → ℝ := fun i t ↦ (σ i (projIcc 0 1 zero_le_one t) : ℝ)
  let F : ι → ℝ → ℝ := fun i t ↦ min (lorentzianLength I (g i) 0 (s i t)) r
  have := finiteDimensional_of_isLorentzian (I := I) (G 0)
  have hr0 := (lorentzianLength_nonneg _ zero_le_one).trans hr.le
  by_contra hn
  let A := {i | ¬ lorentzianLength I (g i) 0 1 < r}
  have : (L ⊓ 𝓟 A).NeBot := frequently_iff_neBot.1 (not_eventually.1 hn)
  let D := Ultrafilter.of (L ⊓ 𝓟 A)
  have hD : (D : Filter ι) ≤ L ⊓ 𝓟 A := Ultrafilter.of_le _
  have hconv := hlim.mono_left (hD.trans inf_le_left)
  have hs : ∀ i t, s i t ∈ Icc (0 : ℝ) 1 := fun i t ↦ (σ i _).2
  have hsm : ∀ i, Monotone (s i) :=
    fun i _ _ h ↦ Subtype.coe_le_coe.2 ((hσ i).1 (monotone_projIcc (h := zero_le_one) h))
  have hsc : ∀ i, Continuous (s i) :=
    fun i ↦ continuous_subtype_val.comp ((σ i).continuous.comp continuous_projIcc)
  have hsg : ∀ i t, g i (s i t) = c i (σ i (projIcc 0 1 zero_le_one t)) :=
    fun i t ↦ IccExtend_val _ _ _
  have hpt : ∀ t, Tendsto (fun i ↦ g i (s i t)) D (𝓝 (G t)) := by
    intro t
    simp only [hsg]
    exact ((continuous_eval_const (projIcc 0 1 zero_le_one t)).tendsto Γ).comp hconv
  have hF : ∀ t, ∃ d : ℝ, Tendsto (fun i ↦ F i t) D (𝓝 d) := by
    intro t
    have hu : (D.map (fun i ↦ F i t) : Filter ℝ) ≤ 𝓟 (Icc 0 r) := by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact Eventually.of_forall fun i ↦
        ⟨le_min (lorentzianLength_nonneg _ (hs i t).1) hr0, min_le_right _ _⟩
    obtain ⟨d, -, hd⟩ := isCompact_iff_ultrafilter_le_nhds.1 isCompact_Icc _ hu
    rw [Ultrafilter.coe_map] at hd
    exact ⟨d, hd⟩
  choose f hf using hF
  have hf0 : f 0 = 0 := by
    refine tendsto_nhds_unique (hf 0) (tendsto_const_nhds.congr fun i ↦ ?_)
    have he : s i 0 = 0 := by
      unfold s
      rw [projIcc_of_mem _ (left_mem_Icc.2 zero_le_one)]
      exact congrArg Subtype.val (hσ i).2.1
    simp [F, he, min_eq_left hr0]
  have hf1 : f 1 = r := by
    refine tendsto_nhds_unique (hf 1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [le_principal_iff.1 (hD.trans inf_le_right)] with i hi
    have he : s i 1 = 1 := by
      unfold s
      rw [projIcc_of_mem _ (right_mem_Icc.2 zero_le_one)]
      exact congrArg Subtype.val (hσ i).2.2
    exact (min_eq_right (not_lt.1 hi)).symm.trans (by unfold F; rw [he])
  have hi : ∀ i u w, u ≤ w → F i u ≤ F i w ∧
      F i w - F i u ≤ lorentzianLength I (g i) (s i u) (s i w) := by
    intro i u w huw
    have hu := (hs i u).1
    have hw := (hs i w).2
    have h := hsm i huw
    have hsum : lorentzianLength I (g i) 0 (s i u) +
        lorentzianLength I (g i) (s i u) (s i w) = lorentzianLength I (g i) 0 (s i w) :=
      ((hc i).isLocallyLipschitzCurveOn.mono (Icc_subset_Icc_right hw)).lorentzianLength_add hu h
    have hp := lorentzianLength_nonneg (I := I) (g i) h
    unfold F
    exact ⟨min_le_min_right _ (by linarith), by grind⟩
  have hm : MonotoneOn f (Icc 0 1) := fun u _ w _ huw ↦
    le_of_tendsto_of_tendsto (hf u) (hf w) (Eventually.of_forall fun i ↦ (hi i u w huw).1)
  apply hr.not_ge
  have hrf : r = f 1 - f 0 := by rw [hf1, hf0, sub_zero]
  refine hrf.trans_le (o.sub_le_lorentzianLength_of_local_le zero_le_one hΓ hm ?_)
  intro t ht l hl
  obtain ⟨U, hU, htU, hsrc, hlen⟩ := o.exists_open_lorentzianLength_le hl
  have hGU : G ⁻¹' U ∈ 𝓝 t :=
    (continuous_IccExtend_iff.2 Γ.continuous).continuousAt.preimage_mem_nhds (hU.mem_nhds htU)
  obtain ⟨d, hd, hdU⟩ := Metric.mem_nhds_iff.1 hGU
  refine ⟨Metric.ball t d ∩ Icc 0 1, inter_mem
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hd)) self_mem_nhdsWithin,
    fun u hu w hw huw ↦ ?_⟩
  have hsub : MapsTo G (Icc u w) U := fun _ hy ↦
    hdU ((convex_ball t d).ordConnected.out hu.1 hw.1 hy)
  have hcpt := (isClosed_Icc (a := u) (b := w)).preimage
    (continuous_subtype_val (p := fun x : ℝ ↦ x ∈ Icc 0 1))
  have hmap : MapsTo Γ {z : unitInterval | (z : ℝ) ∈ Icc u w} U := fun z hz ↦ by
    have hh := hsub hz
    unfold G at hh
    rwa [IccExtend_val] at hh
  have hle := fun (y : ℝ) (hy : y ∈ Metric.ball t d) ↦
    (l.continuous.tendsto _).comp ((continuousAt_extChartAt' (hsrc (hdU hy))).tendsto.comp
      (hpt y))
  refine le_of_tendsto_of_tendsto ((hf w).sub (hf u)) ((hle w hw.1).sub (hle u hu.1)) ?_
  have hop := ContinuousMap.isOpen_setOfPred_mapsTo hcpt.isCompact hU
  filter_upwards [hconv (hop.mem_nhds hmap)] with i hmi
  refine (hi i u w huw).2.trans (hlen (g i) _ _ (hsm i huw)
    ((hc i).mono (Icc_subset_Icc (hs i u).1 (hs i w).2) ordConnected_Icc) ?_)
  intro y hy
  obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc huw (hsc i).continuousOn hy
  rw [hsg]
  exact hmi (x := projIcc 0 1 zero_le_one z) (by
    simp only [projIcc_of_mem _ (Icc_subset_Icc hu.2.1 hw.2.2 hz)]; exact hz)

end PseudoRiemannian.TimeOrientation
