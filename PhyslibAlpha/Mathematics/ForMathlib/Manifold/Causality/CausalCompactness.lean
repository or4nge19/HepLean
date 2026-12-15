/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.CauchyHyperbolic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.TimeFunction

/-!
# Compactness in one time direction

If causal paths starting in a fixed compact set escape every compact set, the closure
of the union of their images contains a future inextendible causal curve.

## i. Overview

Applied to a time sublevel, this gives compactness of the portion of a causal future
below the level, without a metric or a choice of parametrization.

## ii. Key results

* `IsClosedConeBundle.isGloballyHyperbolic_of_tendsto_atTop`
* `IsTimeFunction.isProperTimeFunction_iff_isCompact`
* `IsTimeFunction.not_isProperTimeFunction_iff_exists_noncompact_cauchy`
* `IsTimeFunction.isProperMap_iff_isCompact_and_isClosed_range`

## iii. Table of contents

- A. Compactness in one time direction

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.CauchyHyperbolic`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.TimeFunction`
-/

/-!
## A. Compactness in one time direction
-/

@[expose] public section

open Set Filter Manifold
open scoped Topology Manifold NNReal ENNReal

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {C : ConeStructure I M} {T : M → ℝ} {K S : Set M}

variable [IsManifold I 1 M] [FiniteDimensional ℝ E] [T2Space M] [ParacompactSpace M]

/-- A continuous function nondecreasing along causal curves and diverging to the future
on every future inextendible ray implies global hyperbolicity. Strict increase and any
control at past ends are unnecessary. -/
lemma IsClosedConeBundle.isGloballyHyperbolic_of_tendsto_atTop (hc : C.IsClosedConeBundle)
    (hT : Continuous T) (hm : ∀ ⦃x y⦄, C.CausalLE x y → T x ≤ T y)
    (ht : ∀ γ : ℝ → M, C.IsCausalCurveOn γ (Ici 0) → IsFutureInextendibleOn γ (Ici 0) →
      Tendsto (fun t : Ici (0 : ℝ) ↦ T (γ t)) atTop atTop) :
    C.IsGloballyHyperbolic := by
  refine isGloballyHyperbolic_of_no_inextendible_pair hc fun α β hα hi _ _ ↦ ?_
  obtain ⟨a, ha⟩ := ((ht α hα hi).eventually (eventually_gt_atTop (T (β 0)))).exists
  have hle : closure {z : M × M | C.CausalLE z.1 z.2} ⊆ {z | T z.1 ≤ T z.2} :=
    closure_minimal (fun _ hz ↦ hm hz)
      (isClosed_le (hT.comp continuous_fst) (hT.comp continuous_snd))
  exact ⟨a, a.2, 0, le_rfl, fun hab ↦ ha.not_ge (hle hab)⟩

/-- If no future inextendible ray starting in `K` stays in the closed set `S`,
one compact set contains every causal path in `S` starting in `K`. The bound is
uniform over the paths and their starting points. -/
lemma IsClosedConeBundle.exists_isCompact_of_no_future_ray (hc : C.IsClosedConeBundle)
    (hK : IsCompact K) (hS : IsClosed S)
    (h : ∀ γ : ℝ → M, γ 0 ∈ K → C.IsCausalCurveOn γ (Ici 0) →
      IsFutureInextendibleOn γ (Ici 0) → ¬ MapsTo γ (Ici 0) S) :
    ∃ L : Set M, IsCompact L ∧ ∀ c : C(unitInterval, M), C.IsCausalPath c →
      c 0 ∈ K → range c ⊆ S → range c ⊆ L := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨A, hA, hcl, hσ⟩ := hK.exists_isClopen_isSigmaCompact
  let U : TopologicalSpace.Opens M := ⟨A, hcl.isOpen⟩
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.1 hσ
  -- In this clopen union of components a proper embedding detects escape.
  obtain ⟨ι, fs, -⟩ := SmoothBumpCovering.exists_isSubordinate (M := U) I isClosed_univ
    (U := fun _ ↦ univ) fun _ _ ↦ univ_mem
  obtain ⟨w, hw1, hwf⟩ := fs.exists_weight
  have hw : ∀ i, w i ≠ 0 := fun i ↦ (zero_lt_one.trans_le (hw1 i)).ne'
  let Ψ := fs.lpEmbedding w
  have hΨ := fs.exists_dist_lpEmbedding_le w
  have hinv : ∀ x, ∃ N ∈ 𝓝 x, ∃ a : ℝ≥0, ∀ y ∈ N, ∀ z ∈ N,
      dist (extChartAt I x y) (extChartAt I x z) ≤ a * dist (Ψ y) (Ψ z) := fun x ↦
    fs.exists_dist_extChartAt_le w hw (mem_univ x)
  let j : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  by_contra! hesc
  have escape (n : ℕ) : ∃ c : C(unitInterval, M), C.IsCausalPath c ∧
      c 0 ∈ K ∧ range c ⊆ S ∧ ∃ t, c t ∉ j '' (Ψ ⁻¹' Metric.closedBall 0 n) := by
    obtain ⟨c, hca, hk, hs, hout⟩ :=
      hesc _ ((fs.isCompact_preimage_closedBall w hwf 0 n).image j.continuous)
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := not_subset.mp hout
    exact ⟨c, hca, hk, hs, t, ht⟩
  choose c hca hk hs t ht using escape
  have hmem (n : ℕ) (u : unitInterval) : c n u ∈ A :=
    (isPreconnected_range (c n).continuous).subset_isClopen hcl
      ⟨_, mem_range_self 0, hA (hk n)⟩ (mem_range_self u)
  let d (n : ℕ) : C(unitInterval, U) :=
    ⟨fun u ↦ ⟨c n u, hmem n u⟩, (c n).continuous.subtype_mk _⟩
  have hd (n : ℕ) : (C.restrict U).IsCausalPath (d n) :=
    IsCausalCurveOn.of_subtypeVal (hca n)
  have := Manifold.metrizableSpace_of_paracompactSpace I M
  obtain ⟨p, hp, φ, hφ, hlim⟩ := hK.tendsto_subseq hk
  let x : U := ⟨p, hA hp⟩
  have hstart : Tendsto (fun n ↦ d (φ n) 0) atTop (𝓝 x) := tendsto_subtype_rng.2 hlim
  let γ (n : ℕ) := IccExtend zero_le_one (d (φ n))
  have hb (n : ℕ) : BoundedVariationOn (Ψ ∘ γ n) (Icc 0 1) := by
    obtain ⟨B, hB⟩ := ((hd (φ n)).isLocallyLipschitzCurveOn.locallyLipschitzOn_comp
      hΨ).exists_lipschitzOnWith_of_compact isCompact_Icc
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (BoundedVariationOn.id_Icc 0 1)) (hB.comp_eVariationOn_le (g := id) (mapsTo_id _))
  -- The marked points escape while the initial points converge.
  have hlen : Tendsto (fun n ↦ (eVariationOn (Ψ ∘ γ n) (Icc 0 1)).toReal) atTop atTop := by
    have hu := ((fs.continuous_lpEmbedding w).tendsto x).comp hstart
    refine tendsto_atTop.2 fun R ↦ ?_
    filter_upwards [hu.eventually (Metric.ball_mem_nhds _ one_pos),
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually
        (eventually_ge_atTop (R + (1 + dist (Ψ x) 0)))] with n hn hn'
    let y := d (φ n) (t (φ n))
    have hout : (φ n : ℝ) < dist (Ψ y) 0 := lt_of_not_ge fun he ↦ ht (φ n) ⟨y, he, rfl⟩
    have hdist : dist (Ψ y) (Ψ (d (φ n) 0)) ≤
        (eVariationOn (Ψ ∘ γ n) (Icc 0 1)).toReal := by
      have hv := ENNReal.toReal_mono (hb n) (eVariationOn.edist_le (Ψ ∘ γ n)
        (t (φ n)).2 (left_mem_Icc.2 zero_le_one))
      have he (u : unitInterval) : γ n u = d (φ n) u := IccExtend_val _ _ u
      have hzero : γ n 0 = d (φ n) 0 := he 0
      rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Function.comp_apply,
        Function.comp_apply, he, hzero] at hv
      exact hv
    have hb' : dist (Ψ (d (φ n) 0)) (Ψ x) < 1 := hn
    have ha : R + (1 + dist (Ψ x) 0) ≤ (φ n : ℝ) := hn'
    exact le_of_add_le_add_right ((ha.trans hout.le).trans
      ((dist_triangle _ (Ψ (d (φ n) 0)) _).trans (add_le_add hdist
        ((dist_triangle _ (Ψ x) _).trans (add_le_add_left hb'.le _)))))
  obtain ⟨ψ, σ, Γ, -, -, hΓ, hi, hΓ0, hconv, -⟩ :=
    exists_tendsto_isFutureInextendible_of_tendsto_eVariationOn
      (fun _ ↦ hc.restrict U) (fun _ ↦ antitone_const) (fun _ ↦ iInf_const.symm)
      hΨ hinv (fs.injective_lpEmbedding w hw) (fs.isCompact_preimage_closedBall w hwf)
      (fun n ↦ hd (φ n)) hb hlen hstart
  have hi' : IsFutureInextendibleOn (j ∘ IciExtend Γ) (Ici 0) := by
    intro z _ hz
    have hz' : z ∈ A := hcl.isClosed.mem_of_tendsto hz
      (Eventually.of_forall fun u ↦ (IciExtend Γ u).2)
    exact hi ⟨z, hz'⟩ trivial (tendsto_subtype_rng.2 hz)
  have hz : (j ∘ IciExtend Γ) 0 ∈ K := by
    rw [Function.comp_apply, IciExtend_of_mem _ (mem_Ici.mpr le_rfl), hΓ0]
    exact hp
  apply h _ hz hΓ.subtypeVal hi'
  intro u hu
  rw [Function.comp_apply, IciExtend_of_mem _ hu]
  exact hS.mem_of_tendsto ((j.continuous.tendsto _).comp
    ((continuous_eval_const (⟨u, hu⟩ : Ici (0 : ℝ))).tendsto Γ |>.comp hconv))
      (Eventually.of_forall fun n ↦ hs _ (mem_range_self _))

omit [T2Space M] in
/-- In a causally simple manifold, the part of a causal future inside a closed set
is compact precisely when the set contains no future inextendible ray from the
initial compact set. Only diamonds from the initial set to the target must lie in it. -/
lemma IsCausallySimple.isCompact_causalFuture_inter_iff (hj : C.IsCausallySimple)
    (hc : C.IsClosedConeBundle) (hK : IsCompact K) (hS : IsClosed S)
    (hconv : C.causalFuture K ∩ C.causalPast S ⊆ S) :
    IsCompact (C.causalFuture K ∩ S) ↔
      ∀ γ : ℝ → M, γ 0 ∈ K → C.IsCausalCurveOn γ (Ici 0) →
        IsFutureInextendibleOn γ (Ici 0) → ¬ MapsTo γ (Ici 0) S := by
  have := hj.t2Space
  constructor
  · intro hcompact γ h₀ hγ hi hs
    have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    have hsc : C.IsStronglyCausalOn (C.causalFuture K ∩ S) :=
      fun x _ ↦ hj.isStronglyCausalOn x trivial
    obtain ⟨u, hu⟩ :=
      (hsc.eventually_notMem_of_isFutureInextendibleOn hcompact hγ hi).exists
    exact hu ⟨⟨γ 0, h₀, hγ.causalLE_of_le (mem_Ici.mpr le_rfl) u.2 u.2⟩, hs u.2⟩
  · intro h
    obtain ⟨L, hL, hbound⟩ := hc.exists_isCompact_of_no_future_ray hK hS h
    apply (hK.union hL).of_isClosed_subset ((hj.isClosed_causalFuture hK).inter hS)
    rintro y ⟨hy, hys⟩
    obtain ⟨x, hx, hxy⟩ := C.mem_causalFuture.mp hy
    rcases eq_or_ne x y with rfl | hne
    · exact Or.inl hx
    obtain ⟨c, hca, hx', hy', -⟩ :=
      exists_isCausalPath_of_mem_diamond (C.left_mem_diamond hxy) hne
    apply Or.inr
    refine hbound c hca (hx' ▸ hx) ?_ ⟨1, hy'⟩
    rintro _ ⟨t, rfl⟩
    have hseg (u v : unitInterval) (huv : u ≤ v) : C.CausalLE (c u) (c v) := by
      have hh := (C.isCausalPath_iff.mp hca).causalLE_of_le u.2 v.2 huv
      rwa [IccExtend_val, IccExtend_val] at hh
    exact hconv ⟨⟨c 0, hx' ▸ hx, hseg 0 t (unitInterval.nonneg t)⟩,
      ⟨c 1, hy' ▸ hys, hseg t 1 (unitInterval.le_one t)⟩⟩

/-- Future divergence of a continuous causal monotone is equivalent to global
hyperbolicity together with compactness of every time-truncated causal future
of a compact set. There is no condition on past divergence, the range of the
function, the existence of timelike directions or the boundary. -/
lemma IsClosedConeBundle.tendsto_atTop_iff_isCompact_causalFuture_inter
    (hc : C.IsClosedConeBundle) (hT : Continuous T)
    (hm : ∀ ⦃x y⦄, C.CausalLE x y → T x ≤ T y) :
    (∀ γ : ℝ → M, C.IsCausalCurveOn γ (Ici 0) → IsFutureInextendibleOn γ (Ici 0) →
      Tendsto (fun t : Ici (0 : ℝ) ↦ T (γ t)) atTop atTop) ↔
    C.IsGloballyHyperbolic ∧ ∀ K : Set M, IsCompact K → ∀ r : ℝ,
      IsCompact (C.causalFuture K ∩ T ⁻¹' Iic r) := by
  have he (hj : C.IsCausallySimple) (K : Set M) (hK : IsCompact K) (r : ℝ) :=
    hj.isCompact_causalFuture_inter_iff hc hK (isClosed_Iic (a := r) |>.preimage hT)
      fun _ hz ↦ by
        obtain ⟨y, hy, hxy⟩ := C.mem_causalPast.mp hz.2
        exact (hm hxy).trans hy
  constructor
  · intro ht
    have hg := hc.isGloballyHyperbolic_of_tendsto_atTop hT hm ht
    refine ⟨hg, fun K hK r ↦ (he hg.isCausallySimple K hK r).mpr ?_⟩
    intro γ _ hγ hi hs
    obtain ⟨t, ht'⟩ := ((ht γ hγ hi).eventually (eventually_gt_atTop r)).exists
    exact ht'.not_ge (hs t.2)
  · rintro ⟨hg, hbound⟩ γ hγ hi
    refine tendsto_atTop_atTop_of_monotone
      (fun a b hab ↦ hm (hγ.causalLE_of_le a.2 b.2 hab)) fun r ↦ ?_
    have hout := (he hg.isCausallySimple {γ 0} isCompact_singleton r).mp
      (hbound _ isCompact_singleton r) γ rfl hγ hi
    by_contra! h
    exact hout fun t ht ↦ (h ⟨t, ht⟩).le

section Cauchy

variable (hc : C.IsClosedConeBundle)
  (ht : ∀ x : M, (C.chronoPast {x}).Nonempty ∧ (C.chronoFuture {x}).Nonempty)
  (hp : C.IsCausallyPlain)

include hc ht hp

/-- The portion of the causal future of a compact set up to and including a
Cauchy hypersurface is compact. The hypersurface itself may be noncompact. -/
lemma IsCauchyHypersurface.isCompact_causalFuture_diff_chronoFuture
    (hs : C.IsCauchyHypersurface S) (hk : IsCompact K) :
    IsCompact (C.causalFuture K \ C.chronoFuture S) := by
  have := Manifold.metrizableSpace_of_paracompactSpace I M
  have hj := (hs.isGloballyHyperbolic_of_nonempty hc ht hp).isCausallySimple
  have hsub : C.causalFuture K ∩ C.causalPast (C.chronoFuture S)ᶜ ⊆ (C.chronoFuture S)ᶜ := by
    rintro x ⟨-, hy⟩ hx
    obtain ⟨y, hy, hxy⟩ := C.mem_causalPast.mp hy
    obtain ⟨s, hs', hsx⟩ := C.mem_chronoFuture.mp hx
    exact hy ⟨s, hs', hsx.trans_causalLE hp hxy⟩
  apply (hj.isCompact_causalFuture_inter_iff hc hk (C.isOpen_chronoFuture S).isClosed_compl
    hsub).mpr
  intro γ _ hγ hi hstay
  obtain ⟨t, hmem⟩ := (hs.eventually_mem_chronoFuture (fun x ↦ (ht x).1) hp hγ hi).exists
  exact hstay t.2 hmem

/-- A compact source casts a compact causal shadow on every Cauchy hypersurface.
Both time directions are included. -/
lemma IsCauchyHypersurface.isCompact_inter_causalFuture_union_causalPast
    (hs : C.IsCauchyHypersurface S) (hk : IsCompact K) :
    IsCompact (S ∩ (C.causalFuture K ∪ C.causalPast K)) := by
  have := Manifold.metrizableSpace_of_paracompactSpace I M
  have hf := hs.isCompact_causalFuture_diff_chronoFuture hc ht hp hk
  have hb := hs.reverse.isCompact_causalFuture_diff_chronoFuture hc.reverse
    (fun x ↦ by rw [reverse_chronoPast, reverse_chronoFuture]; exact (ht x).symm) hp.reverse hk
  rw [reverse_causalFuture, reverse_chronoFuture] at hb
  have he := C.exists_isTimelikeCurveOn_univ ht
  have ha := hs.isAchronal he
  have heq : S ∩ (C.causalFuture K ∪ C.causalPast K) =
      S ∩ (C.causalFuture K \ C.chronoFuture S ∪ C.causalPast K \ C.chronoPast S) := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨hx, hxk | hxk⟩
      · exact ⟨hx, Or.inl ⟨hxk, fun ⟨s, h, h'⟩ ↦ ha s h x hx h'⟩⟩
      · exact ⟨hx, Or.inr ⟨hxk, fun ⟨s, h, h'⟩ ↦ ha x hx s h h'⟩⟩
    · exact fun ⟨hx, hxk⟩ ↦ ⟨hx, hxk.imp And.left And.left⟩
  rw [heq, inter_comm]
  exact (hf.union hb).inter_right (hs.isClosed he)

/-- Compactness does not depend on the choice of Cauchy hypersurface. No field,
boundary tangency, differentiability of the slices or connectedness is needed. -/
lemma IsCauchyHypersurface.isCompact_iff {S' : Set M}
    (hs : C.IsCauchyHypersurface S) (hs' : C.IsCauchyHypersurface S') :
    IsCompact S ↔ IsCompact S' := by
  have := Manifold.metrizableSpace_of_paracompactSpace I M
  have aux {A B : Set M} (ha : C.IsCauchyHypersurface A)
      (hb : C.IsCauchyHypersurface B) (hA : IsCompact A) : IsCompact B := by
    have hu : C.causalFuture A ∪ C.causalPast A = univ := by
      refine eq_univ_of_forall fun x ↦ ?_
      by_cases hx : x ∈ A
      · exact Or.inl ⟨x, hx, C.causalLE_refl x⟩
      rcases ha.compl_subset (C.exists_isTimelikeCurveOn_univ ht) hx with h | h
      · exact Or.inr (C.chronoPast_subset_causalPast _ h)
      · exact Or.inl (C.chronoFuture_subset_causalFuture _ h)
    simpa only [hu, inter_univ] using
      hb.isCompact_inter_causalFuture_union_causalPast hc ht hp hA
  exact ⟨aux hs hs', aux hs' hs⟩

/-- For a time function with Cauchy levels at every attained value, properness
into its image is equivalent to compactness of any one Cauchy hypersurface.
No surjectivity or closedness of the image is required. -/
lemma IsTimeFunction.isProperTimeFunction_iff_isCompact (h : C.IsTimeFunction T)
    (hl : C.HasCauchyLevels T) (hs : C.IsCauchyHypersurface S) :
    C.IsProperTimeFunction T ↔ IsCompact S := by
  constructor
  · intro hpr
    rcases isEmpty_or_nonempty M with hem | hn
    · exact (Set.toFinite S).isCompact
    obtain ⟨x⟩ := hn
    exact ((hl _ (mem_range_self x)).isCompact_iff hc ht hp hs).mp (hpr.isCompact_level x)
  intro hk
  have := Manifold.metrizableSpace_of_paracompactSpace I M
  have hg := hs.isGloballyHyperbolic_of_nonempty hc ht hp
  apply h.isProperTimeFunction
  intro a ha b hb
  have hca := (hs.isCompact_iff hc ht hp (hl a ha)).mp hk
  have hcb := (hs.isCompact_iff hc ht hp (hl b hb)).mp hk
  apply (hg.isCompact_causalFuture_inter_causalPast hca hcb).of_isClosed_subset
    (isClosed_Icc.preimage h.1)
  rintro x ⟨hax, hxb⟩
  obtain ⟨γ, h0, hγ, h₁, h₂⟩ := C.exists_isTimelikeCurveOn_univ ht x
  obtain ⟨u, ⟨hu, hua⟩, -⟩ := hl a ha γ univ hγ h₁ h₂
  obtain ⟨v, ⟨hv, hvb⟩, -⟩ := hl b hb γ univ hγ h₁ h₂
  have hm := h.strictMonoOn hγ.isCausalCurveOn
  have he : (T ∘ γ) 0 = T x := congrArg T h0
  have hu0 : u ≤ 0 := (hm.le_iff_le hu (mem_univ 0)).mp
    ((mem_singleton_iff.mp hua).le.trans (hax.trans he.ge))
  have h0v : 0 ≤ v := (hm.le_iff_le (mem_univ 0) hv).mp
    ((he.le.trans hxb).trans (mem_singleton_iff.mp hvb).ge)
  rw [← h0]
  exact ⟨⟨γ u, hua, hγ.isCausalCurveOn.causalLE_of_le hu trivial hu0⟩,
    ⟨γ v, hvb, hγ.isCausalCurveOn.causalLE_of_le trivial hv h0v⟩⟩

/-- A time function with Cauchy levels fails to be proper onto its image exactly when
there is a noncompact Cauchy hypersurface. This includes the empty manifold. -/
lemma IsTimeFunction.not_isProperTimeFunction_iff_exists_noncompact_cauchy
    (h : C.IsTimeFunction T) (hl : C.HasCauchyLevels T) :
    ¬ C.IsProperTimeFunction T ↔ ∃ S, C.IsCauchyHypersurface S ∧ ¬ IsCompact S := by
  refine ⟨fun hn ↦ ?_, fun ⟨_, hs, hn⟩ ↦
    (h.isProperTimeFunction_iff_isCompact hc ht hp hl hs).not.mpr hn⟩
  rcases isEmpty_or_nonempty M with hem | hne
  · exact (hn (h.isProperTimeFunction fun _ ⟨x, _⟩ ↦ isEmptyElim x)).elim
  obtain ⟨x⟩ := hne
  have hs := hl (T x) ⟨x, rfl⟩
  exact ⟨_, hs, (h.isProperTimeFunction_iff_isCompact hc ht hp hl hs).not.mp hn⟩

/-- For real-valued properness the image must also be closed. -/
lemma IsTimeFunction.isProperMap_iff_isCompact_and_isClosed_range (h : C.IsTimeFunction T)
    (hl : C.HasCauchyLevels T) (hs : C.IsCauchyHypersurface S) :
    IsProperMap T ↔ IsCompact S ∧ IsClosed (range T) := by
  have he := h.isProperTimeFunction_iff_isCompact hc ht hp hl hs
  refine ⟨fun hpr ↦ ⟨he.mp ?_, hpr.isClosedMap.isClosed_range⟩,
    fun ⟨hk, hcl⟩ ↦ (he.mpr hk).isProperMap_iff.mpr hcl⟩
  exact h.isProperTimeFunction fun _ _ _ _ ↦ hpr.isCompact_preimage isCompact_Icc

end Cauchy

end Manifold.ConeStructure
