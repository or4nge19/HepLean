/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Relation

/-!
# Openness of the chronological relation

The relation `≪` of every cone structure is open, so the chronological future and past of every
set are open (O'Neill, Lemma 14.3).

## i. Overview

Timelike vectors are the fibres of the interior of the cone
bundle in `TM` (Minguzzi), an open set: near a timelike vector at `q`, every vector whose
coordinates in the trivialization of `TM` at `q` are close is timelike, and the straight segments of
the chart at `q` in those directions are timelike curves. O'Neill uses convex normal neighbourhoods
of a smooth metric; here chart segments replace geodesics.

This is more general than O'Neill's Lemma 14.3, which assumes a smooth metric, and than Minguzzi's,
which assumes a closed cone structure: there is no hypothesis. For a continuous cone structure, for
instance that of a `C⁰` time-oriented Lorentzian metric (`PseudoRiemannian.TimeOrientation`), the
timelike vectors are the open cones (`ConeStructure.timelike_cone_eq_interior`). With the open cones
in place of the timelike vectors the lemma would fail: on the plane with Minkowski's cone except on
the half-line `{x = 0, t > 0}`, where the cone degenerates to a ray, the segment from `(-1, 0)` to
the origin has its velocity in the open cones and the origin is not in `I⁺((-1, 0))`
(`Counterexample.ChronoOpen`).

## ii. Key results

* `TangentBundle.continuous_fiberNeg`: fiberwise negation is continuous on the tangent bundle, so
  time reversal keeps a cone structure closed, proper and continuous
  (`ConeStructure.IsContinuous.reverse`).
* `ConeStructure.exists_nhds_chronoLT`: in the chart at `q`, two nearby points whose chart
  difference is a positive multiple of a vector close to a timelike vector at `q` are
  chronologically related, through the straight segment.
* `ConeStructure.isOpen_chronoFuture`, `ConeStructure.isOpen_chronoPast`,
  `ConeStructure.isOpen_chronoLT`: O'Neill, Lemma 14.3.

## iii. Table of contents

- A. Openness of the chronological relation

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Lemma 14.3.
* E. Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019) 1930001, arXiv:1709.06494, Definition 2.4 (p. 15) and p. 18.
-/

/-!
## A. Openness of the chronological relation
-/

@[expose] public section

open Set Filter Bundle
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity within `s` of `φ ∘ γ` is the image of that of `γ` under the derivative of `φ`
within a set containing the image of `s`. -/
lemma velocityWithin_comp_mdifferentiableWithinAt {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] {φ : M' → M} {γ : ℝ → M'} {s : Set ℝ}
    {u : Set M'} {t : ℝ} (hφ : MDifferentiableWithinAt I' I φ u (γ t))
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I' γ s t) (hmaps : MapsTo γ s u)
    (hs : UniqueDiffWithinAt ℝ s t) :
    (velocityWithin I (φ ∘ γ) s t).2 =
      mfderivWithin I' I φ u (γ t) (velocityWithin I' γ s t).2 :=
  congrArg (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I (φ (γ t)) ↦
    L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))
    (mfderivWithin_comp t hφ hγ hmaps (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs))

/-- A curve differentiable within `s` at `t` has, in the chart at `γ t`, derivative within `s` its
velocity within `s`. -/
lemma MDifferentiableWithinAt.hasDerivWithinAt_extChartAt {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (h : MDifferentiableWithinAt 𝓘(ℝ) I γ s t) :
    HasDerivWithinAt (extChartAt I (γ t) ∘ γ) (velocityWithin I γ s t).2 s t := by
  have h' := h.hasMFDerivWithinAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, preimage_id, modelWithCornersSelf_coe, range_id, inter_univ,
    Function.comp_id, id_eq] at h'
  exact h'.hasDerivWithinAt

section Neg

variable [IsManifold I 1 M]

/-- Fiberwise negation is continuous on the tangent bundle. -/
lemma TangentBundle.continuous_fiberNeg :
    Continuous fun v : TangentBundle I M ↦ (⟨v.1, -v.2⟩ : TangentBundle I M) := by
  simpa only [neg_one_smul] using
    Bundle.continuous_fiberSMul E (TangentSpace I : M → Type _) (-1 : ℝ)

end Neg

namespace Manifold.ConeStructure

variable [IsManifold I 1 M] (C : ConeStructure I M)

omit [IsManifold I 1 M] in
/-- The open cones of the reversed structure are those of `C`, negated fiberwise. -/
lemma interiorTotalSet_reverse :
    C.reverse.interiorTotalSet =
      (fun v : TangentBundle I M ↦ (⟨v.1, -v.2⟩ : TangentBundle I M)) ⁻¹' C.interiorTotalSet := by
  ext v
  exact C.mem_interior_reverse_cone

lemma isOpen_interiorTotalSet_reverse (hC : IsOpen C.interiorTotalSet) :
    IsOpen C.reverse.interiorTotalSet := by
  rw [interiorTotalSet_reverse]
  exact hC.preimage TangentBundle.continuous_fiberNeg

/-- The reversed structure of a closed cone structure is closed. -/
lemma IsClosedConeBundle.reverse (hC : C.IsClosedConeBundle) :
    C.reverse.IsClosedConeBundle := by
  have h : C.reverse.totalSet ∪ {v : TangentBundle I M | v.2 = 0} =
      (fun v : TangentBundle I M ↦ (⟨v.1, -v.2⟩ : TangentBundle I M)) ⁻¹'
        (C.totalSet ∪ {v : TangentBundle I M | v.2 = 0}) := by
    ext v
    exact or_congr Iff.rfl neg_eq_zero.symm
  rw [IsClosedConeBundle, h]
  exact hC.preimage TangentBundle.continuous_fiberNeg

/-- The reversed structure of a proper cone structure is proper. -/
lemma IsProper.reverse (hC : C.IsProper) : C.reverse.IsProper where
  isClosedConeBundle := hC.isClosedConeBundle.reverse
  nonempty_timelike x := (hC.nonempty_timelike x).elim fun v hv ↦
    ⟨-v, by rwa [SetLike.mem_coe, reverse_timelike, mem_reverse_cone, neg_neg]⟩

/-- The reversed structure of a continuous cone structure is continuous. -/
lemma IsContinuous.reverse (hC : C.IsContinuous) : C.reverse.IsContinuous where
  toIsProper := hC.toIsProper.reverse
  isOpen_interiorTotalSet := C.isOpen_interiorTotalSet_reverse hC.isOpen_interiorTotalSet

/-- Near a timelike vector `v` at `q`, every vector whose coordinates in the trivialization of `TM`
at `q` are close to `v` is timelike. -/
lemma exists_nhds_symm_mem_timelike_cone {q : M} {v : E} (hv : v ∈ C.timelike.cone q) :
    ∃ N ∈ 𝓝 q, ∃ ε > 0, ∀ y ∈ N, ∀ u : E, dist u v < ε → y ∈ (chartAt H q).source ∧
      (trivializationAt E (TangentSpace I) q).symm y u ∈ C.timelike.cone y := by
  have hopen : IsOpen ((trivializationAt E (TangentSpace I) q).baseSet ×ˢ univ ∩
      (fun z : M × E ↦ (TotalSpace.mk' E z.1 ((trivializationAt E (TangentSpace I) q).symm z.1
        z.2) : TangentBundle I M)) ⁻¹' interior C.totalSet) :=
    (trivializationAt E (TangentSpace I) q).continuousOn_symm.isOpen_inter_preimage
      ((trivializationAt E (TangentSpace I) q).open_baseSet.prod isOpen_univ) isOpen_interior
  have hq : q ∈ (trivializationAt E (TangentSpace I) q).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) q
  have hsymm : (trivializationAt E (TangentSpace I) q).symm q v = v := by
    rw [← (trivializationAt E (TangentSpace I) q).symmL_apply (R := ℝ) hq,
      TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H q)]
    exact tangentCoordChange_self (I := I) (v := v) (mem_extChartAt_source q)
  have hmem : (q, v) ∈ (trivializationAt E (TangentSpace I) q).baseSet ×ˢ univ ∩
      (fun z : M × E ↦ (TotalSpace.mk' E z.1 ((trivializationAt E (TangentSpace I) q).symm z.1
        z.2) : TangentBundle I M)) ⁻¹' interior C.totalSet := by
    exact ⟨⟨hq, trivial⟩, (congrArg (· ∈ C.timelike.cone q) hsymm).mpr hv⟩
  obtain ⟨N, hN, B, hB, hNB⟩ := mem_nhds_prod_iff.1 (hopen.mem_nhds hmem)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨N, hN, ε, hε, fun y hy u hu ↦ ?_⟩
  have hyu : (y, u) ∈ N ×ˢ B := ⟨hy, hball (Metric.mem_ball.2 hu)⟩
  exact ⟨(hNB hyu).1.1, (hNB hyu).2⟩

/-- O'Neill's convex neighbourhoods, replaced by chart segments: near `q`, two points whose chart
difference is a positive multiple of a vector close to a timelike vector at `q` are joined by a
timelike straight segment in the chart at `q`. -/
lemma exists_nhds_chronoLT {q : M} {v : E} (hv : v ∈ C.timelike.cone q) :
    ∃ N ∈ 𝓝 q, ∃ ε > 0, ∀ y₀ ∈ N, ∀ y₁ ∈ N, ∀ l : ℝ, 0 < l →
      dist (l⁻¹ • (extChartAt I q y₁ - extChartAt I q y₀)) v < ε → C.ChronoLT y₀ y₁ := by
  obtain ⟨N₁, hN₁, ε, hε, hgood⟩ := C.exists_nhds_symm_mem_timelike_cone hv
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1 (extChartAt_preimage_mem_nhds (I := I) hN₁)
  obtain ⟨r₂, hr₂, hb₂⟩ :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) q)
  have hK : Convex ℝ (Metric.ball (extChartAt I q q) (min r₁ r₂) ∩ range I) :=
    (convex_ball _ _).inter I.convex_range
  have hKt : Metric.ball (extChartAt I q q) (min r₁ r₂) ∩ range I ⊆ (extChartAt I q).target :=
    fun z hz ↦ hb₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
  have hKN : ∀ z ∈ Metric.ball (extChartAt I q q) (min r₁ r₂) ∩ range I,
      (extChartAt I q).symm z ∈ N₁ := fun z hz ↦
    hb₁ (Metric.ball_subset_ball (min_le_left _ _) hz.1)
  refine ⟨extChartAt I q ⁻¹' Metric.ball (extChartAt I q q) (min r₁ r₂) ∩
    (extChartAt I q).source, inter_mem
    ((continuousAt_extChartAt (I := I) q).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (lt_min hr₁ hr₂)))
    (extChartAt_source_mem_nhds q), ε, hε, ?_⟩
  rintro y₀ ⟨hy₀, hy₀s⟩ y₁ ⟨hy₁, hy₁s⟩ l hl hdist
  have hK₀ : extChartAt I q y₀ ∈ Metric.ball (extChartAt I q q) (min r₁ r₂) ∩ range I :=
    ⟨hy₀, extChartAt_target_subset_range q ((extChartAt I q).map_source hy₀s)⟩
  have hK₁ : extChartAt I q y₁ ∈ Metric.ball (extChartAt I q q) (min r₁ r₂) ∩ range I :=
    ⟨hy₁, extChartAt_target_subset_range q ((extChartAt I q).map_source hy₁s)⟩
  have hzK : MapsTo (fun t : ℝ ↦ extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀))
      (Icc 0 1) (Metric.ball (extChartAt I q q) (min r₁ r₂) ∩ range I) :=
    fun t ht ↦ hK.add_smul_sub_mem hK₀ hK₁ ht
  have hz : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) 1
      (fun t : ℝ ↦ extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀)) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  have hcont : ContMDiffOn 𝓘(ℝ) I 1 ((extChartAt I q).symm ∘
      fun t : ℝ ↦ extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀)) (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm q).comp hz.contMDiffOn fun t ht ↦ hKt (hzK ht)
  refine ⟨_, IsPiecewiseConeCurveOn.of_contMDiffOn ordConnected_Icc hcont le_rfl
    fun _ _ _ hsub t ht ↦ ?_, ?_, ?_⟩
  · have ht' : t ∈ Icc (0 : ℝ) 1 := hsub ht
    have hzt := hzK ht'
    have hx : (extChartAt I q).symm
        (extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀)) ∈
          (chartAt H q).source := by
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I q).map_target (hKt hzt)
    have hderiv : HasDerivWithinAt
        (fun t : ℝ ↦ extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀))
        (extChartAt I q y₁ - extChartAt I q y₀) (Icc 0 1) t := by
      simpa using ((hasDerivAt_id t).smul_const
        (extChartAt I q y₁ - extChartAt I q y₀)).const_add (extChartAt I q y₀) |>.hasDerivWithinAt
    have hvel := velocityWithin_comp_mdifferentiableWithinAt (I := I)
      (φ := (extChartAt I q).symm)
      (γ := fun t : ℝ ↦ extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀))
      (mdifferentiableWithinAt_extChartAt_symm (hKt hzt))
      (hz.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt (fun t ht ↦ (hzK ht).2)
      (uniqueDiffOn_Icc zero_lt_one t ht')
    rw [velocityWithin_model_space, hderiv.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht')]
      at hvel
    have hsymmL := TangentBundle.symmL_trivializationAt (I := I) hx
    rw [(extChartAt I q).right_inv (hKt hzt)] at hsymmL
    have hw : (velocityWithin I ((extChartAt I q).symm ∘
        fun t : ℝ ↦ extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀))
          (Icc 0 1) t).2 =
        l • (trivializationAt E (TangentSpace I) q).symm ((extChartAt I q).symm
          (extChartAt I q y₀ + t • (extChartAt I q y₁ - extChartAt I q y₀)))
          (l⁻¹ • (extChartAt I q y₁ - extChartAt I q y₀)) := by
      rw [hvel, ← hsymmL, ← (trivializationAt E (TangentSpace I) q).symmL_apply (R := ℝ) hx,
        ← map_smul, smul_inv_smul₀ hl.ne']
      rfl
    rw [hw]
    exact (C.timelike.cone _).smul_mem hl (hgood _ (hKN _ hzt) _ hdist).2
  · simp only [Function.comp_apply, zero_smul, add_zero]
    exact (extChartAt I q).left_inv hy₀s
  · simp only [Function.comp_apply, one_smul, add_sub_cancel]
    exact (extChartAt I q).left_inv hy₁s

/-- If two differentiable curves meet with future timelike relative velocity, the
second curve lies in the chronological future of the first immediately to the right.
The comparison uses only the derivatives within the parameter set. -/
lemma eventually_chronoLT_of_sub_velocityWithin_mem
    {c d : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hc : MDifferentiableWithinAt 𝓘(ℝ) I c s t)
    (hd : MDifferentiableWithinAt 𝓘(ℝ) I d s t)
    (he : d t = c t)
    (hv : let u : E := (velocityWithin I c s t).2
          let v : E := (velocityWithin I d s t).2
          v - u ∈ C.timelike.cone (c t)) :
    ∀ᶠ u in 𝓝[s ∩ Ioi t] t, C.ChronoLT (c u) (d u) := by
  obtain ⟨N, hN, ε, hε, hseg⟩ := C.exists_nhds_chronoLT hv
  have hd' : HasDerivWithinAt (extChartAt I (c t) ∘ d) ((velocityWithin I d s t).2 : E) s t := by
    rw [← he]
    exact hd.hasDerivWithinAt_extChartAt
  have hlim := hasDerivWithinAt_iff_tendsto_slope.mp
    (hd'.sub hc.hasDerivWithinAt_extChartAt)
  have hsub : s ∩ Ioi t ⊆ s \ {t} := fun x hx ↦ ⟨hx.1, ne_of_gt hx.2⟩
  have hn : N ∈ 𝓝 (d t) := he.symm ▸ hN
  filter_upwards [(hc.continuousWithinAt.mono inter_subset_left).preimage_mem_nhdsWithin hN,
    (hd.continuousWithinAt.mono inter_subset_left).preimage_mem_nhdsWithin hn,
    (hlim.mono_left (nhdsWithin_mono t hsub)).eventually (Metric.ball_mem_nhds _ hε),
    self_mem_nhdsWithin] with u hu hv hu' hut
  apply hseg _ hu _ hv (u - t) (sub_pos.mpr hut.2)
  simpa only [Metric.mem_ball, slope_def_module, Pi.sub_apply, Function.comp_apply,
    he, sub_self, sub_zero] using hu'

/-- `I⁺(p)` is a neighbourhood of each of its points. -/
lemma chronoFuture_singleton_mem_nhds {p q : M} (h : C.ChronoLT p q) :
    C.chronoFuture {p} ∈ 𝓝 q := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  have hpw := IsPiecewiseConeCurveOn.isPiecewiseContMDiffOn hγ 0 1 subset_rfl
  obtain ⟨c₀, ⟨hc₀, hγc₀⟩, hc₀1⟩ :=
    ((hpw.eventually_contMDiffOn_Icc_right zero_lt_one).and self_mem_nhdsWithin).exists
  have hc₀1 : c₀ < 1 := hc₀1
  have hv := IsPiecewiseConeCurveOn.velocityWithin_mem hγ c₀ 1 hc₀1 (Icc_subset_Icc_left hc₀)
    hγc₀ 1 ⟨hc₀1.le, le_rfl⟩
  obtain ⟨N, hN, ε, hε, hseg⟩ := C.exists_nhds_chronoLT hv
  have hdiff : MDifferentiableWithinAt 𝓘(ℝ) I γ (Icc c₀ 1) 1 :=
    (hγc₀ 1 ⟨hc₀1.le, le_rfl⟩).mdifferentiableWithinAt one_ne_zero
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hdiff.hasDerivWithinAt_extChartAt
  rw [Icc_sdiff_right, nhdsWithin_Ico_eq_nhdsLT hc₀1] at hslope
  have hγN : ∀ᶠ c in 𝓝[<] (1 : ℝ), γ c ∈ N := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hc₀1]
    exact nhdsWithin_mono 1 Ico_subset_Icc_self ((hγc₀.continuousOn 1 ⟨hc₀1.le, le_rfl⟩) hN)
  obtain ⟨c, hcN, hcs, hc₀c, hc1⟩ := (hγN.and (Filter.Eventually.and
    (hslope (Metric.ball_mem_nhds _ (half_pos hε))) (Filter.Eventually.and
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hc₀1)) self_mem_nhdsWithin))).exists
  have hc1 : c < 1 := hc1
  have hc1' : 0 < 1 - c := sub_pos.2 hc1
  have hpc : C.ChronoLT (γ 0) (γ c) := chronoLT_of_isTimelikeCurveOn
    (IsPiecewiseConeCurveOn.mono hγ (Icc_subset_Icc_right hc1.le) ordConnected_Icc)
    (hc₀.trans_lt hc₀c)
  have hs : slope (extChartAt I (γ 1) ∘ γ) 1 c =
      (1 - c)⁻¹ • (extChartAt I (γ 1) (γ 1) - extChartAt I (γ 1) (γ c)) := by
    rw [slope_def_module, Function.comp_apply, Function.comp_apply, ← neg_sub 1 c, inv_neg,
      neg_smul, ← smul_neg, neg_sub]
  refine mem_of_superset (inter_mem hN ((continuousAt_extChartAt (I := I) (γ 1)).preimage_mem_nhds
    (Metric.ball_mem_nhds _ (mul_pos hc1' (half_pos hε))))) fun q' hq' ↦
    ⟨γ 0, rfl, hpc.trans (hseg _ hcN _ hq'.1 (1 - c) hc1' ?_)⟩
  have hq'd : dist (extChartAt I (γ 1) q') (extChartAt I (γ 1) (γ 1)) < (1 - c) * (ε / 2) :=
    hq'.2
  have hfirst : dist ((1 - c)⁻¹ • (extChartAt I (γ 1) q' - extChartAt I (γ 1) (γ c)))
      (slope (extChartAt I (γ 1) ∘ γ) 1 c) < ε / 2 := by
    rw [hs, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hc1', ← dist_eq_norm, inv_mul_lt_iff₀ hc1']
    exact hq'd
  calc dist ((1 - c)⁻¹ • (extChartAt I (γ 1) q' - extChartAt I (γ 1) (γ c)))
        (velocityWithin I γ (Icc c₀ 1) 1).2
      ≤ dist ((1 - c)⁻¹ • (extChartAt I (γ 1) q' - extChartAt I (γ 1) (γ c)))
          (slope (extChartAt I (γ 1) ∘ γ) 1 c) +
        dist (slope (extChartAt I (γ 1) ∘ γ) 1 c) (velocityWithin I γ (Icc c₀ 1) 1).2 :=
          dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfirst hcs
    _ = ε := add_halves ε

/-- The chronological future of every set is open (O'Neill, Lemma 14.3), for every cone
structure. -/
lemma isOpen_chronoFuture (A : Set M) : IsOpen (C.chronoFuture A) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨p, hp, hpq⟩
  exact mem_of_superset (C.chronoFuture_singleton_mem_nhds hpq) fun r ⟨_, hp', hr⟩ ↦
    ⟨p, hp, (mem_singleton_iff.1 hp') ▸ hr⟩

/-- The chronological past of every set is open (O'Neill, Lemma 14.3). -/
lemma isOpen_chronoPast (A : Set M) : IsOpen (C.chronoPast A) := by
  rw [← reverse_chronoFuture]
  exact C.reverse.isOpen_chronoFuture A

/-- The relation `≪` is open (O'Neill, Lemma 14.3), for every cone structure. -/
lemma isOpen_chronoLT : IsOpen {x : M × M | C.ChronoLT x.1 x.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p, q⟩ hpq
  obtain ⟨r, hpr, hrq⟩ := ChronoLT.exists_between hpq
  refine mem_of_superset (prod_mem_nhds ((C.isOpen_chronoPast {r}).mem_nhds ⟨r, rfl, hpr⟩)
    ((C.isOpen_chronoFuture {r}).mem_nhds ⟨r, rfl, hrq⟩)) ?_
  rintro ⟨x, y⟩ ⟨⟨_, hx, h₁⟩, ⟨_, hy, h₂⟩⟩
  rw [mem_singleton_iff] at hx hy
  subst hx hy
  exact h₁.trans h₂

end Manifold.ConeStructure
