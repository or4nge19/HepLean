/-
Copyright (c) 2023 Winston Yin. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.FlowRegularity

/-!
# Local flows and the group law in a chart

A field of class `C¹` at an interior point admits a local flow on a common neighbourhood
for all available orders.

## i. Overview

Uniqueness inside one chart gives composition and inversion
as identities of germs, without assuming that the manifold is Hausdorff.

## ii. Key results

* `hasDerivAt_extChartAt_comp_extChartAt_symm_comp`
* `ContMDiffAt.eventually_flow_add`
* `ContMDiffAt.eventually_flow_sub_flow`
* `ContMDiffAt.exists_localFlow_eventually_flow_add`

## iii. Table of contents

- A. Local flows and the group law in a chart
- B. Uniqueness and the group law

## iv. References

* `Mathlib.Geometry.Manifold.ContMDiff.Atlas`
* `Mathlib.Geometry.Manifold.ContMDiff.Constructions`
* `Mathlib.Geometry.Manifold.ContMDiff.NormedSpace`
-/

/-!
## A. Local flows and the group law in a chart
-/

@[expose] public section

open Set Function Filter
open scoped Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- In the chart at `x₀`, a curve `f` with velocity `tangentCoordChange I y x₀ y w` at `f t`,
`y = (extChartAt I x₀).symm (f t)`, reads in the chart at `y` with velocity `w`. -/
lemma hasDerivAt_extChartAt_comp_extChartAt_symm_comp {x₀ : M} {f : ℝ → E} {t : ℝ} {w : E}
    (hmem : f t ∈ interior (extChartAt I x₀).target)
    (hf : HasDerivAt f (tangentCoordChange I ((extChartAt I x₀).symm (f t)) x₀
      ((extChartAt I x₀).symm (f t)) w) t) :
    HasDerivAt ((extChartAt I ((extChartAt I x₀).symm (f t)) ∘ (extChartAt I x₀).symm) ∘ f)
      w t := by
  have hft1 : (extChartAt I x₀).symm (f t) ∈ (extChartAt I x₀).source :=
    (extChartAt I x₀).map_target (interior_subset hmem)
  have hft2 := mem_extChartAt_source (I := I) ((extChartAt I x₀).symm (f t))
  have h := (HasFDerivWithinAt.hasFDerivAt (s := range I)
    (((extChartAt I x₀).right_inv (interior_subset hmem)) ▸
      hasFDerivWithinAt_tangentCoordChange ⟨hft1, hft2⟩)
    (mem_nhds_iff.mpr ⟨_, interior_subset.trans (extChartAt_target_subset_range _),
      isOpen_interior, hmem⟩)).comp_hasDerivAt t hf
  rwa [tangentCoordChange_comp ⟨⟨hft2, hft1⟩, hft2⟩, tangentCoordChange_self hft2] at h

/-- **From the chart to the manifold.** A curve `f` in the chart at `x₀`, interior to its target,
with velocity `tangentCoordChange I y x₀ y w` at `f t`, `y = (extChartAt I x₀).symm (f t)`, reads
on `M` as a curve with velocity `w` at `t`. -/
lemma hasMFDerivAt_extChartAt_symm_comp_of_hasDerivAt {x₀ : M} {f : ℝ → E} {t : ℝ} {w : E}
    (hmem : f t ∈ interior (extChartAt I x₀).target)
    (hf : HasDerivAt f (tangentCoordChange I ((extChartAt I x₀).symm (f t)) x₀
      ((extChartAt I x₀).symm (f t)) w) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I ((extChartAt I x₀).symm ∘ f) t ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
  refine ⟨(continuousAt_extChartAt_symm'' (interior_subset hmem)).comp hf.continuousAt,
    HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps, hasDerivWithinAt_univ]
  exact hasDerivAt_extChartAt_comp_extChartAt_symm_comp hmem hf

/-- **The chart representative of a `C^n` vector field.** If `M` is `C^{n+1}` and `v` is `C^n` at
`(extChartAt I x₀).symm z` for `z` interior to the target of the chart at `x₀`, then
`z ↦ tangentCoordChange I y x₀ y (v y)`, `y = (extChartAt I x₀).symm z`, is `C^n` at `z`. -/
lemma ContMDiffAt.contDiffAt_tangentCoordChange {n : ℕ∞} [IsManifold I (n + 1) M]
    {v : (x : M) → TangentSpace I x} {x₀ : M} {z : E}
    (hv : ContMDiffAt I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))
      ((extChartAt I x₀).symm z)) (hz : z ∈ interior (extChartAt I x₀).target) :
    ContDiffAt ℝ n (fun z ↦ tangentCoordChange I ((extChartAt I x₀).symm z) x₀
      ((extChartAt I x₀).symm z) (v ((extChartAt I x₀).symm z))) z := by
  have : IsManifold I n M := .of_le (n := (n : WithTop ℕ∞) + 1) le_self_add
  have := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  have hsrc : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source :=
    extChartAt_source I x₀ ▸ (extChartAt I x₀).map_target (interior_subset hz)
  have h := ((contMDiffAt_iff_of_mem_source (x := x₀) (y := (⟨x₀, v x₀⟩ : TangentBundle I M))
    hsrc ((TangentBundle.mem_chart_source_iff _ _).mpr hsrc)).mp hv).2
  rw [(extChartAt I x₀).right_inv (interior_subset hz)] at h
  exact (h.contDiffAt (mem_nhds_iff.mpr ⟨_, interior_subset.trans
    (extChartAt_target_subset_range _), isOpen_interior, hz⟩)).snd

/-- **Smooth local flow on a manifold.** Let `v` be a vector field of class `C¹` at an interior
point `x₀` of `M`, and `s` a neighbourhood of `x₀`. There are `ε > 0`, an open neighbourhood `u`
of `x₀` and `φ : ℝ → M → M` mapping `u` into `interior s` at every time, with `φ t₀ x = x` and
`t ↦ φ t x` an integral curve of `v` on `(t₀ - ε, t₀ + ε)` for `x ∈ u`, such that
`(t, x) ↦ φ t x` is `C¹` on `(t₀ - ε, t₀ + ε) × u`, and `C^n` there whenever `M` is `C^{n+1}` and
`v` is `C^n` on `s`, for every `n ≤ ∞`; `ε` and `u` do not depend on `n`. -/
lemma ContMDiffAt.exists_localFlow [CompleteSpace E] {v : (x : M) → TangentSpace I x}
    {x₀ : M} {s : Set M}
    (hv : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) x₀)
    (hx : I.IsInteriorPoint x₀) (hs : s ∈ 𝓝 x₀) (t₀ : ℝ) :
    ∃ ε > 0, ∃ u ∈ 𝓝 x₀, IsOpen u ∧ ∃ φ : ℝ → M → M, (∀ t, MapsTo (φ t) u (interior s)) ∧
      (∀ x ∈ u, φ t₀ x = x ∧ IsMIntegralCurveOn (φ · x) v (Ioo (t₀ - ε) (t₀ + ε))) ∧
      ContMDiffOn (𝓘(ℝ).prod I) I 1 (uncurry φ) (Ioo (t₀ - ε) (t₀ + ε) ×ˢ u) ∧
      ∀ n : ℕ∞, IsManifold I (n + 1) M →
        ContMDiffOn I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) s →
        ContMDiffOn (𝓘(ℝ).prod I) I n (uncurry φ) (Ioo (t₀ - ε) (t₀ + ε) ×ˢ u) := by
  set F : E → E := fun z ↦ tangentCoordChange I ((extChartAt I x₀).symm z) x₀
    ((extChartAt I x₀).symm z) (v ((extChartAt I x₀).symm z))
  have hF1 : ContDiffAt ℝ 1 F (extChartAt I x₀ x₀) :=
    ((contMDiffAt_iff.mp hv).2.contDiffAt (range_mem_nhds_isInteriorPoint hx)).snd
  set U : Set E := interior (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' interior s ∩
    {z | ContDiffAt ℝ 1 F z}
  have hU : U ∈ 𝓝 (extChartAt I x₀ x₀) :=
    inter_mem (inter_mem (isOpen_interior.mem_nhds (I.isInteriorPoint_iff.mp hx))
      ((continuousAt_extChartAt_symm x₀).preimage_mem_nhds
        (by rw [extChartAt_to_inv]; exact interior_mem_nhds.mpr hs)))
      (hF1.eventually (by simp))
  have hFU : ContDiffOn ℝ 1 F U := fun z hz ↦ hz.2.contDiffWithinAt
  obtain ⟨ε, hε, V, hV, hVo, ψ, hψ, hψn⟩ := hFU.exists_localFlow_all_orders hU t₀
  have hψU : ∀ x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' V, ∀ t,
      ψ (extChartAt I x₀ x) t ∈ U := fun x hx t ↦ interior_subset ((hψ _ hx.2).2.1 t)
  have hsmooth : ∀ n : ℕ∞, IsManifold I n M → ContDiffOn ℝ n F U →
      ContMDiffOn (𝓘(ℝ).prod I) I n
        (fun q : ℝ × M ↦ (extChartAt I x₀).symm (ψ (extChartAt I x₀ q.2) q.1))
        (Ioo (t₀ - ε) (t₀ + ε) ×ˢ
          ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' V)) :=
    fun n _ hFn q hq ↦ (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      (mem_interior_iff_mem_nhds.mp (hψU q.2 hq.2 q.1).1.1)).comp q
      ((((hψn n hFn).contDiffAt (x := (q.1, extChartAt I x₀ q.2))
        ((isOpen_Ioo.prod hVo).mem_nhds ⟨hq.1, hq.2.2⟩)).contMDiffAt).comp q
        (contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt'
          (extChartAt_source I x₀ ▸ hq.2.1)).comp q contMDiffAt_snd) :
          ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × E) n
            (fun q : ℝ × M ↦ (q.1, extChartAt I x₀ q.2)) q))).contMDiffWithinAt
  refine ⟨ε, hε, _, inter_mem (extChartAt_source_mem_nhds (I := I) x₀)
    ((continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds hV),
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      hVo, fun t x ↦ (extChartAt I x₀).symm (ψ (extChartAt I x₀ x) t),
    fun t x hx ↦ (hψU x hx t).1.2, fun x hx ↦ ⟨?_, fun t ht ↦ ?_⟩,
    hsmooth 1 (.of_le (n := 1) (by simp)) hFU, fun n hM hvn ↦
      hsmooth n (.of_le (n := (n : WithTop ℕ∞) + 1) le_self_add) fun z hz ↦
        ((hvn.contMDiffAt (mem_interior_iff_mem_nhds.mp hz.1.2)).contDiffAt_tangentCoordChange
          hz.1.1).contDiffWithinAt⟩
  · dsimp only
    rw [(hψ _ hx.2).1, (extChartAt I x₀).left_inv hx.1]
  · exact (hasMFDerivAt_extChartAt_symm_comp_of_hasDerivAt (hψU x hx t).1.1
      ((hψ _ hx.2).2.2 t ht)).hasMFDerivWithinAt

/-!
## B. Uniqueness and the group law
-/

/-- **From the manifold to the chart.** A curve on `M` with velocity `w` at `t` within any set of
times `s`, through a point of the chart at `p`, reads in that chart with velocity
`tangentCoordChange I (γ t) p (γ t) w` within `s`. -/
lemma HasMFDerivWithinAt.hasDerivWithinAt_extChartAt_comp {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    {p : M} {w : E} (hγ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ s t ((1 : ℝ →L[ℝ] ℝ).smulRight w))
    (hsrc : γ t ∈ (extChartAt I p).source) :
    HasDerivWithinAt (extChartAt I p ∘ γ) (tangentCoordChange I (γ t) p (γ t) w) s t := by
  have h₂ := hγ.2
  simp only [mfld_simps] at h₂
  rw [← extChartAt_coe] at h₂
  refine ((hasFDerivWithinAt_tangentCoordChange ⟨mem_extChartAt_source (γ t), hsrc⟩)
    |>.comp_hasDerivWithinAt t (hasDerivWithinAt_iff_hasFDerivWithinAt.mpr h₂)
      fun τ _ ↦ ?_).congr_of_eventuallyEq (eventually_of_mem
        (hγ.1.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I := I) (γ t)))
        fun τ hτ ↦ ?_) ?_
  · simp only [comp_apply]
    exact mem_range_self _
  · simp only [comp_apply, (extChartAt I (γ t)).left_inv hτ]
  · simp only [comp_apply, (extChartAt I (γ t)).left_inv (mem_extChartAt_source (γ t))]

/-- An integral curve of `v` on any set of times, staying in the source of the chart at `p`, reads
in that chart as an integral curve of the chart representative of `v`. -/
lemma IsMIntegralCurveOn.isIntegralCurveOn_extChartAt_comp {v : (x : M) → TangentSpace I x}
    {γ : ℝ → M} {s : Set ℝ} (hγ : IsMIntegralCurveOn γ v s) {p : M}
    (hsrc : ∀ t ∈ s, γ t ∈ (extChartAt I p).source) :
    IsIntegralCurveOn (extChartAt I p ∘ γ) (fun _ z ↦ tangentCoordChange I
      ((extChartAt I p).symm z) p ((extChartAt I p).symm z) (v ((extChartAt I p).symm z))) s :=
  fun t ht ↦ ((hγ t ht).hasDerivWithinAt_extChartAt_comp (hsrc t ht)).congr_deriv
    (congrArg (fun y ↦ tangentCoordChange I y p y (v y))
      ((extChartAt I p).left_inv (hsrc t ht)).symm)

/-- **Uniqueness in one chart, without `T2Space`.** On a preconnected set of times, two integral
curves of `v` that stay in the source of the chart at `p` and meet agree, as soon as the chart
representative of `v` is `C¹` along one of them. -/
lemma IsMIntegralCurveOn.eqOn_of_mem_extChartAt_source {v : (x : M) → TangentSpace I x}
    {γ γ' : ℝ → M} {s : Set ℝ} {t₀ : ℝ} {p : M} (hs : IsPreconnected s)
    (ht₀ : t₀ ∈ s) (hγ : IsMIntegralCurveOn γ v s) (hγ' : IsMIntegralCurveOn γ' v s)
    (hsrc : ∀ t ∈ s, γ t ∈ (extChartAt I p).source)
    (hsrc' : ∀ t ∈ s, γ' t ∈ (extChartAt I p).source)
    (hf : ∀ t ∈ s, ContDiffAt ℝ 1 (fun z ↦ tangentCoordChange I ((extChartAt I p).symm z) p
      ((extChartAt I p).symm z) (v ((extChartAt I p).symm z))) (extChartAt I p (γ' t)))
    (h : γ t₀ = γ' t₀) : EqOn γ γ' s := fun t ht ↦
  (extChartAt I p).injOn (hsrc t ht) (hsrc' t ht) <|
    IsIntegralCurveOn.eqOn_of_contDiffAt hs ht₀ (hγ.isIntegralCurveOn_extChartAt_comp hsrc)
      (hγ'.isIntegralCurveOn_extChartAt_comp hsrc') hf (congrArg _ h) ht

/-- **Local uniqueness on `M` within an interval of times, without `T2Space`.** Two integral
curves of `v` on an interval `s ∋ t` that agree at `t`, where `v` is `C¹` and `M` interior, agree
near `t` within `s`, also when `t` is an endpoint of `s`. -/
lemma IsMIntegralCurveOn.eventuallyEq_nhdsWithin_of_contMDiffAt
    {v : (x : M) → TangentSpace I x} {γ γ' : ℝ → M} {s : Set ℝ} {t : ℝ} (hs : s.OrdConnected)
    (ht : t ∈ s) (hγ : IsMIntegralCurveOn γ v s) (hγ' : IsMIntegralCurveOn γ' v s)
    (hv : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ' t))
    (hint : I.IsInteriorPoint (γ' t)) (h : γ t = γ' t) : γ =ᶠ[𝓝[s] t] γ' := by
  have hF1 : ContDiffAt ℝ 1 (fun z ↦ tangentCoordChange I ((extChartAt I (γ' t)).symm z) (γ' t)
      ((extChartAt I (γ' t)).symm z) (v ((extChartAt I (γ' t)).symm z)))
      (extChartAt I (γ' t) (γ' t)) :=
    ((contMDiffAt_iff.mp hv).2.contDiffAt (range_mem_nhds_isInteriorPoint hint)).snd
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem
    ((hγ.continuousWithinAt ht).preimage_mem_nhdsWithin (by
      rw [h]
      exact extChartAt_source_mem_nhds (I := I) (γ' t) : (extChartAt I (γ' t)).source ∈ 𝓝 (γ t)))
    ((hγ'.continuousWithinAt ht).preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds (I := I) (γ' t))))
  rw [Real.ball_eq_Ioo] at hδs
  have hJ : Ioo (t - δ) (t + δ) ∩ s ∈ 𝓝[s] t :=
    mem_nhdsWithin.mpr ⟨_, isOpen_Ioo, ⟨by linarith, by linarith⟩, subset_rfl⟩
  filter_upwards [(((hγ.mono inter_subset_right).isIntegralCurveOn_extChartAt_comp (p := γ' t)
    fun τ hτ ↦ (hδs hτ).1).eventuallyEq_nhdsWithin_of_contDiffAt (ordConnected_Ioo.inter hs)
      ⟨⟨by linarith, by linarith⟩, ht⟩
        ((hγ'.mono inter_subset_right).isIntegralCurveOn_extChartAt_comp (p := γ' t)
          fun τ hτ ↦ (hδs hτ).2) hF1 (congrArg _ h)).filter_mono (nhdsWithin_le_of_mem hJ), hJ]
    with τ hτ hτJ
  exact (extChartAt I (γ' t)).injOn (hδs hτJ).1 (hδs hτJ).2 hτ

/-- **Uniqueness of integral curves on `M`.** On a preconnected set of times, two integral curves
of `v` that meet agree, as soon as `v` is `C¹` at, and `M` interior along, one of them. Mathlib's
`isMIntegralCurveOn_Ioo_eqOn_of_contMDiff` asks `v` to be `C¹` everywhere, on an open interval. -/
lemma IsMIntegralCurveOn.eqOn_of_contMDiffAt [T2Space M] {v : (x : M) → TangentSpace I x}
    {γ γ' : ℝ → M} {s : Set ℝ} {t₀ : ℝ} (hs : IsPreconnected s)
    (ht₀ : t₀ ∈ s) (hγ : IsMIntegralCurveOn γ v s) (hγ' : IsMIntegralCurveOn γ' v s)
    (hv : ∀ t ∈ s, ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ' t))
    (hint : ∀ t ∈ s, I.IsInteriorPoint (γ' t)) (h : γ t₀ = γ' t₀) : EqOn γ γ' s :=
  hs.eqOn_of_eventuallyEq_nhdsWithin hγ.continuousOn hγ'.continuousOn
    (fun t ht ↦ hγ.eventuallyEq_nhdsWithin_of_contMDiffAt hs.ordConnected ht hγ' (hv t ht)
      (hint t ht)) ht₀ h

/-- **Germ group law of a local flow, without `T2Space`.** Let `v` be `C¹` at an interior point
`x₀`, and `φ` a family of integral curves `φ · x` of `v` on `(t₀ - ε, t₀ + ε)` with `φ t₀ x = x`
for `x` near `x₀`, jointly continuous at `(t₀, x₀)` (as is the flow of
`ContMDiffAt.exists_localFlow`). Then `φ (t₀ + s + t) x = φ (t₀ + s) (φ (t₀ + t) x)` for
`(s, t, x)` near `(0, 0, x₀)`. -/
lemma ContMDiffAt.eventually_flow_add {v : (x : M) → TangentSpace I x} {x₀ : M}
    (hv : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) x₀)
    (hx : I.IsInteriorPoint x₀) {φ : ℝ → M → M} {t₀ ε : ℝ} (hε : 0 < ε)
    (hφ : ∀ᶠ x in 𝓝 x₀, φ t₀ x = x ∧ IsMIntegralCurveOn (φ · x) v (Ioo (t₀ - ε) (t₀ + ε)))
    (hc : ContinuousAt (uncurry φ) (t₀, x₀)) :
    ∀ᶠ p : ℝ × ℝ × M in 𝓝 (0, 0, x₀),
      φ (t₀ + p.1 + p.2.1) p.2.2 = φ (t₀ + p.1) (φ (t₀ + p.2.1) p.2.2) := by
  have hF1 : ContDiffAt ℝ 1 (fun z ↦ tangentCoordChange I ((extChartAt I x₀).symm z) x₀
      ((extChartAt I x₀).symm z) (v ((extChartAt I x₀).symm z))) (extChartAt I x₀ x₀) :=
    ((contMDiffAt_iff.mp hv).2.contDiffAt (range_mem_nhds_isInteriorPoint hx)).snd
  have hW := inter_mem (extChartAt_source_mem_nhds (I := I) x₀)
    ((continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds (hF1.eventually (by simp)))
  obtain ⟨A₁, hA₁, B₁, hB₁, h₁⟩ := mem_nhds_prod_iff.mp (hc.preimage_mem_nhds
    (by rw [uncurry_apply_pair, hφ.self_of_nhds.1]; exact hW))
  obtain ⟨A₂, hA₂, B₂, hB₂, h₂⟩ := mem_nhds_prod_iff.mp (hc.preimage_mem_nhds
    (by rw [uncurry_apply_pair, hφ.self_of_nhds.1]; exact inter_mem hB₁ hφ))
  obtain ⟨η₁, hη₁, hA₁'⟩ := Metric.mem_nhds_iff.mp hA₁
  obtain ⟨η₂, hη₂, hA₂'⟩ := Metric.mem_nhds_iff.mp hA₂
  rw [Real.ball_eq_Ioo] at hA₁' hA₂'
  obtain ⟨η, hη, hη₁η, hη₂η, hεη⟩ : ∃ η > 0, 2 * η ≤ η₁ ∧ 2 * η ≤ η₂ ∧ 2 * η ≤ ε :=
    ⟨min (min η₁ η₂) ε / 2, by positivity,
      (by linarith [min_le_left (min η₁ η₂) ε, min_le_left η₁ η₂]),
      (by linarith [min_le_left (min η₁ η₂) ε, min_le_right η₁ η₂]),
      (by linarith [min_le_right (min η₁ η₂) ε])⟩
  refine eventually_of_mem (prod_mem_nhds (Metric.ball_mem_nhds 0 hη) (prod_mem_nhds
    (Metric.ball_mem_nhds 0 hη) (inter_mem (inter_mem hB₁ hφ) hB₂))) fun ⟨s, t, x⟩ hp ↦ ?_
  obtain ⟨hs, ht, hxB, hx₂⟩ := hp
  dsimp only at hs ht hxB hx₂
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hs ht
  have hy := @h₂ (t₀ + t, x) ⟨hA₂' ⟨by linarith [ht.1], by linarith [ht.2]⟩, hx₂⟩
  have hI : ∀ σ ∈ Ioo (t₀ - η) (t₀ + η), σ + t ∈ Ioo (t₀ - ε) (t₀ + ε) ∧ σ + t ∈ A₁ ∧
      σ ∈ Ioo (t₀ - ε) (t₀ + ε) ∧ σ ∈ A₁ := fun σ hσ ↦
    ⟨⟨by linarith [hσ.1, ht.1], by linarith [hσ.2, ht.2]⟩,
      hA₁' ⟨by linarith [hσ.1, ht.1], by linarith [hσ.2, ht.2]⟩,
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, hA₁' ⟨by linarith [hσ.1], by linarith [hσ.2]⟩⟩
  exact IsMIntegralCurveOn.eqOn_of_mem_extChartAt_source (p := x₀) isPreconnected_Ioo
    (t₀ := t₀) ⟨by linarith, by linarith⟩
    ((hxB.2.2.comp_add t).mono fun σ hσ ↦ (hI σ hσ).1) (hy.2.2.mono fun σ hσ ↦ (hI σ hσ).2.2.1)
    (fun σ hσ ↦ (@h₁ (σ + t, x) ⟨(hI σ hσ).2.1, hxB.1⟩).1)
    (fun σ hσ ↦ (@h₁ (σ, φ (t₀ + t) x) ⟨(hI σ hσ).2.2.2, hy.1⟩).1)
    (fun σ hσ ↦ (@h₁ (σ, φ (t₀ + t) x) ⟨(hI σ hσ).2.2.2, hy.1⟩).2) hy.2.1.symm
    ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- **Inverse of a local flow, without `T2Space`.** Under the hypotheses of
`ContMDiffAt.eventually_flow_add`, `φ (t₀ - t) (φ (t₀ + t) x) = x` for `(t, x)` near `(0, x₀)`. -/
lemma ContMDiffAt.eventually_flow_sub_flow {v : (x : M) → TangentSpace I x} {x₀ : M}
    (hv : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) x₀)
    (hx : I.IsInteriorPoint x₀) {φ : ℝ → M → M} {t₀ ε : ℝ} (hε : 0 < ε)
    (hφ : ∀ᶠ x in 𝓝 x₀, φ t₀ x = x ∧ IsMIntegralCurveOn (φ · x) v (Ioo (t₀ - ε) (t₀ + ε)))
    (hc : ContinuousAt (uncurry φ) (t₀, x₀)) :
    ∀ᶠ p : ℝ × M in 𝓝 (0, x₀), φ (t₀ - p.1) (φ (t₀ + p.1) p.2) = p.2 := by
  have hg : Tendsto (fun p : ℝ × M ↦ (-p.1, p.1, p.2)) (𝓝 (0, x₀)) (𝓝 (0, 0, x₀)) := by
    simpa using (continuous_fst.neg.prodMk (continuous_fst.prodMk continuous_snd)).tendsto
      ((0 : ℝ), x₀)
  filter_upwards [hg.eventually (hv.eventually_flow_add hx hε hφ hc),
    (continuous_snd.tendsto ((0 : ℝ), x₀)).eventually hφ] with p h₁ h₂
  rw [neg_add_cancel_right, h₂.1, ← sub_eq_add_neg] at h₁
  exact h₁.symm

/-- **Local flow with its group law.** The flow of `ContMDiffAt.exists_localFlow`, with the germ
group law `φ (t₀ + s + t) x = φ (t₀ + s) (φ (t₀ + t) x)` near `(0, 0, x₀)` and the inverse
`φ (t₀ - t) (φ (t₀ + t) x) = x` near `(0, x₀)`, without `T2Space`: its joint continuity discharges
the continuity hypothesis of `ContMDiffAt.eventually_flow_add`. -/
lemma ContMDiffAt.exists_localFlow_eventually_flow_add [CompleteSpace E]
    {v : (x : M) → TangentSpace I x} {x₀ : M} {s : Set M}
    (hv : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) x₀)
    (hx : I.IsInteriorPoint x₀) (hs : s ∈ 𝓝 x₀) (t₀ : ℝ) :
    ∃ ε > 0, ∃ u ∈ 𝓝 x₀, IsOpen u ∧ ∃ φ : ℝ → M → M, (∀ t, MapsTo (φ t) u (interior s)) ∧
      (∀ x ∈ u, φ t₀ x = x ∧ IsMIntegralCurveOn (φ · x) v (Ioo (t₀ - ε) (t₀ + ε))) ∧
      ContMDiffOn (𝓘(ℝ).prod I) I 1 (uncurry φ) (Ioo (t₀ - ε) (t₀ + ε) ×ˢ u) ∧
      (∀ n : ℕ∞, IsManifold I (n + 1) M →
        ContMDiffOn I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) s →
        ContMDiffOn (𝓘(ℝ).prod I) I n (uncurry φ) (Ioo (t₀ - ε) (t₀ + ε) ×ˢ u)) ∧
      (∀ᶠ p : ℝ × ℝ × M in 𝓝 (0, 0, x₀),
        φ (t₀ + p.1 + p.2.1) p.2.2 = φ (t₀ + p.1) (φ (t₀ + p.2.1) p.2.2)) ∧
      ∀ᶠ p : ℝ × M in 𝓝 (0, x₀), φ (t₀ - p.1) (φ (t₀ + p.1) p.2) = p.2 := by
  obtain ⟨ε, hε, u, hu, huo, φ, hmaps, hφ, h1, hn⟩ := hv.exists_localFlow hx hs t₀
  have hc : ContinuousAt (uncurry φ) (t₀, x₀) := h1.continuousOn.continuousAt
    (prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) hu)
  exact ⟨ε, hε, u, hu, huo, φ, hmaps, hφ, h1, hn,
    hv.eventually_flow_add hx hε (eventually_of_mem hu hφ) hc,
    hv.eventually_flow_sub_flow hx hε (eventually_of_mem hu hφ) hc⟩
