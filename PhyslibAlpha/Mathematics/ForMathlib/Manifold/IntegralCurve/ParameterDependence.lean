/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.ParameterDependence
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Maximal

/-!
# Dependence of maximal integral curves on their initial point, corners included

Let `v` be a `C^n` vector field (`1 ≤ n ≤ ∞`) on a Hausdorff Banach manifold with corners, and `x`
a family of initial points `C^n` in a parameter `u` of a manifold with corners.

## i. Overview

Wherever the time
`t` lies in the domains of the maximal integral curves through the points `x u`, the point
`maximalIntegralCurve v (x u) t` is `C^n` in `u` (`ContMDiffWithinAt.maximalIntegralCurve`,
`ContMDiffOn.maximalIntegralCurve`).

The field need not be tangent to the boundary, and the flow domain need not be open: the curves
are only asked to exist up to time `t`. This is the case of the geodesic spray of a manifold with
boundary, whose geodesics may run into the boundary.

The proof follows the reference curve through charts. In a chart, an integral curve close to the
reference one at a time stays in the chart and close to it for as long as the reference curve
does (`IsMIntegralCurveOn.exists_forall_mem_source_norm_sub_le`): Grönwall's inequality in a tube,
and at a first exit time the completeness of the model and the Hausdorff property of `M` place the
limit point in the chart. Read in the chart, the curves form a family of solutions in the convex
model range, and `ODE.contDiffWithinAt_apply_of_hasDerivWithinAt` applies
(`IsMIntegralCurveOn.contMDiffWithinAt_apply`). A continuity argument along the time interval
chains the charts.

**Implementation notes**

At a finite order the chart field is `C^n` within the model range near the chart point of the
centre of the chart, with no more regularity of `M` than `C^n`; the order `∞` is the conjunction
of the finite orders.

## ii. Key results

* `IsMIntegralCurveOn.exists_forall_mem_source_norm_sub_le`: integral curves near an integral
  curve stay in its chart, with Lipschitz dependence on the initial point.
* `IsMIntegralCurveOn.contMDiffWithinAt_apply`: a family of integral curves in a chart depends
  `C^n` on the parameter if its initial points do.
* `ContMDiffWithinAt.maximalIntegralCurve`, `ContMDiffOn.maximalIntegralCurve`: **`C^n`
  dependence of maximal integral curves on their initial point**, corners included.

Beats `contMDiffOn_maximalIntegralCurve` and Lang (*Differential and Riemannian Manifolds*, IV §2,
Theorem 2.6), which need a manifold without boundary, by allowing corners and fields not tangent
to the boundary, and by asking existence only up to the time considered.

## iii. Table of contents

- A. Dependence of maximal integral curves on their initial point, corners included

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.ParameterDependence`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Maximal`
-/

/-!
## A. Dependence of maximal integral curves on their initial point, corners included
-/

@[expose] public section

open Set Filter Function Metric
open scoped Manifold Topology ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {v : (x : M) → TangentSpace I x}

/-- **Integral curves near an integral curve stay in its chart**, corners included. Let the chart
field of `v` at `p` be `C¹` within `range I ∩ U`, `U` open with `range I ∩ U` in the chart target,
and let `γ₀` be an integral curve of `v` on `[a, b]` whose chart reading stays in `U`. There are
`δ > 0` and `C` such that every integral curve `γ` on `[a, b]` starting in the chart source with
chart value within `δ` of that of `γ₀` stays in the chart source, with chart reading in `U` and
within `C * ‖extChartAt I p (γ a) - extChartAt I p (γ₀ a)‖` of that of `γ₀`. -/
lemma IsMIntegralCurveOn.exists_forall_mem_source_norm_sub_le {p : M} {U : Set E}
    (hU : IsOpen U) (hUt : range I ∩ U ⊆ (extChartAt I p).target)
    (hF : ContDiffOn ℝ 1 (VectorField.writtenInExtChartAt I p v) (range I ∩ U))
    {γ₀ : ℝ → M} {a b : ℝ} (hγ₀ : IsMIntegralCurveOn γ₀ v (Icc a b))
    (hsrc : ∀ σ ∈ Icc a b, γ₀ σ ∈ (extChartAt I p).source ∧ extChartAt I p (γ₀ σ) ∈ U) :
    ∃ δ > 0, ∃ C : ℝ, ∀ γ : ℝ → M, IsMIntegralCurveOn γ v (Icc a b) →
      γ a ∈ (extChartAt I p).source →
      ‖extChartAt I p (γ a) - extChartAt I p (γ₀ a)‖ < δ →
      ∀ σ ∈ Icc a b, γ σ ∈ (extChartAt I p).source ∧ extChartAt I p (γ σ) ∈ U ∧
        ‖extChartAt I p (γ σ) - extChartAt I p (γ₀ σ)‖ ≤
          C * ‖extChartAt I p (γ a) - extChartAt I p (γ₀ a)‖ := by
  set c := extChartAt I p
  set F := VectorField.writtenInExtChartAt I p v
  -- the chart readings solve the chart equation while in the source
  have hderiv {γ : ℝ → M} (hγ : IsMIntegralCurveOn γ v (Icc a b)) {σ : ℝ} (hσ : σ ∈ Icc a b)
      (hs : γ σ ∈ c.source) : HasDerivWithinAt (fun τ => c (γ τ)) (F (c (γ σ))) (Icc a b) σ :=
    hγ.hasDerivWithinAt_extChartAt hσ hs
  have hright {g : ℝ → E} {σ b' : ℝ} (hb' : b' ≤ b) (hσ : σ ∈ Ico a b')
      (h : HasDerivWithinAt g (F (g σ)) (Icc a b) σ) : HasDerivWithinAt g (F (g σ)) (Ici σ) σ :=
    h.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE (hσ.2.trans_le hb'))
      (Icc_subset_Icc_left hσ.1))
  -- the reference chart reading and its tube
  have hw₀c : ContinuousOn (fun σ => c (γ₀ σ)) (Icc a b) := fun σ hσ =>
    (hderiv hγ₀ hσ (hsrc σ hσ).1).continuousWithinAt
  have hR : IsCompact ((fun σ => c (γ₀ σ)) '' Icc a b) := isCompact_Icc.image_of_continuousOn hw₀c
  have hRU : (fun σ => c (γ₀ σ)) '' Icc a b ⊆ range I ∩ U := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨extChartAt_target_subset_range p (c.map_source (hsrc σ hσ).1), (hsrc σ hσ).2⟩
  obtain ⟨δ₀, hδ₀, L, hL⟩ :=
    hF.exists_forall_norm_sub_le_mul I.convex_range I.uniqueDiffOn hU hR hRU
  obtain ⟨B, hB⟩ := hR.exists_bound_of_continuousOn (hF.continuousOn.mono hRU)
  have hC : 0 < Real.exp (L * (b - a)) := Real.exp_pos _
  refine ⟨δ₀ / Real.exp (L * (b - a)), div_pos hδ₀ hC, Real.exp (L * (b - a)),
    fun γ hγ ha hclose => ?_⟩
  have hδ : ‖c (γ a) - c (γ₀ a)‖ * Real.exp (L * (b - a)) < δ₀ := (lt_div_iff₀ hC).1 hclose
  -- Grönwall along any initial interval in the source
  have hgron : ∀ b' ≤ b, (∀ σ ∈ Icc a b', γ σ ∈ c.source) → ∀ σ ∈ Icc a b',
      ‖c (γ σ) - c (γ₀ σ)‖ ≤ ‖c (γ a) - c (γ₀ a)‖ * Real.exp (L * (σ - a)) := by
    intro b' hb' hin
    have hsub : Icc a b' ⊆ Icc a b := Icc_subset_Icc_right hb'
    refine norm_sub_le_of_trajectories_ODE_of_tube (v := fun _ => F) (S := fun _ => c.target)
      (w₀ := fun σ => c (γ₀ σ)) (w := fun σ => c (γ σ)) (δ := δ₀) (L := L)
      (fun σ hσ y hy hyδ => (hL _ ⟨σ, hsub (Ico_subset_Icc_self hσ), rfl⟩ y
        (extChartAt_target_subset_range p hy) hyδ).2)
      (hw₀c.mono hsub) (fun σ hσ => hright hb' hσ (hderiv hγ₀ (hsub (Ico_subset_Icc_self hσ))
        (hsrc σ (hsub (Ico_subset_Icc_self hσ))).1))
      (fun σ hσ => (hderiv hγ (hsub hσ) (hin σ hσ)).continuousWithinAt.mono hsub)
      (fun σ hσ => hright hb' hσ (hderiv hγ (hsub (Ico_subset_Icc_self hσ))
        (hin σ (Ico_subset_Icc_self hσ))))
      (fun σ hσ => c.map_source (hin σ (Ico_subset_Icc_self hσ))) ?_
    calc ‖c (γ a) - c (γ₀ a)‖ * Real.exp (L * (b' - a)) ≤
          ‖c (γ a) - c (γ₀ a)‖ * Real.exp (L * (b - a)) := by gcongr
      _ < δ₀ := hδ
  have hsmall {σ : ℝ} (hσ : σ ≤ b) :
      ‖c (γ a) - c (γ₀ a)‖ * Real.exp (L * (σ - a)) < δ₀ :=
    lt_of_le_of_lt (by gcongr) hδ
  -- the supremum of the times up to which `γ` stays in the source
  set A := {σ | σ ∈ Icc a b ∧ ∀ σ' ∈ Icc a σ, γ σ' ∈ c.source}
  intro σ hσ
  have hab : a ≤ b := hσ.1.trans hσ.2
  have haA : a ∈ A := ⟨⟨le_rfl, hab⟩, fun σ' hσ' => (le_antisymm hσ'.2 hσ'.1) ▸ ha⟩
  have hbdd : BddAbove A := ⟨b, fun x hx => hx.1.2⟩
  have hBL : 0 ≤ B + L * δ₀ := add_nonneg ((norm_nonneg _).trans (hB _ ⟨a, ⟨le_rfl, hab⟩, rfl⟩))
    (mul_nonneg L.2 hδ₀.le)
  set m := sSup A
  have hm : a ≤ m ∧ m ≤ b := ⟨le_csSup hbdd haA, csSup_le ⟨a, haA⟩ fun x hx => hx.1.2⟩
  have hbelow {σ' : ℝ} (hσ' : σ' ∈ Ico a m) : ∃ σ₁ ∈ A, σ' < σ₁ :=
    let ⟨σ₁, hσ₁A, hσ₁⟩ := exists_lt_of_lt_csSup ⟨a, haA⟩ hσ'.2
    ⟨σ₁, hσ₁A, hσ₁⟩
  have hin {σ' : ℝ} (hσ' : σ' ∈ Ico a m) : γ σ' ∈ c.source :=
    let ⟨σ₁, hσ₁A, hσ₁⟩ := hbelow hσ'
    hσ₁A.2 σ' ⟨hσ'.1, hσ₁.le⟩
  have hclose' {σ' : ℝ} (hσ' : σ' ∈ Ico a m) :
      ‖c (γ σ') - c (γ₀ σ')‖ ≤ ‖c (γ a) - c (γ₀ a)‖ * Real.exp (L * (σ' - a)) :=
    let ⟨σ₁, hσ₁A, hσ₁⟩ := hbelow hσ'
    hgron σ₁ hσ₁A.1.2 hσ₁A.2 σ' ⟨hσ'.1, hσ₁.le⟩
  -- `γ m` is in the source
  have hmsrc : γ m ∈ c.source := by
    rcases hm.1.eq_or_lt with hma | hma
    · rwa [← hma]
    -- the chart reading is Lipschitz below `m`, hence has a limit at `m`
    have hbound {σ' : ℝ} (hσ' : σ' ∈ Ico a m) : ‖F (c (γ σ'))‖ ≤ B + L * δ₀ := by
      have h1 := hclose' hσ'
      have h2 := (hL _ ⟨σ', ⟨hσ'.1, hσ'.2.le.trans hm.2⟩, rfl⟩ (c (γ σ'))
        (extChartAt_target_subset_range p (c.map_source (hin hσ')))
        (h1.trans_lt (hsmall (hσ'.2.le.trans hm.2)))).2
      calc ‖F (c (γ σ'))‖ ≤ ‖F (c (γ₀ σ'))‖ + ‖F (c (γ σ')) - F (c (γ₀ σ'))‖ :=
            norm_le_insert' _ _
        _ ≤ B + L * δ₀ := add_le_add (hB _ ⟨σ', ⟨hσ'.1, hσ'.2.le.trans hm.2⟩, rfl⟩)
            (h2.trans (mul_le_mul_of_nonneg_left (h1.trans (hsmall
              (hσ'.2.le.trans hm.2)).le) L.2))
    have hlip : LipschitzOnWith (B + L * δ₀).toNNReal (fun σ' => c (γ σ')) (Ico a m) := by
      refine LipschitzOnWith.of_dist_le_mul fun σ₁ h₁ σ₂ h₂ => ?_
      wlog h12 : σ₁ ≤ σ₂ generalizing σ₁ σ₂
      · rw [dist_comm, dist_comm σ₁]
        exact this σ₂ h₂ σ₁ h₁ (not_le.1 h12).le
      obtain ⟨σ₃, hσ₃A, hσ₃⟩ := hbelow h₂
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := σ₁) (b := σ₂)
        (f := fun σ' => c (γ σ')) (f' := fun σ' => F (c (γ σ')))
        (fun σ' hσ' => (hderiv hγ ⟨h₁.1.trans hσ'.1, hσ'.2.trans (h₂.2.le.trans hm.2)⟩
          (hσ₃A.2 σ' ⟨h₁.1.trans hσ'.1, hσ'.2.trans hσ₃.le⟩)).mono
          (Icc_subset_Icc (h₁.1) (h₂.2.le.trans hm.2)))
        (fun σ' hσ' => hbound ⟨h₁.1.trans hσ'.1, hσ'.2.trans h₂.2⟩) σ₂ ⟨h12, le_rfl⟩
      rw [dist_comm, dist_eq_norm, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h12),
        Real.coe_toNNReal _ hBL]
      exact hmvt
    have hIco : Ico a m ∈ 𝓝[<] m := mem_of_superset (Ioo_mem_nhdsLT hma) Ioo_subset_Ico_self
    obtain ⟨ℓ, hℓ'⟩ := CompleteSpace.complete ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le
      hlip.uniformContinuousOn (le_principal_iff.2 hIco))
    have hℓ : Tendsto (fun σ' => c (γ σ')) (𝓝[<] m) (𝓝 ℓ) := hℓ'
    -- the limit is in the chart target
    have hw₀m : Tendsto (fun σ' => c (γ₀ σ')) (𝓝[<] m) (𝓝 (c (γ₀ m))) :=
      (hw₀c m ⟨hm.1, hm.2⟩).tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset hIco
        fun σ' hσ' => ⟨hσ'.1, hσ'.2.le.trans hm.2⟩))
    have hℓm : ‖ℓ - c (γ₀ m)‖ < δ₀ := by
      refine lt_of_le_of_lt (le_of_tendsto (hℓ.sub hw₀m).norm ?_) (hsmall hm.2)
      filter_upwards [hIco] with σ' hσ'
      exact (hclose' hσ').trans (by gcongr; exact hσ'.2.le)
    have hℓI : ℓ ∈ range I := I.isClosed_range.mem_of_tendsto hℓ
      (eventually_of_mem hIco fun σ' hσ' =>
        extChartAt_target_subset_range p (c.map_source (hin hσ')))
    have hℓt : ℓ ∈ c.target :=
      hUt ⟨hℓI, (hL _ ⟨m, ⟨hm.1, hm.2⟩, rfl⟩ ℓ hℓI hℓm).1⟩
    -- and `γ m` is its chart preimage
    have h1 : Tendsto γ (𝓝[<] m) (𝓝 (c.symm ℓ)) := by
      refine ((continuousOn_extChartAt_symm p ℓ hℓt).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hℓ, eventually_of_mem hIco fun σ' hσ' => c.map_source (hin hσ')⟩)).congr' ?_
      filter_upwards [hIco] with σ' hσ'
      exact c.left_inv (hin hσ')
    have h2 : Tendsto γ (𝓝[<] m) (𝓝 (γ m)) :=
      (hγ.continuousWithinAt ⟨hm.1, hm.2⟩).tendsto.mono_left (nhdsWithin_le_of_mem
        (mem_of_superset hIco fun σ' hσ' => ⟨hσ'.1, hσ'.2.le.trans hm.2⟩))
    rw [tendsto_nhds_unique h2 h1]
    exact c.map_target hℓt
  have hmA : m ∈ A := ⟨hm, fun σ' hσ' => (hσ'.2.eq_or_lt).elim (fun h => h ▸ hmsrc)
    fun h => hin ⟨hσ'.1, h⟩⟩
  -- `m = b`: otherwise `γ` stays in the source a little beyond `m`
  have hmb : m = b := by
    by_contra hne
    have hmb := lt_of_le_of_ne hm.2 hne
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hγ.continuousWithinAt
      ⟨hm.1, hm.2⟩).preimage_mem_nhdsWithin ((isOpen_extChartAt_source p).mem_nhds hmsrc))
    have hm' : min (m + ε / 2) b ∈ A := by
      refine ⟨⟨hm.1.trans (le_min (by linarith) hm.2), min_le_right _ _⟩, fun σ' hσ' => ?_⟩
      rcases le_or_gt σ' m with h | h
      · exact hmA.2 σ' ⟨hσ'.1, h⟩
      · refine hball ⟨?_, hσ'.1, hσ'.2.trans (min_le_right _ _)⟩
        rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 h)]
        linarith [hσ'.2.trans (min_le_left _ _)]
    have := le_csSup hbdd hm'
    rcases min_choice (m + ε / 2) b with h | h <;> rw [h] at this <;> linarith
  have hsrc' : ∀ σ' ∈ Icc a b, γ σ' ∈ c.source := hmb ▸ hmA.2
  have hfin := hgron b le_rfl hsrc' σ hσ
  refine ⟨hsrc' σ hσ, (hL _ ⟨σ, hσ, rfl⟩ _ (extChartAt_target_subset_range p
    (c.map_source (hsrc' σ hσ))) (hfin.trans_lt (hsmall hσ.2))).1, hfin.trans ?_⟩
  rw [mul_comm]
  gcongr
  exact hσ.2

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {s : Set N} {u₀ : N}

/-- **A family of integral curves in a chart depends `C^n` on the parameter if its initial
points do**, `1 ≤ n ≤ ∞`, corners included. Let the chart field of `v` at `p` be `C^n` within
`range I ∩ U`, `U` open with `range I ∩ U` in the chart target, and let `γ u`, for `u ∈ s` near
`u₀`, be integral curves of `v` on `[a, b]`, the chart reading of `γ u₀` staying in `U`. If
`u ↦ γ u a` is `C^n` within `s` at `u₀`, so is `u ↦ γ u σ` for every `σ ∈ [a, b]`. The parameters
`u` range over a manifold with corners `N`. -/
lemma IsMIntegralCurveOn.contMDiffWithinAt_apply {n : ℕ∞} [IsManifold I n M] [IsManifold J n N]
    (hn : 1 ≤ n) {p : M} {U : Set E} (hU : IsOpen U) (hUt : range I ∩ U ⊆ (extChartAt I p).target)
    (hF : ContDiffOn ℝ n (VectorField.writtenInExtChartAt I p v) (range I ∩ U))
    {γ : N → ℝ → M} {a b : ℝ} (hγ : ∀ᶠ u in 𝓝[s] u₀, IsMIntegralCurveOn (γ u) v (Icc a b))
    (hu₀ : u₀ ∈ s)
    (hsrc : ∀ σ ∈ Icc a b, γ u₀ σ ∈ (extChartAt I p).source ∧ extChartAt I p (γ u₀ σ) ∈ U)
    (ha : ContMDiffWithinAt J I n (fun u => γ u a) s u₀) {σ : ℝ} (hσ : σ ∈ Icc a b) :
    ContMDiffWithinAt J I n (fun u => γ u σ) s u₀ := by
  set c := extChartAt I p
  set φ := extChartAt J u₀
  have hab : a ≤ b := hσ.1.trans hσ.2
  have hn' : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  obtain ⟨δ, hδ, C, hC⟩ := (hγ.self_of_nhdsWithin hu₀).exists_forall_mem_source_norm_sub_le hU
    hUt (hF.of_le hn') hsrc
  -- the initial points, read in the charts
  have hasrc : γ u₀ a ∈ (chartAt H p).source := by
    rw [← extChartAt_source I]
    exact (hsrc a ⟨le_rfl, hab⟩).1
  have hq := (contMDiffWithinAt_iff_of_mem_source (mem_chart_source H' u₀) hasrc).1 ha
  have hqc : ContinuousWithinAt (fun u => c (γ u a)) s u₀ :=
    (continuousAt_extChartAt' (hsrc a ⟨le_rfl, hab⟩).1).comp_continuousWithinAt
      (f := fun u => γ u a) hq.1
  have hq₀ : Tendsto (fun u => ‖c (γ u a) - c (γ u₀ a)‖) (𝓝[s] u₀) (𝓝 0) := by
    have := (hqc.tendsto.sub_const (c (γ u₀ a))).norm
    rwa [sub_self, norm_zero] at this
  have hgood : ∀ᶠ u in 𝓝[s] u₀, IsMIntegralCurveOn (γ u) v (Icc a b) ∧
      ∀ τ ∈ Icc a b, γ u τ ∈ c.source ∧ c (γ u τ) ∈ U ∧
        ‖c (γ u τ) - c (γ u₀ τ)‖ ≤ C * ‖c (γ u a) - c (γ u₀ a)‖ := by
    have hev1 : ∀ᶠ u in 𝓝[s] u₀, γ u a ∈ c.source :=
      hq.1.preimage_mem_nhdsWithin ((isOpen_extChartAt_source p).mem_nhds
        (hsrc a ⟨le_rfl, hab⟩).1)
    filter_upwards [hγ, hev1, hq₀.eventually (gt_mem_nhds hδ)] with u hu h1 h2
    exact ⟨hu, hC (γ u) hu h1 h2⟩
  -- the chart readings, in the chart of the parameters, form a family of solutions
  have hφ : Tendsto φ.symm (𝓝[φ.symm ⁻¹' s ∩ range J] (φ u₀)) (𝓝[s] u₀) :=
    (map_extChartAt_symm_nhdsWithin u₀).le
  have hw := ODE.contDiffWithinAt_apply_of_hasDerivWithinAt (s := φ.symm ⁻¹' s ∩ range J)
    (u₀ := φ u₀) (w := fun y τ => c (γ (φ.symm y) τ)) (q := fun y => c (γ (φ.symm y) a)) hn
    (left_mem_Icc.2 hab) I.convex_range I.uniqueDiffOn hU hF
    ⟨by rw [mem_preimage, φ.left_inv (mem_extChartAt_source u₀)]; exact hu₀,
      extChartAt_target_subset_range u₀ (mem_extChartAt_target u₀)⟩
    ((hφ.eventually hgood).mono fun y hy => ⟨rfl, fun τ hτ => ⟨⟨extChartAt_target_subset_range p
      (c.map_source (hy.2 τ hτ).1), (hy.2 τ hτ).2.1⟩,
      hy.1.hasDerivWithinAt_extChartAt hτ (hy.2 τ hτ).1⟩⟩) hq.2 hσ
  have hσsrc : γ u₀ σ ∈ (chartAt H p).source := by
    rw [← extChartAt_source I]
    exact (hsrc σ hσ).1
  refine (contMDiffWithinAt_iff_of_mem_source (mem_chart_source H' u₀) hσsrc).2 ⟨?_, hw⟩
  -- continuity, through the inverse chart and the Lipschitz estimate
  have hσc : Tendsto (fun u => c (γ u σ)) (𝓝[s] u₀) (𝓝 (c (γ u₀ σ))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ (by simpa using hq₀.const_mul C))
    filter_upwards [hgood] with u hu
    exact (hu.2 σ hσ).2.2
  have hlim := (continuousOn_extChartAt_symm p _ (c.map_source (hsrc σ hσ).1)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hσc, hgood.mono fun u hu => c.map_source (hu.2 σ hσ).1⟩)
  rw [c.left_inv (hsrc σ hσ).1] at hlim
  refine hlim.congr' ?_
  filter_upwards [hgood] with u hu
  exact c.left_inv (hu.2 σ hσ).1

/-- **`C^n` dependence of maximal integral curves on their initial point**, `1 ≤ n ≤ ∞`, corners
included. Let `v` be a `C^n` vector field on a Hausdorff Banach manifold with corners, `x` a family
of points parametrized by a manifold with corners, `C^n` within `s` at `u₀ ∈ s`, and `t` a time in
the domains of the maximal integral curves through the points `x u`, `u ∈ s` near `u₀`. Then
`u ↦ maximalIntegralCurve v (x u) t` is `C^n` within `s` at `u₀`. The field need not be tangent to
the boundary. -/
lemma ContMDiffWithinAt.maximalIntegralCurve {n : ℕ∞} [IsManifold I n M] [IsManifold J n N]
    (hn : 1 ≤ n) (hv : CMDiff n (T% v)) {x : N → M} (hx : ContMDiffWithinAt J I n x s u₀)
    (hu₀ : u₀ ∈ s) {t : ℝ} (ht : ∀ᶠ u in 𝓝[s] u₀, t ∈ maximalIntegralCurveDomain v (x u)) :
    ContMDiffWithinAt J I n (fun u => maximalIntegralCurve v (x u) t) s u₀ := by
  have hv1 : CMDiff 1 (T% v) := hv.of_le (by exact_mod_cast hn)
  -- finite orders `m ≥ 1` suffice
  suffices H : ∀ m : ℕ, 1 ≤ m → (m : ℕ∞) ≤ n →
      ContMDiffWithinAt J I m (fun u => _root_.maximalIntegralCurve v (x u) t) s u₀ by
    refine contMDiffWithinAt_iff_nat.2 fun m hm => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact (H 1 le_rfl (by exact_mod_cast hn)).of_le (by norm_num)
    · exact H m hm0 hm
  intro m hm1 hmn
  have hmn' : ((m : ℕ∞) : WithTop ℕ∞) ≤ n := by exact_mod_cast hmn
  have : IsManifold I ((m : ℕ∞) : WithTop ℕ∞) M := IsManifold.of_le hmn'
  have : IsManifold J ((m : ℕ∞) : WithTop ℕ∞) N := IsManifold.of_le hmn'
  have hx' : ContMDiffWithinAt J I ((m : ℕ∞) : WithTop ℕ∞) x s u₀ := hx.of_le hmn'
  -- nonnegative times, for any field
  have key : ∀ w : (y : M) → TangentSpace I y, CMDiff ((m : ℕ∞) : WithTop ℕ∞) (T% w) →
      ∀ τ, 0 ≤ τ → (∀ᶠ u in 𝓝[s] u₀, τ ∈ maximalIntegralCurveDomain w (x u)) →
      ContMDiffWithinAt J I ((m : ℕ∞) : WithTop ℕ∞)
        (fun u => _root_.maximalIntegralCurve w (x u) τ) s u₀ := by
    intro w hw τ hτ hdom
    have hw1 : CMDiff 1 (T% w) := hw.of_le (by exact_mod_cast hm1)
    have hcurve : ∀ᶠ u in 𝓝[s] u₀,
        IsMIntegralCurveOn (_root_.maximalIntegralCurve w (x u)) w (Icc 0 τ) := by
      filter_upwards [hdom] with u hu
      exact (isMIntegralCurveOn_maximalIntegralCurve hw1 (x u)).mono
        ((ordConnected_maximalIntegralCurveDomain w (x u)).out
          (zero_mem_maximalIntegralCurveDomain w (x u)) hu)
    have hΓ₀ := hcurve.self_of_nhdsWithin hu₀
    set P : ℝ → Prop := fun σ => ContMDiffWithinAt J I ((m : ℕ∞) : WithTop ℕ∞)
      (fun u => _root_.maximalIntegralCurve w (x u) σ) s u₀
    have hP0 : P 0 := by simpa [P] using hx'
    -- one chart step around every time of `[0, τ]`
    have hstep : ∀ σ ∈ Icc 0 τ, ∃ η > 0, ∀ τ₁ ∈ Icc 0 τ, σ - η < τ₁ → τ₁ ≤ σ → P τ₁ →
        ∀ σ' ∈ Icc τ₁ (min (σ + η) τ), P σ' := by
      intro σ hσ
      set p := _root_.maximalIntegralCurve w (x u₀) σ
      obtain ⟨O, hO, hpO, hFO⟩ := (VectorField.contDiffWithinAt_writtenInExtChartAt
        (n := ((m : ℕ∞) : WithTop ℕ∞)) (hw p)).contDiffOn' le_rfl
        fun h => absurd h (by exact_mod_cast ENat.natCast_ne_top m)
      have hpt := (extChartAt I p).map_source (mem_extChartAt_source p)
      rw [insert_eq_of_mem (extChartAt_target_subset_range p hpt)] at hFO
      rw [extChartAt_target] at hpt
      set U := O ∩ I.symm ⁻¹' (chartAt H p).target
      have hU : IsOpen U := hO.inter ((chartAt H p).open_target.preimage I.continuous_symm)
      have hUt : range I ∩ U ⊆ (extChartAt I p).target := fun z hz => by
        rw [extChartAt_target]
        exact ⟨hz.2.2, hz.1⟩
      have hnhds : {σ' | _root_.maximalIntegralCurve w (x u₀) σ' ∈ (extChartAt I p).source ∧
          extChartAt I p (_root_.maximalIntegralCurve w (x u₀) σ') ∈ U} ∈ 𝓝[Icc 0 τ] σ :=
        inter_mem ((hΓ₀.continuousWithinAt hσ).preimage_mem_nhdsWithin
          ((isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source (I := I) p)))
          (((continuousAt_extChartAt (I := I) p).comp_continuousWithinAt
            (f := _root_.maximalIntegralCurve w (x u₀))
            (hΓ₀.continuousWithinAt hσ)).preimage_mem_nhdsWithin (hU.mem_nhds ⟨hpO, hpt.1⟩))
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
      refine ⟨ε / 2, half_pos hε, fun τ₁ hτ₁ h1 h2 hP σ' hσ' => ?_⟩
      have hJ : Icc τ₁ (min (σ + ε / 2) τ) ⊆ Icc 0 τ := Icc_subset_Icc hτ₁.1 (min_le_right _ _)
      refine IsMIntegralCurveOn.contMDiffWithinAt_apply (n := (m : ℕ∞))
        (by exact_mod_cast hm1) hU hUt (hFO.mono fun z hz => ⟨hz.1, hz.2.1⟩)
        (hcurve.mono fun u hu => hu.mono hJ) hu₀ (fun σ'' hσ'' => hball ⟨?_, hJ hσ''⟩) hP hσ'
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hσ''.1, hσ''.2, min_le_left (σ + ε / 2) τ]
    -- continuity along `[0, τ]`
    set T := {σ | σ ∈ Icc 0 τ ∧ ∀ σ' ∈ Icc 0 σ, P σ'}
    have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, hτ⟩, fun σ' hσ' => (le_antisymm hσ'.2 hσ'.1) ▸ hP0⟩
    have hbdd : BddAbove T := ⟨τ, fun σ hσ => hσ.1.2⟩
    have hm₀ : 0 ≤ sSup T ∧ sSup T ≤ τ := ⟨le_csSup hbdd h0T, csSup_le ⟨0, h0T⟩ fun σ hσ => hσ.1.2⟩
    obtain ⟨η, hη, hη'⟩ := hstep _ hm₀
    obtain ⟨τ₁, hτ₁T, hτ₁⟩ := exists_lt_of_lt_csSup ⟨0, h0T⟩ (sub_lt_self (sSup T) hη)
    have hτ₁m : τ₁ ≤ sSup T := le_csSup hbdd hτ₁T
    have hT' : min (sSup T + η) τ ∈ T := by
      refine ⟨⟨le_min (by linarith [hm₀.1]) hτ, min_le_right _ _⟩, fun σ' hσ' => ?_⟩
      rcases le_total σ' τ₁ with h | h
      · exact hτ₁T.2 σ' ⟨hσ'.1, h⟩
      · exact hη' τ₁ hτ₁T.1 hτ₁ hτ₁m (hτ₁T.2 τ₁ ⟨hτ₁T.1.1, le_rfl⟩) σ' ⟨h, hσ'.2⟩
    have hle := le_csSup hbdd hT'
    have hmin : min (sSup T + η) τ = τ := by
      rcases min_choice (sSup T + η) τ with h | h
      · rw [h] at hle
        linarith
      · exact h
    exact hT'.2 τ ⟨hτ, hmin.ge⟩
  -- negative times reverse the field
  rw [← WithTop.coe_natCast m]
  rcases le_total 0 t with ht0 | ht0
  · exact key v (hv.of_le hmn') t ht0 ht
  · have h := key (-v) (hv.of_le hmn').neg_section (-t) (neg_nonneg.2 ht0)
      (ht.mono fun u hu => by rwa [maximalIntegralCurveDomain_neg, Set.neg_mem_neg])
    simpa only [maximalIntegralCurve_neg hv1, neg_neg] using h

/-- **`C^n` dependence of maximal integral curves on their initial point**, `1 ≤ n ≤ ∞`, corners
included: the form of `ContMDiffWithinAt.maximalIntegralCurve` on a set of parameters. -/
lemma ContMDiffOn.maximalIntegralCurve {n : ℕ∞} [IsManifold I n M] [IsManifold J n N]
    (hn : 1 ≤ n) (hv : CMDiff n (T% v)) {x : N → M} (hx : ContMDiffOn J I n x s) {t : ℝ}
    (ht : ∀ u ∈ s, t ∈ maximalIntegralCurveDomain v (x u)) :
    ContMDiffOn J I n (fun u => maximalIntegralCurve v (x u) t) s := fun u hu =>
  (hx u hu).maximalIntegralCurve hn hv hu (eventually_nhdsWithin_of_forall ht)
