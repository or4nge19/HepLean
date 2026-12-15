/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.ParameterDependence

/-!
# The variational equation of a family of integral curves, corners included

Let `v` be a `C¹` vector field on a Hausdorff Banach manifold with corners, and `γ s` a family of
integral curves of `v` on `[a, b]`, parametrized by `s` in a set `A` of a normed space, whose
points at each time are differentiable within `A` in `s` at `s₀`.

## i. Overview

Read in the chart at the point
`p = γ s₀ t₀`, the derivative within `A` in `s` at `s₀` of the curves near `t₀` solves the
variational equation `Z' = DF(γ s₀) Z` of the chart field `F` there, `DF` its derivative within
the model range (`IsMIntegralCurveOn.exists_hasFDerivWithinAt_extChartAt_variational`).

The field need not be tangent to the boundary and the curves may run along it: the derivative of
the chart field is taken within the model range, which is convex.

**Implementation notes**

Near `t₀` the reference curve stays in the chart at `p`, and so do the nearby curves
(`IsMIntegralCurveOn.exists_forall_mem_source_norm_sub_le`); in the chart they form a family of
solutions of the chart equation in the convex model range, to which
`ODE.exists_hasFDerivWithinAt_apply_of_hasDerivWithinAt` applies.

## ii. Key results

* `IsMIntegralCurveOn.exists_hasFDerivWithinAt_extChartAt_variational`: the derivative of a family
  of integral curves in its parameter solves the variational equation in a chart.

## iii. Table of contents

- A. The variational equation of a family of integral curves, corners included

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.ParameterDependence`
-/

/-!
## A. The variational equation of a family of integral curves, corners included
-/

public section

open Set Filter Function Metric
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {v : (x : M) → TangentSpace I x}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The variational equation in a chart**, corners included. Let `v` be a `C¹` vector field, and
`γ s`, for `s` near `s₀` in a parameter set `A`, integral curves of `v` on `[a, b]` whose points
`γ s τ` are differentiable within `A` in `s` at `s₀`. Read in the chart at `p = γ s₀ t₀`,
`s ↦ γ s τ` has a derivative `Z τ` within `A` at `s₀` for `τ` near `t₀` in `[a, b]`, and `Z · h`
solves the variational equation `Z' = DF (Z)` at `t₀`, where `DF` is the derivative within the
model range of the chart field `F` of `v` at the chart point of `p`. -/
lemma IsMIntegralCurveOn.exists_hasFDerivWithinAt_extChartAt_variational
    {γ : G → ℝ → M} {A : Set G} {s₀ : G} (hs₀ : s₀ ∈ A) {a b : ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hv : CMDiffAt 1 (T% v) (γ s₀ t₀))
    (hγ : ∀ᶠ s in 𝓝[A] s₀, IsMIntegralCurveOn (γ s) v (Icc a b))
    (hd : ∀ τ ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ, G) I (fun s ↦ γ s τ) A s₀) :
    ∃ Z : ℝ → G →L[ℝ] E,
      (∀ᶠ τ in 𝓝[Icc a b] t₀,
        HasFDerivWithinAt (fun s ↦ extChartAt I (γ s₀ t₀) (γ s τ)) (Z τ) A s₀) ∧
      ∀ᶠ τ in 𝓝[Icc a b] t₀, ∀ h : G, HasDerivWithinAt (fun τ ↦ Z τ h)
        (fderivWithin ℝ (VectorField.writtenInExtChartAt I (γ s₀ t₀) v) (range I)
          (extChartAt I (γ s₀ t₀) (γ s₀ τ)) (Z τ h)) (Icc a b) τ := by
  set p := γ s₀ t₀ with hp
  set c := extChartAt I p with hc
  set F := VectorField.writtenInExtChartAt I p v with hF
  have hΓ₀ : IsMIntegralCurveOn (γ s₀) v (Icc a b) := hγ.self_of_nhdsWithin hs₀
  -- the chart field is `C¹` within the model range near the chart point of `p`
  obtain ⟨O, hO, hpO, hFO⟩ := (VectorField.contDiffWithinAt_writtenInExtChartAt (n := 1)
    hv).contDiffOn' le_rfl (by simp)
  have hpt := c.map_source (mem_extChartAt_source p)
  rw [insert_eq_of_mem (extChartAt_target_subset_range p hpt)] at hFO
  rw [extChartAt_target] at hpt
  set U := O ∩ I.symm ⁻¹' (chartAt H p).target with hUdef
  have hU : IsOpen U := hO.inter ((chartAt H p).open_target.preimage I.continuous_symm)
  have hUt : range I ∩ U ⊆ c.target := fun z hz ↦ by
    rw [hc, extChartAt_target]
    exact ⟨hz.2.2, hz.1⟩
  have hFU : ContDiffOn ℝ 1 F (range I ∩ U) := hFO.mono fun z hz ↦ ⟨hz.1, hz.2.1⟩
  -- a time window around `t₀` on which the reference curve stays in the chart
  have hnhds : {σ | γ s₀ σ ∈ c.source ∧ c (γ s₀ σ) ∈ U} ∈ 𝓝[Icc a b] t₀ :=
    inter_mem ((hΓ₀.continuousWithinAt ht₀).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p)))
      (((continuousAt_extChartAt p).comp_continuousWithinAt
        (hΓ₀.continuousWithinAt ht₀)).preimage_mem_nhdsWithin (hU.mem_nhds ⟨hpO, hpt.1⟩))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  have hab' : max a (t₀ - ε / 2) ≤ min b (t₀ + ε / 2) :=
    max_le (le_min (ht₀.1.trans ht₀.2) (by linarith [ht₀.1]))
      (le_min (by linarith [ht₀.2]) (by linarith))
  have hsub : Icc (max a (t₀ - ε / 2)) (min b (t₀ + ε / 2)) ⊆ Icc a b :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hwin : ∀ σ ∈ Icc (max a (t₀ - ε / 2)) (min b (t₀ + ε / 2)),
      γ s₀ σ ∈ c.source ∧ c (γ s₀ σ) ∈ U := fun σ hσ ↦ hball ⟨by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hσ.1, hσ.2, le_max_right a (t₀ - ε / 2),
      min_le_right b (t₀ + ε / 2)], hsub hσ⟩
  have hwinN (τ : ℝ) (hτ : τ ∈ Ioo (t₀ - ε / 2) (t₀ + ε / 2)) :
      Icc (max a (t₀ - ε / 2)) (min b (t₀ + ε / 2)) ∈ 𝓝[Icc a b] τ :=
    mem_nhdsWithin.2 ⟨Ioo (t₀ - ε / 2) (t₀ + ε / 2), isOpen_Ioo, hτ,
      fun σ hσ ↦ ⟨max_le hσ.2.1 hσ.1.1.le, le_min hσ.2.2 hσ.1.2.le⟩⟩
  have ht₀N : Icc a b ∩ Ioo (t₀ - ε / 2) (t₀ + ε / 2) ∈ 𝓝[Icc a b] t₀ :=
    inter_mem_nhdsWithin _ (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  have ha'mem : max a (t₀ - ε / 2) ∈ Icc (max a (t₀ - ε / 2)) (min b (t₀ + ε / 2)) :=
    left_mem_Icc.2 hab'
  -- the nearby curves stay in the chart on the window
  obtain ⟨δ, hδ, C, hC⟩ :=
    (hΓ₀.mono hsub).exists_forall_mem_source_norm_sub_le hU hUt hFU hwin
  have ha'c : ContinuousWithinAt (fun s ↦ γ s (max a (t₀ - ε / 2))) A s₀ :=
    (hd _ (hsub ha'mem)).continuousWithinAt
  have hca' : ContinuousWithinAt (fun s ↦ c (γ s (max a (t₀ - ε / 2)))) A s₀ :=
    ContinuousAt.comp_continuousWithinAt (f := fun s ↦ γ s (max a (t₀ - ε / 2)))
      (continuousAt_extChartAt' (hwin _ ha'mem).1) ha'c
  have hev : ∀ᶠ s in 𝓝[A] s₀,
      IsMIntegralCurveOn (γ s) v (Icc (max a (t₀ - ε / 2)) (min b (t₀ + ε / 2))) ∧
        ∀ σ ∈ Icc (max a (t₀ - ε / 2)) (min b (t₀ + ε / 2)),
          γ s σ ∈ c.source ∧ c (γ s σ) ∈ U := by
    have h1 : ∀ᶠ s in 𝓝[A] s₀, γ s (max a (t₀ - ε / 2)) ∈ c.source :=
      ha'c.preimage_mem_nhdsWithin ((isOpen_extChartAt_source p).mem_nhds (hwin _ ha'mem).1)
    have h2 : ∀ᶠ s in 𝓝[A] s₀,
        ‖c (γ s (max a (t₀ - ε / 2))) - c (γ s₀ (max a (t₀ - ε / 2)))‖ < δ :=
      (hca'.eventually (ball_mem_nhds _ hδ)).mono fun s hs ↦ by rwa [dist_eq_norm] at hs
    filter_upwards [hγ, h1, h2] with s hs hs1 hs2
    exact ⟨hs.mono hsub, fun σ hσ ↦
      ⟨(hC (γ s) (hs.mono hsub) hs1 hs2 σ hσ).1, (hC (γ s) (hs.mono hsub) hs1 hs2 σ hσ).2.1⟩⟩
  obtain ⟨r, hr, hrball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  -- the initial points of the window, in the chart, are differentiable in the parameter
  have hq : DifferentiableWithinAt ℝ (fun s ↦ c (γ s (max a (t₀ - ε / 2)))) A s₀ :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.1 ((mdifferentiableAt_extChartAt
      (by rw [← extChartAt_source (I := I)]; exact (hwin _ ha'mem).1)).comp_mdifferentiableWithinAt
        s₀ (hd _ (hsub ha'mem)))
  have hgood (s : G) (hs : s ∈ A ∩ ball s₀ r) :
      IsMIntegralCurveOn (γ s) v (Icc (max a (t₀ - ε / 2)) (min b (t₀ + ε / 2))) ∧
        ∀ σ ∈ Icc (max a (t₀ - ε / 2)) (min b (t₀ + ε / 2)),
          γ s σ ∈ c.source ∧ c (γ s σ) ∈ U :=
    hrball ⟨hs.2, hs.1⟩
  obtain ⟨Z, hZ, -, hZ'⟩ := ODE.exists_hasFDerivWithinAt_apply_of_hasDerivWithinAt
    (q := fun s ↦ c (γ s (max a (t₀ - ε / 2)))) (s := A ∩ ball s₀ r) (u₀ := s₀)
    (w := fun s τ ↦ c (γ s τ)) ha'mem I.convex_range I.uniqueDiffOn hU hFU
    (fun s hs ↦ ⟨rfl, fun τ hτ ↦ ⟨⟨extChartAt_target_subset_range p
      (c.map_source ((hgood s hs).2 τ hτ).1), ((hgood s hs).2 τ hτ).2⟩,
      (hgood s hs).1.hasDerivWithinAt_extChartAt hτ ((hgood s hs).2 τ hτ).1⟩⟩)
    (hq.hasFDerivWithinAt.mono inter_subset_left) ⟨hs₀, mem_ball_self hr⟩
  have hAr : A ∩ ball s₀ r ∈ 𝓝[A] s₀ := inter_mem_nhdsWithin A (ball_mem_nhds s₀ hr)
  have hmem (τ : ℝ) (hτ : τ ∈ Icc a b ∩ Ioo (t₀ - ε / 2) (t₀ + ε / 2)) :
      τ ∈ Icc (max a (t₀ - ε / 2)) (min b (t₀ + ε / 2)) :=
    ⟨max_le hτ.1.1 hτ.2.1.le, le_min hτ.1.2 hτ.2.2.le⟩
  exact ⟨Z, eventually_of_mem ht₀N fun τ hτ ↦ (hZ τ (hmem τ hτ)).mono_of_mem_nhdsWithin hAr,
    eventually_of_mem ht₀N fun τ hτ h ↦ (hZ' h τ (hmem τ hτ)).mono_of_mem_nhdsWithin
      (hwinN τ hτ.2)⟩
