/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.Extension

/-!
# Integral curves from strictly inward vectors

A tangent vector `w` at `x` *points strictly inward* (`ModelWithCorners.IsStrictlyInward`) when,
read in the chart at `x`, it lies in the interior of the positive tangent cone of the model range
at the image of `x`.

## i. Overview

At an interior point every vector does. When the model range is a polyhedral
cone `{y | ∀ j ∈ s, 0 ≤ ℓ j y}`, as for the half-space and the quadrant, `w` points strictly
inward exactly when `0 < ℓ j w` for every nonzero constraint `ℓ j` active at `x`.

A `C¹` vector field pointing strictly inward at `x₀` has an integral curve through `x₀` on a
half-open interval `[t₀, t₀ + ε)`. Read in the chart at `x₀`, the field extends to a field `C¹` at
the image of `x₀` across the polyhedral model range
(`contDiffWithinAt_polyhedralCone_iff_exists_contDiffAt`); the extended field has an integral
curve, which enters the range at once because its velocity points strictly inward, and there it
solves the original equation.

* `ModelWithCorners.IsStrictlyInward`: a strictly inward-pointing tangent vector.

**Implementation notes**

The positive tangent cone `posTangentConeAt` is the right cone: the symmetric `tangentConeAt` of
`[0, ∞)` at `0` is all of `ℝ`. Beats Mathlib's `exists_isMIntegralCurveAt_of_contMDiffAt`, which
needs an interior point, at the boundary and the corners of every polyhedral model. General
model ranges wait for Whitney's extension theorem within closed convex sets.

## ii. Key results

* `ModelWithCorners.IsInteriorPoint.isStrictlyInward`: at interior points every vector.
* `ModelWithCorners.isStrictlyInward_iff_of_range_eq`: for a polyhedral model range.
* `exists_isMIntegralCurveOn_Ico_of_isStrictlyInward`: integral curves on `[t₀, t₀ + ε)` from
  strictly inward vectors.

## iii. Table of contents

- A. Integral curves from strictly inward vectors

## iv. References

* `Mathlib.Analysis.Calculus.Deriv.Slope`
* `Mathlib.Analysis.Calculus.LocalExtr.Basic`
* `Mathlib.Analysis.ODE.ExistUnique`
-/

/-!
## A. Integral curves from strictly inward vectors
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace ModelWithCorners

variable (I) in
/-- A tangent vector at `x` *points strictly inward* when, read in the chart at `x`, it lies in
the interior of the positive tangent cone of the model range at the image of `x`. -/
def IsStrictlyInward (x : M) (w : TangentSpace I x) : Prop :=
  (w : E) ∈ interior (posTangentConeAt (range I) (extChartAt I x x))

lemma isStrictlyInward_iff {x : M} {w : TangentSpace I x} :
    I.IsStrictlyInward x w ↔ (w : E) ∈ interior (posTangentConeAt (range I) (extChartAt I x x)) :=
  Iff.rfl

/-- At an interior point every vector points strictly inward. -/
lemma IsInteriorPoint.isStrictlyInward {x : M} (hx : I.IsInteriorPoint x)
    (w : TangentSpace I x) : I.IsStrictlyInward x w := by
  have h : posTangentConeAt (range I) (extChartAt I x x) = univ :=
    tangentConeAt_of_mem_nhds (range_mem_nhds_isInteriorPoint hx)
  rw [isStrictlyInward_iff, h, interior_univ]
  exact mem_univ _

/-- On a manifold without boundary every vector points strictly inward. -/
lemma isStrictlyInward_of_boundaryless [BoundarylessManifold I M] (x : M)
    (w : TangentSpace I x) : I.IsStrictlyInward x w :=
  BoundarylessManifold.isInteriorPoint.isStrictlyInward w

variable {ι : Type*} {s : Finset ι} {ℓ : ι → E →L[ℝ] ℝ}

/-- On a polyhedral model range, a strictly inward vector increases every nonzero constraint
active at its foot point. -/
lemma IsStrictlyInward.pos (hI : range I = {y | ∀ j ∈ s, 0 ≤ ℓ j y}) {x : M}
    {w : TangentSpace I x} (hw : I.IsStrictlyInward x w) {j : ι} (hj : j ∈ s)
    (hx : ℓ j (extChartAt I x x) = 0) (hℓ : ℓ j ≠ 0) : 0 < ℓ j w := by
  have hmin : IsLocalMinOn (ℓ j) (range I) (extChartAt I x x) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by
      rw [hI] at hy
      rw [hx]
      exact hy j hj
  have hsub : posTangentConeAt (range I) (extChartAt I x x) ⊆ ℓ j ⁻¹' Ici 0 := fun u hu ↦
    hmin.hasFDerivWithinAt_nonneg (ℓ j).hasFDerivAt.hasFDerivWithinAt hu
  have h := interior_mono hsub (isStrictlyInward_iff.mp hw)
  rwa [← ((ℓ j).isOpenMap_of_ne_zero hℓ).preimage_interior_eq_interior_preimage
    (ℓ j).continuous, interior_Ici] at h

/-- **Strictly inward vectors on a polyhedral model range**: `w` points strictly inward at `x`
exactly when it increases every nonzero constraint active at `x`. -/
lemma isStrictlyInward_iff_of_range_eq (hI : range I = {y | ∀ j ∈ s, 0 ≤ ℓ j y}) {x : M}
    {w : TangentSpace I x} :
    I.IsStrictlyInward x w ↔ ∀ j ∈ s, ℓ j (extChartAt I x x) = 0 → ℓ j ≠ 0 → 0 < ℓ j w := by
  refine ⟨fun hw j hj hx hℓ ↦ hw.pos hI hj hx hℓ, fun h ↦ ?_⟩
  have hy₀ : ∀ j ∈ s, 0 ≤ ℓ j (extChartAt I x x) := by
    have h₀ := extChartAt_target_subset_range (I := I) x (mem_extChartAt_target x)
    rw [hI] at h₀
    exact h₀
  let U : Set E := ⋂ j ∈ s, {u | ℓ j (extChartAt I x x) = 0 → ℓ j ≠ 0 → 0 < ℓ j u}
  have hU : IsOpen U := isOpen_biInter_finset fun j _ ↦ by
    by_cases hj : ℓ j (extChartAt I x x) = 0 ∧ ℓ j ≠ 0
    · have he : {u | ℓ j (extChartAt I x x) = 0 → ℓ j ≠ 0 → 0 < ℓ j u} = {u | 0 < ℓ j u} :=
        Set.ext fun u ↦ ⟨fun hu ↦ hu hj.1 hj.2, fun hu _ _ ↦ hu⟩
      rw [he]
      exact isOpen_lt continuous_const (ℓ j).continuous
    · have he : {u | ℓ j (extChartAt I x x) = 0 → ℓ j ≠ 0 → 0 < ℓ j u} = univ :=
        eq_univ_of_forall fun u h₁ h₂ ↦ (hj ⟨h₁, h₂⟩).elim
      rw [he]
      exact isOpen_univ
  have hsub : U ⊆ posTangentConeAt (range I) (extChartAt I x x) := fun u hu ↦ by
    refine mem_posTangentConeAt_of_frequently_mem (Filter.Eventually.frequently ?_)
    rw [hI]
    simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
    refine (eventually_all_finset s).2 fun j hj ↦ ?_
    rcases (hy₀ j hj).lt_or_eq with hpos | hzero
    · have hc : Tendsto (fun t : ℝ ↦ ℓ j (extChartAt I x x) + t * ℓ j u) (𝓝[>] 0)
          (𝓝 (ℓ j (extChartAt I x x))) := by
        have hcont : Continuous fun t : ℝ ↦ ℓ j (extChartAt I x x) + t * ℓ j u := by fun_prop
        have h₁ := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa only [zero_mul, add_zero] using h₁
      exact (hc.eventually (lt_mem_nhds hpos)).mono fun t ht ↦ ht.le
    · by_cases hℓ : ℓ j = 0
      · exact Eventually.of_forall fun t ↦ by simp [hℓ]
      · have hu' := mem_iInter₂.mp hu j hj hzero.symm hℓ
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [← hzero, zero_add]
        exact (mul_pos ht hu').le
  exact isStrictlyInward_iff.mpr (interior_maximal hsub hU (mem_iInter₂.mpr h))

end ModelWithCorners

/-- A real function vanishing at `t₀` with positive derivative there is positive just after
`t₀`. -/
lemma HasDerivAt.eventually_pos_of_eq_zero {f : ℝ → ℝ} {c t₀ : ℝ} (hf : HasDerivAt f c t₀)
    (h₀ : f t₀ = 0) (hc : 0 < c) : ∀ᶠ t in 𝓝[>] t₀, 0 < f t := by
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsGT_le_nhdsNE t₀)
  filter_upwards [hsl.eventually (lt_mem_nhds hc), self_mem_nhdsWithin] with t ht ht'
  rw [slope_def_field, h₀, sub_zero] at ht
  exact (div_pos_iff_of_pos_right (sub_pos.mpr ht')).mp ht

section IntegralCurve

variable [IsManifold I 1 M] [CompleteSpace E] {v : (x : M) → TangentSpace I x} {x₀ : M}

/-- **Integral curves from strictly inward vectors**: on a manifold whose model range is a
polyhedral cone, a vector field `C¹` at `x₀` and pointing strictly inward there has an integral
curve through `x₀` on `[t₀, t₀ + ε)`, boundary and corners included. Beats Mathlib's
`exists_isMIntegralCurveAt_of_contMDiffAt` (interior points) at the boundary. -/
lemma exists_isMIntegralCurveOn_Ico_of_isStrictlyInward {ι : Type*} {s : Finset ι}
    {ℓ : ι → E →L[ℝ] ℝ} (hI : range I = {y | ∀ j ∈ s, 0 ≤ ℓ j y})
    (hv : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) x₀)
    (hin : I.IsStrictlyInward x₀ (v x₀)) (t₀ : ℝ) :
    ∃ γ : ℝ → M, γ t₀ = x₀ ∧ ∃ ε > 0, IsMIntegralCurveOn γ v (Ico t₀ (t₀ + ε)) := by
  set C : Set E := {y | ∀ j ∈ s, 0 ≤ ℓ j y}
  have hy₀ : extChartAt I x₀ x₀ ∈ C := hI ▸ extChartAt_target_subset_range (I := I) x₀
    (mem_extChartAt_target x₀)
  rw [contMDiffAt_iff] at hv
  have hv₁ : ContDiffWithinAt ℝ ((1 : ℕ∞) : ℕ∞ω) (fun y ↦ ((extChartAt I.tangent ⟨x₀, v x₀⟩ ∘
      (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) ∘ (extChartAt I x₀).symm) y).2) C
      (extChartAt I x₀ x₀) := by
    rw [WithTop.coe_one, ← hI]
    exact hv.2.snd
  obtain ⟨g, hfg, hg⟩ := contDiffWithinAt_polyhedralCone_iff_exists_contDiffAt.mp hv₁
  rw [insert_eq_of_mem hy₀] at hfg
  -- the field read in the chart at `x₀`
  have hF : ∀ᶠ y in 𝓝[C] extChartAt I x₀ x₀, tangentCoordChange I ((extChartAt I x₀).symm y) x₀
      ((extChartAt I x₀).symm y) (v ((extChartAt I x₀).symm y)) = g y ∧
      y ∈ (extChartAt I x₀).target :=
    hfg.and (hI ▸ extChartAt_target_mem_nhdsWithin x₀)
  have hg₁ : ContDiffAt ℝ 1 g (extChartAt I x₀ x₀) := by simpa using hg
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    hg₁.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have ht₀ : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨sub_lt_self t₀ hε, lt_add_of_pos_right t₀ hε⟩
  have hgy₀ : g (extChartAt I x₀ x₀) = v x₀ := by
    rw [← (hF.self_of_nhdsWithin hy₀).1, extChartAt_to_inv]
    exact tangentCoordChange_self (mem_extChartAt_source x₀)
  have hd₀ : HasDerivAt α (v x₀) t₀ := by
    have h := hα t₀ ht₀
    rwa [hα0, hgy₀] at h
  -- the curve enters `C` at once
  have hin' : ∀ j ∈ s, ∀ᶠ t in 𝓝[>] t₀, 0 ≤ ℓ j (α t) := fun j hj ↦ by
    have hdj : HasDerivAt (fun t ↦ ℓ j (α t)) (ℓ j (v x₀)) t₀ :=
      (ℓ j).hasFDerivAt.comp_hasDerivAt t₀ hd₀
    rcases (hy₀ j hj).lt_or_eq with hpos | hzero
    · have hc : Tendsto (fun t ↦ ℓ j (α t)) (𝓝 t₀) (𝓝 (ℓ j (extChartAt I x₀ x₀))) := by
        rw [← hα0]
        exact hdj.continuousAt.tendsto
      exact eventually_nhdsWithin_of_eventually_nhds
        ((hc.eventually (lt_mem_nhds hpos)).mono fun t ht ↦ ht.le)
    · by_cases hℓ : ℓ j = 0
      · exact Eventually.of_forall fun t ↦ by simp [hℓ]
      · refine (hdj.eventually_pos_of_eq_zero (by simp only [hα0, ← hzero]) ?_).mono
          fun t ht ↦ ht.le
        exact hin.pos hI hj hzero.symm hℓ
  have hC : ∀ᶠ t in 𝓝[>] t₀, α t ∈ C := (eventually_all_finset s).2 hin'
  have hnear : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (t₀ - ε) (t₀ + ε) ∧ (α t ∈ C →
      tangentCoordChange I ((extChartAt I x₀).symm (α t)) x₀ ((extChartAt I x₀).symm (α t))
        (v ((extChartAt I x₀).symm (α t))) = g (α t) ∧ α t ∈ (extChartAt I x₀).target) := by
    have hcont : Tendsto α (𝓝 t₀) (𝓝 (extChartAt I x₀ x₀)) := by
      rw [← hα0]
      exact hd₀.continuousAt.tendsto
    exact Filter.Eventually.and (Ioo_mem_nhds ht₀.1 ht₀.2)
      (hcont.eventually (eventually_nhdsWithin_iff.mp hF))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((eventually_nhdsWithin_of_eventually_nhds hnear).and hC)
  -- every parameter of `[t₀, u)` is good
  have hgood : ∀ t ∈ Ico t₀ u, t ∈ Ioo (t₀ - ε) (t₀ + ε) ∧ α t ∈ C ∧
      tangentCoordChange I ((extChartAt I x₀).symm (α t)) x₀ ((extChartAt I x₀).symm (α t))
        (v ((extChartAt I x₀).symm (α t))) = g (α t) ∧ α t ∈ (extChartAt I x₀).target := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · rw [hα0]
      exact ⟨ht₀, hy₀, (hF.self_of_nhdsWithin hy₀).1, mem_extChartAt_target x₀⟩
    · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hsub ⟨hlt, ht.2⟩
      exact ⟨h₁, h₃, h₂ h₃⟩
  refine ⟨(extChartAt I x₀).symm ∘ α, by rw [Function.comp_apply, hα0, extChartAt_to_inv],
    u - t₀, sub_pos.mpr hu, fun t ht ↦ ?_⟩
  rw [add_sub_cancel] at ht ⊢
  obtain ⟨htI, -, hFg, hT⟩ := hgood t ht
  have hx : (extChartAt I x₀).symm (α t) ∈ (extChartAt I x₀).source :=
    (extChartAt I x₀).map_target hT
  have hxₜ := mem_extChartAt_source (I := I) ((extChartAt I x₀).symm (α t))
  have hd : HasDerivAt α (tangentCoordChange I ((extChartAt I x₀).symm (α t)) x₀
      ((extChartAt I x₀).symm (α t)) (v ((extChartAt I x₀).symm (α t)))) t := by
    rw [hFg]
    exact hα t htI
  have hchart := hasFDerivWithinAt_tangentCoordChange (I := I) (x := x₀)
    (y := (extChartAt I x₀).symm (α t)) (z := (extChartAt I x₀).symm (α t)) ⟨hx, hxₜ⟩
  rw [(extChartAt I x₀).right_inv hT] at hchart
  have hkey := hchart.comp_hasDerivWithinAt t (hd.hasDerivWithinAt (s := Ico t₀ u))
    (fun t' ht' ↦ hI ▸ (hgood t' ht').2.1)
  have hval : tangentCoordChange I x₀ ((extChartAt I x₀).symm (α t))
      ((extChartAt I x₀).symm (α t)) (tangentCoordChange I ((extChartAt I x₀).symm (α t)) x₀
        ((extChartAt I x₀).symm (α t)) (v ((extChartAt I x₀).symm (α t)))) =
      v ((extChartAt I x₀).symm (α t)) :=
    (tangentCoordChange_comp ⟨⟨hxₜ, hx⟩, hxₜ⟩).trans (tangentCoordChange_self hxₜ)
  exact ⟨((continuousAt_extChartAt_symm'' hT).comp hd.continuousAt).continuousWithinAt,
    (hasDerivWithinAt_iff_hasFDerivWithinAt.mp (hkey.congr_deriv hval)).mono fun y hy ↦ hy.1⟩

end IntegralCurve
