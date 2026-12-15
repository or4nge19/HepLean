/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.SmoothSectionPrereqs
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Chart transitions and chart readouts of maps into a normed space

The transition `extChartTransition I x₀ x₁ = extChartAt I x₁ ∘ (extChartAt I x₀).symm` maps the
coordinates centred at `x₀` to those centred at `x₁`.

## i. Overview

On its natural overlap domain
`extChartTransitionSource I x₀ x₁`, a neighbourhood within `range I` of every point where the two
charts overlap, it lands in the target chart and is `C^n` on a `C^n` manifold. Changing the
preferred source chart of `writtenInExtChartAt` precomposes it with this transition, and a map
that is `C^n` on a set is `C^n` in chart coordinates.

* `extChartTransition I x₀ x₁`: the chart transition between the extended charts at `x₀`, `x₁`.
* `extChartTransitionSource I x₀ x₁`: its natural overlap domain.

## ii. Key results

* `extChartTransitionSource_mem_nhdsWithin_range`: the overlap domain is a neighbourhood within
  `range I` of every point of the overlap of the two charts.
* `contDiffOn_extChartTransition`: the chart transition is `C^n` on its overlap domain.
* `writtenInExtChartAt_eqOn_comp_extChartTransition`: changing the preferred source chart.
* `ContMDiffOn.contDiffOn_writtenInExtChartAt`: a `C^n` map is `C^n` in chart coordinates.

## iii. Table of contents

- A. Chart transitions and chart readouts of maps into a normed space

## iv. References

* `Mathlib.Geometry.Manifold.ContMDiff.NormedSpace`
-/

/-!
## A. Chart transitions and chart readouts of maps into a normed space
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

section BaseChartGeometry

variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/--
At any point of the target of `extChartAt`, its inverse is continuous.
-/
lemma continuousAt_extChartAt_symm_of_mem_target
    (x : M) {z : E} (hz : z ∈ (extChartAt I x).target) :
    ContinuousAt ((extChartAt I x).symm) z := by
  have hzChart : I.symm z ∈ (chartAt H x).target := by
    rw [extChartAt_target (I := I) (x := x)] at hz
    exact hz.1
  change ContinuousAt (fun y => (chartAt H x).symm (I.symm y)) z
  exact ((chartAt H x).continuousAt_symm hzChart).comp I.continuous_symm.continuousAt

end BaseChartGeometry

section ExtChartTransition

variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/--
The model-space chart transition from coordinates centered at `x₀` to coordinates centered at `x₁`.
-/
def extChartTransition (I : ModelWithCorners 𝕜 E H) (x₀ x₁ : M) : E → E :=
  fun z ↦ (extChartAt I x₁) ((extChartAt I x₀).symm z)

/-- The natural overlap domain for `extChartTransition I x₀ x₁`. -/
def extChartTransitionSource (I : ModelWithCorners 𝕜 E H) (x₀ x₁ : M) : Set E :=
  (extChartAt I x₀).target ∩ {z | (extChartAt I x₀).symm z ∈ (chartAt H x₁).source}

/-- `extChartTransition` maps its natural source into the target of the destination chart. -/
lemma extChartTransition_mapsTo_target (x₀ x₁ : M) :
    Set.MapsTo (extChartTransition (𝕜 := 𝕜) I x₀ x₁)
      (extChartTransitionSource (𝕜 := 𝕜) I x₀ x₁) (extChartAt I x₁).target := by
  intro z hz
  have hzsource : (extChartAt I x₀).symm z ∈ (extChartAt I x₁).source := by
    simpa [extChartAt_source (I := I)] using hz.2
  exact PartialEquiv.map_source (extChartAt I x₁) hzsource

/-- `extChartTransition` maps its natural source into `range I`. -/
lemma extChartTransition_mapsTo_range (x₀ x₁ : M) :
    Set.MapsTo (extChartTransition (𝕜 := 𝕜) I x₀ x₁)
      (extChartTransitionSource (𝕜 := 𝕜) I x₀ x₁) (Set.range I) := by
  intro z hz
  exact extChartAt_target_subset_range (I := I) (x := x₁)
    (extChartTransition_mapsTo_target (𝕜 := 𝕜) (I := I) x₀ x₁ hz)

/-- The named chart transition is globally valued in the model-with-corners range. -/
lemma extChartTransition_mapsTo_modelRange (x₀ x₁ : M) :
    Set.MapsTo (extChartTransition (𝕜 := 𝕜) I x₀ x₁) (Set.range I) (Set.range I) := by
  intro z hz
  simp [extChartTransition]

/-- A point in both chart domains lies in the natural source of the corresponding chart
transition. -/
lemma extChartAt_mem_extChartTransitionSource {x₀ x₁ p : M}
    (hp₀ : p ∈ (chartAt H x₀).source) (hp₁ : p ∈ (chartAt H x₁).source) :
    extChartAt I x₀ p ∈ extChartTransitionSource (𝕜 := 𝕜) I x₀ x₁ := by
  have hp₀ext : p ∈ (extChartAt I x₀).source := by
    simpa [extChartAt_source (I := I)] using hp₀
  refine ⟨PartialEquiv.map_source (extChartAt I x₀) hp₀ext, ?_⟩
  have hleft : (extChartAt I x₀).symm (extChartAt I x₀ p) = p :=
    PartialEquiv.left_inv (extChartAt I x₀) hp₀ext
  change (extChartAt I x₀).symm (extChartAt I x₀ p) ∈ (chartAt H x₁).source
  rw [hleft]
  exact hp₁

/--
The natural source of the chart transition is a neighborhood, within `range I`, of every point where
the two manifold charts overlap.
-/
lemma extChartTransitionSource_mem_nhdsWithin_range {x₀ x₁ p : M}
    (hp₀ : p ∈ (chartAt H x₀).source) (hp₁ : p ∈ (chartAt H x₁).source) :
    extChartTransitionSource (𝕜 := 𝕜) I x₀ x₁ ∈
      nhdsWithin (extChartAt I x₀ p) (Set.range I) := by
  have hp₀ext : p ∈ (extChartAt I x₀).source := by
    simpa [extChartAt_source (I := I)] using hp₀
  have htarget_mem : extChartAt I x₀ p ∈ (extChartAt I x₀).target :=
    PartialEquiv.map_source (extChartAt I x₀) hp₀ext
  have htarget :
      (extChartAt I x₀).target ∈ nhdsWithin (extChartAt I x₀ p) (Set.range I) := by
    have hopenPart :
        I.symm ⁻¹' (chartAt H x₀).target ∈ nhds (extChartAt I x₀ p) := by
      have htarget_mem' :
          extChartAt I x₀ p ∈ I.symm ⁻¹' (chartAt H x₀).target ∩ Set.range I := by
        simpa [extChartAt_target (I := I) (x := x₀)] using htarget_mem
      exact (I.continuous_symm.isOpen_preimage _ (chartAt H x₀).open_target).mem_nhds
        htarget_mem'.1
    rw [extChartAt_target (I := I) (x := x₀)]
    exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hopenPart) self_mem_nhdsWithin
  have hpre :
      {z | (extChartAt I x₀).symm z ∈ (chartAt H x₁).source} ∈
        nhds (extChartAt I x₀ p) := by
    have hcont := continuousAt_extChartAt_symm_of_mem_target
      (I := I) x₀ (z := extChartAt I x₀ p) htarget_mem
    have hsource :
        (chartAt H x₁).source ∈ nhds ((extChartAt I x₀).symm (extChartAt I x₀ p)) := by
      have hleft : (extChartAt I x₀).symm (extChartAt I x₀ p) = p :=
        PartialEquiv.left_inv (extChartAt I x₀) hp₀ext
      rw [hleft]
      exact (chartAt H x₁).open_source.mem_nhds hp₁
    exact hcont hsource
  exact Filter.inter_mem htarget (mem_nhdsWithin_of_mem_nhds hpre)

/-- At the center of the source chart, chart transition evaluates to the destination coordinate. -/
lemma extChartTransition_apply_self (x₀ x₁ : M) :
    extChartTransition (𝕜 := 𝕜) I x₀ x₁ (extChartAt I x₀ x₀) = extChartAt I x₁ x₀ := by
  simp [extChartTransition]

/-- On the source of the originating extended chart, chart transition recovers the destination
extended-chart coordinate. -/
lemma extChartTransition_extChartAt {x₀ x : M} (hx : x ∈ (extChartAt I x₀).source) :
    extChartTransition (𝕜 := 𝕜) I x₀ x (extChartAt I x₀ x) = extChartAt I x x := by
  unfold extChartTransition
  rw [PartialEquiv.left_inv (extChartAt I x₀) hx]

end ExtChartTransition

section WrittenInExtChartAtChange

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Evaluating the preferred-chart representative of a map into a normed space, at the extended
chart image of a point of the source, recovers the map. -/
lemma writtenInExtChartAt_eq_of_mem_source
    (f : M → F) {x y : M} (hy : y ∈ (extChartAt I x).source) :
    writtenInExtChartAt I 𝓘(𝕜, F) x f (extChartAt I x y) = f y := by
  simp only [writtenInExtChartAt, Function.comp_apply, ext_chart_model_space_apply]
  rw [PartialEquiv.left_inv (extChartAt I x) hy]

/--
Changing the preferred source chart from `x₁` to `x₀` amounts to precomposing the chart-side
representative by the source chart transition `extChartAt I x₀ ∘ (extChartAt I x₁).symm`.
-/
lemma writtenInExtChartAt_eqOn_comp_extChartAt_symm
    (f : M → F) (x₀ x₁ : M) :
    Set.EqOn
      (writtenInExtChartAt I 𝓘(𝕜, F) x₁ f)
      (fun z =>
        writtenInExtChartAt I 𝓘(𝕜, F) x₀ f ((extChartAt I x₀) ((extChartAt I x₁).symm z)))
      ((extChartAt I x₁).target ∩ {z | (extChartAt I x₁).symm z ∈ (chartAt H x₀).source}) := by
  intro z hz
  have hz0' : ((extChartAt I x₁).symm z) ∈ (extChartAt I x₀).source := by
    simpa [extChartAt_source (I := I)] using hz.2
  change f (((extChartAt I x₁).symm) z) =
      f (((extChartAt I x₀).symm) ((extChartAt I x₀) (((extChartAt I x₁).symm) z)))
  congr 1
  exact ((extChartAt I x₀).left_inv hz0').symm

/--
Changing the preferred source chart from `x₁` to `x₀`, stated using `extChartTransition`.
-/
lemma writtenInExtChartAt_eqOn_comp_extChartTransition
    (f : M → F) (x₀ x₁ : M) :
    Set.EqOn
      (writtenInExtChartAt I 𝓘(𝕜, F) x₁ f)
      (fun z =>
        writtenInExtChartAt I 𝓘(𝕜, F) x₀ f
          (extChartTransition (𝕜 := 𝕜) I x₁ x₀ z))
      (extChartTransitionSource (𝕜 := 𝕜) I x₁ x₀) := by
  simpa [extChartTransition, extChartTransitionSource] using
    writtenInExtChartAt_eqOn_comp_extChartAt_symm (I := I) (f := f) x₀ x₁

end WrittenInExtChartAtChange

section BaseChartSmoothTransition

variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/--
The source chart transition `extChartAt I x₀ ∘ (extChartAt I x₁).symm` is smooth on its natural
overlap domain.
-/
lemma contDiffOn_extChartAt_comp_extChartAt_symm
    {n : ℕ∞ω} [IsManifold I n M] (x₀ x₁ : M) :
    ContDiffOn 𝕜 n
      (fun z => (extChartAt I x₀) ((extChartAt I x₁).symm z))
      ((extChartAt I x₁).target ∩ {z | (extChartAt I x₁).symm z ∈ (chartAt H x₀).source}) := by
  let s : Set E := (extChartAt I x₁).target ∩ {z | (extChartAt I x₁).symm z ∈ (chartAt H x₀).source}
  have h0 : ContMDiffOn I (modelWithCornersSelf 𝕜 E) n (extChartAt I x₀) (chartAt H x₀).source :=
    contMDiffOn_extChartAt (I := I) (x := x₀)
  have h1 : ContMDiffOn (modelWithCornersSelf 𝕜 E) I n ((extChartAt I x₁).symm) s := by
    refine (contMDiffOn_extChartAt_symm (I := I) (n := n) x₁).mono ?_
    intro z hz
    exact hz.1
  exact (h0.comp h1 (by intro z hz; exact hz.2)).contDiffOn

/-- The model-space chart transition is smooth on its natural overlap domain. -/
lemma contDiffOn_extChartTransition
    {n : ℕ∞ω} [IsManifold I n M] (x₀ x₁ : M) :
    ContDiffOn 𝕜 n
      (extChartTransition (𝕜 := 𝕜) I x₀ x₁)
      (extChartTransitionSource (𝕜 := 𝕜) I x₀ x₁) := by
  change ContDiffOn 𝕜 n
    (fun z => (extChartAt I x₁) ((extChartAt I x₀).symm z))
    ((extChartAt I x₀).target ∩
      {z | (extChartAt I x₀).symm z ∈ (chartAt H x₁).source})
  exact contDiffOn_extChartAt_comp_extChartAt_symm (I := I) (n := n) x₁ x₀

end BaseChartSmoothTransition

section WrittenInExtChartAtContDiff

variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace ContMDiffOn

/--
A `C^n` map on a set, into a normed space, is `C^n` in the coordinates of the extended chart at
`x₀`, on the part of `range I` that the chart and the set both reach.
-/
lemma contDiffOn_writtenInExtChartAt
    {n : ℕ∞ω} [IsManifold I n M]
    {f : M → F} {s : Set M}
    (hf : ContMDiffOn I 𝓘(𝕜, F) n f s) (x₀ : M) :
    ContDiffOn 𝕜 n
      (writtenInExtChartAt I 𝓘(𝕜, F) x₀ f)
      (Set.range ↑I ∩ (I.symm ⁻¹' (chartAt H x₀).target) ∩
        (I.symm ⁻¹' ((chartAt H x₀).symm ⁻¹' s))) := by
  have hcoord := (contMDiffOn_iff.mp hf).2 x₀ (f x₀)
  convert hcoord using 1
  · ext y
    simp [chartAt_self_eq]
  · ext y
    simp [chartAt_self_eq, and_left_comm, and_comm]

end ContMDiffOn

end WrittenInExtChartAtContDiff
