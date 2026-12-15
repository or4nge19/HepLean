/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.HasGroupoid
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.Opens
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.SpecificFunctions

/-!
# Derivatives and charts of the inclusion of an open subset

## i. Overview

An open subset `U` of a charted space `M` carries the restricted charts, so restricting a map to
open subsets changes neither its differentiability nor its tangent map.

## ii. Key results

* `hasMFDerivAt_inclusion`, `mfderiv_inclusion`: for open sets `U ≤ O`, the tangent map of
  `Opens.inclusion : U → O` is the identity of the model space.
* `TopologicalSpace.Opens.val_extChartAt_symm`,
  `TopologicalSpace.Opens.extChartAt_image_inter_source`: the extended charts of `U` are the
  ambient ones.
* `TopologicalSpace.Opens.tangentCoordChange_subtype_val`: the tangent coordinate changes of `U` are
  those of `M`.
* `mfderiv_comp_subtypeVal`, `mfderiv_subtypeVal_comp`, `mfderiv_subtype_mk`: restricting the
  source, the target, or both, to open subsets does not change `mfderiv`;
  `mdifferentiableAt_comp_subtypeVal_iff` and `mdifferentiableAt_subtype_mk_iff` are the statements
  for differentiability, as `contMDiffAt_subtype_iff` is for `ContMDiffAt`.

No manifold structure is assumed beyond what `tangentCoordChange` needs: any nontrivially normed
field and any model with corners.

## iii. Table of contents

- A. Derivatives and charts of the inclusion of an open subset

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.HasGroupoid`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.Opens`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.SpecificFunctions`
-/

/-!
## A. Derivatives and charts of the inclusion of an open subset
-/

@[expose] public section

open Set TopologicalSpace

open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Written in the preferred charts, the inclusion of open sets is the identity on the target of
the chart of the smaller one. -/
lemma writtenInExtChartAt_inclusion {U O : Opens M} (h : U ≤ O) (x : U) {y : E}
    (hy : y ∈ (extChartAt I x).target) :
    writtenInExtChartAt I I x (Opens.inclusion h) y = y := by
  rw [extChartAt_target] at hy
  exact (congrArg (extChartAt I (x : M))
    ((chartAt H (x : M)).subtypeRestr_symm_apply ⟨x⟩ hy.1)).trans
    ((extChartAt I (x : M)).right_inv (by
      rw [extChartAt_target]
      exact ⟨(chartAt H (x : M)).subtypeRestr_target_subset ⟨x⟩ hy.1, hy.2⟩))

/-- **The inclusion of open sets has the identity as its tangent map.** -/
lemma hasMFDerivAt_inclusion {U O : Opens M} (h : U ≤ O) (x : U) :
    HasMFDerivAt I I (Opens.inclusion h) x (ContinuousLinearMap.id 𝕜 E) :=
  ⟨(contMDiff_inclusion (I := I) (n := 0) h).continuous.continuousAt,
    (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin (I := I) x)
        fun _ hy => writtenInExtChartAt_inclusion h x hy)
      (writtenInExtChartAt_inclusion h x (mem_extChartAt_target (I := I) x))⟩

/-- The tangent map of the inclusion of open sets is the identity. -/
lemma mfderiv_inclusion {U O : Opens M} (h : U ≤ O) (x : U) :
    mfderiv I I (Opens.inclusion h) x = ContinuousLinearMap.id 𝕜 E :=
  (hasMFDerivAt_inclusion h x).mfderiv

namespace TopologicalSpace.Opens

/-- The inclusion of open sets carries the chart domain at `y₀` into the one at its image. -/
lemma inclusion_mem_chartAt_source {U O : Opens M} (h : U ≤ O) {y₀ y : U}
    (hy : y ∈ (chartAt H y₀).source) :
    Opens.inclusion h y ∈ (chartAt H (Opens.inclusion h y₀)).source := by
  rw [Opens.chartAt_source_eq] at hy ⊢
  exact hy

/-- The extended chart at `y₀` is the one at its image, read through the inclusion of open
sets. -/
lemma extChartAt_inclusion_eqOn {U O : Opens M} (h : U ≤ O) (y₀ : U) :
    EqOn (extChartAt I y₀) (extChartAt I (Opens.inclusion h y₀) ∘ Opens.inclusion h)
      (chartAt H y₀).source := fun _ hz =>
  (writtenInExtChartAt_inclusion h y₀ ((extChartAt I y₀).map_source
      ((extChartAt_source I y₀).symm ▸ hz))).symm.trans
    (congrArg (fun x => extChartAt I (Opens.inclusion h y₀) (Opens.inclusion h x))
      ((extChartAt I y₀).left_inv ((extChartAt_source I y₀).symm ▸ hz)))

/-- The image of a set of an open subset under its extended chart is the image of the set under the
ambient extended chart. -/
lemma extChartAt_image_inter_source {U : Opens M} (x : U) (Z : Set U) :
    extChartAt I x '' (Z ∩ (extChartAt I x).source) =
      extChartAt I (x : M) '' (Subtype.val '' Z ∩ (extChartAt I (x : M)).source) := by
  ext z
  simp only [mem_image, mem_inter_iff, extChartAt_source, Opens.chartAt_source_eq, mem_preimage]
  constructor
  · rintro ⟨y, ⟨hyZ, hys⟩, rfl⟩
    exact ⟨y, ⟨⟨y, hyZ, rfl⟩, hys⟩, rfl⟩
  · rintro ⟨_, ⟨⟨y, hyZ, rfl⟩, hys⟩, rfl⟩
    exact ⟨y, ⟨hyZ, hys⟩, rfl⟩

/-- The inverse of the extended chart of an open subset is that of the ambient extended chart, on
its target. -/
lemma val_extChartAt_symm {U : Opens M} (u : U) {z : E} (hz : z ∈ (extChartAt I u).target) :
    ((extChartAt I u).symm z : M) = (extChartAt I (u : M)).symm z := by
  rw [extChartAt_target] at hz
  exact (chartAt H (u : M)).subtypeRestr_symm_apply ⟨u⟩ hz.1

/-- **The tangent coordinate changes of an open subset are the ambient ones**: its charts are the
restrictions of the ambient charts, so the chart transitions agree near the chart point. -/
lemma tangentCoordChange_subtype_val [IsManifold I 1 M] {U : Opens M} {x z : U} (y : U)
    (hz : z ∈ (chartAt H x).source) :
    tangentCoordChange I x y z = tangentCoordChange I (x : M) (y : M) (z : M) := by
  have hzs : z ∈ (extChartAt I x).source := by rwa [extChartAt_source]
  have hev : (extChartAt I y ∘ (extChartAt I x).symm) =ᶠ[𝓝[range I] extChartAt I x z]
      (extChartAt I (y : M) ∘ (extChartAt I (x : M)).symm) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem ((extChartAt I x).map_source hzs)]
      with w hw
    exact congrArg (extChartAt I (y : M)) (val_extChartAt_symm x hw)
  rw [tangentCoordChange_def, tangentCoordChange_def,
    hev.fderivWithin_eq (hev.self_of_nhdsWithin
      (extChartAt_target_subset_range x ((extChartAt I x).map_source hzs)))]
  rfl

end TopologicalSpace.Opens

section Restriction

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A map is differentiable at a point of an open subset iff its restriction to the subset is. -/
lemma mdifferentiableAt_comp_subtypeVal_iff {U : Opens M} {f : M → M'} {x : U} :
    MDifferentiableAt I I' (f ∘ Subtype.val) x ↔ MDifferentiableAt I I' f x :=
  (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val f x).symm

/-- **The tangent map of a restriction to an open subset** is the tangent map of the map. -/
lemma mfderiv_comp_subtypeVal {U : Opens M} (f : M → M') (x : U) :
    mfderiv I I' (f ∘ Subtype.val) x = mfderiv I I' f x := by
  by_cases hf : MDifferentiableAt I I' f x
  · rw [(mdifferentiableAt_comp_subtypeVal_iff.2 hf).mfderiv, hf.mfderiv]
    apply congrArg (fun D : E →L[𝕜] E' =>
      (tangentSpaceCastModel I' (f x)).symm.toContinuousLinearMap.comp
        (D.comp (tangentSpaceCastModel I x).toContinuousLinearMap))
    refine Filter.EventuallyEq.fderivWithin_eq_of_mem ?_
      (extChartAt_target_subset_range x (mem_extChartAt_target x))
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with w hw
    rw [extChartAt_target] at hw
    exact congrArg (fun p ↦ extChartAt I' (f x) (f p))
      ((chartAt H (x : M)).subtypeRestr_symm_apply ⟨x⟩ hw.1)
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt (mt mdifferentiableAt_comp_subtypeVal_iff.1 hf)]
    rfl

/-- The tangent map of a map into an open subset is that of its composite with the inclusion. -/
lemma mfderiv_subtypeVal_comp {U : Opens M'} (g : M → U) (x : M) :
    mfderiv I I' (Subtype.val ∘ g) x = mfderiv I I' g x := by
  by_cases hg : MDifferentiableAt I I' g x
  · rw [((mdifferentiableAt_subtypeVal_comp_iff U g x).2 hg).mfderiv, hg.mfderiv]
    rfl
  · rw [mfderiv_zero_of_not_mdifferentiableAt hg,
      mfderiv_zero_of_not_mdifferentiableAt (mt (mdifferentiableAt_subtypeVal_comp_iff U g x).1 hg)]
    rfl

/-- A map restricted to open subsets is differentiable at a point iff the map is. -/
lemma mdifferentiableAt_subtype_mk_iff {V : Opens M} {U : Opens M'} {f : M → M'}
    (hf : MapsTo f V U) {y : V} :
    MDifferentiableAt I I' (fun y : V ↦ (⟨f y, hf y.2⟩ : U)) y ↔ MDifferentiableAt I I' f y :=
  (mdifferentiableAt_subtypeVal_comp_iff U _ y).symm.trans mdifferentiableAt_comp_subtypeVal_iff

/-- **The tangent map of a map restricted to open subsets** is the tangent map of the map. -/
lemma mfderiv_subtype_mk {V : Opens M} {U : Opens M'} {f : M → M'} (hf : MapsTo f V U)
    (y : V) : mfderiv I I' (fun y : V ↦ (⟨f y, hf y.2⟩ : U)) y = mfderiv I I' f y :=
  (mfderiv_subtypeVal_comp _ y).symm.trans (mfderiv_comp_subtypeVal f y)

end Restriction
