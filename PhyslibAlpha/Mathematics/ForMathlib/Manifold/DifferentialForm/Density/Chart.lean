/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Instances.Sign
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.RCLike
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Alternating.Determinant
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.ExtDeriv

/-!
# Change of charts for densities

Density integrals require a change of variables on overlaps and control of null sets.

## i. Overview

The derivative in extended charts factors through the tangent maps. Local bounds on a chart
change and its inverse allow negligible sets to be compared in different charts.

## ii. Key results

* `Manifold.det_tangentCoordChange_conj` computes the determinant under change of chart.
* `Manifold.isInvertible_tangentCoordChange` gives invertibility on the overlap.

## iii. Table of contents

- A. Chart transitions and null sets

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.1–10.4.
-/

/-!
## A. Chart transitions and null sets
-/

@[expose] public section

open Set MeasureTheory Module Function
open scoped Manifold

noncomputable section

section Chart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners 𝕜 E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map `f` read between the chart at `x` and the chart at `y` carries the reading of `A` onto
the reading of `f '' A`, for `A` inside the chart domain at `x` and the preimage of that at `y`. -/
lemma Manifold.image_extChartAt_comp_comp_symm (f : M → N) {x : M} {y : N} {A : Set M}
    (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source) :
    (extChartAt J y ∘ f ∘ (extChartAt I x).symm) ''
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A) =
      (extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A) := by
  ext v
  constructor
  · rintro ⟨z, ⟨-, hz⟩, rfl⟩
    refine ⟨(extChartAt J y).map_source (hA hz).2, ?_⟩
    rw [mem_preimage, comp_apply, comp_apply, (extChartAt J y).left_inv (hA hz).2]
    exact mem_image_of_mem f hz
  · rintro ⟨hv, a, ha, hfa⟩
    refine ⟨extChartAt I x a, ⟨(extChartAt I x).map_source (hA ha).1, ?_⟩, ?_⟩
    · rw [mem_preimage, (extChartAt I x).left_inv (hA ha).1]
      exact ha
    · rw [comp_apply, comp_apply, (extChartAt I x).left_inv (hA ha).1, hfa,
        (extChartAt J y).right_inv hv]

/-- A map injective on `A`, read between the chart at `x` and the chart at `y`, is injective on
the reading of `A`. -/
lemma Manifold.injOn_extChartAt_comp_comp_symm {f : M → N} {A : Set M} (hf : InjOn f A)
    (x : M) {y : N} (hA : A ⊆ f ⁻¹' (extChartAt J y).source) :
    InjOn (extChartAt J y ∘ f ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A) :=
  fun _ h₁ _ h₂ h ↦ (extChartAt I x).symm.injOn h₁.1 h₂.1
    (hf h₁.2 h₂.2 ((extChartAt J y).injOn (hA h₁.2) (hA h₂.2) h))

/-- The chart transition from `a` to `b` carries the reading of `A` in the chart at `a` onto its
reading in the chart at `b`, for `A` inside both chart domains. -/
lemma Manifold.image_extChartAt_comp_symm {a b : M} {A : Set M}
    (hA : A ⊆ (extChartAt I a).source ∩ (extChartAt I b).source) :
    (extChartAt I b ∘ (extChartAt I a).symm) ''
        ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' A) =
      (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' A :=
  (Manifold.image_extChartAt_comp_comp_symm I I id hA).trans (by rw [image_id])

/-- The chart transition from `a` to `b` is injective where it is defined. -/
lemma Manifold.injOn_extChartAt_comp_symm (a b : M) :
    InjOn (extChartAt I b ∘ (extChartAt I a).symm)
      ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' (extChartAt I b).source) :=
  Manifold.injOn_extChartAt_comp_comp_symm I I (injOn_id _) a subset_rfl

/-- The chart transition from `a` to `b` has derivative `tangentCoordChange I a b` within the
model range, at every point where it is defined. -/
lemma Manifold.hasFDerivWithinAt_extChartAt_comp_symm [IsManifold I 1 M] {a b : M} {y : E}
    (hy : y ∈ (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' (extChartAt I b).source) :
    HasFDerivWithinAt (extChartAt I b ∘ (extChartAt I a).symm)
      (tangentCoordChange I a b ((extChartAt I a).symm y)) (range I) y := by
  simpa only [(extChartAt I a).right_inv hy.1] using
    hasFDerivWithinAt_tangentCoordChange (I := I) ⟨(extChartAt I a).map_target hy.1, hy.2⟩

/-- Conjugating by the chart transition at `z` preserves the determinant. -/
lemma Manifold.det_tangentCoordChange_conj [IsManifold I 1 M] {b z : M}
    (hz : z ∈ (extChartAt I b).source) (L : E →L[𝕜] E) :
    ((tangentCoordChange I b z z).comp (L.comp (tangentCoordChange I z b z))).det = L.det := by
  have hinv : (tangentCoordChange I z b z).comp (tangentCoordChange I b z z) =
      ContinuousLinearMap.id 𝕜 E := by
    ext v
    rw [ContinuousLinearMap.comp_apply,
      tangentCoordChange_comp ⟨⟨hz, mem_extChartAt_source z⟩, hz⟩, tangentCoordChange_self hz,
      ContinuousLinearMap.id_apply]
  have hdet := congrArg ContinuousLinearMap.det hinv
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.coe_id, LinearMap.det_id] at hdet ⊢
  linear_combination (LinearMap.det (L : E →ₗ[𝕜] E)) * hdet

/-- The reading of an open set in a chart is measurable in the model. -/
lemma IsOpen.measurableSet_extChartAt_target_inter [MeasurableSpace E] [OpensMeasurableSpace E]
    {U : Set M} (hU : IsOpen U) (x : M) :
    MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) := by
  obtain ⟨V, hV, hVU⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I) x) U hU
  rw [inter_comm, hVU, extChartAt_target I x]
  exact hV.measurableSet.inter
    (((chartAt H x).open_target.preimage I.continuous_symm).measurableSet.inter
      I.isClosed_range.measurableSet)

/-- A map differentiable at `w`, read between the chart at `x` and the chart at `y`, has
derivative `tangentCoordChange J (f w) y (f w) ∘ mfderiv f w ∘ tangentCoordChange I x w w`. -/
lemma Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm [IsManifold I 1 M] [IsManifold J 1 N]
    {f : M → N} {x : M} {y : N} {z : E} (hz : z ∈ (extChartAt I x).target)
    (hf : MDifferentiableAt I J f ((extChartAt I x).symm z))
    (hy : f ((extChartAt I x).symm z) ∈ (extChartAt J y).source) :
    HasFDerivWithinAt (extChartAt J y ∘ f ∘ (extChartAt I x).symm)
      ((tangentCoordChange J (f ((extChartAt I x).symm z)) y (f ((extChartAt I x).symm z))).comp
        ((mfderiv I J f ((extChartAt I x).symm z)).comp
          (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z))))
      (range I) z := by
  have hy' : f ((extChartAt I x).symm z) ∈ (chartAt H' y).source := by
    rwa [← extChartAt_source (I := J)]
  rw [← mfderivWithin_extChartAt_symm hz, ← mfderiv_chartAt_eq_tangentCoordChange hy']
  exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 <|
    (hasMFDerivAt_extChartAt hy').comp_hasMFDerivWithinAt (f := f ∘ (extChartAt I x).symm) z
    (hf.hasMFDerivAt.comp_hasMFDerivWithinAt z
      (mdifferentiableWithinAt_extChartAt_symm hz).hasMFDerivWithinAt)

/-- A tangent coordinate change at a point of both chart domains is invertible. -/
lemma Manifold.isInvertible_tangentCoordChange [IsManifold I 1 M] {a b p : M}
    (hp : p ∈ (extChartAt I a).source ∩ (extChartAt I b).source) :
    (tangentCoordChange I a b p).IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse (tangentCoordChange I a b p) (tangentCoordChange I b a p)
    (fun _ ↦ (tangentCoordChange_comp ⟨hp, hp.1⟩).trans (tangentCoordChange_self hp.1))
    fun _ ↦ (tangentCoordChange_comp ⟨⟨hp.2, hp.1⟩, hp.2⟩).trans (tangentCoordChange_self hp.2),
    rfl⟩

/-- At `p` in the chart domain at `x` with `f p` in that at `y`, `mfderiv f p` between the tangent
coordinate changes is the within derivative of `f` read between the two charts. -/
lemma Manifold.tangentCoordChange_mfderiv_apply [IsManifold I 1 M] [IsManifold J 1 N]
    {f : M → N} {x p : M} {y : N}
    (hp : p ∈ (extChartAt I x).source) (hf : MDifferentiableAt I J f p)
    (hfp : f p ∈ (extChartAt J y).source) (w : E) :
    tangentCoordChange J (f p) y (f p) (mfderiv I J f p (tangentCoordChange I x p p w)) =
      fderivWithin 𝕜 (extChartAt J y ∘ f ∘ (extChartAt I x).symm) (range I)
        (extChartAt I x p) w := by
  have h := Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm I J (f := f) (y := y)
    ((extChartAt I x).map_source hp) (by rwa [(extChartAt I x).left_inv hp])
    (by rwa [(extChartAt I x).left_inv hp])
  rw [(extChartAt I x).left_inv hp] at h
  exact (DFunLike.congr_fun (h.fderivWithin (I.uniqueDiffOn _
    (extChartAt_target_subset_range x ((extChartAt I x).map_source hp)))) w).symm

/-- If `mfderiv f p` read between the tangent coordinate changes of the charts at `x` and `y` is
an isomorphism `e`, then `mfderiv f p` is invertible. -/
lemma Manifold.isInvertible_mfderiv_of_apply_eq [IsManifold I 1 M] [IsManifold J 1 N]
    {f : M → N} {x p : M} {y : N}
    (hp : p ∈ (extChartAt I x).source) (hfp : f p ∈ (extChartAt J y).source) {e : E ≃L[𝕜] E'}
    (he : ∀ w, tangentCoordChange J (f p) y (f p) (mfderiv I J f p (tangentCoordChange I x p p w)) =
      e w) : (mfderiv I J f p).IsInvertible := by
  have hp' : p ∈ (extChartAt I x).source ∩ (extChartAt I p).source :=
    ⟨hp, mem_extChartAt_source p⟩
  have hfp' : f p ∈ (extChartAt J y).source ∩ (extChartAt J (f p)).source :=
    ⟨hfp, mem_extChartAt_source (f p)⟩
  have h1 : ∀ v, mfderiv I J f p v =
      tangentCoordChange J y (f p) (f p) (e (tangentCoordChange I p x p v)) := fun v ↦
    (congrArg (mfderiv I J f p) ((tangentCoordChange_comp ⟨⟨hp'.2, hp'.1⟩, hp'.2⟩).trans
      (tangentCoordChange_self hp'.2)).symm).trans
      (((tangentCoordChange_comp ⟨⟨hfp'.2, hfp'.1⟩, hfp'.2⟩).trans
        (tangentCoordChange_self hfp'.2)).symm.trans
        (congrArg (tangentCoordChange J y (f p) (f p)) (he _)))
  have heq : mfderiv I J f p = ((tangentCoordChange J y (f p) (f p)).comp
      ((e : E →L[𝕜] E').comp (tangentCoordChange I p x p)) : E →L[𝕜] E') :=
    ContinuousLinearMap.ext h1
  rw [heq]
  exact (Manifold.isInvertible_tangentCoordChange J ⟨hfp'.1, hfp'.2⟩).comp
    ((ContinuousLinearMap.isInvertible_equiv (f := e)).comp
      (Manifold.isInvertible_tangentCoordChange I ⟨hp'.2, hp'.1⟩))

/-- A chart domain is Lindelöf when the model is second countable. -/
lemma Manifold.isLindelof_extChartAt_source [SecondCountableTopology E] (x : M) :
    IsLindelof (extChartAt I x).source := by
  rw [← (extChartAt I x).symm_image_target_eq_source]
  exact (HereditarilyLindelofSpace.isLindelof _).image_of_continuousOn
    (continuousOn_extChartAt_symm x)


include I in
/-- A Lindelöf set of a manifold over a second countable model is hereditarily Lindelöf: it lies
in countably many chart domains, each homeomorphic to a subset of the model. -/
lemma Manifold.isLindelof_of_subset [SecondCountableTopology E] {S T : Set M}
    (hS : IsLindelof S) (hT : T ⊆ S) : IsLindelof T := by
  obtain ⟨t, ht, -, hSt⟩ := hS.elim_nhds_subcover (fun x ↦ (extChartAt I x).source)
    fun x _ ↦ extChartAt_source_mem_nhds x
  have hTt : T = ⋃ x ∈ t, (extChartAt I x).symm '' (extChartAt I x '' (T ∩
      (extChartAt I x).source)) := by
    refine Subset.antisymm (fun p hp ↦ ?_) (iUnion₂_subset fun x _ ↦ ?_)
    · obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 (hSt (hT hp))
      exact mem_iUnion₂.2 ⟨x, hx, by
        rw [(extChartAt I x).symm_image_image_of_subset_source inter_subset_right]
        exact ⟨hp, hpx⟩⟩
    · rw [(extChartAt I x).symm_image_image_of_subset_source inter_subset_right]
      exact inter_subset_left
  rw [hTt]
  exact ht.isLindelof_biUnion fun x _ ↦
    (HereditarilyLindelofSpace.isLindelof _).image_of_continuousOn
    ((continuousOn_extChartAt_symm x).mono (by
      rintro _ ⟨p, hp, rfl⟩
      exact (extChartAt I x).map_source hp.2))

/-- The reading of `O ∩ f ⁻¹' K` in a chart is measurable in the model, for `O` open, `f`
continuous on `O` and `K` closed. -/
lemma Manifold.measurableSet_extChartAt_target_inter_preimage [MeasurableSpace E] [BorelSpace E]
    {X : Type*} [TopologicalSpace X] {f : M → X} {K : Set X} (hK : IsClosed K) {O : Set M}
    (hO : IsOpen O) (hf : ContinuousOn f O) (x : M) :
    MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (O ∩ f ⁻¹' K)) := by
  have hc : ContinuousOn (f ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' O) :=
    hf.comp ((continuousOn_extChartAt_symm x).mono inter_subset_left) fun _ hz ↦ hz.2
  obtain ⟨u, hu, hue⟩ := continuousOn_iff_isClosed.1 hc K hK
  have h : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (O ∩ f ⁻¹' K) =
      u ∩ ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' O) := by
    rw [← hue]
    ext z
    simp only [mem_inter_iff, mem_preimage, comp_apply]
    tauto
  rw [h]
  exact hu.measurableSet.inter (hO.measurableSet_extChartAt_target_inter I x)

end Chart

section Local

open Filter Metric
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

omit [FiniteDimensional ℝ E] in
/-- A neighbourhood of the chart image of `y` within the model range holds the chart reading of an
open neighbourhood of `y` inside any given neighbourhood and the chart domain. -/
lemma Manifold.exists_isOpen_extChartAt_target_inter_preimage_subset {y : M} {t : Set E}
    (ht : t ∈ 𝓝[range I] (extChartAt I y y)) {U : Set M} (hU : U ∈ 𝓝 y) :
    ∃ V : Set M, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∩ (extChartAt I y).source ∧
      (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V ⊆ t := by
  have h : extChartAt I y ⁻¹' t ∩ (U ∩ (extChartAt I y).source) ∈ 𝓝 y :=
    inter_mem (by rw [← mem_map, map_extChartAt_nhds]; exact ht)
      (inter_mem hU (extChartAt_source_mem_nhds y))
  refine ⟨interior _, isOpen_interior, mem_interior_iff_mem_nhds.2 h,
    interior_subset.trans inter_subset_right, fun z hz ↦ ?_⟩
  have hz' := (interior_subset hz.2).1
  rwa [mem_preimage, (extChartAt I y).right_inv hz.1] at hz'

/-- A map `C¹` at `y` with injective derivative there is `C¹` on an open neighbourhood `V` of
`y`, read between the charts at `y` and `f y`, and its reading is antilipschitz on the chart
reading of `V`, corners included. -/
lemma Manifold.exists_isOpen_antilipschitz_extChartAt [IsManifold I 1 M] [IsManifold J 1 N]
    {f : M → N} {y : M} (hf : ContMDiffAt I J 1 f y) (hinj : Injective (mfderiv I J f y)) :
    ∃ V : Set M, IsOpen V ∧ y ∈ V ∧
      V ⊆ (extChartAt I y).source ∩ f ⁻¹' (extChartAt J (f y)).source ∧
      (∀ p ∈ V, ContMDiffAt I J 1 f p) ∧ ∃ K : ℝ≥0,
        ∀ z ∈ (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V,
        ∀ z' ∈ (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V,
          dist z z' ≤ K * dist ((extChartAt J (f y) ∘ f ∘ (extChartAt I y).symm) z)
            ((extChartAt J (f y) ∘ f ∘ (extChartAt I y).symm) z') := by
  set D : E →L[ℝ] E' := mfderiv I J f y
  obtain ⟨K, -, hK⟩ := (LinearMap.injective_iff_antilipschitz (D : E →ₗ[ℝ] E')).1 hinj
  have hy := extChartAt_target_subset_range (I := I) y (mem_extChartAt_target y)
  obtain ⟨K', t, ht, hK't⟩ := (contMDiffAt_iff.1 hf).2.exists_antilipschitzWith I.convex_range hy
    (I.uniqueDiffOn _ hy) (hf.mdifferentiableAt one_ne_zero).hasMFDerivAt.2 hK
  obtain ⟨V, hVo, hyV, hVU, hVt⟩ := Manifold.exists_isOpen_extChartAt_target_inter_preimage_subset
    I ht (U := {p | ContMDiffAt I J 1 f p} ∩ f ⁻¹' (extChartAt J (f y)).source)
    (inter_mem ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf)
      (hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f y))))
  exact ⟨V, hVo, hyV, fun p hp ↦ ⟨(hVU hp).2, (hVU hp).1.2⟩, fun p hp ↦ (hVU hp).1.1, K',
    fun z hz z' hz' ↦ hK't.le_mul_dist ⟨z, hVt hz⟩ ⟨z', hVt hz'⟩⟩

omit [FiniteDimensional ℝ E] in
/-- A map `C¹` at `y` with `f y` in the chart at `x` has, on an open neighbourhood `V` of `y`, a
Lipschitz reading between the charts at `y` and `x`. -/
lemma Manifold.exists_isOpen_lipschitzOnWith_extChartAt [IsManifold I 1 M] [IsManifold J 1 N]
    {f : M → N} {y : M} {x : N} (hf : ContMDiffAt I J 1 f y)
    (hy : f y ∈ (extChartAt J x).source) :
    ∃ V : Set M, IsOpen V ∧ y ∈ V ∧ V ⊆ (extChartAt I y).source ∩ f ⁻¹' (extChartAt J x).source ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (extChartAt J x ∘ f ∘ (extChartAt I y).symm)
        ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V) := by
  have hy' : f y ∈ (chartAt H' x).source := by rwa [← extChartAt_source (I := J)]
  obtain ⟨K, t, ht, hKt⟩ := ContDiffWithinAt.exists_lipschitzOnWith
    ((contMDiffAt_iff_of_mem_source (mem_chart_source H y) hy').1 hf).2 I.convex_range
  obtain ⟨V, hVo, hyV, hVU, hVt⟩ := Manifold.exists_isOpen_extChartAt_target_inter_preimage_subset
    I ht (U := f ⁻¹' (extChartAt J x).source)
    (hf.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds hy))
  exact ⟨V, hVo, hyV, fun p hp ↦ ⟨(hVU hp).2, (hVU hp).1⟩, K, hKt.mono hVt⟩

/-- In finite dimension, the derivative of a `C¹` map that is injective at a point stays injective
nearby: read in charts it is continuous, and a map with a left inverse keeps one nearby. -/
lemma ContMDiffAt.eventually_injective_mfderiv [IsManifold I 1 M] [IsManifold J 1 N]
    [FiniteDimensional ℝ E'] {f : M → N} {q : M}
    (hf : ContMDiffAt I J 1 f q) (hinj : Injective (mfderiv I J f q)) :
    ∀ᶠ q' in 𝓝 q, Injective (mfderiv I J f q') := by
  have hcd := ((contMDiffAt_iff_of_mem_source (mem_chart_source H q)
    (mem_chart_source H' (f q))).1 hf).2
  have hc : ContinuousWithinAt (fderivWithin ℝ (extChartAt J (f q) ∘ f ∘ (extChartAt I q).symm)
      (range I)) (range I) (extChartAt I q q) :=
    (hcd.fderivWithin_right (m := 0) I.uniqueDiffOn (by simp)
      (extChartAt_target_subset_range q (mem_extChartAt_target q))).continuousWithinAt
  have hD : ∀ q' ∈ (extChartAt I q).source, MDifferentiableAt I J f q' →
      f q' ∈ (extChartAt J (f q)).source → ∀ w,
        tangentCoordChange J (f q') (f q) (f q') (mfderiv I J f q'
          (tangentCoordChange I q q' q' w)) =
        fderivWithin ℝ (extChartAt J (f q) ∘ f ∘ (extChartAt I q).symm) (range I)
          (extChartAt I q q') w :=
    fun q' hq' hfq' hfq'' w ↦ Manifold.tangentCoordChange_mfderiv_apply I J hq' hfq' hfq'' w
  have hD₀ : ∀ w, fderivWithin ℝ (extChartAt J (f q) ∘ f ∘ (extChartAt I q).symm) (range I)
      (extChartAt I q q) w = mfderiv I J f q w := fun w ↦
    (hD q (mem_extChartAt_source q) (hf.mdifferentiableAt one_ne_zero)
      (mem_extChartAt_source (f q)) w).symm.trans ((tangentCoordChange_self
        (mem_extChartAt_source (I := J) (f q))).trans
          (congrArg (mfderiv I J f q) (tangentCoordChange_self (I := I)
            (mem_extChartAt_source q) : tangentCoordChange I q q q w = w)))
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective
    (fderivWithin ℝ (extChartAt J (f q) ∘ f ∘ (extChartAt I q).symm) (range I)
      (extChartAt I q q) : E →ₗ[ℝ] E') (LinearMap.ker_eq_bot.2 fun w w' h ↦ hinj
        ((hD₀ w).symm.trans (h.trans (hD₀ w'))))
  have hG0 : (LinearMap.toContinuousLinearMap G).comp (fderivWithin ℝ
      (extChartAt J (f q) ∘ f ∘ (extChartAt I q).symm) (range I) (extChartAt I q q)) =
        ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun w ↦ LinearMap.congr_fun hG w
  have hev : ∀ᶠ z in 𝓝[range I] extChartAt I q q,
      ((LinearMap.toContinuousLinearMap G).comp (fderivWithin ℝ
        (extChartAt J (f q) ∘ f ∘ (extChartAt I q).symm) (range I) z)).IsInvertible :=
    (continuousWithinAt_const.clm_comp hc).tendsto (ContinuousLinearEquiv.isOpen.mem_nhds
      (by rw [hG0]; exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩))
  filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt q, Eventually.of_forall
    fun q' ↦ by rw [extChartAt_coe]; exact mem_range_self _⟩).eventually hev,
    extChartAt_source_mem_nhds (I := I) q, (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf,
    hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := J) (f q))]
    with q' hq' hq's hq'f hq'fs
  obtain ⟨e, he⟩ := hq'
  have hq'2 : q' ∈ (extChartAt I q).source ∩ (extChartAt I q').source :=
    ⟨hq's, mem_extChartAt_source q'⟩
  have hcs : ∀ v, tangentCoordChange I q q' q' (tangentCoordChange I q' q q' v) = v := fun v ↦
    (tangentCoordChange_comp ⟨⟨hq'2.2, hq'2.1⟩, hq'2.2⟩).trans (tangentCoordChange_self hq'2.2)
  have hDu : ∀ v, fderivWithin ℝ (extChartAt J (f q) ∘ f ∘ (extChartAt I q).symm) (range I)
      (extChartAt I q q') (tangentCoordChange I q' q q' v) =
        tangentCoordChange J (f q') (f q) (f q') (mfderiv I J f q' v) := fun v ↦
    (hD q' hq's (hq'f.mdifferentiableAt one_ne_zero) hq'fs _).symm.trans
      (congrArg (fun t ↦ tangentCoordChange J (f q') (f q) (f q') (mfderiv I J f q' t)) (hcs v))
  exact fun v v' h ↦ (hcs v).symm.trans ((congrArg (tangentCoordChange I q q' q')
    (e.injective ((DFunLike.congr_fun he _).trans ((congrArg G ((hDu v).trans
      ((congrArg _ h).trans (hDu v').symm))).trans (DFunLike.congr_fun he _).symm)))).trans
        (hcs v'))

omit [FiniteDimensional ℝ E] in
/-- For a map `φ` into the model, `mfderiv φ p` on the tangent coordinate change from the chart at
`x` is the within derivative of `φ` read in that chart. -/
lemma Manifold.mfderiv_tangentCoordChange_eq_fderivWithin [IsManifold I 1 M] {φ : M → E}
    {x p : M}
    (hp : p ∈ (extChartAt I x).source) (hφ : MDifferentiableAt I 𝓘(ℝ, E) φ p) (w : E) :
    mfderiv I 𝓘(ℝ, E) φ p (tangentCoordChange I x p p w) =
      fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x p) w :=
  (tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, E)) (φ p))).symm.trans
    ((Manifold.tangentCoordChange_mfderiv_apply I 𝓘(ℝ, E) hp hφ (y := φ p) (by simp) w).trans
      (by rw [extChartAt_model_space_eq_id]; rfl))

omit [FiniteDimensional ℝ E] in
/-- A map into the model whose within derivative read in a chart is invertible has invertible
`mfderiv`. -/
lemma Manifold.isInvertible_mfderiv_of_fderivWithin [IsManifold I 1 M] {φ : M → E} {x p : M}
    (hp : p ∈ (extChartAt I x).source) (hφ : MDifferentiableAt I 𝓘(ℝ, E) φ p)
    (hD : (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x p)).IsInvertible) : (mfderiv I 𝓘(ℝ, E) φ p).IsInvertible := by
  obtain ⟨e, he⟩ := hD
  exact Manifold.isInvertible_mfderiv_of_apply_eq I 𝓘(ℝ, E) hp
    (mem_extChartAt_source (I := 𝓘(ℝ, E)) (φ p)) fun w ↦
      (tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, E)) (φ p))).trans
        ((Manifold.mfderiv_tangentCoordChange_eq_fderivWithin I hp hφ w).trans
          (DFunLike.congr_fun he w).symm)

omit [FiniteDimensional ℝ E] in
/-- The chart reading of an open set is a neighbourhood within the model range of each of its
points. -/
lemma Manifold.extChartAt_target_inter_preimage_mem_nhdsWithin {x : M} {V : Set M}
    (hV : IsOpen V) {z : E} (hz : z ∈ (extChartAt I x).target)
    (hzV : (extChartAt I x).symm z ∈ V) :
    (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V ∈ 𝓝[range I] z := by
  rw [nhdsWithin_restrict'' _ (extChartAt_target_mem_nhdsWithin_of_mem hz),
    inter_eq_right.2 (extChartAt_target_subset_range x)]
  exact inter_mem self_mem_nhdsWithin
    (((continuousOn_extChartAt_symm x) z hz).preimage_mem_nhdsWithin (hV.mem_nhds hzV))

omit [FiniteDimensional ℝ E] in
/-- A map into the model, read in a chart, is differentiable within the model range at the reading
of a point of differentiability in the chart domain. -/
lemma Manifold.differentiableWithinAt_comp_extChartAt_symm [IsManifold I 1 M] {φ : M → E}
    {x p : M}
    (hp : p ∈ (extChartAt I x).source) (hφ : MDifferentiableAt I 𝓘(ℝ, E) φ p) :
    DifferentiableWithinAt ℝ (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x p) := by
  have h := ((mdifferentiableAt_iff_of_mem_source (by rwa [extChartAt_source] at hp)
    (by rw [chartAt_self_eq]; trivial : φ p ∈ (chartAt E (φ p)).source)).1 hφ).2
  rwa [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h

end Local

section Null

open Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- If the reading of `f` between the charts at `y` and `x` is antilipschitz on the reading of
`V`, then `V ∩ f ⁻¹' Z` is Haar-null in the chart at `y` whenever the reading of `Z` at `x` is null
for the `k`-dimensional Hausdorff measure, `k` the dimension at `y`. -/
lemma Manifold.addHaar_extChartAt_target_inter_inter_preimage_eq_zero {k : ℕ}
    (hk : finrank ℝ E = k) {f : M → N} {y : M} {x : N} {V : Set M}
    (hV : V ⊆ (extChartAt I y).source ∩ f ⁻¹' (extChartAt J x).source) {K : ℝ≥0}
    (hK : ∀ z ∈ (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V,
      ∀ z' ∈ (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V,
        dist z z' ≤ K * dist ((extChartAt J x ∘ f ∘ (extChartAt I y).symm) z)
          ((extChartAt J x ∘ f ∘ (extChartAt I y).symm) z'))
    {Z : Set N} (hZ : μH[k] (extChartAt J x '' (Z ∩ (extChartAt J x).source)) = 0) :
    Measure.addHaar ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' (V ∩ f ⁻¹' Z)) = 0 := by
  set r := (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' (V ∩ f ⁻¹' Z)
  have hr : r ⊆ (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V :=
    inter_subset_inter_right _ (preimage_mono inter_subset_left)
  have hA : AntilipschitzWith K (r.domRestrict (extChartAt J x ∘ f ∘ (extChartAt I y).symm)) :=
    AntilipschitzWith.of_le_mul_dist fun a b ↦ hK a (hr a.2) b (hr b.2)
  have himg : (extChartAt J x ∘ f ∘ (extChartAt I y).symm) '' r ⊆
      extChartAt J x '' (Z ∩ (extChartAt J x).source) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨f ((extChartAt I y).symm z), ⟨hz.2.2, (hV hz.2.1).2⟩, rfl⟩
  have h1 := hA.le_hausdorffMeasure_image (d := k) (Nat.cast_nonneg k) univ
  rw [image_univ, range_domRestrict, ← (isometry_subtype_coe (s := r)).hausdorffMeasure_image
    (Or.inl (Nat.cast_nonneg k)), Subtype.coe_image_univ] at h1
  have h0 : μH[k] r = 0 :=
    nonpos_iff_eq_zero.1 (h1.trans (by rw [measure_mono_null himg hZ, mul_zero]))
  have : (μH[k] : Measure E).IsAddHaarMeasure := by
    rw [← hk]
    infer_instance
  exact Measure.absolutelyContinuous_isAddHaarMeasure Measure.addHaar μH[k] h0

/-- For `f` `C¹` at every point of a Lindelöf set `S` and `Z ⊆ S` Haar-null in every chart, the
reading of `f '' Z` in every chart of the target is null for the `k`-dimensional Hausdorff measure,
`k` the dimension of the source. -/
lemma Manifold.hausdorffMeasure_extChartAt_image_eq_zero [IsManifold I 1 M] [IsManifold J 1 N]
    {k : ℕ} (hk : finrank ℝ E = k) {f : M → N} {S : Set M} (hS : IsLindelof S)
    (hf : ∀ y ∈ S, ContMDiffAt I J 1 f y) {Z : Set M} (hZS : Z ⊆ S)
    (hZ : ∀ y, Measure.addHaar ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' Z) = 0)
    (x : N) : μH[k] (extChartAt J x '' (f '' Z ∩ (extChartAt J x).source)) = 0 := by
  have hT : IsLindelof (Z ∩ f ⁻¹' (extChartAt J x).source) :=
    Manifold.isLindelof_of_subset I hS (inter_subset_left.trans hZS)
  have hV : ∀ y ∈ Z ∩ f ⁻¹' (extChartAt J x).source, ∃ V : Set M, IsOpen V ∧ y ∈ V ∧
      V ⊆ (extChartAt I y).source ∩ f ⁻¹' (extChartAt J x).source ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (extChartAt J x ∘ f ∘ (extChartAt I y).symm)
        ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V) := fun y hy ↦
    Manifold.exists_isOpen_lipschitzOnWith_extChartAt I J (hf y (hZS hy.1)) hy.2
  choose! V hVo hyV hVs K hK using hV
  obtain ⟨t, ht, htT, hTt⟩ := hT.elim_nhds_subcover V fun y hy ↦ (hVo y hy).mem_nhds (hyV y hy)
  have : (μH[k] : Measure E).IsAddHaarMeasure := by
    rw [← hk]
    infer_instance
  refine measure_mono_null (t := ⋃ y ∈ t, (extChartAt J x ∘ f ∘ (extChartAt I y).symm) ''
    ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' (V y ∩ Z))) ?_
    ((measure_biUnion_null_iff ht).2 fun y hy ↦ ?_)
  · rintro _ ⟨_, ⟨⟨p, hpZ, rfl⟩, hps⟩, rfl⟩
    obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (hTt ⟨hpZ, hps⟩)
    have hpsy := ((hVs y (htT y hy)) hpy).1
    refine mem_iUnion₂.2 ⟨y, hy, extChartAt I y p, ⟨(extChartAt I y).map_source hpsy, ?_⟩, ?_⟩
    · rw [mem_preimage, (extChartAt I y).left_inv hpsy]
      exact ⟨hpy, hpZ⟩
    · rw [comp_apply, comp_apply, (extChartAt I y).left_inv hpsy]
  · refine nonpos_iff_eq_zero.1 (((hK y (htT y hy)).mono (inter_subset_inter_right _
      (preimage_mono inter_subset_left))).hausdorffMeasure_image_le (Nat.cast_nonneg k)
        |>.trans ?_)
    rw [Measure.absolutelyContinuous_isAddHaarMeasure μH[k] Measure.addHaar
      (measure_mono_null (inter_subset_inter_right _ (preimage_mono inter_subset_right))
        (hZ y)), mul_zero]

/-- A set each point of which, in the domain of the chart at `x₀`, has a neighbourhood meeting it
in a set Haar-null in that chart, is Haar-null in that chart. -/
lemma Manifold.addHaar_extChartAt_target_inter_eq_zero_of_forall_mem_nhds {T : Set M} {x₀ : M}
    (hT : ∀ y ∈ T ∩ (extChartAt I x₀).source, ∃ V ∈ 𝓝 y, Measure.addHaar
      ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (V ∩ T)) = 0) :
    Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' T) = 0 := by
  choose! V hV hVT using hT
  obtain ⟨t, ht, htT, hTt⟩ := (Manifold.isLindelof_of_subset I
    (Manifold.isLindelof_extChartAt_source I x₀) inter_subset_right).elim_nhds_subcover V hV
  refine measure_mono_null (fun w hw ↦ ?_)
    ((measure_biUnion_null_iff ht).2 fun y hy ↦ hVT y (htT y hy))
  obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 (hTt ⟨hw.2, (extChartAt I x₀).map_target hw.1⟩)
  exact mem_iUnion₂.2 ⟨y, hy, hw.1, hwy, hw.2⟩

end Null
