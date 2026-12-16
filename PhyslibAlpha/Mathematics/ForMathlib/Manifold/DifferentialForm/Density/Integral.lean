/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Density.Chart

/-!
# Integration by chart partitions

A chart partition breaks a density integral into a sum of integrals on the model space.

## i. Overview

Refinement compares the sums for two partitions. This also handles matched chart pieces
under a change of variables.

## ii. Key results

* `Manifold.densityIntegral_eq_tsum`: every chart partition of the support computes the integral.
* `Manifold.densityIntegrable_add_and_densityIntegral_add`, `Manifold.densityIntegral_congr`,
  `Manifold.densityIntegral_eq_setIntegral`: additivity; chart-null sets do not count; a density
  supported in one chart integrates as its chart density.

## iii. Table of contents

- A. Chart sums and change of variables

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.1–10.4.
-/

/-!
## A. Chart sums and change of variables
-/

@[expose] public section

open Set MeasureTheory Module Function
open scoped Manifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- In the dimension of the manifold, every tangent space has a basis indexed by `Fin n`. -/
instance Manifold.nonempty_basis_tangentSpace [Fact (finrank ℝ E = n)] (x : M) :
    Nonempty (Basis (Fin n) ℝ (TangentSpace I x)) :=
  ⟨finBasisOfFinrankEq ℝ E Fact.out⟩

/-- The zero density integrates to `0`. -/
lemma Manifold.densityIntegral_zero [IsManifold I 1 M] [Fact (finrank ℝ E = n)] :
    Manifold.densityIntegral I (0 : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) =
      0 := by
  unfold Manifold.densityIntegral
  split_ifs
  · simp only [Manifold.chartDensity, Pi.zero_apply, Module.Density.coe_zero, integral_zero,
      tsum_zero]
  · rfl

/-- Without a complete value space every density integrates to `0`: the chart integrals are
Bochner's junk value. -/
lemma Manifold.densityIntegral_of_not_completeSpace [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] (hW : ¬CompleteSpace W)
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) :
    Manifold.densityIntegral I ρ = 0 := by
  unfold Manifold.densityIntegral
  split_ifs
  · simp [integral_of_not_completeSpace hW]
  · rfl

omit [NormedSpace ℝ W] in
/-- On an empty manifold every density is integrable: the empty partition. -/
lemma Manifold.densityIntegrable_of_isEmpty [Module ℝ W] [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] [IsEmpty M]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) :
    Manifold.DensityIntegrable I ρ :=
  ⟨(∅, fun _ ↦ ∅), ⟨countable_empty, fun x _ ↦ isEmptyElim x, fun x _ ↦ isEmptyElim x,
    pairwiseDisjoint_empty, fun x₀ ↦ isEmptyElim x₀⟩, fun x _ ↦ isEmptyElim x, summable_empty⟩

/-- On an empty manifold every density integrates to `0`. -/
lemma Manifold.densityIntegral_of_isEmpty [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    [IsEmpty M] (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) :
    Manifold.densityIntegral I ρ = 0 := by
  unfold Manifold.densityIntegral
  split_ifs
  · exact tsum_empty
  · rfl

omit [NormedSpace ℝ W] in
/-- The zero density is integrable: the empty partition. -/
lemma Manifold.densityIntegrable_zero [Module ℝ W] [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] :
    Manifold.DensityIntegrable I (0 : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) :=
  ⟨(∅, fun _ ↦ ∅), ⟨countable_empty, fun _ h ↦ h.elim, fun _ h ↦ h.elim,
    pairwiseDisjoint_empty, fun x₀ ↦ by simp⟩, fun _ h ↦ h.elim, summable_empty⟩

/-- A set covered by countably many open sets `U x`, each inside the chart domain at `x`, and
measurable in each of those charts, is the disjoint union of pieces `P x ⊆ U x`. -/
lemma Manifold.exists_isChartPartition_of_subset {t S : Set M} {U : M → Set M}
    (ht : t.Countable) (hUo : ∀ x ∈ t, IsOpen (U x))
    (hUs : ∀ x ∈ t, U x ⊆ (extChartAt I x).source) (hS : S ⊆ ⋃ x ∈ t, U x)
    (hm : ∀ x ∈ t, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' S)) :
    ∃ P : M → Set M, Manifold.IsChartPartition I t P S ∧ ⋃ x ∈ t, P x = S ∧
      ∀ x ∈ t, P x ⊆ U x := by
  obtain ⟨ν, hν⟩ := countable_iff_exists_injOn.1 ht
  have hU : ⋃ x ∈ t, ((U x ∩ S) \ ⋃ x' ∈ t, ⋃ (_ : ν x' < ν x), U x') = S := by
    refine Subset.antisymm (iUnion₂_subset fun _ _ _ hz ↦ hz.1.2) fun z hz ↦ ?_
    obtain ⟨x₀, hx₀, hzx₀⟩ := mem_iUnion₂.1 (hS hz)
    obtain ⟨hmt, hms⟩ := Function.argminOn_mem ν {x | x ∈ t ∧ z ∈ U x}
      (⟨x₀, hx₀, hzx₀⟩ : ∃ x, x ∈ t ∧ z ∈ U x)
    refine mem_iUnion₂.2 ⟨_, hmt, ⟨hms, hz⟩, fun hU ↦ ?_⟩
    obtain ⟨x', hx', hU'⟩ := mem_iUnion₂.1 hU
    obtain ⟨hlt, hzx'⟩ := mem_iUnion.1 hU'
    exact Function.not_lt_argminOn ν {x | x ∈ t ∧ z ∈ U x} ⟨hx', hzx'⟩ hlt
  refine ⟨fun x ↦ ((U x ∩ S) \ ⋃ x' ∈ t, ⋃ (_ : ν x' < ν x), U x'),
    ⟨ht, fun x hx ↦ ?_, fun x hx _ hz ↦ hUs x hx hz.1.1, fun x hx x' hx' hne ↦ ?_, fun x₀ ↦ ?_⟩,
    hU, fun _ _ _ hz ↦ hz.1.1⟩
  · rw [preimage_sdiff, inter_sdiff_distrib_left, preimage_inter, inter_inter_distrib_left]
    exact (((hUo x hx).measurableSet_extChartAt_target_inter I x).inter (hm x hx)).diff
      ((isOpen_biUnion fun x' hx' ↦ isOpen_iUnion fun _ ↦
        hUo x' hx').measurableSet_extChartAt_target_inter I x)
  · rcases (hν.ne hx hx' hne).lt_or_gt with h | h
    · exact disjoint_left.2 fun z hz hz' ↦ hz'.2 (mem_iUnion₂.2 ⟨x, hx, mem_iUnion.2 ⟨h, hz.1.1⟩⟩)
    · exact disjoint_left.2 fun z hz hz' ↦ hz.2 (mem_iUnion₂.2 ⟨x', hx', mem_iUnion.2 ⟨h, hz'.1.1⟩⟩)
  · rw [hU, Set.sdiff_self, preimage_empty, inter_empty, measure_empty]

/-- A set covered by countably many chart domains and measurable in each of their charts is the
disjoint union of pieces, one inside each chart domain. -/
lemma Manifold.exists_isChartPartition {t S : Set M} (ht : t.Countable)
    (hS : S ⊆ ⋃ x ∈ t, (extChartAt I x).source)
    (hm : ∀ x ∈ t, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' S)) :
    ∃ P : M → Set M, Manifold.IsChartPartition I t P S ∧ ⋃ x ∈ t, P x = S := by
  obtain ⟨P, hP, hU, -⟩ := Manifold.exists_isChartPartition_of_subset I ht
    (fun x _ ↦ isOpen_extChartAt_source x) (fun _ _ ↦ subset_rfl) hS hm
  exact ⟨P, hP, hU⟩

/-- A chart partition of `S` is one of every set inside `S` up to a chart-null set `N`. -/
lemma Manifold.IsChartPartition.mono {s : Set M} {P : M → Set M} {S S' N : Set M}
    (hP : Manifold.IsChartPartition I s P S) (hS : S' ⊆ S ∪ N)
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0) :
    Manifold.IsChartPartition I s P S' :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, fun x₀ ↦ measure_mono_null
    (fun _ ⟨hw, hwS, hwP⟩ ↦ (hS hwS).elim (fun h ↦ Or.inl ⟨hw, h, hwP⟩) fun h ↦ Or.inr ⟨hw, h⟩)
    (measure_union_null (hP.2.2.2.2 x₀) (hN x₀))⟩

/-- A set inside the chart at `a`, measurable in that chart, is measurable in every chart. -/
lemma Manifold.measurableSet_extChartAt_target_inter [IsManifold I 1 M] {a : M} {B : Set M}
    (hB : B ⊆ (extChartAt I a).source)
    (hm : MeasurableSet ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' B)) (b : M) :
    MeasurableSet ((extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' B) := by
  have hBb : (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' B =
      (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' (B ∩ (extChartAt I b).source) :=
    ext fun y ↦ ⟨fun h ↦ ⟨h.1, h.2, (extChartAt I b).map_target h.1⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
  have hs : MeasurableSet ((extChartAt I a).target ∩
      (extChartAt I a).symm ⁻¹' (B ∩ (extChartAt I b).source)) := by
    rw [preimage_inter, inter_inter_distrib_left]
    exact hm.inter ((isOpen_extChartAt_source b).measurableSet_extChartAt_target_inter I a)
  rw [hBb, ← Manifold.image_extChartAt_comp_symm I (a := a) (b := b)
    fun z (hz : z ∈ B ∩ (extChartAt I b).source) ↦ ⟨hB hz.1, hz.2⟩]
  exact measurable_image_of_fderivWithin hs
    (fun y hy ↦ (Manifold.hasFDerivWithinAt_extChartAt_comp_symm I (a := a) (b := b)
      ⟨hy.1, hy.2.2⟩).mono
      (inter_subset_left.trans (extChartAt_target_subset_range a)))
    ((Manifold.injOn_extChartAt_comp_symm I a b).mono
      (inter_subset_inter_right _ (preimage_mono inter_subset_right)))

omit [MeasurableSpace E] [BorelSpace E] in
/-- At a point of both chart domains, the chart density at `b` times `|det|` of the transition
from `a` to `b` is the chart density at `a`. -/
lemma Manifold.abs_det_smul_chartDensity [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {a b z : M}
    (hz : z ∈ (extChartAt I a).source ∩ (extChartAt I b).source) :
    |(tangentCoordChange I a b z).det| • Manifold.chartDensity I ρ b (extChartAt I b z) =
      Manifold.chartDensity I ρ a (extChartAt I a z) := by
  have key : ⇑((tangentCoordChange I b z z).comp
        ((tangentCoordChange I a b z).comp (tangentCoordChange I z b z))) ∘
      (⇑(tangentCoordChange I b z z) ∘ ⇑(finBasisOfFinrankEq ℝ E
        (Fact.out : finrank ℝ E = n))) = ⇑(tangentCoordChange I a z z) ∘
      ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) := by
    funext i
    simp only [comp_apply, ContinuousLinearMap.comp_apply,
      tangentCoordChange_comp ⟨⟨hz.2, mem_extChartAt_source z⟩, hz.2⟩,
      tangentCoordChange_self hz.2,
      tangentCoordChange_comp ⟨⟨hz.1, hz.2⟩, mem_extChartAt_source z⟩]
  unfold Manifold.chartDensity
  rw [(extChartAt I a).left_inv hz.1, (extChartAt I b).left_inv hz.2,
    ← Manifold.det_tangentCoordChange_conj I hz.2]
  exact ((ρ z).map_comp_continuousLinearMap _ _).symm.trans (congrArg (ρ z) key)

/-- A set inside two chart domains, measurable in the chart at `a`, has the same chart integral
at `a` and at `b` (`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`). -/
lemma Manifold.setIntegral_chartDensity_eq [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {a b : M} {A : Set M}
    (hA : A ⊆ (extChartAt I a).source ∩ (extChartAt I b).source)
    (hm : MeasurableSet ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' A)) :
    ∫ y in (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' A,
        Manifold.chartDensity I ρ b y ∂μ =
      ∫ y in (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' A,
        Manifold.chartDensity I ρ a y ∂μ := by
  rw [← Manifold.image_extChartAt_comp_symm I hA,
    integral_image_eq_integral_abs_det_fderiv_smul μ hm
      (fun y hy ↦ (Manifold.hasFDerivWithinAt_extChartAt_comp_symm I (a := a) (b := b)
        ⟨hy.1, (hA hy.2).2⟩).mono
        (inter_subset_left.trans (extChartAt_target_subset_range a)))
      ((Manifold.injOn_extChartAt_comp_symm I a b).mono
        (inter_subset_inter_right _ (preimage_mono fun _ hz ↦ (hA hz).2)))]
  refine setIntegral_congr_fun hm fun y hy ↦ ?_
  simpa only [comp_apply, (extChartAt I a).right_inv hy.1] using
    Manifold.abs_det_smul_chartDensity I (hA hy.2)

/-- Integrability of a chart density on a set inside two chart domains, measurable in the chart
at `a`, does not depend on the chart. -/
lemma Manifold.integrableOn_chartDensity_iff [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {a b : M} {A : Set M}
    (hA : A ⊆ (extChartAt I a).source ∩ (extChartAt I b).source)
    (hm : MeasurableSet ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' A)) :
    IntegrableOn (Manifold.chartDensity I ρ b)
        ((extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' A) μ ↔
      IntegrableOn (Manifold.chartDensity I ρ a)
        ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' A) μ := by
  rw [← Manifold.image_extChartAt_comp_symm I hA,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hm
      (fun y hy ↦ (Manifold.hasFDerivWithinAt_extChartAt_comp_symm I (a := a) (b := b)
        ⟨hy.1, (hA hy.2).2⟩).mono
        (inter_subset_left.trans (extChartAt_target_subset_range a)))
      ((Manifold.injOn_extChartAt_comp_symm I a b).mono
        (inter_subset_inter_right _ (preimage_mono fun _ hz ↦ (hA hz).2)))]
  refine integrableOn_congr_fun (fun y hy ↦ ?_) hm
  simpa only [comp_apply, (extChartAt I a).right_inv hy.1] using
    Manifold.abs_det_smul_chartDensity I (hA hy.2)

/-- A density, integrable over one chart partition of its support with
summable norms, has integrable chart density on the whole domain of every chart. -/
lemma Manifold.integrableOn_chartDensity_target [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {s₀ : Set M}
    {P₀ : M → Set M} (hP₀ : Manifold.IsChartPartition I s₀ P₀ {x | ρ x ≠ 0})
    (hint : ∀ x ∈ s₀, IntegrableOn (Manifold.chartDensity I ρ x)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P₀ x) μ)
    (hsum : Summable fun x : s₀ ↦ ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' P₀ x, ‖Manifold.chartDensity I ρ x y‖ ∂μ) (a : M) :
    IntegrableOn (Manifold.chartDensity I ρ a) (extChartAt I a).target μ := by
  have : Countable s₀ := hP₀.1.to_subtype
  have hA : ∀ x₀ : s₀, (extChartAt I a).source ∩ P₀ x₀ ⊆
      (extChartAt I (x₀ : M)).source ∩ (extChartAt I a).source :=
    fun x₀ _ hz ↦ ⟨hP₀.2.2.1 x₀ x₀.2 hz.2, hz.1⟩
  have hm : ∀ x₀ : s₀, MeasurableSet ((extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' ((extChartAt I a).source ∩ P₀ x₀)) := fun x₀ ↦ by
    rw [preimage_inter, inter_inter_distrib_left]
    exact ((isOpen_extChartAt_source a).measurableSet_extChartAt_target_inter I x₀).inter
      (hP₀.2.1 x₀ x₀.2)
  have ht : (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' (extChartAt I a).source =
      (extChartAt I a).target :=
    inter_eq_left.2 fun _ hy ↦ (extChartAt I a).map_target hy
  rw [← ht]
  refine IntegrableOn.of_ae_sdiff_eq_zero (integrableOn_iUnion_of_summable_integral_norm
    (fun x₀ ↦ (Manifold.integrableOn_chartDensity_iff I μ (hA x₀) (hm x₀)).2
      ((hint x₀ x₀.2).mono_set (inter_subset_inter_right _ (preimage_mono inter_subset_right))))
    (hsum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun x₀ ↦
      (Manifold.setIntegral_chartDensity_eq I μ (ρ := fun x ↦ (ρ x).normDensity) (hA x₀)
        (hm x₀)).trans_le (setIntegral_mono_set (hint x₀ x₀.2).norm
          (Filter.Eventually.of_forall fun y ↦ norm_nonneg (Manifold.chartDensity I ρ x₀ y))
          (Filter.EventuallySubset.of_subset (inter_subset_inter_right _
            (preimage_mono inter_subset_right))))))
    ((isOpen_extChartAt_source a).measurableSet_extChartAt_target_inter I a).nullMeasurableSet ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (Measure.absolutelyContinuous_isAddHaarMeasure μ Measure.addHaar (hP₀.2.2.2.2 a))]
    with y hy hyd
  by_contra hne
  refine hy ⟨hyd.1.1, Classical.byContradiction fun hn ↦ hne (DFunLike.congr_fun (not_not.1 hn) _),
    fun hU ↦ hyd.2 ?_⟩
  obtain ⟨x₀, hx₀, hw⟩ := mem_iUnion₂.1 hU
  exact mem_iUnion.2 ⟨⟨x₀, hx₀⟩, hyd.1.1, hyd.1.2, hw⟩

/-- Over a set `B` measurable in the chart at `a`, the chart integral is the sum over the pieces
of a chart partition of a set off which the density vanishes, once the chart density is
integrable on their union. -/
lemma Manifold.hasSum_setIntegral_chartDensity [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {A : Set M} (hρA : ∀ x ∉ A, ∀ b, ρ x b = 0) {s : Set M} {P : M → Set M}
    (hP : Manifold.IsChartPartition I s P A) (a : M) {B : Set M}
    (hB : MeasurableSet ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' B))
    (hi : IntegrableOn (Manifold.chartDensity I ρ a)
      (⋃ x : s, (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' (B ∩ P x)) μ) :
    HasSum (fun x : s ↦ ∫ y in (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' (B ∩ P x),
        Manifold.chartDensity I ρ a y ∂μ)
      (∫ y in (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' B,
        Manifold.chartDensity I ρ a y ∂μ) := by
  have : Countable s := hP.1.to_subtype
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hB.nullMeasurableSet
    (iUnion_subset fun x ↦ inter_subset_inter_right _ (preimage_mono inter_subset_left))]
  · refine hasSum_integral_iUnion (fun x ↦ ?_) (fun x x' hxx' ↦ ?_) hi
    · rw [preimage_inter, inter_inter_distrib_left]
      exact hB.inter (Manifold.measurableSet_extChartAt_target_inter I (hP.2.2.1 x x.2)
        (hP.2.1 x x.2) a)
    · exact (((hP.2.2.2.1 x.2 x'.2 (Subtype.coe_injective.ne hxx')).mono inter_subset_right
        inter_subset_right).preimage _).mono inter_subset_right inter_subset_right
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (Measure.absolutelyContinuous_isAddHaarMeasure μ Measure.addHaar (hP.2.2.2.2 a))]
      with y hy hyd
    by_contra hne
    refine hy ⟨hyd.1.1, Classical.byContradiction fun hA ↦ hne (hρA _ hA _), fun hU ↦ hyd.2 ?_⟩
    obtain ⟨x, hx, hPx⟩ := mem_iUnion₂.1 hU
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hyd.1.1, hyd.1.2, hPx⟩

/-- For a density, a chart partition of the support with integrable pieces
and summable norms gives the same sum of chart integrals as every other chart partition of the
support. No completeness of `W` is asked: without it every Bochner integral vanishes. -/
lemma Manifold.tsum_setIntegral_chartDensity_eq [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {s₀ s : Set M}
    {P₀ P : M → Set M} (hP₀ : Manifold.IsChartPartition I s₀ P₀ {x | ρ x ≠ 0})
    (hint : ∀ x ∈ s₀, IntegrableOn (Manifold.chartDensity I ρ x)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P₀ x) μ)
    (hsum : Summable fun x : s₀ ↦ ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' P₀ x, ‖Manifold.chartDensity I ρ x y‖ ∂μ)
    (hP : Manifold.IsChartPartition I s P {x | ρ x ≠ 0}) :
    ∑' x : s, ∫ y in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' P x,
        Manifold.chartDensity I ρ x y ∂μ =
      ∑' x : s₀, ∫ y in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' P₀ x,
        Manifold.chartDensity I ρ x y ∂μ := by
  by_cases hW : CompleteSpace W
  swap
  · simp [integral_of_not_completeSpace hW]
  have : Countable s₀ := hP₀.1.to_subtype
  have hρ0 : ∀ x ∉ {x | ρ x ≠ 0}, ∀ b, ρ x b = 0 := fun x hx b ↦ by
    rw [not_not.1 hx]
    rfl
  have hρ0n : ∀ x ∉ {x | ρ x ≠ 0}, ∀ b, ‖ρ x b‖ = 0 := fun x hx b ↦ by
    rw [hρ0 x hx b, norm_zero]
  have hA : ∀ (x : s) (x₀ : s₀), P x ∩ P₀ x₀ ⊆
      (extChartAt I (x₀ : M)).source ∩ (extChartAt I (x : M)).source :=
    fun x x₀ z hz ↦ ⟨hP₀.2.2.1 x₀ x₀.2 hz.2, hP.2.2.1 x x.2 hz.1⟩
  have hm : ∀ (x : s) (x₀ : s₀), MeasurableSet ((extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P x ∩ P₀ x₀)) := fun x x₀ ↦ by
    rw [preimage_inter, inter_inter_distrib_left]
    exact (Manifold.measurableSet_extChartAt_target_inter I (hP.2.2.1 x x.2) (hP.2.1 x x.2)
      x₀).inter (hP₀.2.1 x₀ x₀.2)
  have h1 : ∀ x₀ : s₀, HasSum (fun x : s ↦ ∫ y in (extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), ‖Manifold.chartDensity I ρ x₀ y‖ ∂μ)
      (∫ y in (extChartAt I (x₀ : M)).target ∩ (extChartAt I (x₀ : M)).symm ⁻¹' P₀ x₀,
        ‖Manifold.chartDensity I ρ x₀ y‖ ∂μ) := fun x₀ ↦
    Manifold.hasSum_setIntegral_chartDensity I μ (ρ := fun x ↦ (ρ x).normDensity) hρ0n hP x₀
      (hP₀.2.1 x₀ x₀.2) (IntegrableOn.mono_set (hint x₀ x₀.2).norm
        (iUnion_subset fun _ ↦ inter_subset_inter_right _ (preimage_mono inter_subset_left)))
  have h2 : ∀ x₀ : s₀, HasSum (fun x : s ↦ ∫ y in (extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), Manifold.chartDensity I ρ x₀ y ∂μ)
      (∫ y in (extChartAt I (x₀ : M)).target ∩ (extChartAt I (x₀ : M)).symm ⁻¹' P₀ x₀,
        Manifold.chartDensity I ρ x₀ y ∂μ) := fun x₀ ↦
    Manifold.hasSum_setIntegral_chartDensity I μ hρ0 hP x₀ (hP₀.2.1 x₀ x₀.2)
      ((hint x₀ x₀.2).mono_set
        (iUnion_subset fun _ ↦ inter_subset_inter_right _ (preimage_mono inter_subset_left)))
  have hG : Summable (uncurry fun (x : s) (x₀ : s₀) ↦ ∫ y in (extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), ‖Manifold.chartDensity I ρ x₀ y‖ ∂μ) :=
    ((summable_prod_of_nonneg (f := fun q : s₀ × s ↦ ∫ y in (extChartAt I (q.1 : M)).target ∩
      (extChartAt I (q.1 : M)).symm ⁻¹' (P₀ q.1 ∩ P q.2), ‖Manifold.chartDensity I ρ q.1 y‖ ∂μ)
      fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun x₀ ↦ (h1 x₀).summable, by simpa only [(h1 _).tsum_eq] using hsum⟩).prod_symm
  have hF : Summable (uncurry fun (x : s) (x₀ : s₀) ↦ ∫ y in (extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), Manifold.chartDensity I ρ x₀ y ∂μ) :=
    hG.of_norm_bounded fun _ ↦ norm_integral_le_integral_norm _
  have h3 : ∀ x : s, HasSum (fun x₀ : s₀ ↦ ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' (P x ∩ P₀ x₀), Manifold.chartDensity I ρ x y ∂μ)
      (∫ y in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' P x,
        Manifold.chartDensity I ρ x y ∂μ) := fun x ↦
    Manifold.hasSum_setIntegral_chartDensity I μ hρ0 hP₀ x (hP.2.1 x x.2)
      (integrableOn_iUnion_of_summable_integral_norm
        (fun x₀ ↦ (Manifold.integrableOn_chartDensity_iff I μ (hA x x₀) (hm x x₀)).2
          ((hint x₀ x₀.2).mono_set (inter_subset_inter_right _
            (preimage_mono inter_subset_right))))
        ((hG.prod_factor x).congr fun x₀ ↦ by
          simp only [uncurry_apply_pair]
          rw [inter_comm (P₀ _)]
          exact (Manifold.setIntegral_chartDensity_eq I μ (ρ := fun x ↦ (ρ x).normDensity)
            (hA x x₀) (hm x x₀)).symm))
  calc ∑' x : s, ∫ y in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' P x,
        Manifold.chartDensity I ρ x y ∂μ
      = ∑' (x : s) (x₀ : s₀), ∫ y in (extChartAt I (x : M)).target ∩
          (extChartAt I (x : M)).symm ⁻¹' (P x ∩ P₀ x₀), Manifold.chartDensity I ρ x y ∂μ :=
        tsum_congr fun x ↦ (h3 x).tsum_eq.symm
    _ = ∑' (x : s) (x₀ : s₀), ∫ y in (extChartAt I (x₀ : M)).target ∩
          (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), Manifold.chartDensity I ρ x₀ y ∂μ :=
        tsum_congr fun x ↦ tsum_congr fun x₀ ↦ by
          rw [inter_comm (P₀ _)]
          exact Manifold.setIntegral_chartDensity_eq I μ (hA x x₀) (hm x x₀)
    _ = ∑' (x₀ : s₀) (x : s), ∫ y in (extChartAt I (x₀ : M)).target ∩
          (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), Manifold.chartDensity I ρ x₀ y ∂μ :=
        hF.tsum_comm.symm
    _ = _ := tsum_congr fun x₀ ↦ (h2 x₀).tsum_eq

/-- For an integrable density, every chart partition of the support computes
the integral. -/
lemma Manifold.densityIntegral_eq_tsum [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ) {s : Set M} {P : M → Set M}
    (hP : Manifold.IsChartPartition I s P {x | ρ x ≠ 0}) :
    Manifold.densityIntegral I ρ = ∑' x : s, ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' P x, Manifold.chartDensity I ρ x y
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  unfold Manifold.densityIntegral
  rw [dite_eq_left hi]
  exact (Manifold.tsum_setIntegral_chartDensity_eq I _ hi.choose_spec.1 hi.choose_spec.2.1
    hi.choose_spec.2.2 hP).symm

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- Densities agreeing off a chart-null set have almost everywhere equal chart densities on every
chart domain. -/
lemma Manifold.ae_chartDensity_eq [Zero W] [SMul ℝ W] [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (h : ∀ x ∉ N, ρ x = ρ' x) (x₀ : M) :
    ∀ᵐ w ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar,
      w ∈ (extChartAt I x₀).target →
        Manifold.chartDensity I ρ x₀ w = Manifold.chartDensity I ρ' x₀ w := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Measure.absolutelyContinuous_isAddHaarMeasure
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar Measure.addHaar (hN x₀))]
    with w hw hwt
  unfold Manifold.chartDensity
  rw [h _ fun hwN ↦ hw ⟨hwt, hwN⟩]

omit [NormedSpace ℝ W] in
/-- A density agreeing with an integrable one off a set Haar-null in every chart is integrable. -/
lemma Manifold.DensityIntegrable.congr [Module ℝ W] [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ)
    {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (h : ∀ x ∉ N, ρ x = ρ' x) : Manifold.DensityIntegrable I ρ' := by
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := hi
  exact ⟨(s, P), hP.mono I (fun x hx ↦ (em (x ∈ N)).elim Or.inr fun hxN ↦
      Or.inl fun h0 ↦ hx ((h x hxN).symm.trans h0)) hN,
    fun x hx ↦ (hint x hx).congr_fun_ae ((ae_restrict_iff' (hP.2.1 x hx)).2
      ((Manifold.ae_chartDensity_eq I hN h x).mono fun w hw hwQ ↦ hw hwQ.1)),
    hsum.congr fun x ↦ setIntegral_congr_ae (hP.2.1 x x.2)
      ((Manifold.ae_chartDensity_eq I hN h x).mono fun w hw hwQ ↦ by rw [hw hwQ.1])⟩

omit [NormedSpace ℝ W] in
/-- Integrability of densities agreeing off a chart-null set is the same. -/
lemma Manifold.densityIntegrable_congr [Module ℝ W] [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (h : ∀ x ∉ N, ρ x = ρ' x) :
    Manifold.DensityIntegrable I ρ ↔ Manifold.DensityIntegrable I ρ' :=
  ⟨fun hi ↦ hi.congr I hN h, fun hi ↦ hi.congr I hN fun x hx ↦ (h x hx).symm⟩

/-- Densities agreeing off a set Haar-null in every chart have the same integral. -/
lemma Manifold.densityIntegral_congr [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (h : ∀ x ∉ N, ρ x = ρ' x) :
    Manifold.densityIntegral I ρ = Manifold.densityIntegral I ρ' := by
  by_cases hi : Manifold.DensityIntegrable I ρ'
  · have hP : Manifold.IsChartPartition I hi.choose.1 hi.choose.2 {x | ρ x ≠ 0} :=
      hi.choose_spec.1.mono I (fun x hx ↦ (em (x ∈ N)).elim Or.inr fun hxN ↦
        Or.inl fun h0 ↦ hx ((h x hxN).trans h0)) hN
    rw [Manifold.densityIntegral_eq_tsum I (hi.congr I hN fun x hx ↦ (h x hx).symm) hP,
      Manifold.densityIntegral, dite_eq_left hi]
    exact tsum_congr fun x ↦ setIntegral_congr_ae (hi.choose_spec.1.2.1 x x.2)
      ((Manifold.ae_chartDensity_eq I hN h x).mono fun w hw hwQ ↦ hw hwQ.1)
  · rw [Manifold.densityIntegral, Manifold.densityIntegral, dite_eq_right hi,
      dite_eq_right fun hi' ↦ hi (hi'.congr I hN h)]

/-- A density is integrable iff it is integrable on the pieces of any one
chart partition of its support, with summable norms. -/
lemma Manifold.densityIntegrable_iff [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {s : Set M} {P : M → Set M}
    (hP : Manifold.IsChartPartition I s P {x | ρ x ≠ 0}) :
    Manifold.DensityIntegrable I ρ ↔
      (∀ x ∈ s, IntegrableOn (Manifold.chartDensity I ρ x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) ∧
      Summable fun x : s ↦ ∫ y in (extChartAt I (x : M)).target ∩
        (extChartAt I (x : M)).symm ⁻¹' P x, ‖Manifold.chartDensity I ρ x y‖
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  refine ⟨fun hd ↦ ?_, fun h ↦ ⟨(s, P), hP, h.1, h.2⟩⟩
  obtain ⟨hP₀, hint, hsum⟩ := hd.choose_spec
  set s₀ := hd.choose.1
  set P₀ := hd.choose.2
  set μ := (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
  refine ⟨fun x _ ↦ (Manifold.integrableOn_chartDensity_target I μ hP₀ hint hsum x).mono_set
    inter_subset_left, ?_⟩
  have : Countable s₀ := hP₀.1.to_subtype
  have hρ0n : ∀ x ∉ {x | ρ x ≠ 0}, ∀ b, ‖ρ x b‖ = 0 := fun x hx b ↦ by
    rw [not_not.1 hx]
    exact norm_zero
  have hA : ∀ (x : s) (x₀ : s₀), P x ∩ P₀ x₀ ⊆
      (extChartAt I (x₀ : M)).source ∩ (extChartAt I (x : M)).source :=
    fun x x₀ z hz ↦ ⟨hP₀.2.2.1 x₀ x₀.2 hz.2, hP.2.2.1 x x.2 hz.1⟩
  have hm : ∀ (x : s) (x₀ : s₀), MeasurableSet ((extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P x ∩ P₀ x₀)) := fun x x₀ ↦ by
    rw [preimage_inter, inter_inter_distrib_left]
    exact (Manifold.measurableSet_extChartAt_target_inter I (hP.2.2.1 x x.2) (hP.2.1 x x.2)
      x₀).inter (hP₀.2.1 x₀ x₀.2)
  have h1 : ∀ x₀ : s₀, HasSum (fun x : s ↦ ∫ y in (extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), ‖Manifold.chartDensity I ρ x₀ y‖ ∂μ)
      (∫ y in (extChartAt I (x₀ : M)).target ∩ (extChartAt I (x₀ : M)).symm ⁻¹' P₀ x₀,
        ‖Manifold.chartDensity I ρ x₀ y‖ ∂μ) := fun x₀ ↦
    Manifold.hasSum_setIntegral_chartDensity I μ (ρ := fun x ↦ (ρ x).normDensity) hρ0n hP x₀
      (hP₀.2.1 x₀ x₀.2) (IntegrableOn.mono_set (hint x₀ x₀.2).norm
        (iUnion_subset fun _ ↦ inter_subset_inter_right _ (preimage_mono inter_subset_left)))
  have hG : Summable (uncurry fun (x : s) (x₀ : s₀) ↦ ∫ y in (extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), ‖Manifold.chartDensity I ρ x₀ y‖ ∂μ) :=
    ((summable_prod_of_nonneg (f := fun q : s₀ × s ↦ ∫ y in (extChartAt I (q.1 : M)).target ∩
      (extChartAt I (q.1 : M)).symm ⁻¹' (P₀ q.1 ∩ P q.2), ‖Manifold.chartDensity I ρ q.1 y‖ ∂μ)
      fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun x₀ ↦ (h1 x₀).summable, by simpa only [(h1 _).tsum_eq] using hsum⟩).prod_symm
  have hrow : ∀ x : s, (fun x₀ : s₀ ↦ ∫ y in (extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), ‖Manifold.chartDensity I ρ x₀ y‖ ∂μ) =
      fun x₀ : s₀ ↦ ∫ y in (extChartAt I (x : M)).target ∩
        (extChartAt I (x : M)).symm ⁻¹' (P x ∩ P₀ x₀), ‖Manifold.chartDensity I ρ x y‖ ∂μ :=
    fun x ↦ funext fun x₀ ↦ by
      rw [inter_comm (P₀ _)]
      exact (Manifold.setIntegral_chartDensity_eq I μ (ρ := fun x ↦ (ρ x).normDensity)
        (hA x x₀) (hm x x₀)).symm
  have h3 : ∀ x : s, HasSum (fun x₀ : s₀ ↦ ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' (P x ∩ P₀ x₀), ‖Manifold.chartDensity I ρ x y‖ ∂μ)
      (∫ y in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' P x,
        ‖Manifold.chartDensity I ρ x y‖ ∂μ) := fun x ↦
    Manifold.hasSum_setIntegral_chartDensity I μ (ρ := fun x ↦ (ρ x).normDensity) hρ0n hP₀ x
      (hP.2.1 x x.2) (integrableOn_iUnion_of_summable_integral_norm
        (fun x₀ ↦ (Manifold.integrableOn_chartDensity_iff I μ (hA x x₀) (hm x x₀)).2
          ((hint x₀ x₀.2).mono_set (inter_subset_inter_right _
            (preimage_mono inter_subset_right))))
        ((hG.prod_factor x).congr fun x₀ ↦ congrFun (hrow x) x₀)).norm
  exact (hG.prod).congr fun x ↦ by
    simp only [uncurry_apply_pair]
    rw [hrow x]
    exact (h3 x).tsum_eq

/-- The sum of two integrable densities is integrable, with the sum of the
integrals. -/
lemma Manifold.densityIntegrable_add_and_densityIntegral_add [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ₁ ρ₂ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (h₁ : Manifold.DensityIntegrable I ρ₁) (h₂ : Manifold.DensityIntegrable I ρ₂) :
    Manifold.DensityIntegrable I (ρ₁ + ρ₂) ∧
      Manifold.densityIntegral I (ρ₁ + ρ₂) =
        Manifold.densityIntegral I ρ₁ + Manifold.densityIntegral I ρ₂ := by
  obtain ⟨⟨s₁, P₁⟩, hP₁, -, -⟩ := id h₁
  obtain ⟨⟨s₂, P₂⟩, hP₂, -, -⟩ := id h₂
  have hm : ∀ x, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹'
      ((⋃ y ∈ s₁, P₁ y) ∪ ⋃ y ∈ s₂, P₂ y)) := fun x ↦ by
    rw [preimage_union, inter_union_distrib_left, preimage_iUnion₂, preimage_iUnion₂,
      inter_iUnion₂, inter_iUnion₂]
    exact (MeasurableSet.biUnion hP₁.1 fun y hy ↦ Manifold.measurableSet_extChartAt_target_inter
      I (hP₁.2.2.1 y hy) (hP₁.2.1 y hy) x).union
      (MeasurableSet.biUnion hP₂.1 fun y hy ↦ Manifold.measurableSet_extChartAt_target_inter I
        (hP₂.2.2.1 y hy) (hP₂.2.1 y hy) x)
  obtain ⟨Q, hQ, -⟩ := Manifold.exists_isChartPartition I (hP₁.1.union hP₂.1)
    (union_subset
      (iUnion₂_subset fun y hy ↦ (hP₁.2.2.1 y hy).trans
        (subset_biUnion_of_mem (u := fun x ↦ (extChartAt I x).source) (Or.inl hy)))
      (iUnion₂_subset fun y hy ↦ (hP₂.2.2.1 y hy).trans
        (subset_biUnion_of_mem (u := fun x ↦ (extChartAt I x).source) (Or.inr hy))))
    fun x _ ↦ hm x
  have hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹'
      (({x | ρ₁ x ≠ 0} \ ⋃ y ∈ s₁, P₁ y) ∪ ({x | ρ₂ x ≠ 0} \ ⋃ y ∈ s₂, P₂ y))) = 0 := fun x₀ ↦ by
    rw [preimage_union, inter_union_distrib_left]
    exact measure_union_null (hP₁.2.2.2.2 x₀) (hP₂.2.2.2.2 x₀)
  have hsub : ∀ S : Set M, S ⊆ {x | ρ₁ x ≠ 0} ∪ {x | ρ₂ x ≠ 0} →
      Manifold.IsChartPartition I (s₁ ∪ s₂) Q S := fun S hS ↦
    hQ.mono I (fun x hx ↦ (hS hx).elim
      (fun h ↦ (em (x ∈ ⋃ y ∈ s₁, P₁ y)).elim (fun h' ↦ Or.inl (Or.inl h'))
        fun h' ↦ Or.inr (Or.inl ⟨h, h'⟩))
      fun h ↦ (em (x ∈ ⋃ y ∈ s₂, P₂ y)).elim (fun h' ↦ Or.inl (Or.inr h'))
        fun h' ↦ Or.inr (Or.inr ⟨h, h'⟩)) hN
  have hQ₁ := hsub _ subset_union_left
  have hQ₂ := hsub _ subset_union_right
  have hQ₁₂ := hsub {x | (ρ₁ + ρ₂) x ≠ 0} fun x hx ↦ by
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
    exact hx (by rw [Pi.add_apply, h.1, h.2, add_zero])
  obtain ⟨hi₁, hs₁⟩ := (Manifold.densityIntegrable_iff I hQ₁).1 h₁
  obtain ⟨hi₂, hs₂⟩ := (Manifold.densityIntegrable_iff I hQ₂).1 h₂
  have hcd : ∀ x, Manifold.chartDensity I (ρ₁ + ρ₂) x =
      Manifold.chartDensity I ρ₁ x + Manifold.chartDensity I ρ₂ x := fun _ ↦ rfl
  have hi : Manifold.DensityIntegrable I (ρ₁ + ρ₂) :=
    (Manifold.densityIntegrable_iff I hQ₁₂).2 ⟨fun x hx ↦ by
      rw [hcd]
      exact (hi₁ x hx).add (hi₂ x hx),
      (hs₁.add hs₂).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun x ↦ by
        rw [hcd, ← integral_add (hi₁ x x.2).norm (hi₂ x x.2).norm]
        exact integral_mono ((hi₁ x x.2).add (hi₂ x x.2)).norm
          ((hi₁ x x.2).norm.add (hi₂ x x.2).norm) fun y ↦ norm_add_le _ _⟩
  refine ⟨hi, ?_⟩
  rw [Manifold.densityIntegral_eq_tsum I hi hQ₁₂, Manifold.densityIntegral_eq_tsum I h₁ hQ₁,
    Manifold.densityIntegral_eq_tsum I h₂ hQ₂]
  by_cases hW : CompleteSpace W
  · rw [← (Summable.of_norm_bounded hs₁ fun x ↦ norm_integral_le_integral_norm _).tsum_add
      (Summable.of_norm_bounded hs₂ fun x ↦ norm_integral_le_integral_norm _)]
    exact tsum_congr fun x ↦ by
      rw [hcd]
      exact integral_add (hi₁ x x.2) (hi₂ x x.2)
  · simp [integral_of_not_completeSpace hW]

/-- A finite sum of integrable densities is integrable, with the sum of the
integrals. -/
lemma Manifold.densityIntegrable_finset_sum_and_densityIntegral_finset_sum [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ι : Type*} (s : Finset ι)
    {ρ : ι → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : ∀ i ∈ s, Manifold.DensityIntegrable I (ρ i)) :
    Manifold.DensityIntegrable I (fun x ↦ ∑ i ∈ s, ρ i x) ∧
      Manifold.densityIntegral I (fun x ↦ ∑ i ∈ s, ρ i x) =
        ∑ i ∈ s, Manifold.densityIntegral I (ρ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨Manifold.densityIntegrable_zero I, Manifold.densityIntegral_zero I⟩
  | insert a s ha ih =>
    obtain ⟨h₁, h₂⟩ := ih fun i hi' ↦ hi i (Finset.mem_insert_of_mem hi')
    obtain ⟨h₃, h₄⟩ := Manifold.densityIntegrable_add_and_densityIntegral_add I
      (hi a (Finset.mem_insert_self a s)) h₁
    simp only [Finset.sum_insert ha]
    exact ⟨h₃, h₄.trans (congrArg _ h₂)⟩

/-- A density supported in one chart integrates as its chart density there.
No integrability is assumed: off it both sides vanish. -/
lemma Manifold.densityIntegral_eq_setIntegral [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {x₀ : M}
    (hs : {x | ρ x ≠ 0} ⊆ (extChartAt I x₀).source) :
    Manifold.densityIntegral I ρ = ∫ y in (extChartAt I x₀).target, Manifold.chartDensity I ρ x₀ y
      ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  by_cases hi : IntegrableOn (Manifold.chartDensity I ρ x₀) (extChartAt I x₀).target
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
  swap
  · rw [integral_undef hi]
    unfold Manifold.densityIntegral
    exact dite_eq_right fun hd ↦ hi (Manifold.integrableOn_chartDensity_target I _
      hd.choose_spec.1 hd.choose_spec.2.1 hd.choose_spec.2.2 x₀)
  have ht : (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (extChartAt I x₀).source =
      (extChartAt I x₀).target :=
    inter_eq_left.2 fun _ hy ↦ (extChartAt I x₀).map_target hy
  have hP : Manifold.IsChartPartition I {x₀} (fun _ ↦ (extChartAt I x₀).source)
      {x | ρ x ≠ 0} :=
    ⟨countable_singleton x₀,
      fun x _ ↦ (isOpen_extChartAt_source x₀).measurableSet_extChartAt_target_inter I x,
      by rintro x rfl; exact subset_rfl, pairwiseDisjoint_singleton _ _,
      fun _ ↦ by rw [biUnion_singleton, sdiff_eq_empty.2 hs, preimage_empty, inter_empty,
        measure_empty]⟩
  rw [Manifold.densityIntegral_eq_tsum I
    ⟨({x₀}, fun _ ↦ (extChartAt I x₀).source), hP, by rintro x rfl; rwa [ht],
      Summable.of_finite⟩ hP, tsum_singleton x₀
      fun x ↦ ∫ y in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (extChartAt I x₀).source,
        Manifold.chartDensity I ρ x y
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar, ht]

/-- On the model space a density integrates as its value on the model basis
against the Haar measure of that basis. -/
lemma Manifold.densityIntegral_modelSpace [Fact (finrank ℝ E = n)]
    {ρ : Π x : E, Module.AbsDensity ℝ (TangentSpace 𝓘(ℝ, E) x) W (Fin n)} :
    Manifold.densityIntegral 𝓘(ℝ, E) ρ = ∫ x, ρ x (finBasisOfFinrankEq ℝ E Fact.out)
      ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  rw [Manifold.densityIntegral_eq_setIntegral 𝓘(ℝ, E) (x₀ := (0 : E))
    (by rw [extChartAt_model_space_eq_id]; exact subset_univ _)]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target, Measure.restrict_univ]
  unfold Manifold.chartDensity
  simp [chartAt_self_eq]
  rfl

open Filter in
open scoped Topology in
/-- **Dominated convergence theorem** for the density integral: integrable densities, bounded
everywhere by a fixed multiple of one integrable density and converging off a chart-null set,
have an integrable limit whose integral is the limit of their integrals. -/
lemma Manifold.densityIntegrable_and_tendsto_densityIntegral [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ : ℕ → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {ρ' ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : ∀ m, Manifold.DensityIntegrable I (ρ m)) (hρ₀ : Manifold.DensityIntegrable I ρ₀)
    {C : ℝ} (hdom : ∀ m x b, ‖ρ m x b‖ ≤ C * ‖ρ₀ x b‖) {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (hlim : ∀ x ∉ N, ∀ b, Tendsto (fun m ↦ ρ m x b) atTop (𝓝 (ρ' x b))) :
    Manifold.DensityIntegrable I ρ' ∧
      Tendsto (fun m ↦ Manifold.densityIntegral I (ρ m)) atTop
        (𝓝 (Manifold.densityIntegral I ρ')) := by
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := hρ₀
  set μ := (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
  have : Countable s := hP.1.to_subtype
  have hz : ∀ x, ρ₀ x = 0 → ∀ m b, ρ m x b = 0 := fun x hx m b ↦
    norm_le_zero_iff.1 ((hdom m x b).trans (by rw [hx]; simp))
  have hPm : ∀ m, Manifold.IsChartPartition I s P {x | ρ m x ≠ 0} := fun m ↦
    hP.mono I (fun x hx ↦ Or.inl fun h0 ↦ hx (Module.Density.ext (hz x h0 m))) (N := ∅)
      fun _ ↦ by simp
  have hP' : Manifold.IsChartPartition I s P {x | ρ' x ≠ 0} :=
    hP.mono I (fun x hx ↦ (em (x ∈ N)).elim Or.inr fun hxN ↦ Or.inl fun h0 ↦
      hx (Module.Density.ext fun b ↦ tendsto_nhds_unique (hlim x hxN b)
        (by simp only [hz x h0 _ b]; exact tendsto_const_nhds))) hN
  have hae : ∀ x : M, ∀ᵐ y ∂μ, y ∈ (extChartAt I x).target →
      Tendsto (fun m ↦ Manifold.chartDensity I (ρ m) x y) atTop
        (𝓝 (Manifold.chartDensity I ρ' x y)) := fun x ↦ by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Measure.absolutelyContinuous_isAddHaarMeasure
      μ Measure.addHaar (hN x))] with y hy hyt
    exact hlim _ (fun h ↦ hy ⟨hyt, h⟩) _
  have hmeas : ∀ m x, AEStronglyMeasurable (Manifold.chartDensity I (ρ m) x)
      (μ.restrict (extChartAt I x).target) := fun m x ↦
    (Manifold.integrableOn_chartDensity_target I μ (hi m).choose_spec.1
      (hi m).choose_spec.2.1 (hi m).choose_spec.2.2 x).aestronglyMeasurable
  have hbd : ∀ m x y, ‖Manifold.chartDensity I (ρ m) x y‖ ≤
      C * ‖Manifold.chartDensity I ρ₀ x y‖ := fun m x y ↦ hdom m _ _
  have hlimS : ∀ x ∈ s, ∀ᵐ y ∂(μ.restrict ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' P x)), Tendsto (fun m ↦ Manifold.chartDensity I (ρ m) x y) atTop
        (𝓝 (Manifold.chartDensity I ρ' x y)) := fun x hx ↦
    (ae_restrict_iff' (hP.2.1 x hx)).2 ((hae x).mono fun y hy hyS ↦ hy hyS.1)
  have hmeas' : ∀ x ∈ s, AEStronglyMeasurable (Manifold.chartDensity I ρ' x)
      (μ.restrict ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x)) := fun x hx ↦
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ (hmeas m x).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      (hlimS x hx)
  have hbd' : ∀ x ∈ s, ∀ᵐ y ∂(μ.restrict ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' P x)), ‖Manifold.chartDensity I ρ' x y‖ ≤
        C * ‖Manifold.chartDensity I ρ₀ x y‖ := fun x hx ↦
    (hlimS x hx).mono fun y hy ↦ le_of_tendsto' (tendsto_norm.comp hy) fun m ↦ hbd m x y
  have hint' : ∀ x ∈ s, IntegrableOn (Manifold.chartDensity I ρ' x)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x) μ := fun x hx ↦
    Integrable.mono' ((hint x hx).norm.const_mul C) (hmeas' x hx) (hbd' x hx)
  have hle : ∀ x : s, ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' P x, ‖Manifold.chartDensity I ρ' x y‖ ∂μ ≤
        C * ∫ y in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' P x,
          ‖Manifold.chartDensity I ρ₀ x y‖ ∂μ := fun x ↦ by
    rw [← integral_const_mul]
    exact integral_mono_ae (hint' x x.2).norm ((hint x x.2).norm.const_mul C) (hbd' x x.2)
  have hi' : Manifold.DensityIntegrable I ρ' :=
    ⟨(s, P), hP', hint', Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hle (hsum.mul_left C)⟩
  refine ⟨hi', ?_⟩
  rw [funext fun m ↦ Manifold.densityIntegral_eq_tsum I (hi m) (hPm m),
    Manifold.densityIntegral_eq_tsum I hi' hP']
  by_cases hW : CompleteSpace W
  · refine tendsto_tsum_of_dominated_convergence (hsum.mul_left C) (fun x ↦ ?_)
      (Eventually.of_forall fun m x ↦ ?_)
    · exact tendsto_integral_of_dominated_convergence (fun y ↦ C * ‖Manifold.chartDensity I ρ₀ x y‖)
        (fun m ↦ (hmeas m x).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
        ((hint x x.2).norm.const_mul C) (fun m ↦ Eventually.of_forall (hbd m x)) (hlimS x x.2)
    · rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le ((hint x x.2).norm.const_mul C)
        (Eventually.of_forall (hbd m x))
  · simp only [integral_of_not_completeSpace hW, tsum_zero]
    exact tendsto_const_nhds

section Naturality

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] in
/-- The chart reading of a density field pulled back along a field `D` of linear maps of the
tangent spaces. -/
lemma Manifold.chartDensity_comap [IsManifold I 1 M] [Fact (finrank ℝ E = n)] {f : M → N}
    (D : Π x : M, TangentSpace I x →L[ℝ] TangentSpace J (f x))
    (ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)) (x₀ : M) (z : E) :
    Manifold.chartDensity I
        (fun x ↦ (ρ (f x)).comap (D x).toLinearMap) x₀ z =
      ρ (f ((extChartAt I x₀).symm z))
        (⇑(D ((extChartAt I x₀).symm z)) ∘ ⇑(tangentCoordChange I x₀
          ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z)) ∘
          ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))) := by
  unfold Manifold.chartDensity
  rw [Module.Density.comap_apply]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] in
/-- The chart reading of the norm of a pulled-back density field is the norm of its chart
reading. -/
lemma Manifold.chartDensity_comap_normDensity [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {f : M → N} (D : Π x : M, TangentSpace I x →L[ℝ] TangentSpace J (f x))
    (ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)) (x₀ : M) (z : E) :
    Manifold.chartDensity I (fun x ↦ ((ρ (f x)).normDensity).comap
        (D x).toLinearMap) x₀ z =
      ‖Manifold.chartDensity I
        (fun x ↦ (ρ (f x)).comap (D x).toLinearMap) x₀ z‖ := by
  rw [Manifold.chartDensity_comap I J D (fun y ↦ (ρ y).normDensity),
    Manifold.chartDensity_comap I J D ρ]
  rfl

omit [FiniteDimensional ℝ E'] in
/-- For `f` continuous and injective on `A`, a reading of `A` measurable in the chart at `x` makes
the reading of `f '' A` measurable in the chart at `y` (Lusin–Souslin). -/
lemma Manifold.measurableSet_extChartAt_target_inter_image {f : M → N} {x : M} {y : N}
    {A : Set M} (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A))
    (hf : ContinuousOn f A) (hinj : InjOn f A) :
    MeasurableSet ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A)) := by
  rw [← Manifold.image_extChartAt_comp_comp_symm I J f hA]
  exact hm.image_of_continuousOn_injOn
    ((continuousOn_extChartAt y).comp (hf.comp ((continuousOn_extChartAt_symm x).mono
      inter_subset_left) fun _ hz ↦ hz.2) fun _ hz ↦ (hA hz.2).2)
    (Manifold.injOn_extChartAt_comp_comp_symm I J hinj x fun _ ha ↦ (hA ha).2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- For `P` inside the chart at `y` and the `f`-preimage of the chart at `x`, measurable in the
chart at `y`, with `f` continuous on `P`, and `B` measurable in the chart at `x`, the reading of
`P ∩ f ⁻¹' B` at `y` is measurable. -/
lemma Manifold.measurableSet_extChartAt_target_inter_inter_preimage {f : M → N} {y : M} {x : N}
    {P : Set M} (hP : P ⊆ (extChartAt I y).source ∩ f ⁻¹' (extChartAt J x).source)
    (hPm : MeasurableSet ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' P))
    (hf : ContinuousOn f P) {B : Set N}
    (hB : MeasurableSet ((extChartAt J x).target ∩ (extChartAt J x).symm ⁻¹' B)) :
    MeasurableSet ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' (P ∩ f ⁻¹' B)) := by
  classical
  have hc : ContinuousOn (extChartAt J x ∘ f ∘ (extChartAt I y).symm)
      ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' P) :=
    (continuousOn_extChartAt x).comp (hf.comp ((continuousOn_extChartAt_symm y).mono
      inter_subset_left) fun _ hz ↦ hz.2) fun _ hz ↦ (hP hz.2).2
  have h : (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' (P ∩ f ⁻¹' B) =
      ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' P) ∩
        ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' P).piecewise
          (extChartAt J x ∘ f ∘ (extChartAt I y).symm) (fun _ ↦ 0) ⁻¹'
            ((extChartAt J x).target ∩ (extChartAt J x).symm ⁻¹' B) := by
    ext z
    refine ⟨fun ⟨hz, hzP, hzB⟩ ↦ ⟨⟨hz, hzP⟩, ?_⟩, fun ⟨⟨hz, hzP⟩, hzB⟩ ↦ ⟨hz, hzP, ?_⟩⟩
    · rw [mem_preimage, piecewise_eq_of_mem _ _ _ (mem_inter hz hzP)]
      refine ⟨(extChartAt J x).map_source (hP hzP).2, ?_⟩
      rw [mem_preimage, comp_apply, comp_apply, (extChartAt J x).left_inv (hP hzP).2]
      exact hzB
    · rw [mem_preimage, piecewise_eq_of_mem _ _ _ (mem_inter hz hzP)] at hzB
      simpa only [mem_preimage, comp_apply, (extChartAt J x).left_inv (hP hzP).2] using hzB.2
  rw [h]
  exact hPm.inter (hc.measurable_piecewise continuousOn_const hPm hB)

/-- Between manifolds of the same dimension, for `f` differentiable on `A`, a reading of `A`
Haar-null in the chart at `x` makes the reading of `f '' A` Haar-null in the chart at `y`. -/
lemma Manifold.addHaar_extChartAt_target_inter_image_eq_zero [IsManifold I 1 M]
    [IsManifold J 1 N] (hEE' : finrank ℝ E = finrank ℝ E') {f : M → N} {x : M} {y : N}
    {A : Set M} (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source)
    (hf : ∀ a ∈ A, MDifferentiableAt I J f a)
    (h0 : Measure.addHaar ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A) = 0) :
    Measure.addHaar ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A)) = 0 := by
  obtain ⟨T⟩ : Nonempty (E ≃L[ℝ] E') := ⟨.ofFinrankEq hEE'⟩
  rw [← Manifold.image_extChartAt_comp_comp_symm I J f hA,
    ← T.image_symm_image ((extChartAt J y ∘ f ∘ (extChartAt I x).symm) '' _),
    ← image_comp T.symm]
  refine Measure.absolutelyContinuous_isAddHaarMeasure _ (Measure.map T Measure.addHaar) ?_
  rw [MeasurableEmbedding.map_apply (f := T) T.toHomeomorph.measurableEmbedding,
    T.injective.preimage_image]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    (fun z hz ↦ ((T.symm : E' →L[ℝ] E).hasFDerivAt.comp_hasFDerivWithinAt z
      (Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm I J hz.1 (hf _ hz.2)
        (hA hz.2).2)).differentiableWithinAt.mono
      (inter_subset_left.trans (extChartAt_target_subset_range x))) h0

/-- A set inside the chart at `a`, Haar-null in that chart, is Haar-null in every chart. -/
lemma Manifold.addHaar_extChartAt_target_inter_eq_zero [IsManifold I 1 M] {a : M} {B : Set M}
    (hB : B ⊆ (extChartAt I a).source)
    (h0 : Measure.addHaar ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' B) = 0) (b : M) :
    Measure.addHaar ((extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' B) = 0 := by
  have h := Manifold.addHaar_extChartAt_target_inter_image_eq_zero I I rfl (f := id) (x := a)
    (y := b) (A := (extChartAt I b).source ∩ B) (fun _ hz ↦ ⟨hB hz.2, hz.1⟩)
    (fun _ _ ↦ mdifferentiableAt_id) (measure_mono_null (inter_subset_inter_right _
      (preimage_mono inter_subset_right)) h0)
  have hsE : (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' ((extChartAt I b).source ∩ B) =
      (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' B :=
    (extChartAt I b).symm.source_inter_preimage_target_inter B
  rwa [image_id, hsE] at h

/-- A chart-null set meets a Lindelöf set inside a set that is measurable and Haar-null in every
chart. -/
lemma Manifold.exists_superset_addHaar_eq_zero [IsManifold I 1 M] {S N : Set M}
    (hS : IsLindelof S)
    (hN : ∀ x, Measure.addHaar ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' N) = 0) :
    ∃ N' : Set M, N ∩ S ⊆ N' ∧ ∀ x,
      MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' N') ∧
        Measure.addHaar ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' N') = 0 := by
  obtain ⟨t, ht, -, hSt⟩ := hS.elim_nhds_subcover (fun x ↦ (extChartAt I x).source)
    fun x _ ↦ extChartAt_source_mem_nhds (I := I) x
  have htgt : ∀ c : M, MeasurableSet (extChartAt I c).target := fun c ↦ by
    simpa using isOpen_univ.measurableSet_extChartAt_target_inter I c
  have hread : ∀ c : M, (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹'
      ((extChartAt I c).symm '' (toMeasurable Measure.addHaar ((extChartAt I c).target ∩
        (extChartAt I c).symm ⁻¹' N) ∩ (extChartAt I c).target)) =
      toMeasurable Measure.addHaar ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' N) ∩
        (extChartAt I c).target := fun c ↦ by
    ext z
    refine ⟨fun ⟨hz, w, hw, hwz⟩ ↦ ?_, fun hz ↦ ⟨hz.2, z, hz, rfl⟩⟩
    rwa [← (extChartAt I c).symm.injOn hw.2 hz hwz]
  have hsub : ∀ c : M, (extChartAt I c).symm '' (toMeasurable Measure.addHaar
      ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' N) ∩ (extChartAt I c).target) ⊆
        (extChartAt I c).source :=
    fun c ↦ image_subset_iff.2 fun _ hz ↦ (extChartAt I c).map_target hz.2
  refine ⟨⋃ c ∈ t, (extChartAt I c).symm '' (toMeasurable Measure.addHaar
    ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' N) ∩ (extChartAt I c).target),
    fun p ⟨hpN, hpS⟩ ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.1 (hSt hpS)
    refine mem_iUnion₂.2 ⟨c, hc, extChartAt I c p, ⟨subset_toMeasurable _ _
      ⟨(extChartAt I c).map_source hpc, ?_⟩, (extChartAt I c).map_source hpc⟩,
        (extChartAt I c).left_inv hpc⟩
    rw [mem_preimage, (extChartAt I c).left_inv hpc]
    exact hpN
  · rw [preimage_iUnion₂, inter_iUnion₂]
    exact ⟨MeasurableSet.biUnion ht fun c _ ↦ Manifold.measurableSet_extChartAt_target_inter I
      (hsub c) (by rw [hread]; exact (measurableSet_toMeasurable _ _).inter (htgt c)) x,
      (measure_biUnion_null_iff ht).2 fun c _ ↦ Manifold.addHaar_extChartAt_target_inter_eq_zero I
        (hsub c) (by
          rw [hread]
          exact measure_mono_null inter_subset_left (by rw [measure_toMeasurable]; exact hN c))
        x⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] in
/-- For `p` in the chart at `y` and a linear map `K` from the model `E` into the tangent space at
`p`, the density on the frame `K ∘ e` is the chart density at `y` times `|det|` of `K` read in the
chart and carried back by `T`, a linear equivalence taking the model basis of `E` to that of
`E'`. -/
lemma Manifold.abs_det_smul_chartDensity_eq [IsManifold J 1 N] [Fact (finrank ℝ E = n)]
    [Fact (finrank ℝ E' = n)] {ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)}
    (T : E ≃L[ℝ] E')
    (hT : ∀ i, T (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i) =
      finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n) i)
    {y p : N} (hp : p ∈ (extChartAt J y).source) (K : E →L[ℝ] E') :
    |((T.symm : E' →L[ℝ] E).comp ((tangentCoordChange J p y p).comp K)).det| •
        Manifold.chartDensity J ρ y (extChartAt J y p) =
      ρ p (⇑K ∘ ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))) := by
  have key : ⇑((tangentCoordChange J y p p).comp (((T : E →L[ℝ] E').comp
      (((T.symm : E' →L[ℝ] E).comp ((tangentCoordChange J p y p).comp K)).comp
        (T.symm : E' →L[ℝ] E))).comp (tangentCoordChange J p y p))) ∘
      (⇑(tangentCoordChange J y p p) ∘ ⇑(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n))) =
      ⇑K ∘ ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) := by
    funext i
    simp only [comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      tangentCoordChange_comp ⟨⟨hp, mem_extChartAt_source _⟩, hp⟩, tangentCoordChange_self hp,
      ← hT, T.symm_apply_apply, T.apply_symm_apply,
      tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hp⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _)]
  unfold Manifold.chartDensity
  rw [(extChartAt J y).left_inv hp]
  exact (congrArg (fun r : ℝ ↦ |r| • ρ p _) ((Manifold.det_tangentCoordChange_conj J hp _).trans
    (LinearMap.det_conj _ T.toLinearEquiv))).symm.trans
      (((ρ p).map_comp_continuousLinearMap _ _).symm.trans (congrArg (ρ p) key))

/-- The preimage under a `C¹` diffeomorphism of a set Haar-null in every chart of `N` is Haar-null
in every chart of `M`. -/
lemma Manifold.addHaar_extChartAt_target_inter_preimage_eq_zero [IsManifold I 1 M]
    [IsManifold J 1 N] (hEE' : finrank ℝ E = finrank ℝ E') (Φ : Diffeomorph I J M N 1)
    {Z : Set N}
    (hZ : ∀ y, Measure.addHaar ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' Z) = 0)
    (x : M) :
    Measure.addHaar ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (Φ ⁻¹' Z)) = 0 := by
  obtain ⟨u, hu, -, huc⟩ := ((Manifold.isLindelof_extChartAt_source I x).image
    Φ.continuous).elim_nhds_subcover (fun y ↦ (extChartAt J y).source)
      fun y _ ↦ extChartAt_source_mem_nhds y
  refine measure_mono_null (fun z hz ↦ ?_) ((measure_biUnion_null_iff hu).2 fun y _ ↦
    Manifold.addHaar_extChartAt_target_inter_image_eq_zero J I hEE'.symm (f := Φ.symm)
      (A := Z ∩ (extChartAt J y).source ∩ Φ.symm ⁻¹' (extChartAt I x).source)
      (fun _ ha ↦ ⟨ha.1.2, ha.2⟩) (fun _ _ ↦ Φ.symm.mdifferentiable one_ne_zero _)
      (measure_mono_null (inter_subset_inter_right _
        (preimage_mono fun _ ha ↦ ha.1.1)) (hZ y)))
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (huc (mem_image_of_mem Φ
    ((extChartAt I x).map_target hz.1)))
  exact mem_iUnion₂.2 ⟨y, hy, hz.1, Φ ((extChartAt I x).symm z), ⟨⟨hz.2, hzy⟩, by
    rw [mem_preimage, Φ.symm_apply_apply]; exact (extChartAt I x).map_target hz.1⟩,
    Φ.symm_apply_apply _⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] in
/-- Pulling back along `Φ` and then along `Φ⁻¹` returns the density. -/
lemma Manifold.comp_diffeomorph_symm_comp [AddCommGroup W] [Module ℝ W]
    (Φ : Diffeomorph I J M N 1) (ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)) :
    (fun y ↦ ((ρ (Φ (Φ.symm y))).comap (mfderiv I J Φ (Φ.symm y)).toLinearMap).comap
        (mfderiv J I Φ.symm y).toLinearMap) = ρ := by
  funext y
  rcases isEmpty_or_nonempty (Basis (Fin n) ℝ (TangentSpace J y)) with h | h
  · exact Subsingleton.elim _ _
  have : Nonempty (Basis (Fin n) ℝ (TangentSpace I (Φ.symm y))) :=
    ⟨h.some.map (Φ.symm.mfderivToContinuousLinearEquiv one_ne_zero y).toLinearEquiv⟩
  refine Module.Density.ext fun b ↦ ?_
  rw [Module.Density.comap_apply, Module.Density.comap_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, ← comp_assoc, ← ContinuousLinearMap.coe_comp, ← mfderiv_comp y
    (Φ.mdifferentiable one_ne_zero _) (Φ.symm.mdifferentiable one_ne_zero y),
    (funext Φ.apply_symm_apply : ⇑Φ ∘ ⇑Φ.symm = id), mfderiv_id]
  exact congrArg (fun p ↦ ρ p b) (Φ.apply_symm_apply y)

/-- Change of variables for a density along a map differentiable only within `A`: for `f`
injective on `A`, whose reading between the chart at `x` and the chart at `y` has derivative
within the reading of `A` given by `D`, the chart integral of a density over `f '' A` is the chart
integral over `A` of its pullback along `D`. -/
lemma Manifold.setIntegral_chartDensity_comp_of_hasFDerivWithinAt [IsManifold I 1 M]
    [IsManifold J 1 N]
    [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
    {ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)} {f : M → N}
    (D : Π x : M, TangentSpace I x →L[ℝ] TangentSpace J (f x)) {x : M} {y : N}
    {A : Set M} (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A))
    (hd : ∀ z ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A,
      HasFDerivWithinAt (extChartAt J y ∘ f ∘ (extChartAt I x).symm)
        ((tangentCoordChange J (f ((extChartAt I x).symm z)) y (f ((extChartAt I x).symm z))).comp
          ((D ((extChartAt I x).symm z)).comp
            (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z))))
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A) z)
    (hinj : InjOn f A) :
    ∫ v in (extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A),
        Manifold.chartDensity J ρ y v
          ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar =
      ∫ z in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A,
        Manifold.chartDensity I (fun x ↦ (ρ (f x)).comap (D x).toLinearMap) x z
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  obtain ⟨T, hT⟩ : ∃ T : E ≃L[ℝ] E', ∀ i,
      T (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i) =
        finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n) i :=
    ⟨((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).equiv
      (finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n))
        (Equiv.refl _)).toContinuousLinearEquiv, fun i ↦ by simp⟩
  refine ((Basis.measurePreserving_addHaar _ _ T hT).setIntegral_preimage_emb
    T.toHomeomorph.measurableEmbedding (Manifold.chartDensity J ρ y) _).symm.trans ?_
  rw [← T.image_symm_eq_preimage, ← Manifold.image_extChartAt_comp_comp_symm I J f hA,
    ← image_comp T.symm, integral_image_eq_integral_abs_det_fderiv_smul _ hm
      (fun z hz ↦ T.symm.hasFDerivAt.comp_hasFDerivWithinAt z (hd z hz))
      fun _ h₁ _ h₂ h ↦ Manifold.injOn_extChartAt_comp_comp_symm I J hinj x
        (fun _ ha ↦ (hA ha).2) h₁ h₂ (T.symm.injective h)]
  refine setIntegral_congr_fun hm fun z hz ↦ ?_
  simp only [comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [Manifold.chartDensity_comap I J D]
  exact Manifold.abs_det_smul_chartDensity_eq J T hT (hA hz.2).2
    ((D ((extChartAt I x).symm z)).comp
      (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z)))

/-- Integrability across a map with a derivative field: under the hypotheses of
`Manifold.setIntegral_chartDensity_comp_of_hasFDerivWithinAt`, a density is integrable on the
chart reading of `f '' A` iff its pullback along `D` is integrable on the chart reading of `A`. -/
lemma Manifold.integrableOn_chartDensity_comp_iff_of_hasFDerivWithinAt [IsManifold I 1 M]
    [IsManifold J 1 N]
    [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
    {ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)} {f : M → N}
    (D : Π x : M, TangentSpace I x →L[ℝ] TangentSpace J (f x)) {x : M} {y : N}
    {A : Set M} (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A))
    (hd : ∀ z ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A,
      HasFDerivWithinAt (extChartAt J y ∘ f ∘ (extChartAt I x).symm)
        ((tangentCoordChange J (f ((extChartAt I x).symm z)) y (f ((extChartAt I x).symm z))).comp
          ((D ((extChartAt I x).symm z)).comp
            (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z))))
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A) z)
    (hinj : InjOn f A) :
    IntegrableOn (Manifold.chartDensity J ρ y)
        ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A))
        (finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar ↔
      IntegrableOn (Manifold.chartDensity I (fun x ↦ (ρ (f x)).comap (D x).toLinearMap) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  obtain ⟨T, hT⟩ : ∃ T : E ≃L[ℝ] E', ∀ i,
      T (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i) =
        finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n) i :=
    ⟨((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).equiv
      (finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n))
        (Equiv.refl _)).toContinuousLinearEquiv, fun i ↦ by simp⟩
  rw [← (Basis.measurePreserving_addHaar _ _ T hT).integrableOn_comp_preimage
    T.toHomeomorph.measurableEmbedding, ← T.image_symm_eq_preimage,
    ← Manifold.image_extChartAt_comp_comp_symm I J f hA, ← image_comp T.symm,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul _ hm
      (fun z hz ↦ T.symm.hasFDerivAt.comp_hasFDerivWithinAt z (hd z hz))
      fun _ h₁ _ h₂ h ↦ Manifold.injOn_extChartAt_comp_comp_symm I J hinj x
        (fun _ ha ↦ (hA ha).2) h₁ h₂ (T.symm.injective h)]
  refine integrableOn_congr_fun (fun z hz ↦ ?_) hm
  simp only [comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [Manifold.chartDensity_comap I J D]
  exact Manifold.abs_det_smul_chartDensity_eq J T hT (hA hz.2).2
    ((D ((extChartAt I x).symm z)).comp
      (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z)))

/-- Change of variables for a density: for `f` differentiable and injective on `A`, with `A`
inside the chart at `x` and the `f`-preimage of the chart at `y` and measurable in the chart at
`x`, the chart integral of a density over `f '' A` is the chart integral of its pullback over
`A`. -/
lemma Manifold.setIntegral_chartDensity_comp [IsManifold I 1 M] [IsManifold J 1 N]
    [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
    {ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)} {f : M → N} {x : M} {y : N}
    {A : Set M} (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A))
    (hf : ∀ a ∈ A, MDifferentiableAt I J f a) (hinj : InjOn f A) :
    ∫ v in (extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A),
        Manifold.chartDensity J ρ y v
          ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar =
      ∫ z in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A,
        Manifold.chartDensity I (fun x ↦ (ρ (f x)).comap (mfderiv I J f x).toLinearMap) x z
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar :=
  Manifold.setIntegral_chartDensity_comp_of_hasFDerivWithinAt I J (mfderiv I J f) hA hm
    (fun _ hz ↦ (Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm I J hz.1 (hf _ hz.2)
      (hA hz.2).2).mono (inter_subset_left.trans (extChartAt_target_subset_range x))) hinj

/-- Integrability across a map: under the hypotheses of `Manifold.setIntegral_chartDensity_comp`,
a density is integrable on the chart reading of `f '' A` iff its pullback is integrable on the
chart reading of `A`. -/
lemma Manifold.integrableOn_chartDensity_comp_iff [IsManifold I 1 M] [IsManifold J 1 N]
    [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
    {ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)} {f : M → N} {x : M} {y : N}
    {A : Set M} (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A))
    (hf : ∀ a ∈ A, MDifferentiableAt I J f a) (hinj : InjOn f A) :
    IntegrableOn (Manifold.chartDensity J ρ y)
        ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A))
        (finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar ↔
      IntegrableOn
        (Manifold.chartDensity I (fun x ↦ (ρ (f x)).comap (mfderiv I J f x).toLinearMap) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar :=
  Manifold.integrableOn_chartDensity_comp_iff_of_hasFDerivWithinAt I J (mfderiv I J f) hA hm
    (fun _ hz ↦ (Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm I J hz.1 (hf _ hz.2)
      (hA hz.2).2).mono (inter_subset_left.trans (extChartAt_target_subset_range x))) hinj

/-- A chart partition of the support of `ρ` with integrable pieces and summable norms gives a
chart partition of the support of its pullback along a `C¹` diffeomorphism `Φ`, with the same
properties and the same sum of chart integrals. -/
lemma Manifold.exists_isChartPartition_comp_diffeomorph [IsManifold I 1 M] [IsManifold J 1 N]
    [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)] (Φ : Diffeomorph I J M N 1)
    {ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)} {s : Set N}
    {P : N → Set N} (hP : Manifold.IsChartPartition J s P {y | ρ y ≠ 0})
    (hint : ∀ y ∈ s, IntegrableOn (Manifold.chartDensity J ρ y)
      ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' P y)
      (finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar)
    (hsum : Summable fun y : s ↦ ∫ v in (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' P y, ‖Manifold.chartDensity J ρ y v‖
        ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar) :
    ∃ tQ : Set M × (M → Set M), Manifold.IsChartPartition I tQ.1 tQ.2
        {x | (fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap) x ≠ 0} ∧
      (∀ x ∈ tQ.1, IntegrableOn
        (Manifold.chartDensity I (fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' tQ.2 x)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) ∧
      (Summable fun x : tQ.1 ↦ ∫ z in (extChartAt I (x : M)).target ∩
        (extChartAt I (x : M)).symm ⁻¹' tQ.2 x,
          ‖Manifold.chartDensity I (fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap) x z‖
            ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) ∧
      ∑' x : tQ.1, ∫ z in (extChartAt I (x : M)).target ∩
          (extChartAt I (x : M)).symm ⁻¹' tQ.2 x,
          Manifold.chartDensity I (fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap) x z
            ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar =
        ∑' y : s, ∫ v in (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹' P y,
          Manifold.chartDensity J ρ y v
            ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar := by
  have hsE : ∀ (x : M) (B : Set M), (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹'
      ((extChartAt I x).source ∩ B) = (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' B :=
    fun x B ↦ (extChartAt I x).symm.source_inter_preimage_target_inter B
  have hR : ∀ y ∈ s, ∀ x, MeasurableSet ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (Φ ⁻¹' P y)) := fun y hy x ↦ by
    rw [← hsE, inter_comm (extChartAt I x).source, ← Φ.symm_image_eq_preimage,
      ← image_inter_preimage]
    exact Manifold.measurableSet_extChartAt_target_inter_image J I
      (fun _ hv ↦ ⟨hP.2.2.1 y hy hv.1, hv.2⟩)
      (by
        rw [preimage_inter, inter_inter_distrib_left]
        exact (hP.2.1 y hy).inter (((isOpen_extChartAt_source x).preimage
          Φ.symm.continuous).measurableSet_extChartAt_target_inter J y))
      Φ.symm.continuous.continuousOn Φ.symm.injective.injOn
  obtain ⟨t, ht, -, htc⟩ := ((hP.1.isLindelof_biUnion fun y _ ↦
    Manifold.isLindelof_extChartAt_source J y).image Φ.symm.continuous).elim_nhds_subcover
      (fun x ↦ (extChartAt I x).source) fun x _ ↦ extChartAt_source_mem_nhds x
  obtain ⟨Q, hQ, hQU⟩ := Manifold.exists_isChartPartition I (S := Φ ⁻¹' ⋃ y ∈ s, P y) ht
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
      exact htc ⟨Φ x, mem_iUnion₂.2 ⟨y, hy, hP.2.2.1 y hy hxy⟩, Φ.symm_apply_apply x⟩)
    fun x _ ↦ by
      rw [preimage_iUnion₂, preimage_iUnion₂, inter_iUnion₂]
      exact MeasurableSet.biUnion hP.1 fun y hy ↦ hR y hy x
  have : Countable s := hP.1.to_subtype
  have : Countable t := ht.to_subtype
  have hBsub : ∀ (x : t) (y : s), Q x ∩ Φ ⁻¹' P y ⊆
      (extChartAt I (x : M)).source ∩ Φ ⁻¹' (extChartAt J (y : N)).source :=
    fun x y _ hz ↦ ⟨hQ.2.2.1 x x.2 hz.1, hP.2.2.1 y y.2 hz.2⟩
  have hBm : ∀ (x : t) (y : s), MeasurableSet ((extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' (Q x ∩ Φ ⁻¹' P y)) := fun x y ↦ by
    rw [preimage_inter, inter_inter_distrib_left]
    exact (hQ.2.1 x x.2).inter (hR y y.2 x)
  have hNU : ∀ y : s, ⋃ x : t, (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' (Φ '' (Q x ∩ Φ ⁻¹' P y)) =
        (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹' P y := fun y ↦ by
    rw [← inter_iUnion, ← preimage_iUnion]
    refine congrArg (fun S ↦ (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹' S)
      (Subset.antisymm (iUnion_subset fun x ↦ ?_) fun v hv ↦ ?_)
    · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
      exact hz
    · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hQU.ge (by
        rw [mem_preimage, Φ.apply_symm_apply]
        exact mem_iUnion₂.2 ⟨y, y.2, hv⟩ : Φ.symm v ∈ Φ ⁻¹' ⋃ y ∈ s, P y))
      exact mem_iUnion.2 ⟨⟨x, hx⟩, Φ.symm v, ⟨hzx, by rwa [mem_preimage, Φ.apply_symm_apply]⟩,
        Φ.apply_symm_apply v⟩
  have hMU : ∀ x : t, ⋃ y : s, (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' (Q x ∩ Φ ⁻¹' P y) =
        (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' Q x := fun x ↦ by
    rw [← inter_iUnion, ← preimage_iUnion]
    refine congrArg (fun S ↦ (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' S)
      (Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun z hz ↦ ?_)
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hQU.le (mem_iUnion₂.2 ⟨x, x.2, hz⟩))
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hz, hzy⟩
  have hNd : ∀ y : s, Pairwise (Disjoint on fun x : t ↦ (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' (Φ '' (Q x ∩ Φ ⁻¹' P y))) := fun y x x' hxx' ↦
    ((((disjoint_image_iff Φ.injective).2 ((hQ.2.2.2.1 x.2 x'.2
      (Subtype.coe_injective.ne hxx')).mono inter_subset_left inter_subset_left)).preimage
        _).mono inter_subset_right inter_subset_right)
  have hMd : ∀ x : t, Pairwise (Disjoint on fun y : s ↦ (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' (Q x ∩ Φ ⁻¹' P y)) := fun x y y' hyy' ↦
    (((((hP.2.2.2.1 y.2 y'.2 (Subtype.coe_injective.ne hyy')).preimage Φ).mono
      inter_subset_right inter_subset_right).preimage _).mono inter_subset_right
        inter_subset_right)
  have hN : ∀ y : s, HasSum (fun x : t ↦ ∫ v in (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' (Φ '' (Q x ∩ Φ ⁻¹' P y)), Manifold.chartDensity J ρ y v
        ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar)
      (∫ v in (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹' P y,
        Manifold.chartDensity J ρ y v
          ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar) := fun y ↦ by
    rw [← hNU y]
    exact hasSum_integral_iUnion (fun x ↦ Manifold.measurableSet_extChartAt_target_inter_image
      I J (hBsub x y) (hBm x y) Φ.continuous.continuousOn Φ.injective.injOn) (hNd y)
        (by rw [hNU y]; exact hint y y.2)
  have hNn : ∀ y : s, HasSum (fun x : t ↦ ∫ v in (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' (Φ '' (Q x ∩ Φ ⁻¹' P y)), ‖Manifold.chartDensity J ρ y v‖
        ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar)
      (∫ v in (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹' P y,
        ‖Manifold.chartDensity J ρ y v‖
          ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar) := fun y ↦ by
    rw [← hNU y]
    exact hasSum_integral_iUnion (fun x ↦ Manifold.measurableSet_extChartAt_target_inter_image
      I J (hBsub x y) (hBm x y) Φ.continuous.continuousOn Φ.injective.injOn) (hNd y)
        (by rw [hNU y]; exact (hint y y.2).norm)
  have hG : Summable (uncurry fun (x : t) (y : s) ↦ ∫ v in (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' (Φ '' (Q x ∩ Φ ⁻¹' P y)), ‖Manifold.chartDensity J ρ y v‖
        ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar) :=
    ((summable_prod_of_nonneg (f := fun q : s × t ↦ ∫ v in (extChartAt J (q.1 : N)).target ∩
      (extChartAt J (q.1 : N)).symm ⁻¹' (Φ '' (Q q.2 ∩ Φ ⁻¹' P q.1)),
        ‖Manifold.chartDensity J ρ q.1 v‖
          ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar)
      fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun y ↦ (hNn y).summable, by simpa only [(hNn _).tsum_eq] using hsum⟩).prod_symm
  have hMi : ∀ x : t, IntegrableOn
      (Manifold.chartDensity I (fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap) x)
      ((extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' Q x)
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := fun x ↦ by
    rw [← hMU x]
    exact integrableOn_iUnion_of_summable_integral_norm
      (fun y ↦ (Manifold.integrableOn_chartDensity_comp_iff I J (hBsub x y) (hBm x y)
        (fun _ _ ↦ Φ.mdifferentiable one_ne_zero _) Φ.injective.injOn).1
          ((hint y y.2).mono_set (inter_subset_inter_right _
            (preimage_mono (image_subset_iff.2 inter_subset_right)))))
      ((hG.prod_factor x).congr fun y ↦ (Manifold.setIntegral_chartDensity_comp I J
        (ρ := fun y ↦ (ρ y).normDensity) (hBsub x y) (hBm x y)
          (fun _ _ ↦ Φ.mdifferentiable one_ne_zero _) Φ.injective.injOn).trans
            (by simp_rw [Manifold.chartDensity_comap_normDensity]))
  have hM : ∀ x : t, HasSum (fun y : s ↦ ∫ z in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' (Q x ∩ Φ ⁻¹' P y),
        Manifold.chartDensity I (fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap) x z
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar)
      (∫ z in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' Q x,
        Manifold.chartDensity I (fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap) x z
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) := fun x ↦ by
    rw [← hMU x]
    exact hasSum_integral_iUnion (hBm x) (hMd x) (by rw [hMU x]; exact hMi x)
  have hMn : ∀ x : t, HasSum (fun y : s ↦ ∫ z in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' (Q x ∩ Φ ⁻¹' P y),
        ‖Manifold.chartDensity I (fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap) x z‖
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar)
      (∫ z in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' Q x,
        ‖Manifold.chartDensity I (fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap) x z‖
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) := fun x ↦ by
    rw [← hMU x]
    exact hasSum_integral_iUnion (hBm x) (hMd x) (by rw [hMU x]; exact (hMi x).norm)
  refine ⟨(t, Q), ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, fun x₀ ↦ ?_⟩, fun x hx ↦ hMi ⟨x, hx⟩,
    hG.prod.congr fun x ↦ (tsum_congr fun y ↦ (Manifold.setIntegral_chartDensity_comp I J
      (ρ := fun y ↦ (ρ y).normDensity) (hBsub x y) (hBm x y)
        (fun _ _ ↦ Φ.mdifferentiable one_ne_zero _) Φ.injective.injOn).trans
          (by simp_rw [Manifold.chartDensity_comap_normDensity])).trans (hMn x).tsum_eq,
    ?_⟩
  · refine measure_mono_null ?_ (Manifold.addHaar_extChartAt_target_inter_preimage_eq_zero I J
      ((Fact.out : finrank ℝ E = n).trans (Fact.out : finrank ℝ E' = n).symm) Φ
        hP.2.2.2.2 x₀)
    exact inter_subset_inter_right _ (preimage_mono fun x hx ↦
      ⟨fun h0 ↦ hx.1 (by simp only [h0, Module.Density.comap_zero]), fun h ↦ hx.2 (hQU.ge h)⟩)
  by_cases hW : CompleteSpace W
  swap
  · simp [integral_of_not_completeSpace hW]
  exact (tsum_congr fun x ↦ (hM x).tsum_eq.symm).trans ((tsum_congr fun x ↦ tsum_congr fun y ↦
    (Manifold.setIntegral_chartDensity_comp I J (hBsub x y) (hBm x y)
      (fun _ _ ↦ Φ.mdifferentiable one_ne_zero _) Φ.injective.injOn).symm).trans
        ((hG.of_norm_bounded fun _ ↦ norm_integral_le_integral_norm _).tsum_comm.symm.trans
          (tsum_congr fun y ↦ (hN y).tsum_eq)))

/-- If the support of `ρ` on `M` is cut by a chart partition into pieces `⋃ y, Q x y`, the support
of `σ` on `N` into pieces `⋃ x, R x y`, and each `Q x y` has the chart integral, the chart integral
of the norm, and (given that of `R x y`) the integrability of `R x y`, then `σ` integrable makes
`ρ` integrable with the same integral. -/
lemma Manifold.densityIntegrable_and_densityIntegral_eq_of_matched [IsManifold I 1 M]
    [IsManifold J 1 N] [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {σ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)}
    {s : Set M} {t : Set N} {Q : M → N → Set M} {R : M → N → Set N}
    (hQ : Manifold.IsChartPartition I s (fun x ↦ ⋃ y : t, Q x y) {x | ρ x ≠ 0})
    (hR : Manifold.IsChartPartition J t (fun y ↦ ⋃ x : s, R x y) {y | σ y ≠ 0})
    (hQm : ∀ x ∈ s, ∀ y ∈ t,
      MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Q x y))
    (hRm : ∀ x ∈ s, ∀ y ∈ t,
      MeasurableSet ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' R x y))
    (hQd : ∀ x ∈ s, Pairwise (Disjoint on fun y : t ↦ Q x y))
    (hRd : ∀ y ∈ t, Pairwise (Disjoint on fun x : s ↦ R x y))
    (hi : ∀ x ∈ s, ∀ y ∈ t, IntegrableOn (Manifold.chartDensity J σ y)
      ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' R x y)
      (finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar →
        IntegrableOn (Manifold.chartDensity I ρ x)
          ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Q x y)
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar)
    (hn : ∀ x ∈ s, ∀ y ∈ t, ∫ z in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Q x y,
      ‖Manifold.chartDensity I ρ x z‖
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
        = ∫ v in (extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' R x y,
          ‖Manifold.chartDensity J σ y v‖
            ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar)
    (he : ∀ x ∈ s, ∀ y ∈ t, ∫ z in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Q x y,
      Manifold.chartDensity I ρ x z ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
        = ∫ v in (extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' R x y,
          Manifold.chartDensity J σ y v
            ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar)
    (hσi : Manifold.DensityIntegrable J σ) :
    Manifold.DensityIntegrable I ρ ∧
      Manifold.densityIntegral I ρ = Manifold.densityIntegral J σ := by
  have : Countable s := hQ.1.to_subtype
  have : Countable t := hR.1.to_subtype
  set μ := (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
  set ν := (finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar
  obtain ⟨hRi, hRs⟩ := (Manifold.densityIntegrable_iff J hR).1 hσi
  have hRU : ∀ y : t, (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹'
      (⋃ x : s, R x y) = ⋃ x : s, (extChartAt J (y : N)).target ∩
        (extChartAt J (y : N)).symm ⁻¹' R x y := fun y ↦ by rw [preimage_iUnion, inter_iUnion]
  have hQU : ∀ x : s, (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹'
      (⋃ y : t, Q x y) = ⋃ y : t, (extChartAt I (x : M)).target ∩
        (extChartAt I (x : M)).symm ⁻¹' Q x y := fun x ↦ by rw [preimage_iUnion, inter_iUnion]
  have hRd' : ∀ y : t, Pairwise (Disjoint on fun x : s ↦ (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' R x y) := fun y _ _ h ↦
    ((hRd y y.2 h).preimage _).mono inter_subset_right inter_subset_right
  have hQd' : ∀ x : s, Pairwise (Disjoint on fun y : t ↦ (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' Q x y) := fun x _ _ h ↦
    ((hQd x x.2 h).preimage _).mono inter_subset_right inter_subset_right
  have hNn : ∀ y : t, HasSum (fun x : s ↦ ∫ v in (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' R x y, ‖Manifold.chartDensity J σ y v‖ ∂ν)
      (∫ v in (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹' (⋃ x : s, R x y),
        ‖Manifold.chartDensity J σ y v‖ ∂ν) := fun y ↦ by
    rw [hRU y]
    exact hasSum_integral_iUnion (fun x ↦ hRm x x.2 y y.2) (hRd' y)
      (by rw [← hRU y]; exact (hRi y y.2).norm)
  have hNv : ∀ y : t, HasSum (fun x : s ↦ ∫ v in (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' R x y, Manifold.chartDensity J σ y v ∂ν)
      (∫ v in (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹' (⋃ x : s, R x y),
        Manifold.chartDensity J σ y v ∂ν) := fun y ↦ by
    rw [hRU y]
    exact hasSum_integral_iUnion (fun x ↦ hRm x x.2 y y.2) (hRd' y)
      (by rw [← hRU y]; exact hRi y y.2)
  have hG : Summable (uncurry fun (x : s) (y : t) ↦ ∫ v in (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' R x y, ‖Manifold.chartDensity J σ y v‖ ∂ν) :=
    ((summable_prod_of_nonneg (f := fun p : t × s ↦ ∫ v in (extChartAt J (p.1 : N)).target ∩
      (extChartAt J (p.1 : N)).symm ⁻¹' R p.2 p.1, ‖Manifold.chartDensity J σ p.1 v‖ ∂ν)
      fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun y ↦ (hNn y).summable, by simpa only [(hNn _).tsum_eq] using hRs⟩).prod_symm
  have hGQ : Summable (uncurry fun (x : s) (y : t) ↦ ∫ z in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' Q x y, ‖Manifold.chartDensity I ρ x z‖ ∂μ) :=
    hG.congr fun p ↦ (hn p.1 p.1.2 p.2 p.2.2).symm
  have hQi : ∀ x : s, IntegrableOn (Manifold.chartDensity I ρ x)
      ((extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' (⋃ y : t, Q x y)) μ :=
    fun x ↦ by
      rw [hQU x]
      exact integrableOn_iUnion_of_summable_integral_norm
        (fun y ↦ hi x x.2 y y.2 ((hRi y y.2).mono_set (inter_subset_inter_right _
          (preimage_mono (subset_iUnion (fun x : s ↦ R x y) x)))))
        (hGQ.prod_factor x)
  have hMn : ∀ x : s, HasSum (fun y : t ↦ ∫ z in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' Q x y, ‖Manifold.chartDensity I ρ x z‖ ∂μ)
      (∫ z in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' (⋃ y : t, Q x y),
        ‖Manifold.chartDensity I ρ x z‖ ∂μ) := fun x ↦ by
    rw [hQU x]
    exact hasSum_integral_iUnion (fun y ↦ hQm x x.2 y y.2) (hQd' x)
      (by rw [← hQU x]; exact (hQi x).norm)
  have hMv : ∀ x : s, HasSum (fun y : t ↦ ∫ z in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' Q x y, Manifold.chartDensity I ρ x z ∂μ)
      (∫ z in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' (⋃ y : t, Q x y),
        Manifold.chartDensity I ρ x z ∂μ) := fun x ↦ by
    rw [hQU x]
    exact hasSum_integral_iUnion (fun y ↦ hQm x x.2 y y.2) (hQd' x)
      (by rw [← hQU x]; exact hQi x)
  have hρi : Manifold.DensityIntegrable I ρ :=
    ⟨(s, fun x ↦ ⋃ y : t, Q x y), hQ, fun x hx ↦ hQi ⟨x, hx⟩,
      hGQ.prod.congr fun x ↦ (hMn x).tsum_eq⟩
  refine ⟨hρi, ?_⟩
  rw [Manifold.densityIntegral_eq_tsum I hρi hQ, Manifold.densityIntegral_eq_tsum J hσi hR]
  by_cases hW : CompleteSpace W
  swap
  · simp [integral_of_not_completeSpace hW]
  calc ∑' x : s, ∫ z in (extChartAt I (x : M)).target ∩
        (extChartAt I (x : M)).symm ⁻¹' (⋃ y : t, Q x y), Manifold.chartDensity I ρ x z ∂μ
      = ∑' (x : s) (y : t), ∫ v in (extChartAt J (y : N)).target ∩
          (extChartAt J (y : N)).symm ⁻¹' R x y, Manifold.chartDensity J σ y v ∂ν :=
        tsum_congr fun x ↦ (hMv x).tsum_eq.symm.trans (tsum_congr fun y ↦ he x x.2 y y.2)
    _ = ∑' (y : t) (x : s), ∫ v in (extChartAt J (y : N)).target ∩
          (extChartAt J (y : N)).symm ⁻¹' R x y, Manifold.chartDensity J σ y v ∂ν :=
        (hG.of_norm_bounded fun _ ↦ norm_integral_le_integral_norm _).tsum_comm.symm
    _ = _ := tsum_congr fun y ↦ (hNv y).tsum_eq

end Naturality
