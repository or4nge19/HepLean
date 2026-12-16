/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.BumpFunction.Convergence
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Density
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Polyhedral
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Pullback
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.DifferentialForm.Polyhedron
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.DifferentialForm.PolyhedronApprox
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Instances.Sign
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.FiniteDimension
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IsManifold.DiscreteProd
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.LinearIndependent.Lemmas
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.ChartedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IsManifold.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IsManifold.InteriorBoundary
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Connected.LocallyConnected
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.MetricSpace.Lipschitz
public import PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Function.Jacobian
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Compactness.Lindelof

/-!
# Stokes on a model space

The boundary term for a locally polyhedral set can be computed sheet by sheet.

## i. Overview

The model formula relates integration of the exterior derivative to the pullback along
a parametrization of the regular boundary.

## ii. Key results

* `DifferentialForm.densityIntegral_extDeriv_polyhedron_eq` gives the model space formula.

## iii. Table of contents

- A. The boundary term in the model space

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 11.2.1, 11.2.3,
  11.3.2 and 11.3.4.
* N. Bourbaki, *General Topology*, Chapters 1–4, I §11.7 (the Poincaré–Volterra theorem).
-/

/-!
## A. The boundary term in the model space
-/

@[expose] public section

open Bundle Set Filter Metric Module Function MeasureTheory
open scoped Manifold ContDiff Topology NNReal

noncomputable section

section Factor

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] (I₀ : ModelWithCorners ℝ E₀ H₀)
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Let `f₁ ∘ g = f` on `Q` and `p = (extChartAt I₀ y).symm z`. If `f` and `f₁` are
differentiable at `p` and `g p`, `mfderiv f₁ (g p)` is injective and `D` factors
`mfderiv f p` through it, and the reading of `g` between the charts at `y` and `a` is continuous
within the reading of `Q`, then that reading has derivative `D` (read in the charts) within the
reading of `Q`. No differentiability of `g` off `Q` is asked. -/
lemma Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm_of_comp_eq {f : M₀ → M}
    {f₁ : M₁ → M} {g : M₀ → M₁} {y : M₀} {a : M₁} {Q : Set M₀}
    (hQ : Q ⊆ (extChartAt I₀ y).source ∩ g ⁻¹' (extChartAt I₁ a).source)
    (hfg : ∀ q ∈ Q, f₁ (g q) = f q) {z : E₀}
    (hz : z ∈ (extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹' Q)
    (hf : MDifferentiableAt I₀ I f ((extChartAt I₀ y).symm z))
    (hf₁ : MDifferentiableAt I₁ I f₁ (g ((extChartAt I₀ y).symm z)))
    (hinj : Injective (mfderiv I₁ I f₁ (g ((extChartAt I₀ y).symm z))))
    {D : E₀ →L[ℝ] E₁}
    (hD : ∀ v, mfderiv I₁ I f₁ (g ((extChartAt I₀ y).symm z)) (D v) =
      mfderiv I₀ I f ((extChartAt I₀ y).symm z) v)
    (hg : ContinuousWithinAt (extChartAt I₁ a ∘ g ∘ (extChartAt I₀ y).symm)
      ((extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹' Q) z) :
    HasFDerivWithinAt (extChartAt I₁ a ∘ g ∘ (extChartAt I₀ y).symm)
      ((tangentCoordChange I₁ (g ((extChartAt I₀ y).symm z)) a
        (g ((extChartAt I₀ y).symm z))).comp
          (D.comp (tangentCoordChange I₀ y ((extChartAt I₀ y).symm z)
            ((extChartAt I₀ y).symm z))))
      ((extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹' Q) z := by
  set p := (extChartAt I₀ y).symm z with hp
  have hga : g p ∈ (extChartAt I₁ a).source := (hQ hz.2).2
  have hx1 : f₁ (g p) = f p := hfg p hz.2
  have hF₁ := Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm I₁ I (f := f₁) (x := a)
    (y := f p) ((extChartAt I₁ a).map_source hga)
    (by rwa [(extChartAt I₁ a).left_inv hga])
    (by rw [(extChartAt I₁ a).left_inv hga, hx1]; exact mem_extChartAt_source (f p))
  rw [(extChartAt I₁ a).left_inv hga] at hF₁
  have hF := Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm I₀ I (f := f) (x := y)
    (y := f p) hz.1 hf (mem_extChartAt_source (f p))
  have htcc : ∀ w, tangentCoordChange I₁ a (g p) (g p)
      (tangentCoordChange I₁ (g p) a (g p) w) = w := fun w ↦ by
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hga⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _)]
  have hfx : f₁ (g p) ∈ (extChartAt I (f p)).source := by
    rw [hx1]
    exact mem_extChartAt_source (f p)
  refine HasFDerivWithinAt.of_comp_of_isEmbedding
    (h := extChartAt I (f p) ∘ f ∘ (extChartAt I₀ y).symm)
    (hg.tendsto_nhdsWithin (t := range I₁) fun z' hz' ↦
      extChartAt_target_subset_range a ((extChartAt I₁ a).map_source (hQ hz'.2).2)) hF₁
    ?_ ?_ (eventually_nhdsWithin_of_forall fun z' hz' ↦ ?_) hz
  · have h1 : LeftInverse (tangentCoordChange I (f p) (f₁ (g p)) (f₁ (g p)))
        (tangentCoordChange I (f₁ (g p)) (f p) (f₁ (g p))) := fun w ↦ by
      rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hfx⟩, mem_extChartAt_source _⟩,
        tangentCoordChange_self (mem_extChartAt_source _)]
    have h2 : LeftInverse (tangentCoordChange I₁ (g p) a (g p))
        (tangentCoordChange I₁ a (g p) (g p)) := fun w ↦ by
      rw [tangentCoordChange_comp ⟨⟨hga, mem_extChartAt_source _⟩, hga⟩,
        tangentCoordChange_self hga]
    have hB : Injective ((tangentCoordChange I (f₁ (g p)) (f p) (f₁ (g p))).comp
        ((mfderiv I₁ I f₁ (g p)).comp (tangentCoordChange I₁ a (g p) (g p))) : E₁ →L[ℝ] E) :=
      fun w w' h ↦ h2.injective (hinj (h1.injective h))
    exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hB)).isEmbedding
  · refine (hF.mono (inter_subset_left.trans (extChartAt_target_subset_range y))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ (?_ : tangentCoordChange I (f p) (f p) (f p)
        (mfderiv I₀ I f p (tangentCoordChange I₀ y p p v)) = tangentCoordChange I (f₁ (g p)) (f p)
          (f₁ (g p)) (mfderiv I₁ I f₁ (g p) (tangentCoordChange I₁ a (g p) (g p)
            (tangentCoordChange I₁ (g p) a (g p) (D (tangentCoordChange I₀ y p p v)))))))
    rw [htcc, hD, hx1]
  · simp only [comp_apply, (extChartAt I₁ a).left_inv (hQ hz'.2).2, hfg _ hz'.2]

end Factor

section BoundarySide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)] [Fact (finrank ℝ E₁ = k)]

omit [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] [IsManifold I₀ 1 M₀] [Fact (finrank ℝ E₀ = k)] in
/-- The boundary density read through an outward vector: where the orientation `ĩ` of `f` is
outward-first along `u`, the pulled-back oriented density of a twisted form `η` on a frame `b` is
`ζ.frameSign (u, T f b) • η ζ (T f b)` for every orientation `ζ` of the model. -/
lemma DifferentialForm.orientedDensity_pullback_eq_frameSign_cons [FiniteDimensional ℝ E₀]
    [Fact (finrank ℝ E₀ = k)]
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {f : M₀ → M}
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (o₀ : M₀ → Orientation ℝ E₀ (Fin k)) {y : M₀} {u : E}
    (hy : ∀ ξ (w : Fin k → E₀),
      ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    (ζ : Orientation ℝ E (Fin (k + 1))) (b : Fin k → E₀) :
    DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) y b =
      ζ.frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (b l)) •
        η (f y) ζ (fun l ↦ mfderiv I₀ I f y (b l)) := by
  have h1 : DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) y b =
      (o₀ y).frameSign b • η (f y) (ĩ y (o₀ y)) (fun l ↦ mfderiv I₀ I f y (b l)) :=
    DifferentialForm.orientedDensity_apply I₀ o₀ _ y b
  rw [h1, hy (o₀ y) b]
  rcases (ĩ y (o₀ y)).eq_or_eq_neg ζ
    ((Fintype.card_fin (k + 1)).trans (Fact.out : finrank ℝ E = k + 1).symm) with h | h
  · rw [h]
  · rw [h, Orientation.frameSign_neg, hodd, ContinuousAlternatingMap.neg_apply, neg_smul_neg]

omit [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M] [MeasurableSpace E₀] [BorelSpace E₀]
  [IsManifold I₀ 1 M₀] in
/-- An outward-first orientation forces an immersion onto the boundary hyperplane: if every `u`
with `l u > 0` makes `ĩ` outward-first for `f` at `y`, then `mfderiv f y` is injective with range
`ker l`. -/
lemma Manifold.injective_mfderiv_and_mem_range_iff {f : M₀ → M} {y : M₀}
    {ĩ : Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))} {l : E →L[ℝ] ℝ} (hl : l ≠ 0)
    (hy : ∀ u, 0 < l u → ∀ ξ (w : Fin k → E₀),
      ξ.frameSign w = (ĩ ξ).frameSign (Fin.cons u fun i ↦ mfderiv I₀ I f y (w i))) :
    Injective (mfderiv I₀ I f y) ∧ ∀ w : E, l w = 0 ↔ ∃ v, mfderiv I₀ I f y v = w := by
  set D : E₀ →L[ℝ] E := mfderiv I₀ I f y
  set b := finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)
  obtain ⟨hinj, hrange⟩ := LinearMap.injective_and_range_eq_ker (Fact.out : finrank ℝ E = k + 1)
    b (D : E₀ →ₗ[ℝ] E) (l := (l : E →ₗ[ℝ] ℝ)) (fun h0 ↦ hl (ContinuousLinearMap.coe_injective h0))
    fun u hu ↦ (ĩ b.orientation).linearIndependent_of_frameSign_ne_zero
      (v := Fin.cons u fun i ↦ D (b i)) fun h0 ↦ by
        simpa [Module.Basis.frameSign_orientation, Basis.det_self] using
          (hy u hu b.orientation b).trans h0
  refine ⟨hinj, fun w ↦ ?_⟩
  have hw := SetLike.ext_iff.1 hrange w
  rw [LinearMap.mem_range, LinearMap.mem_ker] at hw
  exact hw.symm

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fact (finrank ℝ E = k + 1)]
  [Fact (finrank ℝ E₀ = k)] in
/-- Chart partitions along an immersed parametrization: for `f` `C¹` at the points of the
Lindelöf set `f ⁻¹' K`, `K` closed, with injective derivative off a chart-null set `N`, there are
a measurable chart-null hull `N' ⊇ N ∩ f ⁻¹' K` and a chart partition of `f ⁻¹' K \ N'` whose
pieces lie in open sets `V y` on which `f`, read between the charts at `y` and `f y`, is `C¹` and
antilipschitz. -/
lemma Manifold.exists_isChartPartition_antilipschitz {K : Set M} (hK : IsClosed K)
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hL : IsLindelof (f ⁻¹' K))
    {N : Set M₀}
    (hN : ∀ y₀, Measure.addHaar ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0)
    (hinj : ∀ y, f y ∈ K → y ∉ N → Injective (mfderiv I₀ I f y)) :
    ∃ (N' t : Set M₀) (V P : M₀ → Set M₀), N ∩ f ⁻¹' K ⊆ N' ∧
      (∀ y₀, MeasurableSet ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N') ∧
        Measure.addHaar ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N') = 0) ∧
      Manifold.IsChartPartition I₀ t P (f ⁻¹' K \ N') ∧ ⋃ y ∈ t, P y = f ⁻¹' K \ N' ∧
      ∀ y ∈ t, P y ⊆ V y ∧ IsOpen (V y) ∧
        V y ⊆ (extChartAt I₀ y).source ∩ f ⁻¹' (extChartAt I (f y)).source ∧
        (∀ p ∈ V y, ContMDiffAt I₀ I 1 f p) ∧ ∃ C : ℝ≥0,
          ∀ z ∈ (extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹' V y,
          ∀ z' ∈ (extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹' V y,
            dist z z' ≤ C * dist ((extChartAt I (f y) ∘ f ∘ (extChartAt I₀ y).symm) z)
              ((extChartAt I (f y) ∘ f ∘ (extChartAt I₀ y).symm) z') := by
  obtain ⟨N', hNN', hN'⟩ := Manifold.exists_superset_addHaar_eq_zero I₀ hL hN
  have hV : ∀ y ∈ f ⁻¹' K \ N', ∃ V : Set M₀, IsOpen V ∧ y ∈ V ∧
      V ⊆ (extChartAt I₀ y).source ∩ f ⁻¹' (extChartAt I (f y)).source ∧
      (∀ p ∈ V, ContMDiffAt I₀ I 1 f p) ∧ ∃ C : ℝ≥0,
        ∀ z ∈ (extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹' V,
        ∀ z' ∈ (extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹' V,
          dist z z' ≤ C * dist ((extChartAt I (f y) ∘ f ∘ (extChartAt I₀ y).symm) z)
            ((extChartAt I (f y) ∘ f ∘ (extChartAt I₀ y).symm) z') := fun y hy ↦
    Manifold.exists_isOpen_antilipschitz_extChartAt I₀ I (hf y hy.1)
      (hinj y hy.1 fun hyN ↦ hy.2 (hNN' ⟨hyN, hy.1⟩))
  choose! V hVo hyV hVs hVc hVK using hV
  obtain ⟨t, ht, htG, hGt⟩ := (Manifold.isLindelof_of_subset I₀ hL sdiff_subset).elim_nhds_subcover
    V fun y hy ↦ (hVo y hy).mem_nhds (hyV y hy)
  have hO : f ⁻¹' K ⊆ interior {p | ContinuousAt f p} := fun p hp ↦
    mem_interior_iff_mem_nhds.2 (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hf p hp)).mono
      fun _ hq ↦ hq.continuousAt)
  have hmK : ∀ x : M₀, MeasurableSet
      ((extChartAt I₀ x).target ∩ (extChartAt I₀ x).symm ⁻¹' (f ⁻¹' K)) := fun x ↦ by
    rw [← inter_eq_right.2 hO]
    exact Manifold.measurableSet_extChartAt_target_inter_preimage I₀ hK isOpen_interior
      (fun p hp ↦ ContinuousAt.continuousWithinAt (interior_subset hp)) x
  obtain ⟨P, hP, hPU, hPV⟩ := Manifold.exists_isChartPartition_of_subset I₀ ht
    (fun y hy ↦ hVo y (htG y hy)) (fun y hy ↦ (hVs y (htG y hy)).trans inter_subset_left) hGt
    fun y _ ↦ by
      rw [preimage_sdiff, inter_sdiff_distrib_left]
      exact (hmK y).diff (hN' y).1
  exact ⟨N', t, V, P, hNN', hN', hP, hPU, fun y hy ↦ ⟨hPV y hy, hVo y (htG y hy),
    hVs y (htG y hy), hVc y (htG y hy), hVK y (htG y hy)⟩⟩

omit [FiniteDimensional ℝ E] [Fact (finrank ℝ E = k + 1)] in
/-- Where two parametrizations fail to match, the first is chart-null: the points of
`f ⁻¹' K` off `N'` whose image is not the image of a point of `f₁ ⁻¹' K` off `N₁'` land in
`∂A ∩ K \ range f₁` (`H^k`-null, `hcov₁`) or in `f₁ '' (N₁' ∩ f₁ ⁻¹' K)` (`H^k`-null: `f₁` is
`C¹`, `N₁'` chart-null, `f₁ ⁻¹' K` Lindelöf), and `f` pulls `H^k`-null sets back to chart-null
sets on its antilipschitz pieces. -/
lemma Manifold.addHaar_extChartAt_target_inter_preimage_sdiff_eq_zero {A K : Set M}
    {f : M₀ → M} {f₁ : M₁ → M}
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    (hf₁ : ∀ y, f₁ y ∈ K → ContMDiffAt I₁ I 1 f₁ y) (hL₁ : IsLindelof (f₁ ⁻¹' K))
    (hcov₁ : ∀ x₀ : M, μH[k] (extChartAt I x₀ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f₁ ∩ (extChartAt I x₀).source)) = 0)
    {N' : Set M₀}
    (hN' : ∀ y₀, Measure.addHaar ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N') = 0)
    {N₁' : Set M₁}
    (hN₁' : ∀ a₀, Measure.addHaar ((extChartAt I₁ a₀).target ∩ (extChartAt I₁ a₀).symm ⁻¹' N₁') = 0)
    {t : Set M₀} (ht : t.Countable) {V : M₀ → Set M₀} (hG : f ⁻¹' K \ N' ⊆ ⋃ y ∈ t, V y)
    (hV : ∀ y ∈ t, V y ⊆ (extChartAt I₀ y).source ∩ f ⁻¹' (extChartAt I (f y)).source ∧
      ∃ C : ℝ≥0, ∀ z ∈ (extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹' V y,
        ∀ z' ∈ (extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹' V y,
          dist z z' ≤ C * dist ((extChartAt I (f y) ∘ f ∘ (extChartAt I₀ y).symm) z)
            ((extChartAt I (f y) ∘ f ∘ (extChartAt I₀ y).symm) z')) (y₀ : M₀) :
    Measure.addHaar ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹'
      (f ⁻¹' K \ ((f ⁻¹' K \ N') ∩ f ⁻¹' (f₁ '' (f₁ ⁻¹' K \ N₁'))))) = 0 := by
  have hZ : ∀ x : M, μH[k] (extChartAt I x '' ((((Manifold.regularBoundary I 1 A ∩ K) \ range f₁) ∪
      f₁ '' (N₁' ∩ f₁ ⁻¹' K)) ∩ (extChartAt I x).source)) = 0 := fun x ↦ by
    rw [union_inter_distrib_right, image_union]
    exact measure_union_null (hcov₁ x) (Manifold.hausdorffMeasure_extChartAt_image_eq_zero I₁ I
      (Fact.out : finrank ℝ E₁ = k) hL₁ (fun y hy ↦ hf₁ y hy) inter_subset_right
      (fun a ↦ measure_mono_null (inter_subset_inter_right _ (preimage_mono inter_subset_left))
        (hN₁' a)) x)
  have hsub : f ⁻¹' K \ ((f ⁻¹' K \ N') ∩ f ⁻¹' (f₁ '' (f₁ ⁻¹' K \ N₁'))) ⊆
      N' ∪ ⋃ y ∈ t, (V y ∩ f ⁻¹' (((Manifold.regularBoundary I 1 A ∩ K) \ range f₁) ∪
        f₁ '' (N₁' ∩ f₁ ⁻¹' K))) := by
    rintro p ⟨hpK, hpn⟩
    by_cases hpN : p ∈ N'
    · exact Or.inl hpN
    obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (hG ⟨hpK, hpN⟩)
    refine Or.inr (mem_iUnion₂.2 ⟨y, hy, hpy, ?_⟩)
    by_cases hr : f p ∈ range f₁
    · obtain ⟨b, hb⟩ := hr
      exact Or.inr ⟨b, ⟨not_not.1 fun hbN ↦ hpn ⟨⟨hpK, hpN⟩, b, ⟨mem_preimage.2 (hb ▸ hpK), hbN⟩,
        hb⟩, mem_preimage.2 (hb ▸ hpK)⟩, hb⟩
    · exact Or.inl ⟨⟨hfr p hpK, hpK⟩, hr⟩
  refine measure_mono_null (inter_subset_inter_right _ (preimage_mono hsub)) ?_
  rw [preimage_union, inter_union_distrib_left, preimage_iUnion₂, inter_iUnion₂]
  refine measure_union_null (hN' y₀) ((measure_biUnion_null_iff ht).2 fun y hy ↦ ?_)
  obtain ⟨hVs, C, hC⟩ := hV y hy
  exact Manifold.addHaar_extChartAt_target_inter_eq_zero I₀
    (inter_subset_left.trans (hVs.trans inter_subset_left))
    (Manifold.addHaar_extChartAt_target_inter_inter_preimage_eq_zero I₀ I
      (Fact.out : finrank ℝ E₀ = k) hVs hC (hZ (f y))) y₀

/-- If the boundary density of `f₁` is integrable, so is that of `f`, with the same integral: one
direction of `DifferentialForm.densityIntegral_pullback_eq_of_regularBoundary`. The overlap
`g = f₁⁻¹ ∘ f` is differentiable within matched chart pieces
(`Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm_of_comp_eq`), both densities are the
boundary density read through one outward vector
(`DifferentialForm.orientedDensity_pullback_eq_frameSign_cons`), and the unmatched parts are
chart-null (`Manifold.addHaar_extChartAt_target_inter_preimage_sdiff_eq_zero`). -/
lemma DifferentialForm.densityIntegral_pullback_eq_of_densityIntegrable
    {A K : Set M} (hK : IsClosed K)
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) (hηK : ∀ x ∉ K, η x = 0)
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hL : IsLindelof (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    (hcov : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₀).source)) = 0)
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    {f₁ : M₁ → M} (hf₁ : ∀ y, f₁ y ∈ K → ContMDiffAt I₁ I 1 f₁ y) (hfi₁ : InjOn f₁ (f₁ ⁻¹' K))
    (hL₁ : IsLindelof (f₁ ⁻¹' K))
    (hfr₁ : ∀ y, f₁ y ∈ K → f₁ y ∈ Manifold.regularBoundary I 1 A)
    (hcov₁ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f₁ ∩ (extChartAt I x₀).source)) = 0)
    {ĩ₁ : M₁ → Orientation ℝ E₁ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hout₁ : ∃ N : Set M₁, (∀ y₀ : M₁, Measure.addHaar
      ((extChartAt I₁ y₀).target ∩ (extChartAt I₁ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f₁ y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₁),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f₁ y) (f₁ y) + t • v ∉
          extChartAt I (f₁ y) '' (A ∩ (extChartAt I (f₁ y)).source)) →
        ξ.frameSign w = (ĩ₁ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₁ I f₁ y (w l)))
    (o₀ : M₀ → Orientation ℝ E₀ (Fin k)) (o₁ : M₁ → Orientation ℝ E₁ (Fin k))
    (h₁ : Manifold.DensityIntegrable I₁ (DifferentialForm.orientedDensity I₁ o₁ fun y ↦
      DifferentialForm.pullback I₁ I f₁ (fun x ↦ η x (ĩ₁ y (o₁ y))) y)) :
    Manifold.DensityIntegrable I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) ∧
      Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) =
      Manifold.densityIntegral I₁ (DifferentialForm.orientedDensity I₁ o₁ fun y ↦
        DifferentialForm.pullback I₁ I f₁ (fun x ↦ η x (ĩ₁ y (o₁ y))) y) := by
  set ρ₀ := DifferentialForm.orientedDensity I₀ o₀ fun y ↦
    DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y with hρ₀def
  set ρ₁ := DifferentialForm.orientedDensity I₁ o₁ fun y ↦
    DifferentialForm.pullback I₁ I f₁ (fun x ↦ η x (ĩ₁ y (o₁ y))) y with hρ₁def
  obtain ⟨N, hN, hNo⟩ := hout
  obtain ⟨N₁, hN₁, hN₁o⟩ := hout₁
  choose! L hL0 hLout using fun x (hx : x ∈ Manifold.regularBoundary I 1 A) ↦
    Manifold.exists_outward_of_mem_regularBoundary I hx
  have hU : ∀ x ∈ Manifold.regularBoundary I 1 A, ∃ u, 0 < L x u := fun x hx ↦ by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hL0 x hx)
    exact ⟨(L x v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]; exact one_pos⟩
  choose! U hU using hU
  have hI₀ : ∀ y, f y ∈ K → y ∉ N → Injective (mfderiv I₀ I f y) ∧
      ∀ w : E, L (f y) w = 0 ↔ ∃ v, mfderiv I₀ I f y v = w := fun y hyK hyN ↦
    Manifold.injective_mfderiv_and_mem_range_iff I (hL0 _ (hfr y hyK)) fun u hu ξ w ↦
      hNo y hyK hyN ξ u w (hLout _ (hfr y hyK) u hu)
  have hI₁ : ∀ y, f₁ y ∈ K → y ∉ N₁ → Injective (mfderiv I₁ I f₁ y) ∧
      ∀ w : E, L (f₁ y) w = 0 ↔ ∃ v, mfderiv I₁ I f₁ y v = w := fun y hyK hyN ↦
    Manifold.injective_mfderiv_and_mem_range_iff I (hL0 _ (hfr₁ y hyK)) fun u hu ξ w ↦
      hN₁o y hyK hyN ξ u w (hLout _ (hfr₁ y hyK) u hu)
  obtain ⟨N', t₀, V₀, P₀, hNN', hN', hP₀, hP₀U, hP₀V⟩ :=
    Manifold.exists_isChartPartition_antilipschitz I hK hf hL hN fun y hyK hyN ↦
      (hI₀ y hyK hyN).1
  obtain ⟨N₁', t₁, V₁, P₁, hNN₁', hN₁', hP₁, hP₁U, hP₁V⟩ :=
    Manifold.exists_isChartPartition_antilipschitz I hK hf₁ hL₁ hN₁ fun y hyK hyN ↦
      (hI₁ y hyK hyN).1
  have : Countable t₀ := hP₀.1.to_subtype
  have : Countable t₁ := hP₁.1.to_subtype
  have hP₀G : ∀ y ∈ t₀, P₀ y ⊆ f ⁻¹' K \ N' := fun y hy p hp ↦ by
    rw [← hP₀U]
    exact mem_iUnion₂.2 ⟨y, hy, hp⟩
  have hP₁G : ∀ a ∈ t₁, P₁ a ⊆ f₁ ⁻¹' K \ N₁' := fun a ha b hb ↦ by
    rw [← hP₁U]
    exact mem_iUnion₂.2 ⟨a, ha, hb⟩
  have hGN : ∀ p ∈ f ⁻¹' K \ N', p ∉ N := fun p hp hpN ↦ hp.2 (hNN' ⟨hpN, hp.1⟩)
  have hGN₁ : ∀ b ∈ f₁ ⁻¹' K \ N₁', b ∉ N₁ := fun b hb hbN ↦ hb.2 (hNN₁' ⟨hbN, hb.1⟩)
  have hQm : ∀ y ∈ t₀, ∀ a ∈ t₁, MeasurableSet ((extChartAt I₀ y).target ∩
      (extChartAt I₀ y).symm ⁻¹' (P₀ y ∩ f ⁻¹' (f₁ '' P₁ a))) := fun y hy a ha ↦
    Manifold.measurableSet_extChartAt_target_inter_inter_preimage I₀ I
      ((hP₀V y hy).1.trans (hP₀V y hy).2.2.1) (hP₀.2.1 y hy)
      (fun p hp ↦ ((hP₀V y hy).2.2.2.1 p ((hP₀V y hy).1 hp)).continuousAt.continuousWithinAt)
      (Manifold.measurableSet_extChartAt_target_inter I
        (image_subset_iff.2 fun b hb ↦ ((hP₁V a ha).2.2.1 ((hP₁V a ha).1 hb)).2)
        (Manifold.measurableSet_extChartAt_target_inter_image I₁ I
          ((hP₁V a ha).1.trans (hP₁V a ha).2.2.1) (hP₁.2.1 a ha)
          (fun b hb ↦ ((hP₁V a ha).2.2.2.1 b ((hP₁V a ha).1 hb)).continuousAt.continuousWithinAt)
          (hfi₁.mono fun b hb ↦ (hP₁G a ha hb).1)) (f y))
  have hRm : ∀ y ∈ t₀, ∀ a ∈ t₁, MeasurableSet ((extChartAt I₁ a).target ∩
      (extChartAt I₁ a).symm ⁻¹' (P₁ a ∩ f₁ ⁻¹' (f '' P₀ y))) := fun y hy a ha ↦
    Manifold.measurableSet_extChartAt_target_inter_inter_preimage I₁ I
      ((hP₁V a ha).1.trans (hP₁V a ha).2.2.1) (hP₁.2.1 a ha)
      (fun b hb ↦ ((hP₁V a ha).2.2.2.1 b ((hP₁V a ha).1 hb)).continuousAt.continuousWithinAt)
      (Manifold.measurableSet_extChartAt_target_inter I
        (image_subset_iff.2 fun p hp ↦ ((hP₀V y hy).2.2.1 ((hP₀V y hy).1 hp)).2)
        (Manifold.measurableSet_extChartAt_target_inter_image I₀ I
          ((hP₀V y hy).1.trans (hP₀V y hy).2.2.1) (hP₀.2.1 y hy)
          (fun p hp ↦ ((hP₀V y hy).2.2.2.1 p ((hP₀V y hy).1 hp)).continuousAt.continuousWithinAt)
          (hfi.mono fun p hp ↦ (hP₀G y hy hp).1)) (f₁ a))
  have hρ₀K : ∀ p, ρ₀ p ≠ 0 → f p ∈ K := fun p hp ↦ not_not.1 fun h ↦ hp
    (Module.Density.ext fun b ↦ by
      simp [hρ₀def, DifferentialForm.orientedDensity_apply, DifferentialForm.pullback_apply,
        hηK _ h])
  have hρ₁K : ∀ b, ρ₁ b ≠ 0 → f₁ b ∈ K := fun b hb ↦ not_not.1 fun h ↦ hb
    (Module.Density.ext fun c ↦ by
      simp [hρ₁def, DifferentialForm.orientedDensity_apply, DifferentialForm.pullback_apply,
        hηK _ h])
  have hQpart : Manifold.IsChartPartition I₀ t₀
      (fun y ↦ ⋃ a : t₁, P₀ y ∩ f ⁻¹' (f₁ '' P₁ a)) {p | ρ₀ p ≠ 0} := by
    refine ⟨hP₀.1, fun y hy ↦ ?_, fun y hy ↦ (iUnion_subset fun _ ↦ inter_subset_left).trans
      (hP₀.2.2.1 y hy), hP₀.2.2.2.1.mono fun y ↦ iUnion_subset fun _ ↦ inter_subset_left,
      fun y₀ ↦ measure_mono_null (inter_subset_inter_right _ (preimage_mono ?_))
        (Manifold.addHaar_extChartAt_target_inter_preimage_sdiff_eq_zero I hfr hf₁ hL₁ hcov₁
          (fun y₀ ↦ (hN' y₀).2) (fun a₀ ↦ (hN₁' a₀).2) hP₀.1
          (fun p hp ↦ by
            rw [← hP₀U] at hp
            obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 hp
            exact mem_iUnion₂.2 ⟨y, hy, (hP₀V y hy).1 hpy⟩)
          (fun y hy ↦ ⟨(hP₀V y hy).2.2.1, (hP₀V y hy).2.2.2.2⟩) y₀)⟩
    · rw [preimage_iUnion, inter_iUnion]
      exact MeasurableSet.iUnion fun a ↦ hQm y hy a a.2
    · rintro p ⟨hp0, hpn⟩
      refine ⟨hρ₀K p hp0, fun ⟨hpG, b, hbG, hbp⟩ ↦ hpn ?_⟩
      rw [← hP₀U] at hpG
      rw [← hP₁U] at hbG
      obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 hpG
      obtain ⟨a, ha, hba⟩ := mem_iUnion₂.1 hbG
      exact mem_iUnion₂.2 ⟨y, hy, mem_iUnion.2 ⟨⟨a, ha⟩, hpy, b, hba, hbp⟩⟩
  have hRpart : Manifold.IsChartPartition I₁ t₁
      (fun a ↦ ⋃ y : t₀, P₁ a ∩ f₁ ⁻¹' (f '' P₀ y)) {b | ρ₁ b ≠ 0} := by
    refine ⟨hP₁.1, fun a ha ↦ ?_, fun a ha ↦ (iUnion_subset fun _ ↦ inter_subset_left).trans
      (hP₁.2.2.1 a ha), hP₁.2.2.2.1.mono fun a ↦ iUnion_subset fun _ ↦ inter_subset_left,
      fun a₀ ↦ measure_mono_null (inter_subset_inter_right _ (preimage_mono ?_))
        (Manifold.addHaar_extChartAt_target_inter_preimage_sdiff_eq_zero I hfr₁ hf hL hcov
          (fun a₀ ↦ (hN₁' a₀).2) (fun y₀ ↦ (hN' y₀).2) hP₁.1
          (fun b hb ↦ by
            rw [← hP₁U] at hb
            obtain ⟨a, ha, hba⟩ := mem_iUnion₂.1 hb
            exact mem_iUnion₂.2 ⟨a, ha, (hP₁V a ha).1 hba⟩)
          (fun a ha ↦ ⟨(hP₁V a ha).2.2.1, (hP₁V a ha).2.2.2.2⟩) a₀)⟩
    · rw [preimage_iUnion, inter_iUnion]
      exact MeasurableSet.iUnion fun y ↦ hRm y y.2 a ha
    · rintro b ⟨hb0, hbn⟩
      refine ⟨hρ₁K b hb0, fun ⟨hbG, p, hpG, hpb⟩ ↦ hbn ?_⟩
      rw [← hP₁U] at hbG
      rw [← hP₀U] at hpG
      obtain ⟨a, ha, hba⟩ := mem_iUnion₂.1 hbG
      obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 hpG
      exact mem_iUnion₂.2 ⟨a, ha, mem_iUnion.2 ⟨⟨y, hy⟩, hba, p, hpy, hpb⟩⟩
  have hQd : ∀ y ∈ t₀, Pairwise (Disjoint on fun a : t₁ ↦ P₀ y ∩ f ⁻¹' (f₁ '' P₁ a)) :=
    fun y hy a a' haa' ↦ disjoint_left.2 fun p ⟨_, b, hb, hbp⟩ ⟨_, b', hb', hb'p⟩ ↦
      disjoint_left.1 (hP₁.2.2.2.1 a.2 a'.2 (Subtype.coe_injective.ne haa')) hb
        (hfi₁ (hP₁G a' a'.2 hb').1 (hP₁G a a.2 hb).1 (hb'p.trans hbp.symm) ▸ hb')
  have hRd : ∀ a ∈ t₁, Pairwise (Disjoint on fun y : t₀ ↦ P₁ a ∩ f₁ ⁻¹' (f '' P₀ y)) :=
    fun a ha y y' hyy' ↦ disjoint_left.2 fun b ⟨_, p, hp, hpb⟩ ⟨_, p', hp', hp'b⟩ ↦
      disjoint_left.1 (hP₀.2.2.2.1 y.2 y'.2 (Subtype.coe_injective.ne hyy')) hp
        (hfi (hP₀G y' y'.2 hp').1 (hP₀G y y.2 hp).1 (hp'b.trans hpb.symm) ▸ hp')
  set g : M₁ → M₀ → M₁ := fun a p ↦
    letI : Nonempty M₁ := ⟨a⟩
    Function.invFunOn f₁ (f₁ ⁻¹' K) (f p)
  have hg : ∀ a p b, b ∈ f₁ ⁻¹' K → f₁ b = f p → g a p = b := fun a p b hb hbp ↦
    letI : Nonempty M₁ := ⟨a⟩
    hfi₁ (invFunOn_mem ⟨b, hb, hbp⟩) hb ((invFunOn_eq ⟨b, hb, hbp⟩).trans hbp.symm)
  have hQg : ∀ y ∈ t₀, ∀ a ∈ t₁, ∀ p ∈ P₀ y ∩ f ⁻¹' (f₁ '' P₁ a),
      g a p ∈ P₁ a ∧ f₁ (g a p) = f p := by
    rintro y - a ha p ⟨-, b, hb, hbp⟩
    rw [hg a p b (hP₁G a ha hb).1 hbp]
    exact ⟨hb, hbp⟩
  have hDex : ∀ a p, ∃ D : E₀ →L[ℝ] E₁, p ∈ f ⁻¹' K \ N' → g a p ∈ f₁ ⁻¹' K \ N₁' →
      f₁ (g a p) = f p → ∀ v, mfderiv I₁ I f₁ (g a p) (D v) = mfderiv I₀ I f p v := fun a p ↦ by
    by_cases hp : p ∈ f ⁻¹' K \ N' ∧ g a p ∈ f₁ ⁻¹' K \ N₁' ∧ f₁ (g a p) = f p
    · obtain ⟨hpG, hgG, hx⟩ := hp
      obtain ⟨hinj₁, hr₁⟩ := hI₁ (g a p) hgG.1 (hGN₁ _ hgG)
      obtain ⟨-, hr₀⟩ := hI₀ p hpG.1 (hGN p hpG)
      set B : E₁ →L[ℝ] E := mfderiv I₁ I f₁ (g a p)
      set A₀ : E₀ →L[ℝ] E := mfderiv I₀ I f p
      obtain ⟨Bi, hBi⟩ := LinearMap.exists_leftInverse_of_injective (B : E₁ →ₗ[ℝ] E)
        (LinearMap.ker_eq_bot.2 hinj₁)
      refine ⟨(Bi ∘ₗ (A₀ : E₀ →ₗ[ℝ] E)).toContinuousLinearMap, fun _ _ _ v ↦ ?_⟩
      obtain ⟨w, hw⟩ := (hr₁ (A₀ v)).1 (by rw [hx]; exact (hr₀ _).2 ⟨v, rfl⟩)
      calc B (Bi (A₀ v)) = B (Bi (B w)) := congrArg (fun t ↦ B (Bi t)) hw.symm
        _ = B w := congrArg B (LinearMap.congr_fun hBi w)
        _ = A₀ v := hw
    · exact ⟨0, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hp⟩
  choose Dp hDp using hDex
  have hQs : ∀ y ∈ t₀, ∀ a ∈ t₁, P₀ y ∩ f ⁻¹' (f₁ '' P₁ a) ⊆
      (extChartAt I₀ y).source ∩ g a ⁻¹' (extChartAt I₁ a).source := fun y hy a ha p hp ↦
    ⟨((hP₀V y hy).2.2.1 ((hP₀V y hy).1 hp.1)).1,
      ((hP₁V a ha).2.2.1 ((hP₁V a ha).1 (hQg y hy a ha p hp).1)).1⟩
  have himg : ∀ y ∈ t₀, ∀ a ∈ t₁,
      g a '' (P₀ y ∩ f ⁻¹' (f₁ '' P₁ a)) = P₁ a ∩ f₁ ⁻¹' (f '' P₀ y) := fun y hy a ha ↦ by
    refine Subset.antisymm ?_ fun b ⟨hba, p, hp, hpb⟩ ↦
      ⟨p, ⟨hp, b, hba, hpb.symm⟩, hg a p b (hP₁G a ha hba).1 hpb.symm⟩
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hQg y hy a ha p hp).1, p, hp.1, (hQg y hy a ha p hp).2.symm⟩
  have hinjg : ∀ y ∈ t₀, ∀ a ∈ t₁, InjOn (g a) (P₀ y ∩ f ⁻¹' (f₁ '' P₁ a)) :=
    fun y hy a ha p hp p' hp' h ↦ hfi (hP₀G y hy hp.1).1 (hP₀G y hy hp'.1).1
      ((hQg y hy a ha p hp).2.symm.trans ((congrArg f₁ h).trans (hQg y hy a ha p' hp').2))
  have hGmem : ∀ y ∈ t₀, ∀ a ∈ t₁, ∀ z ∈ (extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹'
      (P₀ y ∩ f ⁻¹' (f₁ '' P₁ a)),
      (extChartAt I₁ a ∘ g a ∘ (extChartAt I₀ y).symm) z ∈
        (extChartAt I₁ a).target ∩ (extChartAt I₁ a).symm ⁻¹' V₁ a ∧
      (extChartAt I (f₁ a) ∘ f₁ ∘ (extChartAt I₁ a).symm)
        ((extChartAt I₁ a ∘ g a ∘ (extChartAt I₀ y).symm) z) =
      (extChartAt I (f₁ a) ∘ f ∘ (extChartAt I₀ y).symm) z := fun y hy a ha z hz ↦
    ⟨⟨(extChartAt I₁ a).map_source ((hP₁V a ha).2.2.1 ((hP₁V a ha).1
        (hQg y hy a ha _ hz.2).1)).1, by
      rw [mem_preimage, comp_apply, comp_apply, (extChartAt I₁ a).left_inv
        ((hP₁V a ha).2.2.1 ((hP₁V a ha).1 (hQg y hy a ha _ hz.2).1)).1]
      exact (hP₁V a ha).1 (hQg y hy a ha _ hz.2).1⟩, by
      simp only [comp_apply, (extChartAt I₁ a).left_inv ((hP₁V a ha).2.2.1 ((hP₁V a ha).1
        (hQg y hy a ha _ hz.2).1)).1, (hQg y hy a ha _ hz.2).2]⟩
  have hH : ∀ y ∈ t₀, ∀ a ∈ t₁, ∀ z ∈ (extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹'
      (P₀ y ∩ f ⁻¹' (f₁ '' P₁ a)),
      ContinuousWithinAt (extChartAt I (f₁ a) ∘ f ∘ (extChartAt I₀ y).symm)
        ((extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹' (P₀ y ∩ f ⁻¹' (f₁ '' P₁ a))) z :=
    fun y hy a ha z hz ↦ ContinuousAt.comp_continuousWithinAt
      (continuousAt_extChartAt' (by
        rw [comp_apply, ← (hQg y hy a ha _ hz.2).2]
        exact ((hP₁V a ha).2.2.1 ((hP₁V a ha).1 (hQg y hy a ha _ hz.2).1)).2))
      (ContinuousAt.comp_continuousWithinAt
        ((hP₀V y hy).2.2.2.1 _ ((hP₀V y hy).1 hz.2.1)).continuousAt
        (((continuousOn_extChartAt_symm y) z hz.1).mono inter_subset_left))
  have hcont : ∀ y ∈ t₀, ∀ a ∈ t₁, ∀ z ∈ (extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹'
      (P₀ y ∩ f ⁻¹' (f₁ '' P₁ a)),
      ContinuousWithinAt (extChartAt I₁ a ∘ g a ∘ (extChartAt I₀ y).symm)
        ((extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹' (P₀ y ∩ f ⁻¹' (f₁ '' P₁ a))) z :=
    fun y hy a ha z hz ↦ by
      obtain ⟨-, -, -, -, C, hC⟩ := hP₁V a ha
      rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (g := fun z' ↦ (C : ℝ) *
        dist ((extChartAt I (f₁ a) ∘ f ∘ (extChartAt I₀ y).symm) z')
          ((extChartAt I (f₁ a) ∘ f ∘ (extChartAt I₀ y).symm) z))
        (Eventually.of_forall fun _ ↦ dist_nonneg)
        (eventually_nhdsWithin_of_forall fun z' hz' ↦ ?_) ?_
      · rw [← (hGmem y hy a ha z' hz').2, ← (hGmem y hy a ha z hz).2]
        exact hC _ (hGmem y hy a ha z' hz').1 _ (hGmem y hy a ha z hz).1
      · simpa using (tendsto_iff_dist_tendsto_zero.1 (hH y hy a ha z hz)).const_mul (C : ℝ)
  have hd : ∀ y ∈ t₀, ∀ a ∈ t₁, ∀ z ∈ (extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹'
      (P₀ y ∩ f ⁻¹' (f₁ '' P₁ a)),
      HasFDerivWithinAt (extChartAt I₁ a ∘ g a ∘ (extChartAt I₀ y).symm)
        ((tangentCoordChange I₁ (g a ((extChartAt I₀ y).symm z)) a
          (g a ((extChartAt I₀ y).symm z))).comp ((Dp a ((extChartAt I₀ y).symm z)).comp
            (tangentCoordChange I₀ y ((extChartAt I₀ y).symm z) ((extChartAt I₀ y).symm z))))
        ((extChartAt I₀ y).target ∩ (extChartAt I₀ y).symm ⁻¹' (P₀ y ∩ f ⁻¹' (f₁ '' P₁ a))) z :=
    fun y hy a ha z hz ↦ Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm_of_comp_eq I₀ I₁ I
      (hQs y hy a ha) (fun q hq ↦ (hQg y hy a ha q hq).2) hz
      (((hP₀V y hy).2.2.2.1 _ ((hP₀V y hy).1 hz.2.1)).mdifferentiableAt one_ne_zero)
      (((hP₁V a ha).2.2.2.1 _ ((hP₁V a ha).1 (hQg y hy a ha _ hz.2).1)).mdifferentiableAt
        one_ne_zero)
      (hI₁ _ (hP₁G a ha (hQg y hy a ha _ hz.2).1).1
        (hGN₁ _ (hP₁G a ha (hQg y hy a ha _ hz.2).1))).1
      (hDp a _ (hP₀G y hy hz.2.1) (hP₁G a ha (hQg y hy a ha _ hz.2).1) (hQg y hy a ha _ hz.2).2)
      (hcont y hy a ha z hz)
  set ζ := (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).orientation
  have hρeq₀ : ∀ p, f p ∈ K → p ∉ N → ∀ b : Fin k → E₀,
      ρ₀ p b = ζ.frameSign (Fin.cons (U (f p)) fun l ↦ mfderiv I₀ I f p (b l)) •
        η (f p) ζ (fun l ↦ mfderiv I₀ I f p (b l)) := fun p hpK hpN b ↦
    DifferentialForm.orientedDensity_pullback_eq_frameSign_cons I hodd o₀
      (fun ξ w ↦ hNo p hpK hpN ξ (U (f p)) w (hLout (f p) (hfr p hpK) (U (f p))
        (hU (f p) (hfr p hpK)))) ζ b
  have hρeq₁ : ∀ q, f₁ q ∈ K → q ∉ N₁ → ∀ c : Fin k → E₁,
      ρ₁ q c = ζ.frameSign (Fin.cons (U (f₁ q)) fun l ↦ mfderiv I₁ I f₁ q (c l)) •
        η (f₁ q) ζ (fun l ↦ mfderiv I₁ I f₁ q (c l)) := fun q hqK hqN c ↦
    DifferentialForm.orientedDensity_pullback_eq_frameSign_cons I hodd o₁
      (fun ξ w ↦ hN₁o q hqK hqN ξ (U (f₁ q)) w (hLout (f₁ q) (hfr₁ q hqK) (U (f₁ q))
        (hU (f₁ q) (hfr₁ q hqK)))) ζ c
  have hpt : ∀ y ∈ t₀, ∀ a ∈ t₁, ∀ p ∈ P₀ y ∩ f ⁻¹' (f₁ '' P₁ a), ∀ b : Fin k → E₀,
      ρ₀ p b = ρ₁ (g a p) (⇑(Dp a p) ∘ b) := fun y hy a ha p hp b ↦
    (hρeq₀ p (hP₀G y hy hp.1).1 (hGN p (hP₀G y hy hp.1)) b).trans (Eq.trans (by
      simp only [Function.comp_apply, hDp a p (hP₀G y hy hp.1) (hP₁G a ha (hQg y hy a ha p hp).1)
        (hQg y hy a ha p hp).2]
      rw [(hQg y hy a ha p hp).2])
      (hρeq₁ (g a p) (hP₁G a ha (hQg y hy a ha p hp).1).1
        (hGN₁ _ (hP₁G a ha (hQg y hy a ha p hp).1)) (⇑(Dp a p) ∘ b)).symm)
  refine Manifold.densityIntegrable_and_densityIntegral_eq_of_matched I₀ I₁
    (Q := fun y a ↦ P₀ y ∩ f ⁻¹' (f₁ '' P₁ a)) (R := fun y a ↦ P₁ a ∩ f₁ ⁻¹' (f '' P₀ y))
    hQpart hRpart hQm hRm hQd hRd (fun y hy a ha hR ↦ ?_) (fun y hy a ha ↦ ?_)
    (fun y hy a ha ↦ ?_) h₁
  · rw [← himg y hy a ha] at hR
    exact ((Manifold.integrableOn_chartDensity_comp_iff_of_hasFDerivWithinAt I₀ I₁
      (fun p ↦ Dp a p) (hQs y hy a ha) (hQm y hy a ha) (hd y hy a ha) (hinjg y hy a ha)).1
        hR).congr_fun (fun z hz ↦ (Manifold.chartDensity_comap I₀ I₁ _ _ _ _).trans
          (hpt y hy a ha _ hz.2 _).symm) (hQm y hy a ha)
  · rw [← himg y hy a ha]
    exact (setIntegral_congr_fun (hQm y hy a ha) fun z hz ↦
      (congrArg norm (hpt y hy a ha _ hz.2 _)).trans
        (Manifold.chartDensity_comap I₀ I₁ _ (fun b ↦ (ρ₁ b).normDensity) _ _).symm).trans
        (Manifold.setIntegral_chartDensity_comp_of_hasFDerivWithinAt I₀ I₁
          (ρ := fun b ↦ (ρ₁ b).normDensity) (fun p ↦ Dp a p) (hQs y hy a ha) (hQm y hy a ha)
            (hd y hy a ha) (hinjg y hy a ha)).symm
  · rw [← himg y hy a ha, Manifold.setIntegral_chartDensity_comp_of_hasFDerivWithinAt I₀ I₁
      (fun p ↦ Dp a p) (hQs y hy a ha) (hQm y hy a ha) (hd y hy a ha) (hinjg y hy a ha)]
    exact setIntegral_congr_fun (hQm y hy a ha) fun z hz ↦
      (hpt y hy a ha _ hz.2 _).trans (Manifold.chartDensity_comap I₀ I₁ _ _ _ _).symm

/-- The boundary side of the Stokes formula does not depend on the parametrization: two
parametrizations `f`, `f₁` of `∂A ∩ K` up to an `H^k`-null set, injective and `C¹` over `K` with
Lindelöf preimages of `K` and outward-first off chart-null sets, give the same boundary integral,
integrable or not. No polyhedrality is asked, `∂A` being locally a `C¹` hypersurface by the
definition of `Manifold.regularBoundary`, nor compactness or Hausdorffness, and `M` is of class
`C¹`. `IsLindelof (f ⁻¹' K)` holds whenever `M₀` is second countable
(`HereditarilyLindelofSpace.isLindelof`). Each hypothesis on `η` and `f` is forced, in
`DifferentialForm.BoundaryHypothesesWitness`: `hodd` by `not_odd_ηe`, `hηK` by
`not_eq_zero_of_notMem_empty`, `hfi` by `not_injOn_fd`, `hfr` by `not_hfr_Ahi`, `hcov` by
`not_hcov_fc`, `hout` by `not_hout_neg`, and `hL` by
`DifferentialForm.BoundarySideWitness.densityIntegral_pullback_ne`. -/
lemma DifferentialForm.densityIntegral_pullback_eq_of_regularBoundary
    {A K : Set M} (hK : IsClosed K)
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) (hηK : ∀ x ∉ K, η x = 0)
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hL : IsLindelof (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    (hcov : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₀).source)) = 0)
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    {f₁ : M₁ → M} (hf₁ : ∀ y, f₁ y ∈ K → ContMDiffAt I₁ I 1 f₁ y) (hfi₁ : InjOn f₁ (f₁ ⁻¹' K))
    (hL₁ : IsLindelof (f₁ ⁻¹' K))
    (hfr₁ : ∀ y, f₁ y ∈ K → f₁ y ∈ Manifold.regularBoundary I 1 A)
    (hcov₁ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f₁ ∩ (extChartAt I x₀).source)) = 0)
    {ĩ₁ : M₁ → Orientation ℝ E₁ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hout₁ : ∃ N : Set M₁, (∀ y₀ : M₁, Measure.addHaar
      ((extChartAt I₁ y₀).target ∩ (extChartAt I₁ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f₁ y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₁),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f₁ y) (f₁ y) + t • v ∉
          extChartAt I (f₁ y) '' (A ∩ (extChartAt I (f₁ y)).source)) →
        ξ.frameSign w = (ĩ₁ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₁ I f₁ y (w l)))
    (o₀ : M₀ → Orientation ℝ E₀ (Fin k)) (o₁ : M₁ → Orientation ℝ E₁ (Fin k)) :
    Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) =
      Manifold.densityIntegral I₁ (DifferentialForm.orientedDensity I₁ o₁ fun y ↦
        DifferentialForm.pullback I₁ I f₁ (fun x ↦ η x (ĩ₁ y (o₁ y))) y) := by
  by_cases h₁ : Manifold.DensityIntegrable I₁ (DifferentialForm.orientedDensity I₁ o₁ fun y ↦
    DifferentialForm.pullback I₁ I f₁ (fun x ↦ η x (ĩ₁ y (o₁ y))) y)
  · exact (DifferentialForm.densityIntegral_pullback_eq_of_densityIntegrable I hK hodd hηK hf hfi
      hL hfr hcov hout hf₁ hfi₁ hL₁ hfr₁ hcov₁ hout₁ o₀ o₁ h₁).2
  by_cases h₀ : Manifold.DensityIntegrable I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
    DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y)
  · exact (DifferentialForm.densityIntegral_pullback_eq_of_densityIntegrable I hK hodd hηK hf₁ hfi₁
      hL₁ hfr₁ hcov₁ hout₁ hf hfi hL hfr hcov hout o₁ o₀ h₀).2.symm
  rw [Manifold.densityIntegral, Manifold.densityIntegral, dite_eq_right h₀, dite_eq_right h₁]

end BoundarySide

section ModelStokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}

/-- On a model space, a form `C¹` within `P` at the points of `P ∩ K` and vanishing off the closed
`K` is `C¹` on `P` as a map into the model fibre. -/
lemma DifferentialForm.contDiffOn_of_contMDiffWithinAt {P K : Set E} (hK : IsClosed K)
    {σ : Π x : E, TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] Trivial E W x} (hσK : ∀ x ∉ K, σ x = 0)
    (hσ : ∀ x ∈ P ∩ K, ContMDiffWithinAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) P x) :
    ContDiffOn (F := E [⋀^Fin k]→L[ℝ] W) ℝ 1 (fun x ↦ σ x) P := fun x hx ↦ by
  by_cases hxK : x ∈ K
  · have h := (contMDiffWithinAt_section_iff.1 (hσ x ⟨hx, hxK⟩))
    have hread : (fun y ↦ (trivializationAt (E [⋀^Fin k]→L[ℝ] W)
        (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] Trivial E W y) x ⟨y, σ y⟩).2) =
        (fun y ↦ σ y : E → E [⋀^Fin k]→L[ℝ] W) := by
      funext y
      simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
        inCoordinates_tangent_trivial_modelSpace]
      rfl
    rw [hread] at h
    exact h.contDiffWithinAt
  · have h0 : @Filter.EventuallyEq E (E [⋀^Fin k]→L[ℝ] W) (𝓝 x) (fun y ↦ σ y) fun _ ↦ 0 :=
      eventually_of_mem (hK.isOpen_compl.mem_nhds hxK) fun y hy ↦ hσK y hy
    exact (contDiffAt_const.congr_of_eventuallyEq h0).contDiffWithinAt

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (finrank ℝ E = k + 1)]

open Classical in
/-- On a model space, the region side of the Stokes formula is the integral of `dσ` over the
interior of `P`, against the Haar measure of the model basis, when `P` is polyhedral at its points
of `K` and `σ` vanishes off the closed `K`. -/
lemma DifferentialForm.densityIntegral_ite_extDeriv_modelSpace {P K : Set E} (hK : IsClosed K)
    (hPp : ∀ x ∈ P ∩ K, Manifold.IsLocallyPolyhedralAt 𝓘(ℝ, E) 1 P x)
    {σ : Π x : E, TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] Trivial E W x} (hσK : ∀ x ∉ K, σ x = 0)
    (o : Orientation ℝ E (Fin (k + 1))) :
    Manifold.densityIntegral 𝓘(ℝ, E) (DifferentialForm.orientedDensity 𝓘(ℝ, E) (fun _ ↦ o)
        fun x ↦ if x ∈ P then DifferentialForm.extDeriv 𝓘(ℝ, E) σ x else 0) =
      ∫ x in interior P, o.frameSign (finBasisOfFinrankEq ℝ E Fact.out) •
        _root_.extDeriv (fun y : E ↦ σ y) x (finBasisOfFinrankEq ℝ E Fact.out)
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar := by
  set ρ : Π x : E, Module.AbsDensity ℝ (TangentSpace 𝓘(ℝ, E) x) W (Fin (k + 1)) :=
    DifferentialForm.orientedDensity 𝓘(ℝ, E) (fun _ ↦ o) (DifferentialForm.extDeriv 𝓘(ℝ, E) σ)
      with hρdef
  have hρK : ∀ x ∉ K, ρ x = 0 := fun x hx ↦ by
    refine Module.Density.ext fun b ↦ ?_
    rw [hρdef, DifferentialForm.orientedDensity_apply, DifferentialForm.extDeriv_modelSpace]
    exact (congrArg (o.frameSign b • ·) (extDeriv_apply_eq_zero_of_notMem_tsupport
      ((notMem_tsupport_iff_eventuallyEq (f := fun y : E ↦ (σ y : E [⋀^Fin k]→L[ℝ] W))).2
        (eventually_of_mem (hK.isOpen_compl.mem_nhds hx) fun y hy ↦ hσK y hy)) b)).trans
      (smul_zero _)
  have h1 : DifferentialForm.orientedDensity 𝓘(ℝ, E) (fun _ ↦ o)
      (fun x ↦ if x ∈ P then DifferentialForm.extDeriv 𝓘(ℝ, E) σ x else 0) =
      fun x ↦ if x ∈ P then ρ x else 0 := by
    funext x
    by_cases hx : x ∈ P <;> ext b <;> simp [DifferentialForm.orientedDensity_apply, hx, hρdef]
  rw [h1, ← Manifold.densityIntegral_ite_mem_eq_of_interior_subset 𝓘(ℝ, E) (Z := ∅) hρK
    (fun x hx _ ↦ hPp x hx) (fun _ ↦ by simp) subset_rfl interior_subset]
  rw [Manifold.densityIntegral_eq_setIntegral 𝓘(ℝ, E) (x₀ := (0 : E))
    (by rw [extChartAt_model_space_eq_id]; exact subset_univ _), ← integral_indicator
      isOpen_interior.measurableSet]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target, Measure.restrict_univ]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  unfold Manifold.chartDensity
  by_cases hy : y ∈ interior P
  · simp [chartAt_self_eq, hy, hρdef]
    exact (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans
      (by rw [DifferentialForm.extDeriv_modelSpace]; rfl)
  · simp [chartAt_self_eq, hy]
    rfl

end ModelStokes

section SheetManifold

attribute [local instance] ChartedSpace.ofDiscreteTopology

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  [Fact (finrank ℝ ((Fin 0 → ℝ) × E₀) = k)]
  {D : Type*} [TopologicalSpace D] [DiscreteTopology D] [Fintype D]
  [IsManifold 𝓘(ℝ, Fin 0 → ℝ) 1 D]

/-- The integral of a density on finitely many sheets `D × E₀` (`D` finite and discrete) is the
sum over the sheets of its readings on the model basis, when each reading is integrable. -/
lemma Manifold.densityIntegral_discrete_prod_eq_sum
    {ρ : Π x : D × E₀,
      Module.AbsDensity ℝ (TangentSpace (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) x) W (Fin k)}
    (G : D → (Fin 0 → ℝ) × E₀ → W)
    (hG : ∀ j w, ρ (j, w.2) (finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) Fact.out) = G j w)
    (hint : ∀ j, Integrable (G j)
      (finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) (Fact.out : _ = k)).addHaar) :
    Manifold.densityIntegral (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) ρ =
      ∑ j, ∫ w, G j w ∂(finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) (Fact.out : _ = k)).addHaar := by
  have hcd : ∀ j w, Manifold.chartDensity (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) ρ ((j, 0) : D × E₀) w =
      G j w := fun j w ↦ by
    unfold Manifold.chartDensity
    rw [extChartAt_discrete_prod_symm, ← hG j w]
    exact congrArg _ (funext fun i ↦ tangentCoordChange_discrete_prod j w.2 _)
  have hpre := extChartAt_discrete_prod_target_inter_preimage (𝕜 := ℝ) (F₀ := Fin 0 → ℝ)
    (E₀ := E₀) (D := D)
  have hP : Manifold.IsChartPartition (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀))
      (range fun j : D ↦ ((j, 0) : D × E₀)) (fun x ↦ {q | q.1 = x.1}) {x | ρ x ≠ 0} :=
    ⟨countable_range _, by
      rintro _ ⟨j, rfl⟩
      rw [hpre j]
      exact MeasurableSet.univ, by
      rintro _ ⟨j, rfl⟩
      rw [extChartAt_discrete_prod_source], by
      rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ hne
      exact disjoint_left.2 fun q hq hq' ↦ hne (congrArg (·, (0 : E₀)) (hq.symm.trans hq')),
      fun x₀ ↦ measure_mono_null (inter_subset_inter_right _ (preimage_mono (t := ∅) fun q hq ↦
        (hq.2 (mem_iUnion₂.2 ⟨(q.1, 0), ⟨q.1, rfl⟩, rfl⟩)).elim)) (by simp)⟩
  have : Finite (range fun j : D ↦ ((j, 0) : D × E₀)) := (finite_range _).to_subtype
  have hi : Manifold.DensityIntegrable (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) ρ :=
    (Manifold.densityIntegrable_iff _ hP).2 ⟨by
      rintro _ ⟨j, rfl⟩
      rw [hpre j, integrableOn_univ]
      exact (hint j).congr (Eventually.of_forall fun w ↦ (hcd j w).symm), Summable.of_finite⟩
  rw [Manifold.densityIntegral_eq_tsum _ hi hP, tsum_range (fun x : D × E₀ ↦
    ∫ y in (extChartAt (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) x).target ∩
      (extChartAt (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) x).symm ⁻¹' {q | q.1 = x.1},
      Manifold.chartDensity (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) ρ x y
        ∂(finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) (Fact.out : _ = k)).addHaar)
      fun j j' h ↦ (Prod.ext_iff.1 h).1, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hpre j, Measure.restrict_univ]
  exact integral_congr_ae (Eventually.of_forall fun w ↦ hcd j w)

end SheetManifold

section ModelPolyhedralStokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]

attribute [local instance] ChartedSpace.ofDiscreteTopology in
open Classical in
/-- **The Stokes formula for a locally polyhedral set in a model space** (Bourbaki, *Variétés*
11.3.4): if `P` is near the compact `K` a finite union of finite intersections of closed
half-spaces and the `k`-form `σ` is `C¹` within `P` at the points of `P ∩ K` and vanishes off `K`,
the integral of `dσ` over `P` is the integral of `σ` pulled back along any parametrization `f` of
the regular boundary of `P` near `K` (`C¹` and injective over `K`, with `f ⁻¹' K` Lindelöf,
covering it up to an `H^k`-null set), oriented outward-first. -/
lemma DifferentialForm.densityIntegral_extDeriv_polyhedron_eq {P K : Set E} (hK : IsCompact K)
    (hP : ∀ x ∈ K, ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ),
      P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j})
    {σ : Π x : E, TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] Trivial E W x} (hσK : ∀ x ∉ K, σ x = 0)
    (hσ : ∀ x ∈ P ∩ K, ContMDiffWithinAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) P x)
    (o : Orientation ℝ E (Fin (k + 1))) {f : M₀ → E}
    (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ 𝓘(ℝ, E) 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hL : IsLindelof (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary 𝓘(ℝ, E) 1 P)
    (hcov : Measure.hausdorffMeasure (k : ℝ)
      ((Manifold.regularBoundary 𝓘(ℝ, E) 1 P ∩ K) \ range f) = 0)
    {o₀ : M₀ → Orientation ℝ E₀ (Fin k)}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), f y + t • v ∉ P) →
        (o₀ y).frameSign w = o.frameSign (Fin.cons u fun l ↦ mfderiv I₀ 𝓘(ℝ, E) f y (w l))) :
    Manifold.densityIntegral 𝓘(ℝ, E) (DifferentialForm.orientedDensity 𝓘(ℝ, E) (fun _ ↦ o)
        fun x ↦ if x ∈ P then DifferentialForm.extDeriv 𝓘(ℝ, E) σ x else 0) =
      Manifold.densityIntegral I₀
        (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ 𝓘(ℝ, E) f σ)) := by
  have hσ' := DifferentialForm.contDiffOn_of_contMDiffWithinAt hK.isClosed hσK hσ
  have : Fact (finrank ℝ ((Fin 0 → ℝ) × E₀) = k) :=
    ⟨by rw [Module.finrank_prod]; simp [(Fact.out : finrank ℝ E₀ = k)]⟩
  obtain ⟨N, ℓ, c, nv, L, p, Z, hn, hLi, hℓL, hp, hd, hZc, hZH, hZμ, hZ₁, hcl, hPK⟩ :=
    exists_sheets_of_eventuallyEq_polyhedron (E₁ := (Fin 0 → ℝ) × E₀) (k := k) hK hP
  have hPp : ∀ x ∈ P ∩ K, Manifold.IsLocallyPolyhedralAt 𝓘(ℝ, E) 1 P x := fun x hx ↦ by
    obtain ⟨a, b, ℓ', c', h⟩ := hP x hx.2
    exact ⟨univ, univ_mem, id, contMDiffOn_id, injOn_id _, by
      rw [mfderiv_id]
      exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩, a, b, ℓ', c', by
      rw [map_id]
      exact nhdsWithin_eq_iff_eventuallyEqSet.2 h⟩
  rw [DifferentialForm.densityIntegral_ite_extDeriv_modelSpace hK.isClosed hPp hσK o,
    setIntegral_interior_extDeriv_eq_sum_sheets o hK hPK (σ := fun x ↦ σ x) hσK hσ' hn hLi hℓL
      hp hd hZc hZH hZμ hZ₁ hcl]
  have hcard : Fintype.card (Fin (k + 1)) = finrank ℝ E := by
    simp [(Fact.out : finrank ℝ E = k + 1)]
  have hcard₀ : Fintype.card (Fin k) = finrank ℝ E₀ := by simp [(Fact.out : finrank ℝ E₀ = k)]
  -- the ordinary form `σ` as a twisted one, and the orientation it induces on `f`
  set η : Π x : E, Orientation ℝ E (Fin (k + 1)) →
      TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] Trivial E W x :=
    fun x ζ ↦ if ζ = o then σ x else -σ x with hη
  have hodd : ∀ x ζ, η x (-ζ) = -η x ζ := fun x ζ ↦ by
    rcases ζ.eq_or_eq_neg o hcard with rfl | rfl
    · simp [hη, (Module.Ray.ne_neg_self ζ).symm]
    · simp [hη, neg_neg o, (Module.Ray.ne_neg_self o).symm]
  have hηK : ∀ x ∉ K, η x = 0 := fun x hx ↦ funext fun ζ ↦ by simp [hη, hσK x hx]
  set ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1)) :=
    fun y ξ ↦ if ξ = o₀ y then o else -o with hĩ
  have hpb : DifferentialForm.pullback I₀ 𝓘(ℝ, E) f σ = fun y ↦
      DifferentialForm.pullback I₀ 𝓘(ℝ, E) f (fun x ↦ η x (ĩ y (o₀ y))) y := by
    funext y
    simp [hĩ, hη]
  rw [hpb]
  have hout' : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt 𝓘(ℝ, E) (f y) (f y) + t • v ∉
          extChartAt 𝓘(ℝ, E) (f y) '' (P ∩ (extChartAt 𝓘(ℝ, E) (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ 𝓘(ℝ, E) f y (w l)) := by
    obtain ⟨N₀, hN₀, hN₀o⟩ := hout
    refine ⟨N₀, hN₀, fun y hyK hyN ξ u w hu ↦ ?_⟩
    rcases ξ.eq_or_eq_neg (o₀ y) hcard₀ with rfl | rfl
    · simp [hĩ, hN₀o y hyK hyN u w (by simpa [chartAt_self_eq] using hu)]
    · simp [hĩ, (Module.Ray.ne_neg_self (o₀ y)).symm, Orientation.frameSign_neg,
        hN₀o y hyK hyN u w (by simpa [chartAt_self_eq] using hu)]
  have hcov' : ∀ x₀ : E, Measure.hausdorffMeasure (k : ℝ) (extChartAt 𝓘(ℝ, E) x₀ ''
      ((Manifold.regularBoundary 𝓘(ℝ, E) 1 P ∩ K) \ range f ∩
        (extChartAt 𝓘(ℝ, E) x₀).source)) = 0 := fun x₀ ↦ by
    simpa [chartAt_self_eq] using hcov
  -- the canonical parametrization of the regular boundary: the flat points of the sheets
  have : IsManifold 𝓘(ℝ, Fin 0 → ℝ) 1 (Fin N) := IsManifold.of_discreteTopology 1
  have hℓ : ∀ j, ℓ j ≠ 0 := fun j h ↦ by simpa [h] using hn j
  have hpL : ∀ j w, ℓ j (p j + L j w) = c j := fun j w ↦ by rw [map_add, hp, hℓL, add_zero]
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (R := ℝ)
    (Fact.out : finrank ℝ E = k + 1)
  obtain ⟨q₀, hq₀⟩ := ne_univ_iff_exists_notMem K |>.1 hK.ne_univ
  set f₁ : Fin N × E₀ → E := fun q ↦ if P =ᶠ[𝓝 (p q.1 + L q.1 (0, q.2))] {y | ℓ q.1 y ≤ c q.1}
    then p q.1 + L q.1 (0, q.2) else q₀ with hf₁def
  have hf₁K : ∀ q, f₁ q ∈ K → P =ᶠ[𝓝 (p q.1 + L q.1 (0, q.2))] {y | ℓ q.1 y ≤ c q.1} ∧
      f₁ q = p q.1 + L q.1 (0, q.2) := fun q hq ↦ by
    by_cases h : P =ᶠ[𝓝 (p q.1 + L q.1 (0, q.2))] {y | ℓ q.1 y ≤ c q.1}
    · exact ⟨h, by simp only [hf₁def, ite_eq_left h]⟩
    · simp only [hf₁def, ite_eq_right h] at hq
      exact absurd hq hq₀
  have hflat : ∀ j, IsOpen {z : E₀ | P =ᶠ[𝓝 (p j + L j (0, z))] {y | ℓ j y ≤ c j}} := fun j ↦
    (isOpen_setOf_eventuallyEq_nhds P _).preimage (by fun_prop)
  have hloc : ∀ q, f₁ q ∈ K → f₁ =ᶠ[𝓝 q] fun q' ↦ p q.1 + L q.1 (0, q'.2) := fun q hq ↦ by
    obtain ⟨j, z⟩ := q
    filter_upwards [prod_mem_nhds ((isOpen_discrete {j}).mem_nhds rfl)
      ((hflat j).mem_nhds (hf₁K _ hq).1)] with q' hq'
    obtain ⟨j', z'⟩ := q'
    obtain ⟨rfl, hz'⟩ := hq'
    exact ite_eq_left hz'
  have hf₁d : ∀ q, f₁ q ∈ K → ContMDiffAt (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) 𝓘(ℝ, E) 1 f₁ q ∧
      mfderiv (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) 𝓘(ℝ, E) f₁ q = L q.1 := fun q hq ↦
    ⟨(contMDiff_discrete_prod_add (p q.1) (L q.1) q).congr_of_eventuallyEq (hloc q hq),
      (hloc q hq).mfderiv_eq.trans (hasMFDerivAt_discrete_prod_add (p q.1) (L q.1) q).mfderiv⟩
  have hfi₁ : InjOn f₁ (f₁ ⁻¹' K) := by
    rintro ⟨j, z⟩ hq ⟨j', z'⟩ hq' h
    obtain ⟨h1, e1⟩ := hf₁K _ hq
    obtain ⟨h1', e1'⟩ := hf₁K _ hq'
    rw [e1, e1'] at h
    rw [← h] at h1'
    obtain rfl : j = j' := hd _ _ (ContinuousLinearMap.setOf_le_eq_of_eventuallyEq (hℓ j)
      (hpL j _) (h1.symm.trans h1'))
    simpa using hLi j (add_left_cancel h)
  have hfr₁ : ∀ q, f₁ q ∈ K → f₁ q ∈ Manifold.regularBoundary 𝓘(ℝ, E) 1 P := fun q hq ↦ by
    rw [(hf₁K q hq).2]
    exact Manifold.mem_regularBoundary_of_eventuallyEq_setOf_le (hℓ q.1) (hpL q.1 _) (hf₁K q hq).1
  have hcov₁ : ∀ x₀ : E, Measure.hausdorffMeasure (k : ℝ) (extChartAt 𝓘(ℝ, E) x₀ ''
      ((Manifold.regularBoundary 𝓘(ℝ, E) 1 P ∩ K) \ range f₁ ∩
        (extChartAt 𝓘(ℝ, E) x₀).source)) = 0 := fun x₀ ↦ by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_source,
      inter_univ, image_id]
    refine measure_mono_null (fun x ⟨⟨hxb, hxK⟩, hxr⟩ ↦ not_not.1 fun hxZ ↦ ?_) hZH
    obtain ⟨U, hU, hxU, h | h | ⟨j, hj⟩⟩ := hcl x ⟨hxK, hxZ⟩
    · exact Manifold.notMem_interior_of_mem_regularBoundary hxb (h hxU)
    · obtain ⟨y, hy⟩ := mem_closure_iff_nhds.1
        (Manifold.mem_closure_interior_of_mem_regularBoundary 𝓘(ℝ, E) hxb) U (hU.mem_nhds hxU)
      exact (h ▸ hy : y ∈ (∅ : Set E))
    · rcases lt_trichotomy (ℓ j x) (c j) with hlt | heq | hgt
      · refine Manifold.notMem_interior_of_mem_regularBoundary hxb (interior_maximal
          (t := U ∩ {y | ℓ j y < c j}) (fun y hy ↦ (hj.symm ▸ ⟨(le_of_lt (α := ℝ) hy.2), hy.1⟩ :
            y ∈ P ∩ U).1) (hU.inter (isOpen_lt (ℓ j).continuous continuous_const)) ⟨hxU, hlt⟩)
      · obtain ⟨w, hw⟩ := LinearMap.exists_apply_eq_of_injective (Fact.out : finrank ℝ E = k + 1)
          (Fact.out : finrank ℝ ((Fin 0 → ℝ) × E₀) = k) (ℓ := (ℓ j : E →ₗ[ℝ] ℝ))
          (fun h ↦ hℓ j (ContinuousLinearMap.coe_injective h)) (L := (L j : _ →ₗ[ℝ] E))
          (hLi j) (hℓL j) (v := x - p j) (by simp [hp, heq])
        rw [ContinuousLinearMap.coe_coe] at hw
        refine hxr ⟨(j, w.2), ?_⟩
        simp only [hf₁def]
        rw [(Prod.ext (Subsingleton.elim _ _) rfl : ((0 : Fin 0 → ℝ), w.2) = w), hw,
          add_sub_cancel, ite_eq_left (eventuallyEq_of_inter_eq hU hj hxU)]
      · exact (hj ▸ ⟨Manifold.regularBoundary_subset 𝓘(ℝ, E) 1 P hxb, hxU⟩ :
          x ∈ {y | ℓ j y ≤ c j} ∩ U).1.not_gt hgt
  -- the orientations of the sheets induced by outward-first normals
  have hξ : ∀ j, ∃ ξ : Orientation ℝ ((Fin 0 → ℝ) × E₀) (Fin k), ∀ w,
      ξ.frameSign w = o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ w)) := fun j ↦
    Orientation.exists_frameSign_eq_frameSign_cons (Fact.out : finrank ℝ E = k + 1) Fact.out o
      (ℓ := (ℓ j : E →ₗ[ℝ] ℝ)) (hn j) (L := (L j : (Fin 0 → ℝ) × E₀ →ₗ[ℝ] E)) (hLi j) (hℓL j)
  choose ξs hξs using hξ
  set o₁ : Fin N × E₀ → Orientation ℝ ((Fin 0 → ℝ) × E₀) (Fin k) := fun q ↦ ξs q.1 with ho₁
  set ĩ₁ : Fin N × E₀ → Orientation ℝ ((Fin 0 → ℝ) × E₀) (Fin k) →
      Orientation ℝ E (Fin (k + 1)) := fun q ξ ↦ if ξ = o₁ q then o else -o with hĩ₁
  have hcard₁ : Fintype.card (Fin k) = finrank ℝ ((Fin 0 → ℝ) × E₀) := by
    simp [(Fact.out : finrank ℝ ((Fin 0 → ℝ) × E₀) = k)]
  have hfs : ∀ y, f₁ y ∈ K → ∀ u (w : Fin k → (Fin 0 → ℝ) × E₀),
      (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), f₁ y + t • v ∉ P) →
      o.frameSign (Fin.cons u (⇑(L y.1) ∘ w)) = (o₁ y).frameSign w := fun y hy u w hu ↦ by
    obtain ⟨h1, e1⟩ := hf₁K y hy
    rw [e1] at hu
    rw [← ContinuousLinearMap.coe_coe (L y.1), Orientation.frameSign_cons_eq_sign_mul
      (Fact.out : finrank ℝ E = k + 1) Fact.out o (ℓ := (ℓ y.1 : E →ₗ[ℝ] ℝ)) (hn y.1) (hLi y.1)
      (hℓL y.1), ContinuousLinearMap.coe_coe,
      sign_pos (ContinuousLinearMap.pos_of_eventually_notMem_of_eventuallyEq (hpL y.1 _) h1 hu),
      SignType.coe_one, one_mul, ho₁, hξs]
    rfl
  have hout₁ : ∃ N₁ : Set (Fin N × E₀), (∀ y₀ : Fin N × E₀, Measure.addHaar
      ((extChartAt (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) y₀).target ∩
        (extChartAt (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) y₀).symm ⁻¹' N₁) = 0) ∧
      ∀ y, f₁ y ∈ K → y ∉ N₁ → ∀ ξ (u : E) (w : Fin k → (Fin 0 → ℝ) × E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt 𝓘(ℝ, E) (f₁ y) (f₁ y) + t • v ∉
          extChartAt 𝓘(ℝ, E) (f₁ y) '' (P ∩ (extChartAt 𝓘(ℝ, E) (f₁ y)).source)) →
        ξ.frameSign w = (ĩ₁ y ξ).frameSign (Fin.cons u fun l ↦
          mfderiv (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) 𝓘(ℝ, E) f₁ y (w l)) := by
    refine ⟨∅, fun _ ↦ by simp, fun y hy _ ξ u w hu ↦ ?_⟩
    rw [(hf₁d y hy).2]
    rcases ξ.eq_or_eq_neg (o₁ y) hcard₁ with rfl | rfl
    · simp only [hĩ₁, ite_true]
      exact (hfs y hy u w (by simpa [chartAt_self_eq] using hu)).symm
    · simp only [hĩ₁, (Module.Ray.ne_neg_self (o₁ y)).symm, ite_false, Orientation.frameSign_neg]
      exact congrArg Neg.neg (hfs y hy u w (by simpa [chartAt_self_eq] using hu)).symm
  rw [DifferentialForm.densityIntegral_pullback_eq_of_regularBoundary 𝓘(ℝ, E) hK.isClosed hodd
    hηK hf hfi hL hfr hcov' hout' (fun q hq ↦ (hf₁d q hq).1) hfi₁
    (HereditarilyLindelofSpace.isLindelof _) hfr₁ hcov₁ hout₁ o₀ o₁]
  have hσKE : ∀ x ∉ K, @Eq (E [⋀^Fin k]→L[ℝ] W) (σ x) 0 := hσK
  have htsK : @tsupport E (E [⋀^Fin k]→L[ℝ] W) _ _ (fun x ↦ σ x) ⊆ K :=
    closure_minimal (fun x hx ↦ not_not.1 fun h ↦ hx (hσKE x h)) hK.isClosed
  have hc : IsCompact (P ∩ @tsupport E (E [⋀^Fin k]→L[ℝ] W) _ _ (fun x ↦ σ x)) := by
    rw [← inter_eq_right.2 htsK, ← inter_assoc]
    exact (hK.of_isClosed_subset hPK inter_subset_right).inter_right
      (isClosed_tsupport (X := E) (α := E [⋀^Fin k]→L[ℝ] W) fun x ↦ σ x)
  refine (Manifold.densityIntegral_discrete_prod_eq_sum _ (fun j w ↦ ?_) fun j ↦
      hσ'.continuousOn.integrable_indicator_setOf_eventuallyEq _ hc (hLi j)
        (fun w ↦ (hpL j w).le) _ _).symm
  have hw' : ((0 : Fin 0 → ℝ), w.2) = w := Prod.ext (Subsingleton.elim _ _) rfl
  have hĩo : ĩ₁ (j, w.2) (ξs j) = o := ite_eq_left rfl
  have hρ : DifferentialForm.orientedDensity (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) o₁ (fun y ↦
      DifferentialForm.pullback (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) 𝓘(ℝ, E) f₁
        (fun x ↦ η x (ĩ₁ y (o₁ y))) y) (j, w.2)
        (finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) Fact.out) =
      (ξs j).frameSign (finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) Fact.out) •
        σ (f₁ (j, w.2)) (fun l ↦ mfderiv (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) 𝓘(ℝ, E) f₁ (j, w.2)
          (finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) (Fact.out : _ = k) l)) := by
    refine (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans ?_
    simp only [DifferentialForm.pullback_apply, hĩo, hη, ite_eq_left rfl, ho₁]
    rfl
  rw [hρ]
  by_cases hfl : w ∈ {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}
  · rw [indicator_of_mem hfl]
    have hf₁w : f₁ (j, w.2) = p j + L j w := by
      simp only [hf₁def]
      rw [hw']
      exact ite_eq_left hfl
    by_cases hK' : f₁ (j, w.2) ∈ K
    · rw [(hf₁d _ hK').2, hf₁w, hξs]
      rfl
    · rw [hσK _ hK']
      rw [hf₁w] at hK'
      rw [hσK _ hK']
      exact (smul_zero _).trans (smul_zero _).symm
  · rw [indicator_of_notMem hfl]
    have hf₁w : f₁ (j, w.2) = q₀ := by
      simp only [hf₁def]
      rw [hw']
      exact ite_eq_right hfl
    rw [hf₁w, hσK q₀ hq₀]
    simp

end ModelPolyhedralStokes
