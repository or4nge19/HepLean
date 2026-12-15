/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.Inclusion
public import PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Measure.Lebesgue.TangentCone
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.DensityLocal
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Polyhedral
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Pullback

/-!
# Forms, polyhedral sets and the regular boundary on an open subset

An open subset `U` of `M` is a manifold for the restricted charts
(`TopologicalSpace.Opens.instChartedSpace`), and everything in the Stokes theorem is local for
it.

## i. Overview

This file proves the corresponding restriction lemmas; they reduce the Stokes theorem on `M`
to the Stokes theorem on a Hausdorff open subset.

**Implementation notes**

The last statement is what carries an integral to an open subset: a form vanishing off a compact
`K` inside a Hausdorff open `U` need not vanish near the points of `closure K` outside `U` (the
line with two origins). It holds because the chart image of the zero set has the whole space as
tangent cone at almost every one of its points (`MeasureTheory.Measure.ae_tangentConeAt_eq_univ`),
and there the chart derivative vanishes
(`DifferentialForm.extDeriv_eq_zero_of_tangentConeAt_eq_univ`, over any nontrivially normed field).

## ii. Key results

* `DifferentialForm.extDeriv_subtype`, `DifferentialForm.twistedExtDeriv_subtype`: the exterior
  derivative of the restriction of a form to `U` is the restriction of its exterior derivative;
  `DifferentialForm.contMDiffAt_subtype_iff` and `DifferentialForm.pullback_subtype` do the same
  for regularity and pullbacks.
* `Manifold.isLocallyPolyhedralAt_subtype_iff`, `Manifold.regularBoundary_subtype`: polyhedrality
  and the regular boundary are local, as Mathlib's `ModelWithCorners.boundary_open` is for the
  manifold boundary.
* `DifferentialForm.densityIntegral_ite_twistedExtDeriv_subtype`,
  `DifferentialForm.densityIntegrable_pullback_subtype_iff_and_densityIntegral_subtype`: both sides
  of the Stokes formula are unchanged by restriction to an open `U ⊇ A ∩ K` and to an open
  `V ⊇ f ⁻¹' K`; the hypotheses of the Stokes theorem restrict along with them
  (`Manifold.measure_extChartAt_image_regularBoundary_inter_diff_range_subtype`,
  `Manifold.exists_outwardFirst_subtype`).
* `DifferentialForm.measure_extChartAt_target_inter_preimage_extDeriv_ne_zero`: `dσ` vanishes
  almost everywhere, in every chart, on the set where `σ` vanishes, with no regularity asked of `σ`.

## iii. Table of contents

- A. Forms, polyhedral sets and the regular boundary on an open subset

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 11.3.
-/

/-!
## A. Forms, polyhedral sets and the regular boundary on an open subset
-/

@[expose] public section

open Bundle Set Filter Function TopologicalSpace MeasureTheory
open scoped Manifold Topology ContDiff

noncomputable section

section Measure

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A set whose image in the chart at `x` is null has a preimage in `U` whose image in the chart
of `U` at `x` is null. -/
lemma TopologicalSpace.Opens.measure_extChartAt_image_preimage_eq_zero {μ : Measure E}
    (U : Opens M) {Z : Set M} (x : U)
    (hZ : μ (extChartAt I (x : M) '' (Z ∩ (extChartAt I (x : M)).source)) = 0) :
    μ (extChartAt I x '' (Subtype.val ⁻¹' Z ∩ (extChartAt I x).source)) = 0 := by
  rw [Opens.extChartAt_image_inter_source]
  exact measure_mono_null (image_mono (inter_subset_inter_left _ (image_preimage_subset _ _))) hZ

/-- A set null in the chart at `x` has a preimage in `U` null in the chart of `U` at `x`. -/
lemma TopologicalSpace.Opens.measure_extChartAt_target_inter_preimage_eq_zero {μ : Measure E}
    (U : Opens M) {N : Set M} (x : U)
    (hN : μ ((extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' N) = 0) :
    μ ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (Subtype.val ⁻¹' N)) = 0 := by
  refine measure_mono_null ?_ hN
  intro z hz
  refine ⟨?_, ?_⟩
  · rw [extChartAt_target] at hz ⊢
    exact ⟨(chartAt H (x : M)).subtypeRestr_target_subset ⟨x⟩ hz.1.1, hz.1.2⟩
  · rw [mem_preimage, ← Opens.val_extChartAt_symm x hz.1]
    exact hz.2

end Measure

section Forms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {k : ℕ}

/-- On the chart target of `x : U`, the chart representative of the restriction of a form to `U`
is the chart representative of the form at `x` in `M`. -/
lemma DifferentialForm.chartRepr_subtype_eqOn (U : Opens M)
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M W x) (x : U) :
    EqOn (DifferentialForm.chartRepr I
        (fun y : U ↦ (σ y : TangentSpace I y [⋀^Fin k]→L[𝕜] Trivial U W y)) x)
      (DifferentialForm.chartRepr I σ x) (extChartAt I x).target := by
  intro z hz
  have hzM : z ∈ (extChartAt I (x : M)).target := by
    rw [extChartAt_target] at hz ⊢
    exact ⟨(chartAt H (x : M)).subtypeRestr_target_subset ⟨x⟩ hz.1, hz.2⟩
  calc DifferentialForm.chartRepr I
        (fun y : U ↦ (σ y : TangentSpace I y [⋀^Fin k]→L[𝕜] Trivial U W y)) x z
      = (DifferentialForm.coord I σ ((extChartAt I x).symm z) ((extChartAt I x).symm z)
          ).compContinuousLinearMap (tangentCoordChange I (x : M) ((extChartAt I x).symm z)
            ((extChartAt I x).symm z)) :=
        (DifferentialForm.chartRepr_apply_eq I _ x hz).trans
          (congrArg₂ ContinuousAlternatingMap.compContinuousLinearMap
            ((DifferentialForm.coord_self I _ _).trans (DifferentialForm.coord_self I σ _).symm)
            (Opens.tangentCoordChange_subtype_val _
              ((extChartAt_source I x) ▸ (extChartAt I x).map_target hz)))
    _ = (DifferentialForm.coord I σ ((extChartAt I (x : M)).symm z)
          ((extChartAt I (x : M)).symm z)).compContinuousLinearMap
          (tangentCoordChange I (x : M) ((extChartAt I (x : M)).symm z)
            ((extChartAt I (x : M)).symm z)) := by
        rw [Opens.val_extChartAt_symm x hz]
    _ = DifferentialForm.chartRepr I σ x z := (DifferentialForm.chartRepr_apply_eq I σ _ hzM).symm

/-- **The exterior derivative is local on an open subset**: `d` of the restriction of a form to
`U` is the restriction of `d` of the form. -/
lemma DifferentialForm.extDeriv_subtype (U : TopologicalSpace.Opens M)
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M W x) (x : U) :
    DifferentialForm.extDeriv I
      (fun y : U ↦ (σ y : TangentSpace I y [⋀^Fin k]→L[𝕜] Trivial U W y)) x =
        DifferentialForm.extDeriv I σ x :=
  (DifferentialForm.extDeriv_eq_alternatizeUncurryFin I _ x).trans
    ((congrArg ContinuousAlternatingMap.alternatizeUncurryFin
      (((DifferentialForm.chartRepr_subtype_eqOn I U σ x).eventuallyEq_of_mem
        (extChartAt_target_mem_nhdsWithin x)).fderivWithin_eq
        (DifferentialForm.chartRepr_subtype_eqOn I U σ x (mem_extChartAt_target x)))).trans
    (DifferentialForm.extDeriv_eq_alternatizeUncurryFin I σ x).symm)

/-- A form field is `C^m` at a point of an open subset iff its restriction to the subset is. -/
lemma DifferentialForm.contMDiffAt_subtype_iff (U : TopologicalSpace.Opens M)
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M W x} {m : WithTop ℕ∞} (x : U) :
    ContMDiffAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] W)) m (fun y : U ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[𝕜] W) (E := fun y : U ↦ TangentSpace I y [⋀^Fin k]→L[𝕜] Trivial U W y) y
        (σ y)) x ↔
      ContMDiffAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] W)) m
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] W) y (σ y)) x :=
  (DifferentialForm.contMDiffAt_iff_contDiffWithinAt_chartRepr I).trans
    ((((DifferentialForm.chartRepr_subtype_eqOn I U σ x).eventuallyEq_of_mem
      (extChartAt_target_mem_nhdsWithin x)).congr_contDiffWithinAt
      (DifferentialForm.chartRepr_subtype_eqOn I U σ x (mem_extChartAt_target x))).trans
    (DifferentialForm.contMDiffAt_iff_contDiffWithinAt_chartRepr I).symm)

end Forms

section Maps

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {k : ℕ}
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners 𝕜 E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]

/-- A map restricted to open subsets is `C^m` at a point iff the map is. -/
lemma Manifold.contMDiffAt_subtype_mk_iff (V : TopologicalSpace.Opens M₀)
    (U : TopologicalSpace.Opens M) {f : M₀ → M} (hf : MapsTo f V U) {m : WithTop ℕ∞} (y : V) :
    ContMDiffAt I₀ I m (fun y : V ↦ (⟨f y, hf y.2⟩ : U)) y ↔ ContMDiffAt I₀ I m f y :=
  (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (P := ContDiffWithinAtProp I₀ I m)
    (fun y : V ↦ (⟨f y, hf y.2⟩ : U)) univ y).symm.trans contMDiffAt_subtype_iff

/-- The pullback along a map restricted to open subsets is the restriction of the pullback. -/
lemma DifferentialForm.pullback_subtype (V : TopologicalSpace.Opens M₀)
    (U : TopologicalSpace.Opens M) {f : M₀ → M} (hf : MapsTo f V U)
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M W x) (y : V) :
    DifferentialForm.pullback I₀ I (fun y : V ↦ (⟨f y, hf y.2⟩ : U))
      (fun x : U ↦ (σ x : TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial U W x)) y =
        DifferentialForm.pullback I₀ I f σ y :=
  congrArg (fun L : TangentSpace I₀ (y : M₀) →L[𝕜] TangentSpace I (f y) ↦
    (σ (f y)).compContinuousLinearMap L) (mfderiv_subtype_mk hf y)

end Maps

section Twisted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n k : ℕ}

/-- **The twisted exterior derivative is local on an open subset**: the orientation carried by
the chart transitions of `U` is the one carried by those of `M`. -/
lemma DifferentialForm.twistedExtDeriv_subtype (U : TopologicalSpace.Opens M)
    (η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x)
    (x : U) :
    DifferentialForm.twistedExtDeriv I
      (fun (y : U) o ↦ (η y o : TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial U W y)) x =
        DifferentialForm.twistedExtDeriv I η x := by
  funext o
  exact (DifferentialForm.extDeriv_congr_of_eventuallyEq I
    (σ := fun y : U ↦ (η y (if 0 < (tangentCoordChange I x y y).det then o else -o) :
      TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial U W y))
    (τ := fun y : U ↦ (η y (if 0 < (tangentCoordChange I (x : M) y y).det then o else -o) :
      TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial U W y))
    (Filter.mem_of_superset (extChartAt_source_mem_nhds (I := I) x) fun y hy ↦
      congrArg (fun L : E →L[ℝ] E ↦ η y (if 0 < L.det then o else -o))
        (Opens.tangentCoordChange_subtype_val y (by rwa [extChartAt_source] at hy)))).trans
    (DifferentialForm.extDeriv_subtype I U
      (fun p ↦ η p (if 0 < (tangentCoordChange I (x : M) p p).det then o else -o)) x)

/-- The carried-orientation regularity clause of the Stokes theorem at a point of an open subset
is the clause in `M`. -/
lemma DifferentialForm.contMDiffAt_ite_det_subtype_iff (U : TopologicalSpace.Opens M)
    {η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (o : Orientation ℝ E (Fin n)) {m : WithTop ℕ∞} (x : U) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m (fun y : U ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[ℝ] W) (E := fun y : U ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial U W y) y
        (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x ↔
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y
          (η y (if 0 < (tangentCoordChange I (x : M) y y).det then o else -o))) x :=
  (Filter.EventuallyEq.contMDiffAt_iff
    (Filter.mem_of_superset (extChartAt_source_mem_nhds (I := I) x) fun y hy ↦
      congrArg (fun L : E →L[ℝ] E ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W)
        (E := fun y : U ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial U W y) y
          (η y (if 0 < L.det then o else -o)))
        (Opens.tangentCoordChange_subtype_val y (by rwa [extChartAt_source] at hy)))).trans
    (DifferentialForm.contMDiffAt_subtype_iff I U
      (σ := fun p ↦ η p (if 0 < (tangentCoordChange I (x : M) p p).det then o else -o)) x)

end Twisted

section Polyhedral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A straightening at a point of an open subset is one at the point of the manifold, whatever
germ it is asked to carry the germ of `A` onto. -/
lemma Manifold.exists_straightening_subtype_iff (U : TopologicalSpace.Opens M)
    {n : WithTop ℕ∞} (A : Set M) (x : U) (P : E → Filter E → Prop) :
    (∃ V ∈ 𝓝 x, ∃ φ : U → E, ContMDiffOn I 𝓘(ℝ, E) n φ V ∧ InjOn φ V ∧
      (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible ∧ P (φ x) (map φ (𝓝[Subtype.val ⁻¹' A] x))) ↔
    ∃ V ∈ 𝓝 (x : M), ∃ φ : M → E, ContMDiffOn I 𝓘(ℝ, E) n φ V ∧ InjOn φ V ∧
      (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible ∧ P (φ x) (map φ (𝓝[A] x)) := by
  have hmap (φ : M → E) :
      map (φ ∘ Subtype.val) (𝓝[Subtype.val ⁻¹' A] x) = map φ (𝓝[A] (x : M)) := by
    rw [← Filter.map_map, U.isOpenEmbedding'.map_nhdsWithin_preimage_eq]
  constructor
  · rintro ⟨V, hV, φ, hφ, hi, hd, hP⟩
    rw [← extend_comp Subtype.val_injective φ 0] at hφ hi hd hP
    rw [hmap, mfderiv_comp_subtypeVal] at *
    refine ⟨Subtype.val '' interior V,
      U.isOpenEmbedding'.isOpenMap.image_mem_nhds (interior_mem_nhds.2 hV),
      extend Subtype.val φ 0, ?_, ?_, hd, hP⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (contMDiffAt_subtype_iff.1 ((hφ.mono interior_subset).contMDiffAt
        (isOpen_interior.mem_nhds hy))).contMDiffWithinAt
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
      exact congrArg Subtype.val (hi (interior_subset hp) (interior_subset hq) h)
  · rintro ⟨V, hV, φ, hφ, hi, hd, hP⟩
    exact ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hV,
      φ ∘ Subtype.val, hφ.comp contMDiff_subtype_val.contMDiffOn (mapsTo_preimage _ _),
      hi.comp Subtype.val_injective.injOn (mapsTo_preimage _ _),
      by rwa [mfderiv_comp_subtypeVal], by rwa [hmap]⟩

/-- **Polyhedrality is local on an open subset.** -/
lemma Manifold.isLocallyPolyhedralAt_subtype_iff (U : TopologicalSpace.Opens M)
    {r : WithTop ℕ∞} {A : Set M} (x : U) :
    Manifold.IsLocallyPolyhedralAt I r (Subtype.val ⁻¹' A : Set U) x ↔
      Manifold.IsLocallyPolyhedralAt I r A x :=
  Manifold.exists_straightening_subtype_iff I U A x fun p F ↦
    ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ),
      F = 𝓝[⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}] p

/-- **The regular boundary is local on an open subset**: that of `A` read in `U` is the trace on
`U` of that of `A`. -/
lemma Manifold.regularBoundary_subtype (U : TopologicalSpace.Opens M) (r : WithTop ℕ∞)
    (A : Set M) :
    Manifold.regularBoundary I r (Subtype.val ⁻¹' A : Set U) =
      Subtype.val ⁻¹' Manifold.regularBoundary I r A := by
  ext x
  exact Manifold.exists_straightening_subtype_iff I U A x fun p F ↦
    ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧ F = 𝓝[{y | ℓ y ≤ ℓ p}] p

/-- Near the chart point of `x : U`, the chart image of `A` read in `U` is its chart image read in
`M`. -/
lemma Manifold.eventually_mem_extChartAt_image_subtype_iff (U : TopologicalSpace.Opens M)
    (A : Set M) (x : U) :
    ∀ᶠ z in 𝓝 (extChartAt I (x : M) x), z ∈ extChartAt I x ''
        (Subtype.val ⁻¹' A ∩ (extChartAt I x).source) ↔
      z ∈ extChartAt I (x : M) '' (A ∩ (extChartAt I (x : M)).source) := by
  filter_upwards [extChartAt_preimage_mem_nhds (I := I) (U.isOpen.mem_nhds x.2)] with z hz
  rw [Opens.extChartAt_image_inter_source, image_preimage_eq_inter_range, Subtype.range_coe]
  refine ⟨fun h ↦ image_mono (inter_subset_inter_left _ inter_subset_left) h, ?_⟩
  rintro ⟨a, ⟨haA, has⟩, rfl⟩
  refine ⟨a, ⟨⟨haA, ?_⟩, has⟩, rfl⟩
  rwa [mem_preimage, (extChartAt I (x : M)).left_inv has] at hz

/-- The outward-ray clause of the Stokes theorem at a point of an open subset reads the same in
the chart of the subset as in the chart of the manifold. -/
lemma Manifold.eventually_notMem_extChartAt_image_subtype_iff (U : TopologicalSpace.Opens M)
    (A : Set M) (x : U) (u : E) :
    (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I x x + t • v ∉
        extChartAt I x '' (Subtype.val ⁻¹' A ∩ (extChartAt I x).source)) ↔
      ∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (x : M) x + t • v ∉
        extChartAt I (x : M) '' (A ∩ (extChartAt I (x : M)).source) := by
  have hray (v : E) : ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (x : M) x + t • v ∈
      {z | z ∈ extChartAt I x '' (Subtype.val ⁻¹' A ∩ (extChartAt I x).source) ↔
        z ∈ extChartAt I (x : M) '' (A ∩ (extChartAt I (x : M)).source)} :=
    nhdsWithin_le_nhds (((continuous_const.add (continuous_id.smul continuous_const)).tendsto'
      (0 : ℝ) _ (by simp)).eventually
        (Manifold.eventually_mem_extChartAt_image_subtype_iff I U A x))
  constructor <;> intro h <;> filter_upwards [h] with v hv <;>
    filter_upwards [hv, hray v] with t ht hiff
  · exact fun hz ↦ ht (hiff.2 hz)
  · exact fun hz ↦ ht (hiff.1 hz)

end Polyhedral

section StokesTransports

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}

/-- The covering clause of the Stokes theorem restricts to open subsets: the part of the regular
boundary missed by the restricted parametrization is null in the charts of `U` when the part
missed by `f` is null in those of `M`, provided `f ⁻¹' K` lies in `V`. -/
lemma Manifold.measure_extChartAt_image_regularBoundary_inter_diff_range_subtype
    [MeasurableSpace E] {μ : Measure E} (V : Opens M₀) (U : Opens M) {f : M₀ → M}
    (hfV : MapsTo f V U) {r : WithTop ℕ∞} {A K : Set M} (hKV : ∀ y, f y ∈ K → y ∈ V)
    (hcov : ∀ x₀ : M, μ (extChartAt I x₀ '' ((Manifold.regularBoundary I r A ∩ K) \ range f ∩
      (extChartAt I x₀).source)) = 0) (x₀ : U) :
    μ (extChartAt I x₀ '' ((Manifold.regularBoundary I r (Subtype.val ⁻¹' A : Set U) ∩
      Subtype.val ⁻¹' K) \ range (fun y : V ↦ (⟨f y, hfV y.2⟩ : U)) ∩
        (extChartAt I x₀).source)) = 0 := by
  rw [Manifold.regularBoundary_subtype]
  refine measure_mono_null (image_mono (inter_subset_inter_left _ ?_))
    (Opens.measure_extChartAt_image_preimage_eq_zero U x₀ (hcov x₀))
  rintro x ⟨hx, hxr⟩
  exact ⟨hx, fun ⟨y, hy⟩ ↦ hxr ⟨⟨y, hKV y (by rw [hy]; exact hx.2)⟩, Subtype.ext hy⟩⟩

/-- The outward-first clause of the Stokes theorem restricts to open subsets: off the trace of
the chart-null set, the restricted parametrization is outward-first for the trace of `A`. -/
lemma Manifold.exists_outwardFirst_subtype [MeasurableSpace E₀] {μ : Measure E₀} (V : Opens M₀)
    (U : Opens M) {f : M₀ → M} (hfV : MapsTo f V U) {A K : Set M}
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀,
      μ ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l))) :
    ∃ N : Set V, (∀ y₀ : V,
      μ ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y : V, (⟨f y, hfV y.2⟩ : U) ∈ (Subtype.val ⁻¹' K : Set U) → y ∉ N →
        ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ),
          extChartAt I (⟨f y, hfV y.2⟩ : U) ⟨f y, hfV y.2⟩ + t • v ∉
            extChartAt I (⟨f y, hfV y.2⟩ : U) '' (Subtype.val ⁻¹' A ∩
              (extChartAt I (⟨f y, hfV y.2⟩ : U)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign
          (Fin.cons u fun l ↦ mfderiv I₀ I (fun y : V ↦ (⟨f y, hfV y.2⟩ : U)) y (w l)) := by
  obtain ⟨N, hN, hNo⟩ := hout
  refine ⟨Subtype.val ⁻¹' N, fun y₀ ↦ Opens.measure_extChartAt_target_inter_preimage_eq_zero V y₀
    (hN y₀), fun y hy hyN ξ u w hu ↦ ?_⟩
  rw [mfderiv_subtype_mk hfV y]
  exact hNo y hy hyN ξ u w
    ((Manifold.eventually_notMem_extChartAt_image_subtype_iff I U A ⟨f y, hfV y.2⟩ u).1 hu)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M]

open Classical in
/-- The region side of the Stokes theorem is the same on an open `U ⊇ A ∩ K` as on `M`, for a
twisted form vanishing off the closed `K`. -/
lemma DifferentialForm.densityIntegral_ite_twistedExtDeriv_subtype
    [Fact (Module.finrank ℝ E = k + 1)] (U : Opens M) {A K : Set M} (hK : IsClosed K)
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hηK : ∀ x ∉ K, η x = 0) (hUD : A ∩ K ⊆ U) (o : M → Orientation ℝ E (Fin (k + 1))) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I (fun x : U ↦ o x) fun x : U ↦
        if x ∈ (Subtype.val ⁻¹' A : Set U) then DifferentialForm.twistedExtDeriv I
          (fun (y : U) o' ↦ (η y o' : TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial U W y)) x (o x)
        else 0) =
      Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
        if x ∈ A then DifferentialForm.twistedExtDeriv I η x (o x) else 0) :=
  (DifferentialForm.densityIntegrable_orientedDensity_subtype_iff_and_densityIntegral_subtype I U o
    (fun x ↦ by rw [DifferentialForm.twistedExtDeriv_subtype I U η x]; rfl) fun x hx ↦ by
      by_cases hxA : x ∈ A
      · rw [ite_eq_left hxA]
        exact DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem I hK.isOpen_compl
          (fun y hy ↦ by rw [hηK y hy, Pi.zero_apply]) fun hxK ↦ hx (hUD ⟨hxA, hxK⟩)
      · rw [ite_eq_right hxA]).2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M] in
/-- The boundary side of the Stokes theorem is the same along the restriction of `f` to an open
`V ⊇ f ⁻¹' K` with values in `U` as along `f`, for a form vanishing off `K`. -/
lemma DifferentialForm.densityIntegrable_pullback_subtype_iff_and_densityIntegral_subtype
    [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] [IsManifold I₀ 1 M₀]
    [Fact (Module.finrank ℝ E₀ = k)] (V : Opens M₀) (U : Opens M) {f : M₀ → M} (hfV : MapsTo f V U)
    {O : Type*} {K : Set M} {η : Π x : M, O → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hηK : ∀ x ∉ K, η x = 0) (hKV : ∀ y, f y ∈ K → y ∈ V) (ĩ : M₀ → Orientation ℝ E₀ (Fin k) → O)
    (o₀ : M₀ → Orientation ℝ E₀ (Fin k)) :
    (Manifold.DensityIntegrable I₀ (DifferentialForm.orientedDensity I₀ (fun y : V ↦ o₀ y)
        fun y : V ↦ DifferentialForm.pullback I₀ I (fun y : V ↦ (⟨f y, hfV y.2⟩ : U))
          (fun x : U ↦ (η x (ĩ y (o₀ y)) : TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial U W x)) y) ↔
      Manifold.DensityIntegrable I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y)) ∧
    Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ (fun y : V ↦ o₀ y)
        fun y : V ↦ DifferentialForm.pullback I₀ I (fun y : V ↦ (⟨f y, hfV y.2⟩ : U))
          (fun x : U ↦ (η x (ĩ y (o₀ y)) : TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial U W x)) y) =
      Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) :=
  DifferentialForm.densityIntegrable_orientedDensity_subtype_iff_and_densityIntegral_subtype I₀ V
    o₀ (fun y ↦ DifferentialForm.pullback_subtype V U hfV (fun x ↦ η x (ĩ y (o₀ y))) y)
    fun y hy ↦ by simp [DifferentialForm.pullback_apply, hηK (f y) fun h ↦ hy (hKV y h)]

end StokesTransports

section ZeroSet

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}

/-- The chart representative of a form vanishes on the chart image of a set where the form does. -/
lemma DifferentialForm.chartRepr_eqOn_zero
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {S : Set M}
    (hS : ∀ y ∈ S, σ y = 0) (x : M) :
    EqOn (DifferentialForm.chartRepr I σ x) 0
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' S) := fun z hz ↦ by
  rw [DifferentialForm.chartRepr_congr_apply I (τ := 0) hz.1 (hS _ hz.2),
    DifferentialForm.chartRepr_apply_eq I _ x hz.1, DifferentialForm.coord_self]
  rfl

/-- **`d` vanishes at a point of the zero set of a form where that set is thick**: where its chart
image has the whole space as tangent cone, in some chart. -/
lemma DifferentialForm.extDeriv_eq_zero_of_tangentConeAt_eq_univ
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {S : Set M}
    (hS : ∀ y ∈ S, σ y = 0) {x₀ x : M} (hx : x ∈ (extChartAt I x₀).source) (hxS : x ∈ S)
    (hcone : tangentConeAt 𝕜 ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' S)
      (extChartAt I x₀ x) = univ) :
    DifferentialForm.extDeriv I σ x = 0 := by
  rw [DifferentialForm.extDeriv_eq_alternatizeUncurryFin]
  by_cases hd : DifferentiableWithinAt 𝕜 (DifferentialForm.chartRepr I σ x) (range I)
    (extChartAt I x x)
  swap
  · rw [fderivWithin_zero_of_not_differentiableWithinAt hd]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM 𝕜 E F)
  obtain ⟨Φ, hΦ⟩ := Manifold.isInvertible_tangentCoordChange I ⟨hx, mem_extChartAt_source x⟩
  have hT : tangentConeAt 𝕜 ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' S ∩
      (extChartAt I x₀).symm ⁻¹' (extChartAt I x).source) (extChartAt I x₀ x) = univ := by
    rw [tangentConeAt_inter_nhds (extChartAt_preimage_mem_nhds' hx (extChartAt_source_mem_nhds x)),
      hcone]
  refine (congrArg (ContinuousAlternatingMap.alternatizeUncurryFinCLM 𝕜 E F) ?_).trans
    (map_zero _)
  apply ContinuousLinearMap.ext
  intro v
  have hm := ((hasFDerivWithinAt_tangentCoordChange ⟨hx, mem_extChartAt_source x⟩).mono
    fun _ hz ↦ extChartAt_target_subset_range x₀
      (mem_of_mem_inter_left (mem_of_mem_inter_left hz))).mapsTo_tangent_cone
      (hT ▸ mem_univ (Φ.symm v))
  rw [comp_apply, (extChartAt I x₀).left_inv hx, ← hΦ, ContinuousLinearEquiv.coe_coe,
    Φ.apply_symm_apply] at hm
  refine (hd.hasFDerivWithinAt.mono fun _ hz ↦
    extChartAt_target_subset_range x (mem_of_mem_inter_left hz)).unique_on
      ((hasFDerivWithinAt_const 0 _ _).congr' (DifferentialForm.chartRepr_eqOn_zero I hS x)
      ⟨mem_extChartAt_target x, by rw [mem_preimage, (extChartAt I x).left_inv
        (mem_extChartAt_source x)]; exact hxS⟩) (tangentConeAt_mono ?_ hm)
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(extChartAt I x).map_source hz.2, ?_⟩
  rw [mem_preimage, comp_apply, (extChartAt I x).left_inv hz.2]
  exact hz.1.2

end ZeroSet

section ZeroSetMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- **`d` vanishes almost everywhere on the zero set of a form**: in every chart, for any additive
Haar measure, no regularity of the form asked. -/
lemma DifferentialForm.measure_extChartAt_target_inter_preimage_extDeriv_ne_zero
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x} {S : Set M}
    (hS : ∀ y ∈ S, σ y = 0) (x₀ : M) :
    μ ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹'
      {x | x ∈ S ∧ DifferentialForm.extDeriv I σ x ≠ 0}) = 0 := by
  refine measure_mono_null ?_ (Measure.measure_setOf_tangentConeAt_ne_univ_inter μ
    ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' S))
  intro z hz
  exact ⟨fun hcone ↦ hz.2.2
    (DifferentialForm.extDeriv_eq_zero_of_tangentConeAt_eq_univ I hS
      ((extChartAt I x₀).map_target hz.1) hz.2.1
      (by rwa [(extChartAt I x₀).right_inv hz.1])), hz.1, hz.2.1⟩

end ZeroSetMeasure
