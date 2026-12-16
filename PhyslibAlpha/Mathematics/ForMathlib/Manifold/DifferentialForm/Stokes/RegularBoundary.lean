/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Stokes.Boundary

/-!
# Localization at the regular boundary

Only parameters mapping into the support of the form contribute to the boundary integral.

## i. Overview

Second countability on the relevant parameters lets one compare parametrizations. Bounds in
terms of the distance to the zero set control the derivative of a shrinking cutoff.

## ii. Key results

* `Manifold.secondCountable_preimage_interior` localizes second countability.
* `DifferentialForm.tendsto_integral_norm_extDeriv_smul_sub` controls the cutoff error.

## iii. Table of contents

- A. The parameters over `interior K` are second countable

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 11.2.1, 11.2.3,
  11.3.2 and 11.3.4.
* N. Bourbaki, *General Topology*, Chapters 1–4, I §11.7 (the Poincaré–Volterra theorem).
-/

@[expose] public section

open Bundle Set Filter Metric Module Function MeasureTheory
open scoped Manifold ContDiff Topology NNReal

noncomputable section

section ParameterCountability

/-!
## A. The parameters over `interior K` are second countable

Under the hypotheses of the main theorem other than a Lindelöf hypothesis on the parameters, the
parameters mapped into `interior K` form a second countable space, with no invariance of domain:
at an immersive interior parameter `f` covers a neighbourhood in `∂A`
(`Manifold.exists_isOpen_inter_regularBoundary_subset_image`), such parameters are dense
(`ModelWithCorners.exists_isInteriorPoint_notMem`), so images of open sets have nonempty interior
in `∂A ∩ interior K`, and the injective Poincaré–Volterra lemma
(`TopologicalSpace.secondCountableTopology_of_continuous_injective_of_interior_image`) applies.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]

omit [IsManifold I 1 M] [IsManifold I₀ 1 M₀] in
/-- An outward-first orientation at a regular boundary point makes `mfderiv f` injective
(`Manifold.injective_mfderiv_and_mem_range_iff` at the outward functional of the point). -/
lemma Manifold.injective_mfderiv_of_frameSign_eq {A : Set M} {f : M₀ → M} {y : M₀}
    (hy : f y ∈ Manifold.regularBoundary I 1 A)
    {ĩ : Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hout : ∀ ξ (u : E) (w : Fin k → E₀),
      (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
        extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
      ξ.frameSign w = (ĩ ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l))) :
    Injective (mfderiv I₀ I f y) :=
  (Manifold.injective_mfderiv_and_mem_range_iff I
    (Manifold.exists_outward_of_mem_regularBoundary I hy).choose_spec.1 fun u hu ξ w ↦
      hout ξ u w ((Manifold.exists_outward_of_mem_regularBoundary I hy).choose_spec.2 u hu)).1

include k in
/-- An immersive interior parameter over `interior K` covers a neighbourhood in `∂A`: `f '' u`
contains `O ∩ ∂A` for an open `O ∋ f y`, whenever `u ∈ 𝓝 y`. The straightening of `∂A` at `f y`,
read as a one-face polyhedron, gives a sheet (`Manifold.exists_isOpen_sheet`) on which `f` lands
in the face hyperplane with invertible projected derivative, hence covers a neighbourhood there
(inverse function theorem); the straightening is injective. -/
lemma Manifold.exists_isOpen_inter_regularBoundary_subset_image {A K : Set M} {f : M₀ → M}
    (hf : ∀ y, f y ∈ interior K → ContMDiffAt I₀ I 1 f y)
    (hfr : ∀ y, f y ∈ interior K → f y ∈ Manifold.regularBoundary I 1 A) {y : M₀}
    (hyK : f y ∈ interior K) (hyi : I₀.IsInteriorPoint y) (hinj : Injective (mfderiv I₀ I f y))
    {u : Set M₀} (hu : u ∈ 𝓝 y) :
    ∃ O : Set M, IsOpen O ∧ f y ∈ O ∧ O ∩ Manifold.regularBoundary I 1 A ⊆ f '' u := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨U', hU', φ, hφ, hφi, hφd, ℓ, hℓ, hgerm⟩ := hfr y hyK
  have hP : (⋃ i : Fin 1, ⋂ j : Fin 1, {z | (fun _ _ ↦ ℓ : Fin 1 → Fin 1 → E →L[ℝ] ℝ) i j z ≤
      (fun _ _ ↦ ℓ (φ (f y)) : Fin 1 → Fin 1 → ℝ) i j}) = {z | ℓ z ≤ ℓ (φ (f y))} := by
    simp only [Set.iInter_const, Set.iUnion_const]
  rw [← hP] at hgerm
  obtain ⟨C, hCn, -, hCs, hCi, -, hCp⟩ := Manifold.exists_isCompact_of_map_nhdsWithin_eq I hU'
    hφ hφi hφd hgerm
  obtain ⟨i, j, -, s, hs, V, hVo, hyV, hVs, hV⟩ := Manifold.exists_isOpen_sheet I (K := interior K)
    hCs hCp hf hfr (by rwa [interior_interior]) (mem_interior_iff_mem_nhds.2 hCn)
    (fun ⟨_, _, _, _, _, _, hne, _, _⟩ ↦ hne rfl) hinj
  have hhyp : ∀ q ∈ V, ℓ (φ (f q)) = ℓ (φ (f y)) := fun q hq ↦ by
    rcases hs with rfl | rfl <;> simpa using (hV q hq).2.2.1
  obtain ⟨n, L, p, Linv, ξ, -, hL, hℓL, hp, hLinv, -⟩ :=
    ContinuousLinearMap.exists_hyperplane_data (E₁ := E₀) (Fact.out : finrank ℝ E = k + 1)
      (Fact.out : finrank ℝ E₀ = k) hℓ (ℓ (φ (f y)))
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).orientation
  have hk : finrank ℝ E = finrank ℝ E₀ + 1 := by
    rw [(Fact.out : finrank ℝ E = k + 1), (Fact.out : finrank ℝ E₀ = k)]
  have hΨd := Manifold.isInvertible_mfderiv_of_hyperplane I hVo hVs
    (fun q hq ↦ hf q (interior_subset (hV q hq).1)) hCs (fun q hq ↦ (hV q hq).2.1)
    (fun z hz ↦ (hCp z hz).1) (fun z hz ↦ (hCp z hz).2.2.1) hk hhyp hℓ hL hℓL hLinv p hyV hinj
  have hΨs : ContMDiffOn I₀ 𝓘(ℝ, E₀) 1 (fun q ↦ Linv (φ (f q) - p)) (u ∩ V) := fun q hq ↦
    ((Linv.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt.comp q
      ((hCp _ (hV q hq.2).2.1).1.comp q
        (hf q (interior_subset (hV q hq.2).1)))).contMDiffWithinAt
  have himg : (fun q ↦ Linv (φ (f q) - p)) '' (u ∩ V) ∈ 𝓝 (Linv (φ (f y) - p)) :=
    Manifold.image_mem_nhds_of_isInvertible_mfderiv I₀ (inter_mem hu (hVo.mem_nhds hyV)) hΨs
      hyi hΨd
  have hφc : ContinuousOn (fun x ↦ Linv (φ x - p)) (interior C) := fun x hx ↦
    ((Linv.continuous.comp (continuous_id.sub continuous_const)).continuousAt.comp
      (hCp x (interior_subset hx)).1.continuousAt).continuousWithinAt
  refine ⟨interior K ∩ (interior C ∩ (fun x ↦ Linv (φ x - p)) ⁻¹'
      interior ((fun q ↦ Linv (φ (f q) - p)) '' (u ∩ V))),
    isOpen_interior.inter (hφc.isOpen_inter_preimage isOpen_interior isOpen_interior),
    ⟨hyK, mem_interior_iff_mem_nhds.2 hCn, mem_interior_iff_mem_nhds.2 himg⟩, ?_⟩
  rintro x ⟨⟨-, hxC, hxΨ⟩, hxr⟩
  have hxC' := interior_subset hxC
  obtain ⟨hcx, -⟩ := Manifold.eq_and_eventually_le_of_inter_eq I hxr
    ((hCp x hxC').1.mdifferentiableAt one_ne_zero)
    (Manifold.isInvertible_mfderiv_of_fderivWithin I (hCs hxC')
      ((hCp x hxC').1.mdifferentiableAt one_ne_zero) (hCp x hxC').2.2.1)
    (hCp x hxC').2.1 isOpen_univ (mem_univ _) (ℓ' := ℓ) (c' := ℓ (φ (f y))) (by rw [hP])
  obtain ⟨q, ⟨hqu, hqV⟩, hq⟩ := interior_subset hxΨ
  exact ⟨q, hqu, hCi (hV q hqV).2.1 hxC' (sub_left_injective
    ((ContinuousLinearMap.apply_leftInverse_eq hk hℓ hL hℓL hLinv (v := φ (f q) - p)
      (by rw [map_sub, hhyp q hqV, hp, sub_self])).symm.trans ((congrArg L hq).trans
      (ContinuousLinearMap.apply_leftInverse_eq hk hℓ hL hℓL hLinv (v := φ x - p)
        (by rw [map_sub, hcx, hp, sub_self])))))⟩

variable [MeasurableSpace E₀] [BorelSpace E₀]

include k

/-- The parameters over `interior K` form a second countable space once `∂A ∩ interior K`
does and is Hausdorff: for `f` `C¹`, injective and into `∂A` over `interior K`, immersive off a
chart-null `N`. Its continuous injection into `∂A ∩ interior K` carries open sets to sets with
nonempty interior (`Manifold.exists_isOpen_inter_regularBoundary_subset_image` at an interior
parameter off `N`, `ModelWithCorners.exists_isInteriorPoint_notMem`), and the injective
Poincaré–Volterra lemma applies; no invariance of domain. -/
lemma Manifold.secondCountable_preimage_interior {A K : Set M}
    [SecondCountableTopology (Manifold.regularBoundary I 1 A ∩ interior K : Set M)]
    [T2Space (Manifold.regularBoundary I 1 A ∩ interior K : Set M)] {f : M₀ → M}
    (hf : ∀ y, f y ∈ interior K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' interior K))
    (hfr : ∀ y, f y ∈ interior K → f y ∈ Manifold.regularBoundary I 1 A) {N : Set M₀}
    (hN : ∀ y₀, f y₀ ∈ interior K → Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0)
    (hinj : ∀ y, f y ∈ interior K → y ∉ N → Injective (mfderiv I₀ I f y)) :
    SecondCountableTopology (f ⁻¹' interior K) := by
  have hUo : IsOpen (f ⁻¹' interior K) := isOpen_iff_mem_nhds.2 fun y hy ↦
    (hf y hy).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hy)
  have : LocallyPathConnectedSpace H₀ := I₀.locallyPathConnectedSpace
  have : LocallyConnectedSpace M₀ := ChartedSpace.locallyConnectedSpace H₀ M₀
  have : LocallyConnectedSpace (f ⁻¹' interior K) := hUo.locallyConnectedSpace
  have : LocallyCompactSpace H₀ := I₀.locallyCompactSpace
  have : LocallyCompactSpace M₀ := ChartedSpace.locallyCompactSpace H₀ M₀
  have : LocallyCompactSpace (f ⁻¹' interior K) := hUo.locallyCompactSpace
  let g : f ⁻¹' interior K → (Manifold.regularBoundary I 1 A ∩ interior K : Set M) := fun y ↦
    ⟨f y, hfr y y.2, y.2⟩
  refine TopologicalSpace.secondCountableTopology_of_continuous_injective_of_interior_image
    (f := g) (Continuous.subtype_mk (f := fun y : f ⁻¹' interior K ↦ f y)
      (continuous_iff_continuousAt.2 fun y ↦ (hf y y.2).continuousAt.comp
        continuous_subtype_val.continuousAt) _)
    (fun a b h ↦ Subtype.ext (hfi a.2 b.2 (congrArg Subtype.val h))) (fun u hu hne ↦ ?_)
  obtain ⟨_, ⟨y, hyu, rfl⟩, hyi, hyN⟩ := I₀.exists_isInteriorPoint_notMem Measure.addHaar
    one_ne_zero (hUo.isOpenMap_subtype_val u hu) (hne.image _) (by
      rintro _ ⟨z, -, rfl⟩
      exact hN z z.2)
  obtain ⟨O, hOo, hyO, hOs⟩ := Manifold.exists_isOpen_inter_regularBoundary_subset_image I
    (k := k) hf hfr y.2 hyi (hinj y y.2 hyN)
    ((hUo.isOpenMap_subtype_val u hu).mem_nhds ⟨y, hyu, rfl⟩)
  refine ⟨g y, mem_interior.2 ⟨((↑) : (Manifold.regularBoundary I 1 A ∩ interior K : Set M) →
    M) ⁻¹' O, fun z hz ↦ ?_, hOo.preimage continuous_subtype_val, hyO⟩⟩
  obtain ⟨_, ⟨w, hwu, rfl⟩, hwz⟩ := hOs ⟨hz, z.2.1⟩
  exact ⟨w, hwu, Subtype.ext hwz⟩

/-- The parameters over `interior K` are second countable when `M` is Hausdorff and
`A ∩ interior K` lies in a Lindelöf set `S` (for instance the compact `A ∩ K`), with `f`
outward-first off a chart-null set: `Manifold.secondCountable_preimage_interior`, the outward
orientation making `f` immersive (`Manifold.injective_mfderiv_of_frameSign_eq`). -/
lemma Manifold.secondCountable_preimage_interior_of_isLindelof [T2Space M] {A K S : Set M}
    (hc : IsLindelof S) (hS : A ∩ interior K ⊆ S) {f : M₀ → M}
    (hf : ∀ y, f y ∈ interior K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' interior K))
    (hfr : ∀ y, f y ∈ interior K → f y ∈ Manifold.regularBoundary I 1 A)
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ interior K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l))) :
    SecondCountableTopology (f ⁻¹' interior K) := by
  obtain ⟨N, hN, hNo⟩ := hout
  have : SecondCountableTopology H := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_subset_isLindelof H hc
    (T := Manifold.regularBoundary I 1 A ∩ interior K)
    fun x hx ↦ hS ⟨Manifold.regularBoundary_subset I 1 A hx.1, hx.2⟩
  exact Manifold.secondCountable_preimage_interior I (k := k) hf hfi hfr (fun y₀ _ ↦ hN y₀)
    fun y hy hyN ↦ Manifold.injective_mfderiv_of_frameSign_eq I (hfr y hy) (hNo y hy hyN)

/-- The parameters over `interior K` are second countable when `interior K` lies in one chart
domain, with no Hausdorff or compactness hypothesis: the chart domain is second countable and
Hausdorff (`Manifold.secondCountable_preimage_interior`). -/
lemma Manifold.secondCountable_preimage_interior_of_subset_source {A K : Set M} {x₀ : M}
    (hK : interior K ⊆ (extChartAt I x₀).source) {f : M₀ → M}
    (hf : ∀ y, f y ∈ interior K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' interior K))
    (hfr : ∀ y, f y ∈ interior K → f y ∈ Manifold.regularBoundary I 1 A)
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ interior K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l))) :
    SecondCountableTopology (f ⁻¹' interior K) := by
  obtain ⟨N, hN, hNo⟩ := hout
  have hY : Manifold.regularBoundary I 1 A ∩ interior K ⊆ (chartAt H x₀).source := fun x hx ↦ by
    rw [← extChartAt_source (I := I)]
    exact hK hx.2
  have hemb := (chartAt H x₀).isOpenEmbedding_restrict.isEmbedding.comp
    (Topology.IsEmbedding.inclusion hY)
  have : SecondCountableTopology H := I.secondCountableTopology
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  have := hemb.secondCountableTopology
  have := hemb.t2Space
  exact Manifold.secondCountable_preimage_interior I (k := k) hf hfi hfr (fun y₀ _ ↦ hN y₀)
    fun y hy hyN ↦ Manifold.injective_mfderiv_of_frameSign_eq I (hfr y hy) (hNo y hy hyN)

/-- Every set of parameters over `interior K` is Lindelöf, under the hypotheses of
`Manifold.secondCountable_preimage_interior`. -/
lemma Manifold.isLindelof_of_subset_preimage_interior {A K : Set M}
    [SecondCountableTopology (Manifold.regularBoundary I 1 A ∩ interior K : Set M)]
    [T2Space (Manifold.regularBoundary I 1 A ∩ interior K : Set M)] {f : M₀ → M}
    (hf : ∀ y, f y ∈ interior K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' interior K))
    (hfr : ∀ y, f y ∈ interior K → f y ∈ Manifold.regularBoundary I 1 A) {N : Set M₀}
    (hN : ∀ y₀, f y₀ ∈ interior K → Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0)
    (hinj : ∀ y, f y ∈ interior K → y ∉ N → Injective (mfderiv I₀ I f y)) {S : Set M₀}
    (hS : S ⊆ f ⁻¹' interior K) : IsLindelof S := by
  have := Manifold.secondCountable_preimage_interior I (k := k) hf hfi hfr hN hinj
  rw [← inter_eq_right.2 hS, ← Subtype.image_preimage_coe]
  exact (HereditarilyLindelofSpace.isLindelof _).image continuous_subtype_val

variable [MeasurableSpace E] [BorelSpace E]

/-- The map `f` carries the exceptional parameters over `interior K` to an `H^k`-null set: for
every chart-null `N'`, the parameters over `interior K` in `N'` or in `∂M₀` (critical or not) have
an image whose reading in every chart of `M` is `H^k`-null. The parameters are Lindelöf
(`Manifold.isLindelof_of_subset_preimage_interior`) and `f` is `C¹` there
(`Manifold.hausdorffMeasure_extChartAt_image_eq_zero`); no invariance of domain. -/
lemma Manifold.hausdorffMeasure_image_exceptional_eq_zero {A K : Set M}
    [SecondCountableTopology (Manifold.regularBoundary I 1 A ∩ interior K : Set M)]
    [T2Space (Manifold.regularBoundary I 1 A ∩ interior K : Set M)] {f : M₀ → M}
    (hf : ∀ y, f y ∈ interior K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' interior K))
    (hfr : ∀ y, f y ∈ interior K → f y ∈ Manifold.regularBoundary I 1 A) {N : Set M₀}
    (hN : ∀ y₀, f y₀ ∈ interior K → Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0)
    (hinj : ∀ y, f y ∈ interior K → y ∉ N → Injective (mfderiv I₀ I f y)) {N' : Set M₀}
    (hN' : ∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N') = 0) (x₀ : M) :
    Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      (f '' (f ⁻¹' interior K ∩ (N' ∪ I₀.boundary M₀)) ∩ (extChartAt I x₀).source)) = 0 :=
  Manifold.hausdorffMeasure_extChartAt_image_eq_zero I₀ I (Fact.out : finrank ℝ E₀ = k)
    (Manifold.isLindelof_of_subset_preimage_interior I (k := k) hf hfi hfr hN hinj subset_rfl) hf
    inter_subset_left (fun y₀ ↦ by
      rw [inter_union_distrib_left, preimage_union, inter_union_distrib_left]
      exact measure_union_null
        (measure_mono_null (inter_subset_inter_right _ (preimage_mono inter_subset_right))
          (hN' y₀))
        (measure_mono_null (inter_subset_inter_right _ (preimage_mono inter_subset_right))
          (I₀.addHaar_extChartAt_target_inter_preimage_boundary_eq_zero Measure.addHaar
            one_ne_zero y₀))) x₀

end ParameterCountability

section RegularBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]

/-- **The boundary side of the Stokes formula is integrable** (Bourbaki, *Variétés* 11.3.4:
"`ω|∂A` est intégrable dans `∂A`"): with `A` polyhedral at every point of the compact `A ∩ K`, the
pullback density along an injective `C¹` parametrization `f` of the regular boundary is
integrable, for every `ĩ` outward-first off a chart-null set of `M₀` and every orientation field
`o₀`; `K` need not be closed, and `M` is of class `C¹`. In the proof, finitely many compact
straightening neighbourhoods cover `A ∩ K`, and off the chart-null set, the skeleton and `∂M₀`,
`f` reads on a sheet of one face hyperplane (`Manifold.exists_isOpen_sheet`), whose projection
bounds each chart piece by the area of its image
(`DifferentialForm.integrableOn_chartDensity_of_hyperplane`).
`DifferentialForm.densityIntegrable_pullback_of_regularBoundary` asks `T2Space` only of an open
`U ⊇ A ∩ K`. Compactness of `A ∩ K`, `η = 0` off `K`, injectivity and `hfr` are forced
(`DifferentialForm.BoundaryHypothesesWitness.not_isCompact_inter_univ`,
`DifferentialForm.BoundaryHypothesesWitness.not_eq_zero_of_notMem_empty_ηd`,
`DifferentialForm.MainHypothesesWitness.not_injOn_fp`,
`DifferentialForm.MainHypothesesWitness.not_hfr_fq`). -/
lemma DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space
    {A K : Set M}
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) (hηK : ∀ x ∉ K, η x = 0)
    (hA : ∀ x ∈ A ∩ K, Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hη : ∀ x ∈ A ∩ K, ∃ o : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    (o₀ : M₀ → Orientation ℝ E₀ (Fin k)) :
    Manifold.DensityIntegrable I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) := by
  classical
  rcases isEmpty_or_nonempty M₀ with hM₀ | hM₀
  · exact Manifold.densityIntegrable_of_isEmpty I₀ _
  have : Nonempty M := hM₀.map f
  obtain ⟨N, hN, hout⟩ := hout
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have ζ₀ : Orientation ℝ E (Fin (k + 1)) :=
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).orientation
  choose! U hU φ hφ hφi hφd a b ℓ c hgerm using hA
  choose! C hCn hCc hCs hCi hCb hCp using fun x (hx : x ∈ A ∩ K) ↦
    Manifold.exists_isCompact_of_map_nhdsWithin_eq I (hU x hx) (hφ x hx) (hφi x hx) (hφd x hx)
      (hgerm x hx)
  obtain ⟨J, hJ, hJcov⟩ := hc.elim_nhds_subcover (fun x ↦ interior (C x))
    fun x hx ↦ interior_mem_nhds.2 (hCn x hx)
  have : Nonempty (Orientation ℝ E₀ (Fin k)) :=
    ⟨(finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).orientation⟩
  choose! n L p Linv ξ hn hL hℓL hp hLinv hξ using
    fun (ℓ' : E →L[ℝ] ℝ) (c' : ℝ) (h : ℓ' ≠ 0) ↦
      ContinuousLinearMap.exists_hyperplane_data (Fact.out : finrank ℝ E = k + 1)
        (Fact.out : finrank ℝ E₀ = k) h c' ζ₀
  choose! B hB using fun (g : M × (E →L[ℝ] ℝ) × ℝ) (hg : g.1 ∈ A ∩ K) ↦
    (hc.inter_right (hCc g.1 hg).isClosed).exists_bound_of_continuousOn
      (f := fun y ↦ ((SignType.sign (fderivWithin ℝ (φ g.1 ∘ (extChartAt I g.1).symm) (range I)
        (extChartAt I g.1 y)).det : ℝ) *
          (ξ g.2.1 g.2.2).frameSign (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k))) •
        (η y (if 0 < (tangentCoordChange I g.1 y y).det then ζ₀ else -ζ₀)
          (fun i ↦ tangentCoordChange I g.1 y y ((fderivWithin ℝ (φ g.1 ∘ (extChartAt I g.1).symm)
            (range I) (extChartAt I g.1 y)).inverse (L g.2.1 g.2.2
              (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k) i)))) : W))
      fun y hy ↦ (DifferentialForm.continuousAt_smul_apply_inverse_fderivWithin I hodd
        (hCs g.1 hg hy.2) (hη y hy.1).choose_spec (hCp g.1 hg y hy.2).2.2.1
        (hCp g.1 hg y hy.2).2.2.2 ζ₀ _ _).continuousWithinAt
  -- the immersion off `N`
  have hDf : ∀ q, f q ∈ K → q ∉ N → Injective (mfderiv I₀ I f q) := fun q hq hqN ↦
    (Manifold.injective_mfderiv_and_mem_range_iff I
      (Manifold.exists_outward_of_mem_regularBoundary I (hfr q hq)).choose_spec.1
      fun u hu ξ' w ↦ hout q hq hqN ξ' u w
        ((Manifold.exists_outward_of_mem_regularBoundary I (hfr q hq)).choose_spec.2 u hu)).1
  -- the skeleton points
  set Ξ : Set M₀ := ⋃ x ∈ (J : Set M), ({q | f q ∈ K ∧ q ∉ N ∧ f q ∈ C x} ∩
    (φ x ∘ f) ⁻¹' {w | ∃ i j i' j', ℓ x i j ≠ 0 ∧ ℓ x i' j' ≠ 0 ∧
      {y | ℓ x i j y = c x i j} ≠ {y | ℓ x i' j' y = c x i' j'} ∧ ℓ x i j w = c x i j ∧
        ℓ x i' j' w = c x i' j'}) with hΞdef
  have hΞ : ∀ y₀ : M₀, Measure.addHaar ((extChartAt I₀ y₀).target ∩
      (extChartAt I₀ y₀).symm ⁻¹' Ξ) = 0 := fun y₀ ↦ by
    rw [hΞdef, preimage_iUnion₂, inter_iUnion₂]
    refine (measure_biUnion_null_iff J.countable_toSet).2 fun x hx ↦
      Manifold.addHaar_extChartAt_target_inter_preimage_eq_zero_of_hausdorffMeasure I₀
        (T := {q | f q ∈ K ∧ q ∉ N ∧ f q ∈ C x})
        (Fact.out : finrank ℝ E₀ = k) (fun q hq ↦ (hCp x (hJ x hx) (f q) hq.2.2).1.comp q
          (hf q hq.1)) (fun q hq ↦ ?_)
        (MeasureTheory.Measure.hausdorffMeasure_polyhedron_skeleton_eq_zero
          (Fact.out : finrank ℝ E = k + 1) (ℓ x) (c x)) y₀
    rw [mfderiv_comp q (((hCp x (hJ x hx) (f q) hq.2.2).1).mdifferentiableAt one_ne_zero)
      ((hf q hq.1).mdifferentiableAt one_ne_zero)]
    exact (Manifold.isInvertible_mfderiv_of_fderivWithin I (hCs x (hJ x hx) hq.2.2)
      ((hCp x (hJ x hx) (f q) hq.2.2).1.mdifferentiableAt one_ne_zero)
        (hCp x (hJ x hx) (f q) hq.2.2).2.2.1).injective.comp (hDf q hq.1 hq.2.1)
  -- the finitely many sheets
  set G : Finset (M × (E →L[ℝ] ℝ) × ℝ) := J.biUnion fun x ↦ Finset.univ.image
    fun t : Fin (a x) × Fin (b x) × Bool ↦ (x, (if t.2.2 then (1 : ℝ) else -1) • ℓ x t.1 t.2.1,
      (if t.2.2 then (1 : ℝ) else -1) * c x t.1 t.2.1) with hGdef
  set ρ := DifferentialForm.orientedDensity I₀ o₀ fun y ↦
    DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y with hρdef
  set TG : Set M₀ := {q | ρ q ≠ 0 ∧ q ∉ N ∧ q ∉ Ξ ∧ I₀.IsInteriorPoint q} with hTG
  have hgood : ∀ q ∈ TG, ∃ g ∈ G, ∃ V : Set M₀, IsOpen V ∧ q ∈ V ∧
      V ⊆ (extChartAt I₀ q).source ∧ g.2.1 ≠ 0 ∧ g.1 ∈ A ∩ K ∧ ∀ q' ∈ V, f q' ∈ interior K ∧
        f q' ∈ C g.1 ∧ g.2.1 (φ g.1 (f q')) = g.2.2 ∧
        (∀ᶠ y in 𝓝[A] f q', g.2.1 (φ g.1 y) ≤ g.2.1 (φ g.1 (f q'))) ∧
        Injective (mfderiv I₀ I f q') := by
    intro q hq
    obtain ⟨x, hxJ, hxC⟩ := mem_iUnion₂.1 (hJcov ⟨Manifold.regularBoundary_subset I 1 A
      (hfr q (interior_subset (DifferentialForm.mem_interior_of_orientedDensity_pullback_ne_zero
        I hodd hηK hη hfr o₀ hq.1))), interior_subset
          (DifferentialForm.mem_interior_of_orientedDensity_pullback_ne_zero I hodd hηK hη hfr o₀
            hq.1)⟩)
    obtain ⟨i, j, hℓ0, s, hs, V, hVo, hqV, hVs, hV⟩ := Manifold.exists_isOpen_sheet I
      (hCs x (hJ x hxJ)) (hCp x (hJ x hxJ)) hf hfr
      (DifferentialForm.mem_interior_of_orientedDensity_pullback_ne_zero I hodd hηK hη hfr o₀ hq.1)
      hxC (fun h ↦ hq.2.2.1 (mem_iUnion₂.2 ⟨x, hxJ, ⟨interior_subset
        (DifferentialForm.mem_interior_of_orientedDensity_pullback_ne_zero I hodd hηK hη hfr o₀
          hq.1), hq.2.1, interior_subset hxC⟩, h⟩))
      (hDf q (interior_subset (DifferentialForm.mem_interior_of_orientedDensity_pullback_ne_zero
        I hodd hηK hη hfr o₀ hq.1)) hq.2.1)
    refine ⟨(x, s • ℓ x i j, s * c x i j), ?_, V, hVo, hqV, hVs,
      smul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hℓ0, hJ x hxJ, hV⟩
    rcases hs with rfl | rfl
    · exact Finset.mem_biUnion.2 ⟨x, hxJ, Finset.mem_image.2 ⟨(i, j, true), Finset.mem_univ _,
        by simp⟩⟩
    · exact Finset.mem_biUnion.2 ⟨x, hxJ, Finset.mem_image.2 ⟨(i, j, false), Finset.mem_univ _,
        by simp⟩⟩
  choose! gr hgrG V hVo hqV hVs hgrℓ hgrx hV using hgood
  -- each sheet map is injective on the union of its sheets
  have hinjg : ∀ g, InjOn (fun q ↦ Linv g.2.1 g.2.2 (φ g.1 (f q) - p g.2.1 g.2.2))
      (⋃ q ∈ {q ∈ TG | gr q = g}, V q) := by
    intro g z₁ hz₁ z₂ hz₂ h
    obtain ⟨q₁, ⟨hq₁, rfl⟩, hzV₁⟩ := mem_iUnion₂.1 hz₁
    obtain ⟨q₂, ⟨hq₂, hg⟩, hzV₂⟩ := mem_iUnion₂.1 hz₂
    exact hfi (interior_subset (s := K) (hV q₁ hq₁ z₁ hzV₁).1)
      (interior_subset (s := K) (hV q₂ hq₂ z₂ hzV₂).1)
      (hCi _ (hgrx q₁ hq₁) (hV q₁ hq₁ z₁ hzV₁).2.1 (hg ▸ (hV q₂ hq₂ z₂ hzV₂).2.1)
        (sub_left_injective ((ContinuousLinearMap.apply_leftInverse_eq
          (by rw [(Fact.out : finrank ℝ E = k + 1), (Fact.out : finrank ℝ E₀ = k)])
          (hgrℓ q₁ hq₁) (hL _ _ (hgrℓ q₁ hq₁)) (hℓL _ _ (hgrℓ q₁ hq₁)) (hLinv _ _ (hgrℓ q₁ hq₁))
          (by rw [map_sub, (hV q₁ hq₁ z₁ hzV₁).2.2.1, hp _ _ (hgrℓ q₁ hq₁), sub_self])).symm.trans
          ((congrArg (L (gr q₁).2.1 (gr q₁).2.2) h).trans (ContinuousLinearMap.apply_leftInverse_eq
            (by rw [(Fact.out : finrank ℝ E = k + 1), (Fact.out : finrank ℝ E₀ = k)])
            (hgrℓ q₁ hq₁) (hL _ _ (hgrℓ q₁ hq₁)) (hℓL _ _ (hgrℓ q₁ hq₁))
            (hLinv _ _ (hgrℓ q₁ hq₁)) (by rw [map_sub, (hg ▸ (hV q₂ hq₂ z₂ hzV₂).2.2.1 :
              (gr q₁).2.1 (φ (gr q₁).1 (f z₂)) = (gr q₁).2.2), hp _ _ (hgrℓ q₁ hq₁),
                sub_self]))))))
  -- the interior points of the sheets form a Lindelöf set
  have hintM : IsOpen (I₀.interior M₀) := I₀.isOpen_interior one_ne_zero
  have hLopen : IsOpen (⋃ g ∈ (G : Set (M × (E →L[ℝ] ℝ) × ℝ)), ⋃ q ∈ {q ∈ TG | gr q = g},
      V q ∩ I₀.interior M₀) :=
    isOpen_biUnion fun g _ ↦ isOpen_biUnion fun q hq ↦ (hVo q hq.1).inter hintM
  have hLind : IsLindelof (⋃ g ∈ (G : Set (M × (E →L[ℝ] ℝ) × ℝ)), ⋃ q ∈ {q ∈ TG | gr q = g},
      V q ∩ I₀.interior M₀) := by
    refine G.finite_toSet.isLindelof_biUnion fun g _ ↦ IsLindelof.of_injOn_of_image_mem_nhds
      ((hinjg g).mono (iUnion₂_mono fun q _ ↦ inter_subset_left)) fun z hz V' hV' ↦ ?_
    obtain ⟨q, ⟨hq, rfl⟩, hzq, hzint⟩ := mem_iUnion₂.1 hz
    refine Filter.mem_of_superset (Manifold.image_mem_nhds_of_isInvertible_mfderiv I₀
      (φ := fun y ↦ Linv (gr q).2.1 (gr q).2.2 (φ (gr q).1 (f y) - p (gr q).2.1 (gr q).2.2))
      (U := V' ∩ (V q ∩ I₀.interior M₀))
      (inter_mem hV' (((hVo q hq).inter hintM).mem_nhds ⟨hzq, hzint⟩))
      (fun y hy ↦ (((Linv (gr q).2.1 (gr q).2.2).contDiff.comp (contDiff_id.sub
        contDiff_const)).contMDiff.contMDiffAt.comp y ((hCp _ (hgrx q hq) (f y)
          (hV q hq y hy.2.1).2.1).1.comp y (hf y (interior_subset (s := K)
            (hV q hq y hy.2.1).1)))).contMDiffWithinAt) hzint
      (Manifold.isInvertible_mfderiv_of_hyperplane I (hVo q hq) (hVs q hq)
        (fun y hy ↦ hf y (interior_subset (s := K) (hV q hq y hy).1)) (hCs _ (hgrx q hq))
        (fun y hy ↦ (hV q hq y hy).2.1) (fun y hy ↦ (hCp _ (hgrx q hq) y hy).1)
        (fun y hy ↦ (hCp _ (hgrx q hq) y hy).2.2.1)
        (by rw [(Fact.out : finrank ℝ E = k + 1), (Fact.out : finrank ℝ E₀ = k)])
        (fun y hy ↦ (hV q hq y hy).2.2.1) (hgrℓ q hq) (hL _ _ (hgrℓ q hq)) (hℓL _ _ (hgrℓ q hq))
        (hLinv _ _ (hgrℓ q hq)) _ hzq (hV q hq z hzq).2.2.2.2)) (image_mono fun y hy ↦
          ⟨hy.1, mem_iUnion₂.2 ⟨q, ⟨hq, rfl⟩, hy.2⟩⟩)
  -- countably many sheets cover it
  obtain ⟨r, hr, hrcov⟩ := hLind.elim_countable_subcover (fun q : TG ↦ V q)
    (fun q ↦ hVo q q.2) fun z hz ↦ by
      obtain ⟨g, -, hzg⟩ := mem_iUnion₂.1 hz
      obtain ⟨q, ⟨hq, -⟩, hzq, -⟩ := mem_iUnion₂.1 hzg
      exact mem_iUnion.2 ⟨⟨q, hq⟩, hzq⟩
  have htTG : ∀ q ∈ Subtype.val '' r, q ∈ TG := fun q ⟨q', _, hq'⟩ ↦ hq' ▸ q'.2
  obtain ⟨P, hP, -, hPV⟩ := Manifold.exists_isChartPartition_of_subset I₀ (hr.image _)
    (fun q hq ↦ hVo q (htTG q hq)) (fun q hq ↦ hVs q (htTG q hq)) (fun z hz ↦ by
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hrcov hz)
      exact mem_iUnion₂.2 ⟨i, mem_image_of_mem _ hi, hzi⟩)
    fun q _ ↦ IsOpen.measurableSet_extChartAt_target_inter I₀ hLopen q
  have hP' : Manifold.IsChartPartition I₀ (Subtype.val '' r) P {q | ρ q ≠ 0} := by
    refine hP.mono I₀ (N := N ∪ Ξ ∪ I₀.boundary M₀) (fun q hq ↦ ?_) fun y₀ ↦ ?_
    · by_cases hqN : q ∈ N
      · exact Or.inr (Or.inl (Or.inl hqN))
      by_cases hqΞ : q ∈ Ξ
      · exact Or.inr (Or.inl (Or.inr hqΞ))
      rcases I₀.isInteriorPoint_or_isBoundaryPoint q with hi | hb
      · exact Or.inl (mem_iUnion₂.2 ⟨gr q, hgrG q ⟨hq, hqN, hqΞ, hi⟩,
          mem_iUnion₂.2 ⟨q, ⟨⟨hq, hqN, hqΞ, hi⟩, rfl⟩, hqV q ⟨hq, hqN, hqΞ, hi⟩, hi⟩⟩)
      · exact Or.inr (Or.inr hb)
    · rw [preimage_union, preimage_union, inter_union_distrib_left, inter_union_distrib_left]
      exact measure_union_null (measure_union_null (hN y₀) (hΞ y₀))
        (ModelWithCorners.addHaar_extChartAt_target_inter_preimage_boundary_eq_zero
          Measure.addHaar I₀ one_ne_zero y₀)
  -- each piece is integrable, with integral at most its sheet bound times its sheet area
  have hball : ∀ q ∈ Subtype.val '' r, (fun y ↦ Linv (gr q).2.1 (gr q).2.2
      (φ (gr q).1 (f y) - p (gr q).2.1 (gr q).2.2)) '' P q ⊆ closedBall 0
        (‖Linv (gr q).2.1 (gr q).2.2‖ * (‖φ (gr q).1 (gr q).1‖ + 1 + ‖p (gr q).2.1 (gr q).2.2‖)) :=
    fun q hq ↦ image_subset_iff.2 fun y hy ↦ mem_closedBall_zero_iff.2
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (norm_le_of_mem_closedBall (hCb _ (hgrx q (htTG q hq))
          (mem_image_of_mem _ (hV q (htTG q hq) y (hPV q hq hy)).2.1))) le_rfl)) (norm_nonneg _)))
  have hLD : ∀ q ∈ Subtype.val '' r,
      IntegrableOn (Manifold.chartDensity I₀ ρ q)
        ((extChartAt I₀ q).target ∩ (extChartAt I₀ q).symm ⁻¹' P q)
        (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar ∧
      ∫ z in (extChartAt I₀ q).target ∩ (extChartAt I₀ q).symm ⁻¹' P q,
        ‖Manifold.chartDensity I₀ ρ q z‖
          ∂(finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar ≤
        max (B (gr q)) 0 * (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar.real
          ((fun y ↦ Linv (gr q).2.1 (gr q).2.2 (φ (gr q).1 (f y) - p (gr q).2.1 (gr q).2.2)) ''
            P q) ∧
      MeasurableSet ((fun y ↦ Linv (gr q).2.1 (gr q).2.2
        (φ (gr q).1 (f y) - p (gr q).2.1 (gr q).2.2)) '' P q) := fun q hq ↦
    DifferentialForm.integrableOn_chartDensity_of_hyperplane I hodd o₀ (hVo q (htTG q hq))
      (hVs q (htTG q hq)) (fun y hy ↦ hf y (interior_subset (s := K) (hV q (htTG q hq) y hy).1))
      (hfi.mono fun y hy ↦ interior_subset (s := K) (hV q (htTG q hq) y hy).1) (hN q)
      (fun y hy hyN ↦ hout y (interior_subset (s := K) (hV q (htTG q hq) y hy).1) hyN)
      (fun y hy ↦ hη (f y) ⟨Manifold.regularBoundary_subset I 1 A
        (hfr y (interior_subset (s := K) (hV q (htTG q hq) y hy).1)),
          interior_subset (s := K) (hV q (htTG q hq) y hy).1⟩)
      (hCs _ (hgrx q (htTG q hq))) (fun y hy ↦ (hV q (htTG q hq) y hy).2.1)
      (hCi _ (hgrx q (htTG q hq))) (fun y hy ↦ (hCp _ (hgrx q (htTG q hq)) y hy).1)
      (fun y hy ↦ (hCp _ (hgrx q (htTG q hq)) y hy).2.2.1)
      (fun y hy ↦ (hCp _ (hgrx q (htTG q hq)) y hy).2.2.2)
      (fun y hy ↦ (hV q (htTG q hq) y hy).2.2.1) (fun y hy ↦ (hV q (htTG q hq) y hy).2.2.2.1)
      (hn _ _ (hgrℓ q (htTG q hq))) (hL _ _ (hgrℓ q (htTG q hq)))
      (hℓL _ _ (hgrℓ q (htTG q hq))) (hLinv _ _ (hgrℓ q (htTG q hq)))
      (hp _ _ (hgrℓ q (htTG q hq))) ζ₀ (hξ _ _ (hgrℓ q (htTG q hq)))
      (fun y hy ↦ (hB (gr q) (hgrx q (htTG q hq)) (f y) ⟨⟨Manifold.regularBoundary_subset I 1 A
        (hfr y (interior_subset (s := K) (hV q (htTG q hq) y hy).1)),
          interior_subset (s := K) (hV q (htTG q hq) y hy).1⟩,
            (hV q (htTG q hq) y hy).2.1⟩).trans (le_max_left _ _))
      (hPV q hq) (hP.2.1 q hq)
      ((measure_mono (hball q hq)).trans_lt measure_closedBall_lt_top).ne
  refine (Manifold.densityIntegrable_iff I₀ hP').2
      ⟨fun q hq ↦ (hLD q hq).1, summable_of_sum_le (c := ∑ g ∈ G, max (B g) 0 *
        (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar.real
          (closedBall 0 (‖Linv g.2.1 g.2.2‖ * (‖φ g.1 g.1‖ + 1 + ‖p g.2.1 g.2.2‖))))
        (fun q ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun u ↦ ?_⟩
  calc ∑ q ∈ u, ∫ z in (extChartAt I₀ (q : M₀)).target ∩ (extChartAt I₀ (q : M₀)).symm ⁻¹' P q,
        ‖Manifold.chartDensity I₀ ρ q z‖
          ∂(finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar
      ≤ ∑ q ∈ u, max (B (gr q)) 0 *
        (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar.real
          ((fun y ↦ Linv (gr q).2.1 (gr q).2.2 (φ (gr q).1 (f y) - p (gr q).2.1 (gr q).2.2)) ''
            P q) := Finset.sum_le_sum fun q _ ↦ (hLD q q.2).2.1
    _ = ∑ g ∈ G, ∑ q ∈ u.filter (fun q ↦ gr q.1 = g), max (B (gr q)) 0 *
        (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar.real
          ((fun y ↦ Linv (gr q).2.1 (gr q).2.2 (φ (gr q).1 (f y) - p (gr q).2.1 (gr q).2.2)) ''
            P q) := (Finset.sum_fiberwise_of_maps_to
              (g := fun q : ↥(Subtype.val '' r) ↦ gr q.1)
              (fun q _ ↦ hgrG q.1 (htTG q.1 q.2)) _).symm
    _ ≤ _ := Finset.sum_le_sum fun g _ ↦ ?_
  have hdisj : (↑(u.filter fun q ↦ gr q.1 = g) : Set ↥(Subtype.val '' r)).PairwiseDisjoint
      fun q ↦ (fun y ↦ Linv g.2.1 g.2.2 (φ g.1 (f y) - p g.2.1 g.2.2)) '' P q :=
    fun q₁ hq₁ q₂ hq₂ hne ↦ Set.disjoint_left.2 fun v ⟨y₁, hy₁, hv₁⟩ ⟨y₂, hy₂, hv₂⟩ ↦
      Set.disjoint_left.1 (hP.2.2.2.1 q₁.2 q₂.2 fun h ↦ hne (Subtype.ext h)) hy₁
        ((hinjg g (mem_iUnion₂.2 ⟨q₂, ⟨htTG _ q₂.2,
          (Finset.mem_filter.1 (Finset.mem_coe.1 hq₂)).2⟩, hPV _ q₂.2 hy₂⟩)
          (mem_iUnion₂.2 ⟨q₁, ⟨htTG _ q₁.2, (Finset.mem_filter.1 (Finset.mem_coe.1 hq₁)).2⟩,
            hPV _ q₁.2 hy₁⟩) (hv₂.trans hv₁.symm)) ▸ hy₂)
  calc ∑ q ∈ u.filter (fun q ↦ gr q.1 = g), max (B (gr q)) 0 *
        (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar.real
          ((fun y ↦ Linv (gr q).2.1 (gr q).2.2 (φ (gr q).1 (f y) - p (gr q).2.1 (gr q).2.2)) ''
            P q)
      = ∑ q ∈ u.filter (fun q ↦ gr q.1 = g), max (B g) 0 *
        (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar.real
          ((fun y ↦ Linv g.2.1 g.2.2 (φ g.1 (f y) - p g.2.1 g.2.2)) '' P q) :=
        Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.1 hq).2]
    _ = max (B g) 0 * (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar.real
          (⋃ q ∈ u.filter (fun q ↦ gr q.1 = g),
            (fun y ↦ Linv g.2.1 g.2.2 (φ g.1 (f y) - p g.2.1 g.2.2)) '' P q) := by
        rw [← Finset.mul_sum, measureReal_biUnion_finset hdisj
          (fun q hq ↦ (Finset.mem_filter.1 hq).2 ▸ (hLD q q.2).2.2)
          (fun q hq ↦ ((measure_mono ((Finset.mem_filter.1 hq).2 ▸ hball q q.2)).trans_lt
            measure_closedBall_lt_top).ne)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono (iUnion₂_subset fun q hq ↦
        (Finset.mem_filter.1 hq).2 ▸ hball q q.2) measure_closedBall_lt_top.ne) (le_max_right _ _)

end RegularBoundary

section ChartLeibniz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Leibniz defect `d (χ τ) - χ dτ` in a chart: for `χ` on the model, differentiable at the
chart image of `p`, and `τ` differentiable at `p`, the defect of `d` on `(χ ∘ chart) • τ`, on a
frame carried from the chart, is bounded by `‖Dχ‖` times the values of `τ` on the faces of the
frame. -/
lemma DifferentialForm.norm_extDeriv_smul_extChartAt_sub_le {k : ℕ} {x₀ p : M}
    (hp : p ∈ (extChartAt I x₀).source) {χ : E → ℝ}
    (hχ : DifferentiableAt ℝ χ (extChartAt I x₀ p))
    {τ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) y (τ y)) p) (v : Fin (k + 1) → E) :
    ‖DifferentialForm.extDeriv I (fun q ↦ χ (extChartAt I x₀ q) • τ q) p
        (fun i ↦ tangentCoordChange I x₀ p p (v i)) - χ (extChartAt I x₀ p) •
          DifferentialForm.extDeriv I τ p (fun i ↦ tangentCoordChange I x₀ p p (v i))‖ ≤
      ‖fderiv ℝ χ (extChartAt I x₀ p)‖ * ∑ i, ‖v i‖ *
        ‖τ p (Fin.removeNth i fun j ↦ tangentCoordChange I x₀ p p (v j))‖ := by
  have hφ : MDifferentiableAt I 𝓘(ℝ) (fun q ↦ χ (extChartAt I x₀ q)) p :=
    (mdifferentiableAt_iff_differentiableAt.2 hχ).comp p
      (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I]))
  have hT : HasFDerivWithinAt ((fun q ↦ χ (extChartAt I x₀ q)) ∘ (extChartAt I p).symm)
      ((fderiv ℝ χ (extChartAt I x₀ p)).comp (tangentCoordChange I p x₀ p)) (range I)
        (extChartAt I p p) := by
    refine HasFDerivAt.comp_hasFDerivWithinAt (g := χ) _ ?_
      (hasFDerivWithinAt_tangentCoordChange ⟨mem_extChartAt_source p, hp⟩)
    rw [(extChartAt I p).left_inv (mem_extChartAt_source p)]
    exact hχ.hasFDerivAt
  have hD' : ∀ w : E, fderivWithin ℝ ((fun q ↦ χ (extChartAt I x₀ q)) ∘ (extChartAt I p).symm)
      (range I) (extChartAt I p p) (tangentCoordChange I x₀ p p w) =
        fderiv ℝ χ (extChartAt I x₀ p) w := fun w ↦ by
    rw [hT.fderivWithin (I.uniqueDiffOn _ (extChartAt_target_subset_range p
      (mem_extChartAt_target p))), ContinuousLinearMap.comp_apply,
      tangentCoordChange_comp ⟨⟨hp, mem_extChartAt_source p⟩, hp⟩, tangentCoordChange_self hp]
  rw [DifferentialForm.extDeriv_fun_smul_apply I hφ hτ, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_zsmul_le _ _).trans ?_)
  have h1 : ‖((-1 : ℤ) ^ (i : ℕ))‖ = 1 := by simp
  rw [h1, one_mul, norm_smul, hD', ← mul_assoc]
  gcongr
  exact (fderiv ℝ χ (extChartAt I x₀ p)).le_opNorm (v i)

/-- A `C¹` form vanishing on a compact set is bounded near that set, in a chart, by distance to it
times the product of the frame norms. Class `2` transfers `C¹` regularity between charts. -/
lemma DifferentialForm.exists_norm_apply_le_infDist [IsManifold I 2 M] {k : ℕ}
    {x₀ : M} {F : Set M} (hF : IsCompact F) (hFs : F ⊆ (extChartAt I x₀).source)
    {τ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hτ : ∀ x ∈ F, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) y (τ y)) x)
    (hτ0 : ∀ x ∈ F, τ x = 0) :
    ∃ δ > 0, ∃ C : ℝ≥0, ∀ p ∈ (extChartAt I x₀).source,
      extChartAt I x₀ p ∈ thickening δ (extChartAt I x₀ '' F) → ∀ v : Fin k → E,
      ‖τ p (fun i ↦ tangentCoordChange I x₀ p p (v i))‖ ≤
        C * infDist (extChartAt I x₀ p) (extChartAt I x₀ '' F) * ∏ i, ‖v i‖ := by
  have hFc : IsCompact (extChartAt I x₀ '' F) :=
    hF.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hFs)
  have hFr : extChartAt I x₀ '' F ⊆ range I := by
    rintro z ⟨x, hx, rfl⟩
    exact extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source (hFs hx))
  have hloc : ∀ z ∈ extChartAt I x₀ '' F, ∃ C : ℝ≥0, ∃ t ∈ 𝓝[range I] z,
      LipschitzOnWith C (DifferentialForm.chartRepr I τ x₀) t := by
    rintro z ⟨x, hx, rfl⟩
    exact (DifferentialForm.contDiffWithinAt_chartRepr_of_mem_source I (hFs hx)
      (hτ x hx)).exists_lipschitzOnWith I.convex_range
  have hz : ∀ z ∈ extChartAt I x₀ '' F, DifferentialForm.chartRepr I τ x₀ z = 0 := by
    rintro z ⟨x, hx, rfl⟩
    exact ContinuousAlternatingMap.ext fun v ↦ by
      rw [DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange I _ (hFs hx), hτ0 x hx]
      rfl
  rcases hFc.exists_dist_le_mul_infDist hFr hloc hz with ⟨δ, hδ, C, hC⟩
  refine ⟨δ, hδ, C, fun p hp hpd v ↦ ?_⟩
  rw [← DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange I τ hp]
  refine ((DifferentialForm.chartRepr I τ x₀ (extChartAt I x₀ p)).le_opNorm v).trans ?_
  exact mul_le_mul_of_nonneg_right (by simpa only [dist_zero_right] using
    (hC _ ⟨extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hp), hpd⟩))
    (Finset.prod_nonneg fun i _ ↦ norm_nonneg (v i))

/-- For a `C¹` form zero on a compact set, the chartwise Leibniz error of shrinking cutoffs
tends to zero in integral on compact sets, for any measure finite on compacts. -/
lemma DifferentialForm.tendsto_integral_norm_extDeriv_smul_sub
    [MeasurableSpace E] [BorelSpace E] [IsManifold I 2 M] {k : ℕ}
    {F S : Set M} {x₀ : M} (hF : IsCompact F) (hFs : F ⊆ (extChartAt I x₀).source)
    (hS : IsCompact S) (hSs : S ⊆ (extChartAt I x₀).source)
    {τ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hτF : ∀ p ∈ F, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun q ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) q (τ q)) p)
    (hτS : ∀ p ∈ S, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun q ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) q (τ q)) p)
    (hτ0 : ∀ p ∈ F, τ p = 0)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {r : ι → ℝ} (hr : ∀ m, 0 < r m) (hrlim : Tendsto r l (𝓝 0))
    {χ : ι → E → ℝ} (hχ : ∀ m, ContDiff ℝ 1 (χ m)) (hχle : ∀ m z, χ m z ≤ 1)
    (hχ1 : ∀ m z, z ∉ thickening (r m) (extChartAt I x₀ '' F) → χ m z = 1)
    {D : ℝ≥0} (hD : ∀ m z, ‖fderiv ℝ (χ m) z‖ ≤ D / r m)
    (v : Fin (k + 1) → E) (μ : Measure E) [IsFiniteMeasureOnCompacts μ] :
    Tendsto (fun m ↦ ∫ z in extChartAt I x₀ '' S,
      ‖DifferentialForm.chartRepr I (DifferentialForm.extDeriv I
          (fun q ↦ χ m (extChartAt I x₀ q) • τ q)) x₀ z v -
        χ m z • DifferentialForm.chartRepr I (DifferentialForm.extDeriv I τ) x₀ z v‖ ∂μ)
      l (𝓝 0) := by
  have hFc : IsCompact (extChartAt I x₀ '' F) :=
    hF.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hFs)
  have hSc : IsCompact (extChartAt I x₀ '' S) :=
    hS.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hSs)
  have hSr : extChartAt I x₀ '' S ⊆ range I := by
    rintro z ⟨p, hp, rfl⟩
    exact extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source (hSs hp))
  have hg : ContinuousOn (DifferentialForm.chartRepr I τ x₀) (extChartAt I x₀ '' S) := by
    rintro z ⟨p, hp, rfl⟩
    exact (DifferentialForm.contDiffWithinAt_chartRepr_of_mem_source I (hSs hp)
      (hτS p hp)).continuousWithinAt.mono hSr
  have hg0 : ∀ z ∈ extChartAt I x₀ '' F, DifferentialForm.chartRepr I τ x₀ z = 0 := by
    rintro z ⟨p, hp, rfl⟩
    exact ContinuousAlternatingMap.ext fun w ↦ by
      rw [DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange I _ (hFs hp), hτ0 p hp]
      rfl
  obtain ⟨δ, hδ, C, hC⟩ := DifferentialForm.exists_norm_apply_le_infDist I hF hFs hτF hτ0
  have hbound : ∀ᵐ z ∂μ.restrict (extChartAt I x₀ '' S),
      z ∈ thickening δ (extChartAt I x₀ '' F) →
        ‖DifferentialForm.chartRepr I τ x₀ z‖ ≤ C * infDist z (extChartAt I x₀ '' F) := by
    filter_upwards [ae_restrict_mem hSc.measurableSet] with z hz hzd
    rcases hz with ⟨p, hp, rfl⟩
    refine ContinuousAlternatingMap.opNorm_le_bound _ (mul_nonneg C.2 infDist_nonneg) fun w ↦ ?_
    rw [DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange I _ (hSs hp)]
    exact hC p (hSs hp) hzd w
  have : IsFiniteMeasure (μ.restrict (extChartAt I x₀ '' S)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hSc.measure_lt_top⟩
  have hlim : Tendsto (fun m ↦ ∫ z in extChartAt I x₀ '' S,
      ‖fderiv ℝ (χ m) z‖ * ‖DifferentialForm.chartRepr I τ x₀ z‖ ∂μ) l (𝓝 0) :=
    MeasureTheory.tendsto_integral_norm_fderiv_mul_of_le_infDist
      (hg.norm.integrableOn_compact hSc).aestronglyMeasurable
      (Eventually.of_forall fun z hz ↦ hg0 z (hFc.isClosed.closure_eq ▸ hz)) hδ hbound hr hrlim
      (fun m ↦ ((hχ m).continuous_fderiv (by simp)).norm.aestronglyMeasurable)
      hχle hχ1 hD
  have hint : ∀ m, IntegrableOn (fun z ↦ ‖fderiv ℝ (χ m) z‖ *
      ‖DifferentialForm.chartRepr I τ x₀ z‖) (extChartAt I x₀ '' S) μ := fun m ↦
    (((hχ m).continuous_fderiv (by simp)).norm.continuousOn.mul hg.norm).integrableOn_compact hSc
  have hface : ∀ p ∈ (extChartAt I x₀).source, ∑ i, ‖v i‖ *
      ‖τ p (Fin.removeNth i fun j ↦ tangentCoordChange I x₀ p p (v j))‖ ≤
      (∑ i, ‖v i‖ * ∏ j, ‖Fin.removeNth i v j‖) *
        ‖DifferentialForm.chartRepr I τ x₀ (extChartAt I x₀ p)‖ := by
    intro p hp
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc _ = ‖v i‖ * ‖DifferentialForm.chartRepr I τ x₀ (extChartAt I x₀ p)
            (Fin.removeNth i v)‖ := by
              rw [DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange I _ hp]
              rfl
         _ ≤ ‖v i‖ * (‖DifferentialForm.chartRepr I τ x₀ (extChartAt I x₀ p)‖ *
            ∏ j, ‖Fin.removeNth i v j‖) := mul_le_mul_of_nonneg_left
              ((DifferentialForm.chartRepr I τ x₀ (extChartAt I x₀ p)).le_opNorm _)
              (norm_nonneg _)
         _ = _ := by ring
  refine squeeze_zero (fun m ↦ integral_nonneg fun z ↦ norm_nonneg _) (fun m ↦ ?_)
    (by simpa only [mul_zero] using
      (hlim.const_mul (∑ i, ‖v i‖ * ∏ j, ‖Fin.removeNth i v j‖)))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z ↦ norm_nonneg _)
    ((hint m).const_mul _) ?_
  filter_upwards [ae_restrict_mem hSc.measurableSet] with z hz
  rcases hz with ⟨p, hp, rfl⟩
  rw [DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange I _ (hSs hp),
    DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange I _ (hSs hp)]
  refine (DifferentialForm.norm_extDeriv_smul_extChartAt_sub_le I (hSs hp)
    ((hχ m).differentiable one_ne_zero _) ((hτS p hp).mdifferentiableAt one_ne_zero) v).trans ?_
  calc _ ≤ ‖fderiv ℝ (χ m) (extChartAt I x₀ p)‖ *
      ((∑ i, ‖v i‖ * ∏ j, ‖Fin.removeNth i v j‖) *
        ‖DifferentialForm.chartRepr I τ x₀ (extChartAt I x₀ p)‖) :=
          mul_le_mul_of_nonneg_left (hface p (hSs hp)) (norm_nonneg _)
       _ = _ := by ring

end ChartLeibniz
