/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Stokes.Model

/-!
# Transport of the polyhedral Stokes formula

The image of a polyhedron under a differentiable parametrization supplies the local chart case.

## i. Overview

The change of variables transports the model formula. Integrability of the pulled back
boundary density is treated separately from the equality of integrals.

## ii. Key results

* `DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq` transports the formula.

## iii. Table of contents

- A. Images of polyhedra and integrability of the boundary density

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 11.2.1, 11.2.3,
  11.3.2 and 11.3.4.
* N. Bourbaki, *General Topology*, Chapters 1–4, I §11.7 (the Poincaré–Volterra theorem).
-/

/-!
## A. Images of polyhedra and integrability of the boundary density
-/

@[expose] public section

open Bundle Set Filter Metric Module Function MeasureTheory
open scoped Manifold ContDiff Topology NNReal

noncomputable section

section ImagePolyhedronStokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}

/-- A polyhedral germ in a model space is locally polyhedral, through the identity. -/
lemma Manifold.isLocallyPolyhedralAt_of_eventuallyEq {n : WithTop ℕ∞} {P : Set E} {x : E}
    {a b : ℕ} {ℓ : Fin a → Fin b → E →L[ℝ] ℝ} {c : Fin a → Fin b → ℝ}
    (h : P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) :
    Manifold.IsLocallyPolyhedralAt 𝓘(ℝ, E) n P x :=
  ⟨univ, univ_mem, id, contMDiffOn_id, injOn_id _, by
    rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩, a, b, ℓ, c, by
    rw [map_id]
    exact nhdsWithin_eq_iff_eventuallyEqSet.2 h⟩

/-- A regular boundary point of a polyhedral germ is flat: where `P` is near `z` a finite union of
finite intersections of closed half-spaces and `z ∈ ∂P`, `P` is near `z` a closed half-space
through `z` (`Manifold.exists_eventuallyEq_setOf_le_of_map_nhdsWithin_eq` at the identity). -/
lemma Manifold.exists_eventuallyEq_setOf_le_of_mem_regularBoundary {P : Set E} {z : E}
    (hz : z ∈ Manifold.regularBoundary 𝓘(ℝ, E) 1 P)
    (hP : ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ),
      P =ᶠ[𝓝 z] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) :
    ∃ l : E →L[ℝ] ℝ, l ≠ 0 ∧ P =ᶠ[𝓝 z] {y | l y ≤ l z} := by
  obtain ⟨a, b, ℓ, c, h⟩ := hP
  obtain ⟨l, hl, hQ⟩ := Manifold.exists_eventuallyEq_setOf_le_of_map_nhdsWithin_eq 𝓘(ℝ, E) hz
    (φ := id) mdifferentiableAt_id (by
      rw [mfderiv_id]
      exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩) (by
      rw [map_id]
      exact nhdsWithin_eq_iff_eventuallyEqSet.2 h)
  exact ⟨l, hl, h.trans hQ⟩

/-- On a model space, a form `C¹` within `R` at `x` is `C¹` within `R` at `x` as a map into the
model fibre. -/
lemma DifferentialForm.contDiffWithinAt_of_contMDiffWithinAt {R : Set E} {x : E}
    {σ : Π x : E, TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] Trivial E W x}
    (hσ : ContMDiffWithinAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) R x) :
    ContDiffWithinAt (F := E [⋀^Fin k]→L[ℝ] W) ℝ 1 (fun y ↦ σ y) R x := by
  have hread : (fun y ↦ (trivializationAt (E [⋀^Fin k]→L[ℝ] W)
      (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] Trivial E W y) x ⟨y, σ y⟩).2) =
      (fun y ↦ σ y : E → E [⋀^Fin k]→L[ℝ] W) := by
    funext y
    simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
      inCoordinates_tangent_trivial_modelSpace]
    rfl
  rw [← hread]
  exact (contMDiffWithinAt_section_iff.1 hσ).contDiffWithinAt

/-- On a model space, a form `C¹` within `R` at the points of `S ∩ K` and vanishing off the closed
`K` is `C¹` on `R ∩ O`, as a map into the model fibre, for some open `O ⊇ S`. -/
lemma DifferentialForm.exists_isOpen_contDiffOn_of_contMDiffWithinAt {S K R : Set E}
    (hK : IsClosed K)
    {σ : Π x : E, TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] Trivial E W x} (hσK : ∀ x ∉ K, σ x = 0)
    (hσ : ∀ x ∈ S ∩ K, ContMDiffWithinAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) R x) :
    ∃ O, IsOpen O ∧ S ⊆ O ∧ ContDiffOn (F := E [⋀^Fin k]→L[ℝ] W) ℝ 1 (fun x ↦ σ x) (R ∩ O) := by
  choose! u hu hxu hcd using fun x hx ↦
    (DifferentialForm.contDiffWithinAt_of_contMDiffWithinAt (hσ x hx)).contDiffOn' le_rfl (by simp)
  refine ⟨(⋃ x ∈ S ∩ K, u x) ∪ Kᶜ, (isOpen_biUnion fun x hx ↦ hu x hx).union hK.isOpen_compl,
    fun x hx ↦ ?_, contDiffOn_of_locally_contDiffOn fun y hy ↦ ?_⟩
  · by_cases hxK : x ∈ K
    · exact Or.inl (mem_biUnion ⟨hx, hxK⟩ (hxu x ⟨hx, hxK⟩))
    · exact Or.inr hxK
  · rcases hy.2 with hy' | hy'
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy'
      exact ⟨u x, hu x hx, hyx, (hcd x hx).mono fun z hz ↦ ⟨Or.inr hz.1.1, hz.2⟩⟩
    · exact ⟨Kᶜ, hK.isOpen_compl, hy',
        (contDiffOn_const (c := (0 : E [⋀^Fin k]→L[ℝ] W))).congr fun z hz ↦ hσK z hz.2⟩

variable [FiniteDimensional ℝ E]

/-- The image of a flat boundary point `z` is a regular boundary point of `h '' P` (Bourbaki
11.3.2), when `h` is `C¹` on `P` with invertible derivative within `P` at `z`, injective on `P`,
and `invFunOn h P` is continuous within `h '' P` at `h z`: the local inverse of a `C¹` extension
of `h` across the half-space straightens `h '' P`. -/
lemma Manifold.image_mem_regularBoundary_of_eventuallyEq_setOf_le {P : Set E} {z : E}
    {l : E →L[ℝ] ℝ} (hl : l ≠ 0) (hz : P =ᶠ[𝓝 z] {y | l y ≤ l z}) {h : E → E}
    (hh : ContDiffOn ℝ 1 h P) {L : E ≃L[ℝ] E} (hd : HasFDerivWithinAt h (L : E →L[ℝ] E) P z)
    (hi : InjOn h P) (hhe : ContinuousWithinAt (invFunOn h P) (h '' P) (h z)) :
    h z ∈ Manifold.regularBoundary 𝓘(ℝ, E) 1 (h '' P) := by
  obtain ⟨U, hU, φ, hφ, hφi, hφd, hφz, hmap⟩ :=
    exists_map_nhdsWithin_image_eq_halfSpace hl hz rfl hh hd hi hhe
  refine ⟨U, hU, φ, contMDiffOn_iff_contDiffOn.2 hφ, hφi, ?_, l, hl, ?_⟩
  · rw [mfderiv_eq_fderiv, hφd.fderiv]
    exact ⟨L.symm, rfl⟩
  · rw [hmap, hφz]

variable [MeasurableSpace E] [BorelSpace E] [Fact (finrank ℝ E = k + 1)]

/-- No point of the image over a part of `P` without interior is a regular boundary point: if `P`
misses its interior on an open `U ∋ z`, is a polyhedral germ at `z`, and `invFunOn h P` is
continuous within `h '' P` at `h z`, then near `h z` the image `h '' P` is the image of a Haar-null
part of `P`, so `h z` is not adherent to the interior of `h '' P`. -/
lemma Manifold.image_notMem_regularBoundary_of_inter_interior_eq_empty {P U : Set E} {z : E}
    (hzP : z ∈ P) (hU : IsOpen U) (hzU : z ∈ U) (hUP : U ∩ interior P = ∅) {a b : ℕ}
    {ℓ : Fin a → Fin b → E →L[ℝ] ℝ} {c : Fin a → Fin b → ℝ}
    (hPz : P =ᶠ[𝓝 z] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) {h : E → E} (hh : ContDiffOn ℝ 1 h P)
    (hi : InjOn h P) (hhe : ContinuousWithinAt (invFunOn h P) (h '' P) (h z)) :
    h z ∉ Manifold.regularBoundary 𝓘(ℝ, E) 1 (h '' P) := by
  intro hxb
  obtain ⟨V, hV, hV0⟩ :=
    Manifold.IsLocallyPolyhedralAt.exists_mem_nhds_addHaar_inter_frontier_eq_zero 𝓘(ℝ, E)
      (Manifold.isLocallyPolyhedralAt_of_eventuallyEq (n := 1) hPz)
  have hS : Measure.addHaar (h '' (P ∩ (U ∩ V))) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      ((hh.differentiableOn one_ne_zero).mono inter_subset_left)
      (measure_mono_null (s := P ∩ (U ∩ V)) (t := V ∩ frontier P) (fun y hy ↦
        ⟨hy.2.2, subset_closure hy.1, fun hyi ↦ (hUP ▸ ⟨hy.2.1, hyi⟩ : y ∈ (∅ : Set E))⟩)
        (by simpa [extChartAt_model_space_eq_id, chartAt_self_eq] using hV0 z))
  have hgz : Tendsto (invFunOn h P) (𝓝[h '' P] (h z)) (𝓝 z) := by
    simpa only [ContinuousWithinAt, hi.leftInvOn_invFunOn hzP] using hhe
  obtain ⟨T, hTo, hzT, hTsub⟩ := mem_nhdsWithin.1 (hgz (inter_mem (hU.mem_nhds hzU) hV))
  have hTS : T ∩ h '' P ⊆ h '' (P ∩ (U ∩ V)) := fun y hy ↦ by
    obtain ⟨w, hwP, rfl⟩ := hy.2
    exact ⟨invFunOn h P (h w), ⟨invFunOn_mem ⟨w, hwP, rfl⟩, hTsub hy⟩, invFunOn_eq ⟨w, hwP, rfl⟩⟩
  obtain ⟨y, hyT, hyI⟩ := mem_closure_iff_nhds.1
    (Manifold.mem_closure_interior_of_mem_regularBoundary 𝓘(ℝ, E) hxb) T (hTo.mem_nhds hzT)
  exact ((hTo.inter isOpen_interior).measure_pos Measure.addHaar ⟨y, hyT, hyI⟩).ne'
    (measure_mono_null (fun w hw ↦ hTS ⟨hw.1, interior_subset hw.2⟩) hS)

/-- The regular boundary of the image is the image of the regular boundary, up to the image of
the skeleton: at a point of `h '' P ∩ K` regular for `h '' P`, the preimage is a regular
boundary point of `P` or lies in `Z`, when near each point of `Kw ⊇ P ∩ h ⁻¹' K` off `Z` the set
`P` fills an open set, misses its interior, or is a half-space. Interior points go to interior
points (the inverse function theorem); where `P` has empty interior its image is Haar-null near
the point (the inverse `invFunOn h P` is continuous there), so the point is not adherent to the
interior of the image. -/
lemma Manifold.regularBoundary_image_inter_subset {P K Kw Z : Set E}
    (hP : ∀ x ∈ P, ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ),
      P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) {h : E → E} (hh : ContDiffOn ℝ 1 h P)
    (hhd : ∀ y ∈ P, ∃ L : E ≃L[ℝ] E, HasFDerivWithinAt h (L : E →L[ℝ] E) P y)
    (hi : InjOn h P) (hhe : ∀ y ∈ h '' P ∩ K, ContinuousWithinAt (invFunOn h P) (h '' P) y)
    (hKw : P ∩ h ⁻¹' K ⊆ Kw) {N : ℕ} {ℓ : Fin N → E →L[ℝ] ℝ} {c : Fin N → ℝ}
    (hℓ : ∀ j, ℓ j ≠ 0)
    (hcl : ∀ y ∈ Kw \ Z, ∃ U, IsOpen U ∧ y ∈ U ∧ (U ⊆ interior P ∨ U ∩ interior P = ∅ ∨
      ∃ j, P ∩ U = {x | ℓ j x ≤ c j} ∩ U)) :
    Manifold.regularBoundary 𝓘(ℝ, E) 1 (h '' P) ∩ K ⊆
      h '' Manifold.regularBoundary 𝓘(ℝ, E) 1 P ∪ h '' (Z ∩ P) := by
  rintro x ⟨hxb, hxK⟩
  obtain ⟨z, hzP, rfl⟩ := Manifold.regularBoundary_subset 𝓘(ℝ, E) 1 _ hxb
  by_cases hzZ : z ∈ Z
  · exact Or.inr ⟨z, ⟨hzZ, hzP⟩, rfl⟩
  refine Or.inl ?_
  obtain ⟨L, hL⟩ := hhd z hzP
  have hint : z ∉ interior P := fun hz ↦ Manifold.notMem_interior_of_mem_regularBoundary hxb
    (mem_interior_image_of_hasFDerivWithinAt hz hh hL)
  obtain ⟨U, hU, hzU, h1 | h2 | ⟨j, hj⟩⟩ := hcl z ⟨hKw ⟨hzP, hxK⟩, hzZ⟩
  · exact absurd (h1 hzU) hint
  · obtain ⟨a, b, ℓ', c', hPz⟩ := hP z hzP
    exact absurd hxb (Manifold.image_notMem_regularBoundary_of_inter_interior_eq_empty hzP hU hzU
      h2 hPz hh hi (hhe (h z) ⟨mem_image_of_mem h hzP, hxK⟩))
  · rcases lt_or_eq_of_le (α := ℝ) (hj ▸ ⟨hzP, hzU⟩ : z ∈ {x | ℓ j x ≤ c j} ∩ U).1 with
      hlt | heq
    · exact absurd (interior_maximal (t := U ∩ {y | ℓ j y < c j}) (fun y hy ↦
        (hj.symm ▸ ⟨le_of_lt (α := ℝ) hy.2, hy.1⟩ : y ∈ P ∩ U).1)
        (hU.inter (isOpen_lt (ℓ j).continuous continuous_const)) ⟨hzU, hlt⟩) hint
    · exact ⟨z, Manifold.mem_regularBoundary_of_eventuallyEq_setOf_le (hℓ j) heq
        (eventuallyEq_of_inter_eq hU hj hzU), rfl⟩

open Classical in
/-- The region side of the Stokes formula over the image of a polyhedron: the integral of `dσ`
over `h '' P` is the integral over the interior of `P` of the pulled-back `h^* (dσ)`, signed by
the determinant, `dσ` read within any `R ⊇ h '' P` (change of variables: the boundary of `P` near
the compact `P ∩ h ⁻¹' K` is Haar-null and so is its image). -/
lemma DifferentialForm.densityIntegral_ite_image_extDeriv_eq_setIntegral_interior
    {P K R : Set E} (hK : IsClosed K)
    (hP : ∀ x ∈ P, ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ),
      P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) {h : E → E} (hh : ContDiffOn ℝ 1 h P)
    (hhd : ∀ y ∈ P, ∃ L : E ≃L[ℝ] E, HasFDerivWithinAt h (L : E →L[ℝ] E) P y)
    (hhi : InjOn h P) (hhR : MapsTo h P R) (hKp : IsCompact (P ∩ h ⁻¹' K))
    {σ : Π x : E, TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] Trivial E W x} (hσK : ∀ x ∉ K, σ x = 0)
    (o : Orientation ℝ E (Fin (k + 1))) :
    Manifold.densityIntegral 𝓘(ℝ, E) (DifferentialForm.orientedDensity 𝓘(ℝ, E) (fun _ ↦ o)
        fun x ↦ if x ∈ h '' P then DifferentialForm.extDeriv 𝓘(ℝ, E) σ x else 0) =
      ∫ x in interior P, o.frameSign (finBasisOfFinrankEq ℝ E Fact.out) •
        ((SignType.sign (fderivWithin ℝ h P x).det : ℝ) •
          (extDerivWithin (fun y : E ↦ (σ y : E [⋀^Fin k]→L[ℝ] W)) R (h x)).compContinuousLinearMap
            (fderivWithin ℝ h P x)) (finBasisOfFinrankEq ℝ E Fact.out)
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar := by
  set bE := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)
  set μ := bE.addHaar
  set σ' : E → E [⋀^Fin k]→L[ℝ] W := fun y ↦ σ y with hσ'
  set g : E → W := fun y ↦ o.frameSign bE • _root_.extDeriv σ' y bE with hg
  set Kp := P ∩ h ⁻¹' K with hKpdef
  have hdσK : ∀ y ∉ K, _root_.extDeriv σ' y = 0 := fun y hy ↦ by
    rw [Filter.EventuallyEq.extDeriv_eq (Filter.eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds hy)
      fun z hz ↦ hσK z hz : σ' =ᶠ[𝓝 y] fun _ ↦ 0)]
    simp only [_root_.extDeriv, fderiv_fun_const, Pi.zero_apply]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E W)
  have hdσK' : ∀ y ∉ K, DifferentialForm.extDeriv 𝓘(ℝ, E) σ y = 0 := fun y hy ↦ by
    rw [DifferentialForm.extDeriv_modelSpace]
    exact hdσK y hy
  have hgK : ∀ y ∉ K, g y = 0 := fun y hy ↦ by simp [hg, hdσK y hy]
  set ρd : Π x : E, Module.AbsDensity ℝ (TangentSpace 𝓘(ℝ, E) x) W (Fin (k + 1)) := fun x ↦
    if x ∈ h '' P then DifferentialForm.orientedDensity 𝓘(ℝ, E) (fun _ ↦ o)
      (DifferentialForm.extDeriv 𝓘(ℝ, E) σ) x else 0 with hρd
  have h1 : DifferentialForm.orientedDensity 𝓘(ℝ, E) (fun _ ↦ o)
      (fun x ↦ if x ∈ h '' P then DifferentialForm.extDeriv 𝓘(ℝ, E) σ x else 0) = ρd := by
    funext x
    by_cases hx : x ∈ h '' P
    · simp only [DifferentialForm.orientedDensity_eq_ofOrientation, hρd, hx, ↓reduceIte]
      rfl
    · simp only [DifferentialForm.orientedDensity_eq_ofOrientation, hρd, hx, ↓reduceIte,
        ContinuousAlternatingMap.toAlternatingMap_zero]
      exact Module.Density.ofOrientation_zero _
  have hKpi : IsCompact (h '' Kp) :=
    hKp.image_of_continuousOn (hh.continuousOn.mono inter_subset_left)
  rw [h1, Manifold.densityIntegral_eq_setIntegral 𝓘(ℝ, E) (x₀ := (0 : E))
    (by rw [extChartAt_model_space_eq_id]; exact subset_univ _)]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target, Measure.restrict_univ]
  have h2 : ∫ y, Manifold.chartDensity 𝓘(ℝ, E) ρd 0 y ∂μ = ∫ y in h '' Kp, g y ∂μ := by
    rw [← integral_indicator hKpi.isClosed.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    unfold Manifold.chartDensity
    simp only [hρd, extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      id_eq]
    by_cases hy : y ∈ h '' Kp
    · rw [ite_eq_left (image_mono inter_subset_left hy), indicator_of_mem hy]
      simp [chartAt_self_eq, hg]
      exact (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans
        (by rw [DifferentialForm.extDeriv_modelSpace]; rfl)
    · rw [indicator_of_notMem hy]
      by_cases hy' : y ∈ h '' P
      · rw [ite_eq_left hy', DifferentialForm.orientedDensity_apply,
          hdσK' ((extChartAt 𝓘(ℝ, E) 0).symm y)
          (by simpa [extChartAt_model_space_eq_id, chartAt_self_eq] using (fun hyK ↦ hy (by
            obtain ⟨x, hx, rfl⟩ := hy'
            exact ⟨x, ⟨hx, hyK⟩, rfl⟩) : y ∉ K)),
          ContinuousAlternatingMap.coe_zero,
          Pi.zero_apply, smul_zero]
      · rw [ite_eq_right hy', Module.Density.zero_apply]
  rw [h2]
  have hPloc : ∀ x ∈ Kp, x ∉ (∅ : Set E) → Manifold.IsLocallyPolyhedralAt 𝓘(ℝ, E) 1 P x :=
    fun x hx _ ↦ by
      obtain ⟨a, b, ℓ, c, hx'⟩ := hP x hx.1
      exact Manifold.isLocallyPolyhedralAt_of_eventuallyEq hx'
  have hfr0 : Measure.addHaar (Kp ∩ frontier P) = 0 := by
    simpa [extChartAt_model_space_eq_id, chartAt_self_eq] using
      Manifold.addHaar_extChartAt_target_inter_frontier_eq_zero 𝓘(ℝ, E) hPloc (by simp) (0 : E)
  have hKpI : μ (Kp \ interior P) = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure μ Measure.addHaar
      (measure_mono_null (s := Kp \ interior P) (t := Kp ∩ frontier P)
        (fun x hx ↦ ⟨hx.1, subset_closure hx.1.1, hx.2⟩) hfr0)
  have h3 : h '' Kp =ᵐ[μ] h '' (Kp ∩ interior P) := ae_eq_set.2 ⟨measure_mono_null
      (s := h '' Kp \ h '' (Kp ∩ interior P)) (t := h '' (Kp \ interior P))
      (fun y ⟨⟨x, hx, hxy⟩, hy⟩ ↦ ⟨x, ⟨hx, fun hxi ↦ hy ⟨x, ⟨hx, hxi⟩, hxy⟩⟩, hxy⟩)
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
        ((hh.differentiableOn one_ne_zero).mono fun x hx ↦ hx.1.1) hKpI),
    measure_mono_null (fun y hy ↦ (hy.2 (image_mono inter_subset_left hy.1)).elim) measure_empty⟩
  rw [setIntegral_congr_set h3, integral_image_eq_integral_abs_det_fderiv_smul μ
    (hKp.isClosed.measurableSet.inter isOpen_interior.measurableSet)
    (f' := fderivWithin ℝ h P) (fun x hx ↦ ((hh.differentiableOn one_ne_zero) x
      hx.1.1).hasFDerivWithinAt.mono (inter_subset_left.trans inter_subset_left))
    (hhi.mono (inter_subset_left.trans inter_subset_left)),
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_interior.measurableSet
      inter_subset_right (fun x hx ↦ by
        rw [hgK (h x) (fun hxK ↦ hx.2 ⟨⟨interior_subset hx.1, hxK⟩, hx.1⟩), smul_zero])]
  refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ ?_
  obtain ⟨L, hL⟩ := hhd x (interior_subset hx)
  have hRn : R ∈ 𝓝 (h x) := mem_interior_iff_mem_nhds.1 (interior_mono hhR.image_subset
    (mem_interior_image_of_hasFDerivWithinAt hx hh hL))
  have hext : extDerivWithin σ' R (h x) = _root_.extDeriv σ' (h x) := by
    simp only [extDerivWithin, _root_.extDeriv, fderivWithin_of_mem_nhds hRn]
  simp only [hg]
  rw [hext, ← o.frameSign_comp_smul (_root_.extDeriv σ' (h x)) bE (fderivWithin ℝ h P x),
    o.frameSign_comp, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_smul, mul_comm]

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  [Fact (finrank ℝ E₀ = k)]

attribute [local instance] ChartedSpace.ofDiscreteTopology in
open Classical in
/-- The sheets of `P` read through `h` are the boundary of `h '' P`: the sum over the sheets of
`P` of the integrals of `h^* σ`, signed by `det dh`, read outward-first, is the boundary integral
of `σ` along any parametrization `f` of the regular boundary of `h '' P` as in
`DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq`. -/
lemma DifferentialForm.sum_sheets_image_eq_densityIntegral_pullback
    [Fact (finrank ℝ ((Fin 0 → ℝ) × E₀) = k)] {P K Kw Z : Set E} (hK : IsCompact K)
    (hP : ∀ x ∈ P, ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ) (c : Fin a → Fin b → ℝ),
      P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) {h : E → E} (hh : ContDiffOn ℝ 1 h P)
    (hhd : ∀ y ∈ P, ∃ L : E ≃L[ℝ] E, HasFDerivWithinAt h (L : E →L[ℝ] E) P y)
    (hhi : InjOn h P) (hhe : ∀ y ∈ h '' P ∩ K, ContinuousWithinAt (invFunOn h P) (h '' P) y)
    (hKw : P ∩ h ⁻¹' K ⊆ Kw) {N : ℕ} {ℓ : Fin N → E →L[ℝ] ℝ} {c : Fin N → ℝ} {nv : Fin N → E}
    {L : Fin N → (Fin 0 → ℝ) × E₀ →L[ℝ] E} {p : Fin N → E}
    (hn : ∀ j, ℓ j (nv j) = 1) (hLi : ∀ j, Injective (L j)) (hℓL : ∀ j w, ℓ j (L j w) = 0)
    (hp : ∀ j, ℓ j (p j) = c j) (hd : ∀ j j', {y | ℓ j y ≤ c j} = {y | ℓ j' y ≤ c j'} → j = j')
    (hZH : Measure.hausdorffMeasure (k : ℝ) Z = 0)
    (hcl : ∀ y ∈ Kw \ Z, ∃ U, IsOpen U ∧ y ∈ U ∧ (U ⊆ interior P ∨ U ∩ interior P = ∅ ∨
      ∃ j, P ∩ U = {x | ℓ j x ≤ c j} ∩ U))
    {σ : Π x : E, TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] Trivial E W x} (hσK : ∀ x ∉ K, σ x = 0)
    (o : Orientation ℝ E (Fin (k + 1)))
    (hint : ∀ j, Integrable ({w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
      (fun w ↦ o.frameSign (Fin.cons (nv j)
        (⇑(L j) ∘ finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) Fact.out)) •
        (if p j + L j w ∈ P then (SignType.sign (fderivWithin ℝ h P (p j + L j w)).det : ℝ) •
          (σ (h (p j + L j w)) : E [⋀^Fin k]→L[ℝ] W).compContinuousLinearMap
            (fderivWithin ℝ h P (p j + L j w)) else 0)
          (⇑(L j) ∘ finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) Fact.out)))
      (finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) (Fact.out : _ = k)).addHaar)
    {f : M₀ → E} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ 𝓘(ℝ, E) 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hL : IsLindelof (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ h '' Manifold.regularBoundary 𝓘(ℝ, E) 1 P)
    (hcov : Measure.hausdorffMeasure (k : ℝ)
      ((h '' Manifold.regularBoundary 𝓘(ℝ, E) 1 P ∩ K) \ range f) = 0)
    {o₀ : M₀ → Orientation ℝ E₀ (Fin k)}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), f y + t • v ∉ h '' P) →
        (o₀ y).frameSign w = o.frameSign (Fin.cons u fun l ↦ mfderiv I₀ 𝓘(ℝ, E) f y (w l))) :
    ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
      (fun w ↦ o.frameSign (Fin.cons (nv j)
        (⇑(L j) ∘ finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) Fact.out)) •
        (if p j + L j w ∈ P then (SignType.sign (fderivWithin ℝ h P (p j + L j w)).det : ℝ) •
          (σ (h (p j + L j w)) : E [⋀^Fin k]→L[ℝ] W).compContinuousLinearMap
            (fderivWithin ℝ h P (p j + L j w)) else 0)
          (⇑(L j) ∘ finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) Fact.out)) w
      ∂(finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) (Fact.out : _ = k)).addHaar =
      Manifold.densityIntegral I₀
        (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ 𝓘(ℝ, E) f σ)) := by
  set b₁ := finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) (Fact.out : finrank ℝ ((Fin 0 → ℝ) × E₀) = k)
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
          extChartAt 𝓘(ℝ, E) (f y) '' (h '' P ∩ (extChartAt 𝓘(ℝ, E) (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ 𝓘(ℝ, E) f y (w l)) := by
    obtain ⟨N₀, hN₀, hN₀o⟩ := hout
    refine ⟨N₀, hN₀, fun y hyK hyN ξ u w hu ↦ ?_⟩
    rcases ξ.eq_or_eq_neg (o₀ y) hcard₀ with rfl | rfl
    · simp [hĩ, hN₀o y hyK hyN u w (by simpa [chartAt_self_eq] using hu)]
    · simp [hĩ, (Module.Ray.ne_neg_self (o₀ y)).symm, Orientation.frameSign_neg,
        hN₀o y hyK hyN u w (by simpa [chartAt_self_eq] using hu)]
  have hℓ : ∀ j, ℓ j ≠ 0 := fun j h0 ↦ by simpa [h0] using hn j
  have hpL : ∀ j w, ℓ j (p j + L j w) = c j := fun j w ↦ by rw [map_add, hp, hℓL, add_zero]
  have hsub := Manifold.regularBoundary_image_inter_subset hP hh hhd hhi hhe hKw hℓ hcl
  have hZimg : Measure.hausdorffMeasure (k : ℝ) (h '' (Z ∩ P)) = 0 :=
    hausdorffMeasure_image_inter_eq_zero_of_contDiffOn hP hh (Nat.cast_nonneg k) hZH
  -- `f` parametrizes the regular boundary of `h '' P`
  have hfrA : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary 𝓘(ℝ, E) 1 (h '' P) := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := hfr y hy
    obtain ⟨l, hl, hzl⟩ := Manifold.exists_eventuallyEq_setOf_le_of_mem_regularBoundary hz
      (hP z (Manifold.regularBoundary_subset 𝓘(ℝ, E) 1 P hz))
    obtain ⟨Lz, hLz⟩ := hhd z (Manifold.regularBoundary_subset 𝓘(ℝ, E) 1 P hz)
    rw [← hzy]
    exact Manifold.image_mem_regularBoundary_of_eventuallyEq_setOf_le hl hzl hh hLz hhi
      (hhe (h z) ⟨mem_image_of_mem h (Manifold.regularBoundary_subset 𝓘(ℝ, E) 1 P hz),
        hzy ▸ hy⟩)
  have hcovA : ∀ x₀ : E, Measure.hausdorffMeasure (k : ℝ) (extChartAt 𝓘(ℝ, E) x₀ ''
      ((Manifold.regularBoundary 𝓘(ℝ, E) 1 (h '' P) ∩ K) \ range f ∩
        (extChartAt 𝓘(ℝ, E) x₀).source)) = 0 := fun x₀ ↦ by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_source,
      inter_univ, image_id]
    refine measure_mono_null (fun x ⟨hx, hxf⟩ ↦ ?_) (measure_union_null hcov hZimg)
    rcases hsub hx with hx' | hx'
    · exact Or.inl ⟨⟨hx', hx.2⟩, hxf⟩
    · exact Or.inr hx'
  -- the canonical parametrization of the regular boundary of `h '' P`: `h` on the flat points
  have : IsManifold 𝓘(ℝ, Fin 0 → ℝ) 1 (Fin N) := IsManifold.of_discreteTopology 1
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (R := ℝ)
    (Fact.out : finrank ℝ E = k + 1)
  obtain ⟨q₀, hq₀⟩ := ne_univ_iff_exists_notMem K |>.1 hK.ne_univ
  set fs : Fin N × E₀ → E := fun q ↦ p q.1 + L q.1 (0, q.2) with hfs
  have hfsL : ∀ q, ℓ q.1 (fs q) = c q.1 := fun q ↦ hpL q.1 _
  set f₂ : Fin N × E₀ → E := fun q ↦
    if P =ᶠ[𝓝 (fs q)] {y | ℓ q.1 y ≤ c q.1} then h (fs q) else q₀ with hf₂def
  have hfsP : ∀ q, P =ᶠ[𝓝 (fs q)] {y | ℓ q.1 y ≤ c q.1} → fs q ∈ P := fun q hq ↦
    (hq.mem_iff.self_of_nhds).2 (hfsL q).le
  have hf₂K : ∀ q, f₂ q ∈ K → P =ᶠ[𝓝 (fs q)] {y | ℓ q.1 y ≤ c q.1} ∧ f₂ q = h (fs q) :=
    fun q hq ↦ by
      by_cases hfl : P =ᶠ[𝓝 (fs q)] {y | ℓ q.1 y ≤ c q.1}
      · exact ⟨hfl, by simp only [hf₂def, ite_eq_left hfl]⟩
      · simp only [hf₂def, ite_eq_right hfl] at hq
        exact absurd hq hq₀
  have hflat : ∀ j, IsOpen {z : E₀ | P =ᶠ[𝓝 (p j + L j (0, z))] {y | ℓ j y ≤ c j}} := fun j ↦
    (isOpen_setOf_eventuallyEq_nhds P _).preimage (by fun_prop)
  have hloc : ∀ q, f₂ q ∈ K → f₂ =ᶠ[𝓝 q] fun q' ↦ h (p q.1 + L q.1 (0, q'.2)) := fun q hq ↦ by
    obtain ⟨j, z⟩ := q
    filter_upwards [prod_mem_nhds ((isOpen_discrete {j}).mem_nhds rfl)
      ((hflat j).mem_nhds (hf₂K _ hq).1)] with q' hq'
    obtain ⟨j', z'⟩ := q'
    obtain ⟨rfl, hz'⟩ := hq'
    exact ite_eq_left hz'
  have hext : ∀ q, f₂ q ∈ K → ∃ H : E → E, ContDiffAt ℝ 1 H (fs q) ∧
      HasFDerivAt H (fderivWithin ℝ h P (fs q)) (fs q) ∧
      f₂ =ᶠ[𝓝 q] fun q' ↦ H (p q.1 + L q.1 (0, q'.2)) := fun q hq ↦ by
    obtain ⟨hfl, -⟩ := hf₂K q hq
    obtain ⟨V, hV, H, hHV, hHeq, hHd⟩ := exists_contDiffOn_eqOn_of_eventuallyEq_halfSpace
      (hℓ q.1) hfl (hfsL q) hh ((hh.differentiableOn one_ne_zero (fs q)
        (hfsP q hfl)).hasFDerivWithinAt)
    refine ⟨H, hHV.contDiffAt hV, hHd, ?_⟩
    filter_upwards [hloc q hq,
      ((by fun_prop : Continuous fun q' : Fin N × E₀ ↦ p q.1 + L q.1 (0, q'.2)).tendsto
        q).eventually hV,
      ((by fun_prop : Continuous fun q' : Fin N × E₀ ↦ p q.1 + L q.1 (0, q'.2)).tendsto
        q).eventually hfl.mem_iff] with q' h1 h2 h3
    rw [h1]
    exact (hHeq ⟨h3.2 (hpL q.1 _).le, h2⟩).symm
  have hf₂d : ∀ q, f₂ q ∈ K →
      ContMDiffAt (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) 𝓘(ℝ, E) 1 f₂ q ∧
      mfderiv (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) 𝓘(ℝ, E) f₂ q =
        (fderivWithin ℝ h P (fs q)).comp (L q.1) := fun q hq ↦ by
    obtain ⟨H, hHc, hHd, heq⟩ := hext q hq
    exact ⟨(ContMDiffAt.comp (g := H) (f := fun q' : Fin N × E₀ ↦ p q.1 + L q.1 (0, q'.2)) q
      hHc.contMDiffAt (contMDiff_discrete_prod_add (p q.1) (L q.1) q)).congr_of_eventuallyEq heq,
      heq.mfderiv_eq.trans (HasMFDerivAt.comp (g := H)
        (f := fun q' : Fin N × E₀ ↦ p q.1 + L q.1 (0, q'.2)) q
        (hasMFDerivAt_iff_hasFDerivAt.2 hHd)
        (hasMFDerivAt_discrete_prod_add (p q.1) (L q.1) q)).mfderiv⟩
  have hfi₂ : InjOn f₂ (f₂ ⁻¹' K) := by
    rintro ⟨j, z⟩ hq ⟨j', z'⟩ hq' heq
    obtain ⟨h1, e1⟩ := hf₂K _ hq
    obtain ⟨h1', e1'⟩ := hf₂K _ hq'
    rw [e1, e1'] at heq
    obtain rfl : j = j' := hd _ _ (ContinuousLinearMap.setOf_le_eq_of_eventuallyEq (hℓ j)
      (hpL j _) (h1.symm.trans (by rw [hhi (hfsP (j, z) h1) (hfsP (j', z') h1') heq]; exact h1')))
    simpa using hLi j (add_left_cancel (hhi (hfsP (j, z) h1) (hfsP (j, z') h1') heq))
  have hfr₂ : ∀ q, f₂ q ∈ K → f₂ q ∈ Manifold.regularBoundary 𝓘(ℝ, E) 1 (h '' P) :=
    fun q hq ↦ by
      obtain ⟨hfl, e⟩ := hf₂K q hq
      obtain ⟨Lz, hLz⟩ := hhd (fs q) (hfsP q hfl)
      rw [e]
      exact Manifold.image_mem_regularBoundary_of_eventuallyEq_setOf_le (hℓ q.1)
        (by rw [hfsL]; exact hfl) hh hLz hhi
        (hhe _ ⟨mem_image_of_mem h (hfsP q hfl), e ▸ hq⟩)
  have hcov₂ : ∀ x₀ : E, Measure.hausdorffMeasure (k : ℝ) (extChartAt 𝓘(ℝ, E) x₀ ''
      ((Manifold.regularBoundary 𝓘(ℝ, E) 1 (h '' P) ∩ K) \ range f₂ ∩
        (extChartAt 𝓘(ℝ, E) x₀).source)) = 0 := fun x₀ ↦ by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_source,
      inter_univ, image_id]
    refine measure_mono_null (fun x ⟨hx, hxr⟩ ↦ ?_) hZimg
    rcases hsub hx with ⟨z, hz, rfl⟩ | hx'
    · by_cases hzZ : z ∈ Z
      · exact ⟨z, ⟨hzZ, Manifold.regularBoundary_subset 𝓘(ℝ, E) 1 P hz⟩, rfl⟩
      exfalso
      obtain ⟨U, hU, hzU, h1 | h2 | ⟨j, hj⟩⟩ :=
        hcl z ⟨hKw ⟨Manifold.regularBoundary_subset 𝓘(ℝ, E) 1 P hz, hx.2⟩, hzZ⟩
      · exact Manifold.notMem_interior_of_mem_regularBoundary hz (h1 hzU)
      · obtain ⟨y, hy⟩ := mem_closure_iff_nhds.1
          (Manifold.mem_closure_interior_of_mem_regularBoundary 𝓘(ℝ, E) hz) U (hU.mem_nhds hzU)
        exact (h2 ▸ hy : y ∈ (∅ : Set E))
      · rcases lt_trichotomy (ℓ j z) (c j) with hlt | heq | hgt
        · exact Manifold.notMem_interior_of_mem_regularBoundary hz (interior_maximal
            (t := U ∩ {y | ℓ j y < c j}) (fun y hy ↦ (hj.symm ▸ ⟨(le_of_lt (α := ℝ) hy.2), hy.1⟩ :
              y ∈ P ∩ U).1) (hU.inter (isOpen_lt (ℓ j).continuous continuous_const)) ⟨hzU, hlt⟩)
        · obtain ⟨w, hw⟩ := LinearMap.exists_apply_eq_of_injective (Fact.out : finrank ℝ E = k + 1)
            (Fact.out : finrank ℝ ((Fin 0 → ℝ) × E₀) = k) (ℓ := (ℓ j : E →ₗ[ℝ] ℝ))
            (fun h ↦ hℓ j (ContinuousLinearMap.coe_injective h)) (L := (L j : _ →ₗ[ℝ] E))
            (hLi j) (hℓL j) (v := z - p j) (by simp [hp, heq])
          rw [ContinuousLinearMap.coe_coe] at hw
          refine hxr ⟨(j, w.2), ?_⟩
          simp only [hf₂def, hfs]
          rw [(Prod.ext (Subsingleton.elim _ _) rfl : ((0 : Fin 0 → ℝ), w.2) = w), hw,
            add_sub_cancel, ite_eq_left (eventuallyEq_of_inter_eq hU hj hzU)]
        · exact (hj ▸ ⟨Manifold.regularBoundary_subset 𝓘(ℝ, E) 1 P hz, hzU⟩ :
            z ∈ {y | ℓ j y ≤ c j} ∩ U).1.not_gt hgt
    · exact hx'
  -- the orientations of the sheets, carried by the sign of `det dh`
  have hξ : ∀ j, ∃ ξ : Orientation ℝ ((Fin 0 → ℝ) × E₀) (Fin k), ∀ w,
      ξ.frameSign w = o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ w)) := fun j ↦
    Orientation.exists_frameSign_eq_frameSign_cons (Fact.out : finrank ℝ E = k + 1) Fact.out o
      (ℓ := (ℓ j : E →ₗ[ℝ] ℝ)) (hn j) (L := (L j : (Fin 0 → ℝ) × E₀ →ₗ[ℝ] E)) (hLi j) (hℓL j)
  choose ξs hξs using hξ
  set o₂ : Fin N × E₀ → Orientation ℝ ((Fin 0 → ℝ) × E₀) (Fin k) := fun q ↦
    if 0 < (fderivWithin ℝ h P (fs q)).det then ξs q.1 else -ξs q.1 with ho₂
  set ĩ₂ : Fin N × E₀ → Orientation ℝ ((Fin 0 → ℝ) × E₀) (Fin k) →
      Orientation ℝ E (Fin (k + 1)) := fun q ξ ↦ if ξ = o₂ q then o else -o with hĩ₂
  have hcard₁ : Fintype.card (Fin k) = finrank ℝ ((Fin 0 → ℝ) × E₀) := by
    simp [(Fact.out : finrank ℝ ((Fin 0 → ℝ) × E₀) = k)]
  have hDL : ∀ q, P =ᶠ[𝓝 (fs q)] {y | ℓ q.1 y ≤ c q.1} → ∃ Lz : E ≃L[ℝ] E,
      (Lz : E →L[ℝ] E) = fderivWithin ℝ h P (fs q) ∧
        HasFDerivWithinAt h (Lz : E →L[ℝ] E) P (fs q) := fun q hfl ↦ by
    obtain ⟨Lz, hLz⟩ := hhd (fs q) (hfsP q hfl)
    exact ⟨Lz, (hLz.fderivWithin (uniqueDiffWithinAt_of_eventuallyEq_halfSpace (hℓ q.1) hfl
      (hfsL q).le)).symm, hLz⟩
  have hsgn : ∀ q, P =ᶠ[𝓝 (fs q)] {y | ℓ q.1 y ≤ c q.1} → ∀ w,
      (o₂ q).frameSign w = (SignType.sign (fderivWithin ℝ h P (fs q)).det : ℝ) *
        o.frameSign (Fin.cons (nv q.1) (⇑(L q.1) ∘ w)) := fun q hfl w ↦ by
    obtain ⟨Lz, hLzD, -⟩ := hDL q hfl
    rw [← hξs q.1 w]
    simp only [ho₂]
    rcases (by rw [← hLzD]; exact Lz.toLinearEquiv.isUnit_det'.ne_zero :
      (fderivWithin ℝ h P (fs q)).det ≠ 0).lt_or_gt with hneg | hpos
    · rw [ite_eq_right (not_lt.2 hneg.le), Orientation.frameSign_neg, sign_neg hneg]
      simp
    · rw [ite_eq_left hpos, sign_pos hpos]
      simp
  have hfs₂ : ∀ q, f₂ q ∈ K → ∀ u (w : Fin k → (Fin 0 → ℝ) × E₀),
      (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), f₂ q + t • v ∉ h '' P) →
      o.frameSign (Fin.cons u (⇑((fderivWithin ℝ h P (fs q)).comp (L q.1)) ∘ w)) =
        (o₂ q).frameSign w := fun q hq u w hu ↦ by
    obtain ⟨hfl, e⟩ := hf₂K q hq
    obtain ⟨Lz, hLzD, hLz⟩ := hDL q hfl
    rw [e] at hu
    rw [(by rw [Fin.comp_cons, ← hLzD]; congr 1; simp : (Fin.cons u
        (⇑((fderivWithin ℝ h P (fs q)).comp (L q.1)) ∘ w) : Fin (k + 1) → E) =
        ⇑(Lz : E →L[ℝ] E) ∘ Fin.cons (Lz.symm u) (⇑(L q.1) ∘ w)),
      o.frameSign_comp, ← ContinuousLinearMap.coe_coe (L q.1),
      Orientation.frameSign_cons_eq_sign_mul (Fact.out : finrank ℝ E = k + 1) Fact.out o
        (ℓ := (ℓ q.1 : E →ₗ[ℝ] ℝ)) (hn q.1) (hLi q.1) (hℓL q.1), ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coe, sign_pos (pos_of_eventually_notMem_image (hℓ q.1) hfl
        (hfsL q) hh hLz hhi (hhe _ ⟨mem_image_of_mem h (hfsP q hfl), e ▸ hq⟩) hu),
      SignType.coe_one, one_mul, hsgn q hfl w, hLzD]
  have hout₂ : ∃ N₁ : Set (Fin N × E₀), (∀ y₀ : Fin N × E₀, Measure.addHaar
      ((extChartAt (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) y₀).target ∩
        (extChartAt (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) y₀).symm ⁻¹' N₁) = 0) ∧
      ∀ y, f₂ y ∈ K → y ∉ N₁ → ∀ ξ (u : E) (w : Fin k → (Fin 0 → ℝ) × E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt 𝓘(ℝ, E) (f₂ y) (f₂ y) + t • v ∉
          extChartAt 𝓘(ℝ, E) (f₂ y) '' (h '' P ∩ (extChartAt 𝓘(ℝ, E) (f₂ y)).source)) →
        ξ.frameSign w = (ĩ₂ y ξ).frameSign (Fin.cons u fun l ↦
          mfderiv (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) 𝓘(ℝ, E) f₂ y (w l)) := by
    refine ⟨∅, fun _ ↦ by simp, fun y hy _ ξ u w hu ↦ ?_⟩
    rw [(hf₂d y hy).2]
    rcases ξ.eq_or_eq_neg (o₂ y) hcard₁ with rfl | rfl
    · simp only [hĩ₂, ite_true]
      exact (hfs₂ y hy u w (by simpa [chartAt_self_eq] using hu)).symm
    · simp only [hĩ₂, (Module.Ray.ne_neg_self (o₂ y)).symm, ite_false, Orientation.frameSign_neg]
      exact congrArg Neg.neg (hfs₂ y hy u w (by simpa [chartAt_self_eq] using hu)).symm
  rw [DifferentialForm.densityIntegral_pullback_eq_of_regularBoundary 𝓘(ℝ, E) hK.isClosed hodd
    hηK hf hfi hL hfrA hcovA hout' (fun q hq ↦ (hf₂d q hq).1) hfi₂
    (HereditarilyLindelofSpace.isLindelof _) hfr₂ hcov₂ hout₂ o₀ o₂]
  refine (Manifold.densityIntegral_discrete_prod_eq_sum _ (fun j w ↦ ?_) hint).symm
  have hw' : ((0 : Fin 0 → ℝ), w.2) = w := Prod.ext (Subsingleton.elim _ _) rfl
  have hĩo : ĩ₂ (j, w.2) (o₂ (j, w.2)) = o := ite_eq_left rfl
  have hρ : DifferentialForm.orientedDensity (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) o₂ (fun y ↦
      DifferentialForm.pullback (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) 𝓘(ℝ, E) f₂
        (fun x ↦ η x (ĩ₂ y (o₂ y))) y) (j, w.2) b₁ =
      (o₂ (j, w.2)).frameSign b₁ • σ (f₂ (j, w.2)) (fun l ↦
        mfderiv (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E₀)) 𝓘(ℝ, E) f₂ (j, w.2) (b₁ l)) := by
    refine (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans ?_
    simp only [DifferentialForm.pullback_apply, hĩo, hη, ite_eq_left rfl]
    rfl
  rw [hρ]
  have hfsw : fs (j, w.2) = p j + L j w := by
    simp only [hfs]
    rw [hw']
  have hf₂w : P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j} → f₂ (j, w.2) = h (p j + L j w) :=
    fun hfl ↦ by
      simp only [hf₂def]
      rw [ite_eq_left (by rw [hfsw]; exact hfl), hfsw]
  have hf₂w' : ¬ P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j} → f₂ (j, w.2) = q₀ := fun hfl ↦ by
    simp only [hf₂def]
    rw [ite_eq_right (by rw [hfsw]; exact hfl)]
  by_cases hfl : P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}
  · rw [indicator_of_mem (s := {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}) hfl,
      ite_eq_left ((hfl.mem_iff.self_of_nhds).2 (hpL j w).le)]
    by_cases hK' : f₂ (j, w.2) ∈ K
    · rw [(hf₂d _ hK').2, hsgn (j, w.2) (by rw [hfsw]; exact hfl) b₁, hf₂w hfl, hfsw,
        ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        smul_smul, mul_comm]
      rfl
    · rw [hσK _ hK', hσK _ (by rw [← hf₂w hfl]; exact hK')]
      simp
  · rw [indicator_of_notMem (s := {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}) hfl,
      hf₂w' hfl, hσK q₀ hq₀]
    simp

attribute [local instance] ChartedSpace.ofDiscreteTopology in
open Classical in
/-- **The Stokes formula for the `C¹` image of a polyhedron** (Bourbaki, *Variétés* 11.3.4): let
`P` be near each of its points a finite union of finite intersections of closed half-spaces, and
let `h` be `C¹` on `P`, injective there with invertible derivative within `P` at each point, with
`invFunOn h P` continuous within `h '' P` at the points of `h '' P ∩ K`, mapping `P` into a closed
convex `R` within which `σ` is `C¹` at the points of `h '' P ∩ K`, with `h '' P ∩ K` compact. Then
the integral of `dσ` over `h '' P` is the integral of `σ` pulled back along any parametrization
`f` of `h '' ∂P` near `K` (`C¹` and injective over `K`, with `f ⁻¹' K` Lindelöf, covering it up to
an `H^k`-null set), oriented outward-first. Since `h^* σ` need not be `C¹`, the proof applies
the polyhedral Stokes formula for approximable forms
(`setIntegral_interior_eq_sum_sheets_of_tendsto`) to the pair `(h^* σ, h^* dσ)`, approximated by
pull-backs along smooth approximations of `h` on convex cells
(`exists_tendsto_pullback_of_convex`). `hhe`, `hPK` and `hL` are forced
(`DifferentialForm.MainHypothesesWitness.not_continuousWithinAt_invFunOn_fold`,
`DifferentialForm.ImageHypothesesWitness.not_isCompact_image_Aint_inter`,
`DifferentialForm.PolyhedronWitness.densityIntegral_extDeriv_image_polyhedron_ne`). -/
lemma DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq
    {P R K : Set E} (hK : IsCompact K) (hP : ∀ x ∈ P, ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ)
      (c : Fin a → Fin b → ℝ), P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j})
    (hR : Convex ℝ R) (hRc : IsClosed R) {h : E → E} (hh : ContDiffOn ℝ 1 h P)
    (hhd : ∀ y ∈ P, ∃ L : E ≃L[ℝ] E, HasFDerivWithinAt h (L : E →L[ℝ] E) P y)
    (hhi : InjOn h P)
    (hhe : ∀ y ∈ h '' P ∩ K, ContinuousWithinAt (Function.invFunOn h P) (h '' P) y)
    (hhR : MapsTo h P R) (hPK : IsCompact (h '' P ∩ K))
    {σ : Π x : E, TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] Trivial E W x} (hσK : ∀ x ∉ K, σ x = 0)
    (hσ : ∀ x ∈ h '' P ∩ K, ContMDiffWithinAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) R x)
    (o : Orientation ℝ E (Fin (k + 1))) {f : M₀ → E}
    (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ 𝓘(ℝ, E) 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hL : IsLindelof (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ h '' Manifold.regularBoundary 𝓘(ℝ, E) 1 P)
    (hcov : Measure.hausdorffMeasure (k : ℝ)
      ((h '' Manifold.regularBoundary 𝓘(ℝ, E) 1 P ∩ K) \ range f) = 0)
    {o₀ : M₀ → Orientation ℝ E₀ (Fin k)}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), f y + t • v ∉ h '' P) →
        (o₀ y).frameSign w = o.frameSign (Fin.cons u fun l ↦ mfderiv I₀ 𝓘(ℝ, E) f y (w l))) :
    Manifold.densityIntegral 𝓘(ℝ, E) (DifferentialForm.orientedDensity 𝓘(ℝ, E) (fun _ ↦ o)
        fun x ↦ if x ∈ h '' P then DifferentialForm.extDeriv 𝓘(ℝ, E) σ x else 0) =
      Manifold.densityIntegral I₀
        (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ 𝓘(ℝ, E) f σ)) := by
  obtain ⟨O, hO, hPO, hσO⟩ :=
    DifferentialForm.exists_isOpen_contDiffOn_of_contMDiffWithinAt hK.isClosed hσK hσ
  set σ' : E → E [⋀^Fin k]→L[ℝ] W := fun x ↦ σ x with hσ'
  have hσ'K : ∀ x ∉ K, σ' x = 0 := hσK
  -- the compact part of `P` the form reads, and a compact neighbourhood keeping `P` polyhedral
  set Kp := P ∩ h ⁻¹' K with hKpdef
  have hKpeq : Kp = invFunOn h P '' (h '' P ∩ K) := by
    ext x
    refine ⟨fun hx ↦ ⟨h x, ⟨mem_image_of_mem h hx.1, hx.2⟩, hhi.leftInvOn_invFunOn hx.1⟩, ?_⟩
    rintro ⟨y, ⟨⟨z, hz, rfl⟩, hzK⟩, rfl⟩
    rw [hhi.leftInvOn_invFunOn hz]
    exact ⟨hz, hzK⟩
  have hKp : IsCompact Kp := hKpeq ▸ hPK.image_of_continuousOn fun y hy ↦ (hhe y hy).mono
    inter_subset_left
  obtain ⟨Kw, hKw, hKpKw, hPKw⟩ :=
    exists_isCompact_subset_interior_eventuallyEq_polyhedron hKp inter_subset_left hP
  have : Fact (finrank ℝ ((Fin 0 → ℝ) × E₀) = k) :=
    ⟨by rw [Module.finrank_prod]; simp [(Fact.out : finrank ℝ E₀ = k)]⟩
  obtain ⟨N, ℓ, c, nv, L, p, Z, hn, hLi, hℓL, hp, hd, hZc, hZH, hZμ, hZ₁, hcl, hPKwc⟩ :=
    exists_sheets_of_eventuallyEq_polyhedron (E₁ := (Fin 0 → ℝ) × E₀) (k := k) hKw hPKw
  rw [DifferentialForm.densityIntegral_ite_image_extDeriv_eq_setIntegral_interior (R := R)
    hK.isClosed hP hh hhd hhi hhR hKp hσK o]
  -- the pulled-back pair, signed by `det dh`, read on `P`
  set D := fderivWithin ℝ h P with hD
  set ε : E → ℝ := fun x ↦ (SignType.sign (D x).det : ℝ) with hε
  set τ : E → E [⋀^Fin k]→L[ℝ] W := fun x ↦
    if x ∈ P then ε x • (σ' (h x)).compContinuousLinearMap (D x) else 0 with hτ
  set ρ : E → E [⋀^Fin (k + 1)]→L[ℝ] W := fun x ↦
    if x ∈ P then ε x • (extDerivWithin σ' R (h x)).compContinuousLinearMap (D x) else 0 with hρ
  have hσRK : ∀ x ∉ K, extDerivWithin σ' R x = 0 := fun x hx ↦ by
    rw [Filter.EventuallyEq.extDerivWithin_eq_nhds (Filter.eventuallyEq_of_mem
      (hK.isClosed.isOpen_compl.mem_nhds hx) fun z hz ↦ hσ'K z hz : σ' =ᶠ[𝓝 x] fun _ ↦ 0)]
    simp only [extDerivWithin, fderivWithin_fun_const, Pi.zero_apply]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E W)
  have hout' : ∀ x ∉ interior Kw, x ∈ P → h x ∉ K := fun x hx hxP hxK ↦ hx (hKpKw ⟨hxP, hxK⟩)
  have hτK : ∀ x ∉ interior Kw, τ x = 0 := fun x hx ↦ by
    by_cases hxP : x ∈ P
    · simp [hτ, hxP, hσ'K _ (hout' x hx hxP)]
    · simp [hτ, hxP]
  have hρK : ∀ x ∉ interior Kw, ρ x = 0 := fun x hx ↦ by
    by_cases hxP : x ∈ P
    · simp [hρ, hxP, hσRK _ (hout' x hx hxP)]
    · simp [hρ, hxP]
  -- continuity of the pair on the points of `P` adherent to its interior
  have hRint : (interior P).Nonempty → (interior R).Nonempty := fun ⟨x, hx⟩ ↦ by
    obtain ⟨L₀, hL₀⟩ := hhd x (interior_subset hx)
    exact ⟨h x, interior_mono hhR.image_subset (mem_interior_image_of_hasFDerivWithinAt hx hh hL₀)⟩
  have hDdet : ∀ x ∈ P, UniqueDiffWithinAt ℝ P x → (D x).det ≠ 0 := fun x hx hu ↦ by
    obtain ⟨Lx, hLx⟩ := hhd x hx
    rw [hD, hLx.fderivWithin hu]
    exact Lx.toLinearEquiv.isUnit_det'.ne_zero
  have huP'' := uniqueDiffOn_inter_closure_interior hP
  have hDc : ContinuousOn D (P ∩ closure (interior P)) :=
    ((hh.mono inter_subset_left).continuousOn_fderivWithin huP'' le_rfl).congr fun x hx ↦
      (fderivWithin_subset inter_subset_left (huP'' x hx)
        ((hh.differentiableOn one_ne_zero) x hx.1)).symm
  have hdetc : ∀ x ∈ P ∩ closure (interior P),
      ContinuousWithinAt (fun x ↦ (D x).det) (P ∩ closure (interior P)) x := fun x hx ↦
    ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt (hDc x hx)
  have hεc : ContinuousOn ε (P ∩ closure (interior P)) := fun x hx ↦
    ContinuousAt.comp_continuousWithinAt (g := fun t : ℝ ↦ (SignType.sign t : ℝ))
      (f := fun x ↦ (D x).det) (continuousAt_sign_cast_of_ne_zero (β := ℝ)
        (hDdet x hx.1 ((huP'' x hx).mono inter_subset_left))) (hdetc x hx)
  have hσh : ContinuousOn (fun x ↦ σ' (h x)) P :=
    hσO.continuousOn.comp hh.continuousOn fun x hx ↦ ⟨hhR hx, hPO (mem_image_of_mem h hx)⟩
  have hΦc : Continuous fun q : (E [⋀^Fin k]→L[ℝ] W) × (E →L[ℝ] E) ↦
      q.1.compContinuousLinearMap q.2 :=
    ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin k)
      (E := E) (F := E) (G := W) (n := 0)).continuous.comp continuous_snd).clm_apply
        continuous_fst
  have hΦc' : Continuous fun q : (E [⋀^Fin (k + 1)]→L[ℝ] W) × (E →L[ℝ] E) ↦
      q.1.compContinuousLinearMap q.2 :=
    ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin (k + 1))
      (E := E) (F := E) (G := W) (n := 0)).continuous.comp continuous_snd).clm_apply
        continuous_fst
  have hτc : ContinuousOn τ (P ∩ closure (interior P)) :=
    (hεc.smul (hΦc.comp_continuousOn ((hσh.mono inter_subset_left).prodMk hDc))).congr
      fun x hx ↦ by simp only [hτ, ite_eq_left hx.1]; rfl
  have hdσ : (interior P).Nonempty → ContinuousOn (extDerivWithin σ' R) (R ∩ O) := fun hPi ↦
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E W).continuous.comp_continuousOn
      ((hσO.continuousOn_fderivWithin ((uniqueDiffOn_convex hR (hRint hPi)).inter hO)
        le_rfl).congr fun z hz ↦ (fderivWithin_inter (hO.mem_nhds hz.2)).symm)
  have hρc : ContinuousOn ρ (P ∩ closure (interior P)) := by
    by_cases hPi : (interior P).Nonempty
    · exact (hεc.smul (hΦc'.comp_continuousOn ((((hdσ hPi).comp hh.continuousOn fun x hx ↦
        ⟨hhR hx, hPO (mem_image_of_mem h hx)⟩).mono inter_subset_left).prodMk hDc))).congr
          fun x hx ↦ by simp only [hρ, ite_eq_left hx.1]; rfl
    · rw [not_nonempty_iff_eq_empty.1 hPi, closure_empty, inter_empty]
      exact continuousOn_empty _
  -- the approximants on the convex pieces
  have hεconv : ∀ U, IsOpen U → Convex ℝ (P ∩ U) → (interior (P ∩ U)).Nonempty →
      ∀ x ∈ P ∩ U, ∀ y ∈ P ∩ U, ε x = ε y := fun U hU hconv hint x hx y hy ↦ by
    simp only [hε]
    rw [hconv.isPreconnected.sign_eq_of_continuousOn (f := fun z ↦ (D z).det)
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        (((hh.mono inter_subset_left).continuousOn_fderivWithin (uniqueDiffOn_convex hconv hint)
          le_rfl).congr fun x hx ↦ (fderivWithin_inter (hU.mem_nhds hx.2)).symm))
      (fun z hz ↦ hDdet z hz.1 ((uniqueDiffOn_convex hconv hint z hz).mono inter_subset_left))
      hx hy]
  have happ : ∀ y ∈ (P ∩ Kw) \ Z, ∀ U, IsOpen U → y ∈ U → Convex ℝ (P ∩ U) →
      (interior (P ∩ U)).Nonempty → ∃ V, IsOpen V ∧ y ∈ V ∧
        ∃ θ : ℕ → E → E [⋀^Fin k]→L[ℝ] W, (∀ m, ContDiffOn ℝ 1 (θ m) (P ∩ V)) ∧
          (∀ x ∈ P ∩ V, Tendsto (fun m ↦ θ m x) atTop (𝓝 (τ x))) ∧
          (∀ x ∈ interior P ∩ V, Tendsto (fun m ↦ _root_.extDeriv (θ m) x) atTop (𝓝 (ρ x))) ∧
          ∃ C, ∀ m, ∀ x ∈ P ∩ V, ‖θ m x‖ ≤ C ∧
            (x ∈ interior P → ‖_root_.extDeriv (θ m) x‖ ≤ C) := by
    intro y hy U hU hyU hconv hint
    obtain ⟨a, b, ℓ', c', hPy⟩ := hP y hy.1.1
    obtain ⟨V, hV, hyV, hVU, θ, h1, h2, h3, C, h4⟩ := exists_tendsto_pullback_of_convex hU hyU
      ⟨_, isClosed_iUnion_of_finite fun i ↦ isClosed_iInter fun j ↦
        isClosed_le (ℓ' i j).continuous continuous_const, hPy⟩
      hconv hint hh hR hRc (hRint (hint.mono (interior_mono inter_subset_left))) hhR hO
      (fun x hx ↦ hPO (mem_image_of_mem h hx)) hσO (ε y)
    refine ⟨V, hV, hyV, θ, h1, fun x hx ↦ ?_, fun x hx ↦ ?_, C, h4⟩
    · simp only [hτ, ite_eq_left hx.1, hεconv U hU hconv hint x ⟨hx.1, hVU hx.2⟩ y ⟨hy.1.1, hyU⟩]
      exact h2 x hx
    · simp only [hρ, ite_eq_left (interior_subset hx.1), hεconv U hU hconv hint x
        ⟨interior_subset hx.1, hVU hx.2⟩ y ⟨hy.1.1, hyU⟩]
      exact h3 x hx
  -- the boundary integrands are integrable
  have htsτ : tsupport τ ⊆ Kw := closure_minimal (fun x hx ↦ not_not.1 fun h' ↦
    hx (hτK x fun hi ↦ h' (interior_subset hi))) hKw.isClosed
  have hcτ : IsCompact ((P ∩ closure (interior P)) ∩ tsupport τ) := by
    refine hKw.of_isClosed_subset ?_ (inter_subset_right.trans htsτ)
    rw [(Set.ext fun x ↦ ⟨fun hx ↦ ⟨⟨⟨hx.1.1, htsτ hx.2⟩, hx.1.2⟩, hx.2⟩,
      fun hx ↦ ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2⟩⟩ : (P ∩ closure (interior P)) ∩ tsupport τ =
        P ∩ Kw ∩ closure (interior P) ∩ tsupport τ)]
    exact (hPKwc.inter isClosed_closure).inter (isClosed_tsupport τ)
  obtain ⟨Cτ, hCτ⟩ := hτc.exists_bound_of_isCompact_inter_tsupport hcτ
  have hpL : ∀ j w, ℓ j (p j + L j w) = c j := fun j w ↦ by rw [map_add, hp, hℓL, add_zero]
  have hflatQ : ∀ j w, P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j} →
      p j + L j w ∈ P ∩ closure (interior P) := fun j w hw ↦ by
    obtain ⟨h1, -, h3⟩ := mem_and_notMem_interior_of_eventuallyEq_setOf_le
      (fun h0 ↦ by simpa [h0] using hn j) (hpL j w) hw
    exact ⟨h1, mem_closure_iff_nhds.2 fun U hU ↦ (h3 U hU)⟩
  have hint := fun j ↦ integrable_indicator_setOf_eventuallyEq_of_continuousOn
    (finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) (Fact.out : _ = k)).addHaar (F := τ)
    (Q := P ∩ closure (interior P)) hτc hKw (fun x hx ↦ hτK x fun hi ↦ hx (interior_subset hi))
    (C := Cτ) hCτ (hLi j) (hflatQ j)
    (⇑(L j) ∘ finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) (Fact.out : _ = k))
    (o.frameSign (Fin.cons (nv j)
      (⇑(L j) ∘ finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × E₀) (Fact.out : _ = k))))
  have hweak := setIntegral_interior_eq_sum_sheets_of_tendsto o hKw hPKwc hτK hρK hτc hρc hn hLi
    hℓL hp hd hZc hZH hZμ hZ₁ hcl happ
  rw [setIntegral_congr_fun isOpen_interior.measurableSet
    (g := fun x ↦ o.frameSign (finBasisOfFinrankEq ℝ E Fact.out) •
      ρ x (finBasisOfFinrankEq ℝ E Fact.out))
    (fun x hx ↦ by simp only [hρ, ite_eq_left (interior_subset hx)]; rfl), hweak]
  exact DifferentialForm.sum_sheets_image_eq_densityIntegral_pullback hK hP hh hhd hhi hhe
    (fun x hx ↦ interior_subset (hKpKw hx)) hn hLi hℓL hp hd hZH hcl hσK o hint hf hfi hL hfr
    hcov hout

open Classical in
/-- **The Stokes formula for the `C¹` image of a polyhedron, `h` an embedding of `P`**:
`DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq` with `invFunOn h P` continuous on
all of `h '' P`. -/
lemma DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq_of_continuousOn
    {P R K : Set E} (hK : IsCompact K) (hP : ∀ x ∈ P, ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ)
      (c : Fin a → Fin b → ℝ), P =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j})
    (hR : Convex ℝ R) (hRc : IsClosed R) {h : E → E} (hh : ContDiffOn ℝ 1 h P)
    (hhd : ∀ y ∈ P, ∃ L : E ≃L[ℝ] E, HasFDerivWithinAt h (L : E →L[ℝ] E) P y)
    (hhi : InjOn h P) (hhe : ContinuousOn (Function.invFunOn h P) (h '' P)) (hhR : MapsTo h P R)
    (hPK : IsCompact (h '' P ∩ K))
    {σ : Π x : E, TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] Trivial E W x} (hσK : ∀ x ∉ K, σ x = 0)
    (hσ : ∀ x ∈ h '' P ∩ K, ContMDiffWithinAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) R x)
    (o : Orientation ℝ E (Fin (k + 1))) {f : M₀ → E}
    (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ 𝓘(ℝ, E) 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hL : IsLindelof (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ h '' Manifold.regularBoundary 𝓘(ℝ, E) 1 P)
    (hcov : Measure.hausdorffMeasure (k : ℝ)
      ((h '' Manifold.regularBoundary 𝓘(ℝ, E) 1 P ∩ K) \ range f) = 0)
    {o₀ : M₀ → Orientation ℝ E₀ (Fin k)}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), f y + t • v ∉ h '' P) →
        (o₀ y).frameSign w = o.frameSign (Fin.cons u fun l ↦ mfderiv I₀ 𝓘(ℝ, E) f y (w l))) :
    Manifold.densityIntegral 𝓘(ℝ, E) (DifferentialForm.orientedDensity 𝓘(ℝ, E) (fun _ ↦ o)
        fun x ↦ if x ∈ h '' P then DifferentialForm.extDeriv 𝓘(ℝ, E) σ x else 0) =
      Manifold.densityIntegral I₀
        (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ 𝓘(ℝ, E) f σ)) :=
  DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq hK hP hR hRc hh hhd hhi
    (fun y hy ↦ hhe y hy.1) hhR hPK hσK hσ o hf hfi hL hfr hcov hout

end ImagePolyhedronStokes

section BoundaryIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]


/-- The boundary density through a straightening, read in the chart at `x`, pointwise: at a
parameter `q` where the orientation of `f` is outward-first, `φ` carries `A` near `f q` into
`{ℓ ≤ ℓ (φ (f q))}` with derivative `D₀` read from the chart at `x`, and a frame `b` reads in
that chart as `F` with `D₀ ∘ F = L ∘ a` (`L` into `ker ℓ`, unit normal `n`), the boundary density
on `b` is `± ξ.frameSign a` times the straightened form on `L ∘ a`. -/
lemma DifferentialForm.orientedDensity_pullback_eq_smul_of_tangentCoordChange
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {A : Set M} {f : M₀ → M}
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (o₀ : M₀ → Orientation ℝ E₀ (Fin k)) {q : M₀}
    (hy : ∀ ξ (u : E) (w : Fin k → E₀),
      (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f q) (f q) + t • v ∉
        extChartAt I (f q) '' (A ∩ (extChartAt I (f q)).source)) →
      ξ.frameSign w = (ĩ q ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f q (w l)))
    {x : M} (hqx : f q ∈ (extChartAt I x).source) {φ : M → E}
    (hφ : MDifferentiableAt I 𝓘(ℝ, E) φ (f q)) {D₀ : E ≃L[ℝ] E}
    (hD₀ : ∀ w, mfderiv I 𝓘(ℝ, E) φ (f q) (tangentCoordChange I x (f q) (f q) w) = D₀ w)
    {ℓ : E →L[ℝ] ℝ} (hle : ∀ᶠ y in 𝓝[A] f q, ℓ (φ y) ≤ ℓ (φ (f q))) {n : E} (hn : ℓ n = 1)
    {L : E₀ →L[ℝ] E} {a b : Fin k → E₀} {F : Fin k → E}
    (hF : ∀ i, tangentCoordChange I (f q) x (f q) (mfderiv I₀ I f q (b i)) = F i)
    (hFa : ∀ i, D₀ (F i) = L (a i)) (ζ₀ : Orientation ℝ E (Fin (k + 1)))
    {ξ : Orientation ℝ E₀ (Fin k)} (hξ : ∀ w, ξ.frameSign w = ζ₀.frameSign (Fin.cons n (⇑L ∘ w))) :
    DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) q b =
      ((SignType.sign (D₀ : E →L[ℝ] E).det : ℝ) * ξ.frameSign a) •
        η (f q) (if 0 < (tangentCoordChange I x (f q) (f q)).det then ζ₀ else -ζ₀)
          (fun i ↦ tangentCoordChange I x (f q) (f q) (D₀.symm (L (a i)))) := by
  have hq : f q ∈ (extChartAt I x).source ∩ (extChartAt I (f q)).source :=
    ⟨hqx, mem_extChartAt_source (f q)⟩
  have hu := Manifold.outward_of_eventually_le I hφ hle
    (u := tangentCoordChange I x (f q) (f q) (D₀.symm n))
    (by rw [hD₀, ContinuousLinearEquiv.apply_symm_apply, hn]; exact one_pos)
  have hDf : (fun l ↦ mfderiv I₀ I f q (b l)) =
      fun l ↦ tangentCoordChange I x (f q) (f q) (D₀.symm (L (a l))) := funext fun l ↦
    ((tangentCoordChange_comp ⟨⟨hq.2, hq.1⟩, hq.2⟩).trans (tangentCoordChange_self hq.2)).symm.trans
      (congrArg (tangentCoordChange I x (f q) (f q)) ((hF l).trans (by
        rw [← hFa, ContinuousLinearEquiv.symm_apply_apply])))
  have hcons : (Fin.cons (tangentCoordChange I x (f q) (f q) (D₀.symm n))
      fun l ↦ mfderiv I₀ I f q (b l) : Fin (k + 1) → E) =
      ⇑(tangentCoordChange I x (f q) (f q)) ∘ ⇑(D₀.symm : E →L[ℝ] E) ∘
        Fin.cons n (⇑L ∘ a) := by
    rw [hDf, Fin.comp_cons, Fin.comp_cons]
    rfl
  rw [DifferentialForm.orientedDensity_pullback_eq_frameSign_cons I hodd o₀
    (fun ξ w ↦ hy ξ _ w hu)
    (if 0 < (tangentCoordChange I x (f q) (f q)).det then ζ₀ else -ζ₀) b, hcons,
    Orientation.frameSign_ite_comp ζ₀ (Manifold.det_tangentCoordChange_ne_zero I hq),
    Orientation.frameSign_comp, ContinuousLinearEquiv.det_coe_symm, sign_inv, ← hξ, hDf]

/-- The boundary density read in a chart of the parameter space, pointwise: at `z` in the
chart at `c`, where `f` reads in the chart at `x` with derivative `F'` and `L ∘ Ψ' = D₀ ∘ F'`
(`D₀` the chart derivative of the straightening, `L` into `ker ℓ`), the chart density is
`|det Ψ'|` times `± ξ.frameSign e` times the straightened form on `L ∘ e`. -/
lemma DifferentialForm.chartDensity_orientedDensity_pullback_eq [IsManifold I₀ 1 M₀]
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {A : Set M} {f : M₀ → M}
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (o₀ : M₀ → Orientation ℝ E₀ (Fin k)) {c q : M₀} {z : E₀} (hz : z ∈ (extChartAt I₀ c).target)
    (hq : (extChartAt I₀ c).symm z = q)
    (hy : ∀ ξ (u : E) (w : Fin k → E₀),
      (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f q) (f q) + t • v ∉
        extChartAt I (f q) '' (A ∩ (extChartAt I (f q)).source)) →
      ξ.frameSign w = (ĩ q ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f q (w l)))
    (hf : MDifferentiableAt I₀ I f q) {x : M} (hqx : f q ∈ (extChartAt I x).source)
    {φ : M → E} (hφ : MDifferentiableAt I 𝓘(ℝ, E) φ (f q))
    (hD : (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x (f q))).IsInvertible)
    {ℓ : E →L[ℝ] ℝ} (hle : ∀ᶠ y in 𝓝[A] f q, ℓ (φ y) ≤ ℓ (φ (f q))) {n : E} (hn : ℓ n = 1)
    {L : E₀ →L[ℝ] E} {Ψ' : E₀ →L[ℝ] E₀}
    (hΨ' : ∀ w, L (Ψ' w) = fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x (f q)) (fderivWithin ℝ (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm)
        (range I₀) z w))
    (ζ₀ : Orientation ℝ E (Fin (k + 1))) {ξ : Orientation ℝ E₀ (Fin k)}
    (hξ : ∀ w, ξ.frameSign w = ζ₀.frameSign (Fin.cons n (⇑L ∘ w))) :
    Manifold.chartDensity I₀ (DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y)) c z =
      |Ψ'.det| • (((SignType.sign (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
        (extChartAt I x (f q))).det : ℝ) *
          ξ.frameSign (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k))) •
        η (f q) (if 0 < (tangentCoordChange I x (f q) (f q)).det then ζ₀ else -ζ₀)
          (fun i ↦ tangentCoordChange I x (f q) (f q)
            ((fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x (f q))).inverse
              (L (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k) i))))) := by
  subst hq
  obtain ⟨D₀, hD₀⟩ := hD
  have hzq : extChartAt I₀ c ((extChartAt I₀ c).symm z) = z := (extChartAt I₀ c).right_inv hz
  have hF : ∀ w, tangentCoordChange I (f ((extChartAt I₀ c).symm z)) x
      (f ((extChartAt I₀ c).symm z)) (mfderiv I₀ I f ((extChartAt I₀ c).symm z)
        (tangentCoordChange I₀ c ((extChartAt I₀ c).symm z) ((extChartAt I₀ c).symm z) w)) =
      fderivWithin ℝ (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) (range I₀) z w := fun w ↦
    (Manifold.tangentCoordChange_mfderiv_apply I₀ I ((extChartAt I₀ c).map_target hz) hf hqx
      w).trans (by rw [hzq])
  have h1 := Orientation.frameSign_comp_smul ξ ((η (f ((extChartAt I₀ c).symm z))
    (if 0 < (tangentCoordChange I x (f ((extChartAt I₀ c).symm z))
      (f ((extChartAt I₀ c).symm z))).det then ζ₀ else -ζ₀)).compContinuousLinearMap
        (((tangentCoordChange I x (f ((extChartAt I₀ c).symm z))
          (f ((extChartAt I₀ c).symm z))).comp (D₀.symm : E →L[ℝ] E)).comp L) :
            E₀ [⋀^Fin k]→L[ℝ] W) (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)) Ψ'
  have hinv : (D₀.symm : E →L[ℝ] E) = (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x (f ((extChartAt I₀ c).symm z)))).inverse := by
    rw [← hD₀, ContinuousLinearMap.inverse_equiv]
  exact (DifferentialForm.orientedDensity_pullback_eq_smul_of_tangentCoordChange I hodd o₀ hy
    hqx hφ (fun w ↦ (Manifold.mfderiv_tangentCoordChange_eq_fderivWithin I hqx hφ w).trans
      (DFunLike.congr_fun hD₀ w).symm) hle hn (a := ⇑Ψ' ∘ ⇑(finBasisOfFinrankEq ℝ E₀ Fact.out))
      (fun i ↦ hF _) (fun i ↦ ((hΨ' _).trans (DFunLike.congr_fun hD₀ _).symm).symm) ζ₀ hξ).trans
    ((mul_smul _ _ _).trans ((congrArg (_ • ·) h1).trans ((smul_comm _ _ _).trans
      ((congrArg (_ • ·) (mul_smul _ _ _).symm).trans (congrArg₂ (fun (r : ℝ) (X : E →L[ℝ] E) ↦
        |Ψ'.det| • ((((SignType.sign r : ℝ)) *
          ξ.frameSign (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k))) •
          (η (f ((extChartAt I₀ c).symm z)) (if 0 < (tangentCoordChange I x
            (f ((extChartAt I₀ c).symm z)) (f ((extChartAt I₀ c).symm z))).det then ζ₀ else -ζ₀)
            (fun i ↦ tangentCoordChange I x (f ((extChartAt I₀ c).symm z))
              (f ((extChartAt I₀ c).symm z))
                (X (L (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k) i)))) : W)))
        (congrArg ContinuousLinearMap.det hD₀) hinv)))))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₀] in
/-- The sheet map in charts: where `f` is `C¹` into the domain `C` of a straightening `φ` and
`φ ∘ f` lies in the hyperplane `{ℓ = c'}`, the map `Linv (φ ∘ f - p)` read in the chart at `c` has
derivative `Linv ∘ dφ ∘ df` within the model range, and `dφ ∘ df` lands in `ker ℓ`. -/
lemma Manifold.hasFDerivWithinAt_comp_extChartAt_symm_of_hyperplane [IsManifold I₀ 1 M₀]
    {f : M₀ → M} {c : M₀} {V : Set M₀} (hVo : IsOpen V) (hf : ∀ q ∈ V, ContMDiffAt I₀ I 1 f q)
    {x : M} {C : Set M} (hCs : C ⊆ (extChartAt I x).source) (hfC : ∀ q ∈ V, f q ∈ C)
    {φ : M → E} (hφ : ∀ y ∈ C, ContMDiffAt I 𝓘(ℝ, E) 1 φ y) {ℓ : E →L[ℝ] ℝ} {c' : ℝ}
    (hhyp : ∀ q ∈ V, ℓ (φ (f q)) = c') (Linv : E →L[ℝ] E₀) (p : E) {z : E₀}
    (hz : z ∈ (extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' V) :
    HasFDerivWithinAt (fun z' ↦ Linv (φ (f ((extChartAt I₀ c).symm z')) - p))
      (Linv.comp ((fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
        (extChartAt I x (f ((extChartAt I₀ c).symm z)))).comp
          (fderivWithin ℝ (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) (range I₀) z)))
      (range I₀) z ∧
    ∀ w, ℓ (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x (f ((extChartAt I₀ c).symm z)))
        (fderivWithin ℝ (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) (range I₀) z w)) = 0 := by
  have hzr : z ∈ range I₀ := extChartAt_target_subset_range c hz.1
  have hFd : HasFDerivWithinAt (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm)
      (fderivWithin ℝ (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) (range I₀) z) (range I₀) z :=
    (Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm I₀ I hz.1
      ((hf _ hz.2).mdifferentiableAt one_ne_zero) (hCs (hfC _ hz.2))).differentiableWithinAt
        |>.hasFDerivWithinAt
  have hΦd : HasFDerivWithinAt (φ ∘ (extChartAt I x).symm) (fderivWithin ℝ
      (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x (f ((extChartAt I₀ c).symm z))))
        (range I) (extChartAt I x (f ((extChartAt I₀ c).symm z))) :=
    (Manifold.differentiableWithinAt_comp_extChartAt_symm I (hCs (hfC _ hz.2))
      ((hφ _ (hfC _ hz.2)).mdifferentiableAt one_ne_zero)).hasFDerivWithinAt
  have hmaps : MapsTo (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) (range I₀) (range I) :=
    fun z _ ↦ by rw [comp_apply, extChartAt_coe]; exact mem_range_self _
  have hev : ∀ᶠ z' in 𝓝[range I₀] z,
      (φ ∘ (extChartAt I x).symm) ((extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) z') =
        φ (f ((extChartAt I₀ c).symm z')) ∧ ℓ (φ (f ((extChartAt I₀ c).symm z'))) = c' :=
    Filter.mem_of_superset (Manifold.extChartAt_target_inter_preimage_mem_nhdsWithin I₀ hVo
      hz.1 hz.2) fun z' hz' ↦ ⟨by rw [comp_apply, comp_apply, comp_apply,
        (extChartAt I x).left_inv (hCs (hfC _ hz'.2))], hhyp _ hz'.2⟩
  have hℓd : HasFDerivWithinAt (fun z' ↦ ℓ ((φ ∘ (extChartAt I x).symm)
      ((extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) z')))
      (ℓ.comp ((fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
        (extChartAt I x (f ((extChartAt I₀ c).symm z)))).comp
          (fderivWithin ℝ (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) (range I₀) z)))
      (range I₀) z :=
    ℓ.hasFDerivAt.comp_hasFDerivWithinAt z (hΦd.comp z hFd hmaps)
  refine ⟨(Linv.hasFDerivAt.comp_hasFDerivWithinAt z ((hΦd.comp z hFd hmaps).sub_const
    p)).congr_of_eventuallyEq (hev.mono fun z' hz' ↦
      congrArg (fun v ↦ Linv (v - p)) hz'.1.symm)
    (congrArg (fun v ↦ Linv (v - p)) (hev.self_of_nhdsWithin hzr).1.symm), fun w ↦
      DFunLike.congr_fun ((I₀.uniqueDiffOn _ hzr).eq hℓd
        ((hasFDerivWithinAt_const c' z (range I₀)).congr_of_eventuallyEq
          (hev.mono fun z' hz' ↦ (congrArg ℓ hz'.1).trans hz'.2)
          ((congrArg ℓ (hev.self_of_nhdsWithin hzr).1).trans (hev.self_of_nhdsWithin hzr).2))) w⟩

/-- The sheet map is a local isomorphism at an immersed point: at `q ∈ V` with `mfderiv f q`
injective, the map `Linv (φ ∘ f - p)` into the model of the hyperplane has invertible
derivative. -/
lemma Manifold.isInvertible_mfderiv_of_hyperplane [IsManifold I₀ 1 M₀]
    {f : M₀ → M} {c : M₀} {V : Set M₀} (hVo : IsOpen V) (hVs : V ⊆ (extChartAt I₀ c).source)
    (hf : ∀ q ∈ V, ContMDiffAt I₀ I 1 f q)
    {x : M} {C : Set M} (hCs : C ⊆ (extChartAt I x).source) (hfC : ∀ q ∈ V, f q ∈ C)
    {φ : M → E} (hφ : ∀ y ∈ C, ContMDiffAt I 𝓘(ℝ, E) 1 φ y)
    (hD : ∀ y ∈ C, (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x y)).IsInvertible) (hk : finrank ℝ E = finrank ℝ E₀ + 1) {ℓ : E →L[ℝ] ℝ}
    {c' : ℝ} (hhyp : ∀ q ∈ V, ℓ (φ (f q)) = c') (hℓ : ℓ ≠ 0) {L : E₀ →L[ℝ] E} (hL : Injective L)
    (hℓL : ∀ w, ℓ (L w) = 0) {Linv : E →L[ℝ] E₀} (hLinv : ∀ w, Linv (L w) = w) (p : E)
    {q : M₀} (hq : q ∈ V) (hinj : Injective (mfderiv I₀ I f q)) :
    (mfderiv I₀ 𝓘(ℝ, E₀) (fun q ↦ Linv (φ (f q) - p)) q).IsInvertible := by
  have hqc : q ∈ (extChartAt I₀ c).source := hVs hq
  have hz : extChartAt I₀ c q ∈ (extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' V :=
    ⟨(extChartAt I₀ c).map_source hqc,
      by rw [mem_preimage, (extChartAt I₀ c).left_inv hqc]; exact hq⟩
  obtain ⟨hd, ht⟩ := Manifold.hasFDerivWithinAt_comp_extChartAt_symm_of_hyperplane I hVo hf hCs
    hfC hφ hhyp Linv p hz
  rw [(extChartAt I₀ c).left_inv hqc] at hd ht
  obtain ⟨eD, heD⟩ := hD _ (hfC q hq)
  have hfq : f q ∈ (extChartAt I x).source ∩ (extChartAt I (f q)).source :=
    ⟨hCs (hfC q hq), mem_extChartAt_source (f q)⟩
  have hqq : q ∈ (extChartAt I₀ c).source ∩ (extChartAt I₀ q).source :=
    ⟨hqc, mem_extChartAt_source q⟩
  have hDF : ∀ w, tangentCoordChange I (f q) x (f q) (mfderiv I₀ I f q
      (tangentCoordChange I₀ c q q w)) = fderivWithin ℝ (extChartAt I x ∘ f ∘
        (extChartAt I₀ c).symm) (range I₀) (extChartAt I₀ c q) w :=
    Manifold.tangentCoordChange_mfderiv_apply I₀ I hqc ((hf q hq).mdifferentiableAt one_ne_zero)
      (hCs (hfC q hq))
  have hinjΨ : Injective (Linv.comp ((fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x (f q))).comp (fderivWithin ℝ (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm)
        (range I₀) (extChartAt I₀ c q)))) :=
    (injective_iff_map_eq_zero _).2 fun w hw ↦
      ((tangentCoordChange_comp ⟨⟨hqq.1, hqq.2⟩, hqq.1⟩).trans
        (tangentCoordChange_self hqq.1)).symm.trans
      ((congrArg (tangentCoordChange I₀ q c q) (hinj
        ((((tangentCoordChange_comp ⟨⟨hfq.2, hfq.1⟩, hfq.2⟩).trans
          (tangentCoordChange_self hfq.2)).symm.trans
          ((congrArg (tangentCoordChange I x (f q) (f q)) ((hDF w).trans (eD.injective
            ((DFunLike.congr_fun heD _).trans
              (((ContinuousLinearMap.apply_leftInverse_eq hk hℓ hL hℓL hLinv (ht w)).symm.trans
                ((congrArg L hw).trans (map_zero L))).trans (map_zero eD).symm))))).trans
          (map_zero _))).trans (map_zero _).symm))).trans (map_zero _))
  obtain ⟨e, he⟩ := ContinuousLinearMap.isInvertible_of_injective hinjΨ
  refine Manifold.isInvertible_mfderiv_of_apply_eq I₀ 𝓘(ℝ, E₀) hqc
    (mem_extChartAt_source (I := 𝓘(ℝ, E₀)) (Linv (φ (f q) - p))) (e := e) fun w ↦
      (Manifold.tangentCoordChange_mfderiv_apply I₀ 𝓘(ℝ, E₀) hqc
        (((Linv.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt.comp q
          ((hφ _ (hfC q hq)).comp q (hf q hq))).mdifferentiableAt one_ne_zero)
        (mem_extChartAt_source (I := 𝓘(ℝ, E₀)) (Linv (φ (f q) - p))) w).trans ?_
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]
  exact (DFunLike.congr_fun (hd.fderivWithin (I₀.uniqueDiffOn _
    (extChartAt_target_subset_range c hz.1))) w).trans (DFunLike.congr_fun he w).symm

/-- A piece of the boundary parametrization on one sheet is integrable: on a measurable `S`
inside an open `V` of the chart domain at `c` on which `f` is `C¹` and injective and lands in a
domain `C` where the straightening `φ` is injective with invertible chart derivative and carries
`f` into the hyperplane `{ℓ = c'}` with `A` on the side `{ℓ ≤ c'}`, the chart density is
integrable, with integral of its norm at most `Cb` times the measure of the image of `S` in the
hyperplane (`Cb` a bound for the straightened form). -/
lemma DifferentialForm.integrableOn_chartDensity_of_hyperplane [IsManifold I₀ 1 M₀]
    [MeasurableSpace E₀] [BorelSpace E₀]
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {A : Set M} {f : M₀ → M}
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (o₀ : M₀ → Orientation ℝ E₀ (Fin k)) {c : M₀} {V : Set M₀} (hVo : IsOpen V)
    (hVs : V ⊆ (extChartAt I₀ c).source) (hf : ∀ q ∈ V, ContMDiffAt I₀ I 1 f q)
    (hfi : InjOn f V) {N : Set M₀}
    (hN : Measure.addHaar ((extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' N) = 0)
    (hout : ∀ q ∈ V, q ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
      (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f q) (f q) + t • v ∉
        extChartAt I (f q) '' (A ∩ (extChartAt I (f q)).source)) →
      ξ.frameSign w = (ĩ q ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f q (w l)))
    (hη : ∀ q ∈ V, ∃ o' : Orientation ℝ E (Fin (k + 1)), ContMDiffAt I
      (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) y
        (η y (if 0 < (tangentCoordChange I (f q) y y).det then o' else -o'))) (f q))
    {x : M} {C : Set M} (hCs : C ⊆ (extChartAt I x).source) (hfC : ∀ q ∈ V, f q ∈ C)
    {φ : M → E} (hφi : InjOn φ C) (hφ : ∀ y ∈ C, ContMDiffAt I 𝓘(ℝ, E) 1 φ y)
    (hD : ∀ y ∈ C, (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x y)).IsInvertible)
    (hDc : ∀ y ∈ C, ContinuousWithinAt (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I))
      (range I) (extChartAt I x y))
    {ℓ : E →L[ℝ] ℝ} {c' : ℝ} (hhyp : ∀ q ∈ V, ℓ (φ (f q)) = c')
    (hle : ∀ q ∈ V, ∀ᶠ y in 𝓝[A] f q, ℓ (φ y) ≤ ℓ (φ (f q))) {n : E} (hn : ℓ n = 1)
    {L : E₀ →L[ℝ] E} (hL : Injective L) (hℓL : ∀ w, ℓ (L w) = 0) {Linv : E →L[ℝ] E₀}
    (hLinv : ∀ w, Linv (L w) = w) {p : E} (hp : ℓ p = c') (ζ₀ : Orientation ℝ E (Fin (k + 1)))
    {ξ : Orientation ℝ E₀ (Fin k)} (hξ : ∀ w, ξ.frameSign w = ζ₀.frameSign (Fin.cons n (⇑L ∘ w)))
    {Cb : ℝ} (hHb : ∀ q ∈ V, ‖((SignType.sign (fderivWithin ℝ (φ ∘ (extChartAt I x).symm)
      (range I) (extChartAt I x (f q))).det : ℝ) *
        ξ.frameSign (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k))) •
      (η (f q) (if 0 < (tangentCoordChange I x (f q) (f q)).det then ζ₀ else -ζ₀)
        (fun i ↦ tangentCoordChange I x (f q) (f q) ((fderivWithin ℝ (φ ∘ (extChartAt I x).symm)
          (range I) (extChartAt I x (f q))).inverse
            (L (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k) i)))) : W)‖ ≤ Cb)
    {S : Set M₀} (hSV : S ⊆ V)
    (hSm : MeasurableSet ((extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' S))
    (hfin : (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar
      ((fun q ↦ Linv (φ (f q) - p)) '' S) ≠ ⊤) :
    IntegrableOn (Manifold.chartDensity I₀ (DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y)) c)
      ((extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' S)
      (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar ∧
    ∫ z in (extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' S,
      ‖Manifold.chartDensity I₀ (DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y)) c z‖
        ∂(finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar ≤
      Cb * (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar.real
        ((fun q ↦ Linv (φ (f q) - p)) '' S) ∧
    MeasurableSet ((fun q ↦ Linv (φ (f q) - p)) '' S) := by
  have hzV : ∀ z ∈ (extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' S,
      (extChartAt I₀ c).symm z ∈ V := fun z hz ↦ hSV hz.2
  have hFd : ∀ z ∈ (extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' V,
      HasFDerivWithinAt (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm)
        (fderivWithin ℝ (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) (range I₀) z) (range I₀) z :=
    fun z hz ↦ (Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm I₀ I hz.1
      ((hf _ hz.2).mdifferentiableAt one_ne_zero) (hCs (hfC _ hz.2))).differentiableWithinAt
        |>.hasFDerivWithinAt
  have hΦd : ∀ z ∈ (extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' V,
      HasFDerivWithinAt (φ ∘ (extChartAt I x).symm) (fderivWithin ℝ (φ ∘ (extChartAt I x).symm)
        (range I) (extChartAt I x (f ((extChartAt I₀ c).symm z)))) (range I)
          (extChartAt I x (f ((extChartAt I₀ c).symm z))) :=
    fun z hz ↦ (Manifold.differentiableWithinAt_comp_extChartAt_symm I (hCs (hfC _ hz.2))
      ((hφ _ (hfC _ hz.2)).mdifferentiableAt one_ne_zero)).hasFDerivWithinAt
  have hmaps : MapsTo (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) (range I₀) (range I) :=
    fun z _ ↦ by rw [comp_apply, extChartAt_coe]; exact mem_range_self _
  have hev : ∀ z ∈ (extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' V, ∀ᶠ z' in 𝓝[range I₀] z,
      (φ ∘ (extChartAt I x).symm) ((extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) z') =
        φ (f ((extChartAt I₀ c).symm z')) ∧ ℓ (φ (f ((extChartAt I₀ c).symm z'))) = c' :=
    fun z hz ↦ Filter.mem_of_superset (Manifold.extChartAt_target_inter_preimage_mem_nhdsWithin
      I₀ hVo hz.1 hz.2) fun z' hz' ↦ ⟨by rw [comp_apply, comp_apply, comp_apply,
        (extChartAt I x).left_inv (hCs (hfC _ hz'.2))], hhyp _ hz'.2⟩
  have hzr : ∀ z ∈ (extChartAt I₀ c).target, z ∈ range I₀ :=
    fun z hz ↦ extChartAt_target_subset_range c hz
  have hℓd : ∀ z ∈ (extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' V,
      HasFDerivWithinAt (fun z' ↦ ℓ ((φ ∘ (extChartAt I x).symm)
        ((extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) z')))
        (ℓ.comp ((fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
          (extChartAt I x (f ((extChartAt I₀ c).symm z)))).comp
            (fderivWithin ℝ (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) (range I₀) z)))
        (range I₀) z :=
    fun z hz ↦ ℓ.hasFDerivAt.comp_hasFDerivWithinAt z ((hΦd z hz).comp z (hFd z hz) hmaps)
  have htan : ∀ z ∈ (extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' V, ∀ w,
      ℓ (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
        (extChartAt I x (f ((extChartAt I₀ c).symm z)))
          (fderivWithin ℝ (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) (range I₀) z w)) = 0 :=
    fun z hz w ↦ DFunLike.congr_fun ((I₀.uniqueDiffOn _ (hzr z hz.1)).eq (hℓd z hz)
      ((hasFDerivWithinAt_const c' z (range I₀)).congr_of_eventuallyEq
        ((hev z hz).mono fun z' hz' ↦ (congrArg ℓ hz'.1).trans hz'.2)
        ((congrArg ℓ ((hev z hz).self_of_nhdsWithin (hzr z hz.1)).1).trans
          ((hev z hz).self_of_nhdsWithin (hzr z hz.1)).2))) w
  have hℓ0 : ℓ ≠ 0 := fun h ↦ by simp [h] at hn
  have hLL : ∀ v, ℓ v = 0 → L (Linv v) = v := fun v hv ↦ by
    obtain ⟨w, rfl⟩ := LinearMap.exists_apply_eq_of_injective (Fact.out : finrank ℝ E = k + 1)
      (Fact.out : finrank ℝ E₀ = k) (ℓ := (ℓ : E →ₗ[ℝ] ℝ))
      (fun h0 ↦ hℓ0 (ContinuousLinearMap.coe_injective h0)) (L := (L : E₀ →ₗ[ℝ] E)) hL hℓL hv
    rw [ContinuousLinearMap.coe_coe, hLinv]
  have hΨd : ∀ z ∈ (extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' S,
      HasFDerivWithinAt (fun z' ↦ Linv (φ (f ((extChartAt I₀ c).symm z')) - p))
        (Linv.comp ((fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
          (extChartAt I x (f ((extChartAt I₀ c).symm z)))).comp
            (fderivWithin ℝ (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) (range I₀) z)))
        ((extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' S) z := fun z hz ↦
    ((Linv.hasFDerivAt.comp_hasFDerivWithinAt z (((hΦd z ⟨hz.1, hzV z hz⟩).comp z
      (hFd z ⟨hz.1, hzV z hz⟩) hmaps).sub_const p)).congr_of_eventuallyEq
        ((hev z ⟨hz.1, hzV z hz⟩).mono fun z' hz' ↦
          congrArg (fun v ↦ Linv (v - p)) hz'.1.symm)
        (congrArg (fun v ↦ Linv (v - p))
          ((hev z ⟨hz.1, hzV z hz⟩).self_of_nhdsWithin (hzr z hz.1)).1.symm)).mono
      fun z' hz' ↦ hzr z' hz'.1
  have hinj : InjOn (fun z' ↦ Linv (φ (f ((extChartAt I₀ c).symm z')) - p))
      ((extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' S) := fun z₁ hz₁ z₂ hz₂ h ↦
    (extChartAt I₀ c).symm.injOn hz₁.1 hz₂.1 (hfi (hzV z₁ hz₁) (hzV z₂ hz₂)
      (hφi (hfC _ (hzV z₁ hz₁)) (hfC _ (hzV z₂ hz₂)) (sub_left_injective
        ((hLL _ (by rw [map_sub, hhyp _ (hzV z₁ hz₁), hp, sub_self])).symm.trans
          ((congrArg L h).trans (hLL _ (by rw [map_sub, hhyp _ (hzV z₂ hz₂), hp, sub_self])))))))
  have himg : (fun z' ↦ Linv (φ (f ((extChartAt I₀ c).symm z')) - p)) ''
      ((extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' S) =
        (fun q ↦ Linv (φ (f q) - p)) '' S := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hz.2, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨extChartAt I₀ c q, ⟨(extChartAt I₀ c).map_source (hVs (hSV hq)), ?_⟩, ?_⟩
      · rw [mem_preimage, (extChartAt I₀ c).left_inv (hVs (hSV hq))]
        exact hq
      · simp only [(extChartAt I₀ c).left_inv (hVs (hSV hq))]
  have hae : Manifold.chartDensity I₀ (DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y)) c =ᵐ[
        (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar.restrict
          ((extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' S)]
      fun z ↦ |(Linv.comp ((fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
        (extChartAt I x (f ((extChartAt I₀ c).symm z)))).comp
          (fderivWithin ℝ (extChartAt I x ∘ f ∘ (extChartAt I₀ c).symm) (range I₀) z))).det| •
        (((SignType.sign (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
          (extChartAt I x (f ((extChartAt I₀ c).symm z)))).det : ℝ) *
            ξ.frameSign (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k))) •
          (η (f ((extChartAt I₀ c).symm z)) (if 0 < (tangentCoordChange I x
            (f ((extChartAt I₀ c).symm z)) (f ((extChartAt I₀ c).symm z))).det then ζ₀ else -ζ₀)
            (fun i ↦ tangentCoordChange I x (f ((extChartAt I₀ c).symm z))
              (f ((extChartAt I₀ c).symm z)) ((fderivWithin ℝ (φ ∘ (extChartAt I x).symm)
                (range I) (extChartAt I x (f ((extChartAt I₀ c).symm z)))).inverse
                  (L (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k) i)))) : W)) := by
    filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
      (Measure.absolutelyContinuous_isAddHaarMeasure
        (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).addHaar Measure.addHaar hN))]
      with z hz hzN
    exact DifferentialForm.chartDensity_orientedDensity_pullback_eq I hodd o₀ hz.1 rfl
      (hout _ (hzV z hz) fun h ↦ hzN ⟨hz.1, h⟩) ((hf _ (hzV z hz)).mdifferentiableAt one_ne_zero)
      (hCs (hfC _ (hzV z hz))) ((hφ _ (hfC _ (hzV z hz))).mdifferentiableAt one_ne_zero)
      (hD _ (hfC _ (hzV z hz))) (hle _ (hzV z hz)) hn (fun w ↦ hLL _ (htan z ⟨hz.1, hzV z hz⟩ w))
      ζ₀ hξ
  have hGc : ContinuousOn (fun z ↦ ((SignType.sign (fderivWithin ℝ (φ ∘ (extChartAt I x).symm)
      (range I) (extChartAt I x (f ((extChartAt I₀ c).symm z)))).det : ℝ) *
        ξ.frameSign (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k))) •
      (η (f ((extChartAt I₀ c).symm z)) (if 0 < (tangentCoordChange I x
        (f ((extChartAt I₀ c).symm z)) (f ((extChartAt I₀ c).symm z))).det then ζ₀ else -ζ₀)
        (fun i ↦ tangentCoordChange I x (f ((extChartAt I₀ c).symm z))
          (f ((extChartAt I₀ c).symm z)) ((fderivWithin ℝ (φ ∘ (extChartAt I x).symm)
            (range I) (extChartAt I x (f ((extChartAt I₀ c).symm z)))).inverse
              (L (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k) i)))) : W))
      ((extChartAt I₀ c).target ∩ (extChartAt I₀ c).symm ⁻¹' S) := fun z hz ↦
    ContinuousAt.comp_continuousWithinAt (f := fun z ↦ f ((extChartAt I₀ c).symm z))
      (DifferentialForm.continuousAt_smul_apply_inverse_fderivWithin I hodd
        (hCs (hfC _ (hzV z hz))) (hη _ (hzV z hz)).choose_spec (hD _ (hfC _ (hzV z hz)))
        (hDc _ (hfC _ (hzV z hz))) ζ₀
        (ξ.frameSign (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)))
        (⇑L ∘ ⇑(finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k))))
      ((hf _ (hzV z hz)).continuousAt.comp_continuousWithinAt
        ((continuousOn_extChartAt_symm c).mono inter_subset_left z hz))
  obtain ⟨h1, h2⟩ := MeasureTheory.integrableOn_and_integral_norm_le_of_ae_eq_abs_det_smul _ hSm
    hΨd hinj (himg ▸ hfin) (hGc.aestronglyMeasurable hSm) (fun z hz ↦ hHb _ (hzV z hz)) hae
  rw [← himg]
  exact ⟨h1, h2, hSm.image_of_continuousOn_injOn (fun z hz ↦ (hΨd z hz).continuousWithinAt) hinj⟩

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [Fact (finrank ℝ E = k + 1)]
  [FiniteDimensional ℝ E₀] [Fact (finrank ℝ E₀ = k)] in
/-- The boundary density vanishes where the form vanishes at the image point. -/
lemma DifferentialForm.orientedDensity_pullback_eq_zero_of_eq_zero
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    {f : M₀ → M} {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (o₀ : M₀ → Orientation ℝ E₀ (Fin k)) {q : M₀} (h : η (f q) = 0) :
    DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) q = 0 := by
  have h0 : DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ q (o₀ q))) q = 0 := by
    ext v
    simp [DifferentialForm.pullback_apply, h]
  simp only [DifferentialForm.orientedDensity_eq_ofOrientation, h0,
    ContinuousAlternatingMap.toAlternatingMap_zero]
  exact Module.Density.ofOrientation_zero _

omit [FiniteDimensional ℝ E₀] [Fact (finrank ℝ E₀ = k)] in
/-- The boundary density lives over the interior of `K`: where it is nonzero, the form is nonzero
at the image point, which therefore lies in the interior of `K` (the form is `C¹` along `A ∩ K`
and vanishes off `K`). -/
lemma DifferentialForm.mem_interior_of_orientedDensity_pullback_ne_zero
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {A K : Set M} (hηK : ∀ x ∉ K, η x = 0)
    (hη : ∀ x ∈ A ∩ K, ∃ o : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    {f : M₀ → M} (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (o₀ : M₀ → Orientation ℝ E₀ (Fin k)) {q : M₀}
    (hq : DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) q ≠ 0) :
    f q ∈ interior K := by
  by_contra h
  refine hq (DifferentialForm.orientedDensity_pullback_eq_zero_of_eq_zero I o₀ ?_)
  by_cases hK : f q ∈ K
  · exact DifferentialForm.eq_zero_of_notMem_interior I hodd hηK
      (hη (f q) ⟨Manifold.regularBoundary_subset I 1 A (hfr q hK), hK⟩).choose_spec h
  · exact hηK _ hK

/-- A sheet of the boundary parametrization near a point: at `q` where `f q` lies in
the interior of `K` and of a compact domain `C` of a polyhedral straightening, off the skeleton,
with `mfderiv f q` injective, one face `{s ℓ i j ≤ s c i j}` of the polyhedron is the half-space
of every point of an open `V ∋ q`, on which `f` stays over `interior K ∩ C`, lands in the face's
hyperplane, carries `A` into its half-space, and is immersive. -/
lemma Manifold.exists_isOpen_sheet [IsManifold I₀ 1 M₀] {A K : Set M} {x : M} {C : Set M}
    (hCs : C ⊆ (extChartAt I x).source) {φ : M → E} {a b : ℕ} {ℓ : Fin a → Fin b → E →L[ℝ] ℝ}
    {c : Fin a → Fin b → ℝ}
    (hCp : ∀ p ∈ C, ContMDiffAt I 𝓘(ℝ, E) 1 φ p ∧
      map φ (𝓝[A] p) = 𝓝[⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}] (φ p) ∧
      (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x p)).IsInvertible ∧
      ContinuousWithinAt (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)) (range I)
        (extChartAt I x p))
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y)
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A) {q : M₀}
    (hqK : f q ∈ interior K) (hqC : f q ∈ interior C)
    (hskel : ¬ ∃ i j i' j', ℓ i j ≠ 0 ∧ ℓ i' j' ≠ 0 ∧
      {y | ℓ i j y = c i j} ≠ {y | ℓ i' j' y = c i' j'} ∧ ℓ i j (φ (f q)) = c i j ∧
        ℓ i' j' (φ (f q)) = c i' j')
    (hinj : Injective (mfderiv I₀ I f q)) :
    ∃ i j, ℓ i j ≠ 0 ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ V : Set M₀, IsOpen V ∧ q ∈ V ∧
      V ⊆ (extChartAt I₀ q).source ∧ ∀ q' ∈ V, f q' ∈ interior K ∧ f q' ∈ C ∧
        (s • ℓ i j) (φ (f q')) = s * c i j ∧
        (∀ᶠ y in 𝓝[A] f q', (s • ℓ i j) (φ y) ≤ (s • ℓ i j) (φ (f q'))) ∧
        Injective (mfderiv I₀ I f q') := by
  have hcont : ContinuousOn φ C := fun p hp ↦ (hCp p hp).1.continuousAt.continuousWithinAt
  have hinv : ∀ p ∈ C, (mfderiv I 𝓘(ℝ, E) φ p).IsInvertible := fun p hp ↦
    Manifold.isInvertible_mfderiv_of_fderivWithin I (hCs hp)
      ((hCp p hp).1.mdifferentiableAt one_ne_zero) (hCp p hp).2.2.1
  obtain ⟨l, hl, hP⟩ := Manifold.exists_eventuallyEq_setOf_le_of_map_nhdsWithin_eq I
    (hfr q (interior_subset hqK)) ((hCp _ (interior_subset hqC)).1.mdifferentiableAt one_ne_zero)
    (hinv _ (interior_subset hqC)) (hCp _ (interior_subset hqC)).2.1
  obtain ⟨-, hmi, hcl⟩ := mem_and_notMem_interior_of_eventuallyEq_setOf_le hl rfl hP
  obtain ⟨Uw, hUo, hwU, htri⟩ := exists_isOpen_polyhedron_trichotomy (ℓ := ℓ) (c := c)
    (y := φ (f q)) fun i j i' j' h1 h2 h3 h4 ↦ not_not.1 fun hne ↦
      hskel ⟨i, j, i', j', h1, h2, hne, h3, h4⟩
  rcases htri with hint | hext | ⟨i, j, hℓ0, -, s, hs, hPU⟩
  · exact (hmi (hint hwU)).elim
  · exact ((hcl Uw (hUo.mem_nhds hwU)).ne_empty hext).elim
  obtain ⟨V₁, hV₁, hV₁o, hqV₁⟩ := eventually_nhds_iff.1
    ((hf q (interior_subset hqK)).eventually_injective_mfderiv I₀ I hinj)
  have hS₀ : IsOpen (interior K ∩ (interior C ∩ φ ⁻¹' Uw)) := isOpen_interior.inter
    ((hcont.mono interior_subset).isOpen_inter_preimage isOpen_interior hUo)
  have hV₀ : IsOpen (f ⁻¹' (interior K ∩ (interior C ∩ φ ⁻¹' Uw))) :=
    isOpen_iff_mem_nhds.2 fun q' hq' ↦
      (hf q' (interior_subset hq'.1)).continuousAt.preimage_mem_nhds (hS₀.mem_nhds hq')
  refine ⟨i, j, hℓ0, s, hs, (extChartAt I₀ q).source ∩
    (f ⁻¹' (interior K ∩ (interior C ∩ φ ⁻¹' Uw)) ∩ V₁),
    (isOpen_extChartAt_source (I := I₀) q).inter (hV₀.inter hV₁o),
    ⟨mem_extChartAt_source q, ⟨hqK, hqC, hwU⟩, hqV₁⟩, inter_subset_left, fun q' hq' ↦ ?_⟩
  obtain ⟨heq, hle⟩ := Manifold.eq_and_eventually_le_of_inter_eq I
    (hfr q' (interior_subset hq'.2.1.1))
    ((hCp _ (interior_subset hq'.2.1.2.1)).1.mdifferentiableAt one_ne_zero)
    (hinv _ (interior_subset hq'.2.1.2.1)) (hCp _ (interior_subset hq'.2.1.2.1)).2.1 hUo
    hq'.2.1.2.2 hPU
  exact ⟨hq'.2.1.1, interior_subset hq'.2.1.2.1, heq, hle, hV₁ q' hq'.2.2⟩

end BoundaryIntegrability
