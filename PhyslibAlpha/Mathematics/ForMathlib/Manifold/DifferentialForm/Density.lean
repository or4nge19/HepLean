/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Density.Integral

/-!
# The integral of a density

A *density* on a real manifold `M` of dimension `n` is a density on every tangent space,
`ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)`: on tangent frames it obeys the
`|det|` law `ρ x (L ∘ b) = |det L| • ρ x b` (`Module.Density.map_comp_continuousLinearMap`).

## i. Overview

A
density is integrable when a countable chart partition of its support carries integrable chart
densities with summable norms, and its integral is the sum of the chart integrals, `0` for a
density that is not integrable. For integrable densities the integral does not depend on the
partition, and it is additive, local and invariant under `C¹` diffeomorphisms.

**Implementation notes**

The integral is built from the Haar measure of the model basis in charts, with no
`MeasureTheory.Measure` on `M`. The `|det|` law is part of the object `Module.AbsDensity`, so no
statement carries it as a hypothesis; a twisted form is a function odd in the orientation of the
model. Bourbaki defines the measure of a twisted top form on a
Hausdorff manifold without boundary (10.1.6, 10.4.3); here `M` need not be Hausdorff, and it may
have corners.

## ii. Key results

* `Manifold.densityIntegral_eq_tsum`: every chart partition of the support computes the integral.
* `Manifold.densityIntegrable_add_and_densityIntegral_add`, `Manifold.densityIntegral_congr`,
  `Manifold.densityIntegral_eq_setIntegral`: additivity; chart-null sets do not count; a density
  supported in one chart integrates as its chart density.
* `Manifold.densityIntegral_comp_diffeomorph`, `Manifold.densityIntegrable_comp_diffeomorph_iff`:
  invariance under `C¹` diffeomorphisms.
* `Manifold.densityIntegrable_and_tendsto_densityIntegral`: dominated convergence.
* `Manifold.IsChartPartition.exists_densityIntegrable_dominating` realizes chartwise
  absolute values on `Manifold.chartFrame` by one integrable density.
* `DifferentialForm.ofTwisted_eq_orientedDensity` identifies the density of an odd top form
  with its reading in any orientation.
* `DifferentialForm.absDensity`, `DifferentialForm.normDensity_orientedDensity`: the module `|σ|`
  of a top form, with no orientation; the norm of every oriented density of `σ`.

## iii. Table of contents

- A. The integral of a density

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.1–10.4.
-/

/-!
## A. The integral of a density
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

/-- Every `C^1` diffeomorphism preserves the integrability of a density; no orientation is
asked. -/
lemma Manifold.densityIntegrable_comp_diffeomorph_iff [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [Fact (finrank ℝ E' = n)]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    (Φ : Diffeomorph I J M N 1) {ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)} :
    Manifold.DensityIntegrable I (fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap) ↔
      Manifold.DensityIntegrable J ρ := by
  refine ⟨fun hi' ↦ ?_, fun hi ↦ ?_⟩
  · obtain ⟨tQ, hQ, hQi, hQs, -⟩ := Manifold.exists_isChartPartition_comp_diffeomorph J I Φ.symm
      hi'.choose_spec.1 hi'.choose_spec.2.1 hi'.choose_spec.2.2
    rw [← Manifold.comp_diffeomorph_symm_comp I J Φ ρ]
    exact ⟨tQ, hQ, hQi, hQs⟩
  · obtain ⟨tQ, hQ, hQi, hQs, -⟩ := Manifold.exists_isChartPartition_comp_diffeomorph I J Φ
      hi.choose_spec.1 hi.choose_spec.2.1 hi.choose_spec.2.2
    exact ⟨tQ, hQ, hQi, hQs⟩

/-- Every `C^1` diffeomorphism preserves the integral of a density; no
orientation is asked (Bourbaki, *Variétés* 10.4). -/
lemma Manifold.densityIntegral_comp_diffeomorph [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] [Fact (finrank ℝ E' = n)]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    (Φ : Diffeomorph I J M N 1) {ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)} :
    Manifold.densityIntegral I (fun x ↦ (ρ (Φ x)).comap (mfderiv I J Φ x).toLinearMap) =
      Manifold.densityIntegral J ρ := by
  by_cases hi : Manifold.DensityIntegrable J ρ
  · obtain ⟨tQ, hQ, hQi, hQs, heq⟩ := Manifold.exists_isChartPartition_comp_diffeomorph I J Φ
      hi.choose_spec.1 hi.choose_spec.2.1 hi.choose_spec.2.2
    rw [Manifold.densityIntegral_eq_tsum I
      (⟨tQ, hQ, hQi, hQs⟩ : Manifold.DensityIntegrable I _) hQ, heq,
      Manifold.densityIntegral_eq_tsum J hi hi.choose_spec.1]
  · rw [Manifold.densityIntegral, Manifold.densityIntegral, dite_eq_right hi,
      dite_eq_right fun hi' ↦ hi ?_]
    obtain ⟨tQ, hQ, hQi, hQs, -⟩ := Manifold.exists_isChartPartition_comp_diffeomorph J I Φ.symm
      hi'.choose_spec.1 hi'.choose_spec.2.1 hi'.choose_spec.2.2
    rw [← Manifold.comp_diffeomorph_symm_comp I J Φ ρ]
    exact ⟨tQ, hQ, hQi, hQs⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The oriented density of a top form reads `(o x).frameSign b • σ x b` on every frame, in the
degree of the dimension. -/
@[simp]
lemma DifferentialForm.orientedDensity_apply (o : M → Orientation ℝ E (Fin n))
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) (x : M)
    [h : Nonempty (Basis (Fin n) ℝ (TangentSpace I x))] (b : Fin n → TangentSpace I x) :
    DifferentialForm.orientedDensity I o σ x b = (o x).frameSign b • σ x b :=
  Module.Density.ofOrientation_apply (h := h) (o x) _ b

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The oriented density of a top form is the density of the form against the orientation. -/
lemma DifferentialForm.orientedDensity_eq_ofOrientation (o : M → Orientation ℝ E (Fin n))
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) (x : M) :
    DifferentialForm.orientedDensity I o σ x =
      Module.Density.ofOrientation (o x) (σ x).toAlternatingMap :=
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- The fibrewise density of an odd top form can be evaluated using any pointwise
orientation. The density itself needs no orientation field. -/
lemma DifferentialForm.ofTwisted_eq_orientedDensity [Fact (finrank ℝ E = n)]
    {η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x}
    (hη : ∀ x o, η x (-o) = -η x o) (o : M → Orientation ℝ E (Fin n)) :
    (fun x : M ↦ Module.Density.ofTwisted (V := TangentSpace I x) (W := W)
      (fun ξ ↦ (η x ξ).toAlternatingMap)) =
        DifferentialForm.orientedDensity I o (fun x ↦ η x (o x)) :=
  funext fun x ↦ Module.Density.ofTwisted_eq (V := E) (W := W)
    (fun ξ ↦ (η x ξ).toAlternatingMap)
    (fun ξ ↦ congrArg ContinuousAlternatingMap.toAlternatingMap (hη x ξ)) (o x)

omit [MeasurableSpace E] [BorelSpace E] in
/-- A twisted top form has one density (Bourbaki, *Variétés* 10.3.3, 10.4.3): for `η` odd in the
orientation, `orientedDensity o (η · (o ·))` does not depend on the orientation field `o`, which
need not be continuous. -/
lemma DifferentialForm.orientedDensity_eq_of_odd [Fact (finrank ℝ E = n)]
    {η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x}
    (hη : ∀ x o, η x (-o) = -η x o) (o o' : M → Orientation ℝ E (Fin n)) :
    DifferentialForm.orientedDensity I o (fun x ↦ η x (o x)) =
      DifferentialForm.orientedDensity I o' (fun x ↦ η x (o' x)) :=
  (DifferentialForm.ofTwisted_eq_orientedDensity I hη o).symm.trans
    (DifferentialForm.ofTwisted_eq_orientedDensity I hη o')

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open Classical in
/-- The *module* `|σ|` of a top form (Bourbaki, *Variétés* 10.1.6): the density `b ↦ ‖σ x b‖` at
every point when the degree is the dimension (`DifferentialForm.absDensity_apply`), `0`
otherwise, with no orientation. It is the norm of the oriented density of `σ` against every
orientation field (`DifferentialForm.normDensity_orientedDensity`). -/
def DifferentialForm.absDensity
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) :
    Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n) := fun x ↦
  if h : Nonempty (Basis (Fin n) ℝ (TangentSpace I x)) then
    (Module.Density.ofOrientation h.some.orientation (σ x).toAlternatingMap).normDensity
  else 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
lemma DifferentialForm.absDensity_apply
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) (x : M)
    [h : Nonempty (Basis (Fin n) ℝ (TangentSpace I x))] (b : Fin n → TangentSpace I x) :
    DifferentialForm.absDensity I σ x b = ‖σ x b‖ := by
  rw [DifferentialForm.absDensity, dite_eq_left h]
  exact Module.Density.normDensity_ofOrientation_apply _ _ b

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Evaluate an oriented density on a frame written in the model space. -/
@[simp]
lemma DifferentialForm.orientedDensity_apply_model (o : M → Orientation ℝ E (Fin n))
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) (x : M)
    [h : Nonempty (Basis (Fin n) ℝ E)] (b : Fin n → E) :
    DifferentialForm.orientedDensity I o σ x b = (o x).frameSign b • σ x b :=
  DifferentialForm.orientedDensity_apply I o σ x (h := h) b

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Evaluate the absolute density on a frame written in the model space. -/
@[simp]
lemma DifferentialForm.absDensity_apply_model
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) (x : M)
    [h : Nonempty (Basis (Fin n) ℝ E)] (b : Fin n → E) :
    DifferentialForm.absDensity I σ x b = ‖σ x b‖ :=
  DifferentialForm.absDensity_apply I σ x (h := h) b

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The norm of the oriented density of a top form is its module `|σ|`, against every orientation
field. -/
lemma DifferentialForm.normDensity_orientedDensity
    (o : M → Orientation ℝ E (Fin n))
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) (x : M) :
    (DifferentialForm.orientedDensity I o σ x).normDensity = DifferentialForm.absDensity I σ x := by
  rcases isEmpty_or_nonempty (Basis (Fin n) ℝ (TangentSpace I x)) with h | h
  · exact Subsingleton.elim _ _
  · rw [DifferentialForm.absDensity, dite_eq_left h]
    exact Module.Density.normDensity_ofOrientation (o x) _ _

/-- On a set where `g` is `C¹` with injective derivative, `g` pulls sets null for the
`k`-dimensional Hausdorff measure back to chart-null sets, `k` the dimension of `M`. -/
lemma Manifold.addHaar_extChartAt_target_inter_preimage_eq_zero_of_hausdorffMeasure
    [IsManifold I 1 M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] {k : ℕ} (hk : finrank ℝ E = k) {g : M → E'} {T : Set M}
    (hg : ∀ q ∈ T, ContMDiffAt I 𝓘(ℝ, E') 1 g q)
    (hinj : ∀ q ∈ T, Injective (mfderiv I 𝓘(ℝ, E') g q)) {Z : Set E'}
    (hZ : Measure.hausdorffMeasure (k : ℝ) Z = 0) (y₀ : M) :
    Measure.addHaar ((extChartAt I y₀).target ∩ (extChartAt I y₀).symm ⁻¹' (T ∩ g ⁻¹' Z)) =
      0 := by
  refine Manifold.addHaar_extChartAt_target_inter_eq_zero_of_forall_mem_nhds I
    fun y ⟨⟨hyT, _⟩, _⟩ ↦ ?_
  obtain ⟨V, hVo, hyV, hVs, -, K, hK⟩ :=
    Manifold.exists_isOpen_antilipschitz_extChartAt I 𝓘(ℝ, E') (hg y hyT) (hinj y hyT)
  exact ⟨V, hVo.mem_nhds hyV, measure_mono_null (inter_subset_inter_right _
    (preimage_mono (inter_subset_inter_right _ inter_subset_right)))
    (Manifold.addHaar_extChartAt_target_inter_eq_zero I
      (inter_subset_left.trans (hVs.trans inter_subset_left))
      (Manifold.addHaar_extChartAt_target_inter_inter_preimage_eq_zero I 𝓘(ℝ, E') hk hVs hK
        (by rw [extChartAt_model_space_eq_id, PartialEquiv.refl_source, inter_univ,
          PartialEquiv.refl_coe, image_id]; exact hZ)) y₀)⟩

section Twisted

open Bundle Filter Metric
open scoped Topology ContDiff

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A chart transition has nonzero determinant on the overlap of the two chart domains. -/
lemma Manifold.det_tangentCoordChange_ne_zero [IsManifold I 1 M] {a b p : M}
    (hp : p ∈ (extChartAt I a).source ∩ (extChartAt I b).source) :
    (tangentCoordChange I a b p).det ≠ 0 := by
  have h : (tangentCoordChange I b a p).comp (tangentCoordChange I a b p) =
      ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v ↦ (tangentCoordChange_comp ⟨hp, hp.1⟩).trans
      (tangentCoordChange_self hp.1)
  exact right_ne_zero_of_mul_eq_one ((LinearMap.det_comp _ _).symm.trans
    ((congrArg ContinuousLinearMap.det h).trans LinearMap.det_id))

section ChartFrame

variable [IsManifold I 1 M] [Fact (finrank ℝ E = n)]

/-- The basis used for the chart integral. -/
local notation "𝐞" => finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The model basis carried from the chart at `c` to the tangent fibre at `x`. -/
def Manifold.chartFrame (c x : M) : Fin n → TangentSpace I x :=
  ⇑(tangentCoordChange I c x x) ∘ ⇑𝐞

omit [MeasurableSpace E] [BorelSpace E] in
/-- A chart density evaluates the density at the inverse chart point on its chart frame. -/
lemma Manifold.chartDensity_eq_apply_chartFrame
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) (c : M) (y : E) :
    Manifold.chartDensity I ρ c y =
      ρ ((extChartAt I c).symm y) (Manifold.chartFrame I c ((extChartAt I c).symm y)) :=
  rfl

/-- Prescribe the value of a density on each piece of a chart partition in the chart's own
frame. The density vanishes outside the pieces, even when they cover the set only almost
everywhere. Integrability and summability are required only in the respective charts. -/
lemma Manifold.IsChartPartition.exists_densityIntegrable
    {s A : Set M} {P : M → Set M} (hP : Manifold.IsChartPartition I s P A)
    {g : M → W} (hi : ∀ c ∈ s, IntegrableOn (g ∘ (extChartAt I c).symm)
      ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' P c) 𝐞.addHaar)
    (hs : Summable fun c : s ↦ ∫ y in (extChartAt I (c : M)).target ∩
      (extChartAt I (c : M)).symm ⁻¹' P c, ‖g ((extChartAt I (c : M)).symm y)‖ ∂𝐞.addHaar) :
    ∃ ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n),
      Manifold.DensityIntegrable I ρ ∧
      (∀ c ∈ s, ∀ x ∈ P c, ρ x (Manifold.chartFrame I c x) = g x) ∧
      ∀ x ∉ ⋃ c ∈ s, P c, ρ x = 0 := by
  have lift : ∀ x : M, ∃ ρ : Module.AbsDensity ℝ (TangentSpace I x) W (Fin n),
      (∀ c ∈ s, x ∈ P c → ρ (Manifold.chartFrame I c x) = g x) ∧
        (x ∉ ⋃ c ∈ s, P c → ρ = 0) := by
    intro x
    by_cases h : x ∈ ⋃ c ∈ s, P c
    · obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 h
      obtain ⟨L, hL⟩ := Manifold.isInvertible_tangentCoordChange I
        ⟨hP.2.2.1 c hc hx, mem_extChartAt_source x⟩
      let b := 𝐞.map L.toLinearEquiv
      refine ⟨Module.Density.ofBasis (χ := MulChar.abs ℝ) b (g x), ?_, fun hn ↦ (hn h).elim⟩
      intro c' hc' hx'
      obtain rfl : c = c' := by
        by_contra hn
        exact disjoint_left.1 (hP.2.2.2.1 hc hc' hn) hx hx'
      unfold Manifold.chartFrame
      rw [← hL]
      exact Module.Density.ofBasis_apply_self (χ := MulChar.abs ℝ) b (g x)
    · exact ⟨0, fun c hc hx ↦ (h (mem_iUnion₂.2 ⟨c, hc, hx⟩)).elim, fun _ ↦ rfl⟩
  choose ρ he hz using lift
  have he' : ∀ c ∈ s, EqOn (g ∘ (extChartAt I c).symm) (Manifold.chartDensity I ρ c)
      ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' P c) :=
    fun c hc _ hy ↦ (he _ c hc hy.2).symm
  refine ⟨ρ, ⟨(s, P), ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, fun c ↦ ?_⟩,
    fun c hc ↦ (hi c hc).congr_fun (he' c hc) (hP.2.1 c hc),
    hs.congr fun c ↦ setIntegral_congr_fun (hP.2.1 c c.2)
      fun _ hy ↦ congrArg norm (he' c c.2 hy)⟩, fun c hc x hx ↦ he x c hc hx, hz⟩
  exact measure_mono_null (t := ∅) (fun _ hy ↦ (hy.2.1 (hz _ hy.2.2)).elim) measure_empty

/-- The absolute value of a chartwise integrable scalar majorant with summable piece integrals
is realized by a single integrable density on the chart frames. -/
lemma Manifold.IsChartPartition.exists_densityIntegrable_dominating
    {s A : Set M} {P : M → Set M} (hP : Manifold.IsChartPartition I s P A)
    {g : M → ℝ} (hi : ∀ c ∈ s, IntegrableOn (g ∘ (extChartAt I c).symm)
      ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' P c) 𝐞.addHaar)
    (hs : Summable fun c : s ↦ ∫ y in (extChartAt I (c : M)).target ∩
      (extChartAt I (c : M)).symm ⁻¹' P c, |g ((extChartAt I (c : M)).symm y)| ∂𝐞.addHaar) :
    ∃ ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n),
      Manifold.DensityIntegrable I ρ₀ ∧ ∀ c ∈ s, ∀ x ∈ P c,
        ρ₀ x (Manifold.chartFrame I c x) = |g x| := by
  obtain ⟨ρ, hρ, he, -⟩ := hP.exists_densityIntegrable I (g := fun x ↦ ‖g x‖)
    (fun c hc ↦ (hi c hc).norm) (by simpa only [norm_norm, Real.norm_eq_abs, abs_abs] using hs)
  exact ⟨ρ, hρ, fun c hc x hx ↦ (he c hc x hx).trans (Real.norm_eq_abs _)⟩

end ChartFrame

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Carrying an orientation along charts is a cocycle near a point: carrying `o` from the chart
at `x` to the chart at `y` by the sign of the transition determinant, then from `y` to the chart at
a nearby `z`, is carrying it from `x` to `z`. -/
lemma Manifold.eventually_ite_det_tangentCoordChange [IsManifold I 1 M] {x y : M}
    (hy : y ∈ (extChartAt I x).source) (o : Orientation ℝ E (Fin n)) :
    ∀ᶠ z in 𝓝 y, (if 0 < (tangentCoordChange I y z z).det then
        (if 0 < (tangentCoordChange I x y y).det then o else -o) else
        -(if 0 < (tangentCoordChange I x y y).det then o else -o)) =
      if 0 < (tangentCoordChange I x z z).det then o else -o := by
  have hc : ContinuousAt (fun z ↦ (tangentCoordChange I x y z).det) y :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((continuousOn_tangentCoordChange (I := I) x y).continuousAt
        (inter_mem (extChartAt_source_mem_nhds' hy) (extChartAt_source_mem_nhds y)))
  have hdet : ∀ z ∈ (extChartAt I x).source ∩ (extChartAt I y).source,
      (tangentCoordChange I x z z).det =
        (tangentCoordChange I y z z).det * (tangentCoordChange I x y z).det := fun z hz ↦
    (congrArg ContinuousLinearMap.det (ContinuousLinearMap.ext fun v ↦
      (tangentCoordChange_comp ⟨hz, mem_extChartAt_source z⟩).symm :
        tangentCoordChange I x z z =
          (tangentCoordChange I y z z).comp (tangentCoordChange I x y z))).trans
      (LinearMap.det_comp _ _)
  have ha : ∀ z ∈ (extChartAt I y).source, (tangentCoordChange I y z z).det ≠ 0 := fun z hz ↦
    Manifold.det_tangentCoordChange_ne_zero I ⟨hz, mem_extChartAt_source z⟩
  rcases (Manifold.det_tangentCoordChange_ne_zero I ⟨hy, mem_extChartAt_source y⟩).lt_or_gt
    with hb | hb
  · filter_upwards [hc.eventually (gt_mem_nhds hb), extChartAt_source_mem_nhds' hy,
      extChartAt_source_mem_nhds (I := I) y] with z hz hzx hzy
    rw [hdet z ⟨hzx, hzy⟩, ite_eq_right (not_lt.2 hb.le)]
    rcases (ha z hzy).lt_or_gt with ha' | ha'
    · rw [ite_eq_right (not_lt.2 ha'.le), neg_neg o, ite_eq_left (mul_pos_of_neg_of_neg ha' hz)]
    · rw [ite_eq_left ha', ite_eq_right (not_lt.2 (mul_neg_of_pos_of_neg ha' hz).le)]
  · filter_upwards [hc.eventually (lt_mem_nhds hb), extChartAt_source_mem_nhds' hy,
      extChartAt_source_mem_nhds (I := I) y] with z hz hzx hzy
    rw [hdet z ⟨hzx, hzy⟩, ite_eq_left hb]
    rcases (ha z hzy).lt_or_gt with ha' | ha'
    · rw [ite_eq_right (not_lt.2 ha'.le), ite_eq_right (not_lt.2 (mul_neg_of_neg_of_pos ha' hz).le)]
    · rw [ite_eq_left ha', ite_eq_left (mul_pos ha' hz)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The twisted `d` of an odd form is odd. -/
lemma DifferentialForm.twistedExtDeriv_neg [IsManifold I 1 M] {k : ℕ}
    {η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hη : ∀ x o, η x (-o) = -η x o) (x : M) (o : Orientation ℝ E (Fin n)) :
    DifferentialForm.twistedExtDeriv I η x (-o) = -DifferentialForm.twistedExtDeriv I η x o := by
  rw [DifferentialForm.twistedExtDeriv, DifferentialForm.twistedExtDeriv,
    ← DifferentialForm.extDeriv_neg]
  congr 1
  funext y
  by_cases hc : 0 < (tangentCoordChange I x y y).det <;>
    simp only [Pi.neg_apply, hc, ↓reduceIte, hη, neg_neg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- In a chart domain, the twisted `d` is `d` of the ordinary form read by carrying one
orientation from the chart centre (Bourbaki, *Variétés* 10.3.4): the carried orientations agree
near each point of the chart domain. -/
lemma DifferentialForm.twistedExtDeriv_ite_eq_extDeriv [IsManifold I 1 M] {k : ℕ}
    (η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x)
    {x y : M} (hy : y ∈ (extChartAt I x).source) (o : Orientation ℝ E (Fin n)) :
    DifferentialForm.twistedExtDeriv I η y
        (if 0 < (tangentCoordChange I x y y).det then o else -o) =
      DifferentialForm.extDeriv I
        (fun z ↦ η z (if 0 < (tangentCoordChange I x z z).det then o else -o)) y :=
  DifferentialForm.extDeriv_congr_of_eventuallyEq I
    ((Manifold.eventually_ite_det_tangentCoordChange I hy o).mono fun z hz ↦ by rw [hz])

omit [MeasurableSpace E] [BorelSpace E] in
/-- In a chart, the density of a twisted exterior derivative is the ordinary derivative of
the carried orientation reading, multiplied by that orientation's sign on the model basis. -/
lemma DifferentialForm.chartDensity_twistedExtDeriv [IsManifold I 1 M] {k : ℕ}
    [Fact (finrank ℝ E = k + 1)]
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o)
    (o : M → Orientation ℝ E (Fin (k + 1))) (x₀ : M)
    (o₀ : Orientation ℝ E (Fin (k + 1))) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    Manifold.chartDensity I (DifferentialForm.orientedDensity I o
      (fun x ↦ DifferentialForm.twistedExtDeriv I η x (o x))) x₀ z =
    o₀.frameSign ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)) •
      DifferentialForm.chartRepr I (DifferentialForm.extDeriv I (fun x ↦
        η x (if 0 < (tangentCoordChange I x₀ x x).det then o₀ else -o₀))) x₀ z
          ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)) := by
  rw [DifferentialForm.orientedDensity_eq_of_odd I
    (DifferentialForm.twistedExtDeriv_neg I hodd) o
    (fun x ↦ if 0 < (tangentCoordChange I x₀ x x).det then o₀ else -o₀)]
  simp only [Manifold.chartDensity, DifferentialForm.orientedDensity_apply,
    DifferentialForm.twistedExtDeriv_ite_eq_extDeriv I η ((extChartAt I x₀).map_target hz),
    DifferentialForm.chartRepr_apply_eq I _ x₀ hz, DifferentialForm.coord_self]
  exact congrArg (· • _) (Orientation.frameSign_ite_comp o₀
    (Manifold.det_tangentCoordChange_ne_zero I
      ⟨(extChartAt I x₀).map_target hz, mem_extChartAt_source _⟩) _)

/-- The twisted `d` of a `C¹` twisted form is locally integrable in the chart at `x`: if the
ordinary form read by carrying `o₀` from the chart at `x` is `C¹` at `x`, then on a neighbourhood
of `x` the chart density of `orientedDensity o (d η · (o ·))` is, for every orientation field
`o`, the continuous `o₀.frameSign e • (d ω)(e)` on a compact piece of the model range. -/
lemma DifferentialForm.exists_integrableOn_chartDensity_twistedExtDeriv [IsManifold I 2 M]
    {k : ℕ} [Fact (finrank ℝ E = k + 1)]
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {x : M} {o₀ : Orientation ℝ E (Fin (k + 1))}
    (hη : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o₀ else -o₀))) x)
    (o : M → Orientation ℝ E (Fin (k + 1))) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ (extChartAt I x).source ∧
      IntegrableOn (Manifold.chartDensity I (DifferentialForm.orientedDensity I o fun y ↦
        DifferentialForm.twistedExtDeriv I η y (o y)) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar := by
  have : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le minSmoothness_of_isRCLikeNormedField.le
  have h2 := (DifferentialForm.contDiffWithinAt_chartRepr I hη).eventually (by simp)
  rw [insert_eq_of_mem (extChartAt_target_subset_range x (mem_extChartAt_target x))] at h2
  have hG : ∀ᶠ w in 𝓝[range I] extChartAt I x x, ContinuousWithinAt
      (DifferentialForm.chartRepr I (DifferentialForm.extDeriv I fun y ↦
        η y (if 0 < (tangentCoordChange I x y y).det then o₀ else -o₀)) x) (range I) w := by
    filter_upwards [eventually_eventually_nhdsWithin.2
      (DifferentialForm.chartRepr_extDeriv_eventuallyEq I hη), h2, self_mem_nhdsWithin]
      with w hw1 hw2 hw3
    exact ContinuousWithinAt.congr_of_eventuallyEq (f := DifferentialForm.extDerivChart I
      (fun y ↦ η y (if 0 < (tangentCoordChange I x y y).det then o₀ else -o₀)) x)
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E W).continuous.continuousAt
        |>.comp_continuousWithinAt
          (hw2.fderivWithin_right (m := 0) I.uniqueDiffOn (by norm_num) hw3).continuousWithinAt)
      hw1
      (hw1.self_of_nhdsWithin hw3)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 (hG.and (extChartAt_target_mem_nhdsWithin x))
  have hsub : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹'
      ((extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) (ε / 2)) ⊆
        closedBall (extChartAt I x x) (ε / 2) ∩ range I := fun w hw ↦
    ⟨ball_subset_closedBall ((extChartAt I x).right_inv hw.1 ▸ hw.2.2),
      extChartAt_target_subset_range x hw.1⟩
  have hodd' : (DifferentialForm.orientedDensity I o fun y ↦
      DifferentialForm.twistedExtDeriv I η y (o y)) =
      DifferentialForm.orientedDensity I
        (fun y ↦ if 0 < (tangentCoordChange I x y y).det then o₀ else -o₀) fun y ↦
          DifferentialForm.twistedExtDeriv I η y
            (if 0 < (tangentCoordChange I x y y).det then o₀ else -o₀) :=
    DifferentialForm.orientedDensity_eq_of_odd I (DifferentialForm.twistedExtDeriv_neg I hodd) _ _
  refine ⟨(extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) (ε / 2),
    isOpen_extChartAt_preimage' x isOpen_ball,
    ⟨mem_extChartAt_source x, mem_ball_self (half_pos hε)⟩, inter_subset_left, ?_⟩
  refine ((ContinuousOn.integrableOn_compact ((isCompact_closedBall _ _).inter_right
    I.isClosed_range) fun w hw ↦ ((continuous_eval_const
      ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1))).continuousAt
        |>.comp_continuousWithinAt
          ((hεs ⟨closedBall_subset_ball (half_lt_self hε) hw.1, hw.2⟩).1.mono
            inter_subset_right)).const_smul
      (o₀.frameSign ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)))).mono_set
    hsub).congr_fun (fun w hw ↦ ?_)
    ((isOpen_extChartAt_preimage' x isOpen_ball).measurableSet_extChartAt_target_inter I x)
  rw [hodd']
  simp only [Manifold.chartDensity, DifferentialForm.orientedDensity_apply, Pi.smul_apply,
    Function.comp_apply, DifferentialForm.twistedExtDeriv_ite_eq_extDeriv I η hw.2.1,
    DifferentialForm.chartRepr_apply_eq I _ x hw.1, DifferentialForm.coord_self]
  exact congrArg (· • _) (Orientation.frameSign_ite_comp o₀
    (Manifold.det_tangentCoordChange_ne_zero I ⟨hw.2.1, mem_extChartAt_source _⟩) _).symm

/-- A top form continuous at `x` is locally integrable in the chart at `x`, against an orientation
carried from `x`: on a neighbourhood of `x` the chart density of `orientedDensity o τ` is the
continuous `(o x).frameSign e • τ(e)` on a compact piece of the model range. -/
lemma DifferentialForm.exists_integrableOn_chartDensity_of_contMDiffAt [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {τ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Trivial M W x}
    {x : M} (hτ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] W)) 0
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] W) y (τ y)) x)
    {o : M → Orientation ℝ E (Fin n)}
    (ho : ∀ᶠ y in 𝓝 x, (if 0 < (tangentCoordChange I x y y).det then o x else -o x) = o y) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ (extChartAt I x).source ∧
      IntegrableOn (Manifold.chartDensity I (DifferentialForm.orientedDensity I o τ) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  have h2 := (DifferentialForm.contDiffWithinAt_chartRepr I hτ).eventually (by simp)
  rw [insert_eq_of_mem (extChartAt_target_subset_range x (mem_extChartAt_target x))] at h2
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 (h2.and (extChartAt_target_mem_nhdsWithin x))
  obtain ⟨S, hS, hSo, hSx⟩ := eventually_nhds_iff.1 ho
  have hV : IsOpen ((extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) (ε / 2) ∩
      S) := (isOpen_extChartAt_preimage' x isOpen_ball).inter hSo
  have hsub : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹'
      ((extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) (ε / 2) ∩ S) ⊆
        closedBall (extChartAt I x x) (ε / 2) ∩ range I := fun w hw ↦
    ⟨ball_subset_closedBall ((extChartAt I x).right_inv hw.1 ▸ hw.2.1.2),
      extChartAt_target_subset_range x hw.1⟩
  refine ⟨_, hV, ⟨⟨mem_extChartAt_source x, mem_ball_self (half_pos hε)⟩, hSx⟩,
    inter_subset_left.trans inter_subset_left, ?_⟩
  refine ((ContinuousOn.integrableOn_compact ((isCompact_closedBall _ _).inter_right
    I.isClosed_range) fun w hw ↦ ((continuous_eval_const
      ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))).continuousAt
        |>.comp_continuousWithinAt
          ((hεs ⟨closedBall_subset_ball (half_lt_self hε) hw.1, hw.2⟩).1.continuousWithinAt.mono
            inter_subset_right)).const_smul
      ((o x).frameSign ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))).mono_set
    hsub).congr_fun (fun w hw ↦ ?_) (hV.measurableSet_extChartAt_target_inter I x)
  simp only [Manifold.chartDensity, DifferentialForm.orientedDensity_apply, Pi.smul_apply,
    Function.comp_apply, ← hS _ hw.2.2, DifferentialForm.chartRepr_apply_eq I _ x hw.1,
    DifferentialForm.coord_self]
  exact congrArg (· • _) (Orientation.frameSign_ite_comp (o x)
    (Manifold.det_tangentCoordChange_ne_zero I ⟨hw.2.1.1, mem_extChartAt_source _⟩) _).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a form field `C^m` at `x`, any `m`, the chart representative at `x`, composed with the
chart, is continuous at `x`. -/
lemma DifferentialForm.continuousAt_chartRepr_extChartAt [IsManifold I 1 M] {k : ℕ}
    {m : WithTop ℕ∞} {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) y (σ y)) x) :
    ContinuousAt (DifferentialForm.chartRepr I σ x ∘ extChartAt I x) x :=
  (continuousWithinAt_univ _ _).1 (((DifferentialForm.contDiffWithinAt_chartRepr I
    hσ).continuousWithinAt).comp (continuousAt_extChartAt (I := I) x).continuousWithinAt
      fun y _ ↦ by rw [extChartAt_coe]; exact mem_range_self _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The chart representative at `x`, at the chart image of `y`, on a frame `v`, is the form at `y`
on the frame carried from the chart at `x`. -/
lemma DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange [IsManifold I 1 M] {k : ℕ}
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x) {x y : M}
    (hy : y ∈ (extChartAt I x).source) (v : Fin k → E) :
    DifferentialForm.chartRepr I σ x (extChartAt I x y) v =
      σ y (fun i ↦ tangentCoordChange I x y y (v i)) := by
  simp only [DifferentialForm.chartRepr_apply_eq I σ x ((extChartAt I x).map_source hy),
    (extChartAt I x).left_inv hy, DifferentialForm.coord_self]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- A twisted form vanishing off `K` vanishes at every point not interior to `K` where it is
`C^m`, any `m`: there the chart reading is a limit of zeros. -/
lemma DifferentialForm.eq_zero_of_notMem_interior [IsManifold I 1 M] {k : ℕ}
    [Fact (finrank ℝ E = k + 1)] {m : WithTop ℕ∞}
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {K : Set M} (hηK : ∀ x ∉ K, η x = 0) {x : M}
    {o : Orientation ℝ E (Fin (k + 1))}
    (hη : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    (hx : x ∉ interior K) : η x = 0 := by
  have hfreq : ∃ᶠ y in 𝓝 x, (DifferentialForm.chartRepr I (fun y ↦
      η y (if 0 < (tangentCoordChange I x y y).det then o else -o)) x ∘ extChartAt I x) y ∈
        ({0} : Set (E [⋀^Fin k]→L[ℝ] W)) := by
    refine ((mem_closure_iff_frequently.1 (by rw [closure_compl]; exact hx :
      x ∈ closure Kᶜ)).and_eventually (extChartAt_source_mem_nhds (I := I) x)).mono
        fun y ⟨hy, hys⟩ ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [comp_apply, DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange I _ hys,
      hηK y hy]
    rfl
  have h0 := mem_singleton_iff.1 (isClosed_singleton.mem_of_frequently_of_tendsto hfreq
    (DifferentialForm.continuousAt_chartRepr_extChartAt I hη))
  have hid : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
  have hT : tangentCoordChange I x x x = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v ↦ tangentCoordChange_self (mem_extChartAt_source x)
  have hdet : 0 < (tangentCoordChange I x x x).det := by
    rw [hT, hid]
    exact one_pos
  have hox : η x o = 0 :=
    (congrArg (η x) (ite_eq_left hdet).symm).trans ((DifferentialForm.coord_self I (fun y ↦
      η y (if 0 < (tangentCoordChange I x y y).det then o else -o)) x).symm.trans
        ((DifferentialForm.chartRepr_extChartAt I _ (mem_extChartAt_source x)).symm.trans h0))
  funext o'
  rcases o'.eq_or_eq_neg o ((Fintype.card_fin (k + 1)).trans
    (Fact.out : finrank ℝ E = k + 1).symm) with h | h
  · rw [h, hox]
    rfl
  · rw [h, hodd, hox, neg_zero]
    rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The twisted exterior derivative vanishes outside the interior of a closed supporting set
where its orientation reading is `C¹`; class `2` gives continuity of that derivative. -/
lemma DifferentialForm.twistedExtDeriv_eq_zero_of_notMem_interior [IsManifold I 2 M] {k : ℕ}
    {η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    {K : Set M} (hK : IsClosed K) (hηK : ∀ y ∉ K, η y = 0) {x : M}
    {o : Orientation ℝ E (Fin n)}
    (hη : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    (hx : x ∉ interior K) : DifferentialForm.twistedExtDeriv I η x o = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := 2) (by simp)
  exact DifferentialForm.extDeriv_eq_zero_of_notMem_interior I hK
    (fun y hy ↦ congrFun (hηK y hy) _) hη hx

omit [MeasurableSpace E] [BorelSpace E] in
/-- If a twisted form, carried from the chart at `y₀`, is `C^m` at a point `y₀` of the chart
domain at `x`, any `m`, then carried from the chart at `x` and evaluated on a frame continuous at
`y₀` read in that chart, it is continuous at `y₀`. -/
lemma DifferentialForm.continuousAt_apply_tangentCoordChange [IsManifold I 1 M] {k : ℕ}
    [Fact (finrank ℝ E = k + 1)] {m : WithTop ℕ∞}
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {x y₀ : M} (hy₀ : y₀ ∈ (extChartAt I x).source)
    {o' : Orientation ℝ E (Fin (k + 1))}
    (hη : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I y₀ y y).det then o' else -o')))
        y₀)
    (o : Orientation ℝ E (Fin (k + 1))) {w : M → Fin k → E} (hw : ContinuousAt w y₀) :
    ContinuousAt (fun y ↦ (η y (if 0 < (tangentCoordChange I x y y).det then o else -o)
      (fun i ↦ tangentCoordChange I x y y (w y i)) : W)) y₀ := by
  have hw' : ContinuousAt (fun y i ↦ tangentCoordChange I x y₀ y (w y i)) y₀ :=
    continuousAt_pi.2 fun i ↦ ((continuousOn_tangentCoordChange (I := I) x y₀).continuousAt
      (inter_mem (extChartAt_source_mem_nhds' hy₀) (extChartAt_source_mem_nhds y₀))).clm_apply
        ((continuous_apply i).continuousAt.comp hw)
  have hR : ContinuousAt (fun y ↦ (DifferentialForm.chartRepr I (fun y ↦
      η y (if 0 < (tangentCoordChange I y₀ y y).det then o' else -o')) y₀ ∘ extChartAt I y₀) y
        (fun i ↦ tangentCoordChange I x y₀ y (w y i))) y₀ :=
    continuous_eval.continuousAt.comp
      ((DifferentialForm.continuousAt_chartRepr_extChartAt I hη).prodMk hw')
  have hev : ∀ᶠ y in 𝓝 y₀, ((if 0 < (tangentCoordChange I y₀ y y).det then
      (if 0 < (tangentCoordChange I x y₀ y₀).det then o else -o) else
      -(if 0 < (tangentCoordChange I x y₀ y₀).det then o else -o)) =
        if 0 < (tangentCoordChange I x y y).det then o else -o) ∧
      y ∈ (extChartAt I x).source ∧ y ∈ (extChartAt I y₀).source :=
    Filter.Eventually.and (Manifold.eventually_ite_det_tangentCoordChange I hy₀ o)
      (Filter.Eventually.and (extChartAt_source_mem_nhds' hy₀) (extChartAt_source_mem_nhds y₀))
  have hval : ∀ᶠ y in 𝓝 y₀, (fun i ↦ tangentCoordChange I x y y (w y i)) =
      fun i ↦ tangentCoordChange I y₀ y y (tangentCoordChange I x y₀ y (w y i)) :=
    hev.mono fun y ⟨_, hyx, hyy⟩ ↦ funext fun i ↦
      (tangentCoordChange_comp ⟨⟨hyx, hyy⟩, mem_extChartAt_source y⟩).symm
  rcases (if 0 < (tangentCoordChange I x y₀ y₀).det then o else -o).eq_or_eq_neg o'
    ((Fintype.card_fin (k + 1)).trans (Fact.out : finrank ℝ E = k + 1).symm) with h | h
  · refine hR.congr_of_eventuallyEq ((hev.and hval).mono fun y ⟨⟨hy1, _, hyy⟩, hy2⟩ ↦
      (congrArg (fun v ↦ (η y (if 0 < (tangentCoordChange I x y y).det then o else -o) v : W))
        hy2).trans ((congrArg (fun X ↦ (η y X (fun i ↦ tangentCoordChange I y₀ y y
          (tangentCoordChange I x y₀ y (w y i))) : W)) ?_).symm.trans
            (DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange I (fun y ↦
              η y (if 0 < (tangentCoordChange I y₀ y y).det then o' else -o')) hyy _).symm))
    rw [← hy1, h]
  · refine hR.neg.congr_of_eventuallyEq ((hev.and hval).mono fun y ⟨⟨hy1, _, hyy⟩, hy2⟩ ↦
      (congrArg (fun v ↦ (η y (if 0 < (tangentCoordChange I x y y).det then o else -o) v : W))
        hy2).trans ((neg_neg _).symm.trans (congrArg Neg.neg
          ((congrArg (fun T ↦ (T (fun i ↦ tangentCoordChange I y₀ y y
            (tangentCoordChange I x y₀ y (w y i))) : W)) (hodd y _).symm).trans
          ((congrArg (fun X ↦ (η y X (fun i ↦ tangentCoordChange I y₀ y y
            (tangentCoordChange I x y₀ y (w y i))) : W))
            (?_ : -(if 0 < (tangentCoordChange I x y y).det then o else -o) =
              (if 0 < (tangentCoordChange I y₀ y y).det then o' else -o'))).trans
            (DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange I (fun y ↦
              η y (if 0 < (tangentCoordChange I y₀ y y).det then o' else -o')) hyy _).symm)))))
    rw [← hy1, h]
    split_ifs
    exacts [neg_neg o', neg_neg (-o')]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A twisted form read through the inverse chart derivative of a map into the model is
continuous at a point where the form is `C^m`, any `m`, and the map has invertible chart
derivative continuous within the model range. -/
lemma DifferentialForm.continuousAt_smul_apply_inverse_fderivWithin [IsManifold I 1 M] {k : ℕ}
    [Fact (finrank ℝ E = k + 1)] {m : WithTop ℕ∞}
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {x y₀ : M} (hy₀ : y₀ ∈ (extChartAt I x).source)
    {o' : Orientation ℝ E (Fin (k + 1))}
    (hη : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I y₀ y y).det then o' else -o')))
        y₀) {φ : M → E}
    (hD : (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x y₀)).IsInvertible)
    (hDc : ContinuousWithinAt (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)) (range I)
      (extChartAt I x y₀)) (o : Orientation ℝ E (Fin (k + 1))) (r : ℝ) (v : Fin k → E) :
    ContinuousAt (fun y ↦ ((SignType.sign (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x y)).det : ℝ) * r) • (η y (if 0 < (tangentCoordChange I x y y).det then o
        else -o) (fun i ↦ tangentCoordChange I x y y ((fderivWithin ℝ (φ ∘ (extChartAt I x).symm)
          (range I) (extChartAt I x y)).inverse (v i))) : W)) y₀ := by
  have hext : Tendsto (extChartAt I x) (𝓝 y₀) (𝓝[range I] (extChartAt I x y₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt' hy₀, Eventually.of_forall fun y ↦ by
      rw [extChartAt_coe]; exact mem_range_self _⟩
  have hDy : ContinuousAt (fun y ↦ fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x y)) y₀ := hDc.tendsto.comp hext
  obtain ⟨D₀, hD₀⟩ := hD
  have hinv0 : ContinuousAt (ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
      (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x y₀)) := by
    rw [← hD₀, ← ContinuousLinearMap.ringInverse_eq_inverse]
    exact NormedRing.inverse_continuousAt D₀.toUnit
  have hne : (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x y₀)).det ≠ 0 := by
    rw [← hD₀]
    exact (LinearEquiv.isUnit_det' D₀.toLinearEquiv).ne_zero
  have hdetc : ContinuousAt (fun y ↦ (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x y)).det) y₀ := ContinuousLinearMap.continuous_det.continuousAt.comp hDy
  have hsgn : ContinuousAt (fun y ↦ (SignType.sign (fderivWithin ℝ (φ ∘ (extChartAt I x).symm)
      (range I) (extChartAt I x y)).det : ℝ)) y₀ :=
    (continuous_of_discreteTopology (f := fun s : SignType ↦ (s : ℝ))).continuousAt.comp
      (f := fun y ↦ SignType.sign (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
        (extChartAt I x y)).det)
      ((continuousAt_sign_of_ne_zero hne).comp (f := fun y ↦ (fderivWithin ℝ
        (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x y)).det) hdetc)
  have hinvc : ContinuousAt (fun y ↦ (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x y)).inverse) y₀ := hinv0.comp (f := fun y ↦ fderivWithin ℝ
    (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x y)) hDy
  exact (hsgn.mul continuousAt_const).smul
    (DifferentialForm.continuousAt_apply_tangentCoordChange I hodd hy₀ hη o
      (continuousAt_pi.2 fun i ↦ hinvc.clm_apply continuousAt_const))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `φ : M → E`, `C¹` at `y` with `det (dφ y) ≠ 0`, transporting `o` by the sign of
`det (dφ y)` and then along the chart transition from `y` to a nearby `z` is transporting it by the
sign of `det (dφ z)`. -/
lemma Manifold.eventually_ite_det_mfderiv [IsManifold I 1 M] {φ : M → E} {y : M}
    (hφ : ContMDiffAt I 𝓘(ℝ, E) 1 φ y) (hd : (mfderiv I 𝓘(ℝ, E) φ y).det ≠ 0)
    (o : Orientation ℝ E (Fin n)) :
    ∀ᶠ z in 𝓝 y, (if 0 < (tangentCoordChange I y z z).det then
        (if 0 < (mfderiv I 𝓘(ℝ, E) φ y).det then o else -o) else
        -(if 0 < (mfderiv I 𝓘(ℝ, E) φ y).det then o else -o)) =
      if 0 < (mfderiv I 𝓘(ℝ, E) φ z).det then o else -o := by
  set D : M → E →L[ℝ] E := fun z ↦
    fderivWithin ℝ (φ ∘ (extChartAt I y).symm) (range I) (extChartAt I y z) with hDdef
  have hnear : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, E) 1 φ z :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hφ
  have hrange : ∀ p, extChartAt I y p ∈ range I := fun p ↦ by
    rw [extChartAt_coe]
    exact mem_range_self _
  have hdet : ∀ z ∈ (extChartAt I y).source, MDifferentiableAt I 𝓘(ℝ, E) φ z →
      (D z).det = (mfderiv I 𝓘(ℝ, E) φ z).det * (tangentCoordChange I y z z).det :=
    fun z hz hφz ↦ by
      obtain ⟨A, hA⟩ : ∃ A : E →L[ℝ] E, A = mfderiv I 𝓘(ℝ, E) φ z := ⟨_, rfl⟩
      rw [(ContinuousLinearMap.ext fun w ↦ by
        rw [ContinuousLinearMap.comp_apply, hA]
        exact (Manifold.mfderiv_tangentCoordChange_eq_fderivWithin I hz hφz w).symm :
          D z = A.comp (tangentCoordChange I y z z)), ← hA]
      exact LinearMap.det_comp _ _
  have hDy : D y = mfderiv I 𝓘(ℝ, E) φ y := ContinuousLinearMap.ext fun w ↦
    (Manifold.mfderiv_tangentCoordChange_eq_fderivWithin I (mem_extChartAt_source y)
      (hφ.mdifferentiableAt one_ne_zero) w).symm.trans
      (congrArg (mfderiv I 𝓘(ℝ, E) φ y) (tangentCoordChange_self (I := I)
        (mem_extChartAt_source y) : tangentCoordChange I y y y w = w))
  have hcd : ContDiffWithinAt ℝ 1 (φ ∘ (extChartAt I y).symm) (range I) (extChartAt I y y) := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] using
      ((contMDiffAt_iff_of_mem_source (mem_chart_source H y) (by rw [chartAt_self_eq]; trivial :
        φ y ∈ (chartAt E (φ y)).source)).1 hφ).2
  have hc : ContinuousAt (fun z ↦ (D z).det) y :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hcd.fderivWithin_right (m := 0) I.uniqueDiffOn (by simp) (hrange y)).continuousWithinAt
        |>.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt y,
          Eventually.of_forall hrange⟩))
  have ht : ∀ z ∈ (extChartAt I y).source, (tangentCoordChange I y z z).det ≠ 0 := fun z hz ↦
    Manifold.det_tangentCoordChange_ne_zero I ⟨hz, mem_extChartAt_source z⟩
  rcases hd.lt_or_gt with ha | ha
  · filter_upwards [hc.eventually (gt_mem_nhds (by rw [hDy]; exact ha : (D y).det < 0)), hnear,
      extChartAt_source_mem_nhds (I := I) y] with z hz hφz hzs
    rw [hdet z hzs (hφz.mdifferentiableAt one_ne_zero)] at hz
    rw [ite_eq_right (not_lt.2 ha.le)]
    rcases (ht z hzs).lt_or_gt with ht' | ht'
    · rw [ite_eq_right (not_lt.2 ht'.le), neg_neg o, ite_eq_left (by nlinarith)]
    · rw [ite_eq_left ht', ite_eq_right (not_lt.2 (by nlinarith))]
  · filter_upwards [hc.eventually (lt_mem_nhds (by rw [hDy]; exact ha : 0 < (D y).det)), hnear,
      extChartAt_source_mem_nhds (I := I) y] with z hz hφz hzs
    rw [hdet z hzs (hφz.mdifferentiableAt one_ne_zero)] at hz
    rw [ite_eq_left ha]
    rcases (ht z hzs).lt_or_gt with ht' | ht'
    · rw [ite_eq_right (not_lt.2 ht'.le), ite_eq_right (not_lt.2 (by nlinarith))]
    · rw [ite_eq_left ht', ite_eq_left (by nlinarith)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `φ : M → E` of class `C^p` at `x` with invertible derivative there and a form `τ` of
class `C^m`, `m + 1 ≤ p`, the form `y ↦ τ y ∘ (dφ y)⁻¹` is `C^m` at `x`: the pushforward of a form
along a local diffeomorphism, read at its source. -/
lemma DifferentialForm.contMDiffAt_compContinuousLinearMap_inverse_mfderiv [IsManifold I 1 M]
    [CompleteSpace E] {k : ℕ} {m p : ℕ∞ω}
    (hm : m ≤ ∞) (hmp : m + 1 ≤ p) {φ : M → E} {x : M} (hφ : ContMDiffAt I 𝓘(ℝ, E) p φ x)
    (hd : (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible)
    {τ : Π y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M W y}
    (hτ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) y (τ y)) x) :
    ContMDiffAt (M' := E [⋀^Fin k]→L[ℝ] W) I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W) m
      (fun y ↦ (τ y).compContinuousLinearMap (mfderiv I 𝓘(ℝ, E) φ y).inverse) x := by
  have h1p : 1 ≤ p := le_add_self.trans hmp
  have hrange : ∀ q, extChartAt I x q ∈ range I := fun q ↦ by
    rw [extChartAt_coe]
    exact mem_range_self _
  set D : E → E →L[ℝ] E := fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I) with hDdef
  have hcd : ContDiffWithinAt ℝ p (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] using
      (contMDiffAt_iff.1 hφ).2
  have hD : ContDiffWithinAt ℝ m D (range I) (extChartAt I x x) :=
    hcd.fderivWithin_right I.uniqueDiffOn hmp (hrange x)
  have hnear : ∀ᶠ q in 𝓝 x, ContMDiffAt I 𝓘(ℝ, E) 1 φ q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hφ.of_le h1p)
  have hcomp : ∀ q ∈ (extChartAt I x).source, MDifferentiableAt I 𝓘(ℝ, E) φ q →
      ∀ A : E →L[ℝ] E, A = mfderiv I 𝓘(ℝ, E) φ q →
        D (extChartAt I x q) = A.comp (tangentCoordChange I x q q) :=
    fun q hq hφq A hA ↦ ContinuousLinearMap.ext fun w ↦ by
      rw [ContinuousLinearMap.comp_apply, hA]
      exact (Manifold.mfderiv_tangentCoordChange_eq_fderivWithin I hq hφq w).symm
  have hDx : D (extChartAt I x x) = mfderiv I 𝓘(ℝ, E) φ x := ContinuousLinearMap.ext fun w ↦
    (Manifold.mfderiv_tangentCoordChange_eq_fderivWithin I (mem_extChartAt_source x)
      ((hφ.of_le h1p).mdifferentiableAt one_ne_zero) w).symm.trans
      (congrArg (mfderiv I 𝓘(ℝ, E) φ x) (tangentCoordChange_self (I := I)
        (mem_extChartAt_source x) : tangentCoordChange I x x x w = w))
  obtain ⟨e, he⟩ : ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = mfderiv I 𝓘(ℝ, E) φ x := hd
  have hinv : ContDiffAt ℝ m ContinuousLinearMap.inverse (D (extChartAt I x x)) := by
    rw [hDx, ← he]
    exact contDiffAt_map_inverse e
  have hG : ContDiffWithinAt ℝ m (fun w ↦
      (DifferentialForm.chartRepr I τ x w).compContinuousLinearMap (D w).inverse) (range I)
      (extChartAt I x x) :=
    (((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin k)
      (E := E) (F := E) (G := W) (n := ⊤)).of_le hm).contDiffAt.comp_contDiffWithinAt
        (extChartAt I x x) (hinv.comp_contDiffWithinAt (extChartAt I x x) hD)).clm_apply
      (DifferentialForm.contDiffWithinAt_chartRepr I hτ)
  have hGc : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W) m (fun q ↦
      (DifferentialForm.chartRepr I τ x (extChartAt I x q)).compContinuousLinearMap
        (D (extChartAt I x q)).inverse) x :=
    (contMDiffWithinAt_univ.1 ((contMDiffWithinAt_iff_contDiffWithinAt.2 hG).comp x
      (contMDiffAt_extChartAt (n := m)).contMDiffWithinAt fun q _ ↦ hrange q))
  refine hGc.congr_of_eventuallyEq ?_
  filter_upwards [hnear, extChartAt_source_mem_nhds (I := I) x] with q hφq hq
  obtain ⟨A, hA⟩ : ∃ A : E →L[ℝ] E, A = mfderiv I 𝓘(ℝ, E) φ q := ⟨_, rfl⟩
  have hT := Manifold.isInvertible_tangentCoordChange I ⟨hq, mem_extChartAt_source q⟩
  rw [DifferentialForm.chartRepr_extChartAt I τ hq,
    DifferentialForm.coord_coordChange I τ (by rwa [← extChartAt_source (I := I)]),
    DifferentialForm.coord_self, hcomp q hq (hφq.mdifferentiableAt one_ne_zero) A hA,
    hT.inverse_comp_of_right]
  subst hA
  exact ContinuousAlternatingMap.ext fun v ↦
    congrArg (τ q) (funext fun i ↦ (hT.self_apply_inverse _).symm)

omit [MeasurableSpace E] [BorelSpace E] in
/-- For `η` odd, the ordinary form read by carrying `o'` from the chart at `x` is `±` the one
carried from `o`, so it has the same regularity at `x`. -/
lemma DifferentialForm.contMDiffAt_ite_det_of_odd [IsManifold I 1 M] {k : ℕ}
    [Fact (finrank ℝ E = n)] {m : ℕ∞ω}
    {η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {x : M} {o : Orientation ℝ E (Fin n)}
    (h : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    (o' : Orientation ℝ E (Fin n)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o' else -o')))
      x := by
  rcases o'.eq_or_eq_neg o ((Fintype.card_fin n).trans (Fact.out : finrank ℝ E = n).symm)
    with rfl | rfl
  · exact h
  · refine h.neg_section.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
      congrArg (TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) y) ?_)
    by_cases hc : 0 < (tangentCoordChange I x y y).det
    · simp only [Pi.neg_apply, ite_eq_left hc, hodd]
    · simp only [Pi.neg_apply, ite_eq_right hc, neg_neg, hodd]

end Twisted
