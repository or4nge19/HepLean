/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Separation.HausdorffSubspace
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.DensityLocal
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.OpenSubset
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Stokes

/-!
# The Stokes formula

Let `A` be a locally polyhedral subset of a real manifold `M` with corners and `K` a closed set
with `A ∩ K` compact.

## i. Overview

For a `C¹` twisted `k`-form `η` vanishing off `K`, the integral of `d η` over
`A` equals the integral of `η` over the regular boundary `∂A`, read along any injective `C¹`
parametrization `f` of `∂A ∩ K` that is outward-first (Bourbaki, *Variétés* 11.3.4). For an
ordinary form on an oriented manifold this is `∫_A dσ = ∫_{∂A} σ` (11.2.3 (ii)), and for a
compactly supported form on a manifold without boundary it is `∫_M dσ = 0`.

The versions in `Stokes.lean` assume `T2Space M`. Here Hausdorffness, and the orientation, are
asked only of an open neighbourhood `U` of `A ∩ K`.

**Implementation notes**

Each statement is reduced to its `T2Space` form in `Stokes.lean`: `U` and an open `V ⊇ f ⁻¹' K`
mapped into `U` are manifolds, every hypothesis restricts to them (`OpenSubset.lean`), and both
integrals come back by locality of the density integral (`Manifold.densityIntegral_subtype`).
No countability is asked of `M` or of the parameter space of `f`.

Bourbaki takes `M` Hausdorff and without boundary, `A` locally polyhedral at every point, the form
`C¹` on all of `M` and, in 11.2.3 (ii), `M` oriented. Here `M` may have corners, `T2Space` and the
orientation are asked only of an open `U ⊇ A ∩ K`, `A` need only be polyhedral off an `H^k`-null
set, the form need only be `C¹` at the points of `A ∩ K`, the boundary side is integrable for `M`
of class `C¹`, and the boundary integral is read along any injective `C¹` parametrization of
`∂A ∩ K` up to an `H^k`-null set. Hausdorffness of `U` cannot be dropped: the branching line, two
copies of `ℝ` glued along `(-∞, 0)`, carries a compactly supported smooth `0`-form with
`∫ dσ ≠ 0` (`DifferentialForm.HausdorffWitness.not_t2Space_univ` in `tests/Counterexamples`).

## ii. Key results

* `DifferentialForm.densityIntegral_ofTwisted_twistedExtDeriv_eq_densityIntegral_pullback`
  uses intrinsic densities on both sides, with no pointwise choices of orientation.
* `DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback`: the Stokes
  formula for a twisted form, `A` polyhedral off a set `Z` whose chart images are `H^k`-null;
  `DifferentialForm.densityIntegral_twistedExtDeriv_eq_of_hausdorffMeasure_null`, the case
  `Z = ∅`, where the boundary side is integrable
  (`DifferentialForm.densityIntegrable_pullback_of_regularBoundary`).
* `DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback`: the Stokes formula for
  an ordinary form, with a tangent bundle orientation on the open submanifold `U`.
* `DifferentialForm.densityIntegral_extDeriv_eq_zero`: `∫_M dσ = 0` for a compactly supported
  `C¹` form on a manifold without boundary.
* `DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback_of_linearIndependent`:
  the Stokes formula on a region cut by finitely many constraints, transverse off `Z`;
  `DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback_of_sublevel`, on a pièce
  `{g ≤ 0}` (11.2.3).
* `DifferentialForm.densityIntegrable_pullback_and_eq_of_subset_extChartAt_source`: the formula
  when `K` lies in one chart domain, with no separation hypothesis.

## iii. Table of contents

- A. The Stokes formula

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 11.2.3 and
  11.3.4.
-/

/-!
## A. The Stokes formula
-/

@[expose] public section

open Bundle Set Filter Metric Module Function MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology NNReal

noncomputable section

section RegularBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E₀] [BorelSpace E₀]
  [IsManifold I 1 M] [IsManifold I₀ 1 M₀] in
/-- At a regular boundary point an outward-first reading of a twisted form gives the
intrinsic pullback density in every orientation. Outside the support both readings vanish. -/
lemma DifferentialForm.ofTwisted_pullback_eq_of_outward
    {A K : Set M} {f : M₀ → M} {y : M₀}
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ o, η (f y) (-o) = -η (f y) o) (hηK : f y ∉ K → η (f y) = 0)
    (hfr : f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    {ĩ : Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hdir : f y ∈ K → ∀ ξ (u : E) (w : Fin k → E₀),
      (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
        extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
      ξ.frameSign w = (ĩ ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    (o : Orientation ℝ E₀ (Fin k)) :
    Module.Density.ofTwisted (V := TangentSpace I₀ y) (W := W)
        (fun ξ ↦ (DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ ξ)) y).toAlternatingMap) =
      Module.Density.ofOrientation o
        (DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ o)) y).toAlternatingMap := by
  let τ (ζ : Orientation ℝ E₀ (Fin k)) := DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ ζ)) y
  refine Module.Density.ofTwisted_eq (V := E₀) (W := W)
    (fun ζ ↦ (τ ζ).toAlternatingMap) (fun ζ ↦ ?_) o
  apply AlternatingMap.ext
  intro b
  by_cases h : f y ∈ K
  · obtain ⟨l, hl, hlout⟩ := Manifold.exists_outward_of_mem_regularBoundary I (hfr h)
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hl
    let u := (l v)⁻¹ • v
    have hu := hlout u (by
      unfold u
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
      exact one_pos)
    have hneg : ĩ (-ζ) = -ĩ ζ := by
      refine ((ĩ (-ζ)).eq_or_eq_neg (ĩ ζ)
        ((Fintype.card_fin _).trans (Fact.out : finrank ℝ E = k + 1).symm)).resolve_left ?_
      intro hsame
      let e := finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)
      have hsign := hdir h (-ζ) u e hu
      rw [Orientation.frameSign_neg, hsame, ← hdir h ζ u e hu] at hsign
      exact ζ.frameSign_ne_zero e (by linarith)
    exact DFunLike.congr_fun ((congrArg (η (f y)) hneg).trans (hodd (ĩ ζ)))
      (fun i ↦ mfderiv I₀ I f y (b i))
  · simp [τ, DifferentialForm.pullback_apply, hηK h]
    exact (neg_zero : -(0 : W) = 0).symm

/-- **The boundary side of the Stokes formula is integrable** (Bourbaki, *Variétés* 11.3.4),
with `T2Space` asked only of an open `U ⊇ A ∩ K`. -/
lemma DifferentialForm.densityIntegrable_pullback_of_regularBoundary
    {A K : Set M}
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) (hηK : ∀ x ∉ K, η x = 0)
    (hA : ∀ x ∈ A ∩ K, Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hη : ∀ x ∈ A ∩ K, ∃ o : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    {U : Set M} (hU : IsOpen U) (hUD : A ∩ K ⊆ U) [T2Space U]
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
  obtain ⟨U, rfl⟩ : ∃ U' : Opens M, (U' : Set M) = U := ⟨⟨U, hU⟩, rfl⟩
  have : T2Space U := ‹T2Space (U : Set M)›
  obtain ⟨V, hfV, hKV⟩ : ∃ V : Opens M₀, MapsTo f V U ∧ ∀ y, f y ∈ K → y ∈ V :=
    ⟨⟨interior (f ⁻¹' U), isOpen_interior⟩, fun y hy ↦ interior_subset (s := f ⁻¹' U) hy, fun y hy ↦
      mem_interior_iff_mem_nhds.2 ((hf y hy).continuousAt.preimage_mem_nhds
        (U.isOpen.mem_nhds (hUD ⟨Manifold.regularBoundary_subset I 1 A (hfr y hy), hy⟩)))⟩
  exact (DifferentialForm.densityIntegrable_pullback_subtype_iff_and_densityIntegral_subtype I
        (I₀ := I₀) V U hfV hηK hKV ĩ o₀).1.1
    (DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space I
      (A := (Subtype.val ⁻¹' A : Set U)) (K := Subtype.val ⁻¹' K)
      (η := fun (x : U) o ↦ (η x o : TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial U W x))
      (f := fun y : V ↦ (⟨f y, hfV y.2⟩ : U)) (ĩ := fun y : V ↦ ĩ y)
      (fun x o ↦ hodd x o) (fun x hx ↦ hηK x hx)
      (fun x hx ↦ (Manifold.isLocallyPolyhedralAt_subtype_iff I U x).2 (hA x hx))
      ((U.isOpenEmbedding'.isInducing.isCompact_preimage_iff fun x hx ↦
        ⟨⟨x, hUD hx⟩, rfl⟩).2 hc)
      (fun x hx ↦ (hη x hx).imp fun o ho ↦
        (DifferentialForm.contMDiffAt_ite_det_subtype_iff I U o x).2 ho)
      (fun y hy ↦ (Manifold.contMDiffAt_subtype_mk_iff V U hfV y).2 (hf y hy))
      (fun a ha b hb h ↦ Subtype.ext (hfi ha hb (congrArg Subtype.val h)))
      (fun y hy ↦ by rw [Manifold.regularBoundary_subtype]; exact hfr y hy)
      (Manifold.exists_outwardFirst_subtype I V U hfV hout) fun y ↦ o₀ y)

end RegularBoundary

section PolyhedralStokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]

open Classical in
/-- **The Stokes formula for a locally polyhedral set** (Bourbaki, *Variétés* 11.3.4), for a
twisted `k`-form, with `A` polyhedral off an `H^k`-null set `Z` and `T2Space` asked only of an open
`U ⊇ A ∩ K`. -/
lemma DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback
    {A K Z : Set M} (hK : IsClosed K)
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) (hηK : ∀ x ∉ K, η x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hη : ∀ x ∈ A ∩ K, ∃ o : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    {U : Set M} (hU : IsOpen U) (hUD : A ∩ K ⊆ U) [T2Space U]
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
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
    (o : M → Orientation ℝ E (Fin (k + 1))) (o₀ : M₀ → Orientation ℝ E₀ (Fin k))
    (hbi : Manifold.DensityIntegrable I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y)) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
        if x ∈ A then DifferentialForm.twistedExtDeriv I η x (o x) else 0) =
      Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) := by
  obtain ⟨U, rfl⟩ : ∃ U' : Opens M, (U' : Set M) = U := ⟨⟨U, hU⟩, rfl⟩
  have : T2Space U := ‹T2Space (U : Set M)›
  obtain ⟨V, hfV, hKV⟩ : ∃ V : Opens M₀, MapsTo f V U ∧ ∀ y, f y ∈ K → y ∈ V :=
    ⟨⟨interior (f ⁻¹' U), isOpen_interior⟩, fun y hy ↦ interior_subset (s := f ⁻¹' U) hy, fun y hy ↦
      mem_interior_iff_mem_nhds.2 ((hf y hy).continuousAt.preimage_mem_nhds
        (U.isOpen.mem_nhds (hUD ⟨Manifold.regularBoundary_subset I 1 A (hfr y hy), hy⟩)))⟩
  exact (DifferentialForm.densityIntegral_ite_twistedExtDeriv_subtype I U hK hηK hUD o).symm.trans
    ((DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback_of_t2Space I
      (A := (Subtype.val ⁻¹' A : Set U)) (K := Subtype.val ⁻¹' K) (Z := Subtype.val ⁻¹' Z)
      (η := fun (x : U) o ↦ (η x o : TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial U W x))
      (f := fun y : V ↦ (⟨f y, hfV y.2⟩ : U)) (ĩ := fun y : V ↦ ĩ y)
      (hK.preimage continuous_subtype_val) (fun x o ↦ hodd x o) (fun x hx ↦ hηK x hx)
      (fun x hx hxZ ↦ (Manifold.isLocallyPolyhedralAt_subtype_iff I U x).2 (hA x hx hxZ))
      ((U.isOpenEmbedding'.isInducing.isCompact_preimage_iff fun x hx ↦
        ⟨⟨x, hUD hx⟩, rfl⟩).2 hc)
      (fun x₀ ↦ Opens.measure_extChartAt_image_preimage_eq_zero U x₀ (hZ x₀))
      (fun x hx ↦ (hη x hx).imp fun o ho ↦
        (DifferentialForm.contMDiffAt_ite_det_subtype_iff I U o x).2 ho)
      (fun y hy ↦ (Manifold.contMDiffAt_subtype_mk_iff V U hfV y).2 (hf y hy))
      (fun a ha b hb h ↦ Subtype.ext (hfi ha hb (congrArg Subtype.val h)))
      (fun y hy ↦ by rw [Manifold.regularBoundary_subtype]; exact hfr y hy)
      (Manifold.measure_extChartAt_image_regularBoundary_inter_diff_range_subtype I V U hfV hKV
        hcov) (Manifold.exists_outwardFirst_subtype I V U hfV hout) (fun x ↦ o x) (fun y ↦ o₀ y)
      ((DifferentialForm.densityIntegrable_pullback_subtype_iff_and_densityIntegral_subtype I
        (I₀ := I₀) V U hfV hηK hKV ĩ o₀).1.2 hbi)).trans
      (DifferentialForm.densityIntegrable_pullback_subtype_iff_and_densityIntegral_subtype I
        (I₀ := I₀) V U hfV hηK hKV ĩ o₀).2)

open Classical in
/-- Stokes for intrinsic twisted densities on both sides. The outward-first condition
implies oddness of the pullback off the exceptional set, so neither manifold needs a
chosen orientation, even pointwise. -/
lemma DifferentialForm.densityIntegral_ofTwisted_twistedExtDeriv_eq_densityIntegral_pullback
    {A K Z : Set M} (hK : IsClosed K)
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) (hηK : ∀ x ∉ K, η x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hη : ∀ x ∈ A ∩ K, ∃ o : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    {U : Set M} (hU : IsOpen U) (hUD : A ∩ K ⊆ U) [T2Space U]
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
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
    (hbi : Manifold.DensityIntegrable I₀ (fun y : M₀ ↦
      Module.Density.ofTwisted (V := TangentSpace I₀ y) (W := W) fun ξ ↦
        (DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y ξ)) y).toAlternatingMap)) :
    Manifold.densityIntegral I (fun x : M ↦ if x ∈ A then
        Module.Density.ofTwisted (V := TangentSpace I x) (W := W)
          (fun ξ ↦ (DifferentialForm.twistedExtDeriv I η x ξ).toAlternatingMap) else 0) =
      Manifold.densityIntegral I₀ (fun y : M₀ ↦
        Module.Density.ofTwisted (V := TangentSpace I₀ y) (W := W) fun ξ ↦
          (DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y ξ)) y).toAlternatingMap) := by
  let ξ := (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).orientation
  let o₀ : M₀ → Orientation ℝ E₀ (Fin k) := fun _ ↦
    (finBasisOfFinrankEq ℝ E₀ (Fact.out : finrank ℝ E₀ = k)).orientation
  obtain ⟨N, hN, hdir⟩ := hout
  have he (y : M₀) (hy : y ∉ N) :=
    DifferentialForm.ofTwisted_pullback_eq_of_outward I (f := f) (y := y) (hodd _) (hηK _)
      (hfr y) (fun h ↦ hdir y h hy) (o₀ y)
  refine Eq.trans ?_ ((DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback
    I hK hodd hηK hA hc hZ hη hU hUD hf hfi hfr hcov (ĩ := ĩ) ⟨N, hN, hdir⟩ (fun _ ↦ ξ) o₀
    (hbi.congr I₀ hN he)).trans
      (Manifold.densityIntegral_congr I₀ hN he).symm)
  refine congrArg (Manifold.densityIntegral I) (funext fun x ↦ ?_)
  rw [DifferentialForm.orientedDensity_eq_ofOrientation]
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx, ite_eq_left hx]
    exact congrFun (DifferentialForm.ofTwisted_eq_orientedDensity I
      (DifferentialForm.twistedExtDeriv_neg I hodd) (fun _ ↦ ξ)) x
  · rw [ite_eq_right hx, ite_eq_right hx]
    exact (Module.Density.ofOrientation_zero ξ).symm

open Classical in
/-- **The Stokes formula with `A` polyhedral at every point of `A ∩ K`**: the case `Z = ∅`, where
the boundary side is integrable. -/
lemma DifferentialForm.densityIntegral_twistedExtDeriv_eq_of_hausdorffMeasure_null
    {A K : Set M} (hK : IsClosed K)
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) (hηK : ∀ x ∉ K, η x = 0)
    (hA : ∀ x ∈ A ∩ K, Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hη : ∀ x ∈ A ∩ K, ∃ o : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    {U : Set M} (hU : IsOpen U) (hUD : A ∩ K ⊆ U) [T2Space U]
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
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
    (o : M → Orientation ℝ E (Fin (k + 1))) (o₀ : M₀ → Orientation ℝ E₀ (Fin k)) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
        if x ∈ A then DifferentialForm.twistedExtDeriv I η x (o x) else 0) =
      Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) :=
  DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback I (Z := ∅) hK hodd
    hηK (fun x hx _ ↦ hA x hx) hc (fun x₀ ↦ by simp) hη hU hUD hf hfi hfr hcov hout o o₀
    (DifferentialForm.densityIntegrable_pullback_of_regularBoundary I hodd hηK hA hc hη hU hUD hf
      hfi hfr hout o₀)

open Classical in
/-- **The Stokes formula in one chart domain**, with no separation hypothesis, since a chart
domain is Hausdorff. The boundary side is integrable as soon as it is dominated by an integrable
density. -/
lemma DifferentialForm.densityIntegrable_pullback_and_eq_of_subset_extChartAt_source
    {A K Z : Set M} {x₀ : M} (hK : IsClosed K)
    (hKs : K ⊆ (extChartAt I x₀).source)
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) (hηK : ∀ x ∉ K, η x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₁ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₁ '' (Z ∩ (extChartAt I x₁).source)) = 0)
    (hη : ∀ x ∈ A ∩ K, ∃ o : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    (hcov : ∀ x₁ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₁ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₁).source)) = 0)
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    (o : M → Orientation ℝ E (Fin (k + 1))) (o₀ : M₀ → Orientation ℝ E₀ (Fin k))
    {ρ₀ : Π y : M₀, Module.AbsDensity ℝ (TangentSpace I₀ y) W (Fin k)}
    (hρ₀ : Manifold.DensityIntegrable I₀ ρ₀)
    {C : ℝ} (hdom : ∀ y b, ‖DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) y b‖ ≤ C * ‖ρ₀ y b‖) :
    Manifold.DensityIntegrable I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) ∧
      Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
          if x ∈ A then DifferentialForm.twistedExtDeriv I η x (o x) else 0) =
        Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
          DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) := by
  obtain ⟨U, hU⟩ : ∃ U : Opens M, (U : Set M) = (chartAt H x₀).source :=
    ⟨⟨_, (chartAt H x₀).open_source⟩, rfl⟩
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  have : T2Space U := T2Space.of_injective_continuous (f := fun x : U ↦ chartAt H x₀ x)
    (fun a b h ↦ Subtype.ext ((chartAt H x₀).injOn (hU ▸ a.2) (hU ▸ b.2) h))
    ((chartAt H x₀).continuousOn.comp_continuous continuous_subtype_val fun x ↦ hU ▸ x.2)
  have hKU : K ⊆ U := fun x hx ↦ by
    rw [hU, ← extChartAt_source I]
    exact hKs hx
  obtain ⟨V, hfV, hKV⟩ : ∃ V : Opens M₀, MapsTo f V U ∧ ∀ y, f y ∈ K → y ∈ V :=
    ⟨⟨interior (f ⁻¹' U), isOpen_interior⟩, fun y hy ↦ interior_subset (s := f ⁻¹' U) hy,
      fun y hy ↦ mem_interior_iff_mem_nhds.2 ((hf y hy).continuousAt.preimage_mem_nhds
        (U.isOpen.mem_nhds (hKU hy)))⟩
  obtain ⟨ρV, hρV, hdomV⟩ := hρ₀.exists_subtype_dominating I₀ V hdom
  obtain ⟨hiV, heq⟩ :=
    DifferentialForm.densityIntegrable_pullback_and_eq_of_subset_extChartAt_source_of_t2Space I
      (A := (Subtype.val ⁻¹' A : Set U)) (K := Subtype.val ⁻¹' K) (Z := Subtype.val ⁻¹' Z)
      (x₀ := ⟨x₀, SetLike.mem_coe.1 (hU ▸ mem_chart_source H x₀)⟩)
      (η := fun (x : U) o ↦ (η x o : TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial U W x))
      (f := fun y : V ↦ (⟨f y, hfV y.2⟩ : U)) (ĩ := fun y : V ↦ ĩ y)
      (hK.preimage continuous_subtype_val)
      (fun x hx ↦ by
        rw [extChartAt_source, Opens.chartAt_source_eq, mem_preimage, ← extChartAt_source I]
        exact hKs hx)
      (fun x o ↦ hodd x o) (fun x hx ↦ hηK x hx)
      (fun x hx hxZ ↦ (Manifold.isLocallyPolyhedralAt_subtype_iff I U x).2 (hA x hx hxZ))
      ((U.isOpenEmbedding'.isInducing.isCompact_preimage_iff fun x hx ↦
        ⟨⟨x, hKU (Set.mem_of_mem_inter_right hx)⟩, rfl⟩).2 hc)
      (fun x₁ ↦ Opens.measure_extChartAt_image_preimage_eq_zero U x₁ (hZ x₁))
      (fun x hx ↦ (hη x hx).imp fun o ho ↦
        (DifferentialForm.contMDiffAt_ite_det_subtype_iff I U o x).2 ho)
      (fun y hy ↦ (Manifold.contMDiffAt_subtype_mk_iff V U hfV y).2 (hf y hy))
      (fun a ha b hb h ↦ Subtype.ext (hfi ha hb (congrArg Subtype.val h)))
      (fun y hy ↦ by rw [Manifold.regularBoundary_subtype]; exact hfr y hy)
      (Manifold.measure_extChartAt_image_regularBoundary_inter_diff_range_subtype I V U hfV hKV
        hcov) (Manifold.exists_outwardFirst_subtype I V U hfV hout) (fun x ↦ o x) (fun y ↦ o₀ y)
      hρV (C := C) fun y b ↦ by
        rw [DifferentialForm.orientedDensity_apply,
          DifferentialForm.pullback_subtype V U hfV (fun x ↦ η x (ĩ y (o₀ y))) y]
        exact (congrArg (fun r ↦ ‖r‖ ≤ C * ‖ρV y b‖)
          (DifferentialForm.orientedDensity_apply I₀ o₀ _ (y : M₀) b)).mp (hdomV y b)
  exact ⟨(DifferentialForm.densityIntegrable_pullback_subtype_iff_and_densityIntegral_subtype I
        (I₀ := I₀) V U hfV hηK hKV ĩ o₀).1.1 hiV,
    (DifferentialForm.densityIntegral_ite_twistedExtDeriv_subtype I U hK hηK
      (fun x hx ↦ hKU hx.2) o).symm.trans
      (heq.trans
        (DifferentialForm.densityIntegrable_pullback_subtype_iff_and_densityIntegral_subtype I
          (I₀ := I₀) V U hfV hηK hKV ĩ o₀).2)⟩

open Classical in
/-- **The Stokes formula for an ordinary form** (Bourbaki, *Variétés* 11.2.3 (ii) and 11.3.4):
`∫_A dσ = ∫_{∂A} σ`, the boundary oriented outward-first. Bourbaki asks `M` Hausdorff and
oriented; here both are asked only of an open `U ⊇ A ∩ K`. It is the twisted formula for
`η = ± σ` according to `o`. -/
lemma DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback
    {A K Z : Set M} (hK : IsClosed K)
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x} (hσK : ∀ x ∉ K, σ x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hσ : ∀ x ∈ A ∩ K, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) x)
    {U : Opens M} (hUD : A ∩ K ⊆ U) [T2Space U]
    (u : VectorBundleOrientation E (TangentSpace I : U → Type _) (Fin (k + 1)))
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    (hcov : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₀).source)) = 0)
    {o₀ : M₀ → Orientation ℝ E₀ (Fin k)}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y (hy : f y ∈ K), y ∉ N → ∀ (v : E) (w : Fin k → E₀),
        (∀ᶠ z in 𝓝 v, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • z ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        (o₀ y).frameSign w =
          (u ⟨f y, hUD ⟨Manifold.regularBoundary_subset I 1 A (hfr y hy), hy⟩⟩).frameSign
            (Fin.cons v fun l ↦ mfderiv I₀ I f y (w l)))
    (hbi : Manifold.DensityIntegrable I₀
      (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ I f σ))) :
    Manifold.densityIntegral I (Manifold.zeroExtendDensity I U
        (DifferentialForm.orientedDensity I (fun x : U ↦ u x) fun x ↦
          if (x : M) ∈ A then DifferentialForm.extDeriv I σ x else 0)) =
      Manifold.densityIntegral I₀
        (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ I f σ)) := by
  obtain ⟨N, hN, hout⟩ := hout
  obtain ⟨o, ho⟩ := u.exists_extension I
  have hout' : ∀ y, f y ∈ K → y ∉ N → ∀ (v : E) (w : Fin k → E₀),
      (∀ᶠ z in 𝓝 v, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • z ∉
        extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
      (o₀ y).frameSign w = (o (f y)).frameSign (Fin.cons v fun l ↦ mfderiv I₀ I f y (w l)) :=
    fun y hy hyN v w hv ↦ (hout y hy hyN v w hv).trans
      (congrArg (fun ξ : Orientation ℝ E (Fin (k + 1)) ↦
        ξ.frameSign (Fin.cons v fun l ↦ mfderiv I₀ I f y (w l)))
        (ho ⟨f y, hUD ⟨Manifold.regularBoundary_subset I 1 A (hfr y hy), hy⟩⟩).symm)
  refine (congrArg (Manifold.densityIntegral I)
    (DifferentialForm.zeroExtendDensity_orientedDensity_of_eq_zero (I := I) (U := U)
      (fun x ↦ u x) o ho (fun x ↦ if x ∈ A then DifferentialForm.extDeriv I σ x else 0) (by
        intro x hx
        split
        · exact DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem I hK.isOpen_compl hσK
            (fun h ↦ hx (hUD ⟨by assumption, h⟩))
        · rfl))).trans ?_
  have hev : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, (if (if 0 < (tangentCoordChange I x y y).det then o x
      else -o x) = o y then σ y else -σ y) = σ y := fun x hxA ↦ by
    by_cases hx : x ∈ K
    · filter_upwards [u.eventually_eq_of_mem I ho (hUD ⟨hxA, hx⟩)] with y hy
      rw [ite_eq_left hy]
    · filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      simp [hσK y hy]
  have key :=
    DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback I hK
    (η := fun x o' ↦ if o' = o x then σ x else -σ x)
    (fun x o' ↦ by
      rcases o'.eq_or_eq_neg (o x)
        ((Fintype.card_fin _).trans (Fact.out : finrank ℝ E = k + 1).symm) with h | h
      · rw [h, ite_eq_right (Module.Ray.ne_neg_self (o x)).symm, ite_eq_left rfl]
      · rw [h, neg_neg (o x), ite_eq_left rfl, ite_eq_right (Module.Ray.ne_neg_self (o x)).symm,
          neg_neg])
    (fun x hx ↦ funext fun o' ↦ by simp [hσK x hx]) hA hc hZ
    (fun x hx ↦ ⟨o x, (hσ x hx).congr_of_eventuallyEq
      ((hev x hx.1).mono fun y hy ↦ by simp only [hy])⟩) U.isOpen hUD hf hfi hfr hcov
    (ĩ := fun y ξ ↦ if ξ = o₀ y then o (f y) else -o (f y))
    ⟨N, hN, fun y hy hyN ξ u w hu ↦ by
      rcases ξ.eq_or_eq_neg (o₀ y)
        ((Fintype.card_fin _).trans (Fact.out : finrank ℝ E₀ = k).symm) with h | h
      · rw [h, ite_eq_left rfl]
        exact hout' y hy hyN u w hu
      · rw [h, ite_eq_right (Module.Ray.ne_neg_self (o₀ y)).symm, Orientation.frameSign_neg,
          Orientation.frameSign_neg, hout' y hy hyN u w hu]⟩ o o₀
    (by convert hbi using 2; exact funext fun y ↦ by simp [DifferentialForm.pullback_apply])
  refine (congrArg (fun F ↦ Manifold.densityIntegral I (DifferentialForm.orientedDensity I o F))
    (funext fun x ↦ ?_)).trans (key.trans (congrArg (fun G ↦ Manifold.densityIntegral I₀
      (DifferentialForm.orientedDensity I₀ o₀ G)) (funext fun y ↦ ?_)))
  · by_cases hx : x ∈ A
    · simp only [hx, ↓reduceIte, DifferentialForm.twistedExtDeriv]
      exact (DifferentialForm.extDeriv_congr_of_eventuallyEq I (hev x hx)).symm
    · simp only [hx, ↓reduceIte]
  · simp [DifferentialForm.pullback_apply]

open Classical in
/-- **The Stokes formula on a manifold without boundary**: `∫_M dσ = 0` for a compactly supported
`C¹` form `σ`. Bourbaki asks `M` Hausdorff and oriented; here both are asked only of an open
`U ⊇ K`, and Hausdorffness cannot be dropped (`DifferentialForm.HausdorffWitness.not_t2Space_univ`
in `tests/Counterexamples`). Apply the formula with `A = U`, using that `K` is closed in `U`
(`IsCompact.inter_closure_eq`). -/
lemma DifferentialForm.densityIntegral_extDeriv_eq_zero [BoundarylessManifold I M]
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x} {K : Set M} (hK : IsCompact K)
    (hσK : ∀ x ∉ K, σ x = 0)
    (hσ : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) x)
    {U : Opens M} (hUD : K ⊆ U) [T2Space U]
    (u : VectorBundleOrientation E (TangentSpace I : U → Type _) (Fin (k + 1))) :
    Manifold.densityIntegral I (Manifold.zeroExtendDensity I U
      (DifferentialForm.orientedDensity I (fun x : U ↦ u x)
        fun x ↦ DifferentialForm.extDeriv I σ x)) = 0 := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin k)) Empty := ChartedSpace.empty _ _
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin k)) = k) := ⟨finrank_euclideanSpace_fin⟩
  have hKc : (U : Set M) ∩ closure K = K := hK.inter_closure_eq hUD
  have hpre : (Subtype.val ⁻¹' (U : Set M) : Set U) = univ := eq_univ_of_forall fun y ↦ y.2
  have hRB : Manifold.regularBoundary I 1 (U : Set M) = ∅ := eq_empty_of_forall_notMem fun x hx ↦
    (Manifold.regularBoundary_univ_eq_empty (M := U) I le_rfl).subset
      (by rw [← hpre, Manifold.regularBoundary_subtype]; exact hx :
        (⟨x, Manifold.regularBoundary_subset I 1 _ hx⟩ : U) ∈ Manifold.regularBoundary I 1 univ)
  have key := (DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback I
    (M₀ := Empty) (I₀ := 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (A := U) (Z := ∅) isClosed_closure
    (fun x hx ↦ hσK x fun h ↦ hx (subset_closure h))
    (fun x hx _ ↦ (Manifold.isLocallyPolyhedralAt_subtype_iff I U ⟨x, hx.1⟩).1
      (by rw [hpre]; exact Manifold.isLocallyPolyhedralAt_univ I le_rfl _))
    (by rwa [hKc]) (fun x₀ ↦ by simp) (fun x hx ↦ hσ x (hKc.subset hx))
    (fun x hx ↦ hx.1) u (f := Empty.elim) (fun y ↦ y.elim)
    (Set.subsingleton_of_subsingleton.injOn _) (fun y ↦ y.elim) (fun x₀ ↦ by simp [hRB])
    (o₀ := Empty.elim) ⟨∅, fun y₀ ↦ y₀.elim, fun y ↦ y.elim⟩
    (Manifold.densityIntegrable_of_isEmpty 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) _)).trans
    (Manifold.densityIntegral_of_isEmpty _ _)
  simpa only [Subtype.coe_prop, ↓reduceIte] using key

open Classical in
/-- The ambient integral of the derivative vanishes for every pointwise representative
of the orientation on `U`. The support may fail to be closed in `M`. Outside `U` the form
vanishes and the derivative vanishes almost everywhere. -/
lemma DifferentialForm.densityIntegral_extDeriv_eq_zero_of_eqOn [BoundarylessManifold I M]
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x} {K : Set M} (hK : IsCompact K)
    (hσK : ∀ x ∉ K, σ x = 0)
    (hσ : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) x)
    {U : Opens M} (hUD : K ⊆ U) [T2Space U]
    (u : VectorBundleOrientation E (TangentSpace I : U → Type _) (Fin (k + 1)))
    {o : M → Orientation ℝ E (Fin (k + 1))} (ho : ∀ x : U, o x = u x) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o
      (DifferentialForm.extDeriv I σ)) = 0 := by
  have key := DifferentialForm.densityIntegral_extDeriv_eq_zero I hK hσK hσ hUD u
  have key' := (congrArg (Manifold.densityIntegral I)
    (DifferentialForm.zeroExtendDensity_orientedDensity (I := I) (U := U)
      (fun x ↦ u x) o ho (DifferentialForm.extDeriv I σ))).symm.trans key
  rw [Manifold.densityIntegral_congr I
    (ρ' := DifferentialForm.orientedDensity I o fun x ↦
      if x ∈ (U : Set M) then DifferentialForm.extDeriv I σ x else 0)
    (DifferentialForm.measure_extChartAt_target_inter_preimage_extDeriv_ne_zero I Measure.addHaar
      (S := (U : Set M)ᶜ) fun y hy ↦ hσK y fun h ↦ hy (hUD h))
    fun x hx ↦ Module.Density.ext fun b ↦ by
      rw [DifferentialForm.orientedDensity_apply, DifferentialForm.orientedDensity_apply]
      by_cases hxU : x ∈ (U : Set M)
      · rw [ite_eq_left hxU]
      · rw [ite_eq_right hxU, not_not.1 fun h ↦ hx ⟨hxU, h⟩]]
  exact key'

open Classical in
/-- **The Stokes formula on a region cut by constraints** `g i ≤ 0`, finitely many and transverse
off an `H^k`-null set `Z`, in a manifold whose model range is cut near the region by finitely many
constraints `h j ≤ 0`, all `C¹` where active. `f` parametrizes the stratum where exactly one
constraint is active, up to an `H^k`-null set. -/
lemma DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback_of_linearIndependent
    {ι : Type*} [Finite ι] {g : ι → M → ℝ} {κ : Type*} [Finite κ] {h : κ → E → ℝ}
    {K Z : Set M} (hK : IsClosed K) {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hσK : ∀ x ∉ K, σ x = 0) (hc : IsCompact ({x | ∀ i, g i x ≤ 0} ∩ K))
    (hgc : ∀ i, ∀ x ∈ K, ContinuousAt (g i) x)
    (hg : ∀ i, ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, g i x = 0 → ContMDiffAt I 𝓘(ℝ) 1 (g i) x)
    (hI : ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K,
      ∀ᶠ y in 𝓝 (extChartAt I x x), y ∈ range I ↔ ∀ j, h j y ≤ 0)
    (hhc : ∀ j, ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, ContinuousAt (h j) (extChartAt I x x))
    (hh : ∀ j, ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, h j (extChartAt I x x) = 0 →
      ContDiffAt ℝ 1 (h j) (extChartAt I x x))
    (htr : ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, x ∉ Z → LinearIndependent ℝ
      (Sum.elim (fun i : {i // g i x = 0} ↦ (mfderiv I 𝓘(ℝ) (g i) x : E →L[ℝ] ℝ))
        (fun j : {j // h j (extChartAt I x x) = 0} ↦ fderiv ℝ (h j) (extChartAt I x x))))
    (hZ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hσ : ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) x)
    {U : Opens M} (hUD : {x | ∀ i, g i x ≤ 0} ∩ K ⊆ U) [T2Space U]
    (u : VectorBundleOrientation E (TangentSpace I : U → Type _) (Fin (k + 1)))
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∉ Z ∧ (∀ i, g i (f y) ≤ 0) ∧ Nat.card {i // g i (f y) = 0} +
      Nat.card {j // h j (extChartAt I (f y) (f y)) = 0} = 1)
    (hcov : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      (({x | (∀ i, g i x ≤ 0) ∧ Nat.card {i // g i x = 0} +
        Nat.card {j // h j (extChartAt I x x) = 0} = 1} ∩ K) \ range f ∩
          (extChartAt I x₀).source)) = 0)
    {o₀ : M₀ → Orientation ℝ E₀ (Fin k)}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y (hy : f y ∈ K), y ∉ N → ∀ (v : E) (w : Fin k → E₀),
        (∀ i, g i (f y) = 0 → @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ) (g i) (f y) v)) →
        (∀ j, h j (extChartAt I (f y) (f y)) = 0 →
          0 < fderiv ℝ (h j) (extChartAt I (f y) (f y)) v) →
        (o₀ y).frameSign w =
          (u ⟨f y, hUD ⟨(hfr y hy).2.1, hy⟩⟩).frameSign
            (Fin.cons v fun l ↦ mfderiv I₀ I f y (w l)))
    (hbi : Manifold.DensityIntegrable I₀
      (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ I f σ))) :
    Manifold.densityIntegral I (Manifold.zeroExtendDensity I U
        (DifferentialForm.orientedDensity I (fun x : U ↦ u x)
          fun x ↦ if ∀ i, g i x ≤ 0 then DifferentialForm.extDeriv I σ x else 0)) =
      Manifold.densityIntegral I₀
        (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ I f σ)) := by
  obtain ⟨N, hN, hout⟩ := hout
  have hgc' := fun i x (hx : x ∈ K \ Z) ↦ hgc i x hx.1
  have hg' := fun i x (hx : x ∈ {x | ∀ i, g i x ≤ 0} ∩ (K \ Z)) ↦ hg i x ⟨hx.1, hx.2.1⟩
  have hI' := fun x (hx : x ∈ {x | ∀ i, g i x ≤ 0} ∩ (K \ Z)) ↦ hI x ⟨hx.1, hx.2.1⟩
  have hhc' := fun j x (hx : x ∈ {x | ∀ i, g i x ≤ 0} ∩ (K \ Z)) ↦ hhc j x ⟨hx.1, hx.2.1⟩
  have hh' := fun j x (hx : x ∈ {x | ∀ i, g i x ≤ 0} ∩ (K \ Z)) ↦ hh j x ⟨hx.1, hx.2.1⟩
  have htr' := fun x (hx : x ∈ {x | ∀ i, g i x ≤ 0} ∩ (K \ Z)) ↦ htr x ⟨hx.1, hx.2.1⟩ hx.2.2
  have hsub : ∀ x₀ : M, (Manifold.regularBoundary I 1 {x | ∀ i, g i x ≤ 0} ∩ K) \ range f ∩
      (extChartAt I x₀).source ⊆ (({x | (∀ i, g i x ≤ 0) ∧ Nat.card {i // g i x = 0} +
        Nat.card {j // h j (extChartAt I x x) = 0} = 1} ∩ K) \ range f ∩
          (extChartAt I x₀).source) ∪ (Z ∩ (extChartAt I x₀).source) := fun x₀ x hx ↦ by
    by_cases hxZ : x ∈ Z
    · exact Or.inr ⟨hxZ, hx.2⟩
    · exact Or.inl ⟨⟨⟨⟨Manifold.regularBoundary_subset I 1 _ hx.1.1.1,
        (Manifold.mem_regularBoundary_iff_of_linearIndependent I hgc' hg' hI' hhc' hh' htr'
          ⟨Manifold.regularBoundary_subset I 1 _ hx.1.1.1, hx.1.1.2, hxZ⟩).1 hx.1.1.1⟩,
        hx.1.1.2⟩, hx.1.2⟩, hx.2⟩
  have key := DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback I
    (A := {x | ∀ i, g i x ≤ 0}) (Z := Z) hK hσK
    (fun x hx hxZ ↦ Manifold.isLocallyPolyhedralAt_of_linearIndependent I le_rfl
      hgc' (fun i x hx h0 ↦ (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hg' i x hx h0)) hI'
      hhc' (fun j x hx h0 ↦ (hh' j x hx h0).eventually (by simp)) htr' ⟨hx.2, hxZ⟩)
    hc hZ hσ hUD u hf hfi
    (fun y hy ↦ (Manifold.mem_regularBoundary_iff_of_linearIndependent I hgc' hg'
      hI' hhc' hh' htr' ⟨(hfr y hy).2.1, hy, (hfr y hy).1⟩).2 (hfr y hy).2.2)
    (fun x₀ ↦ measure_mono_null ((image_mono (hsub x₀)).trans (image_union _ _ _).subset)
      (measure_union_null (hcov x₀) (hZ x₀)))
    ⟨N, hN, fun y hy hyN u w hu ↦ hout y hy hyN u w
      (Manifold.outward_of_linearIndependent I hgc' hI' hhc' htr'
        ⟨(hfr y hy).2.1, hy, (hfr y hy).1⟩ (hfr y hy).2.2.le hu).1
      (Manifold.outward_of_linearIndependent I hgc' hI' hhc' htr'
        ⟨(hfr y hy).2.1, hy, (hfr y hy).1⟩ (hfr y hy).2.2.le hu).2⟩ hbi
  simpa only [mem_ofPred_eq] using key

open Classical in
/-- **The Stokes formula on a pièce** `{g ≤ 0}` (Bourbaki, *Variétés* 11.2.3), for `g` continuous
on `K`, `C¹` on `{g = 0} ∩ K` with nonzero differential there off an `H^k`-null set `Z`, and
`{g ≤ 0} ∩ K` compact and away from `∂M`. Bourbaki asks `dg ≠ 0` on all of `{g = 0}`. -/
lemma DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback_of_sublevel
    {g : M → ℝ} {K Z : Set M} (hK : IsClosed K)
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x} (hσK : ∀ x ∉ K, σ x = 0)
    (hc : IsCompact ({x | g x ≤ 0} ∩ K)) (hgc : ∀ x ∈ K, ContinuousAt g x)
    (hg : ∀ x ∈ {x | g x = 0} ∩ K, ContMDiffAt I 𝓘(ℝ) 1 g x)
    (hb : {x | g x ≤ 0} ∩ K ∩ I.boundary M = ∅)
    (hreg : ∀ x ∈ {x | g x = 0} ∩ K, x ∉ Z → mfderiv I 𝓘(ℝ) g x ≠ 0)
    (hZ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hσ : ∀ x ∈ {x | g x ≤ 0} ∩ K, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) x)
    {U : Opens M} (hUD : {x | g x ≤ 0} ∩ K ⊆ U) [T2Space U]
    (u : VectorBundleOrientation E (TangentSpace I : U → Type _) (Fin (k + 1)))
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → g (f y) = 0 ∧ f y ∉ Z)
    (hcov : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      (({x | g x = 0} ∩ K) \ range f ∩ (extChartAt I x₀).source)) = 0)
    {o₀ : M₀ → Orientation ℝ E₀ (Fin k)}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y (hy : f y ∈ K), y ∉ N → ∀ (v : E) (w : Fin k → E₀),
        @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ) g (f y) v) →
        (o₀ y).frameSign w =
          (u ⟨f y, hUD ⟨(hfr y hy).1.le, hy⟩⟩).frameSign
            (Fin.cons v fun l ↦ mfderiv I₀ I f y (w l)))
    (hbi : Manifold.DensityIntegrable I₀
      (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ I f σ))) :
    Manifold.densityIntegral I (Manifold.zeroExtendDensity I U
        (DifferentialForm.orientedDensity I (fun x : U ↦ u x)
          fun x ↦ if g x ≤ 0 then DifferentialForm.extDeriv I σ x else 0)) =
      Manifold.densityIntegral I₀
        (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ I f σ)) := by
  obtain ⟨N, hN, hout⟩ := hout
  have key :=
    DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback_of_linearIndependent I
    (ι := Unit) (g := fun _ ↦ g) (κ := Fin 0) (h := finZeroElim) (Z := Z) hK hσK
    (by simpa only [forall_const] using hc) (fun _ x hx ↦ hgc x hx)
    (fun _ x hx h0 ↦ hg x ⟨h0, hx.2⟩)
    (fun x hx ↦ Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp
      ((I.isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h ↦
        Set.eq_empty_iff_forall_notMem.mp hb x ⟨⟨hx.1 (), hx.2⟩, h⟩))
      fun y hy ↦ Iff.intro (fun _ j ↦ j.elim0) fun _ ↦ hy)
    (fun j ↦ j.elim0) (fun j ↦ j.elim0)
    (fun x hx hxZ ↦ ((linearIndependent_subsingleton_index_iff (M := E →L[ℝ] ℝ) _).2 fun i ↦
      hreg x ⟨i.2, hx.2⟩ hxZ).sum_type linearIndependent_empty_type
      (by rw [Set.range_eq_empty, Submodule.span_empty]; exact disjoint_bot_right))
    hZ (fun x hx ↦ hσ x ⟨hx.1 (), hx.2⟩) (fun x hx ↦ hUD ⟨hx.1 (), hx.2⟩) u hf hfi
    (fun y hy ↦ ⟨(hfr y hy).2, fun _ ↦ (hfr y hy).1.le, by simp [(hfr y hy).1]⟩)
    (fun x₀ ↦ measure_mono_null (image_mono fun x hx ↦ by
      refine ⟨⟨⟨?_, hx.1.1.2⟩, hx.1.2⟩, hx.2⟩
      rcases hx with ⟨⟨⟨⟨-, hn⟩, -⟩, -⟩, -⟩
      simp at hn
      obtain ⟨i, -⟩ := Fintype.card_eq_one_iff.mp hn
      exact i.2) (hcov x₀))
    ⟨N, hN, fun y hy hyN u w hu _ ↦ hout y hy hyN u w (hu () (hfr y hy).1)⟩ hbi
  simpa only [forall_const] using key

end PolyhedralStokes
