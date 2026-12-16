/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Stokes.RegularBoundary

/-!
# The Stokes formula for locally polyhedral sets

Let `M` be a Hausdorff real manifold with corners, of class `C²` and dimension `k + 1`, `K ⊆ M`
closed, `A ⊆ M` with `A ∩ K` compact, and `η` a twisted `k`-form vanishing off `K` and `C¹` at the
points of `A ∩ K`.

## i. Overview

If `A` is locally polyhedral at the points of `A ∩ K` off a set whose chart
images are `H^k`-null, and the boundary density is integrable, then the integral of `d η` over `A`
is the integral of `η` pulled back along any map `f : M₀ → M` from a `k`-manifold, injective and
`C¹` over `K`, mapping `f ⁻¹' K` into the regular boundary `∂A` and covering `∂A ∩ K` up to an
`H^k`-null set, with its orientation outward-first off a chart-null set (Bourbaki, *Variétés*
11.3.4). The boundary density is integrable when `A` is polyhedral at every point of `A ∩ K`, and
the boundary integral does not depend on `f` as long as `f ⁻¹' K` is Lindelöf. The formula is
proved first for a polyhedron in a model space, then for the `C¹` image of one, and then on `M` by
partitions of unity and cutoffs.

**Implementation notes**

The form is twisted, a function of the orientation that is odd in it, so no orientation of `M` is
asked and both sides may be read against arbitrary orientation fields
(`DifferentialForm.orientedDensity_eq_of_odd`). The regular boundary `Manifold.regularBoundary`
carries no manifold structure: the boundary integral is the density integral on `M₀` of the
pullback along `f`, the orientation of `f` being outward-first in the sense of 11.2.1.

The hypothesis `IsLindelof (f ⁻¹' K)` of the comparison of parametrizations and of the model-space
and image theorems is forced: a parametrization by `D × ℝ`, `D` an uncountable discrete set, can
have `f ⁻¹' K` chart-null and so a vanishing boundary integral
(`DifferentialForm.BoundarySideWitness.densityIntegral_pullback_ne`,
`DifferentialForm.PolyhedronWitness.densityIntegral_extDeriv_polyhedron_ne`,
`DifferentialForm.PolyhedronWitness.densityIntegral_extDeriv_image_polyhedron_ne`). The Stokes
formula on `M` does not ask it: the parameters over `interior K` are second countable by an
injective form of the Poincaré–Volterra theorem (`Manifold.secondCountable_preimage_interior`),
with no invariance of domain, and cutoffs near `A ∩ frontier K`, where `η` vanishes, reduce the
formula to them.

The other hypotheses on the form and the parametrization are forced as well, each by a datum on
the half-plane meeting all the others: oddness, `η = 0` off `K`, injectivity, `hfr`, `hcov` and the
outward-first condition, in the comparison of parametrizations
(`DifferentialForm.BoundaryHypothesesWitness`) and in the Stokes formula on `M`
(`DifferentialForm.MainHypothesesWitness`); compactness of `A ∩ K`, `η = 0` off `K`,
injectivity and `hfr` in the integrability of the boundary density; continuity of
`invFunOn h P` and compactness of `h '' P ∩ K` in the image theorem, by a fold of two half-planes
onto the plane and by an open half-plane. The docstring of each statement names its witnesses.

The Stokes formulas on `M` take `M` of class `C²`, since the local step pushes the form to the
model along a chart, whose inverse must be `C²` for the pushed form to be `C¹`. `T2Space M`
provides the finite partitions of unity and closed compact straightening neighbourhoods;
`DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback` asks it only of an
open `U ⊇ A ∩ K`, and Hausdorffness of `U` cannot be dropped already for the boundaryless
corollary `DifferentialForm.densityIntegral_extDeriv_eq_zero`
(`DifferentialForm.HausdorffWitness.not_t2Space_univ`).

Bourbaki (11.2.3, 11.3.4) takes `M` without boundary, `A` locally polyhedral through charts at
every point of `M`, and the form `C¹` on all of `M`, and integrates over `∂A` as a manifold; here
`M` may have corners, `A` need only be polyhedral through `C¹` straightenings at the points of
`A ∩ K` off an `H^k`-null set (the boundary density then being asked integrable), the form need
only be `C¹` at the points of `A ∩ K`, the boundary density is integrable already for `M` of class
`C¹`, and the boundary integral is read along any injective `C¹` parametrization of `∂A ∩ K` up to
an `H^k`-null set.

## ii. Key results

* `DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback_of_t2Space`: the
  Stokes formula, `A` polyhedral off an `H^k`-null set and the boundary density integrable.
* `DifferentialForm.densityIntegral_twistedExtDeriv_eq_of_hausdorffMeasure_null_of_t2Space`: the
  Stokes formula when `A` is polyhedral at every point of `A ∩ K`.
* `DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space`: then the boundary
  density is integrable, already for `M` of class `C¹`.
* `DifferentialForm.densityIntegrable_pullback_and_eq_of_subset_extChartAt_source_of_t2Space`: the
  Stokes formula and the integrability of the boundary density when `K` lies in one chart domain
  and the boundary density is dominated by an integrable one.
* `DifferentialForm.densityIntegral_pullback_eq_of_regularBoundary`: two parametrizations of
  `∂A ∩ K` give the same boundary integral.

## iii. Table of contents

- A. The Stokes formula for locally polyhedral sets

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 11.2.1, 11.2.3,
  11.3.2 and 11.3.4.
* N. Bourbaki, *General Topology*, Chapters 1–4, I §11.7 (the Poincaré–Volterra theorem).
-/

/-!
## A. The Stokes formula for locally polyhedral sets
-/

@[expose] public section

open Bundle Set Filter Metric Module Function MeasureTheory
open scoped Manifold ContDiff Topology NNReal

noncomputable section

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
/-- **The Stokes formula near one polyhedral point**: at a point `x₀` where `A` is polyhedral
through a `C¹` straightening there is an open `V ∋ x₀`, inside the chart domain at `x₀`, such that
the Stokes formula holds for every twisted form vanishing off a compact closed `K ⊆ V`, with
`f ⁻¹' K` Lindelöf. This is the local step of
`DifferentialForm.densityIntegral_twistedExtDeriv_eq_of_hausdorffMeasure_null_of_t2Space`, which
discharges the Lindelöf hypothesis by `Manifold.secondCountable_preimage_interior_of_subset_source`.
The proof pushes the form to the model along the chart `ψ` at `x₀`, `C¹` within the model range
since the chart inverse is `C²`, where `A` near `K` is the `C¹` image `ψ ∘ g` of a polyhedral piece
under the left inverse `g` of the straightening, and applies
`DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq` along `ψ ∘ f`. -/
lemma DifferentialForm.exists_isOpen_densityIntegral_twistedExtDeriv_eq {A : Set M} {x₀ : M}
    (hx₀ : Manifold.IsLocallyPolyhedralAt I 1 A x₀) :
    ∃ V : Set M, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ (extChartAt I x₀).source ∧
      ∀ {K : Set M}, IsCompact K → IsClosed K → K ⊆ V →
      ∀ {η : Π x : M, Orientation ℝ E (Fin (k + 1)) →
        TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x},
      (∀ x o, η x (-o) = -η x o) → (∀ x ∉ K, η x = 0) →
      (∀ x ∈ A ∩ K, ∃ o : Orientation ℝ E (Fin (k + 1)),
        ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
          (E [⋀^Fin k]→L[ℝ] W) y
            (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x) →
      ∀ {f : M₀ → M}, (∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) → InjOn f (f ⁻¹' K) →
      IsLindelof (f ⁻¹' K) → (∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A) →
      (∀ x₁ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₁ ''
        ((Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₁).source)) = 0) →
      ∀ {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))},
      (∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
        ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
        ∀ y, f y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
          (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
            extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
          ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l))) →
      ∀ (o : M → Orientation ℝ E (Fin (k + 1))) (o₀ : M₀ → Orientation ℝ E₀ (Fin k)),
        Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
            if x ∈ A then DifferentialForm.twistedExtDeriv I η x (o x) else 0) =
          Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
            DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) := by
  obtain ⟨V, φ, a, b, ℓ, c, g, -, hVo, hx₀V, hVs, hVi, hVp, hVA, hVnb, hg, hgc, -⟩ :=
    hx₀.exists_isOpen_straightening I le_rfl
  refine ⟨V, hVo, hx₀V, hVs, fun {K} hKc hKcl hKV {η} hodd hηK hη {f} hf hfi hL hfr hcov {ĩ} hout o
    o₀ ↦ ?_⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = k + 1)
  obtain ⟨oE⟩ : Nonempty (Orientation ℝ E (Fin (k + 1))) :=
    ⟨(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).orientation⟩
  have hφ1 : ContMDiffOn I 𝓘(ℝ, E) 1 φ V := fun p hp ↦ (hVp p hp).1.contMDiffWithinAt
  have hψ2 : ∀ p ∈ V, ContMDiffAt I 𝓘(ℝ, E) 2 (extChartAt I x₀) p := fun p hp ↦
    contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact hVs hp)
  have hψ1 : ContMDiffOn I 𝓘(ℝ, E) 1 (extChartAt I x₀) V := fun p hp ↦
    ((hψ2 p hp).of_le one_le_two).contMDiffWithinAt
  have hψd : ∀ p ∈ V, (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) p).IsInvertible := fun p hp ↦
    isInvertible_mfderiv_extChartAt (hVs hp)
  have hdet : ∀ p ∈ V, (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) p).det ≠ 0 := fun p hp ↦ by
    obtain ⟨e, he⟩ : ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) p :=
      hψd p hp
    rw [← he]
    exact left_ne_zero_of_mul_eq_one ((LinearMap.det_comp _ _).symm.trans
      ((congrArg ContinuousLinearMap.det e.coe_comp_coe_symm).trans LinearMap.det_id))
  obtain ⟨ζ, hζ⟩ : ∃ ζ : M → Orientation ℝ E (Fin (k + 1)), ∀ y,
      ζ y = if 0 < (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y).det then oE else -oE :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : M → E [⋀^Fin k]→L[ℝ] W, ∀ y, F y =
      (η y (ζ y)).compContinuousLinearMap (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y).inverse :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Π z : E, TangentSpace 𝓘(ℝ, E) z [⋀^Fin k]→L[ℝ] Trivial E W z,
      ∀ z, σ z = if z ∈ extChartAt I x₀ '' V then F ((extChartAt I x₀).symm z) else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  have hpb : ∀ p ∈ V, DifferentialForm.pullback I 𝓘(ℝ, E) (extChartAt I x₀) σ p = η p (ζ p) :=
    fun p hp ↦ by
      rw [DifferentialForm.pullback_apply, hσ, ite_eq_left (mem_image_of_mem _ hp),
        (extChartAt I x₀).left_inv (hVs hp), hF,
        ContinuousAlternatingMap.compContinuousLinearMap_comp, (hψd p hp).inverse_comp_self]
      exact ContinuousAlternatingMap.compContinuousLinearMap_id _
  have hFr : ∀ p ∈ V, p ∈ A → ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W) 1 F p := fun p hp hpA ↦ by
    by_cases hpK : p ∈ K
    · obtain ⟨o', ho'⟩ := hη p ⟨hpA, hpK⟩
      refine (DifferentialForm.contMDiffAt_compContinuousLinearMap_inverse_mfderiv I (by simp)
        (by norm_num) (hψ2 p hp) (hψd p hp)
        (DifferentialForm.contMDiffAt_ite_det_of_odd I hodd ho' (ζ p))).congr_of_eventuallyEq ?_
      filter_upwards [Manifold.eventually_ite_det_mfderiv I ((hψ2 p hp).of_le one_le_two)
        (hdet p hp) oE] with y hy
      rw [hF, hζ y, hζ p, hy]
      rfl
    · refine (contMDiffAt_const (c := (0 : E [⋀^Fin k]→L[ℝ] W))).congr_of_eventuallyEq ?_
      filter_upwards [hKcl.isOpen_compl.mem_nhds hpK] with y hy
      rw [hF, hηK y hy, Pi.zero_apply, ContinuousAlternatingMap.zero_compContinuousLinearMap]
      rfl
  have hVr : extChartAt I x₀ '' V ⊆ range I := image_subset_iff.2 fun q hq ↦
    extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source (hVs hq))
  have hσr : ∀ p ∈ V, p ∈ A → ContMDiffWithinAt (M' := E [⋀^Fin k]→L[ℝ] W) 𝓘(ℝ, E)
      𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W) 1 (fun z ↦ σ z) (extChartAt I x₀ '' V) (extChartAt I x₀ p) :=
    fun p hp hpA ↦
    (ContMDiffAt.comp_contMDiffWithinAt (extChartAt I x₀ p)
      (((extChartAt I x₀).left_inv (hVs hp)).symm ▸ hFr p hp hpA)
      ((contMDiffWithinAt_extChartAt_symm_range (n := 1) x₀
        ((extChartAt I x₀).map_source (hVs hp))).mono hVr)).congr
      (fun z hz ↦ (hσ z).trans (ite_eq_left hz)) ((hσ _).trans (ite_eq_left
        (mem_image_of_mem _ hp)))
  have hσK : ∀ z ∉ extChartAt I x₀ '' K, σ z = 0 := fun z hz ↦ by
    rw [hσ]
    split_ifs with hzV
    · obtain ⟨p, hp, rfl⟩ := hzV
      rw [(extChartAt I x₀).left_inv (hVs hp), hF,
        hηK p fun hpK ↦ hz (mem_image_of_mem _ hpK), Pi.zero_apply,
        ContinuousAlternatingMap.zero_compContinuousLinearMap]
    · rfl
  have hKE : IsCompact (extChartAt I x₀ '' K) :=
    hKc.image_of_continuousOn ((continuousOn_extChartAt x₀).mono (hKV.trans hVs))
  -- the piece of `A` near `K` is the `C¹` image `ψ ∘ g` of a polyhedral piece of the model
  have hQc : IsClosed (⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) :=
    isClosed_iUnion_of_finite fun i ↦ isClosed_iInter fun j ↦
      isClosed_le (ℓ i j).continuous continuous_const
  have hAKe : A ∩ V ∩ K = K ∩ φ ⁻¹' ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j} :=
    Set.ext fun p ↦ ⟨fun hp ↦ ⟨hp.2, (hVA p hp.1.2).1 hp.1.1⟩,
      fun hp ↦ ⟨⟨(hVA p (hKV hp.1)).2 hp.2, hKV hp.1⟩, hp.1⟩⟩
  have hAKc : IsCompact (A ∩ V ∩ K) := hKc.of_isClosed_subset
    (hAKe ▸ (hφ1.continuousOn.mono hKV).preimage_isClosed_of_isClosed hKcl hQc) inter_subset_right
  have hφψ : ∀ p ∈ V, (extChartAt I x₀ ∘ g) (φ p) = extChartAt I x₀ p := fun p hp ↦ by
    rw [comp_apply, hg p hp]
  have hhP : (extChartAt I x₀ ∘ g) '' (φ '' (A ∩ V)) = extChartAt I x₀ '' (A ∩ V) := by
    rw [image_image]
    exact image_congr fun p hp ↦ hφψ p hp.2
  have hmem : ∀ p ∈ V, p ∈ A ↔ extChartAt I x₀ p ∈ extChartAt I x₀ '' (A ∩ V) := fun p hp ↦
    ⟨fun hpA ↦ mem_image_of_mem _ ⟨hpA, hp⟩, fun ⟨q, hq, he⟩ ↦
      (extChartAt I x₀).injOn (hVs hq.2) (hVs hp) he ▸ hq.1⟩
  have hPQ : ∀ z ∈ φ '' (A ∩ V), φ '' (A ∩ V) =ᶠ[𝓝 z] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j} := by
    rintro _ ⟨p, hp, rfl⟩
    filter_upwards [mem_nhdsWithin_iff_eventually.1 (hVnb _ (mem_image_of_mem φ hp.2))] with y hy
    refine ⟨?_, fun hyQ ↦ ?_⟩
    · rintro ⟨q, hq, rfl⟩
      exact (hVA q hq.2).1 hq.1
    · obtain ⟨q, hq, rfl⟩ := hy hyQ
      exact ⟨q, ⟨(hVA q hq).2 hyQ, hq⟩, rfl⟩
  have hhV : ContDiffOn ℝ 1 (extChartAt I x₀ ∘ g) (φ '' V) := by
    rintro _ ⟨p, hp, rfl⟩
    exact contMDiffWithinAt_iff_contDiffWithinAt.1 (ContMDiffAt.comp_contMDiffWithinAt (φ p)
      ((hg p hp).symm ▸ (hψ2 p hp).of_le one_le_two) (hgc (φ p) ⟨p, hp, rfl⟩))
  have hhd : ∀ p ∈ V, (fderivWithin ℝ (extChartAt I x₀ ∘ g) (φ '' V) (φ p)).comp
      (mfderiv I 𝓘(ℝ, E) φ p) = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) p := fun p hp ↦
    ((((hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 ((hhV _ (mem_image_of_mem φ hp)
      ).differentiableWithinAt one_ne_zero).hasFDerivWithinAt).comp p
      ((hVp p hp).1.mdifferentiableAt one_ne_zero).hasMFDerivAt.hasMFDerivWithinAt (s := V)
      (fun q hq ↦ mem_image_of_mem φ hq)).hasMFDerivAt (hVo.mem_nhds hp)).congr_of_eventuallyEq
      (eventually_of_mem (hVo.mem_nhds hp) fun q hq ↦ (hφψ q hq).symm)).mfderiv.symm
  have hLd : ∀ p ∈ V, ∀ eφ eψ : E ≃L[ℝ] E, (eφ : E →L[ℝ] E) = mfderiv I 𝓘(ℝ, E) φ p →
      (eψ : E →L[ℝ] E) = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) p →
      HasFDerivWithinAt (extChartAt I x₀ ∘ g) ((eφ.symm.trans eψ : E ≃L[ℝ] E) : E →L[ℝ] E)
        (φ '' V) (φ p) := fun p hp eφ eψ heφ heψ ↦
    ((hhV _ (mem_image_of_mem φ hp)).differentiableWithinAt
      one_ne_zero).hasFDerivWithinAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦
        (congrArg (fderivWithin ℝ (extChartAt I x₀ ∘ g) (φ '' V) (φ p))
          ((DFunLike.congr_fun heφ (eφ.symm v)).symm.trans (eφ.apply_symm_apply v))).symm.trans
          ((DFunLike.congr_fun (hhd p hp) (eφ.symm v)).trans
            (DFunLike.congr_fun heψ (eφ.symm v)).symm))
  have hhi : InjOn (extChartAt I x₀ ∘ g) (φ '' (A ∩ V)) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ he
    rw [hφψ p₁ hp₁.2, hφψ p₂ hp₂.2] at he
    rw [(extChartAt I x₀).injOn (hVs hp₁.2) (hVs hp₂.2) he]
  have hhe : ∀ y ∈ (extChartAt I x₀ ∘ g) '' (φ '' (A ∩ V)), ContinuousWithinAt
      (invFunOn (extChartAt I x₀ ∘ g) (φ '' (A ∩ V))) ((extChartAt I x₀ ∘ g) '' (φ '' (A ∩ V)))
      y := by
    rw [hhP]
    rintro _ ⟨p, hp, rfl⟩
    refine ((hVp p hp.2).1.continuousAt.comp_continuousWithinAt_of_eq
      (((continuousOn_extChartAt_symm x₀) _ ((extChartAt I x₀).map_source (hVs hp.2))).mono
        (image_subset_iff.2 fun q hq ↦ by exact (extChartAt I x₀).map_source (hVs hq.2)))
      ((extChartAt I x₀).left_inv (hVs hp.2))).congr (fun y hy ↦ ?_) ?_
    · obtain ⟨q, hq, rfl⟩ := hy
      rw [comp_apply, (extChartAt I x₀).left_inv (hVs hq.2), ← hφψ q hq.2]
      exact hhi.leftInvOn_invFunOn ⟨q, hq, rfl⟩
    · rw [comp_apply, (extChartAt I x₀).left_inv (hVs hp.2), ← hφψ p hp.2]
      exact hhi.leftInvOn_invFunOn ⟨p, hp, rfl⟩
  have hPK : IsCompact ((extChartAt I x₀ ∘ g) '' (φ '' (A ∩ V)) ∩ extChartAt I x₀ '' K) := by
    rw [hhP, ← (extChartAt I x₀).injOn.image_inter (inter_subset_right.trans hVs)
      (hKV.trans hVs)]
    exact hAKc.image_of_continuousOn
      ((continuousOn_extChartAt x₀).mono (inter_subset_right.trans hKV |>.trans hVs))
  have hσR : ∀ z ∈ (extChartAt I x₀ ∘ g) '' (φ '' (A ∩ V)) ∩ extChartAt I x₀ '' K,
      ContMDiffWithinAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
        (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) (range I) z := by
    rw [hhP]
    rintro _ ⟨⟨p, hp, rfl⟩, -⟩
    refine DifferentialForm.contMDiffWithinAt_section_modelSpace_iff.2
      ((hσr p hp.2 hp.1).mono_of_mem_nhdsWithin ?_)
    rw [← map_extChartAt_nhds' (hVs hp.2)]
    exact image_mem_map (hVo.mem_nhds hp.2)
  -- the parametrization `ψ ∘ f` of the boundary of the image
  obtain ⟨zf, hzf⟩ : ∃ z, z ∉ extChartAt I x₀ '' K :=
    not_forall.1 fun h ↦ hKE.ne_univ (eq_univ_of_forall h)
  obtain ⟨g', hg'⟩ : ∃ g' : M₀ → E, ∀ y, g' y = if f y ∈ V then extChartAt I x₀ (f y) else zf :=
    ⟨_, fun _ ↦ rfl⟩
  have hgK : ∀ y, g' y ∈ extChartAt I x₀ '' K → f y ∈ K ∧ g' y = extChartAt I x₀ (f y) :=
    fun y hy ↦ by
      rw [hg'] at hy ⊢
      split_ifs at hy ⊢ with hyV
      · obtain ⟨p, hp, hpe⟩ := hy
        exact ⟨(extChartAt I x₀).injOn (hVs (hKV hp)) (hVs hyV) hpe ▸ hp, rfl⟩
      · exact absurd hy hzf
  have hgev : ∀ y, f y ∈ K → g' =ᶠ[𝓝 y] extChartAt I x₀ ∘ f := fun y hy ↦ by
    filter_upwards [(hf y hy).continuousAt.preimage_mem_nhds (hVo.mem_nhds (hKV hy))]
      with y' hy'
    exact (hg' y').trans (ite_eq_left hy')
  have hface : ∀ x ∈ K, x ∈ Manifold.regularBoundary I 1 A → ∃ l : E →L[ℝ] ℝ, l ≠ 0 ∧
      (⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) =ᶠ[𝓝 (φ x)] {z | l z ≤ l (φ x)} := fun x hxK hx ↦
    Manifold.exists_eventuallyEq_setOf_le_of_map_nhdsWithin_eq I hx
      ((hVp x (hKV hxK)).1.mdifferentiableAt one_ne_zero) (hVp x (hKV hxK)).2.1
      (hVp x (hKV hxK)).2.2
  -- the region side, pointwise at interior points of the chart piece
  have hσd : ∀ p ∈ V, p ∈ A → I.IsInteriorPoint p →
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W))
        (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) z (σ z)) (extChartAt I x₀ p) :=
    fun p hp hpA hint ↦
    ((DifferentialForm.contMDiffWithinAt_section_modelSpace_iff.2 (hσr p hp hpA)).contMDiffAt
      (Manifold.image_mem_nhds_of_isInvertible_mfderiv I (hVo.mem_nhds hp) hψ1 hint
        (hψd p hp))).mdifferentiableAt one_ne_zero
  have hd : ∀ p ∈ V, p ∈ A → I.IsInteriorPoint p →
      DifferentialForm.twistedExtDeriv I η p (ζ p) = DifferentialForm.pullback I 𝓘(ℝ, E)
        (extChartAt I x₀) (DifferentialForm.extDeriv 𝓘(ℝ, E) σ) p :=
    fun p hp hpA hint ↦ by
      refine (DifferentialForm.extDeriv_congr_of_eventuallyEq I ?_).trans
        (DifferentialForm.extDeriv_pullback (by simp) (hψ2 p hp) (hσd p hp hpA hint))
      filter_upwards [Manifold.eventually_ite_det_mfderiv I ((hψ2 p hp).of_le one_le_two)
        (hdet p hp) oE, hVo.mem_nhds hp] with y hy hyV
      rw [hpb y hyV, hζ y, hζ p, hy]
  have hreg : ∀ p ∈ V, I.IsInteriorPoint p → ∀ bb : Fin (k + 1) → TangentSpace I p,
      DifferentialForm.orientedDensity I ζ (fun x ↦ if x ∈ A then
          DifferentialForm.twistedExtDeriv I η x (ζ x) else 0) p bb =
        DifferentialForm.orientedDensity 𝓘(ℝ, E) (fun _ ↦ oE) (fun z ↦
          if z ∈ extChartAt I x₀ '' (A ∩ V) then DifferentialForm.extDeriv 𝓘(ℝ, E) σ z
          else 0) (extChartAt I x₀ p) (⇑(mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) p) ∘ bb) := by
    intro p hp hint bb
    by_cases hpA : p ∈ A
    · obtain ⟨Dp, hDp⟩ : ∃ D : E →L[ℝ] E, D = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) p :=
        ⟨_, rfl⟩
      simp only [DifferentialForm.orientedDensity_apply, ite_eq_left hpA,
        ite_eq_left ((hmem p hp).1 hpA), hd p hp hpA hint, DifferentialForm.pullback_apply]
      congr 1
      rw [hζ p, ← hDp]
      exact Orientation.ite_frameSign_eq_frameSign_comp oE (by rw [hDp]; exact hdet p hp) bb
    · simp only [DifferentialForm.orientedDensity_apply, ite_eq_right hpA,
        ite_eq_right (fun h ↦ hpA ((hmem p hp).2 h))]
      exact (smul_zero _).trans (smul_zero _).symm
  -- the region side is the model region side
  have htw0 : ∀ x ∉ K, DifferentialForm.twistedExtDeriv I η x (ζ x) = 0 := fun x hx ↦
    DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem I hKcl.isOpen_compl
      (fun y hy ↦ by rw [hηK y hy, Pi.zero_apply]) hx
  have hρM0 : ∀ x ∉ K, DifferentialForm.orientedDensity I ζ (fun x ↦ if x ∈ A then
      DifferentialForm.twistedExtDeriv I η x (ζ x) else 0) x = 0 := fun x hx ↦
    Module.Density.ext fun bb ↦ by
    simp only [DifferentialForm.orientedDensity_apply, htw0 x hx, ite_self]
    exact smul_zero _
  have hσ0 : ∀ z ∉ extChartAt I x₀ '' K, DifferentialForm.extDeriv 𝓘(ℝ, E) σ z = 0 :=
    fun z hz ↦ DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem 𝓘(ℝ, E)
      hKE.isClosed.isOpen_compl hσK hz
  have hρE0 : ∀ z ∉ extChartAt I x₀ '' K, DifferentialForm.orientedDensity 𝓘(ℝ, E)
      (fun _ ↦ oE) (fun z ↦ if z ∈ extChartAt I x₀ '' (A ∩ V) then
        DifferentialForm.extDeriv 𝓘(ℝ, E) σ z else 0) z = 0 := fun z hz ↦
    Module.Density.ext fun bb ↦ by
    simp only [DifferentialForm.orientedDensity_apply, hσ0 z hz, ite_self]
    exact smul_zero _
  have hμ := ModelWithCorners.addHaar_extChartAt_target_inter_preimage_boundary_eq_zero
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar I (n := 2)
    two_ne_zero x₀
  have hmt : MeasurableSet (extChartAt I x₀).target := by
    rw [← (inter_eq_left (s := (extChartAt I x₀).target)
      (t := (extChartAt I x₀).symm ⁻¹' (extChartAt I x₀).source)).2
        fun _ hy ↦ (extChartAt I x₀).map_target hy]
    exact (isOpen_extChartAt_source x₀).measurableSet_extChartAt_target_inter I x₀
  have hregion : Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
      if x ∈ A then DifferentialForm.twistedExtDeriv I η x (o x) else 0) =
      Manifold.densityIntegral 𝓘(ℝ, E) (DifferentialForm.orientedDensity 𝓘(ℝ, E) (fun _ ↦ oE)
        fun z ↦ if z ∈ extChartAt I x₀ '' (A ∩ V) then
          DifferentialForm.extDeriv 𝓘(ℝ, E) σ z else 0) := by
    rw [DifferentialForm.orientedDensity_eq_of_odd I (η := fun x o' ↦ if x ∈ A then
      DifferentialForm.twistedExtDeriv I η x o' else 0) (fun x o' ↦ by
        by_cases hx : x ∈ A <;> simp [hx, DifferentialForm.twistedExtDeriv_neg I hodd]) o ζ,
      Manifold.densityIntegral_eq_setIntegral I (x₀ := x₀) fun x hx ↦ hVs (hKV (by
        by_contra hxK
        exact hx (hρM0 x hxK))),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (s := (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' V) hmt inter_subset_left
        fun w hw ↦ by
          simp only [Manifold.chartDensity, hρM0 _ fun h ↦ hw.2 ⟨hw.1, hKV h⟩,
            Module.Density.zero_apply],
      Manifold.densityIntegral_eq_setIntegral 𝓘(ℝ, E) (x₀ := (0 : E))
        (by rw [extChartAt_model_space_eq_id]; exact subset_univ _)]
    refine (setIntegral_congr_ae (hVo.measurableSet_extChartAt_target_inter I x₀) ?_).trans
      ((Manifold.setIntegral_chartDensity_comp I 𝓘(ℝ, E) (f := extChartAt I x₀) (x := x₀)
        (y := (0 : E)) (A := V)
        (fun p hp ↦ ⟨hVs hp, by rw [extChartAt_model_space_eq_id]; exact mem_univ _⟩)
        (hVo.measurableSet_extChartAt_target_inter I x₀)
        (fun p hp ↦ (hψ1.contMDiffAt (hVo.mem_nhds hp)).mdifferentiableAt one_ne_zero)
        ((extChartAt I x₀).injOn.mono hVs)).symm.trans
        (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (by rw [extChartAt_model_space_eq_id]; exact MeasurableSet.univ) inter_subset_left
          fun v hv ↦ ?_).symm)
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with w hw hwV
      exact (hreg _ hwV.2 ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint (I := I)
        _).resolve_right fun hb ↦ hw ⟨hwV.1, hb⟩) _).trans (Module.Density.comap_apply _ _ _).symm
    · unfold Manifold.chartDensity
      exact DFunLike.congr_fun (hρE0 _ fun h ↦ hv.2 ⟨hv.1, image_mono hKV h⟩) _
  -- the boundary side: the parametrization `ψ ∘ f` and the orientation it makes outward-first
  have hbd : (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) =
      DifferentialForm.orientedDensity I₀ (fun y ↦ if ĩ y (o₀ y) = ζ (f y) then o₀ y else -o₀ y)
        (DifferentialForm.pullback I₀ 𝓘(ℝ, E) g' σ) := by
    funext y
    ext bb
    simp only [DifferentialForm.orientedDensity_apply]
    by_cases hyK : f y ∈ K
    · rw [DifferentialForm.pullback_congr_of_eventuallyEq (hgev y hyK),
        DifferentialForm.pullback_comp ((hψ2 _ (hKV hyK)).mdifferentiableAt (by norm_num))
          ((hf y hyK).mdifferentiableAt one_ne_zero),
        DifferentialForm.pullback_apply f
          (DifferentialForm.pullback I 𝓘(ℝ, E) (extChartAt I x₀) σ),
        hpb _ (hKV hyK), DifferentialForm.pullback_apply]
      by_cases hξ : ĩ y (o₀ y) = ζ (f y)
      · rw [ite_eq_left hξ, hξ]
      · rcases (ĩ y (o₀ y)).eq_or_eq_neg (ζ (f y))
          ((Fintype.card_fin _).trans (Fact.out : finrank ℝ E = k + 1).symm) with h | h
        · exact absurd h hξ
        · rw [ite_eq_right hξ, h, hodd]
          simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
            ContinuousAlternatingMap.neg_apply, smul_neg]
          exact (neg_smul _ _).symm.trans
            (congrArg (· • _) (Orientation.frameSign_neg (o₀ y) bb).symm)
    · have hgy : g' y ∉ extChartAt I x₀ '' K := fun h ↦ hyK (hgK y h).1
      rw [DifferentialForm.pullback_apply, DifferentialForm.pullback_apply, hηK _ hyK, hσK _ hgy,
        Pi.zero_apply, ContinuousAlternatingMap.zero_compContinuousLinearMap,
        ContinuousAlternatingMap.zero_compContinuousLinearMap]
      exact (smul_zero _).trans (smul_zero _).symm
  obtain ⟨N, hN, hNo⟩ := hout
  have hg'f : ∀ y, g' y ∈ extChartAt I x₀ '' K → ContMDiffAt I₀ 𝓘(ℝ, E) 1 g' y := fun y hy ↦
    (((hψ2 _ (hKV (hgK y hy).1)).of_le one_le_two).comp y
      (hf y (hgK y hy).1)).congr_of_eventuallyEq (hgev y (hgK y hy).1)
  have hg'i : InjOn g' (g' ⁻¹' (extChartAt I x₀ '' K)) := fun y₁ h₁ y₂ h₂ he ↦
    hfi (hgK y₁ h₁).1 (hgK y₂ h₂).1 ((extChartAt I x₀).injOn (hVs (hKV (hgK y₁ h₁).1))
      (hVs (hKV (hgK y₂ h₂).1)) ((hgK y₁ h₁).2.symm.trans (he.trans (hgK y₂ h₂).2)))
  have hfA : ∀ y, f y ∈ K → f y ∈ A ∩ V := fun y hyK ↦
    ⟨Manifold.regularBoundary_subset I 1 A (hfr y hyK), hKV hyK⟩
  have hg'r : ∀ y, g' y ∈ extChartAt I x₀ '' K → g' y ∈
      (extChartAt I x₀ ∘ g) '' Manifold.regularBoundary 𝓘(ℝ, E) 1 (φ '' (A ∩ V)) :=
    fun y hy ↦ by
      obtain ⟨hyK, hgy⟩ := hgK y hy
      obtain ⟨l, hl, hPl⟩ := hface _ hyK (hfr y hyK)
      refine ⟨φ (f y), Manifold.mem_regularBoundary_of_eventuallyEq_setOf_le hl rfl
        ((hPQ _ (mem_image_of_mem φ (hfA y hyK))).trans hPl), ?_⟩
      rw [hgy, hφψ _ (hKV hyK)]
  have hg'c : Measure.hausdorffMeasure (k : ℝ)
      (((extChartAt I x₀ ∘ g) '' Manifold.regularBoundary 𝓘(ℝ, E) 1 (φ '' (A ∩ V)) ∩
        extChartAt I x₀ '' K) \ range g') = 0 := by
    refine measure_mono_null ?_ (hcov x₀)
    rintro _ ⟨⟨⟨_, hz, rfl⟩, hzK⟩, hzg⟩
    obtain ⟨p, hp, rfl⟩ := Manifold.regularBoundary_subset 𝓘(ℝ, E) 1 _ hz
    rw [hφψ p hp.2] at hzK hzg ⊢
    obtain ⟨q, hqK, hq⟩ := hzK
    refine ⟨p, ⟨⟨⟨Manifold.mem_regularBoundary_of_map_nhdsWithin_eq I (hVo.mem_nhds hp.2) hφ1
      hVi (hVp p hp.2).2.1 ((hVp p hp.2).2.2.trans
        (nhdsWithin_eq_iff_eventuallyEqSet.2 (hPQ _ (mem_image_of_mem φ hp))).symm) hz,
      (extChartAt I x₀).injOn (hVs (hKV hqK)) (hVs hp.2) hq ▸ hqK⟩,
      fun ⟨y, hy⟩ ↦ hzg ⟨y, by rw [hg', ite_eq_left (hy ▸ hp.2), hy]⟩⟩, hVs hp.2⟩, rfl⟩
  have hch : ∀ y, f y ∈ K → ∀ u' : E, (∀ᶠ v in 𝓝 u', ∀ᶠ t in 𝓝[>] (0 : ℝ),
      extChartAt I x₀ (f y) + t • v ∉ (extChartAt I x₀ ∘ g) '' (φ '' (A ∩ V))) →
      ∀ D : E →L[ℝ] E, D = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (f y) →
      ∀ᶠ v in 𝓝 (D.inverse u'), ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
        extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source) := fun y hyK u' hu' D hD ↦ by
    obtain ⟨l, hl, hPl⟩ := hface _ hyK (hfr y hyK)
    obtain ⟨eφ, heφ⟩ := (hVp _ (hKV hyK)).2.1
    obtain ⟨eψ, heψ⟩ := hψd _ (hKV hyK)
    rw [← hφψ _ (hKV hyK)] at hu'
    refine Manifold.outward_of_eventually_le I
      ((hVp _ (hKV hyK)).1.mdifferentiableAt one_ne_zero)
      (mem_map.1 ((hVp _ (hKV hyK)).2.2.le (mem_nhdsWithin_iff_eventually.2
        (hPl.mono fun z hz hzP ↦ hz.mp hzP)))) ?_
    exact (pos_of_eventually_notMem_image hl
      ((hPQ _ (mem_image_of_mem φ (hfA y hyK))).trans hPl) rfl
      (hhV.mono (image_mono inter_subset_right))
      ((hLd _ (hKV hyK) eφ eψ heφ heψ).mono (image_mono inter_subset_right)) hhi
      (hhe _ (mem_image_of_mem _ (mem_image_of_mem φ (hfA y hyK)))) hu').trans_eq (congrArg l
      ((ContinuousLinearEquiv.symm_trans_apply eψ eφ.symm u').trans
        ((DFunLike.congr_fun heφ _).trans (congrArg (mfderiv I 𝓘(ℝ, E) φ (f y))
          ((DFunLike.congr_fun (ContinuousLinearMap.inverse_equiv eψ) u').symm.trans
            (congrArg (fun T : E →L[ℝ] E ↦ T.inverse u') (hD.trans heψ.symm)).symm)))))
  have hDinv : ∀ p ∈ V, ∀ D : E →L[ℝ] E, D = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) p →
      D.IsInvertible := fun p hp D hD ↦ by
    rw [hD]
    exact hψd p hp
  have hDg : ∀ y, f y ∈ K → ∀ D : E →L[ℝ] E, D = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (f y) →
      ∀ v, mfderiv I₀ 𝓘(ℝ, E) g' y v = D (mfderiv I₀ I f y v) := fun y hyK D hD v ↦
    (DFunLike.congr_fun (hgev y hyK).mfderiv_eq v).trans ((mfderiv_comp_apply y
      ((hψ2 _ (hKV hyK)).mdifferentiableAt (by norm_num))
      ((hf y hyK).mdifferentiableAt one_ne_zero) v).trans (DFunLike.congr_fun hD _).symm)
  have hout' : ∀ y, g' y ∈ extChartAt I x₀ '' K → y ∉ N → ∀ (u' : E) (w : Fin k → E₀),
      (∀ᶠ v in 𝓝 u', ∀ᶠ t in 𝓝[>] (0 : ℝ),
        g' y + t • v ∉ (extChartAt I x₀ ∘ g) '' (φ '' (A ∩ V))) →
      (if ĩ y (o₀ y) = ζ (f y) then o₀ y else -o₀ y).frameSign w =
        oE.frameSign (Fin.cons u' fun l ↦ mfderiv I₀ 𝓘(ℝ, E) g' y (w l)) := by
    intro y hy hyN u' w hu'
    obtain ⟨hyK, hgy⟩ := hgK y hy
    rw [hgy] at hu'
    obtain ⟨Dx, hDx⟩ : ∃ D : E →L[ℝ] E, D = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (f y) :=
      ⟨_, rfl⟩
    rw [(funext fun i ↦ Fin.cases ((hDinv _ (hKV hyK) Dx hDx).self_apply_inverse u').symm
        (fun l ↦ hDg y hyK Dx hDx (w l)) i :
        (Fin.cons u' fun l ↦ mfderiv I₀ 𝓘(ℝ, E) g' y (w l) : Fin (k + 1) → E) =
          ⇑Dx ∘ Fin.cons (Dx.inverse u') fun l ↦ mfderiv I₀ I f y (w l)),
      ← Orientation.ite_frameSign_eq_frameSign_comp oE (by rw [hDx]; exact hdet _ (hKV hyK)),
      (by rw [hζ, hDx]; rfl : (if 0 < Dx.det then oE else -oE) = ζ (f y))]
    rcases (ĩ y (o₀ y)).eq_or_eq_neg (ζ (f y))
      ((Fintype.card_fin _).trans (Fact.out : finrank ℝ E = k + 1).symm) with h | h
    · rw [ite_eq_left h, hNo y hyK hyN (o₀ y) _ w (hch y hyK u' hu' Dx hDx), h]
    · rw [ite_eq_right fun h' ↦ Module.Ray.ne_neg_self (ζ (f y)) (h'.symm.trans h),
        Orientation.frameSign_neg, hNo y hyK hyN (o₀ y) _ w (hch y hyK u' hu' Dx hDx), h,
        Orientation.frameSign_neg, neg_neg]
  rw [hregion, ← hhP, DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq hKE
    (fun z hz ↦ ⟨a, b, ℓ, c, hPQ z hz⟩) I.convex_range I.isClosed_range
    (hhV.mono (image_mono inter_subset_right)) (fun z hz ↦ by
      obtain ⟨p, hp, rfl⟩ := hz
      obtain ⟨eφ, heφ⟩ := (hVp p hp.2).2.1
      obtain ⟨eψ, heψ⟩ := hψd p hp.2
      exact ⟨_, (hLd p hp.2 eφ eψ heφ heψ).mono (image_mono inter_subset_right)⟩) hhi
    (fun y hy ↦ hhe y hy.1) (fun z hz ↦ by
      obtain ⟨p, hp, rfl⟩ := hz
      rw [hφψ p hp.2]
      exact extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source (hVs hp.2)))
    hPK hσK hσR oE hg'f hg'i
    (Manifold.isLindelof_of_subset I₀ hL fun y hy ↦ (hgK y hy).1) hg'r hg'c
    (o₀ := fun y ↦ if ĩ y (o₀ y) = ζ (f y) then o₀ y else -o₀ y) ⟨N, hN, hout'⟩, hbd]

open Classical in
/-- Stokes for cutoffs vanishing near `A ∩ frontier K` implies Stokes for the original form.
The chart distance estimate makes the cutoff Leibniz error tend to zero in integral. -/
lemma DifferentialForm.densityIntegral_twistedExtDeriv_eq_of_forall_eq_zero_nhds [T2Space M]
    {A K : Set M} (hK : IsClosed K)
    {x₀ : M} (hKs : K ⊆ (extChartAt I x₀).source)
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
    (o : M → Orientation ℝ E (Fin (k + 1))) (o₀ : M₀ → Orientation ℝ E₀ (Fin k))
    (hst : ∀ χ : E → ℝ, ContDiff ℝ ∞ χ →
      (∀ᶠ z in 𝓝ˢ (extChartAt I x₀ '' (A ∩ frontier K)), χ z = 0) →
      Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
        if x ∈ A then DifferentialForm.twistedExtDeriv I
          (fun x o' ↦ χ (extChartAt I x₀ x) • η x o') x (o x) else 0) =
      Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦
          χ (extChartAt I x₀ x) • η x (ĩ y (o₀ y))) y)) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
        if x ∈ A then DifferentialForm.twistedExtDeriv I η x (o x) else 0) =
      Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) := by
  have hFs : A ∩ frontier K ⊆ A ∩ K := fun p hp ↦ ⟨hp.1, hK.frontier_subset hp.2⟩
  have hF : IsCompact (A ∩ frontier K) := by
    convert hc.inter_right (isClosed_frontier (s := K)) using 1
    ext p
    exact ⟨fun hp ↦ ⟨hFs hp, hp.2⟩, fun hp ↦ ⟨hp.1.1, hp.2⟩⟩
  have hFc : IsCompact (extChartAt I x₀ '' (A ∩ frontier K)) :=
    hF.image_of_continuousOn ((continuousOn_extChartAt x₀).mono (fun p hp ↦ hKs (hFs hp).2))
  rcases (A ∩ frontier K).eq_empty_or_nonempty with hFe | hFne
  · simpa only [one_smul] using hst (fun _ ↦ 1) contDiff_const (by simp [hFe])
  have hFCne : (extChartAt I x₀ '' (A ∩ frontier K)).Nonempty := hFne.image _
  choose χ hχs hχ01 hχ0 hχ1 hχD using fun m : ℕ ↦ exists_contDiff_infDist_cutoff
    (s := extChartAt I x₀ '' (A ∩ frontier K)) (Nat.one_div_pos_of_nat (n := m))
  have hχn : ∀ m, ∀ᶠ z in 𝓝ˢ (extChartAt I x₀ '' (A ∩ frontier K)), χ m z = 0 := fun m ↦
    Filter.mem_of_superset (thickening_mem_nhdsSet _ (Nat.one_div_pos_of_nat (n := m)))
      fun z hz ↦
      hχ0 m z ((mem_thickening_iff_infDist_lt hFCne).1 hz).le
  have hχout : ∀ (m : ℕ) z, z ∉ thickening (3 * (1 / ((m : ℝ) + 1)))
      (extChartAt I x₀ '' (A ∩ frontier K)) → χ m z = 1 := fun m z hz ↦
    hχ1 m z (not_lt.1 fun h ↦ hz ((mem_thickening_iff_infDist_lt hFCne).2 h))
  have hr : Tendsto (fun m : ℕ ↦ 3 * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ)
  have hχlim : ∀ z ∉ extChartAt I x₀ '' (A ∩ frontier K), ∀ᶠ m in atTop, χ m z = 1 :=
    fun z hz ↦ (hr.eventually (eventually_notMem_thickening_of_infEDist_pos
      (by rwa [hFc.isClosed.closure_eq]))).mono fun m hm ↦ hχout m z hm
  have hχx : ∀ m, ∀ x ∈ K, ContMDiffAt I 𝓘(ℝ) 1
      (fun y ↦ χ m (extChartAt I x₀ y)) x := fun m x hx ↦
    ((hχs m).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact hKs hx))
  have hoddm : ∀ m x o', χ m (extChartAt I x₀ x) • η x (-o') =
      -(χ m (extChartAt I x₀ x) • η x o') := fun m x o' ↦ by rw [hodd, smul_neg]
  have hηKm : ∀ m, ∀ x ∉ K, (fun o' ↦ χ m (extChartAt I x₀ x) • η x o') = 0 :=
    fun m x hx ↦ funext fun o' ↦ by
      rw [hηK x hx, Pi.zero_apply, smul_zero]
  have hηm : ∀ m, ∀ x ∈ A ∩ K, ∃ o' : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (χ m (extChartAt I x₀ y) • η y
          (if 0 < (tangentCoordChange I x y y).det then o' else -o'))) x :=
    fun m x hx ↦ (hη x hx).imp fun _ h ↦ (hχx m x hx.2).smul_section h
  let ρ := DifferentialForm.orientedDensity I o fun x ↦
    if x ∈ A then DifferentialForm.twistedExtDeriv I η x (o x) else 0
  let ρm := fun m ↦ DifferentialForm.orientedDensity I o fun x ↦
    if x ∈ A then DifferentialForm.twistedExtDeriv I
      (fun x o' ↦ χ m (extChartAt I x₀ x) • η x o') x (o x) else 0
  let β := DifferentialForm.orientedDensity I₀ o₀ fun y ↦
    DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y
  let βm := fun m ↦ DifferentialForm.orientedDensity I₀ o₀ fun y ↦
    DifferentialForm.pullback I₀ I f (fun x ↦ χ m (extChartAt I x₀ x) • η x (ĩ y (o₀ y))) y
  have hiB : Manifold.DensityIntegrable I₀ β :=
    DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space I hodd hηK hA hc hη
      hf hfi hfr hout o₀
  have hpt : ∀ m y b, βm m y b = χ m (extChartAt I x₀ (f y)) • β y b := fun m y b ↦ by
    simp only [βm, β, DifferentialForm.orientedDensity_apply, DifferentialForm.pullback_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply]
    exact smul_comm _ _ _
  have hBlim : Tendsto (fun m ↦ Manifold.densityIntegral I₀ (βm m)) atTop
      (𝓝 (Manifold.densityIntegral I₀ β)) :=
    (Manifold.densityIntegrable_and_tendsto_densityIntegral I₀ (ρ := βm) (ρ' := β)
      (fun m ↦ DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space I (hoddm m)
        (hηKm m) hA hc (hηm m) hf hfi hfr hout o₀) hiB
      (C := 1) (fun m y b ↦ by
        rw [hpt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 m _).1, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 m _).2)
      (N := ∅) (fun _ ↦ by simp) (fun y _ b ↦ by
        simp only [hpt]
        by_cases hy : β y = 0
        · simp only [hy, Module.Density.zero_apply, smul_zero]
          exact tendsto_const_nhds
        · refine tendsto_const_nhds.congr' ((hχlim (extChartAt I x₀ (f y)) ?_).mono fun m hm ↦ by
            simp only [hm, one_smul])
          rintro ⟨p, hp, hpf⟩
          exact hp.2.2 ((extChartAt I x₀).injOn (hKs (hFs hp).2)
            (hKs (interior_subset (DifferentialForm.mem_interior_of_orientedDensity_pullback_ne_zero
              I hodd hηK hη hfr o₀ hy))) hpf ▸
            DifferentialForm.mem_interior_of_orientedDensity_pullback_ne_zero
              I hodd hηK hη hfr o₀ hy))).2
  let bs := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)
  let τ := fun p ↦ η p (if 0 < (tangentCoordChange I x₀ p p).det then bs.orientation
    else -bs.orientation)
  let μ := bs.addHaar
  let S := extChartAt I x₀ '' (A ∩ K)
  have hSc : IsCompact S := hc.image_of_continuousOn
    ((continuousOn_extChartAt x₀).mono fun p hp ↦ hKs hp.2)
  have hSt : S ⊆ (extChartAt I x₀).target := by
    rintro z ⟨p, hp, rfl⟩
    exact (extChartAt I x₀).map_source (hKs hp.2)
  have hτ : ∀ p ∈ A ∩ K, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun q ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) q (τ q)) p := fun p hp ↦
    (DifferentialForm.contMDiffAt_ite_det_of_odd I hodd (hη p hp).choose_spec
      (if 0 < (tangentCoordChange I x₀ p p).det then bs.orientation else
        -bs.orientation)).congr_of_eventuallyEq
      ((Manifold.eventually_ite_det_tangentCoordChange I (hKs hp.2)
          bs.orientation).mono fun z hz ↦ by simp only [τ, hz])
  have hτ0 : ∀ p ∈ A ∩ frontier K, τ p = 0 := fun p hp ↦
    congrFun (DifferentialForm.eq_zero_of_notMem_interior I hodd hηK
      (hη p (hFs hp)).choose_spec hp.2.2) _
  have hchart : ∀ (θ : Π p : M, Orientation ℝ E (Fin (k + 1)) →
      TangentSpace I p [⋀^Fin k]→L[ℝ] Trivial M W p), (∀ p o', θ p (-o') = -θ p o') →
      ∀ z ∈ S, Manifold.chartDensity I (DifferentialForm.orientedDensity I o fun p ↦
        if p ∈ A then DifferentialForm.twistedExtDeriv I θ p (o p) else 0) x₀ z =
      DifferentialForm.chartRepr I (DifferentialForm.extDeriv I (fun p ↦ θ p
        (if 0 < (tangentCoordChange I x₀ p p).det then bs.orientation else -bs.orientation)))
        x₀ z bs := by
    intro θ hθ z hz
    rcases hz with ⟨p, hp, rfl⟩
    simp only [Manifold.chartDensity, (extChartAt I x₀).left_inv (hKs hp.2)]
    simpa only [bs, Manifold.chartDensity, (extChartAt I x₀).left_inv (hKs hp.2),
      DifferentialForm.orientedDensity_apply, ite_eq_left hp.1,
      Module.Basis.frameSign_orientation, Module.Basis.det_self, sign_one, SignType.coe_one,
      one_smul] using DifferentialForm.chartDensity_twistedExtDeriv I hθ o x₀ bs.orientation
        ((extChartAt I x₀).map_source (hKs hp.2))
  have hiR : Manifold.DensityIntegrable I ρ :=
    DifferentialForm.densityIntegrable_ite_twistedExtDeriv I (Z := ∅) hK hodd hηK
      (fun p hp _ ↦ hA p hp) hc (fun _ ↦ by simp) hη interior_subset subset_rfl o
  have hiRm : ∀ m, Manifold.DensityIntegrable I (ρm m) := fun m ↦
    DifferentialForm.densityIntegrable_ite_twistedExtDeriv I (Z := ∅) hK (hoddm m) (hηKm m)
      (fun p hp _ ↦ hA p hp) hc (fun _ ↦ by simp) (hηm m) interior_subset subset_rfl o
  have hI : IntegrableOn (Manifold.chartDensity I ρ x₀) S μ :=
    (Manifold.integrableOn_chartDensity_target I μ
      hiR.choose_spec.1 hiR.choose_spec.2.1 hiR.choose_spec.2.2 x₀).mono_set hSt
  have hIm : ∀ m, IntegrableOn (Manifold.chartDensity I (ρm m) x₀) S μ := fun m ↦
    (Manifold.integrableOn_chartDensity_target I μ
      (hiRm m).choose_spec.1 (hiRm m).choose_spec.2.1 (hiRm m).choose_spec.2.2 x₀).mono_set hSt
  have hχb : ∀ m z, ‖χ m z • Manifold.chartDensity I ρ x₀ z‖ ≤
      ‖Manifold.chartDensity I ρ x₀ z‖ := fun m z ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 m z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 m z).2
  have hχint : ∀ m, IntegrableOn (fun z ↦ χ m z • Manifold.chartDensity I ρ x₀ z) S μ :=
    fun m ↦ Integrable.mono' hI.norm
      ((hχs m).continuous.aestronglyMeasurable.smul hI.aestronglyMeasurable)
      (Eventually.of_forall (hχb m))
  have hR0 : ∀ z ∈ extChartAt I x₀ '' (A ∩ frontier K), Manifold.chartDensity I ρ x₀ z = 0 := by
    rintro z ⟨p, hp, rfl⟩
    rw [Manifold.chartDensity, (extChartAt I x₀).left_inv (hKs (hFs hp).2)]
    simp only [ρ, DifferentialForm.orientedDensity_apply, ite_eq_left hp.1]
    rw [DifferentialForm.twistedExtDeriv_eq_zero_of_notMem_interior I hK hηK
      (DifferentialForm.contMDiffAt_ite_det_of_odd I hodd (hη p (hFs hp)).choose_spec (o p))
      hp.2.2]
    exact smul_zero _
  have hmainlim : Tendsto (fun m ↦ ∫ z in S, χ m z • Manifold.chartDensity I ρ x₀ z ∂μ)
      atTop (𝓝 (∫ z in S, Manifold.chartDensity I ρ x₀ z ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ (fun m ↦ (hχint m).aestronglyMeasurable)
      hI.norm (fun m ↦ Eventually.of_forall (hχb m)) (Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ extChartAt I x₀ '' (A ∩ frontier K)
        · simp only [hR0 z hz, smul_zero]
          exact tendsto_const_nhds
        · exact tendsto_const_nhds.congr' ((hχlim z hz).mono fun m hm ↦ by
            simp only [hm, one_smul]))
  have herror : Tendsto (fun m ↦ ∫ z in S,
      ‖Manifold.chartDensity I (ρm m) x₀ z - χ m z • Manifold.chartDensity I ρ x₀ z‖ ∂μ)
      atTop (𝓝 0) := by
    refine (DifferentialForm.tendsto_integral_norm_extDeriv_smul_sub I hF
      (fun p hp ↦ hKs (hFs hp).2) hc (fun p hp ↦ hKs hp.2)
      (fun p hp ↦ hτ p (hFs hp)) hτ hτ0
      (r := fun m : ℕ ↦ 3 * (1 / ((m : ℝ) + 1))) (fun m ↦ by positivity) hr
      (fun m ↦ (hχs m).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))
      (fun m z ↦ (hχ01 m z).2) hχout (D := 3) (fun m z ↦ ?_) bs μ).congr fun m ↦ ?_
    · simpa only [NNReal.coe_ofNat, div_mul_eq_div_div, div_self (by norm_num : (3 : ℝ) ≠ 0)]
        using hχD m z
    · exact setIntegral_congr_fun hSc.measurableSet fun z hz ↦ by
        rw [hchart _ (hoddm m) z hz, hchart _ hodd z hz]
  have hRlim : Tendsto (fun m ↦ ∫ z in S, Manifold.chartDensity I (ρm m) x₀ z ∂μ) atTop
      (𝓝 (∫ z in S, Manifold.chartDensity I ρ x₀ z ∂μ)) := by
    rw [← add_zero (∫ z in S, Manifold.chartDensity I ρ x₀ z ∂μ)]
    refine (hmainlim.add (squeeze_zero_norm
      (fun m ↦ norm_integral_le_integral_norm _) herror)).congr fun m ↦ ?_
    rw [← integral_add (f := fun z ↦ χ m z • Manifold.chartDensity I ρ x₀ z)
      (g := fun z ↦ Manifold.chartDensity I (ρm m) x₀ z -
        χ m z • Manifold.chartDensity I ρ x₀ z) (hχint m) ((hIm m).sub (hχint m))]
    exact congrArg _ (funext fun z ↦ add_sub_cancel _ _)
  have hzero : ∀ (θ : Π p : M, Orientation ℝ E (Fin (k + 1)) →
      TangentSpace I p [⋀^Fin k]→L[ℝ] Trivial M W p), (∀ p ∉ K, θ p = 0) → ∀ p ∉ A ∩ K,
      DifferentialForm.orientedDensity I o (fun p ↦
        if p ∈ A then DifferentialForm.twistedExtDeriv I θ p (o p) else 0) p = 0 := by
    intro θ hθ p hp
    ext b
    by_cases hpA : p ∈ A
    · simp only [DifferentialForm.orientedDensity_apply, ite_eq_left hpA]
      rw [DifferentialForm.twistedExtDeriv,
        DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem I hK.isOpen_compl
        (fun q hq ↦ congrFun (hθ q hq) _) (fun hpK ↦ hp ⟨hpA, hpK⟩)]
      exact smul_zero _
    · simp only [DifferentialForm.orientedDensity_apply, ite_eq_right hpA]
      exact smul_zero _
  have hTm : MeasurableSet (extChartAt I x₀).target := by
    rw [← (inter_eq_left (s := (extChartAt I x₀).target)
      (t := (extChartAt I x₀).symm ⁻¹' (extChartAt I x₀).source)).2
        fun _ hy ↦ (extChartAt I x₀).map_target hy]
    exact (isOpen_extChartAt_source x₀).measurableSet_extChartAt_target_inter I x₀
  have hread : ∀ (θ : Π p : M, Orientation ℝ E (Fin (k + 1)) →
      TangentSpace I p [⋀^Fin k]→L[ℝ] Trivial M W p), (∀ p ∉ K, θ p = 0) →
      Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun p ↦
        if p ∈ A then DifferentialForm.twistedExtDeriv I θ p (o p) else 0) =
      ∫ z in S, Manifold.chartDensity I (DifferentialForm.orientedDensity I o fun p ↦
        if p ∈ A then DifferentialForm.twistedExtDeriv I θ p (o p) else 0) x₀ z ∂μ := by
    intro θ hθ
    refine (Manifold.densityIntegral_eq_setIntegral I
      (fun p hp ↦ hKs (by_contra fun hpK ↦ hp (hzero θ hθ p fun h ↦ hpK h.2)))).trans ?_
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hTm hSt fun z hz ↦ ?_
    simp only [Manifold.chartDensity, hzero θ hθ _ (fun hp ↦ hz.2
      ⟨(extChartAt I x₀).symm z, hp, (extChartAt I x₀).right_inv hz.1⟩),
      Module.Density.zero_apply]
  exact (hread η hηK).trans (tendsto_nhds_unique hRlim (hBlim.congr fun m ↦
    (hst (χ m) (hχs m) (hχn m)).symm.trans (hread _ (hηKm m))))

open Classical in
/-- **The Stokes formula with `A` polyhedral at every point of `A ∩ K`** (Bourbaki, *Variétés*
11.3.4): the integral over `A` of the twisted `d η` is the boundary integral along any injective,
outward-first `C¹` parametrization of `∂A ∩ K` up to `H^k`-null sets. The proof reduces by a
partition of unity to straightening charts, and by frontier cutoffs to the second countable
parameter space over the interior of the support of each piece, where
`DifferentialForm.exists_isOpen_densityIntegral_twistedExtDeriv_eq` applies.
`DifferentialForm.densityIntegral_twistedExtDeriv_eq_of_hausdorffMeasure_null` asks `T2Space` only
of an open `U ⊇ A ∩ K`. -/
lemma DifferentialForm.densityIntegral_twistedExtDeriv_eq_of_hausdorffMeasure_null_of_t2Space
    [T2Space M]
    {A K : Set M} (hK : IsClosed K)
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) (hηK : ∀ x ∉ K, η x = 0)
    (hA : ∀ x ∈ A ∩ K, Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hη : ∀ x ∈ A ∩ K, ∃ o : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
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
        DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hfK : ∀ y, f y ∈ K → f y ∈ A ∩ K := fun y hy ↦
    ⟨Manifold.regularBoundary_subset I 1 A (hfr y hy), hy⟩
  have htw : ∀ x ∉ K, ∀ o' : Orientation ℝ E (Fin (k + 1)),
      DifferentialForm.twistedExtDeriv I η x o' = 0 := fun x hx o' ↦
    DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem I hK.isOpen_compl
      (fun y hy ↦ by rw [hηK y hy, Pi.zero_apply]) hx
  rcases (A ∩ K).eq_empty_or_nonempty with hAK | ⟨a₀, ha₀⟩
  · rw [(funext fun x ↦ Module.Density.ext fun bb ↦ by
        by_cases hx : x ∈ A
        · simp only [DifferentialForm.orientedDensity_apply, ite_eq_left hx,
            htw x (fun hxK ↦ eq_empty_iff_forall_notMem.1 hAK x ⟨hx, hxK⟩) (o x)]
          exact smul_zero _
        · simp only [DifferentialForm.orientedDensity_apply, ite_eq_right hx]
          exact smul_zero _ : (DifferentialForm.orientedDensity I o fun x ↦
            if x ∈ A then DifferentialForm.twistedExtDeriv I η x (o x) else 0) = 0),
      (funext fun y ↦ Module.Density.ext fun bb ↦ by
        simp only [DifferentialForm.orientedDensity_apply, DifferentialForm.pullback_apply,
          hηK _ fun h ↦ eq_empty_iff_forall_notMem.1 hAK _ (hfK y h), Pi.zero_apply,
          ContinuousAlternatingMap.zero_compContinuousLinearMap]
        exact smul_zero _ : (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
          DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) = 0),
      Manifold.densityIntegral_zero, Manifold.densityIntegral_zero]
  choose! V hVo hxV hVs hV using fun x (hx : x ∈ A ∩ K) ↦
    DifferentialForm.exists_isOpen_densityIntegral_twistedExtDeriv_eq I (I₀ := I₀) (M₀ := M₀)
      (W := W) (k := k) (hA x hx)
  obtain ⟨K', hK'c, hAK', hK'U⟩ := exists_compact_between hc (isOpen_biUnion hVo)
    fun x hx ↦ mem_biUnion hx (hxV x hx)
  choose cen hcenAK hcenV using fun x' ↦ (_root_.em (x' ∈ K')).elim
    (fun h ↦ (mem_iUnion₂.1 (hK'U h)).imp fun c ⟨hc₁, hc₂⟩ ↦
      (⟨hc₁, fun _ ↦ hc₂⟩ : c ∈ A ∩ K ∧ (x' ∈ K' → x' ∈ V c)))
    fun h ↦ ⟨a₀, ha₀, fun h' ↦ absurd h' h⟩
  have : IsManifold I ((1 : ℕ∞) : WithTop ℕ∞) M := IsManifold.of_le (n := 2) (by norm_num)
  obtain ⟨s, ψ, hψ, hsum⟩ := Manifold.exists_finset_contMDiff_sum_eq_one I (n := 1) (by simp) hK'c
    (fun x' ↦ V (cen x')) fun x' hx' ↦ (hVo _ (hcenAK x')).mem_nhds (hcenV x' hx')
  -- the pieces `ψ j • η`
  have hoddj : ∀ j, ∀ x (o' : Orientation ℝ E (Fin (k + 1))),
      ψ j x • η x (-o') = -(ψ j x • η x o') := fun j x o' ↦ by rw [hodd, smul_neg]
  have hηKj : ∀ j ∈ s, ∀ x ∉ tsupport (ψ j) ∩ K, (fun o' ↦ ψ j x • η x o') = 0 :=
    fun j _ x hx ↦ funext fun o' ↦ by
      by_cases h : x ∈ tsupport (ψ j)
      · simp [hηK x fun hxK ↦ hx ⟨h, hxK⟩]
      · simp [image_eq_zero_of_notMem_tsupport h]
  have hηj : ∀ j ∈ s, ∀ x ∈ A ∩ K, ∃ o' : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (ψ j y • η y
          (if 0 < (tangentCoordChange I x y y).det then o' else -o'))) x := fun j hj x hx ↦
    (hη x hx).imp fun o' ho' ↦ ((hψ j hj).1.contMDiffAt).smul_section ho'
  have hreg : (DifferentialForm.orientedDensity I o fun x ↦
      if x ∈ A then DifferentialForm.twistedExtDeriv I η x (o x) else 0) =
      fun x ↦ ∑ j ∈ s, DifferentialForm.orientedDensity I o (fun x ↦ if x ∈ A then
        DifferentialForm.twistedExtDeriv I (fun x o' ↦ ψ j x • η x o') x (o x) else 0) x := by
    funext x
    ext bb
    simp only [Module.Density.sum_apply, DifferentialForm.orientedDensity_apply]
    rw [← Finset.smul_sum]
    congr 1
    by_cases hx : x ∈ A
    · simp only [ite_eq_left hx]
      by_cases hxK : x ∈ K
      · obtain ⟨o', ho'⟩ := hη x ⟨hx, hxK⟩
        rw [← ContinuousAlternatingMap.sum_apply]
        refine congrArg (fun T ↦ T bb) ((DifferentialForm.extDeriv_congr_of_eventuallyEq I
          (τ := ∑ j ∈ s, fun y ↦ ψ j y • η y
            (if 0 < (tangentCoordChange I x y y).det then o x else -o x)) ?_).trans
          (DifferentialForm.extDeriv_finset_sum I s fun j hj ↦
            (((hψ j hj).1.contMDiffAt).smul_section (DifferentialForm.contMDiffAt_ite_det_of_odd I
              hodd ho' (o x))).mdifferentiableAt one_ne_zero))
        filter_upwards [mem_interior_iff_mem_nhds.1 (hAK' ⟨hx, hxK⟩)] with y hy
        simp only [Finset.sum_apply, ← Finset.sum_smul, hsum y hy, one_smul]
      · rw [htw x hxK]
        refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
        rw [DifferentialForm.twistedExtDeriv,
          DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem I hK.isOpen_compl
            (fun y hy ↦ by simp [hηK y hy]) hxK]
        rfl
    · simp only [ite_eq_right hx]
      exact (Finset.sum_eq_zero fun j _ ↦ rfl).symm
  have hbd : (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) =
      fun y ↦ ∑ j ∈ s, DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ ψ j x • η x (ĩ y (o₀ y))) y) y := by
    funext y
    ext bb
    simp only [Module.Density.sum_apply, DifferentialForm.orientedDensity_apply,
      DifferentialForm.pullback_apply]
    rw [← Finset.smul_sum]
    congr 1
    by_cases hyK : f y ∈ K
    · simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.smul_apply, ← Finset.sum_smul,
        hsum (f y) (interior_subset (hAK' (hfK y hyK))), one_smul]
    · simp [hηK _ hyK]
  obtain ⟨N, hN, hNo⟩ := hout
  rw [hreg, hbd,
    (Manifold.densityIntegrable_finset_sum_and_densityIntegral_finset_sum I s fun j hj ↦
        DifferentialForm.densityIntegrable_ite_twistedExtDeriv I (Z := ∅) hK (hoddj j)
          (fun x hx ↦ hηKj j hj x fun h ↦ hx h.2) (fun x hx _ ↦ hA x hx) hc
          (fun x₀ ↦ by simp) (hηj j hj) interior_subset subset_rfl o).2,
    (Manifold.densityIntegrable_finset_sum_and_densityIntegral_finset_sum I₀ s fun j hj ↦
        DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space I (hoddj j)
          (fun x hx ↦ hηKj j hj x fun h ↦ hx h.2) hA hc
          (hηj j hj) hf hfi hfr ⟨N, hN, hNo⟩ o₀).2]
  apply Finset.sum_congr rfl
  intro j hj
  let Kj := tsupport (ψ j) ∩ K
  have hKj : IsClosed Kj := (isClosed_tsupport _).inter hK
  have hKjc : IsCompact Kj := ((hψ j hj).2.1.isCompact).inter_right hK
  have hKjV : Kj ⊆ V (cen j) := inter_subset_left.trans (hψ j hj).2.2
  have hKjs : Kj ⊆ (extChartAt I (cen j)).source := hKjV.trans (hVs _ (hcenAK j))
  have hcj : IsCompact (A ∩ Kj) := by
    simpa only [Kj, inter_assoc, inter_left_comm, inter_comm] using
      hc.inter_right (isClosed_tsupport (ψ j))
  have : SecondCountableTopology (f ⁻¹' interior Kj) :=
    Manifold.secondCountable_preimage_interior_of_subset_source I (k := k)
      (interior_subset.trans hKjs) (fun y hy ↦ hf y (interior_subset hy).2)
      (hfi.mono (preimage_mono (interior_subset.trans inter_subset_right)))
      (fun y hy ↦ hfr y (interior_subset hy).2)
      ⟨N, hN, fun y hy ↦ hNo y (interior_subset hy).2⟩
  refine DifferentialForm.densityIntegral_twistedExtDeriv_eq_of_forall_eq_zero_nhds I hKj
    hKjs (hoddj j) (hηKj j hj) (fun x hx ↦ hA x ⟨hx.1, hx.2.2⟩) hcj
    (fun x hx ↦ hηj j hj x ⟨hx.1, hx.2.2⟩) (fun y hy ↦ hf y hy.2)
    (hfi.mono (preimage_mono inter_subset_right)) (fun y hy ↦ hfr y hy.2)
    ⟨N, hN, fun y hy ↦ hNo y hy.2⟩ o o₀ ?_
  intro χ hχs hχ0
  obtain ⟨O, hOo, hFO, hOχ⟩ := mem_nhdsSet_iff_exists.1 hχ0
  let U := (extChartAt I (cen j)).source ∩ extChartAt I (cen j) ⁻¹' O
  have hU : IsOpen U := isOpen_extChartAt_preimage' (cen j) hOo
  have hsub : f ⁻¹' (Kj \ U) ⊆ f ⁻¹' interior Kj := fun y hy ↦ by
    by_contra hi
    exact hy.2 ⟨hKjs hy.1, hFO ⟨f y,
      ⟨(hfK y hy.1.2).1, ⟨subset_closure hy.1, hi⟩⟩, rfl⟩⟩
  have hLj : IsLindelof (f ⁻¹' (Kj \ U)) := by
    rw [← inter_eq_right.2 hsub, ← Subtype.image_preimage_coe]
    exact (HereditarilyLindelofSpace.isLindelof _).image continuous_subtype_val
  have hχx : ∀ x ∈ Kj, ContMDiffAt I 𝓘(ℝ) 1
      (fun y ↦ χ (extChartAt I (cen j) y)) x := fun x hx ↦
    (hχs.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact hKjs hx))
  have hθK : ∀ x ∉ Kj \ U, (fun o' ↦
      χ (extChartAt I (cen j) x) • (ψ j x • η x o')) = 0 := fun x hx ↦ funext fun o' ↦ by
    by_cases hxK : x ∈ Kj
    · rw [(hOχ (of_not_not fun h ↦ hx ⟨hxK, h⟩).2 :
        χ (extChartAt I (cen j) x) = 0), zero_smul]
      rfl
    · rw [congrFun (hηKj j hj x hxK) o', Pi.zero_apply, smul_zero]
  refine hV (cen j) (hcenAK j) (hKjc.diff hU) (hKj.sdiff hU)
    (sdiff_subset.trans hKjV) (fun x o' ↦ by rw [hoddj, smul_neg]) hθK
    (fun x hx ↦ (hηj j hj x ⟨hx.1, hx.2.1.2⟩).imp fun _ h ↦
      (hχx x hx.2.1).smul_section h)
    (fun y hy ↦ hf y hy.1.2)
    (hfi.mono (preimage_mono (sdiff_subset.trans inter_subset_right))) hLj
    (fun y hy ↦ hfr y hy.1.2)
    (fun x₁ ↦ measure_mono_null (image_mono
      (s := (Manifold.regularBoundary I 1 A ∩ (Kj \ U)) \ range f ∩ (extChartAt I x₁).source)
      (t := (Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₁).source)
      fun z hz ↦ ⟨⟨⟨hz.1.1.1, hz.1.1.2.1.2⟩, hz.1.2⟩, hz.2⟩)
      (hcov x₁)) ⟨N, hN, fun y hy ↦ hNo y hy.1.2⟩ o o₀

open Classical in
/-- **The Stokes formula in one chart domain off an `H^k`-null set**: for `η` vanishing off a
closed `K` inside the domain of the chart at `x₀`, with `A` polyhedral at the points of `A ∩ K`
off `Z`, and a boundary density dominated by an integrable one, the boundary density is
integrable and the Stokes formula holds. The points of `A ∩ K` where `A` is not polyhedral form a
compact set with `H^k`-null chart image, so the proof applies
`DifferentialForm.densityIntegral_twistedExtDeriv_eq_of_hausdorffMeasure_null_of_t2Space` to
`χ_m η` for capacity cutoffs `χ_m` there and lets `m → ∞`: on the region side the Leibniz defect
is bounded by `‖Dχ_m‖` in the one chart, and on the boundary side the cutoffs tend to `1` off the
preimage of an `H^k`-null set.
`DifferentialForm.densityIntegrable_pullback_and_eq_of_subset_extChartAt_source` drops
`T2Space M`. -/
lemma DifferentialForm.densityIntegrable_pullback_and_eq_of_subset_extChartAt_source_of_t2Space
    [T2Space M] {A K Z : Set M} {x₀ : M} (hK : IsClosed K)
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
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hk : (k : ℝ) < finrank ℝ E := by
    rw [(Fact.out : finrank ℝ E = k + 1)]
    push_cast
    linarith
  -- the exceptional compact set and its chart image
  have hG : IsOpen {x | Manifold.IsLocallyPolyhedralAt I 1 A x} :=
    isOpen_iff_mem_nhds.2 fun x hx ↦ hx.eventually I le_rfl
  have hBc : IsCompact ((A ∩ K) \ {x | Manifold.IsLocallyPolyhedralAt I 1 A x}) := hc.diff hG
  have hBs : (A ∩ K) \ {x | Manifold.IsLocallyPolyhedralAt I 1 A x} ⊆ (extChartAt I x₀).source :=
    fun x hx ↦ hKs hx.1.2
  have hCc : IsCompact
      (extChartAt I x₀ '' ((A ∩ K) \ {x | Manifold.IsLocallyPolyhedralAt I 1 A x})) :=
    hBc.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hBs)
  have hC0 : Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' ((A ∩ K) \ {x | Manifold.IsLocallyPolyhedralAt I 1 A x})) = 0 :=
    measure_mono_null (image_mono fun x hx ↦ (⟨by_contra fun hxZ ↦ hx.2 (hA x hx.1 hxZ),
      hBs hx⟩ : x ∈ Z ∩ (extChartAt I x₀).source)) (hZ x₀)
  set Cc := extChartAt I x₀ '' ((A ∩ K) \ {x | Manifold.IsLocallyPolyhedralAt I 1 A x}) with hCcdef
  set μ := (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar with hμ
  have hCμ : μ Cc = 0 := Measure.addHaar_eq_zero_of_hausdorffMeasure_eq_zero μ hk hC0
  -- the cutoffs
  choose χ hχs hχ01 hχ0 hχ1 hχc hχi using fun m : ℕ ↦
    MeasureTheory.exists_contDiff_cutoff_of_hausdorffMeasure_eq_zero μ hCc
      (by rw [(Fact.out : finrank ℝ E = k + 1)]; push_cast; simpa using hC0)
      (thickening_mem_nhdsSet Cc (Nat.one_div_pos_of_nat (n := m)))
      (Nat.one_div_pos_of_nat (n := m))
  have hχlim : ∀ y ∉ Cc, ∀ᶠ m in atTop, χ m y = 1 := fun y hy ↦ by
    obtain ⟨ε, hε, hεC⟩ := Metric.isOpen_iff.1 hCc.isClosed.isOpen_compl y hy
    obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop m₀] with m hm
    refine hχ1 m y fun h ↦ ?_
    obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 h
    exact hεC (mem_ball.2 ((dist_comm z y).trans_lt (hyz.trans_le
      ((Nat.one_div_le_one_div hm).trans hm₀.le)))) hz
  choose Wo hWo hCW hW0 using fun m ↦ mem_nhdsSet_iff_exists.1 (hχ0 m)
  have hKs' : K ⊆ (chartAt H x₀).source := fun x hx ↦ by
    rw [← extChartAt_source I]
    exact hKs hx
  have hO : ∀ m, IsOpen ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Wo m) := fun m ↦
    isOpen_extChartAt_preimage' x₀ (hWo m)
  -- the cut-off forms `χ_m η`, vanishing off `K \ O_m`, polyhedral along `A ∩ (K \ O_m)`
  have hχx : ∀ m, ∀ x ∈ (extChartAt I x₀).source,
      ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ χ m (extChartAt I x₀ y)) x := fun m x hx ↦
    ((hχs m).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (by rwa [← extChartAt_source I]))
  have hoddm : ∀ m x (o' : Orientation ℝ E (Fin (k + 1))),
      χ m (extChartAt I x₀ x) • η x (-o') = -(χ m (extChartAt I x₀ x) • η x o') :=
    fun m x o' ↦ by rw [hodd, smul_neg]
  have hηKm : ∀ m, ∀ x ∉ K \ ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Wo m),
      (fun o' ↦ χ m (extChartAt I x₀ x) • η x o') = 0 := fun m x hx ↦ funext fun o' ↦ by
    by_cases hxK : x ∈ K
    · rw [(hW0 m (of_not_not fun h ↦ hx ⟨hxK, h⟩).2 : χ m (extChartAt I x₀ x) = 0), zero_smul]
      rfl
    · simp [hηK x hxK]
  have hAm : ∀ m, ∀ x ∈ A ∩ (K \ ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Wo m)),
      Manifold.IsLocallyPolyhedralAt I 1 A x := fun m x hx ↦
    by_contra fun hG ↦ hx.2.2 ⟨hBs ⟨⟨hx.1, hx.2.1⟩, hG⟩,
      hCW m (mem_image_of_mem _ ⟨⟨hx.1, hx.2.1⟩, hG⟩)⟩
  have hcm : ∀ m, IsCompact (A ∩ (K \ ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Wo m))) :=
    fun m ↦ by
      rw [← inter_sdiff_assoc]
      exact hc.diff (hO m)
  have hηm : ∀ m, ∀ x ∈ A ∩ (K \ ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Wo m)),
      ∃ o' : Orientation ℝ E (Fin (k + 1)), ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) y (χ m (extChartAt I x₀ y) • η y
          (if 0 < (tangentCoordChange I x y y).det then o' else -o'))) x := fun m x hx ↦
    (hη x ⟨hx.1, hx.2.1⟩).imp fun _ h ↦ (hχx m x (hKs hx.2.1)).smul_section h
  obtain ⟨N, hN, hNo⟩ := hout
  have hcovm : ∀ m, ∀ x₁ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₁ ''
      ((Manifold.regularBoundary I 1 A ∩ (K \ ((extChartAt I x₀).source ∩
        extChartAt I x₀ ⁻¹' Wo m))) \ range f ∩ (extChartAt I x₁).source)) = 0 := fun m x₁ ↦
    measure_mono_null (image_mono fun z hz ↦ (⟨⟨⟨hz.1.1.1, hz.1.1.2.1⟩, hz.1.2⟩, hz.2⟩ :
      z ∈ (Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₁).source)) (hcov x₁)
  -- a carried orientation
  obtain ⟨o₁, -⟩ : ∃ o₁ : Orientation ℝ E (Fin (k + 1)), True := ⟨(finBasisOfFinrankEq ℝ E
    (Fact.out : finrank ℝ E = k + 1)).orientation, trivial⟩
  obtain ⟨oc, hoc⟩ : ∃ oc : M → Orientation ℝ E (Fin (k + 1)),
      oc = fun p ↦ if 0 < (tangentCoordChange I x₀ p p).det then o₁ else -o₁ := ⟨_, rfl⟩
  -- Stokes for each `χ_m η`
  have hstokes : ∀ m, Manifold.densityIntegral I (DifferentialForm.orientedDensity I oc fun x ↦
      if x ∈ A then DifferentialForm.twistedExtDeriv I
        (fun x o' ↦ χ m (extChartAt I x₀ x) • η x o') x (oc x) else 0) =
      Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ χ m (extChartAt I x₀ x) • η x (ĩ y (o₀ y)))
          y) := fun m ↦
    DifferentialForm.densityIntegral_twistedExtDeriv_eq_of_hausdorffMeasure_null_of_t2Space I
      (hK.sdiff (hO m)) (hoddm m) (hηKm m) (hAm m) (hcm m) (hηm m) (fun y hy ↦ hf y hy.1)
      (hfi.mono (preimage_mono sdiff_subset))
      (fun y hy ↦ hfr y hy.1)
      (hcovm m) ⟨N, hN, fun y hy ↦ hNo y hy.1⟩ oc o₀
  -- the boundary side: dominated convergence on `M₀`
  have hpt : ∀ m y b, DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ χ m (extChartAt I x₀ x) • η x (ĩ y (o₀ y))) y) y
        b = χ m (extChartAt I x₀ (f y)) • DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
          DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) y b := fun m y b ↦ by
    simp only [DifferentialForm.orientedDensity_apply, DifferentialForm.pullback_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply]
    exact smul_comm _ _ _
  have hDf : ∀ q, f q ∈ K → q ∉ N → Injective (mfderiv I₀ I f q) := fun q hq hqN ↦
    (Manifold.injective_mfderiv_and_mem_range_iff I
      (Manifold.exists_outward_of_mem_regularBoundary I (hfr q hq)).choose_spec.1
      fun u hu ξ' w ↦ hNo q hq hqN ξ' u w
        ((Manifold.exists_outward_of_mem_regularBoundary I (hfr q hq)).choose_spec.2 u hu)).1
  have hNC : ∀ y₀ : M₀, Measure.addHaar ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹'
      ({q | f q ∈ K ∧ Injective (mfderiv I₀ I f q)} ∩ (extChartAt I x₀ ∘ f) ⁻¹' Cc)) = 0 :=
    Manifold.addHaar_extChartAt_target_inter_preimage_eq_zero_of_hausdorffMeasure I₀
      (Fact.out : finrank ℝ E₀ = k) (g := extChartAt I x₀ ∘ f)
      (T := {q | f q ∈ K ∧ Injective (mfderiv I₀ I f q)}) (Z := Cc)
      (fun q hq ↦ (contMDiffAt_extChartAt' (hKs' hq.1)).comp q (hf q hq.1))
      (fun q hq ↦ by
        obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := I) (hKs hq.1)
        rw [mfderiv_comp q (mdifferentiableAt_extChartAt (hKs' hq.1))
          ((hf q hq.1).mdifferentiableAt one_ne_zero), ContinuousLinearMap.coe_comp, ← he]
        exact e.injective.comp hq.2) hC0
  obtain ⟨hiB, hBlim⟩ := Manifold.densityIntegrable_and_tendsto_densityIntegral I₀
    (ρ := fun m ↦ DifferentialForm.orientedDensity I₀ o₀ (fun y ↦ DifferentialForm.pullback I₀ I f
      (fun x ↦ χ m (extChartAt I x₀ x) • η x (ĩ y (o₀ y))) y))
    (ρ' := DifferentialForm.orientedDensity I₀ o₀ (fun y ↦ DifferentialForm.pullback I₀ I f
      (fun x ↦ η x (ĩ y (o₀ y))) y))
    (fun m ↦ DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space I (hoddm m)
      (hηKm m) (hAm m) (hcm m) (hηm m)
      (fun y hy ↦ hf y hy.1) (hfi.mono (preimage_mono sdiff_subset)) (fun y hy ↦ hfr y hy.1)
      ⟨N, hN, fun y hy ↦ hNo y hy.1⟩ o₀) hρ₀
    (fun m y b ↦ by
      rw [hpt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 m _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 m _).2).trans (hdom y b))
    (N := N ∪ ({q | f q ∈ K ∧ Injective (mfderiv I₀ I f q)} ∩ (extChartAt I x₀ ∘ f) ⁻¹' Cc))
    (fun y₀ ↦ measure_mono_null (fun z hz ↦ hz.2.elim (fun h ↦ Or.inl ⟨hz.1, h⟩)
      fun h ↦ Or.inr ⟨hz.1, h⟩) (measure_union_null (hN y₀) (hNC y₀)))
    (fun y hy b ↦ by
      simp only [hpt]
      by_cases hyK : f y ∈ K
      · exact tendsto_const_nhds.congr' ((hχlim (extChartAt I x₀ (f y)) fun h ↦ hy (Or.inr
          ⟨⟨hyK, hDf y hyK
          fun h' ↦ hy (Or.inl h')⟩, h⟩)).mono fun m hm ↦ by simp only [hm, one_smul])
      · simp only [DifferentialForm.orientedDensity_pullback_eq_zero_of_eq_zero I o₀
          (hηK _ hyK), Module.Density.zero_apply, smul_zero]
        exact tendsto_const_nhds)
  -- the region side, read in the one chart at `x₀`
  have hTm : MeasurableSet (extChartAt I x₀).target := by
    rw [← (inter_eq_left (s := (extChartAt I x₀).target)
      (t := (extChartAt I x₀).symm ⁻¹' (extChartAt I x₀).source)).2
        fun _ hy ↦ (extChartAt I x₀).map_target hy]
    exact (isOpen_extChartAt_source x₀).measurableSet_extChartAt_target_inter I x₀
  have htwK : ∀ x ∉ K, ∀ o' : Orientation ℝ E (Fin (k + 1)),
      DifferentialForm.twistedExtDeriv I η x o' = 0 := fun x hx o' ↦
    DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem I hK.isOpen_compl
      (fun y hy ↦ by rw [hηK y hy, Pi.zero_apply]) hx
  have htwKm : ∀ m, ∀ x ∉ K, ∀ o' : Orientation ℝ E (Fin (k + 1)),
      DifferentialForm.twistedExtDeriv I (fun x o' ↦ χ m (extChartAt I x₀ x) • η x o') x o' = 0 :=
    fun m x hx o' ↦ DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem I hK.isOpen_compl
      (fun y hy ↦ by simp [hηK y hy]) hx
  have hτd : ∀ p ∈ A ∩ K, MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W))
      (fun q ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) q
        (η q (if 0 < (tangentCoordChange I x₀ q q).det then o₁ else -o₁))) p := fun p hp ↦
    ((DifferentialForm.contMDiffAt_ite_det_of_odd I hodd (hη p hp).choose_spec
      (if 0 < (tangentCoordChange I x₀ p p).det then o₁ else -o₁)).congr_of_eventuallyEq
      ((Manifold.eventually_ite_det_tangentCoordChange I (hKs hp.2) o₁).mono fun z hz ↦ by
        simp only [hz])).mdifferentiableAt one_ne_zero
  set bs := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1) with hbs
  choose R hR using fun i : Fin (k + 1) ↦ hc.exists_bound_of_continuousOn fun p hp ↦
    (DifferentialForm.continuousAt_apply_tangentCoordChange I hodd (hKs hp.2)
      (hη p hp).choose_spec o₁ (w := fun _ ↦ Fin.removeNth i ⇑bs)
      continuousAt_const).continuousWithinAt
  have hCst : 0 ≤ ∑ i, ‖bs i‖ * max (R i) 0 := by positivity
  have hfs : ∀ (o' : Orientation ℝ E (Fin (k + 1))) (v : Fin (k + 1) → E), ‖o'.frameSign v‖ ≤ 1 :=
    fun o' v ↦ by
      unfold Orientation.frameSign
      rcases SignType.sign (Module.Ray.someVector o' v) with _ | _ | _ <;> simp
  have hzRm : ∀ m x, ¬(x ∈ A ∧ x ∈ K) → DifferentialForm.orientedDensity I oc (fun x ↦
      if x ∈ A then DifferentialForm.twistedExtDeriv I
        (fun x o' ↦ χ m (extChartAt I x₀ x) • η x o') x (oc x) else 0) x = 0 :=
    fun m x hx ↦ Module.Density.ext fun b ↦ by
      by_cases hxA : x ∈ A
      · simp only [DifferentialForm.orientedDensity_apply, ite_eq_left hxA,
          htwKm m x fun h ↦ hx ⟨hxA, h⟩,
          ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero,
          Module.Density.zero_apply]
      · simp only [DifferentialForm.orientedDensity_apply, ite_eq_right hxA,
          ContinuousAlternatingMap.coe_zero,
          Pi.zero_apply, smul_zero,
          Module.Density.zero_apply]
  have hzR : ∀ x, ¬(x ∈ A ∧ x ∈ K) → DifferentialForm.orientedDensity I oc (fun x ↦
      if x ∈ A then DifferentialForm.twistedExtDeriv I η x (oc x) else 0) x = 0 :=
    fun x hx ↦ Module.Density.ext fun b ↦ by
      by_cases hxA : x ∈ A
      · simp only [DifferentialForm.orientedDensity_apply, ite_eq_left hxA,
          htwK x fun h ↦ hx ⟨hxA, h⟩,
          ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero,
          Module.Density.zero_apply]
      · simp only [DifferentialForm.orientedDensity_apply, ite_eq_right hxA,
          ContinuousAlternatingMap.coe_zero,
          Pi.zero_apply, smul_zero,
          Module.Density.zero_apply]
  have hdef : ∀ m, ∀ y ∈ (extChartAt I x₀).target, ‖Manifold.chartDensity I
      (DifferentialForm.orientedDensity I oc fun x ↦
        if x ∈ A then DifferentialForm.twistedExtDeriv I
          (fun x o' ↦ χ m (extChartAt I x₀ x) • η x o') x (oc x) else 0) x₀ y - χ m y •
      Manifold.chartDensity I (DifferentialForm.orientedDensity I oc fun x ↦
        if x ∈ A then DifferentialForm.twistedExtDeriv I η x (oc x) else 0) x₀ y‖ ≤
        (∑ i, ‖bs i‖ * max (R i) 0) * ‖fderiv ℝ (χ m) y‖ := by
    intro m y hy
    simp only [Manifold.chartDensity]
    generalize hq : (extChartAt I x₀).symm y = p
    obtain ⟨hp, rfl⟩ : p ∈ (extChartAt I x₀).source ∧ extChartAt I x₀ p = y :=
      hq ▸ ⟨(extChartAt I x₀).map_target hy, (extChartAt I x₀).right_inv hy⟩
    by_cases hpAK : p ∈ A ∧ p ∈ K
    · simp only [DifferentialForm.orientedDensity_apply, hoc, ite_eq_left hpAK.1]
      rw [DifferentialForm.twistedExtDeriv_ite_eq_extDeriv I _ hp o₁,
        DifferentialForm.twistedExtDeriv_ite_eq_extDeriv I η hp o₁,
        smul_comm (χ m (extChartAt I x₀ p)), ← smul_sub, norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hfs _ _)).trans
        ((DifferentialForm.norm_extDeriv_smul_extChartAt_sub_le I hp
          ((hχs m).differentiable (by simp) _) (hτd p hpAK) ⇑bs).trans ?_)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left ((hR i p hpAK).trans (le_max_left _ _))
          (norm_nonneg _)) (norm_nonneg _)
    · rw [hzRm m p hpAK, hzR p hpAK]
      simp only [Module.Density.zero_apply, smul_zero, sub_zero, norm_zero]
      exact mul_nonneg hCst (norm_nonneg _)
  -- integrability and the one-chart reading of both region sides
  have hiRm : ∀ m, Manifold.DensityIntegrable I (DifferentialForm.orientedDensity I oc fun x ↦
      if x ∈ A then DifferentialForm.twistedExtDeriv I
        (fun x o' ↦ χ m (extChartAt I x₀ x) • η x o') x (oc x) else 0) := fun m ↦
    DifferentialForm.densityIntegrable_ite_twistedExtDeriv I (Z := ∅) (hK.sdiff (hO m)) (hoddm m)
      (hηKm m) (fun x hx _ ↦ hAm m x hx) (hcm m) (fun x₁ ↦ by simp) (hηm m)
      interior_subset subset_rfl oc
  have hiR : Manifold.DensityIntegrable I (DifferentialForm.orientedDensity I oc fun x ↦
      if x ∈ A then DifferentialForm.twistedExtDeriv I η x (oc x) else 0) :=
    DifferentialForm.densityIntegrable_ite_twistedExtDeriv I hK hodd hηK
      hA hc
      (fun x₁ ↦ Measure.addHaar_eq_zero_of_hausdorffMeasure_eq_zero _ hk (hZ x₁)) hη
      interior_subset subset_rfl oc
  have hIm : ∀ m, IntegrableOn (Manifold.chartDensity I (DifferentialForm.orientedDensity I oc
      fun x ↦ if x ∈ A then DifferentialForm.twistedExtDeriv I
        (fun x o' ↦ χ m (extChartAt I x₀ x) • η x o') x (oc x) else 0) x₀)
      (extChartAt I x₀).target μ := fun m ↦
    Manifold.integrableOn_chartDensity_target I μ
      (hiRm m).choose_spec.1 (hiRm m).choose_spec.2.1 (hiRm m).choose_spec.2.2 x₀
  have hI : IntegrableOn (Manifold.chartDensity I (DifferentialForm.orientedDensity I oc
      fun x ↦ if x ∈ A then DifferentialForm.twistedExtDeriv I η x (oc x) else 0) x₀)
      (extChartAt I x₀).target μ :=
    Manifold.integrableOn_chartDensity_target I μ
      hiR.choose_spec.1 hiR.choose_spec.2.1 hiR.choose_spec.2.2 x₀
  have hχb : ∀ m y, ‖χ m y • Manifold.chartDensity I (DifferentialForm.orientedDensity I oc
      fun x ↦ if x ∈ A then DifferentialForm.twistedExtDeriv I η x (oc x) else 0) x₀ y‖ ≤
      ‖Manifold.chartDensity I (DifferentialForm.orientedDensity I oc
        fun x ↦ if x ∈ A then DifferentialForm.twistedExtDeriv I η x (oc x) else 0) x₀ y‖ :=
    fun m y ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 m y).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 m y).2
  have hχint : ∀ m, IntegrableOn (fun y ↦ χ m y • Manifold.chartDensity I
      (DifferentialForm.orientedDensity I oc fun x ↦
        if x ∈ A then DifferentialForm.twistedExtDeriv I η x (oc x) else 0) x₀ y)
      (extChartAt I x₀).target μ := fun m ↦
    Integrable.mono' hI.norm ((hχs m).continuous.aestronglyMeasurable.smul hI.aestronglyMeasurable)
      (Eventually.of_forall (hχb m))
  have hDχ : ∀ m, Integrable (fun y ↦ ‖fderiv ℝ (χ m) y‖) μ := fun m ↦
    ((hχs m).continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport (hχc m).norm
  have hRlim : Tendsto (fun m ↦ ∫ y in (extChartAt I x₀).target, Manifold.chartDensity I
      (DifferentialForm.orientedDensity I oc fun x ↦
        if x ∈ A then DifferentialForm.twistedExtDeriv I
          (fun x o' ↦ χ m (extChartAt I x₀ x) • η x o') x (oc x) else 0) x₀ y ∂μ) atTop
      (𝓝 (∫ y in (extChartAt I x₀).target, Manifold.chartDensity I
        (DifferentialForm.orientedDensity I oc fun x ↦
          if x ∈ A then DifferentialForm.twistedExtDeriv I η x (oc x) else 0) x₀ y ∂μ)) := by
    rw [← add_zero (∫ y in (extChartAt I x₀).target, Manifold.chartDensity I
        (DifferentialForm.orientedDensity I oc fun x ↦
          if x ∈ A then DifferentialForm.twistedExtDeriv I η x (oc x) else 0) x₀ y ∂μ)]
    refine ((tendsto_integral_of_dominated_convergence (F := fun m y ↦ χ m y •
      Manifold.chartDensity I (DifferentialForm.orientedDensity I oc fun x ↦
        if x ∈ A then DifferentialForm.twistedExtDeriv I η x (oc x) else 0) x₀ y)
      (f := Manifold.chartDensity I (DifferentialForm.orientedDensity I oc fun x ↦
        if x ∈ A then DifferentialForm.twistedExtDeriv I η x (oc x) else 0) x₀) _
      (fun m ↦ (hχint m).aestronglyMeasurable)
      hI.norm (fun m ↦ Eventually.of_forall (hχb m)) (ae_restrict_of_ae
        ((measure_eq_zero_iff_ae_notMem.1 hCμ).mono fun y hy ↦ tendsto_const_nhds.congr'
          ((hχlim y hy).mono fun m hm ↦ by simp only [hm, one_smul])))).add
      (squeeze_zero_norm (a := fun m : ℕ ↦ (∑ i, ‖bs i‖ * max (R i) 0) * (1 / ((m : ℝ) + 1)))
        (fun m ↦ (norm_integral_le_of_norm_le ((hDχ m).const_mul _).integrableOn
        ((ae_restrict_iff' hTm).2 (Eventually.of_forall (hdef m)))).trans
          ((setIntegral_le_integral ((hDχ m).const_mul _) (Eventually.of_forall fun y ↦
            mul_nonneg hCst (norm_nonneg _))).trans (by
              rw [integral_const_mul]
              exact mul_le_mul_of_nonneg_left (hχi m).le hCst)))
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
                (∑ i, ‖bs i‖ * max (R i) 0)))).congr fun m ↦ ?_
    rw [← integral_add (f := fun y ↦ χ m y • Manifold.chartDensity I
      (DifferentialForm.orientedDensity I oc fun x ↦
        if x ∈ A then DifferentialForm.twistedExtDeriv I η x (oc x) else 0) x₀ y)
      (g := fun y ↦ Manifold.chartDensity I (DifferentialForm.orientedDensity I oc fun x ↦
        if x ∈ A then DifferentialForm.twistedExtDeriv I
          (fun x o' ↦ χ m (extChartAt I x₀ x) • η x o') x (oc x) else 0) x₀ y - χ m y •
        Manifold.chartDensity I (DifferentialForm.orientedDensity I oc fun x ↦
          if x ∈ A then DifferentialForm.twistedExtDeriv I η x (oc x) else 0) x₀ y)
      (hχint m) ((hIm m).sub (hχint m))]
    exact congrArg _ (funext fun y ↦ add_sub_cancel _ _)
  refine ⟨hiB, (congrArg (Manifold.densityIntegral I) (DifferentialForm.orientedDensity_eq_of_odd I
    (η := fun x o' ↦ if x ∈ A then DifferentialForm.twistedExtDeriv I η x o' else 0)
    (fun x o' ↦ ?_) o oc)).trans ((Manifold.densityIntegral_eq_setIntegral I fun x hx ↦
      hKs (Classical.byContradiction fun hxK ↦ hx (hzR x fun h ↦ hxK h.2))).trans
      (tendsto_nhds_unique hRlim (hBlim.congr fun m ↦ ((hstokes m).symm.trans
        (Manifold.densityIntegral_eq_setIntegral I fun x hx ↦ hKs (Classical.byContradiction
          fun hxK ↦ hx (hzRm m x fun h ↦ hxK h.2)))))))⟩
  by_cases hx : x ∈ A
  · simp only [ite_eq_left hx]
    exact DifferentialForm.twistedExtDeriv_neg I hodd x o'
  · simp only [ite_eq_right hx, neg_zero]

open Classical in
/-- **The Stokes formula for a locally polyhedral set** (Bourbaki, *Variétés* 11.3.4), for a
twisted `k`-form `η`, odd in the orientation, so that no orientation of `M` is asked. `A` is
locally polyhedral through `C¹` straightenings at the points of the compact `A ∩ K` off a set `Z`
whose chart images are `H^k`-null (`K` closed, `η` zero off `K` and `C¹` along `A ∩ K`). The
boundary term is one integral along any `f : M₀ → M`, `C¹` and injective over `K`, mapping
`f ⁻¹' K` into `∂A`, missing only an `H^k`-null part of `∂A ∩ K`, and pulled back by the
orientation `ĩ` of `f` that is outward-first (11.2.1) off a chart-null set of `M₀`. The boundary
density is asked integrable (`hbi`); at `Z = ∅` this is
`DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space`. Both sides are read
against arbitrary orientation fields `o`, `o₀` (`DifferentialForm.orientedDensity_eq_of_odd`), and
no Lindelöf hypothesis on `f ⁻¹' K` is asked (`Manifold.secondCountable_preimage_interior`).

The proof splits `η` by a finite partition of unity into chart domains near `A ∩ K` and applies
`DifferentialForm.densityIntegrable_pullback_and_eq_of_subset_extChartAt_source_of_t2Space` to
each piece, whose boundary density is dominated by that of `η`.
`DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback` asks `T2Space` only
of an open `U ⊇ A ∩ K`. Each hypothesis on `η` and `f` is forced, in
`DifferentialForm.MainHypothesesWitness`: `hodd` by `not_odd_ηe`, `hηK` by
`not_eq_zero_of_notMem_empty`, `hfi` by `not_injOn_fd`, `hfr` by `not_hfr_fi`, `hcov` by
`not_hcov_fc5` and `hout` by `not_hout_neg`. -/
lemma DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback_of_t2Space
    [T2Space M]
    {A K Z : Set M} (hK : IsClosed K)
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) (hηK : ∀ x ∉ K, η x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hη : ∀ x ∈ A ∩ K, ∃ o : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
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
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hfK : ∀ y, f y ∈ K → f y ∈ A ∩ K := fun y hy ↦
    ⟨Manifold.regularBoundary_subset I 1 A (hfr y hy), hy⟩
  have htw : ∀ x ∉ K, ∀ o' : Orientation ℝ E (Fin (k + 1)),
      DifferentialForm.twistedExtDeriv I η x o' = 0 := fun x hx o' ↦
    DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem I hK.isOpen_compl
      (fun y hy ↦ by rw [hηK y hy, Pi.zero_apply]) hx
  obtain ⟨K', hK'c, hAK'⟩ := exists_compact_superset hc
  have : IsManifold I ((1 : ℕ∞) : WithTop ℕ∞) M := IsManifold.of_le (n := 2) (by norm_num)
  obtain ⟨s, ψ, hψ, hsum⟩ := Manifold.exists_finset_contMDiff_sum_eq_one I (n := 1) (by simp) hK'c
    (fun x ↦ (extChartAt I x).source) fun x _ ↦ extChartAt_source_mem_nhds x
  -- the pieces `ψ j • η`
  have hoddj : ∀ j, ∀ x (o' : Orientation ℝ E (Fin (k + 1))),
      ψ j x • η x (-o') = -(ψ j x • η x o') := fun j x o' ↦ by rw [hodd, smul_neg]
  have hηKj : ∀ j ∈ s, ∀ x ∉ K ∩ tsupport (ψ j), (fun o' ↦ ψ j x • η x o') = 0 :=
    fun j _ x hx ↦ funext fun o' ↦ by
      by_cases h : x ∈ tsupport (ψ j)
      · simp [hηK x fun hxK ↦ hx ⟨hxK, h⟩]
      · simp [image_eq_zero_of_notMem_tsupport h]
  have hηj : ∀ j ∈ s, ∀ x ∈ A ∩ K, ∃ o' : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (ψ j y • η y
          (if 0 < (tangentCoordChange I x y y).det then o' else -o'))) x := fun j hj x hx ↦
    (hη x hx).imp fun o' ho' ↦ ((hψ j hj).1.contMDiffAt).smul_section ho'
  have hreg : (DifferentialForm.orientedDensity I o fun x ↦
      if x ∈ A then DifferentialForm.twistedExtDeriv I η x (o x) else 0) =
      fun x ↦ ∑ j ∈ s, DifferentialForm.orientedDensity I o (fun x ↦ if x ∈ A then
        DifferentialForm.twistedExtDeriv I (fun x o' ↦ ψ j x • η x o') x (o x) else 0) x := by
    funext x
    ext bb
    simp only [Module.Density.sum_apply, DifferentialForm.orientedDensity_apply]
    rw [← Finset.smul_sum]
    congr 1
    by_cases hx : x ∈ A
    · simp only [ite_eq_left hx]
      by_cases hxK : x ∈ K
      · obtain ⟨o', ho'⟩ := hη x ⟨hx, hxK⟩
        rw [← ContinuousAlternatingMap.sum_apply]
        refine congrArg (fun T ↦ T bb) ((DifferentialForm.extDeriv_congr_of_eventuallyEq I
          (τ := ∑ j ∈ s, fun y ↦ ψ j y • η y
            (if 0 < (tangentCoordChange I x y y).det then o x else -o x)) ?_).trans
          (DifferentialForm.extDeriv_finset_sum I s fun j hj ↦
            (((hψ j hj).1.contMDiffAt).smul_section (DifferentialForm.contMDiffAt_ite_det_of_odd I
              hodd ho' (o x))).mdifferentiableAt one_ne_zero))
        filter_upwards [mem_interior_iff_mem_nhds.1 (hAK' ⟨hx, hxK⟩)] with y hy
        simp only [Finset.sum_apply, ← Finset.sum_smul, hsum y hy, one_smul]
      · rw [htw x hxK]
        refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
        rw [DifferentialForm.twistedExtDeriv,
          DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem I hK.isOpen_compl
            (fun y hy ↦ by simp [hηK y hy]) hxK]
        rfl
    · simp only [ite_eq_right hx]
      exact (Finset.sum_eq_zero fun j _ ↦ rfl).symm
  have hbd : (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) =
      fun y ↦ ∑ j ∈ s, DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ ψ j x • η x (ĩ y (o₀ y))) y) y := by
    funext y
    ext bb
    simp only [Module.Density.sum_apply, DifferentialForm.orientedDensity_apply,
      DifferentialForm.pullback_apply]
    rw [← Finset.smul_sum]
    congr 1
    by_cases hyK : f y ∈ K
    · simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.smul_apply, ← Finset.sum_smul,
        hsum (f y) (interior_subset (hAK' (hfK y hyK))), one_smul]
    · simp [hηK _ hyK]
  -- each piece: Stokes in one chart domain, its boundary side dominated by that of `η`
  have hpt : ∀ j y bb, DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ ψ j x • η x (ĩ y (o₀ y))) y) y bb =
        ψ j (f y) • DifferentialForm.orientedDensity I₀ o₀ (fun y ↦
          DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y (o₀ y))) y) y bb := fun j y bb ↦ by
    simp only [DifferentialForm.orientedDensity_apply, DifferentialForm.pullback_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply]
    exact smul_comm _ _ _
  choose! Cψ hCψ using fun j (hj : j ∈ s) ↦
    (hψ j hj).2.1.exists_bound_of_continuous (hψ j hj).1.continuous
  obtain ⟨N, hN, hNo⟩ := hout
  have hloc := fun j (hj : j ∈ s) ↦
    DifferentialForm.densityIntegrable_pullback_and_eq_of_subset_extChartAt_source_of_t2Space I
      (x₀ := j)
      (hK.inter (isClosed_tsupport _)) (inter_subset_right.trans (hψ j hj).2.2) (hoddj j)
      (hηKj j hj) (fun x hx hxZ ↦ hA x ⟨hx.1, hx.2.1⟩ hxZ)
      (inter_assoc A K _ ▸ hc.inter_right (isClosed_tsupport _)) hZ
      (fun x hx ↦ hηj j hj x ⟨hx.1, hx.2.1⟩) (fun y hy ↦ hf y hy.1)
      (hfi.mono (preimage_mono inter_subset_left))
      (fun y hy ↦ hfr y hy.1)
      (fun x₁ ↦ measure_mono_null (image_mono fun z hz ↦ (⟨⟨⟨hz.1.1.1, hz.1.1.2.1⟩, hz.1.2⟩,
        hz.2⟩ : z ∈ (Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₁).source))
        (hcov x₁)) ⟨N, hN, fun y hy ↦ hNo y hy.1⟩ o o₀ hbi (C := Cψ j) fun y bb ↦ by
          rw [hpt, norm_smul]
          exact mul_le_mul_of_nonneg_right (hCψ j hj _) (norm_nonneg _)
  rw [hreg, hbd,
    (Manifold.densityIntegrable_finset_sum_and_densityIntegral_finset_sum I s fun j hj ↦
        DifferentialForm.densityIntegrable_ite_twistedExtDeriv I (Z := Z)
          (hK.inter (isClosed_tsupport _)) (hoddj j) (hηKj j hj)
          (fun x hx hxZ ↦ hA x ⟨hx.1, hx.2.1⟩ hxZ)
          (inter_assoc A K _ ▸ hc.inter_right (isClosed_tsupport _))
          (fun x₁ ↦ Measure.addHaar_eq_zero_of_hausdorffMeasure_eq_zero _
            (by rw [(Fact.out : finrank ℝ E = k + 1)]; push_cast; linarith) (hZ x₁))
          (fun x hx ↦ hηj j hj x ⟨hx.1, hx.2.1⟩) interior_subset subset_rfl o).2,
    (Manifold.densityIntegrable_finset_sum_and_densityIntegral_finset_sum I₀ s fun j hj ↦
      (hloc j hj).1).2]
  exact Finset.sum_congr rfl fun j hj ↦ (hloc j hj).2

end PolyhedralStokes
