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
* `DifferentialForm.densityIntegral_extDeriv_polyhedron_eq`: the Stokes formula for a locally
  polyhedral set in a model space and a form `C¹` within it.
* `DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq`: the Stokes formula for the image
  of a locally polyhedral set under a map `C¹` on it, injective with invertible derivative.
* `Manifold.secondCountable_preimage_interior`: the parameters over `interior K` form a second
  countable space once `∂A ∩ interior K` is second countable and Hausdorff.
* `DifferentialForm.exists_norm_apply_le_infDist`,
  `DifferentialForm.tendsto_integral_norm_extDeriv_smul_sub`: a `C¹` form vanishing on a compact
  set is bounded in a chart by the distance to it, so the Leibniz error of shrinking cutoffs tends
  to zero in integral.

## iii. Table of contents

- A. The Stokes formula for locally polyhedral sets
- B. The parameters over `interior K` are second countable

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

section ParameterCountability

/-!
## B. The parameters over `interior K` are second countable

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
