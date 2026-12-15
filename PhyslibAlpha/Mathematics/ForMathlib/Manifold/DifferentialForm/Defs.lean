/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Density.Defs
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Orientation.Defs

/-!
# Differential forms and their integrals: definitions

This file defines differential forms on a manifold modelled on `E`, possibly with corners, their
exterior derivative and pullback, the integral of a density, and the locally polyhedral sets and
regular boundaries over which Stokes's formula integrates (Bourbaki, *Variétés* 8.3, 10.1–10.4,
11.3).

## i. Overview

Densities on a module and the sign of a frame are in
`PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Density.Defs`, and orientations of vector bundles
in
`PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Orientation.Defs`; the theory is in the
files that
import them.

* `DifferentialForm I F k n`: the `C^n` `F`-valued `k`-forms, sections of the bundle of continuous
  alternating maps `TangentSpace I x [⋀^Fin k]→L[𝕜] F`.
* `DifferentialForm.coord`, `DifferentialForm.chartRepr`, `DifferentialForm.extDerivChart`: a form
  field read in the trivializations at a point, as a map on the model space, and Mathlib's
  `extDerivWithin` of that map along `Set.range I`.
* `DifferentialForm.extDeriv`: the exterior derivative of a form field.
* `DifferentialForm.pullback`: the pullback of a form field along a map.
* `Manifold.IsChartPartition`: countably many chart centres with disjoint pieces, measurable in
  their charts, covering a set up to a set that is Haar-null in every chart.
* `Manifold.chartDensity`: a density field `ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W
  (Fin n)` read in a chart, on the chart frame of the model basis.
* `Manifold.DensityIntegrable`, `Manifold.densityIntegral`: the integral of a density, `0` unless
  integrable.
* `DifferentialForm.orientedDensity`, `DifferentialForm.twistedExtDeriv`: the density of a top form
  against a pointwise orientation, and the exterior derivative of a twisted form.
* `Manifold.IsOrientationOn`: an orientation on an open set, a pointwise orientation whose sign
  against every chart frame is continuous.
* `Manifold.IsLocallyPolyhedralAt`, `Manifold.regularBoundary`: locally polyhedral sets and their
  regular boundary, read through local straightenings.

**Implementation notes**

Every definition here imports Mathlib and the two definition files above only, and the proofs
inside definition values cite Mathlib lemmas or lemmas of these files, by `rw` and term mode. The
comparator copies the three files into one challenge file in dependency order
(`LinearAlgebra.Density.Defs`, `Topology.VectorBundle.Orientation.Defs`, this file), which
reproduces every constant; no lower-layer file imports this one.

## ii. Key results

* `DifferentialForm`
* `Manifold.IsOrientationOn`
* `Manifold.IsLocallyPolyhedralAt`
* `Manifold.regularBoundary`

## iii. Table of contents

- A. Differential forms and their integrals

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 8.3, 10.1–10.4,
  11.1 and 11.3.
-/

/-!
## A. Differential forms and their integrals
-/

@[expose] public section

noncomputable section

section Forms

open Bundle
open scoped Manifold ContDiff
open ContinuousAlternatingMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A `C^n` differential `k`-form on `M` with values in `F` is a `C^n` section of the bundle of
continuous alternating maps `TangentSpace I x [⋀^Fin k]→L[𝕜] F`. -/
abbrev DifferentialForm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] (k : ℕ) (n : ℕ∞ω) :
    Type _ :=
  ContMDiffSection I (E [⋀^Fin k]→L[𝕜] F) n
    (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[𝕜] (Trivial M F x))

/-- Chart readout of a `k`-form field at base point `x₀`: the fibre at `x` written in the preferred
trivializations of `TM` and of the trivial value bundle at `x₀`. -/
def DifferentialForm.coord {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x₀ x : M) :
    E [⋀^Fin k]→L[𝕜] F :=
  inCoordinates E F x₀ x x₀ x (σ x)

/-- Preferred-chart representative of a form field, as a map on the model space. This is the
argument of Mathlib's `extDerivWithin` along `Set.range I`. -/
def DifferentialForm.chartRepr {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x₀ : M) :
    E → E [⋀^Fin k]→L[𝕜] F :=
  writtenInExtChartAt I 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F) x₀ (DifferentialForm.coord I σ x₀)

/-- Chartwise exterior derivative: Mathlib's `extDerivWithin` of the preferred-chart representative
along `Set.range I`. Like `mfderiv` and `tangentCoordChange`, it differentiates within the model
range, not on `Set.univ`. -/
def DifferentialForm.extDerivChart {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x₀ : M) :
    E → E [⋀^Fin (k + 1)]→L[𝕜] F :=
  extDerivWithin (DifferentialForm.chartRepr I σ x₀) (Set.range I)

/-- The *exterior derivative* of a `k`-form field: `DifferentialForm.extDerivChart`, Mathlib's
`extDerivWithin (range I)` of the preferred-chart representative, read back to the fibre by the
preferred trivialization of the alternating bundle. -/
def DifferentialForm.extDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x : M) :
    TangentSpace I x [⋀^Fin (k + 1)]→L[𝕜] (Trivial M F x) :=
  (trivializationAt (E [⋀^Fin (k + 1)]→L[𝕜] F)
      (fun y : M ↦ TangentSpace I y [⋀^Fin (k + 1)]→L[𝕜] (Trivial M F y)) x).symm x
    (DifferentialForm.extDerivChart (I := I) σ x (extChartAt I x x))

/-- Pullback of a `k`-form field along `f`: `σ (f x)` precomposed with `mfderiv I I' f x`. -/
def DifferentialForm.pullback {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ} (f : M → M')
    (σ : Π y : M', TangentSpace I' y [⋀^Fin k]→L[𝕜] Trivial M' F y) (x : M) :
    TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x :=
  (σ (f x)).compContinuousLinearMap (mfderiv I I' f x)

end Forms

section Densities

open Bundle Set MeasureTheory Module Function
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}

/-- A countable set `s` of chart centres with pairwise disjoint pieces `P x` inside the chart at
each `x ∈ s`, measurable in the model, covering `A` up to a set that is Haar-null in every chart
(no measure on `M` is asked). The centres form a set, not a sequence `ℕ → M`, so an empty
manifold carries the empty partition. -/
def Manifold.IsChartPartition (s : Set M) (P : M → Set M) (A : Set M) : Prop :=
  s.Countable ∧
    (∀ x ∈ s, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x)) ∧
    (∀ x ∈ s, P x ⊆ (extChartAt I x).source) ∧ s.PairwiseDisjoint P ∧
    ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩
      (extChartAt I x₀).symm ⁻¹' (A \ ⋃ x ∈ s, P x)) = 0

/-- A density read in the chart at `x₀`: at `y`, its value on the chart frame of the model basis
`Module.finBasisOfFinrankEq`, whose Haar measure it is integrated against. It asks of the values
only what the densities ask. -/
def Manifold.chartDensity {W : Type*} [Zero W] [SMul ℝ W] [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n))
    (x₀ : M) (y : E) : W :=
  ρ ((extChartAt I x₀).symm y) (⇑(tangentCoordChange I x₀ ((extChartAt I x₀).symm y)
    ((extChartAt I x₀).symm y)) ∘ ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))

/-- A density is *integrable* if some chart partition of its support has pieces on which the chart
densities are integrable, with summable norms (Bourbaki, *Variétés* 10.1). The norm of `W` need
not be compatible with its scalars. -/
def Manifold.DensityIntegrable {W : Type*} [NormedAddCommGroup W] [Module ℝ W] [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) :
    Prop :=
  ∃ sP : Set M × (M → Set M), Manifold.IsChartPartition I sP.1 sP.2 {x | ρ x ≠ 0} ∧
    (∀ x ∈ sP.1, IntegrableOn (Manifold.chartDensity I ρ x)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' sP.2 x)
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) ∧
    Summable fun x : sP.1 ↦ ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' sP.2 x, ‖Manifold.chartDensity I ρ x y‖
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar

open Classical in
/-- The *integral* of a density: the sum of its chart integrals over a chart partition of its
support, `0` unless the density is integrable (Bourbaki, *Variétés* 10.1–10.4). A top form enters
against an orientation, as `DifferentialForm.orientedDensity`. -/
def Manifold.densityIntegral [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) : W :=
  if h : Manifold.DensityIntegrable I ρ then
    ∑' x : h.choose.1, ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' h.choose.2 x,
      Manifold.chartDensity I ρ x y ∂(finBasisOfFinrankEq ℝ E
        (Fact.out : finrank ℝ E = n)).addHaar
  else 0

/-- The *oriented density* of a top form `σ` against a pointwise orientation `o`: at every point
the density `Module.Density.ofOrientation` of `σ x`, `b ↦ (o x).frameSign b • σ x b` when the
degree is the dimension and `0` otherwise (Bourbaki, *Variétés* 10.3.3, `ξ ⊗ ω`). A twisted top
form `η` has the density `orientedDensity o (η · (o ·))`, the same for every `o`
(`DifferentialForm.orientedDensity_eq_of_odd`). -/
def DifferentialForm.orientedDensity (o : M → Orientation ℝ E (Fin n))
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) :
    Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n) :=
  fun x ↦ Module.Density.ofOrientation (o x) (σ x).toAlternatingMap

omit [MeasurableSpace E] [BorelSpace E] in
/-- The *exterior derivative of a twisted form*, a function odd in the orientation of the model
(Bourbaki, *Variétés* 10.3.4): at `x`, carry `o` to nearby points by the sign of the preferred
chart transition and differentiate the ordinary form so obtained. -/
def DifferentialForm.twistedExtDeriv [IsManifold I 1 M] {k : ℕ}
    (η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x)
    (x : M) (o : Orientation ℝ E (Fin n)) :
    TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M W x :=
  DifferentialForm.extDeriv I
    (fun y ↦ η y (if 0 < (tangentCoordChange I x y y).det then o else -o)) x

/-- An *orientation on `U`* (Bourbaki, *Variétés* 10.2.3): a pointwise linear orientation whose
sign against every chart frame is continuous on the chart over `U`. `U = univ` is an orientation
of `M`. -/
def Manifold.IsOrientationOn [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (o : M → Orientation ℝ E (Fin n)) (U : Set M) : Prop :=
  ∀ x₀ : M, ContinuousOn (fun x ↦ (o x).frameSign (⇑(tangentCoordChange I x₀ x x) ∘
    ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))) ((chartAt H x₀).source ∩ U)

end Densities

section Polyhedral

open Set Filter Function
open scoped Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- `A` is *locally polyhedral* at `x` (Bourbaki, *Variétés* 11.3.1, read through local
straightenings): a map `φ : M → E`, `C^n` on a neighbourhood `U` of `x`, injective there, with
invertible derivative at `x`, carries the germ of `A` at `x` onto the germ at `φ x` of a finite
union of finite intersections of closed half-spaces. A chart of the maximal atlas is one such `φ`
(`Manifold.IsLocallyPolyhedralAt.of_mem_maximalAtlas`); `φ` need not land in `range I`, so a
curved model range straightens, and the germ is read in `E`, so the model range contributes its
own faces. -/
def Manifold.IsLocallyPolyhedralAt (n : WithTop ℕ∞) (A : Set M) (x : M) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ φ : M → E, ContMDiffOn I 𝓘(ℝ, E) n φ U ∧ InjOn φ U ∧
    (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible ∧ ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ)
      (c : Fin a → Fin b → ℝ), map φ (𝓝[A] x) = 𝓝[⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}] (φ x)

/-- The *regular boundary* `∂A` (Bourbaki, *Variétés* 11.3.2, with the pièce of 11.1.2 read in
`E`): the points at which some local straightening of class `n` carries the germ of `A` onto the
germ of a closed half-space whose bounding hyperplane passes through the image of the point. At a
point of the boundary of `M` this asks `A` to fill a half-space germ in `E`: the corner of a
quadrant, and a point near which `A` has empty interior, are not regular. -/
def Manifold.regularBoundary (n : WithTop ℕ∞) (A : Set M) : Set M :=
  {x | ∃ U ∈ 𝓝 x, ∃ φ : M → E, ContMDiffOn I 𝓘(ℝ, E) n φ U ∧ InjOn φ U ∧
    (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible ∧ ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧
      map φ (𝓝[A] x) = 𝓝[{y | ℓ y ≤ ℓ (φ x)}] (φ x)}

end Polyhedral
