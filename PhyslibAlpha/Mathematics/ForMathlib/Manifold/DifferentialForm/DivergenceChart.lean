/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.DifferentialForm.DivergenceTop
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.PullbackDifferentiable
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Divergence

/-!
# The divergence of a density in a chart

In the chart at `x₀`, at every point `z` of the chart target, the chart density of `d̃ (i_X μ)` is
`D m (X̂ z) + tr (D X̂) • m z`, where `m` is the chart density of `μ` and `X̂` the chart
representative of `X` (`VectorField.mpullbackWithin`): where `m ≠ 0`, the divergence of `X` with
respect to `m dx` is `m⁻¹ ∑ ∂ᵢ (m Xⁱ)`.

## i. Overview

For the volume element of a metric this is the coordinate
formula of O'Neill (Exercise 7.5, with 7.19 and 7.21). It identifies the function `div` with
`d̃ (i_X μ) = div • μ` that the divergence theorem asks for.

**Implementation notes**

The orientation field `o` is arbitrary: no orientation of `M` is asked. The chart formula needs
differentiability of the chart density and of `X` at the point.

## ii. Key results

* `DifferentialForm.chartRepr_curryLeft_extChartAt`: the chart representative of a contraction is
  the contraction of the chart representatives.
* `DifferentialForm.mdifferentiableAt_iff_differentiableWithinAt_chartRepr`,
  `DifferentialForm.chartRepr_extDeriv_of_mem_target`: a form is differentiable at a chart point
  iff its chart representative is, and then the representative of `d σ` is `extDerivWithin` of the
  representative of `σ`.
* `DifferentialForm.chartDensity_divergence`: the chart formula.
* `DifferentialForm.orientedDensity_divergence_eq_smul_iff`: `d̃ (i_X μ) = c • μ` at `x` iff the
  chart formula at the centre is `c • μ x e`, for any value space;
  `DifferentialForm.orientedDensity_divergence_eq_div_smul` for a real density with `μ x e ≠ 0`.

## iii. Table of contents

- A. The divergence of a density in a chart

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Lemmas 7.19 and 7.21, Exercise 7.5.
* S. Lang, *Differential and Riemannian Manifolds*, X §1.
-/

/-!
## A. The divergence of a density in a chart
-/

@[expose] public section

open Set Module Function Bundle Filter
open scoped Manifold Topology ContDiff

noncomputable section

section ChartRepr

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}

/-- The chart representative of a contraction is the contraction of the chart representatives:
`i_X σ` reads at a chart point as `i_{X̂} σ̂`. -/
lemma DifferentialForm.chartRepr_curryLeft_extChartAt [IsManifold I 1 M]
    (σ : Π x : M, TangentSpace I x [⋀^Fin (k + 1)]→L[𝕜] Trivial M F x)
    (X : Π x : M, TangentSpace I x) {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) :
    DifferentialForm.chartRepr I (fun x ↦ ContinuousAlternatingMap.curryLeft (E := E) (F := F)
        (σ x) (X x)) x₀ (extChartAt I x₀ y) =
      (DifferentialForm.chartRepr I σ x₀ (extChartAt I x₀ y)).curryLeft
        (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm X (range I)
          (extChartAt I x₀ y)) :=
  (DifferentialForm.chartRepr_extChartAt I _ hy).trans
    ((inCoordinates_tangent_trivial_curryLeft I
      (by simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy) (σ y)
        (X y)).trans (congrArg₂ (fun f u ↦ ContinuousAlternatingMap.curryLeft f u)
          (DifferentialForm.chartRepr_extChartAt I σ hy).symm
          (mpullbackWithin_extChartAt_symm_apply I X (by rwa [extChartAt_source] at hy)).symm))

/-- A form is differentiable at a chart point iff its chart representative is, within `range I`,
at every point of the target of any chart. -/
lemma DifferentialForm.mdifferentiableAt_iff_differentiableWithinAt_chartRepr
    [IsManifold I 2 M] {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {x₀ : M}
    {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F))
        (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) x (σ x)) ((extChartAt I x₀).symm z) ↔
      DifferentiableWithinAt 𝕜 (DifferentialForm.chartRepr I σ x₀) (range I) z := by
  have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa [extChartAt_source (I := I)] using (extChartAt I x₀).map_target hz
  rw [(trivializationAt (E [⋀^Fin k]→L[𝕜] F)
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) x₀).mdifferentiableAt_section_iff
      I σ (by simpa using hy), mdifferentiableAt_iff_source_of_mem_source hy,
    (extChartAt I x₀).right_inv hz, mdifferentiableWithinAt_iff_differentiableWithinAt]
  exact Iff.rfl

/-- Where the form is differentiable, the chart representative of `d σ` is `extDerivWithin` of
the chart representative of `σ`, at every point of the target. -/
lemma DifferentialForm.chartRepr_extDeriv_of_mem_target [IsManifold I 1 M]
    [IsManifold I (minSmoothness 𝕜 2) M]
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x} {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F))
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) x (σ x)) ((extChartAt I x₀).symm z)) :
    DifferentialForm.chartRepr I (DifferentialForm.extDeriv I σ) x₀ z =
      extDerivWithin (DifferentialForm.chartRepr I σ x₀) (range I) z :=
  DifferentialForm.inCoordinates_extDeriv_extChartAt_symm I hz hσ

end ChartRepr

section DivergenceChart

open ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ} [Fact (finrank ℝ E = k + 1)]

/-- The model basis on which a density is read. -/
local notation "𝐞" => finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)

/-- Carried along the charts from `x₀`, the contraction of `X` with the twisted top form of `μ`
reads at the chart image of `y` as $i_{\hat X}$ of `o.frameSign e • det_e ⊗ m`, `m` the chart
density of `μ`. -/
lemma DifferentialForm.chartRepr_curryLeft_ofDensity_ite [IsManifold I 1 M]
    {μ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin (k + 1))}
    (X : Π x : M, TangentSpace I x) (o : Orientation ℝ E (Fin (k + 1))) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) :
    DifferentialForm.chartRepr I (fun x ↦ curryLeft (E := E) (F := W)
        (DifferentialForm.ofDensity I μ x
          (if 0 < (tangentCoordChange I x₀ x x).det then o else -o)) (X x)) x₀
        (extChartAt I x₀ y) =
      ((o.frameSign 𝐞 • 𝐞.detCLM).smulRight (Manifold.chartDensity I μ x₀ (extChartAt I x₀ y))
        ).curryLeft (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm X (range I)
          (extChartAt I x₀ y)) :=
  (DifferentialForm.chartRepr_curryLeft_extChartAt I _ X hy).trans
    (congrArg₂ (fun f u ↦ curryLeft f u) ((DifferentialForm.chartRepr_ofDensity_ite I o
      hy).trans (ext fun _ ↦ (mul_smul _ _ _).symm)) rfl)

/-- Carried from `x₀`, the chart representative of the contraction of `X` with the twisted top
form of `μ` is `w ↦ i_{X̂ w} (o.frameSign e • det_e ⊗ m w)` on a neighbourhood of `z` within
`range I`. -/
lemma DifferentialForm.chartRepr_curryLeft_ofDensity_eventuallyEq [IsManifold I 1 M]
    {μ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin (k + 1))}
    (X : Π x : M, TangentSpace I x) (o : Orientation ℝ E (Fin (k + 1))) {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    DifferentialForm.chartRepr I (fun x ↦ curryLeft (E := E) (F := W)
        (DifferentialForm.ofDensity I μ x
          (if 0 < (tangentCoordChange I x₀ x x).det then o else -o)) (X x)) x₀
      =ᶠ[𝓝[range I] z] fun w ↦ ((o.frameSign 𝐞 • 𝐞.detCLM).smulRight
        (Manifold.chartDensity I μ x₀ w)).curryLeft
          (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm X (range I) w) :=
  eventually_of_mem (extChartAt_target_mem_nhdsWithin_of_mem hz) fun _ hw ↦
    (congrArg _ ((extChartAt I x₀).right_inv hw).symm).trans
      ((DifferentialForm.chartRepr_curryLeft_ofDensity_ite I X o
        ((extChartAt I x₀).map_target hw)).trans
        (congrArg (fun w ↦ ((o.frameSign 𝐞 • 𝐞.detCLM).smulRight
          (Manifold.chartDensity I μ x₀ w)).curryLeft
            (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm X (range I) w))
          ((extChartAt I x₀).right_inv hw)))

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- At its own centre a chart reads a density on the model basis: the chart transition is the
identity there. -/
lemma Manifold.chartDensity_extChartAt_self [Zero W] [SMul ℝ W] [IsManifold I 1 M]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin (k + 1))) (x : M) :
    Manifold.chartDensity I ρ x (extChartAt I x x) = ρ x 𝐞 := by
  rw [Manifold.chartDensity, (extChartAt I x).left_inv (mem_extChartAt_source x)]
  exact congrArg (ρ x) (funext fun _ ↦ tangentCoordChange_self (mem_extChartAt_source x) :
    ⇑(tangentCoordChange I x x x) ∘ ⇑𝐞 = ⇑𝐞)

variable [IsManifold I 2 M]

/-- The chart formula of the divergence (O'Neill, Exercise 7.5, for the volume element of a
metric): in the chart at `x₀`, at every point `z` of the target, the chart density of
`d̃ (i_X μ)` is `D m (X̂ z) + tr (D X̂) • m z`, `m` the chart density of `μ` and `X̂` the chart
representative of `X`, for every orientation field `o`. -/
lemma DifferentialForm.chartDensity_divergence
    {μ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin (k + 1))}
    {X : Π x : M, TangentSpace I x} (o : M → Orientation ℝ E (Fin (k + 1))) {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hμd : DifferentiableWithinAt ℝ (Manifold.chartDensity I μ x₀) (range I) z)
    (hX : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y ↦ TotalSpace.mk' E y (X y))
      ((extChartAt I x₀).symm z)) :
    Manifold.chartDensity I (DifferentialForm.orientedDensity I o fun x ↦
        DifferentialForm.twistedExtDeriv I (fun y o' ↦ curryLeft (E := E) (F := W)
          (DifferentialForm.ofDensity I μ y o') (X y)) x (o x)) x₀ z =
      fderivWithin ℝ (Manifold.chartDensity I μ x₀) (range I) z
          (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (X ·) (range I) z) +
        LinearMap.trace ℝ E (fderivWithin ℝ
          (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (X ·) (range I))
          (range I) z) • Manifold.chartDensity I μ x₀ z := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := 2) (by simp)
  have hzr : z ∈ range I := extChartAt_target_subset_range x₀ hz
  have heq := DifferentialForm.chartRepr_curryLeft_ofDensity_eventuallyEq I (μ := μ) X (o x₀) hz
  have hXd := (differentiableWithinAt_mpullbackWithin_extChartAt_symm_iff hz).2 hX
  refine (DifferentialForm.chartDensity_twistedExtDeriv I
    (DifferentialForm.curryLeft_ofDensity_neg I μ X) o x₀ (o x₀) hz).trans
    ((congrArg (fun A ↦ (o x₀).frameSign 𝐞 • A 𝐞)
      ((DifferentialForm.chartRepr_extDeriv_of_mem_target I hz
        ((DifferentialForm.mdifferentiableAt_iff_differentiableWithinAt_chartRepr I hz).2
          ((differentiableWithinAt_curryLeft_smulRight _ hμd hXd).congr_of_eventuallyEq heq
            (heq.eq_of_nhdsWithin hzr)))).trans ((heq.extDerivWithin_eq_of_mem hzr).trans
        (extDerivWithin_curryLeft_smulRight (le_of_eq Fact.out) _ (I.uniqueDiffOn _ hzr) hμd
          hXd)))).trans ?_)
  rw [smulRight_apply, ContinuousAlternatingMap.smul_apply, Module.Basis.detCLM_apply, 𝐞.det_self,
    smul_eq_mul, mul_one, smul_smul, Orientation.frameSign_mul_frameSign_basis, one_smul]

/-- The oriented density of `d̃ (i_X μ)` at `x` is `c • μ x` iff the chart formula at the centre
of the chart at `x` is `c • μ x e`, for every orientation field `o` and any value space. -/
lemma DifferentialForm.orientedDensity_divergence_eq_smul_iff
    {μ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin (k + 1))}
    {X : Π x : M, TangentSpace I x} (o : M → Orientation ℝ E (Fin (k + 1))) {x : M}
    (hμd : DifferentiableWithinAt ℝ (Manifold.chartDensity I μ x) (range I) (extChartAt I x x))
    (hX : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y ↦ TotalSpace.mk' E y (X y)) x) (c : ℝ) :
    DifferentialForm.orientedDensity I o (fun y ↦ DifferentialForm.twistedExtDeriv I
        (fun y o' ↦ curryLeft (E := E) (F := W) (DifferentialForm.ofDensity I μ y o') (X y))
          y (o y)) x = c • μ x ↔
      fderivWithin ℝ (Manifold.chartDensity I μ x) (range I) (extChartAt I x x)
          (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (X ·) (range I)
            (extChartAt I x x)) +
        LinearMap.trace ℝ E (fderivWithin ℝ
          (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (X ·) (range I))
          (range I) (extChartAt I x x)) • Manifold.chartDensity I μ x (extChartAt I x x) =
        c • μ x 𝐞 := by
  rw [← DifferentialForm.chartDensity_divergence I o (mem_extChartAt_target x) hμd
    (by rwa [extChartAt_to_inv]), Manifold.chartDensity_extChartAt_self]
  exact Module.Density.ext_basis_iff (V := TangentSpace I x) 𝐞

/-- At a point where a real density `μ` does not vanish on the model basis,
`d̃ (i_X μ) = div • μ` at `x`, with `div` the chart formula at the centre divided by `μ x e`. -/
lemma DifferentialForm.orientedDensity_divergence_eq_div_smul
    {μ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1))}
    {X : Π x : M, TangentSpace I x} (o : M → Orientation ℝ E (Fin (k + 1))) {x : M}
    (hμd : DifferentiableWithinAt ℝ (Manifold.chartDensity I μ x) (range I) (extChartAt I x x))
    (hX : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y ↦ TotalSpace.mk' E y (X y)) x)
    (hμx : μ x 𝐞 ≠ 0) :
    DifferentialForm.orientedDensity I o (fun y ↦ DifferentialForm.twistedExtDeriv I
        (fun y o' ↦ curryLeft (E := E) (F := ℝ) (DifferentialForm.ofDensity I μ y o') (X y))
          y (o y)) x =
      ((fderivWithin ℝ (Manifold.chartDensity I μ x) (range I) (extChartAt I x x)
          (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (X ·) (range I)
            (extChartAt I x x)) +
        LinearMap.trace ℝ E (fderivWithin ℝ
          (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (X ·) (range I))
          (range I) (extChartAt I x x)) • Manifold.chartDensity I μ x (extChartAt I x x)) /
        μ x 𝐞) • μ x :=
  (DifferentialForm.orientedDensity_divergence_eq_smul_iff I o hμd hX _).2
    (div_mul_cancel₀ _ hμx).symm

end DivergenceChart
