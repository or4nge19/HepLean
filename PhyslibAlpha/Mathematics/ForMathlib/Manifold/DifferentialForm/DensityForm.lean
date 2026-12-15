/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Orientation.FrameSign
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Density

/-!
# The twisted top form of a density

A density is a twisted top form (Bourbaki, *Variétés* 10.3.3):
`DifferentialForm.ofDensity` is the inverse of `DifferentialForm.orientedDensity`.

## i. Overview

This file
computes it in charts and proves that it is as regular as the chart densities of the density.

* `DifferentialForm.ofDensity`: against an orientation `o` of the model, at `x`, the top form
  `o.frameSign e • ρ x e • det_e` on the model basis `e`; it is odd in `o`
  (`DifferentialForm.ofDensity_neg`).

**Implementation notes**

A twisted form is a function odd in the orientation of the model. The density structure cannot
be dropped: the frame function `b ↦ (b 0)²` on `ℝ` violates the `|det|` law of
`Module.AbsDensity` and is the oriented density of no top form.

## ii. Key results

* `DifferentialForm.orientedDensity_ofDensity`: the oriented density of `ofDensity ρ` is `ρ`, for
  every orientation field.
* `DifferentialForm.toAlternatingMap_ofDensity` identifies the inverse with
  `Module.Density.orientationEquiv` in each fibre. `DifferentialForm.ofDensity_orientedDensity`
  recovers the top form at the given orientation.
* `Manifold.chartDensity_extChartAt`: the chart density at the chart image of `y` is `ρ y e`
  scaled by `|det|` of the chart transition.
* `DifferentialForm.chartRepr_ofDensity_ite`: carried along the charts from `x`, the chart
  representative of `ofDensity ρ` at `x` is `o.frameSign e • det_e` times the chart density.
* `DifferentialForm.contMDiffAt_ofDensity_iff`: carried along the charts from `x`,
  `ofDensity ρ` is `C^m` at `x` iff the chart density of `ρ` at `x` is `C^m` within `range I` at
  the chart centre.

## iii. Table of contents

- A. The twisted top form of a density

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.3.3.
-/

/-!
## A. The twisted top form of a density
-/

@[expose] public section

open Set Module Function Bundle Filter
open scoped Manifold Topology ContDiff

noncomputable section

section OfDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} [Fact (finrank ℝ E = n)]

/-- The model basis on which a density is read. -/
local notation "𝐞" => finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)

/-- The *twisted top form* of a density (Bourbaki, *Variétés* 10.3.3): at `x` and against the
orientation `o`, `o.frameSign e • ρ x e • det_e` on the model basis `e`. Its oriented density is
`ρ` again (`DifferentialForm.orientedDensity_ofDensity`). -/
def DifferentialForm.ofDensity (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n))
    (x : M) (o : Orientation ℝ E (Fin n)) : TangentSpace I x [⋀^Fin n]→L[ℝ] Trivial M W x :=
  o.frameSign (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) •
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).detCLM.smulRight
      (ρ x (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))

/-- The twisted top form of a density is odd in the orientation. -/
lemma DifferentialForm.ofDensity_neg
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) (x : M)
    (o : Orientation ℝ E (Fin n)) :
    DifferentialForm.ofDensity I ρ x (-o) = -DifferentialForm.ofDensity I ρ x o := by
  unfold DifferentialForm.ofDensity
  rw [Orientation.frameSign_neg]
  exact neg_smul _ _

/-- The twisted top form of a density on a frame: `o.frameSign e * det_e v` times `ρ x e`. -/
lemma DifferentialForm.ofDensity_apply
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) (x : M)
    (o : Orientation ℝ E (Fin n)) (v : Fin n → TangentSpace I x) :
    DifferentialForm.ofDensity I ρ x o v =
      (o.frameSign 𝐞 * 𝐞.det v) • ρ x 𝐞 := by
  rw [← smul_smul]
  rfl

/-- The basis formula for the twisted top form on a model-space frame. -/
@[simp]
lemma DifferentialForm.ofDensity_apply_model
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) (x : M)
    (o : Orientation ℝ E (Fin n)) (v : Fin n → E) :
    DifferentialForm.ofDensity I ρ x o v = (o.frameSign 𝐞 * 𝐞.det v) • ρ x 𝐞 :=
  DifferentialForm.ofDensity_apply I ρ x o v

/-- A density is the oriented density of its twisted top form, for every
orientation field. -/
lemma DifferentialForm.orientedDensity_ofDensity
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (o : M → Orientation ℝ E (Fin n)) :
    DifferentialForm.orientedDensity I o (fun x ↦ DifferentialForm.ofDensity I ρ x (o x)) =
      ρ := by
  funext x
  refine Module.Density.ext fun b ↦ ?_
  have hb : ⇑(LinearMap.toContinuousLinearMap (𝐞.constr (M' := E) ℝ b)) ∘ 𝐞 = b :=
    funext fun i ↦ 𝐞.constr_basis ℝ b i
  calc DifferentialForm.orientedDensity I o (fun x ↦ DifferentialForm.ofDensity I ρ x (o x)) x b
      = (o x).frameSign b • DifferentialForm.ofDensity I ρ x (o x) b :=
        DifferentialForm.orientedDensity_apply I o _ x b
    _ = |(LinearMap.toContinuousLinearMap (𝐞.constr (M' := E) ℝ b)).det| •
          ((o x).frameSign 𝐞 • DifferentialForm.ofDensity I ρ x (o x) 𝐞) :=
      (congrArg (fun c ↦ (o x).frameSign c • DifferentialForm.ofDensity I ρ x (o x) c)
        hb).symm.trans ((o x).frameSign_comp_smul _ 𝐞 _)
    _ = |(LinearMap.toContinuousLinearMap (𝐞.constr (M' := E) ℝ b)).det| • ρ x 𝐞 :=
      congrArg (|(LinearMap.toContinuousLinearMap (𝐞.constr (M' := E) ℝ b)).det| • ·)
        ((congrArg ((o x).frameSign 𝐞 • ·) (DifferentialForm.ofDensity_apply I ρ x (o x) 𝐞)).trans
          (by rw [smul_smul, ← mul_assoc, Orientation.frameSign_mul_frameSign_basis, one_mul,
            𝐞.det_self, one_smul]))
    _ = ρ x b := ((ρ x).map_comp_continuousLinearMap _ 𝐞).symm.trans (congrArg (ρ x) hb)

/-- The alternating map of the twisted form is the inverse orientation equivalence in
the tangent fibre. In particular it is independent of the model basis used to define it. -/
lemma DifferentialForm.toAlternatingMap_ofDensity
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) (x : M)
    (o : Orientation ℝ (TangentSpace I x) (Fin n)) :
    (DifferentialForm.ofDensity I ρ x o).toAlternatingMap =
      (Module.Density.orientationEquiv (V := TangentSpace I x) (W := W) o).symm (ρ x) :=
  (Module.Density.orientationEquiv (V := TangentSpace I x) (W := W) o).eq_symm_apply.mpr
    (congrFun (DifferentialForm.orientedDensity_ofDensity I (ρ := ρ) (fun _ ↦ o)) x)

/-- Reading an oriented density in the original orientation recovers the top form. -/
@[simp]
lemma DifferentialForm.ofDensity_orientedDensity (o : M → Orientation ℝ E (Fin n))
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Trivial M W x) (x : M) :
    DifferentialForm.ofDensity I (DifferentialForm.orientedDensity I o σ) x (o x) = σ x := by
  have h := (DifferentialForm.toAlternatingMap_ofDensity I
    (DifferentialForm.orientedDensity I o σ) x (o x)).trans
      ((Module.Density.orientationEquiv (V := E) (W := W) (o x)).symm_apply_apply
        (σ x).toAlternatingMap)
  exact ContinuousAlternatingMap.ext fun b ↦ congrArg (· b) h

variable [IsManifold I 1 M]

/-- The chart density at `x` of a density, at the chart image of `y`: the
density at `y` on the model basis, scaled by `|det|` of the chart transition. -/
lemma Manifold.chartDensity_extChartAt
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {x y : M}
    (hy : y ∈ (extChartAt I x).source) :
    Manifold.chartDensity I ρ x (extChartAt I x y) =
      |(tangentCoordChange I x y y).det| • ρ y 𝐞 := by
  rw [Manifold.chartDensity, (extChartAt I x).left_inv hy]
  exact (ρ y).map_comp_continuousLinearMap _ 𝐞

/-- Carried along the charts from `x`, the twisted top form of `ρ` reads in the chart at `x` as
`o.frameSign e • det_e` times the chart density of `ρ` at `x`. -/
lemma DifferentialForm.chartRepr_ofDensity_ite
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} (o : Orientation ℝ E (Fin n))
    {x y : M} (hy : y ∈ (extChartAt I x).source) :
    DifferentialForm.chartRepr I (fun y ↦ DifferentialForm.ofDensity I ρ y
        (if 0 < (tangentCoordChange I x y y).det then o else -o)) x (extChartAt I x y) =
      o.frameSign 𝐞 • 𝐞.detCLM.smulRight (Manifold.chartDensity I ρ x (extChartAt I x y)) := by
  ext v
  have hd : 𝐞.det (fun i ↦ tangentCoordChange I x y y (v i)) =
      (tangentCoordChange I x y y).det * 𝐞.detCLM v :=
    𝐞.det_comp _ v
  rw [DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange I _ hy]
  refine (DifferentialForm.ofDensity_apply I ρ y _ _).trans ?_
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smulRight_apply,
    Manifold.chartDensity_extChartAt I hy, smul_smul, smul_smul,
    (o.frameSign_ite_comp (Manifold.det_tangentCoordChange_ne_zero I
      ⟨hy, mem_extChartAt_source y⟩) 𝐞).symm.trans (Orientation.frameSign_comp _ _ 𝐞)]
  congr 1
  linear_combination
    (if 0 < (tangentCoordChange I x y y).det then o else -o).frameSign 𝐞 * hd -
      (if 0 < (tangentCoordChange I x y y).det then o else -o).frameSign 𝐞 * 𝐞.detCLM v *
        sign_mul_abs (tangentCoordChange I x y y).det

/-- Carried along the charts from `x`, the twisted top form of a density is
`C^m` at `x` iff its chart density at `x` is `C^m` within `range I` at the centre. -/
lemma DifferentialForm.contMDiffAt_ofDensity_iff
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {x : M} {m : ℕ∞ω}
    (o : Orientation ℝ E (Fin n)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] W)) m (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin n]→L[ℝ] W) y (DifferentialForm.ofDensity I ρ y
        (if 0 < (tangentCoordChange I x y y).det then o else -o))) x ↔
      ContDiffWithinAt ℝ m (Manifold.chartDensity I ρ x) (range I) (extChartAt I x x) := by
  have heq : DifferentialForm.chartRepr I (fun y ↦ DifferentialForm.ofDensity I ρ y
      (if 0 < (tangentCoordChange I x y y).det then o else -o)) x =ᶠ[𝓝[range I] extChartAt I x x]
        fun z ↦ o.frameSign 𝐞 • 𝐞.detCLM.smulRight (Manifold.chartDensity I ρ x z) :=
    eventually_of_mem (extChartAt_target_mem_nhdsWithin x) fun z hz ↦
      (congrArg _ ((extChartAt I x).right_inv hz).symm).trans
        ((DifferentialForm.chartRepr_ofDensity_ite I o ((extChartAt I x).map_target hz)).trans
          (congrArg (fun w ↦ o.frameSign 𝐞 • 𝐞.detCLM.smulRight (Manifold.chartDensity I ρ x w))
            ((extChartAt I x).right_inv hz)))
  have hx : extChartAt I x x ∈ range I := extChartAt_target_subset_range x
    (mem_extChartAt_target x)
  have hev : ∀ w : W, (o.frameSign 𝐞 • ContinuousAlternatingMap.apply ℝ E W 𝐞)
      (o.frameSign 𝐞 • 𝐞.detCLM.smulRight w) = w := fun w ↦ by
    rw [_root_.smul_apply, ContinuousAlternatingMap.apply_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smulRight_apply, smul_smul,
      smul_smul, Orientation.frameSign_mul_frameSign_basis, one_mul,
      Module.Basis.detCLM_apply, 𝐞.det_self, one_smul]
  rw [DifferentialForm.contMDiffAt_iff_contDiffWithinAt_chartRepr I]
  refine ⟨fun h ↦ ((h.congr_of_eventuallyEq_of_mem heq.symm hx).continuousLinearMap_comp
    (o.frameSign 𝐞 • ContinuousAlternatingMap.apply ℝ E W 𝐞)).congr (fun z _ ↦ (hev _).symm)
      (hev _).symm, fun h ↦ (h.continuousLinearMap_comp (o.frameSign 𝐞 •
        ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℝ W (Fin n)).flip
          𝐞.detCLM).comp (ContinuousLinearMap.toSpanSingletonCLE :
            W ≃L[ℝ] (ℝ →L[ℝ] W)).toContinuousLinearMap)).congr_of_eventuallyEq_of_mem
      (heq.trans (Eventually.of_forall fun w ↦ ContinuousAlternatingMap.ext fun v ↦ rfl)) hx⟩

/-- A density whose chart density at `x` is `C^m` at the centre within the
model range has a `C^m` twisted top form, against any orientation carried along the charts from
`x`. -/
lemma DifferentialForm.contMDiffAt_ofDensity
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {x : M} {m : ℕ∞ω}
    (hc : ContDiffWithinAt ℝ m (Manifold.chartDensity I ρ x) (range I) (extChartAt I x x))
    (o : Orientation ℝ E (Fin n)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] W)) m (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin n]→L[ℝ] W) y (DifferentialForm.ofDensity I ρ y
        (if 0 < (tangentCoordChange I x y y).det then o else -o))) x :=
  (DifferentialForm.contMDiffAt_ofDensity_iff I o).2 hc

end OfDensity
