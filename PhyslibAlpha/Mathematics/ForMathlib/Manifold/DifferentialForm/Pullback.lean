/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap.Precomp
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.ExtDeriv

/-!
# Pullback of differential forms

The pullback of a `k`-form field `σ` along `f : M → M'` is, at `x`, the alternating map `σ (f x)`
precomposed with `mfderiv I I' f x` (Bourbaki, *Variétés* 8.3.1).

## i. Overview

This file proves that it is
functorial, preserves regularity and commutes with the exterior derivative.

* `DifferentialForm.pullbackₗ`: the pullback of `C^m` forms along a `C^p` map, `m + 1 ≤ p`, as a
  `𝕜`-linear map.

**Implementation notes**

The bound `m ≤ ∞` comes from alternating precomposition, which is `C^n` for every `n ≤ ∞` but
analytic only under the condition of
`ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM_iff`, which holds for instance
when `(card ι)!` is nonzero in `𝕜` or the model is finite-dimensional over a complete field
(`ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM_of_neZero`,
`ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM_of_finiteDimensional`).
`DifferentialForm.pullback`, `DifferentialForm.pullback_id` and `DifferentialForm.pullback_comp`
ask for no manifold class; elsewhere the manifolds are of class `C¹`, beyond the hypotheses of
`DifferentialForm.extDerivₗ`.

## ii. Key results

* `DifferentialForm.pullback_id`, `DifferentialForm.pullback_comp`,
  `DifferentialForm.pullbackₗ_comp`: functoriality (Bourbaki 8.3.1 (2)).
* `DifferentialForm.contMDiffAt_pullback`: the pullback of a `C^m` form along a `C^p` map,
  `m + 1 ≤ p`, `m ≤ ∞`, is `C^m`; `DifferentialForm.contMDiffAt_compContinuousLinearMap_mfderiv`
  for any field `x ↦ ψ x ∘ mfderiv I I' f x` along `f`.
* `DifferentialForm.extDeriv_pullback`, `DifferentialForm.extDerivₗ_comp_pullbackₗ`:
  `d (f^* σ) = f^* (d σ)` (Bourbaki 8.3.5 (6)), on manifolds with corners.

## iii. Table of contents

- A. Pullback of differential forms

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 8.3.1 and 8.3.5.
-/

/-!
## A. Pullback of differential forms
-/

@[expose] public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open ContinuousAlternatingMap

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {k : ℕ}

local notation "AF" => E [⋀^Fin k]→L[𝕜] F
local notation "AF'" => E' [⋀^Fin k]→L[𝕜] F

variable {I I'}

lemma DifferentialForm.pullback_apply (f : M → M')
    (σ : Π y : M', TangentSpace I' y [⋀^Fin k]→L[𝕜] Trivial M' F y) (x : M) :
    DifferentialForm.pullback I I' f σ x = (σ (f x)).compContinuousLinearMap (mfderiv I I' f x) :=
  rfl

@[simp]
lemma DifferentialForm.pullback_add (f : M → M')
    (σ τ : Π y : M', TangentSpace I' y [⋀^Fin k]→L[𝕜] Trivial M' F y) :
    DifferentialForm.pullback I I' f (σ + τ) =
      DifferentialForm.pullback I I' f σ + DifferentialForm.pullback I I' f τ :=
  rfl

@[simp]
lemma DifferentialForm.pullback_smul (f : M → M') (c : 𝕜)
    (σ : Π y : M', TangentSpace I' y [⋀^Fin k]→L[𝕜] Trivial M' F y) :
    DifferentialForm.pullback I I' f (c • σ) = c • DifferentialForm.pullback I I' f σ :=
  rfl

@[simp]
lemma DifferentialForm.pullback_id (σ : Π y : M, TangentSpace I y [⋀^Fin k]→L[𝕜] Trivial M F y) :
    DifferentialForm.pullback I I id σ = σ := by
  funext x
  simp [DifferentialForm.pullback, mfderiv_id]

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']

/-- Functoriality of pullback (Bourbaki 8.3.1 (2)): `(g ∘ f)^* = f^* ∘ g^*` at points where `f`
and `g` are differentiable. -/
lemma DifferentialForm.pullback_comp {g : M' → M''} {f : M → M'} {x : M}
    (hg : MDifferentiableAt I' I'' g (f x)) (hf : MDifferentiableAt I I' f x)
    (σ : Π y : M'', TangentSpace I'' y [⋀^Fin k]→L[𝕜] Trivial M'' F y) :
    DifferentialForm.pullback I I'' (g ∘ f) σ x =
      DifferentialForm.pullback I I' f (DifferentialForm.pullback I' I'' g σ) x := by
  simp only [DifferentialForm.pullback, mfderiv_comp x hg hf,
    ContinuousAlternatingMap.compContinuousLinearMap_comp]
  rfl

/-- The pullback at a point depends only on the germ of the map there. -/
lemma DifferentialForm.pullback_congr_of_eventuallyEq {f₁ f : M → M'} {x : M}
    (h : f₁ =ᶠ[𝓝 x] f) (σ : Π y : M', TangentSpace I' y [⋀^Fin k]→L[𝕜] Trivial M' F y) :
    DifferentialForm.pullback I I' f₁ σ x = DifferentialForm.pullback I I' f σ x := by
  rw [DifferentialForm.pullback_apply, DifferentialForm.pullback_apply, h.mfderiv_eq,
    h.eq_of_nhds]
  rfl

variable [IsManifold I 1 M] [IsManifold I' 1 M']

/-- Chart readout of a form field along `f` precomposed with `mfderiv f`: the readout of the
field at the centre `f x₀`, precomposed with `mfderiv f` in tangent coordinates. The field may be
any `x ↦ ψ x ∈ Alt (T_{f x} M'; F)`; `DifferentialForm.coord_pullback` is the case `ψ = σ ∘ f`. -/
lemma DifferentialForm.coord_compContinuousLinearMap_mfderiv (f : M → M')
    (ψ : Π x : M, TangentSpace I' (f x) [⋀^Fin k]→L[𝕜] Trivial M' F (f x)) {x₀ x : M}
    (hx : f x ∈ (chartAt H' (f x₀)).source) :
    DifferentialForm.coord I (fun x ↦ (ψ x).compContinuousLinearMap (mfderiv I I' f x)) x₀ x =
      (inCoordinates E' F (f x₀) (f x) (f x₀) (f x) (ψ x)).compContinuousLinearMap
        (inTangentCoordinates I I' id f (mfderiv I I' f) x₀ x) := by
  have hb : f x ∈ (trivializationAt E' (TangentSpace I') (f x₀)).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hx
  ext v
  simp only [DifferentialForm.coord, inCoordinates,
    Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_compContinuousAlternatingMap, compContinuousLinearMap_apply,
    Function.comp_def, inTangentCoordinates, ContinuousLinearMap.inCoordinates, id_eq,
    ContinuousLinearMap.comp_apply]
  exact congrArg (ψ x) (funext fun _ ↦ (Trivialization.symmL_continuousLinearMapAt _ hb _).symm)

/-- Chart readout of a pullback: the readout of `σ` at `f x₀`, precomposed with `mfderiv f` in
tangent coordinates. -/
lemma DifferentialForm.coord_pullback (f : M → M')
    (σ : Π y : M', TangentSpace I' y [⋀^Fin k]→L[𝕜] Trivial M' F y) {x₀ x : M}
    (hx : f x ∈ (chartAt H' (f x₀)).source) :
    DifferentialForm.coord I (DifferentialForm.pullback I I' f σ) x₀ x =
      (DifferentialForm.coord I' σ (f x₀) (f x)).compContinuousLinearMap
        (inTangentCoordinates I I' id f (mfderiv I I' f) x₀ x) :=
  DifferentialForm.coord_compContinuousLinearMap_mfderiv f (fun x ↦ σ (f x)) hx

/-- A form field along `f` of class `C^m` at `x₀` in the frames at `f x₀`, precomposed with
`mfderiv f` for `f` of class `C^p` at `x₀` with `m + 1 ≤ p`, is a `C^m` form field at `x₀`. The
bound `m ≤ ∞` comes from smoothness of alternating precomposition;
`DifferentialForm.contMDiffAt_pullback` is the case `ψ = σ ∘ f`. -/
lemma DifferentialForm.contMDiffAt_compContinuousLinearMap_mfderiv {m p : ℕ∞ω} (hm : m ≤ ∞)
    (hmp : m + 1 ≤ p) {f : M → M'} {x₀ : M} (hf : ContMDiffAt I I' p f x₀)
    {ψ : Π x : M, TangentSpace I' (f x) [⋀^Fin k]→L[𝕜] Trivial M' F (f x)}
    (hψ : ContMDiffAt I 𝓘(𝕜, AF') m
      (fun x ↦ inCoordinates E' F (f x₀) (f x) (f x₀) (f x) (ψ x)) x₀) :
    ContMDiffAt I (I.prod 𝓘(𝕜, AF)) m
      (fun x ↦ TotalSpace.mk' AF x ((ψ x).compContinuousLinearMap (mfderiv I I' f x))) x₀ := by
  have hP := (((contDiff_compContinuousLinearMapCLM (𝕜 := 𝕜) (ι := Fin k) (E := E) (F := E')
    (G := F) (n := ⊤)).of_le hm).contMDiff.contMDiffAt.comp x₀
    (hf.mfderiv_const hmp)).clm_apply hψ
  refine (contMDiffAt_section_iff x₀).mpr (hP.congr_of_eventuallyEq ?_)
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    ((chartAt H' (f x₀)).open_source.mem_nhds (mem_chart_source H' (f x₀)))] with x hx
  exact DifferentialForm.coord_compContinuousLinearMap_mfderiv f ψ hx

/-- The pullback of a form field of class `C^m` at `f x₀`, along a map of class `C^p` at `x₀` with
`m + 1 ≤ p`, is `C^m` at `x₀`. The bound `m ≤ ∞` comes from smoothness of alternating
precomposition. -/
lemma DifferentialForm.contMDiffAt_pullback {m p : ℕ∞ω} (hm : m ≤ ∞) (hmp : m + 1 ≤ p)
    {f : M → M'} {x₀ : M} (hf : ContMDiffAt I I' p f x₀)
    {σ : Π y : M', TangentSpace I' y [⋀^Fin k]→L[𝕜] Trivial M' F y}
    (hσ : ContMDiffAt I' (I'.prod 𝓘(𝕜, AF')) m (fun y ↦ TotalSpace.mk' AF' y (σ y)) (f x₀)) :
    ContMDiffAt I (I.prod 𝓘(𝕜, AF)) m
      (fun x ↦ TotalSpace.mk' AF x (DifferentialForm.pullback I I' f σ x)) x₀ :=
  have hσ' : ContMDiffAt I' 𝓘(𝕜, AF') m (DifferentialForm.coord I' σ (f x₀)) (f x₀) :=
    (contMDiffAt_section_iff (f x₀)).mp hσ
  DifferentialForm.contMDiffAt_compContinuousLinearMap_mfderiv hm hmp hf
    (ψ := fun x ↦ σ (f x)) (hσ'.comp x₀ (hf.of_le (le_self_add.trans hmp)))

/-- On the chart target, the preferred-chart representative of a pullback is the Euclidean pullback
of the representative of `σ` along `f` written in charts, wherever `f` is differentiable. -/
lemma DifferentialForm.chartRepr_pullback {f : M → M'}
    (σ : Π y : M', TangentSpace I' y [⋀^Fin k]→L[𝕜] Trivial M' F y) {x : M} {z : E}
    (hz : z ∈ (extChartAt I x).target)
    (hfz : f ((extChartAt I x).symm z) ∈ (chartAt H' (f x)).source)
    (hf : MDifferentiableAt I I' f ((extChartAt I x).symm z)) :
    DifferentialForm.chartRepr I (DifferentialForm.pullback I I' f σ) x z =
      (DifferentialForm.chartRepr I' σ (f x)
        (writtenInExtChartAt I I' x f z)).compContinuousLinearMap
          (fderivWithin 𝕜 (writtenInExtChartAt I I' x f) (range I) z) := by
  have hy : (extChartAt I x).symm z ∈ (chartAt H x).source := by
    simpa [extChartAt_source] using (extChartAt I x).map_target hz
  have hfz' : f ((extChartAt I x).symm z) ∈ (extChartAt I' (f x)).source := by
    simpa [extChartAt_source] using hfz
  simp only [DifferentialForm.chartRepr, writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.comp_apply, id_eq,
    (extChartAt I' (f x)).left_inv hfz']
  rw [DifferentialForm.coord_pullback f σ hfz,
    inTangentCoordinates_mfderiv_eq_fderivWithin hy hfz hf, (extChartAt I x).right_inv hz]
  rfl

/-- Naturality of `d` (Bourbaki 8.3.5 (6)): `d (f^* σ) = f^* (d σ)` at `x`, for `f` of class
`minSmoothness 𝕜 2` at `x` and `σ` differentiable at `f x`. The proof is Mathlib's
`extDerivWithin_pullback` on `range I`, along `f` written in charts. -/
lemma DifferentialForm.extDeriv_pullback {r : ℕ∞ω} (hr : minSmoothness 𝕜 2 ≤ r) {f : M → M'}
    {x : M} (hf : ContMDiffAt I I' r f x)
    {σ : Π y : M', TangentSpace I' y [⋀^Fin k]→L[𝕜] Trivial M' F y}
    (hσ : MDifferentiableAt I' (I'.prod 𝓘(𝕜, AF')) (fun y ↦ TotalSpace.mk' AF' y (σ y)) (f x)) :
    DifferentialForm.extDeriv I (DifferentialForm.pullback I I' f σ) x =
      DifferentialForm.pullback I I' f (DifferentialForm.extDeriv I' σ) x := by
  have hz : extChartAt I x x ∈ range I :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hG : writtenInExtChartAt I I' x f (extChartAt I x x) = extChartAt I' (f x) (f x) := by
    simp [writtenInExtChartAt]
  have h1 : ContMDiffAt I I' 1 f x := hf.of_le (one_le_two.trans (le_minSmoothness.trans hr))
  have hnhds : ∀ᶠ y in 𝓝 x, MDifferentiableAt I I' f y ∧ f y ∈ (chartAt H' (f x)).source :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp h1).and (hf.continuousAt.preimage_mem_nhds
      ((chartAt H' (f x)).open_source.mem_nhds (mem_chart_source H' (f x))))
      |>.mono fun y hy ↦ ⟨hy.1.mdifferentiableAt one_ne_zero, hy.2⟩
  have heq : DifferentialForm.chartRepr I (DifferentialForm.pullback I I' f σ) x
      =ᶠ[𝓝[range I] extChartAt I x x] fun z ↦
        (DifferentialForm.chartRepr I' σ (f x)
          (writtenInExtChartAt I I' x f z)).compContinuousLinearMap
            (fderivWithin 𝕜 (writtenInExtChartAt I I' x f) (range I) z) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x,
      nhdsWithin_le_nhds (extChartAt_preimage_mem_nhds hnhds)] with z hz hy
    exact DifferentialForm.chartRepr_pullback σ hz hy.2 hy.1
  have hGr : ContDiffWithinAt 𝕜 r (writtenInExtChartAt I I' x f) (range I) (extChartAt I x x) :=
    (contMDiffAt_iff.mp hf).2
  have hpull := extDerivWithin_pullback (t := range I')
    (hG ▸ DifferentialForm.differentiableWithinAt_chartRepr I' hσ) hGr hr I.uniqueDiffOn
    (I.range_subset_closure_interior hz) hz (fun _ _ ↦ mem_range_self _)
  rw [DifferentialForm.extDeriv, DifferentialForm.extDerivChart, heq.extDerivWithin_eq_of_mem hz,
    hpull,
    ← ContinuousAlternatingMap.trivializationAt_symm_inCoordinates (F₁ := E) (F₂ := F) x
      (DifferentialForm.pullback I I' f (DifferentialForm.extDeriv I' σ) x)]
  congr 1
  rw [show inCoordinates E F x x x x _ = DifferentialForm.coord I _ x x from rfl,
    DifferentialForm.coord_pullback _ _ (mem_chart_source H' (f x)),
    inTangentCoordinates_mfderiv_eq_fderivWithin (mem_chart_source H x)
      (mem_chart_source H' (f x)) (h1.mdifferentiableAt one_ne_zero), DifferentialForm.coord,
    DifferentialForm.inCoordinates_extDeriv, hG]
  rfl

/-- A form closed at `f x` pulls back to a form closed at `x`. -/
lemma DifferentialForm.extDeriv_pullback_eq_zero {r : ℕ∞ω} (hr : minSmoothness 𝕜 2 ≤ r)
    {f : M → M'} {x : M} (hf : ContMDiffAt I I' r f x)
    {σ : Π y : M', TangentSpace I' y [⋀^Fin k]→L[𝕜] Trivial M' F y}
    (hσ : MDifferentiableAt I' (I'.prod 𝓘(𝕜, AF')) (fun y ↦ TotalSpace.mk' AF' y (σ y)) (f x))
    (hσx : DifferentialForm.extDeriv I' σ (f x) = 0) :
    DifferentialForm.extDeriv I (DifferentialForm.pullback I I' f σ) x = 0 :=
  (DifferentialForm.extDeriv_pullback hr hf hσ).trans
    ((congrArg (fun T => ContinuousAlternatingMap.compContinuousLinearMap T (mfderiv I I' f x))
      hσx).trans (ContinuousAlternatingMap.zero_compContinuousLinearMap _))

/-- Pullback of `C^m` forms along a `C^p` map with `m + 1 ≤ p`, as a `𝕜`-linear map. The bound
`m ≤ ∞` comes from smoothness of alternating precomposition. -/
def DifferentialForm.pullbackₗ {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}
    [IsManifold I 1 M] [IsManifold I' 1 M'] {m p : ℕ∞ω} (hm : m ≤ ∞) (hmp : m + 1 ≤ p)
    (f : C^p⟮I, M; I', M'⟯) :
    DifferentialForm (M := M') I' F k m →ₗ[𝕜] DifferentialForm (M := M) I F k m where
  toFun σ := ⟨DifferentialForm.pullback I I' f σ,
    fun x ↦ DifferentialForm.contMDiffAt_pullback hm hmp (f.contMDiff x) (σ.contMDiff (f x))⟩
  map_add' σ τ := ContMDiffSection.ext fun x ↦ by
    change DifferentialForm.pullback I I' f ⇑(σ + τ) x = _
    rw [ContMDiffSection.coe_add]
    rfl
  map_smul' c σ := ContMDiffSection.ext fun x ↦ by
    change DifferentialForm.pullback I I' f ⇑(c • σ) x = _
    rw [ContMDiffSection.coe_smul]
    rfl

@[simp]
lemma DifferentialForm.pullbackₗ_apply {m p : ℕ∞ω} (hm : m ≤ ∞) (hmp : m + 1 ≤ p)
    (f : C^p⟮I, M; I', M'⟯) (σ : DifferentialForm (M := M') I' F k m) (x : M) :
    DifferentialForm.pullbackₗ hm hmp f σ x =
      (σ (f x)).compContinuousLinearMap (mfderiv I I' f x) :=
  rfl

@[simp]
lemma DifferentialForm.pullbackₗ_id {m p : ℕ∞ω} (hm : m ≤ ∞) (hmp : m + 1 ≤ p) :
    DifferentialForm.pullbackₗ (M := M) (M' := M) (I := I) (I' := I) (F := F) (k := k) hm hmp
      ContMDiffMap.id = LinearMap.id :=
  LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦ congrFun (DifferentialForm.pullback_id σ) x

/-- Functoriality of the linear pullback (Bourbaki 8.3.1 (2)): `(g ∘ f)^* = f^* ∘ g^*`. -/
lemma DifferentialForm.pullbackₗ_comp [IsManifold I'' 1 M''] {m p : ℕ∞ω} (hm : m ≤ ∞)
    (hmp : m + 1 ≤ p) (g : C^p⟮I', M'; I'', M''⟯) (f : C^p⟮I, M; I', M'⟯) :
    DifferentialForm.pullbackₗ (F := F) (k := k) hm hmp (g.comp f) =
      (DifferentialForm.pullbackₗ hm hmp f).comp (DifferentialForm.pullbackₗ hm hmp g) := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le (le_add_self.trans hmp)).ne'
  exact LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦ DifferentialForm.pullback_comp
    ((g.contMDiff (f x)).mdifferentiableAt hp) ((f.contMDiff x).mdifferentiableAt hp) σ

/-- `d` commutes with the linear pullback: `d ∘ f^* = f^* ∘ d` from `C^n` `k`-forms to `C^m`
`(k + 1)`-forms, for `f` of class `p` with `n + 1 ≤ p` and `minSmoothness 𝕜 2 ≤ p`. -/
lemma DifferentialForm.extDerivₗ_comp_pullbackₗ [IsManifold I (minSmoothness 𝕜 2) M]
    [IsManifold I' (minSmoothness 𝕜 2) M'] {m n p : ℕ∞ω}
    (hmn : m + 1 ≤ n) (hn : n ≤ ∞) (hnp : n + 1 ≤ p) (hp : minSmoothness 𝕜 2 ≤ p)
    (f : C^p⟮I, M; I', M'⟯) :
    (DifferentialForm.extDerivₗ I (F := F) (k := k) hmn).comp
        (DifferentialForm.pullbackₗ hn hnp f) =
      (DifferentialForm.pullbackₗ (le_self_add.trans (hmn.trans hn))
        (hmn.trans (le_self_add.trans hnp)) f).comp (DifferentialForm.extDerivₗ I' hmn) :=
  LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦ DifferentialForm.extDeriv_pullback hp
    (f.contMDiff x) ((σ.contMDiff (f x)).mdifferentiableAt
      (zero_lt_one.trans_le (le_add_self.trans hmn)).ne')

end
