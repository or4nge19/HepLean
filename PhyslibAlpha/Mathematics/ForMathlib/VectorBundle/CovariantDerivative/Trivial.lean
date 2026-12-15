/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The trivial connection

The trivial connection on the trivial bundle `M × F` sends a section, a function `σ : M → F`, to
its differential.

## i. Overview

On a `C¹` manifold it is `C^n` for every `n`, including `ω`, with no dimension
or completeness hypothesis on the base or the fibre. Conversely, on a boundaryless manifold a
function whose differential is `C^k` at `x`, for finite `k`, is `C^{k+1}` at `x`.

* `CovariantDerivative.trivial`: the trivial connection.

## ii. Key results

* `CovariantDerivative.contMDiffAt_trivial`: the differential of a `C^{n+1}` function is `C^n`.
* `CovariantDerivative.contMDiffAt_of_contMDiffAt_trivial`: a function whose differential is
  `C^k` is `C^{k+1}`.
* `CovariantDerivative.contMDiffAt_clm_comp_trivial`: `y ↦ A y ∘ dσ_y` is `C^n` for `A` `C^n`
  and `σ` `C^{n+1}`.
* `CovariantDerivative.contMDiffCovariantDerivative_trivial`: the trivial connection is `C^n`
  for every `n`.

## iii. Table of contents

- A. The trivial connection

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic`
* `Mathlib.Geometry.Manifold.ContMDiffMFDeriv`
-/

/-!
## A. The trivial connection
-/

open Bundle NormedSpace Filter
open scoped Manifold ContDiff Topology

public noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace CovariantDerivative

/-- The *trivial connection* on the trivial bundle: the differential of the function defining a
section. -/
@[expose] def trivial : CovariantDerivative I F (Bundle.Trivial M F) where
  toFun σ x := mvfderiv I σ x
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hτ _ ↦ mvfderiv_add
        ((mdifferentiableAt_section I _).1 hσ) ((mdifferentiableAt_section I _).1 hτ)
      leibniz := fun hσ hf _ ↦ mvfderiv_smul hf ((mdifferentiableAt_section I _).1 hσ) }

variable {I M F}

@[simp] lemma trivial_apply (σ : M → F) (x : M) :
    trivial I M F σ x = mvfderiv I σ x := rfl

/-- Constant sections are parallel. -/
lemma trivial_const (v : F) (x : M) :
    trivial I M F (fun _ ↦ v) x = 0 :=
  mvfderiv_const v

/-- The trivial connection on a function with derivative `L` at `x` is `L`. -/
lemma trivial_apply_of_hasMFDerivAt {σ : M → F} {x : M}
    {L : TangentSpace I x →L[𝕜] TangentSpace 𝓘(𝕜, F) (σ x)}
    (hσ : HasMFDerivAt I 𝓘(𝕜, F) σ x L) :
    trivial I M F σ x = (fromTangentSpace (σ x)).toContinuousLinearMap ∘L L := by
  rw [trivial_apply, mvfderiv, hσ.mfderiv]

variable [IsManifold I 1 M] {n : ℕ∞ω}

/-- The differential of a function `C^{n+1}` at `x` is a section of `Hom(TM, F)` that is `C^n`
at `x`. -/
lemma contMDiffAt_trivial {σ : M → F} {x : M}
    (hσ : ContMDiffAt I 𝓘(𝕜, F) (n + 1) σ x) :
    ContMDiffAt I (I.prod 𝓘(𝕜, E →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (E →L[𝕜] F)
        (E := fun y ↦ TangentSpace I y →L[𝕜] Bundle.Trivial M F y)
        y (trivial I M F σ y)) x := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have h := hσ.mfderiv_const (m := n) le_rfl
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  ext v
  simp [ContinuousLinearMap.inCoordinates, inTangentCoordinates, trivial_apply, mvfderiv,
    TangentBundle.continuousLinearMapAt_model_space, fromTangentSpace]
  rfl

/-- For `A` differentiable at `x` and `σ` `C²` at `x`, the section `y ↦ A y ∘ dσ_y` of
`Hom(TM, M × F')` is differentiable at `x`. -/
lemma mdifferentiableAt_clm_comp_trivial {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {A : M → F →L[𝕜] F'} {σ : M → F} {x : M} (hA : MDiffAt A x)
    (hσ : ContMDiffAt I 𝓘(𝕜, F) 2 σ x) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[𝕜] F')
      (E := fun y ↦ TangentSpace I y →L[𝕜] Bundle.Trivial M F' y) y
      ((A y).comp (trivial I M F σ y))) x := by
  have hσ' := (contMDiffAt_trivial (n := 1) hσ).mdifferentiableAt one_ne_zero
  rw [mdifferentiableAt_hom_bundle] at hσ' ⊢
  refine ⟨hσ'.1, (hA.clm_comp hσ'.2).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun y ↦ ?_)⟩
  ext v
  simp [ContinuousLinearMap.inCoordinates]

/-- For `A` `C^n` and `σ` `C^{n+1}` at `x`, the section `y ↦ A y ∘ dσ_y` of `Hom(TM, M × F')`
is `C^n` at `x`. -/
lemma contMDiffAt_clm_comp_trivial {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {A : M → F →L[𝕜] F'} {σ : M → F} {x : M} (hA : ContMDiffAt I 𝓘(𝕜, F →L[𝕜] F') n A x)
    (hσ : ContMDiffAt I 𝓘(𝕜, F) (n + 1) σ x) :
    ContMDiffAt I (I.prod 𝓘(𝕜, E →L[𝕜] F')) n (fun y ↦ TotalSpace.mk' (E →L[𝕜] F')
      (E := fun y ↦ TangentSpace I y →L[𝕜] Bundle.Trivial M F' y) y
      ((A y).comp (trivial I M F σ y))) x := by
  have hσ' := contMDiffAt_trivial hσ
  rw [contMDiffAt_hom_bundle] at hσ' ⊢
  refine ⟨hσ'.1, (hA.clm_comp hσ'.2).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun y ↦ ?_)⟩
  ext v
  simp [ContinuousLinearMap.inCoordinates]

/-- On a boundaryless manifold, a function differentiable near `x` whose differential is `C^k`
at `x`, for finite `k`, is `C^{k+1}` at `x`: the converse of `contMDiffAt_trivial`. -/
lemma contMDiffAt_of_contMDiffAt_trivial [I.Boundaryless] {k : ℕ}
    {σ : M → F} {x : M} (hσ : ∀ᶠ y in 𝓝 x, MDiffAt σ y)
    (hdσ : ContMDiffAt I (I.prod 𝓘(𝕜, E →L[𝕜] F)) k
      (fun y ↦ TotalSpace.mk' (E →L[𝕜] F)
        (E := fun y ↦ TangentSpace I y →L[𝕜] Bundle.Trivial M F y) y (trivial I M F σ y)) x) :
    ContMDiffAt I 𝓘(𝕜, F) (k + 1) σ x := by
  set φ := extChartAt I x
  rw [contMDiffAt_iff]
  refine ⟨hσ.self_of_nhds.continuousAt, ?_⟩
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp, I.range_eq_univ,
    contDiffWithinAt_univ]
  have hφx : φ.symm (φ x) = x := φ.left_inv (mem_extChartAt_source x)
  -- the points of the chart target near `φ x` where `σ` is differentiable
  have hU : ∀ᶠ z in 𝓝 (φ x), z ∈ φ.target ∧ φ.symm z ∈ (chartAt H x).source ∧
      MDiffAt σ (φ.symm z) := by
    have hc : ContinuousAt φ.symm (φ x) := continuousAt_extChartAt_symm x
    rw [ContinuousAt, hφx] at hc
    filter_upwards [extChartAt_target_mem_nhds (I := I) x,
      hc.eventually (Filter.Eventually.and (chart_source_mem_nhds H x) hσ)] with z hz hz'
    exact ⟨hz, hz'⟩
  rw [contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun z ↦ (mvfderiv I σ (φ.symm z)).comp (mfderiv 𝓘(𝕜, E) I φ.symm z), ⟨_, hU, ?_⟩, ?_⟩
  · rintro z ⟨hz, -, hσz⟩
    have hsymm : MDiffAt φ.symm z := by
      have := mdifferentiableWithinAt_extChartAt_symm hz
      rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at this
    exact hasMFDerivAt_iff_hasFDerivAt.mp (hσz.hasMFDerivAt.comp z hsymm.hasMFDerivAt)
  · rw [contMDiffAt_hom_bundle] at hdσ
    have hsymm : ContMDiffAt 𝓘(𝕜, E) I k φ.symm (φ x) := by
      have := contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := k) x
      rwa [I.range_eq_univ, contMDiffWithinAt_univ] at this
    refine (contMDiffAt_iff_contDiffAt.mp (hdσ.2.comp_of_eq hsymm hφx)).congr_of_eventuallyEq ?_
    filter_upwards [hU] with z hzU
    obtain ⟨hz, hzs, -⟩ := hzU
    ext v
    simp only [Function.comp_apply, ContinuousLinearMap.inCoordinates, trivial_apply,
      ContinuousLinearMap.comp_apply]
    rw [TangentBundle.symmL_trivializationAt hzs, φ.right_inv hz, I.range_eq_univ,
      mfderivWithin_univ]
    simp
    rfl

/-- The trivial connection is `C^n` on every open set. -/
lemma contMDiffCovariantDerivativeOn_trivial_of_isOpen {s : Set M} (hs : IsOpen s) :
    ContMDiffCovariantDerivativeOn F n (trivial I M F).toFun s where
  contMDiff hσ x hx := by
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_trivial
    exact (contMDiffAt_section_iff x).1 (hσ.contMDiffAt (hs.mem_nhds hx))

/-- The trivial connection is `C^n` for every `n`, including `ω`. -/
instance contMDiffCovariantDerivative_trivial :
    ContMDiffCovariantDerivative (trivial I M F) n where
  contMDiff := contMDiffCovariantDerivativeOn_trivial_of_isOpen isOpen_univ

/-- The trivial connection is `C^n` on the base set of the trivialization at any point. -/
lemma contMDiffCovariantDerivativeOn_trivial (x : M) :
    ContMDiffCovariantDerivativeOn F n (trivial I M F).toFun
      (trivializationAt F (Bundle.Trivial M F) x).baseSet :=
  contMDiffCovariantDerivativeOn_trivial_of_isOpen isOpen_univ

end CovariantDerivative
