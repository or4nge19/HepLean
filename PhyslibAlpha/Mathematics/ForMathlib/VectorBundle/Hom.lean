/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.ContMDiff.FiniteDimension
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Basic

/-!
# Smoothness of sections of hom bundles, detected on frames

Over a complete field, a family `ϕ` of continuous linear maps `V₁ x →L[𝕜] V₂ x` out of a
finite-rank bundle `V₁` is a `C^n` section of the hom bundle as soon as its values on the local
frame of a trivialization are `C^n` sections of `V₂`.

## i. Overview

Hence such a family is `C^n` as soon as it
sends `C^m` sections to `C^n` sections on open sets, for any `m`. The file also shows that the
identity endomorphism, the tensor product `α ⊗ σ` of a covector field and a section, and the
composition of hom sections are differentiable, or `C^n`, when their inputs are.

**Implementation notes**

The criteria `contMDiffAt_hom_section_of_apply` and its variants never synthesize the model of the
hom bundle, so they apply to iterated hom bundles such as the curvature tensor.

## ii. Key results

* `Bundle.Trivialization.contMDiffOn_symmL_const`: the local frame of a trivialization is `C^n`.
* `Bundle.Trivialization.contMDiffOn_hom_section_of_symmL`: a hom section is `C^n` on a frame
  domain when its values on the frame are.
* `contMDiffAt_hom_section_of_apply`, `contMDiffOn_hom_section_of_apply`: a hom section is `C^n`
  when it sends `C^m` sections to `C^n` sections on open sets;
  `contMDiffOn_hom_hom_section_of_apply` is the version for two-slot tensors.
* `Bundle.contMDiffAt_id_section`: the identity endomorphism is `C^n`, with no finite rank.
* `MDifferentiableAt.smulRight_bundle`, `ContMDiffAt.smulRight_bundle`,
  `MDifferentiableAt.clm_comp_bundle`: tensor products and compositions of hom sections.

## iii. Table of contents

- A. Smoothness of sections of hom bundles, detected on frames

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.Hom`
-/

/-!
## A. Smoothness of sections of hom bundles, detected on frames
-/

public section
open Bundle Function Set NormedSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace Bundle.Trivialization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : WithTop ℕ∞} [ContMDiffVectorBundle n F V I]

/-- The local frame of a trivialization is `C^n`: for a fixed model vector `w`, the section
`x ↦ e.symmL 𝕜 x w` is `C^n` on `e.baseSet`, since its coordinate in `e` is the constant `w`. -/
lemma contMDiffOn_symmL_const (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (w : F) :
    ContMDiffOn I (I.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (e.symmL 𝕜 x w))
      e.baseSet := by
  refine (e.contMDiffOn_section_iff e.open_baseSet subset_rfl).mpr ?_
  refine (contMDiffOn_const (c := w)).congr fun x hx ↦ ?_
  rw [← continuousLinearMapAt_apply_of_mem (R := 𝕜) e hx, e.continuousLinearMapAt_symmL hx]

end Bundle.Trivialization

namespace Bundle.Trivialization

section HomBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {B : Type*} [TopologicalSpace B] {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F₁ E₁ IB] [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]

/-- The values on a frame detect smoothness of a hom section on an open subset of the frame
domain: finite rank turns `C^n` values on the frame into a `C^n` map in coordinates. No regularity
of the target bundle is needed. -/
lemma contMDiffOn_hom_section_of_symmL_of_subset (e : Trivialization F₁ (π F₁ E₁))
    [MemTrivializationAtlas e] {t : Set B} (ht : IsOpen t) (hte : t ⊆ e.baseSet)
    (ϕ : ∀ x, E₁ x →L[𝕜] E₂ x)
    (h : ∀ w : F₁, ContMDiffOn IB (IB.prod 𝓘(𝕜, F₂)) n
      (fun x ↦ TotalSpace.mk' F₂ x (ϕ x (e.symmL 𝕜 x w))) t) :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) x (ϕ x)) t := by
  intro x₀ hx₀t
  have hx₀ : x₀ ∈ e.baseSet := hte hx₀t
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have ht₁ : x₀ ∈ (trivializationAt F₁ E₁ x₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F₁ E₁ x₀
  have ht₂ : x₀ ∈ (trivializationAt F₂ E₂ x₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F₂ E₂ x₀
  -- The readouts assemble into a `C^n` map into `F₁ →L[𝕜] F₂`.
  have hΨ : ContMDiffAt IB 𝓘(𝕜, F₁ →L[𝕜] F₂) n
      (fun x ↦ ((trivializationAt F₂ E₂ x₀).continuousLinearMapAt 𝕜 x).comp
        ((ϕ x).comp (e.symmL 𝕜 x))) x₀ := by
    rw [contMDiffAt_clm_apply]
    intro w
    have hσ := (h w).contMDiffAt (ht.mem_nhds hx₀t)
    rw [Bundle.contMDiffAt_section_iff] at hσ
    refine hσ.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt F₂ E₂ x₀).open_baseSet.mem_nhds ht₂] with y hy
    exact (trivializationAt F₂ E₂ x₀).continuousLinearMapAt_apply_of_mem 𝕜 hy _
  -- Changing from `e` to the reference trivialization at `x₀` costs one coordinate change.
  have hc : ContMDiffAt IB 𝓘(𝕜, F₁ →L[𝕜] F₁) n
      (fun x ↦ ((trivializationAt F₁ E₁ x₀).coordChangeL 𝕜 e x : F₁ →L[𝕜] F₁)) x₀ :=
    (contMDiffOn_coordChangeL (trivializationAt F₁ E₁ x₀) e).contMDiffAt
      (((trivializationAt F₁ E₁ x₀).open_baseSet.inter e.open_baseSet).mem_nhds ⟨ht₁, hx₀⟩)
  refine (hΨ.clm_comp hc).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt F₁ E₁ x₀).open_baseSet.mem_nhds ht₁,
    e.open_baseSet.mem_nhds hx₀] with y h1 h2
  have hsymm : (e.symmL 𝕜 y).comp
      ((trivializationAt F₁ E₁ x₀).coordChangeL 𝕜 e y : F₁ →L[𝕜] F₁)
      = (trivializationAt F₁ E₁ x₀).symmL 𝕜 y := by
    ext v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    -- The inverse frame identities apply only on the common base set.
    rw [(trivializationAt F₁ E₁ x₀).coordChangeL_apply e ⟨h1, h2⟩ v,
      ← e.continuousLinearMapAt_apply_of_mem 𝕜 h2, e.symmL_continuousLinearMapAt h2,
      (trivializationAt F₁ E₁ x₀).symmL_apply h1]
  rw [ContinuousLinearMap.inCoordinates, ← hsymm]
  simp only [← ContinuousLinearMap.comp_assoc]

/-- A family of continuous linear maps is a `C^n` section of the hom bundle on the base set of a
trivialization as soon as its values on the frame of that trivialization are `C^n`. -/
lemma contMDiffOn_hom_section_of_symmL (e : Trivialization F₁ (π F₁ E₁))
    [MemTrivializationAtlas e] (ϕ : ∀ x, E₁ x →L[𝕜] E₂ x)
    (h : ∀ w : F₁, ContMDiffOn IB (IB.prod 𝓘(𝕜, F₂)) n
      (fun x ↦ TotalSpace.mk' F₂ x (ϕ x (e.symmL 𝕜 x w))) e.baseSet) :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) x (ϕ x)) e.baseSet :=
  contMDiffOn_hom_section_of_symmL_of_subset e e.open_baseSet subset_rfl ϕ h

end HomBundle

end Bundle.Trivialization

section Identity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

-- Base manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

-- First fiber bundle
variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)]
  [∀ x : M, TopologicalSpace (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul 𝕜 (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]


namespace Bundle

variable (I F₁ V₁) in
/-- The identity endomorphism is smooth because its matrix in every local frame is constant. -/
lemma contMDiffAt_id_section {n : ℕ∞ω} (x : M) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₁)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₁) (E := fun z ↦ V₁ z →L[𝕜] V₁ z) y
        (ContinuousLinearMap.id 𝕜 (V₁ y))) x := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  refine (contMDiffAt_const (c := ContinuousLinearMap.id 𝕜 F₁)).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt F₁ V₁ x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt F₁ V₁ x)] with y hy
  ext w
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_id', id_eq]
  exact (trivializationAt F₁ V₁ x).continuousLinearMapAt_symmL hy w

variable (I F₁ V₁) in
/-- Differentiability of the identity endomorphism in a differentiable bundle. -/
lemma mdifferentiableAt_id_section [ContMDiffVectorBundle 1 F₁ V₁ I] (x : M) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₁))
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₁) (E := fun z ↦ V₁ z →L[𝕜] V₁ z) y
        (ContinuousLinearMap.id 𝕜 (V₁ y))) x :=
  (contMDiffAt_id_section I F₁ V₁ (n := 1) x).mdifferentiableAt one_ne_zero

end Bundle

end Identity

section Apply

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  {m n : ℕ∞ω} [ContMDiffVectorBundle m F₁ V₁ I] [ContMDiffVectorBundle n F₁ V₁ I]

/-- Differentiability into a space of operators with finite-dimensional source is detected
by evaluation. This works over a model with corners as well. -/
lemma mdifferentiableAt_clm_apply_iff {Φ : M → F₁ →L[𝕜] F₂} {x : M} :
    MDifferentiableAt I 𝓘(𝕜, F₁ →L[𝕜] F₂) Φ x ↔
      ∀ w, MDifferentiableAt I 𝓘(𝕜, F₂) (fun y ↦ Φ y w) x := by
  refine ⟨fun h w ↦ h.clm_apply mdifferentiableAt_const, fun h ↦ ?_⟩
  let d := Module.finrank 𝕜 F₁
  have hd : d = Module.finrank 𝕜 (Fin d → 𝕜) := (Module.finrank_fin_fun 𝕜).symm
  let e := ContinuousLinearEquiv.ofFinrankEq hd
  let L := (e.arrowCongr (1 : F₂ ≃L[𝕜] F₂)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp Φ, ← L.symm_comp_self]
  exact L.symm.differentiable.differentiableAt.comp_mdifferentiableAt
    (mdifferentiableAt_pi_space.mpr fun _ ↦ h _)

/-- Test a Hom section on differentiable sections at one point. The source has finite
rank, while the target needs only a topological vector bundle structure. -/
lemma mdifferentiableAt_hom_section_of_apply [ContMDiffVectorBundle 1 F₁ V₁ I]
    {ϕ : ∀ x, V₁ x →L[𝕜] V₂ x} {x : M}
    (h : ∀ σ : ∀ y, V₁ y, MDiffAt (T% σ) x →
      MDifferentiableAt I (I.prod 𝓘(𝕜, F₂)) (fun y ↦ TotalSpace.mk' F₂ y (ϕ y (σ y))) x) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₂))
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ V₁ y →L[𝕜] V₂ y) y (ϕ y)) x := by
  let e := trivializationAt F₁ V₁ x
  let g := trivializationAt F₂ V₂ x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F₁ V₁ x
  have hg : x ∈ g.baseSet := FiberBundle.mem_baseSet_trivializationAt F₂ V₂ x
  rw [mdifferentiableAt_hom_bundle]
  refine ⟨mdifferentiableAt_id, mdifferentiableAt_clm_apply_iff.2 fun w ↦ ?_⟩
  have hw := ((e.contMDiffOn_symmL_const (I := I) (n := 1) w).contMDiffAt
    (e.open_baseSet.mem_nhds he)).mdifferentiableAt one_ne_zero
  refine ((mdifferentiableAt_totalSpace ..).mp (h _ hw)).2.congr_of_eventuallyEq ?_
  filter_upwards [g.open_baseSet.mem_nhds hg] with y hy
  exact g.continuousLinearMapAt_apply_of_mem 𝕜 hy _

/-- A hom section is `C^n` at a point if it sends `C^m` sections to `C^n` sections on every open
set: the preferred frame at the point is such a section, and finite rank concludes. The model of
the target may itself be a space of linear maps, since no model of the hom bundle is synthesized.
-/
lemma contMDiffAt_hom_section_of_apply {ϕ : ∀ x, V₁ x →L[𝕜] V₂ x} (x : M)
    (h : ∀ s : Set M, IsOpen s → ∀ σ : ∀ x, V₁ x, CMDiff[s] m (T% σ) →
      ContMDiffOn I (I.prod 𝓘(𝕜, F₂)) n (fun y ↦ TotalSpace.mk' F₂ y (ϕ y (σ y))) s) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ V₁ y →L[𝕜] V₂ y) y (ϕ y)) x := by
  let e := trivializationAt F₁ V₁ x
  exact (e.contMDiffOn_hom_section_of_symmL ϕ fun w ↦ h e.baseSet e.open_baseSet _
    (e.contMDiffOn_symmL_const w)).contMDiffAt
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F₁ V₁ x))

/-- A hom section is `C^n` on an open set if it sends `C^m` sections to `C^n` sections on every
open subset. -/
lemma contMDiffOn_hom_section_of_apply {ϕ : ∀ x, V₁ x →L[𝕜] V₂ x} {s : Set M} (hs : IsOpen s)
    (h : ∀ s' ⊆ s, IsOpen s' → ∀ σ : ∀ x, V₁ x, CMDiff[s'] m (T% σ) →
      ContMDiffOn I (I.prod 𝓘(𝕜, F₂)) n (fun y ↦ TotalSpace.mk' F₂ y (ϕ y (σ y))) s') :
    ContMDiffOn I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ V₁ y →L[𝕜] V₂ y) y (ϕ y)) s := by
  intro x hx
  let e := trivializationAt F₁ V₁ x
  have hse : IsOpen (s ∩ e.baseSet) := hs.inter e.open_baseSet
  exact ((e.contMDiffOn_hom_section_of_symmL_of_subset hse inter_subset_right ϕ fun w ↦
    h _ inter_subset_left hse _ ((e.contMDiffOn_symmL_const w).mono inter_subset_right)).contMDiffAt
      (hse.mem_nhds ⟨hx, FiberBundle.mem_baseSet_trivializationAt F₁ V₁ x⟩)).contMDiffWithinAt

omit [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)] in
/-- A two-slot tensor field is `C^n` on an open set if it sends pairs of `C^m` sections to `C^n`
sections on every open subset: `contMDiffOn_hom_section_of_apply` applied to each slot in turn. -/
lemma contMDiffOn_hom_hom_section_of_apply [FiniteDimensional 𝕜 F₂]
    [ContMDiffVectorBundle m F₂ V₂ I] [ContMDiffVectorBundle n F₂ V₂ I]
    {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
    {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)]
    [∀ x, AddCommGroup (V₃ x)] [∀ x, Module 𝕜 (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
    [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul 𝕜 (V₃ x)]
    [FiberBundle F₃ V₃] [VectorBundle 𝕜 F₃ V₃]
    {Φ : ∀ x, V₁ x →L[𝕜] V₂ x →L[𝕜] V₃ x} {s : Set M} (hs : IsOpen s)
    (h : ∀ s' ⊆ s, IsOpen s' → ∀ σ : ∀ x, V₁ x, CMDiff[s'] m (T% σ) →
      ∀ τ : ∀ x, V₂ x, CMDiff[s'] m (T% τ) →
        ContMDiffOn I (I.prod 𝓘(𝕜, F₃)) n (fun y ↦ TotalSpace.mk' F₃ y (Φ y (σ y) (τ y))) s') :
    ContMDiffOn I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₂ →L[𝕜] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂ →L[𝕜] F₃)
        (E := fun y ↦ V₁ y →L[𝕜] V₂ y →L[𝕜] V₃ y) y (Φ y)) s :=
  contMDiffOn_hom_section_of_apply (V₂ := fun y ↦ V₂ y →L[𝕜] V₃ y) hs
    fun _ hs' ho σ hσ ↦ contMDiffOn_hom_section_of_apply ho
      fun s'' hs'' ho' τ hτ ↦ h s'' (hs''.trans hs') ho' σ (hσ.mono hs'') τ hτ

end Apply

section SmulRight

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x : M, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x : M, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  {α : Π x, V₁ x →L[𝕜] 𝕜} {σ : Π x, V₂ x} {x : M}

/-- The tensor product `α ⊗ σ = fun x ↦ (α x).smulRight (σ x)` of a covector field `α` of `V₁` and
a section `σ` of `V₂`, a section of the hom bundle from `V₁` to `V₂`, is differentiable when both
factors are. -/
lemma MDifferentiableAt.smulRight_bundle
    (hα : MDiffAt (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] 𝕜) (E := fun y ↦ V₁ y →L[𝕜] 𝕜) y (α y)) x)
    (hσ : MDiffAt (T% σ) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ V₁ y →L[𝕜] V₂ y) y
      ((α y).smulRight (σ y))) x := by
  rw [mdifferentiableAt_hom_bundle] at hα ⊢
  refine ⟨hα.1, ?_⟩
  have key := ((ContinuousLinearMap.smulRightL 𝕜 F₁ F₂).mdifferentiableAt.comp x hα.2).clm_apply
    ((mdifferentiableAt_section I σ).1 hσ)
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt F₂ V₂ x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt F₂ V₂ x)] with y hy
  ext w
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, map_smul, Trivialization.continuousLinearMapAt_apply,
    Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_comp, Function.comp_apply, ContinuousLinearMap.smulRightL_apply_apply]
  rw [Trivialization.coe_linearMapAt_of_mem _ hy]

end SmulRight

section Comp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x : M, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x : M, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module 𝕜 (V₃ x)] [∀ x : M, TopologicalSpace (V₃ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul 𝕜 (V₃ x)]
  [FiberBundle F₃ V₃] [VectorBundle 𝕜 F₃ V₃]
  {ϕ : Π x, V₁ x →L[𝕜] V₂ x} {ψ : Π x, V₂ x →L[𝕜] V₃ x} {x : M}

/-- The composition `ψ ∘ ϕ` of a differentiable section `ϕ` of the hom bundle from `V₁` to `V₂`
and a differentiable section `ψ` of the hom bundle from `V₂` to `V₃` is differentiable: in
coordinates it is the composition of the coordinates (`ContinuousLinearMap.inCoordinates_comp`).
-/
lemma MDifferentiableAt.clm_comp_bundle
    (hψ : MDiffAt (fun y ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃) (E := fun y ↦ V₂ y →L[𝕜] V₃ y) y
      (ψ y)) x)
    (hϕ : MDiffAt (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ V₁ y →L[𝕜] V₂ y) y
      (ϕ y)) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₃) (E := fun y ↦ V₁ y →L[𝕜] V₃ y) y
      ((ψ y).comp (ϕ y))) x := by
  rw [mdifferentiableAt_hom_bundle] at hψ hϕ ⊢
  refine ⟨hϕ.1, (hψ.2.clm_comp hϕ.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [(trivializationAt F₂ V₂ x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt F₂ V₂ x)] with y hy
  exact inCoordinates_comp x x x hy (ϕ y) (ψ y)

end Comp

section SmulRight

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x : M, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x : M, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  {α : Π x, V₁ x →L[𝕜] 𝕜} {σ : Π x, V₂ x} {x : M} {n : ℕ∞ω}

/-- The tensor product `α ⊗ σ = fun x ↦ (α x).smulRight (σ x)` of a `C^n` covector field `α` and a
`C^n` section `σ` is `C^n`. -/
lemma ContMDiffAt.smulRight_bundle
    (hα : CMDiffAt n (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] 𝕜) (E := fun y ↦ V₁ y →L[𝕜] 𝕜) y (α y)) x)
    (hσ : CMDiffAt n (T% σ) x) :
    CMDiffAt n (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ V₁ y →L[𝕜] V₂ y) y
      ((α y).smulRight (σ y))) x := by
  rw [contMDiffAt_hom_bundle] at hα ⊢
  refine ⟨hα.1, ?_⟩
  have key := ((ContinuousLinearMap.smulRightL 𝕜 F₁ F₂).contMDiff.contMDiffAt.comp x
    hα.2).clm_apply ((contMDiffAt_section_iff x).1 hσ)
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt F₂ V₂ x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt F₂ V₂ x)] with y hy
  ext w
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, map_smul, Trivialization.continuousLinearMapAt_apply,
    Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_comp, Function.comp_apply, ContinuousLinearMap.smulRightL_apply_apply]
  rw [Trivialization.coe_linearMapAt_of_mem _ hy]

end SmulRight
