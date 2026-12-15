/-
Copyright (c) 2026 Michał Pacholski. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michał Pacholski, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Trivial

/-!
# Induced Hom-bundle covariant derivative

Given two fiber bundles `V₁` and `V₂` endowed with covariant derivatives, we define the induced
covariant derivative acting on a section `ϕ` of the Hom-bundle `Hom(V₁, V₂)`, such that it satisfies
the Leibniz rule:

## i. Overview

`(∇_X ϕ) v = ∇_X (ϕ v) - ϕ ∇_X v`,

where `v` is a section of `V₁`.

* `IsCovariantDerivativeOn.homBundleAt`: the induced covariant derivative on the Hom-bundle
  evaluated at a single point `x`.
* `IsCovariantDerivativeOn.homBundle`: `IsCovariantDerivativeOn.homBundleAt` is a covariant
  derivative on a set `s`.
* `CovariantDerivative.homBundle`: globally defined covariant derivative on the Hom-bundle,
  as a bundled object.

**Implementation notes**

The base manifold may be infinite-dimensional; only the source bundle `V₁` has finite rank.

## ii. Key results

* `CovariantDerivative.homBundle_apply`, `CovariantDerivative.homBundle_apply_eq_extend`: the
  Leibniz rule `(∇_X ϕ) v = ∇_X (ϕ v) - ϕ ∇_X v`.
* `CovariantDerivative.eq_homBundle_of_leibniz`: the Leibniz rule characterizes the induced
  covariant derivative.
* `CovariantDerivative.homBundle_smulRight`: the Leibniz rule `∇(α ⊗ σ) = ∇α ⊗ σ + α ⊗ ∇σ` for
  a tensor product, with the dual connection `cov.homBundle (trivial I M 𝕜)` on `α`.
* `CovariantDerivative.homBundle_homBundle_apply`: the Leibniz rule
  `(∇_X Φ)(σ, τ) = ∇_X (Φ(σ, τ)) - Φ(∇_X σ, τ) - Φ(σ, ∇_X τ)` for a section `Φ` of
  `Hom(V₁, Hom(V₂, V₃))`.

## iii. Table of contents

- A. Induced Hom-bundle covariant derivative

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic`
-/

/-!
## A. Induced Hom-bundle covariant derivative
-/

open Bundle
open scoped Manifold ContDiff Topology

public noncomputable section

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

-- Second fiber bundle
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)]
  [∀ x : M, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]

local notation "TH% " A =>
  fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ V₁ x →L[𝕜] V₂ x) y (A y)


namespace IsCovariantDerivativeOn

-- Unbundled covariant derivatives on the two fiber bundles
variable
  (cov₁ : ((x : M) → V₁ x) → (x : M) → TangentSpace I x →L[𝕜] V₁ x)
  (cov₂ : ((x : M) → V₂ x) → (x : M) → TangentSpace I x →L[𝕜] V₂ x)

variable {s : Set M} {ϕ : (x : M) → V₁ x →L[𝕜] V₂ x}

@[expose] public section

/-- The induced covariant derivative acting on a section `ϕ` of a Hom bundle `Hom(V₁, V₂)`
as a bare function. -/
def homBundleAux (ϕ : (x : M) → V₁ x →L[𝕜] V₂ x) (x : M) :
    TangentSpace I x → ((y : M) → V₁ y) → V₂ x := fun X v ↦
  cov₂ (fun y ↦ (ϕ y (v y))) x X - ϕ x (cov₁ v x X)

end

variable {cov₁ cov₂}

lemma homBundleAux_tensorial
    (hcov₁ : IsCovariantDerivativeOn F₁ cov₁ s) (hcov₂ : IsCovariantDerivativeOn F₂ cov₂ s)
    (x : M) (hϕ : MDiffAt (TH% ϕ) x) (X : TangentSpace I x)
    (hx : x ∈ s := by trivial) :
    TensorialAt I F₁ (homBundleAux cov₁ cov₂ ϕ x X) x where
  smul hf hv := by
    simp [homBundleAux, ← Pi.smul_def', hcov₁.leibniz hv hf, hcov₂.leibniz
      (MDifferentiableAt.clm_bundle_apply hϕ hv) hf, smul_sub]
  add hv hv' := by
    rename_i hϕ _ _
    simp [homBundleAux, ← Pi.add_def, hcov₂.add
      (MDifferentiableAt.clm_bundle_apply hϕ hv) (MDifferentiableAt.clm_bundle_apply hϕ hv'),
      hcov₁.add hv hv']
    abel

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] [ContMDiffVectorBundle 1 F₁ V₁ I]

@[expose] public section

open Classical in
/--
Given `cov₁` and `cov₂`, which are covariant derivatives on fiber bundles `V₁` and `V₂`
respectively, `homBundleAt` is the induced covariant derivative on the Hom-bundle `Hom(V₁, V₂)`
evaluated at a single point `x`. It is defined through the Leibniz rule:

`(∇_X ϕ) v = ∇_X (ϕ v) - ϕ ∇_X v`,

where `ϕ : V₁ x →L[𝕜] V₂ x` is a section of the Hom-bundle, and `v` is a section of `V₁`

If `ϕ` is not differentiable at `x`, it returns `0` as a junk value. -/
def homBundleAt
    (hcov₁ : IsCovariantDerivativeOn F₁ cov₁ s) (hcov₂ : IsCovariantDerivativeOn F₂ cov₂ s)
    (ϕ : (x : M) → V₁ x →L[𝕜] V₂ x) (x : M) :
    TangentSpace I x →L[𝕜] V₁ x →L[𝕜] V₂ x where
  toFun X :=
    if hϕ : MDiffAt (TH% ϕ) x then
      if hx : x ∈ s then
        TensorialAt.mkHom
          (homBundleAux cov₁ cov₂ ϕ x X) x (homBundleAux_tensorial hcov₁ hcov₂ x hϕ X)
      else 0
    else 0
  map_add' X X' := by
    split_ifs
    · ext
      simp [TensorialAt.mkHom_apply_eq_extend, homBundleAux]
      exact add_sub_add_comm ..
    · simp only [add_zero]
    · simp only [add_zero]
  map_smul' m X := by
    split_ifs
    · ext
      simp [TensorialAt.mkHom_apply_eq_extend, homBundleAux, smul_sub]
    · simp only [RingHom.id_apply, smul_zero]
    · simp only [RingHom.id_apply, smul_zero]
  cont := by
    split_ifs
    · let e₁ := VectorBundle.continuousLinearEquivAt 𝕜 F₁ V₁ x
      let e₂ := VectorBundle.continuousLinearEquivAt 𝕜 F₂ V₂ x
      apply (e₁.arrowCongrSL e₂).toHomeomorph.comp_continuous_iff.mp
      apply continuous_clm_apply.mpr
      intro v
      simp only [ContinuousLinearEquiv.coe_toHomeomorph, Function.comp_apply,
        ContinuousLinearEquiv.arrowCongrSL_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, TensorialAt.mkHom_apply_eq_extend, homBundleAux, map_sub]
      fun_prop
    · exact continuous_const
    · exact continuous_const

end

lemma homBundleAt_apply
    (hcov₁ : IsCovariantDerivativeOn F₁ cov₁ s) (hcov₂ : IsCovariantDerivativeOn F₂ cov₂ s)
    {ϕ : (x : M) → V₁ x →L[𝕜] V₂ x}
    {x : M} (hϕ : MDiffAt (TH% ϕ) x)
    {v : (x : M) → V₁ x} (hv : MDiffAt (T% v) x)
    (X : TangentSpace I x) (hx : x ∈ s := by trivial) :
    (hcov₁.homBundleAt hcov₂) ϕ x X (v x) = cov₂ (fun y ↦ (ϕ y (v y))) x X - ϕ x (cov₁ v x X) := by
  simp [homBundleAt, dite_eq_left hϕ, dite_eq_left hx,
    (homBundleAux_tensorial hcov₁ hcov₂ x hϕ X hx).mkHom_apply hv, homBundleAux]

lemma homBundleAt_apply_eq_extend
    (hcov₁ : IsCovariantDerivativeOn F₁ cov₁ s) (hcov₂ : IsCovariantDerivativeOn F₂ cov₂ s)
    {ϕ : (x : M) → V₁ x →L[𝕜] V₂ x}
    {x : M} (hϕ : MDiffAt (TH% ϕ) x)
    {v : V₁ x}
    (X : TangentSpace I x) (hx : x ∈ s := by trivial) :
    (hcov₁.homBundleAt hcov₂) ϕ x X v = (cov₂ (fun y ↦ (ϕ y) (FiberBundle.extend F₁ v y)) x) X
      - (ϕ x) ((cov₁ (FiberBundle.extend F₁ v) x) X) := by
  simp [homBundleAt, dite_eq_left hϕ, dite_eq_left hx,
    (homBundleAux_tensorial hcov₁ hcov₂ x hϕ X hx).mkHom_apply_eq_extend, homBundleAux]

/-- `homBundleAt` is a covariant derivative on `s`. -/
lemma homBundle
    (hcov₁ : IsCovariantDerivativeOn F₁ cov₁ s) (hcov₂ : IsCovariantDerivativeOn F₂ cov₂ s) :
    IsCovariantDerivativeOn (F₁ →L[𝕜] F₂) (hcov₁.homBundleAt hcov₂) s where
  add  := by
    intro ϕ ϕ' x hϕ hϕ' hx
    ext X v
    simp [homBundleAt]
    have h_add : (MDiffAt fun x ↦ (⟨x, ϕ x + ϕ' x⟩ :
      TotalSpace (F₁ →L[𝕜] F₂) fun x ↦ V₁ x →L[𝕜] V₂ x)) x:=
      mdifferentiableAt_add_section hϕ hϕ'
    simp [dite_eq_left hϕ, dite_eq_left hϕ', dite_eq_left h_add, dite_eq_left hx]
    simp [TensorialAt.mkHom_apply_eq_extend, homBundleAux]
    simp [← Pi.add_def]
    simp [hcov₂.add
        (MDifferentiableAt.clm_bundle_apply hϕ (FiberBundle.mdifferentiableAt_extend I F₁ v))
        (MDifferentiableAt.clm_bundle_apply hϕ' (FiberBundle.mdifferentiableAt_extend I F₁ v)),
      add_apply]
    abel
  leibniz := by
    intro ϕ g x hϕ hg hx
    ext X v
    simp [homBundleAt]
    have h_smul : (MDiffAt fun x ↦ (⟨x, g x • ϕ x⟩ :
      TotalSpace (F₁ →L[𝕜] F₂) fun x ↦ V₁ x →L[𝕜] V₂ x
    )) x := MDifferentiableAt.smul_section hg hϕ
    simp [dite_eq_left hϕ, dite_eq_left h_smul]
    simp [TensorialAt.mkHom_apply_eq_extend, homBundleAux, dite_eq_left hx]
    simp [← Pi.smul_def']
    simp [hcov₂.leibniz
      (MDifferentiableAt.clm_bundle_apply hϕ (FiberBundle.mdifferentiableAt_extend I F₁ v)) hg]
    simp [smul_sub]
    abel

/-- A fibre map satisfying the Leibniz rule on differentiable sections is `homBundleAt`. -/
lemma eq_homBundleAt_of_leibniz
    (hcov₁ : IsCovariantDerivativeOn F₁ cov₁ s) (hcov₂ : IsCovariantDerivativeOn F₂ cov₂ s)
    {ϕ : (x : M) → V₁ x →L[𝕜] V₂ x} {x : M} (hϕ : MDiffAt (TH% ϕ) x)
    {L : TangentSpace I x →L[𝕜] V₁ x →L[𝕜] V₂ x}
    (hL : ∀ (X : TangentSpace I x) (v : (y : M) → V₁ y), MDiffAt (T% v) x →
      L X (v x) = cov₂ (fun y ↦ ϕ y (v y)) x X - ϕ x (cov₁ v x X))
    (hx : x ∈ s := by trivial) : L = hcov₁.homBundleAt hcov₂ ϕ x := by
  ext X v
  rw [homBundleAt_apply_eq_extend hcov₁ hcov₂ hϕ X hx,
    ← hL X (FiberBundle.extend F₁ v) (FiberBundle.mdifferentiableAt_extend I F₁ v),
    FiberBundle.extend_apply_self]

end IsCovariantDerivativeOn

namespace CovariantDerivative

-- Global covariant derivatives on the two fiber bundles as bundled objects
variable (cov₁ : CovariantDerivative I F₁ V₁) (cov₂ : CovariantDerivative I F₂ V₂)

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] [ContMDiffVectorBundle 1 F₁ V₁ I]

@[expose] public section

/-- The global induced covariant derivative on a Hom-bundle `Hom(V₁, V₂)` as a bundled object. -/
def homBundle :
    CovariantDerivative I (F₁ →L[𝕜] F₂) (fun x ↦ V₁ x →L[𝕜] V₂ x) where
  toFun ϕ x := cov₁.isCovariantDerivativeOnUniv.homBundleAt cov₂.isCovariantDerivativeOnUniv ϕ x
  isCovariantDerivativeOnUniv := IsCovariantDerivativeOn.homBundle cov₁.isCovariantDerivativeOnUniv
        cov₂.isCovariantDerivativeOnUniv

end

lemma homBundle_apply
    {ϕ : (x : M) → V₁ x →L[𝕜] V₂ x}
    {x : M} (hϕ : MDiffAt (TH% ϕ) x)
    {v : (x : M) → V₁ x} (hv : MDiffAt (T% v) x)
    (X : TangentSpace I x) :
    (cov₁.homBundle cov₂) ϕ x X (v x) = cov₂ (fun y ↦ (ϕ y (v y))) x X - ϕ x (cov₁ v x X) := by
  simp [homBundle,
    cov₁.isCovariantDerivativeOnUniv.homBundleAt_apply cov₂.isCovariantDerivativeOnUniv hϕ hv]


lemma homBundle_apply_eq_extend
    {ϕ : (x : M) → V₁ x →L[𝕜] V₂ x}
    {x : M} (hϕ : MDiffAt (TH% ϕ) x)
    {v : V₁ x}
    (X : TangentSpace I x) :
    (cov₁.homBundle cov₂) ϕ x X v = (cov₂ (fun y ↦ (ϕ y) (FiberBundle.extend F₁ v y)) x) X
      - (ϕ x) ((cov₁ (FiberBundle.extend F₁ v) x) X) := by
  simp [homBundle, cov₁.isCovariantDerivativeOnUniv.homBundleAt_apply_eq_extend
    cov₂.isCovariantDerivativeOnUniv hϕ]

/-- A fibre map satisfying the Leibniz rule at `x` on differentiable sections is the induced
covariant derivative at `x`. -/
lemma eq_homBundle_of_leibniz
    {ϕ : (x : M) → V₁ x →L[𝕜] V₂ x} {x : M} (hϕ : MDiffAt (TH% ϕ) x)
    {L : TangentSpace I x →L[𝕜] V₁ x →L[𝕜] V₂ x}
    (hL : ∀ (X : TangentSpace I x) (v : (y : M) → V₁ y), MDiffAt (T% v) x →
      L X (v x) = cov₂ (fun y ↦ ϕ y (v y)) x X - ϕ x (cov₁ v x X)) :
    L = cov₁.homBundle cov₂ ϕ x :=
  cov₁.isCovariantDerivativeOnUniv.eq_homBundleAt_of_leibniz
    cov₂.isCovariantDerivativeOnUniv hϕ hL

/-- The identity endomorphism is parallel: the two terms in the Leibniz difference cancel. -/
@[simp]
lemma homBundle_id (cov : CovariantDerivative I F₁ V₁) :
    cov.homBundle cov (fun x ↦ ContinuousLinearMap.id 𝕜 (V₁ x)) = 0 := by
  ext x X v
  rw [homBundle_apply_eq_extend cov cov (Bundle.mdifferentiableAt_id_section I F₁ V₁ x) X]
  simp

/-- The Leibniz rule for a tensor product: the induced connection on `Hom(V₁, V₂)`
differentiates `α ⊗ σ` as `∇α ⊗ σ + α ⊗ ∇σ`, with the dual connection on `α`. -/
lemma homBundle_smulRight {α : Π x, V₁ x →L[𝕜] 𝕜} {σ : Π x, V₂ x} {x : M}
    (hα : MDiffAt (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] 𝕜) (E := fun y ↦ V₁ y →L[𝕜] 𝕜) y (α y)) x)
    (hσ : MDiffAt (T% σ) x) (X : TangentSpace I x) :
    cov₁.homBundle cov₂ (fun y ↦ (α y).smulRight (σ y)) x X =
      (cov₁.homBundle (trivial I M 𝕜) α x X).smulRight (σ x) + (α x).smulRight (cov₂ σ x X) := by
  ext v
  have hV := FiberBundle.mdifferentiableAt_extend I F₁ v
  have hf : MDiffAt (fun y ↦ α y (FiberBundle.extend F₁ v y)) x :=
    (mdifferentiableAt_section I _).1 (hα.clm_bundle_apply hV)
  have h1 := cov₁.homBundle_apply (trivial I M 𝕜) hα hV X
  rw [homBundle_apply_eq_extend cov₁ cov₂ (hα.smulRight_bundle hσ) X]
  simp only [ContinuousLinearMap.smulRight_apply]
  rw [show (fun y ↦ α y (FiberBundle.extend F₁ v y) • σ y) =
      (fun y ↦ α y (FiberBundle.extend F₁ v y)) • σ from rfl,
    cov₂.isCovariantDerivativeOnUniv.leibniz hσ hf]
  simp only [FiberBundle.extend_apply_self, trivial_apply] at h1
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    FiberBundle.extend_apply_self, h1]
  rw [sub_smul]
  abel

section TwoSlot

-- Third fiber bundle
variable [FiniteDimensional 𝕜 F₂] [ContMDiffVectorBundle 1 F₂ V₂ I]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module 𝕜 (V₃ x)]
  [∀ x : M, TopologicalSpace (V₃ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul 𝕜 (V₃ x)]
  [FiberBundle F₃ V₃] [VectorBundle 𝕜 F₃ V₃] (cov₃ : CovariantDerivative I F₃ V₃)

/-- The Leibniz rule for a two-slot tensor: for a section `Φ` of `Hom(V₁, Hom(V₂, V₃))` and
sections `σ`, `τ` differentiable at the point,
`(∇_X Φ)(σ, τ) = ∇_X (Φ(σ, τ)) - Φ(∇_X σ, τ) - Φ(σ, ∇_X τ)`. Bilinear forms are the case
`V₃ = Trivial M 𝕜`, where the first term is the derivative of the function `Φ(σ, τ)`. -/
lemma homBundle_homBundle_apply {Φ : (x : M) → V₁ x →L[𝕜] V₂ x →L[𝕜] V₃ x} {x : M}
    (hΦ : MDiffAt (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂ →L[𝕜] F₃)
      (E := fun y ↦ V₁ y →L[𝕜] V₂ y →L[𝕜] V₃ y) y (Φ y)) x)
    {σ : (x : M) → V₁ x} (hσ : MDiffAt (T% σ) x) {τ : (x : M) → V₂ x}
    (hτ : MDiffAt (T% τ) x) (X : TangentSpace I x) :
    cov₁.homBundle (cov₂.homBundle cov₃) Φ x X (σ x) (τ x) =
      cov₃ (fun y ↦ Φ y (σ y) (τ y)) x X - Φ x (cov₁ σ x X) (τ x) -
        Φ x (σ x) (cov₂ τ x X) := by
  rw [cov₁.homBundle_apply (cov₂.homBundle cov₃) hΦ hσ X, sub_apply,
    cov₂.homBundle_apply cov₃ (hΦ.clm_bundle_apply hσ) hτ X]
  abel

end TwoSlot

end CovariantDerivative
