/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.ContMDiffMap
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Pullback

/-!
# Sections along composite maps

## i. Overview

Precomposition and application of the tangent map transport sections along maps
without imposing more regularity on the base map than each operation requires.

## ii. Key results

* `pullbackComp`
* `mfderivAlong_apply`
* `mfderivComp`
* `mfderivComp_apply`

## iii. Table of contents

- A. Sections along composite maps

## iv. References

* `Mathlib.Geometry.Manifold.ContMDiffMFDeriv`
* `Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection`
* `Mathlib.Geometry.Manifold.VectorBundle.Hom`
-/

/-!
## A. Sections along composite maps
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω}
  {V : M' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y : M', TopologicalSpace (V y)] [∀ y : M', Nonempty (V y)] [FiberBundle F V]
  {K : Type*} [FunLike K M M'] [ContinuousMapClass K M M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {B : M'' → Type*} [TopologicalSpace (TotalSpace G B)]
  [∀ y : M'', TopologicalSpace (B y)] [∀ y : M'', Nonempty (B y)] [FiberBundle G B]

namespace ContMDiffSection

/-- **A section along `f`, read along `g`**: `x ↦ s (g x)`, a `C^n` section of `(f ∘ g) *ᵖ B` for
`s` a `C^n` section of `f *ᵖ B` and `g` a `C^n` map. Only
`f`'s type carries the exponent `p ≥ n`; it enters through `ContMDiffMap.ofLe`. -/
def pullbackComp {p : ℕ∞ω} (hnp : n ≤ p) (g : C^n⟮I, M; I', M'⟯) {f : C^p⟮I', M'; I'', M''⟯}
    (s : Cₛ^n⟮I'; G, (f : M' → M'') *ᵖ B⟯) :
    Cₛ^n⟮I; G, (((ContMDiffMap.ofLe hnp f).comp g : C^n⟮I, M; I'', M''⟯) : M → M'') *ᵖ B⟯ where
  toFun x := s (g x)
  contMDiff_toFun x₀ := (contMDiffAt_section_pullback_iff
    (((ContMDiffMap.ofLe hnp f).comp g).contMDiff x₀)).mpr
    (((contMDiffAt_section_pullback_iff (σ := fun y => s y)
      ((f.contMDiff (g x₀)).of_le hnp)).mp (s.contMDiff (g x₀))).comp x₀ (g.contMDiff x₀))

/-- Precomposition evaluates the original section at the image point. -/
@[simp] lemma pullbackComp_apply {p : ℕ∞ω} (hnp : n ≤ p) (g : C^n⟮I, M; I', M'⟯)
    {f : C^p⟮I', M'; I'', M''⟯} (s : Cₛ^n⟮I'; G, (f : M' → M'') *ᵖ B⟯) (x : M) :
    pullbackComp hnp g s x = s (g x) :=
  rfl

/-- `pullback` is `pullbackComp` of the pullback along the identity. -/
lemma pullback_eq_pullbackComp {p : ℕ∞ω} (hnp : n ≤ p) (f : C^p⟮I, M; I'', M''⟯)
    (s : Cₛ^n⟮I''; G, B⟯) :
    pullback hnp f s = pullbackComp le_rfl (ContMDiffMap.ofLe hnp f)
      (pullback le_rfl (ContMDiffMap.id : C^n⟮I'', M''; I'', M''⟯) s) :=
  rfl

variable [IsManifold I 1 M] [IsManifold I' 1 M'] [IsManifold I'' 1 M'']

/-- **A relèvement pushed through a tangent map**: for `ψ` a `C^n` relèvement of a `C^n` map `g`
into `T M'` (a section of `g *ᵖ T M'`) and `f` of class `C^p`, `n + 1 ≤ p`,
`x ↦ T_{g x} f (ψ x)`, a `C^n` relèvement of `f ∘ g` into `T M''`. -/
def mfderivAlong {p : ℕ∞ω} (hnp : n + 1 ≤ p) (g : C^n⟮I, M; I', M'⟯) (f : C^p⟮I', M'; I'', M''⟯)
    (ψ : Cₛ^n⟮I; E', (g : M → M') *ᵖ (TangentSpace I' : M' → Type _)⟯) :
    Cₛ^n⟮I; E'', (((ContMDiffMap.ofLe (le_self_add.trans hnp) f).comp g :
      C^n⟮I, M; I'', M''⟯) : M → M'') *ᵖ (TangentSpace I'' : M'' → Type _)⟯ where
  toFun x := mfderiv I' I'' f (g x) (ψ x)
  contMDiff_toFun x₀ := by
    refine (contMDiffAt_section_pullback_iff (F := E'') (V := TangentSpace I'')
      (σ := fun x ↦ mfderiv I' I'' f (g x) (ψ x))
      (((ContMDiffMap.ofLe (le_self_add.trans hnp) f).comp g).contMDiff x₀)).mpr ?_
    exact ContMDiffAt.clm_apply_of_inCoordinates (F₁ := E') (E₁ := TangentSpace I') (F₂ := E'')
      (E₂ := TangentSpace I'') (b₁ := g)
      (b₂ := (ContMDiffMap.ofLe (le_self_add.trans hnp) f).comp g)
      (ϕ := fun x ↦ mfderiv I' I'' f (g x)) (v := fun x ↦ ψ x)
      (ContMDiffAt.mfderiv (fun _ => f) g ((f.contMDiff (g x₀)).comp (f := Prod.snd)
        (x₀, g x₀) contMDiffAt_snd) (g.contMDiff x₀) hnp)
      ((contMDiffAt_section_pullback_iff (g.contMDiff x₀)).mp (ψ.contMDiff x₀))
      (((ContMDiffMap.ofLe (le_self_add.trans hnp) f).comp g).contMDiff x₀)

/-- The section along the composite evaluates by the tangent map. -/
@[simp] lemma mfderivAlong_apply {p : ℕ∞ω} (hnp : n + 1 ≤ p) (g : C^n⟮I, M; I', M'⟯)
    (f : C^p⟮I', M'; I'', M''⟯)
    (ψ : Cₛ^n⟮I; E', (g : M → M') *ᵖ (TangentSpace I' : M' → Type _)⟯) (x : M) :
    mfderivAlong hnp g f ψ x = mfderiv I' I'' f (g x) (ψ x) :=
  rfl

/-- A `C^n` vector field pushed through the tangent map of a `C^p` map with `n + 1 ≤ p`:
`x ↦ T_x f (X x)`, a section of `f *ᵖ T M'`: `mfderivAlong` along
the identity. -/
def mfderivComp {p : ℕ∞ω} (hnp : n + 1 ≤ p) (f : C^p⟮I, M; I', M'⟯)
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^n⟮I; E', (f : M → M') *ᵖ (TangentSpace I' : M' → Type _)⟯ :=
  mfderivAlong hnp ContMDiffMap.id f (pullback le_rfl ContMDiffMap.id X)

/-- The pushforward along a map evaluates by its derivative. -/
@[simp] lemma mfderivComp_apply {p : ℕ∞ω} (hnp : n + 1 ≤ p) (f : C^p⟮I, M; I', M'⟯)
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    mfderivComp hnp f X x = mfderiv I I' f x (X x) :=
  rfl

end ContMDiffSection

end
