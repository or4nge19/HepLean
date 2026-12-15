/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap.Omega
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap.Precomp
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap.Ultrametric
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Alternating.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.CoordChange

/-!
# The bundle of continuous alternating maps is a `C^n` vector bundle

Let `E₁` and `E₂` be `C^n` vector bundles with model fibres `F₁` and `F₂`.

## i. Overview

The coordinate changes
of the bundle `x ↦ E₁ x [⋀^ι]→L[𝕜] E₂ x` of continuous alternating maps are post-composition with
those of `E₂` after alternating precomposition with those of `E₁`. So this bundle is `C^n` as soon
as alternating precomposition `ContinuousAlternatingMap.compContinuousLinearMapCLM` is `C^n` on
`F₁ →L[𝕜] F₁`, which is the condition that the functor of `ι`-alternating maps be a vector
functor of class `C^n`, and this condition is also necessary. It holds for every `n ≤ ∞`; at
`n = ω` it holds when `(card ι)!` is nonzero in `𝕜`, when `F₁` is finite-dimensional over a
complete field, and in several ultrametric cases.

* `unitGluingCore`: two charts over the operator algebra of `F₁`, glued along the invertible
  operators by `b ↦ b`.

**Implementation notes**

At `ω`, alternating precomposition is analytic exactly when it is the diagonal of a continuous
`card ι`-linear map (`ContinuousAlternatingMap.contDiff_omega_compContinuousLinearMapCLM_iff`).
Such a lift need not exist: McCarthy gives a counterexample in characteristic `2` with
$F_1 = \ell^\infty$ and `ι = Fin 2`, so no instance at `ω` holds for every model fibre. Bourbaki
defines vector functors on Banach spaces over a complete valued field; here neither the field nor
the model fibres need be complete.

## ii. Key results

* `ContMDiffVectorBundle.continuousAlternatingMap_of_contDiff`: the bundle of continuous
  alternating maps is `C^n` when alternating precomposition is `C^n`.
* `contDiff_compContinuousLinearMapCLM_of_contMDiffVectorBundle`: conversely, the bundle built
  from `unitGluingCore` and a trivial value bundle is `C^n` only if alternating precomposition is.
* `ContMDiffVectorBundle.continuousAlternatingMap_of_leInfty`: the instance for `n ≤ ∞`, over every
  nontrivially normed field.
* `ContMDiffVectorBundle.continuousAlternatingMap_of_neZero`,
  `ContMDiffVectorBundle.continuousAlternatingMap_of_finiteDimensional`: the instances for every
  `n`, `ω` included, when `(card ι)!` is nonzero in `𝕜`, and when `F₁` is finite-dimensional over a
  complete field.
* `ContMDiffVectorBundle.continuousAlternatingMap_of_unconditionalBasis`,
  `ContMDiffVectorBundle.continuousAlternatingMap_of_countable_dense_span`,
  `ContMDiffVectorBundle.continuousAlternatingMap_of_separableSpace`,
  `ContMDiffVectorBundle.continuousAlternatingMap_of_norm_mem_zpow`: the case `ω` on ultrametric
  model fibres, in every characteristic.

## iii. Table of contents

- A. The bundle of continuous alternating maps is a `C^n` vector bundle
- B. Analytic cases in positive characteristic
- C. Preferred coordinates of continuous alternating maps
- D. The condition on alternating precomposition is necessary

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques*, 7.6.1–7.6.2.
* McCarthy, *alternating-analytic-counterexample* (2026),
  github.com/Deicyde/alternating-analytic-counterexample.
-/

/-!
## A. The bundle of continuous alternating maps is a `C^n` vector bundle
-/

@[expose] public section

noncomputable section

open Bundle Set OpenPartialHomeomorph ContinuousLinearMap Pretrivialization
open scoped Manifold Bundle Topology ContDiff Nat NNReal

variable {𝕜 B F₁ F₂ ι : Type*} [Fintype ι]
  {E₁ : B → Type*} {E₂ : B → Type*} [NontriviallyNormedField 𝕜]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {e₁ e₁' : Trivialization F₁ (π F₁ E₁)}
  {e₂ e₂' : Trivialization F₂ (π F₂ E₂)}

local notation "AF" => F₁ [⋀^ι]→L[𝕜] F₂
local notation "AE" => fun (b : B) ↦ E₁ b [⋀^ι]→L[𝕜] E₂ b

variable {n : ℕ∞ω}

/-- The coordinate changes of the bundle of continuous alternating maps are `C^n` as soon as
alternating precomposition on the model fibre is: they are post-composition with the coordinate
changes of `E₂`, which is continuous linear, and precomposition with those of `E₁`. -/
lemma Pretrivialization.contMDiffOn_continuousAlternatingMapCoordChange
    (hΦ : ContDiff 𝕜 n fun g : F₁ →L[𝕜] F₁ ↦
      (ContinuousAlternatingMap.compContinuousLinearMapCLM g : AF →L[𝕜] AF))
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB]
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₁']
    [MemTrivializationAtlas e₂] [MemTrivializationAtlas e₂'] :
    ContMDiffOn IB 𝓘(𝕜, AF →L[𝕜] AF) n
      (Pretrivialization.continuousAlternatingMapCoordChange (𝕜 := 𝕜) (ι := ι) e₁ e₁' e₂ e₂')
      (e₁.baseSet ∩ e₂.baseSet ∩ (e₁'.baseSet ∩ e₂'.baseSet)) := by
  have hpost : ContMDiffOn IB 𝓘(𝕜, AF →L[𝕜] AF) n
      (fun b ↦ ContinuousLinearMap.compContinuousAlternatingMapCLM (ι := ι) 𝕜 F₁ F₂ F₂
        (e₂.coordChangeL 𝕜 e₂' b))
      (e₁.baseSet ∩ e₂.baseSet ∩ (e₁'.baseSet ∩ e₂'.baseSet)) := by
    refine (ContinuousAlternatingMap.contDiff_compContinuousAlternatingMapCLM
      (ι := ι) (𝕜 := 𝕜) (E := F₁) (F := F₂) (G := F₂) (n := n)).contMDiff.comp_contMDiffOn
      ((contMDiffOn_coordChangeL (IB := IB) e₂ e₂' (n := n)).mono ?_)
    mfld_set_tac
  have hpre : ContMDiffOn IB 𝓘(𝕜, AF →L[𝕜] AF) n
      (fun b ↦ (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := ι)
        (e₁'.coordChangeL 𝕜 e₁ b : F₁ →L[𝕜] F₁) : AF →L[𝕜] AF))
      (e₁.baseSet ∩ e₂.baseSet ∩ (e₁'.baseSet ∩ e₂'.baseSet)) := by
    refine hΦ.contMDiff.comp_contMDiffOn
      ((contMDiffOn_coordChangeL (IB := IB) e₁' e₁ (n := n)).mono ?_)
    mfld_set_tac
  simpa +unfoldPartialApp only [Pretrivialization.continuousAlternatingMapCoordChange,
    ContinuousLinearEquiv.coe_continuousAlternatingMapCongr,
    ContinuousLinearEquiv.symm_symm] using hpost.clm_comp hpre

variable [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

/-- The bundle of continuous alternating maps between `C^n` vector bundles is `C^n` whenever
alternating precomposition `ContinuousAlternatingMap.compContinuousLinearMapCLM` is `C^n` on
`F₁ →L[𝕜] F₁`: the condition that the functor of `ι`-alternating maps be a vector functor of
class `C^n` (Bourbaki, *Variétés* 7.6.1–7.6.2). The condition is necessary
(`contDiff_compContinuousLinearMapCLM_of_contMDiffVectorBundle`). -/
lemma ContMDiffVectorBundle.continuousAlternatingMap_of_contDiff
    (hΦ : ContDiff 𝕜 n fun g : F₁ →L[𝕜] F₁ ↦
      (ContinuousAlternatingMap.compContinuousLinearMapCLM g : AF →L[𝕜] AF))
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB] :
    ContMDiffVectorBundle n AF AE IB :=
  letI : (Bundle.ContinuousAlternatingMap.vectorPrebundle 𝕜 ι F₁ E₁ F₂ E₂ :
      VectorPrebundle 𝕜 AF AE).IsContMDiff IB n :=
    { exists_contMDiffCoordChange := by
        rintro _ ⟨e₁, e₂, he₁, he₂, rfl⟩ _ ⟨e₁', e₂', he₁', he₂', rfl⟩
        exact ⟨_, Pretrivialization.contMDiffOn_continuousAlternatingMapCoordChange hΦ,
          Pretrivialization.continuousAlternatingMapCoordChange_apply
            (𝕜 := 𝕜) (ι := ι) (e₁ := e₁) (e₂ := e₂) (e₁' := e₁') (e₂' := e₂')⟩ }
  (Bundle.ContinuousAlternatingMap.vectorPrebundle 𝕜 ι F₁ E₁ F₂ E₂ :
    VectorPrebundle 𝕜 AF AE).contMDiffVectorBundle IB

open ContinuousAlternatingMap in
/-- On a finite-dimensional model fibre over a complete field the bundle of continuous alternating
maps between `C^n` vector bundles is `C^n` for every `n`, `ω` included, in every characteristic:
the alternating maps are then complemented in the multilinear maps. -/
instance ContMDiffVectorBundle.continuousAlternatingMap_of_finiteDimensional [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 F₁] [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB] :
    ContMDiffVectorBundle n AF AE IB :=
  continuousAlternatingMap_of_contDiff contDiff_compContinuousLinearMapCLM_of_finiteDimensional

open ContinuousAlternatingMap in
/-- When `(card ι)!` is nonzero in `𝕜`, in particular in characteristic zero, the bundle of
continuous alternating maps between `C^n` vector bundles is `C^n` for every `n`, `ω` included: the
normalised alternatization complements the alternating maps in the multilinear maps. For given
fibres the condition is not necessary (`contDiff_omega_compContinuousLinearMapCLM_laurentSeries`).
-/
instance ContMDiffVectorBundle.continuousAlternatingMap_of_neZero [NeZero ((Fintype.card ι)! : 𝕜)]
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB] :
    ContMDiffVectorBundle n AF AE IB :=
  continuousAlternatingMap_of_contDiff contDiff_compContinuousLinearMapCLM_of_neZero

/-- The bundle of continuous alternating maps between `C^n` vector bundles is `C^n` for every
`n ≤ ∞`, over every nontrivially normed field. -/
instance ContMDiffVectorBundle.continuousAlternatingMap_of_leInfty [ENat.LEInfty n]
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB] :
    ContMDiffVectorBundle n AF AE IB :=
  continuousAlternatingMap_of_contDiff
    ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (n := ⊤)).of_le
      ENat.LEInfty.out)

/-!
## B. Analytic cases in positive characteristic

In characteristic `p ≤ card ι` the instance
`ContMDiffVectorBundle.continuousAlternatingMap_of_neZero` does not apply. The theorems below give
the case `ω` on infinite-dimensional ultrametric model fibres, in every characteristic, from a
bounded section of the alternatization built by triangular truncation of a basis of `F₁`. The value
fibre `F₂` is complete and ultrametric throughout, which makes the truncating series converge.
They are theorems and not instances because their hypotheses are not classes.
-/

open ContinuousAlternatingMap in
/-- A bounded unconditional basis of the model fibre makes the alternating Hom-bundle `C^n` for
every `n`, `ω` included, in every characteristic: the triangular truncation of that basis is a
bounded section of the alternatization. -/
lemma ContMDiffVectorBundle.continuousAlternatingMap_of_unconditionalBasis
    [IsUltrametricDist F₂] [CompleteSpace F₂] {β : Type*} {C : ℝ≥0}
    (b : UnconditionalSchauderBasis β 𝕜 F₁) (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖)
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB] :
    ContMDiffVectorBundle n AF AE IB :=
  continuousAlternatingMap_of_contDiff
    (contDiff_compContinuousLinearMapCLM_of_unconditionalBasis_target b hC)

open ContinuousAlternatingMap in
/-- Over a complete field, an ultrametric model fibre with a countable subset of dense span makes
the alternating Hom-bundle `C^n` for every `n`, `ω` included, in every characteristic. The model
fibre `F₁` need not be complete. -/
lemma ContMDiffVectorBundle.continuousAlternatingMap_of_countable_dense_span [CompleteSpace 𝕜]
    [IsUltrametricDist F₁] [IsUltrametricDist F₂] [CompleteSpace F₂] {S : Set F₁}
    (hS : S.Countable) (hd : Dense (Submodule.span 𝕜 S : Set F₁))
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB] :
    ContMDiffVectorBundle n AF AE IB :=
  continuousAlternatingMap_of_contDiff
    (contDiff_compContinuousLinearMapCLM_of_countable_dense_span_target hS hd)

open ContinuousAlternatingMap in
/-- Over a complete field, a separable ultrametric model fibre makes the alternating Hom-bundle
`C^n` for every `n`, `ω` included, in every characteristic. -/
lemma ContMDiffVectorBundle.continuousAlternatingMap_of_separableSpace [CompleteSpace 𝕜]
    [IsUltrametricDist F₁] [TopologicalSpace.SeparableSpace F₁] [IsUltrametricDist F₂]
    [CompleteSpace F₂] [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB] :
    ContMDiffVectorBundle n AF AE IB :=
  continuousAlternatingMap_of_contDiff
    contDiff_compContinuousLinearMapCLM_of_separableSpace_target

open ContinuousAlternatingMap in
/-- Over a complete field whose nonzero norms are the integer powers of some `ρ > 1`, an
ultrametric model fibre of any size makes the alternating Hom-bundle `C^n` for every `n`, `ω`
included, in every characteristic. Over the Laurent series field `K⸨X⸩` in characteristic
`p ≤ card ι`, `(card ι)!` vanishes and alternating precomposition is still analytic
(`contDiff_omega_compContinuousLinearMapCLM_laurentSeries`). -/
lemma ContMDiffVectorBundle.continuousAlternatingMap_of_norm_mem_zpow [CompleteSpace 𝕜]
    [IsUltrametricDist F₁] [IsUltrametricDist F₂] [CompleteSpace F₂] {ρ : ℝ} (hρ : 1 < ρ)
    (hdisc : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k)
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB] :
    ContMDiffVectorBundle n AF AE IB :=
  continuousAlternatingMap_of_contDiff
    (contDiff_compContinuousLinearMapCLM_of_norm_mem_zpow_target hρ hdisc)

/-!
## C. Preferred coordinates of continuous alternating maps
-/

/-- The inverse of a trivialization of the bundle of continuous alternating maps, on a fibre. -/
lemma Trivialization.continuousAlternatingMap_symm_apply
    (e₁ : Trivialization F₁ (π F₁ E₁)) (e₂ : Trivialization F₂ (π F₂ E₂))
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂]
    {b : B} (hb : b ∈ e₁.baseSet ∩ e₂.baseSet) (L : AF) :
    (e₁.continuousAlternatingMap 𝕜 ι e₂).symm b L =
      (e₂.symmL 𝕜 b).compContinuousAlternatingMap
        (L.compContinuousLinearMap (e₁.continuousLinearMapAt 𝕜 b)) :=
  Pretrivialization.continuousAlternatingMap_symm_apply' (e₁ := e₁) (e₂ := e₂) hb L

/-- The inverse of the preferred trivialization of the bundle of continuous alternating maps at
`x`, on the fibre over `x`. -/
lemma FiberBundle.trivializationAt_continuousAlternatingMap_symm (x : B) (L : AF) :
    (trivializationAt AF AE x).symm x L =
      ((trivializationAt F₂ E₂ x).symmL 𝕜 x).compContinuousAlternatingMap
        (L.compContinuousLinearMap ((trivializationAt F₁ E₁ x).continuousLinearMapAt 𝕜 x)) := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap]
  exact Trivialization.continuousAlternatingMap_symm_apply
    (trivializationAt F₁ E₁ x) (trivializationAt F₂ E₂ x)
    ⟨mem_baseSet_trivializationAt F₁ E₁ x, mem_baseSet_trivializationAt F₂ E₂ x⟩ L

/-- Reading a model-fibre vector in preferred coordinates recovers it. -/
lemma ContinuousAlternatingMap.inCoordinates_trivializationAt_symm (x : B) (L : AF) :
    inCoordinates (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂) x x x x
      ((trivializationAt AF AE x).symm x L) = L := by
  let e := trivializationAt AF AE x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt AF AE x
  have h := Trivialization.apply_mk_symm e hx L
  have h₂ := FiberBundle.trivializationAt_continuousAlternatingMap_apply (F₁ := F₁) (F₂ := F₂)
    (E₁ := E₁) (E₂ := E₂) x ⟨x, e.symm x L⟩
  exact (congrArg Prod.snd h₂).symm.trans (congrArg Prod.snd h)

/-- The preferred coordinates of a continuous alternating map are inverted by
`Bundle.Trivialization.symm`. -/
lemma ContinuousAlternatingMap.trivializationAt_symm_inCoordinates (x : B)
    (ϕ : E₁ x [⋀^ι]→L[𝕜] E₂ x) :
    (trivializationAt AF AE x).symm x
      (inCoordinates (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂) x x x x ϕ) = ϕ := by
  let e := trivializationAt AF AE x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt AF AE x
  have h := Trivialization.symm_apply_apply_mk e hx ϕ
  have h₂ := FiberBundle.trivializationAt_continuousAlternatingMap_apply (F₁ := F₁) (F₂ := F₂)
    (E₁ := E₁) (E₂ := E₂) x ⟨x, ϕ⟩
  rw [h₂] at h
  exact h

omit [Fintype ι] [∀ (x : B), IsTopologicalAddGroup (E₂ x)] [∀ (x : B), ContinuousSMul 𝕜 (E₂ x)] in
/-- The coordinates of a continuous alternating map in the preferred trivializations at two
points differ by the coordinate changes of `E₁` and of `E₂`. -/
lemma ContinuousAlternatingMap.inCoordinates_coordChange
    {x₀ x : B} (hx₁ : x ∈ (trivializationAt F₁ E₁ x₀).baseSet)
    (hx₂ : x ∈ (trivializationAt F₂ E₂ x₀).baseSet)
    (ϕ : E₁ x [⋀^ι]→L[𝕜] E₂ x) :
    inCoordinates (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂) x₀ x x₀ x ϕ =
      ((trivializationAt F₂ E₂ x).coordChangeL 𝕜 (trivializationAt F₂ E₂ x₀) x :
          F₂ →L[𝕜] F₂).compContinuousAlternatingMap
        (((inCoordinates (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂) x x x x
            ϕ).compContinuousLinearMap
          ((trivializationAt F₁ E₁ x₀).coordChangeL 𝕜 (trivializationAt F₁ E₁ x) x :
            F₁ →L[𝕜] F₁))) := by
  set e₁ := trivializationAt F₁ E₁ x₀
  set e₁' := trivializationAt F₁ E₁ x
  set e₂ := trivializationAt F₂ E₂ x₀
  set e₂' := trivializationAt F₂ E₂ x
  have hx₁' : x ∈ e₁.baseSet ∩ e₁'.baseSet :=
    ⟨hx₁, mem_baseSet_trivializationAt F₁ E₁ x⟩
  have hx₂' : x ∈ e₂.baseSet ∩ e₂'.baseSet :=
    ⟨hx₂, mem_baseSet_trivializationAt F₂ E₂ x⟩
  have hF : (e₂'.coordChangeL 𝕜 e₂ x : F₂ →L[𝕜] F₂) =
      (e₂.continuousLinearMapAt 𝕜 x).comp (e₂'.symmL 𝕜 x) :=
    Trivialization.coordChangeL_eq_continuousLinearMapAt_comp_symmL (e := e₂') (e' := e₂) hx₂'.symm
  have hE : (e₁'.symmL 𝕜 x).comp (e₁.coordChangeL 𝕜 e₁' x : F₁ →L[𝕜] F₁) = e₁.symmL 𝕜 x :=
    Trivialization.symmL_comp_coordChangeL (e := e₁') (e' := e₁) hx₁'.symm
  ext v
  change e₂.continuousLinearMapAt 𝕜 x (ϕ (e₁.symmL 𝕜 x ∘ v)) =
    (e₂'.coordChangeL 𝕜 e₂ x : F₂ →L[𝕜] F₂)
      ((((e₂'.continuousLinearMapAt 𝕜 x).compContinuousAlternatingMap ϕ).compContinuousLinearMap
          (e₁'.symmL 𝕜 x)).compContinuousLinearMap
        (e₁.coordChangeL 𝕜 e₁' x : F₁ →L[𝕜] F₁) v)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe]
  rw [hF, ContinuousLinearMap.comp_apply]
  simp only [Function.comp_apply]
  rw [Trivialization.symmL_continuousLinearMapAt e₂'
    (mem_baseSet_trivializationAt F₂ E₂ x)]
  rw [← Function.comp_assoc, ← ContinuousLinearMap.coe_comp, hE]

end

/-!
When the value bundle is trivial, the coordinates of a continuous alternating map at two
points differ by precomposition with the coordinate change of `E₁`.
-/

section InCoordinatesTrivial

open FiberBundle Bundle Set

variable {𝕜 B F₁ F₂ ι : Type*} [Fintype ι] [NontriviallyNormedField 𝕜]
  {E₁ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace B]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]

omit [Fintype ι] in
lemma ContinuousAlternatingMap.inCoordinates_coordChange_trivial
    {x₀ x : B} (hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet)
    (ϕ : E₁ x [⋀^ι]→L[𝕜] (Trivial B F₂ x)) :
    inCoordinates (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := Trivial B F₂) x₀ x x₀ x ϕ =
      (inCoordinates (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := Trivial B F₂)
        x x x x ϕ).compContinuousLinearMap
        ((trivializationAt F₁ E₁ x₀).coordChangeL 𝕜 (trivializationAt F₁ E₁ x) x :
          F₁ →L[𝕜] F₁) := by
  have hx₂ : x ∈ (trivializationAt F₂ (Trivial B F₂) x₀).baseSet := by
    change x ∈ (Trivial.trivialization B F₂).baseSet
    exact mem_univ x
  rw [ContinuousAlternatingMap.inCoordinates_coordChange hx hx₂]
  have hpost :
      ((trivializationAt F₂ (Trivial B F₂) x).coordChangeL 𝕜
        (trivializationAt F₂ (Trivial B F₂) x₀) x : F₂ →L[𝕜] F₂) = 1 := by
    change ((Trivial.trivialization B F₂).coordChangeL 𝕜 (Trivial.trivialization B F₂) x :
        F₂ →L[𝕜] F₂) = 1
    rw [Trivial.trivialization.coordChangeL]
    rfl
  rw [hpost, ContinuousLinearMap.one_def, ContinuousLinearMap.id_compContinuousAlternatingMap]

end InCoordinatesTrivial

/-!
A one-slot alternating map is read in coordinates as the linear map it wraps.
-/

section InCoordinatesOfSubsingleton

open Bundle

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Subsingleton ι]
  {B₁ B₂ : Type*} [TopologicalSpace B₁] [TopologicalSpace B₂]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ : B₁ → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {E₂ : B₂ → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

/-- `ContinuousAlternatingMap.inCoordinates` commutes with
`ContinuousAlternatingMap.ofSubsingleton`: a one-slot alternating map is read in coordinates as
the linear map it wraps. -/
lemma ContinuousAlternatingMap.inCoordinates_ofSubsingleton (i : ι) {x₀ x : B₁} {y₀ y : B₂}
    (ϕ : E₁ x →L[𝕜] E₂ y) :
    inCoordinates F₁ F₂ (E₁ := E₁) (E₂ := E₂) x₀ x y₀ y
        (ContinuousAlternatingMap.ofSubsingleton 𝕜 (E₁ x) (E₂ y) i ϕ) =
      ContinuousAlternatingMap.ofSubsingleton 𝕜 F₁ F₂ i
        (ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ) := by
  ext v
  rfl

end InCoordinatesOfSubsingleton

/-!
## D. The condition on alternating precomposition is necessary

Over the operator algebra of a complete `F₁`, two charts glued on the invertible operators by the
tautological transition `b ↦ b` carry a `C^n` vector bundle whose alternating bundle, against a
trivial value bundle, has alternating precomposition itself among its coordinate changes.
-/

section Necessity

open Bundle Set
open scoped Manifold ContDiff

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  (F₁ : Type*) [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [CompleteSpace F₁]

/-- Two charts over the operator algebra of `F₁`, glued on the invertible operators by `b ↦ b`:
the base sets are the units and everything, and the transition out of the first chart is the
tautological one. -/
noncomputable def unitGluingCore : VectorBundleCore 𝕜 (F₁ →L[𝕜] F₁) F₁ Bool where
  baseSet i := match i with
    | false => {b : F₁ →L[𝕜] F₁ | IsUnit b}
    | true => univ
  isOpen_baseSet i := by cases i; exacts [Units.isOpen, isOpen_univ]
  indexAt _ := true
  mem_baseSet_at _ := mem_univ _
  coordChange i j b := match i, j with
    | false, true => b
    | true, false => Ring.inverse b
    | _, _ => (1 : F₁ →L[𝕜] F₁)
  coordChange_self i b _ v := by cases i <;> rfl
  continuousOn_coordChange i j := by
    have hinv : ContinuousOn (Ring.inverse : (F₁ →L[𝕜] F₁) → (F₁ →L[𝕜] F₁))
        {b : F₁ →L[𝕜] F₁ | IsUnit b} := (analyticOnNhd_inverse (𝕜 := 𝕜)).continuousOn
    cases i <;> cases j
    · exact continuousOn_const
    · exact continuous_id.continuousOn
    · exact hinv.mono fun b hb ↦ hb.2
    · exact continuousOn_const
  coordChange_comp i j k b hb v := by
    have hmul : ∀ f g : F₁ →L[𝕜] F₁, ∀ w : F₁, g (f w) = (g * f) w := fun _ _ _ ↦ rfl
    cases i <;> cases j <;> cases k
    · rfl
    · rfl
    · rw [hmul, Ring.inverse_mul_cancel _ hb.1.1]
    · rfl
    · rfl
    · rw [hmul, Ring.mul_inverse_cancel _ hb.1.2]
    · rfl
    · rfl

/-- The two charts of `unitGluingCore` are `C^n`, `ω` included: the tautological transition is the
identity and its inverse is `Ring.inverse`, analytic on the units of a complete normed algebra. -/
instance unitGluingCore.isContMDiff {n : ℕ∞ω} :
    (unitGluingCore 𝕜 F₁).IsContMDiff 𝓘(𝕜, F₁ →L[𝕜] F₁) n where
  contMDiffOn_coordChange i j := by
    have hinv : ContDiffOn 𝕜 n (Ring.inverse : (F₁ →L[𝕜] F₁) → (F₁ →L[𝕜] F₁))
        {b : F₁ →L[𝕜] F₁ | IsUnit b} := fun b hb ↦
      (((analyticOnNhd_inverse (𝕜 := 𝕜) b hb).contDiffAt).of_le le_top).contDiffWithinAt
    rw [contMDiffOn_iff_contDiffOn]
    cases i <;> cases j
    · exact contDiffOn_const
    · exact contDiff_id.contDiffOn
    · exact hinv.mono fun b hb ↦ hb.2
    · exact contDiffOn_const
variable {𝕜 F₁}
variable {F₂ ι : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [Fintype ι]

instance memTrivializationAtlas_localTriv_unitGluingCore (i : Bool) :
    MemTrivializationAtlas ((unitGluingCore 𝕜 F₁).localTriv i) := ⟨⟨i, rfl⟩⟩

instance memTrivializationAtlas_trivial_trivialization :
    MemTrivializationAtlas (Trivial.trivialization (F₁ →L[𝕜] F₁) F₂) := ⟨rfl⟩

/-- Alternating precomposition by `b` is a coordinate change of the bundle of continuous
alternating maps built from `unitGluingCore` and a trivial value bundle. -/
lemma coordChangeL_continuousAlternatingMap_unitGluingCore (b : F₁ →L[𝕜] F₁) (hb : IsUnit b) :
    ((((unitGluingCore 𝕜 F₁).localTriv true).continuousAlternatingMap 𝕜 ι
          (Trivial.trivialization (F₁ →L[𝕜] F₁) F₂)).coordChangeL 𝕜
        (((unitGluingCore 𝕜 F₁).localTriv false).continuousAlternatingMap 𝕜 ι
          (Trivial.trivialization (F₁ →L[𝕜] F₁) F₂)) b :
          (F₁ [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂))
      = ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := ι) b := by
  have hT : b ∈ ((unitGluingCore 𝕜 F₁).localTriv true).baseSet := mem_univ _
  have hF : b ∈ ((unitGluingCore 𝕜 F₁).localTriv false).baseSet := hb
  have hbt : b ∈ (Trivial.trivialization (F₁ →L[𝕜] F₁) F₂).baseSet := mem_univ _
  have hmem : b ∈ (((unitGluingCore 𝕜 F₁).localTriv true).continuousAlternatingMap 𝕜 ι
        (Trivial.trivialization (F₁ →L[𝕜] F₁) F₂)).baseSet ∩
      (((unitGluingCore 𝕜 F₁).localTriv false).continuousAlternatingMap 𝕜 ι
        (Trivial.trivialization (F₁ →L[𝕜] F₁) F₂)).baseSet := ⟨⟨hT, hbt⟩, ⟨hF, hbt⟩⟩
  ext L v
  simp only [ContinuousLinearEquiv.coe_coe]
  rw [Trivialization.coordChangeL_apply (R := 𝕜) _ _ hmem,
    Trivialization.continuousAlternatingMap_apply,
    Trivialization.continuousAlternatingMap_symm_apply _ _ ⟨hT, hbt⟩]
  simp only [(unitGluingCore 𝕜 F₁).localTriv_continuousLinearMapAt hT,
    (unitGluingCore 𝕜 F₁).localTriv_symmL hF, Bundle.Trivial.continuousLinearMapAt_trivialization,
    Bundle.Trivial.symmL_trivialization, ContinuousLinearMap.id_compContinuousAlternatingMap,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
  rfl
/-- The hypothesis of `ContMDiffVectorBundle.continuousAlternatingMap_of_contDiff` is necessary:
if the bundle of continuous alternating maps built from `unitGluingCore` and a trivial value
bundle over a complete `F₁` is `C^n`, then alternating precomposition is `C^n` on all of
`F₁ →L[𝕜] F₁`. Below `ω` this holds unconditionally; at `ω` the hypothesis gives analyticity on
the units, and the polynomial lift carries it everywhere. -/
lemma contDiff_compContinuousLinearMapCLM_of_contMDiffVectorBundle {n : ℕ∞ω}
    [ContMDiffVectorBundle n (F₁ [⋀^ι]→L[𝕜] F₂)
      (fun b ↦ (unitGluingCore 𝕜 F₁).Fiber b [⋀^ι]→L[𝕜] Bundle.Trivial (F₁ →L[𝕜] F₁) F₂ b)
      𝓘(𝕜, F₁ →L[𝕜] F₁)] :
    ContDiff 𝕜 n fun g : F₁ →L[𝕜] F₁ ↦
      (ContinuousAlternatingMap.compContinuousLinearMapCLM g :
        (F₁ [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂)) := by
  rcases eq_or_ne n ω with rfl | hn
  · have hcc := contMDiffOn_coordChangeL (IB := 𝓘(𝕜, F₁ →L[𝕜] F₁)) (n := ω)
      (((unitGluingCore 𝕜 F₁).localTriv true).continuousAlternatingMap 𝕜 ι
        (Trivial.trivialization (F₁ →L[𝕜] F₁) F₂))
      (((unitGluingCore 𝕜 F₁).localTriv false).continuousAlternatingMap 𝕜 ι
        (Trivial.trivialization (F₁ →L[𝕜] F₁) F₂))
    rw [contMDiffOn_iff_contDiffOn] at hcc
    have hU : {b : F₁ →L[𝕜] F₁ | IsUnit b} ⊆
        (((unitGluingCore 𝕜 F₁).localTriv true).continuousAlternatingMap 𝕜 ι
            (Trivial.trivialization (F₁ →L[𝕜] F₁) F₂)).baseSet ∩
          (((unitGluingCore 𝕜 F₁).localTriv false).continuousAlternatingMap 𝕜 ι
            (Trivial.trivialization (F₁ →L[𝕜] F₁) F₂)).baseSet :=
      fun b hb ↦ ⟨⟨mem_univ _, mem_univ _⟩, ⟨hb, mem_univ _⟩⟩
    have hΦ : ContDiffOn 𝕜 ω (fun g : F₁ →L[𝕜] F₁ ↦
        (ContinuousAlternatingMap.compContinuousLinearMapCLM g :
          (F₁ [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂))) {b : F₁ →L[𝕜] F₁ | IsUnit b} :=
      (hcc.mono hU).congr fun b hb ↦
        (coordChangeL_continuousAlternatingMap_unitGluingCore (F₂ := F₂) (ι := ι) b hb).symm
    exact ContinuousAlternatingMap.contDiff_omega_compContinuousLinearMapCLM_iff.2
      (ContinuousAlternatingMap.exists_continuousMultilinearMap_compContinuousLinearMapCLM
        (hΦ.contDiffAt (Units.isOpen.mem_nhds isUnit_one)).analyticAt)
  · have hle : n ≤ ∞ := by
      match n with
      | ⊤ => exact absurd rfl hn
      | (m : ℕ∞) => exact_mod_cast le_top
    exact (ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (n := ⊤)).of_le hle

end Necessity
