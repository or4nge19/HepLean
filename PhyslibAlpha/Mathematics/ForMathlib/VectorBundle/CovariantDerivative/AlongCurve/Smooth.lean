/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackSmooth

/-!
# Regularity of covariant differentiation along curves

If the pullback connection along `γ` is `C^n` on a parameter set, covariant differentiation
along `γ` sends `C^{n+1}` sections along `γ` to `C^n` sections there.

## i. Overview

Over `ℝ`, with a
finite-dimensional Hausdorff manifold `M`, a `C^n` connection (`n + 1 ≤ ∞`) and a `C^{n+1}` curve
suffice.
The sections are arbitrary sections of the pullback bundle, not necessarily restrictions of
sections of `V`.

## ii. Key results

* `CovariantDerivative.contMDiffOn_covDerivAlong`: regularity from that of the pullback
  connection.
* `CovariantDerivative.contMDiff_covDerivAlong`: regularity from that of the connection.

## iii. Table of contents

- A. Regularity of covariant differentiation along curves

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackSmooth`
-/

/-!
## A. Regularity of covariant differentiation along curves
-/

public section

open Bundle NormedSpace
open scoped Manifold ContDiff

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I]

namespace CovariantDerivative

/-- Covariant differentiation along a curve sends `C^{n+1}` sections to `C^n` sections on a
parameter set where the pullback connection is `C^n`. -/
lemma contMDiffOn_covDerivAlong (cov : CovariantDerivative I F V)
    (γ : C^1⟮𝓘(𝕜), 𝕜; I, M⟯) {n : ℕ∞ω} {s : Set 𝕜}
    [hreg : ContMDiffCovariantDerivativeOn F n (cov.pullback γ) s]
    {σ : Π t, ((γ : 𝕜 → M) *ᵖ V) t}
    (hσ : ContMDiffOn 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜, F)) (n + 1)
      (fun t ↦ TotalSpace.mk' F t (σ t)) s) :
    ContMDiffOn 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜, F)) n
      (fun t ↦ TotalSpace.mk' F t (cov.covDerivAlong γ σ t)) s := by
  have hunit : ContMDiff 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜)) n
      (fun t ↦ (⟨t, (fromTangentSpace (𝕜 := 𝕜) t).symm 1⟩ : TangentBundle 𝓘(𝕜) 𝕜)) := by
    intro t
    rw [contMDiffAt_section_iff]
    simp only [trivializationAt_model_space_apply]
    change ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) n (fun _ : 𝕜 ↦ (1 : 𝕜)) t
    exact contMDiffAt_const
  simp only [covDerivAlong_eq_pullback]
  exact (hreg.contMDiff hσ).clm_bundle_apply hunit.contMDiffOn

end CovariantDerivative

end General

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I] [IsManifold I 1 M]
  {n : ℕ∞ω} [ContMDiffVectorBundle (n + 1) F V I] [IsManifold I (n + 1) M]

namespace CovariantDerivative

/-- For a `C^n` connection, `n + 1 ≤ ∞`, and a `C^{n+1}` curve, covariant differentiation along
the curve sends `C^{n+1}` sections along it to `C^n` sections. -/
lemma contMDiff_covDerivAlong (cov : CovariantDerivative I F V)
    [hreg : ContMDiffCovariantDerivative cov n] (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯)
    (hγ : ContMDiff 𝓘(ℝ) I (n + 1) γ) (hn : n + 1 ≤ ∞)
    {σ : Π t, ((γ : ℝ → M) *ᵖ V) t}
    (hσ : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, F)) (n + 1)
      (fun t ↦ TotalSpace.mk' F t (σ t))) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, F)) n
      (fun t ↦ TotalSpace.mk' F t (cov.covDerivAlong γ σ t)) := by
  have h := cov.contMDiffCovariantDerivative_pullback γ hγ hn
  have : ContMDiffCovariantDerivativeOn F n (cov.pullback γ) Set.univ := h.contMDiff
  exact contMDiffOn_univ.mp (cov.contMDiffOn_covDerivAlong γ hσ.contMDiffOn)

end CovariantDerivative

end Real
