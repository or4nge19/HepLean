/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Metric
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Trivial

/-!
# Metric compatibility and the dual connection

For a metric connection on a vector bundle with a nondegenerate fibre metric of any signature,
raising and lowering an index commute with covariant differentiation, where covector fields carry
the dual connection: the connection induced on `Hom(V, ℝ)` with the trivial connection on `ℝ`.

## i. Overview

The proof pairs with an arbitrary vector and uses nondegeneracy.

## ii. Key results

* `CovariantDerivative.IsPseudoMetricCompatible.cov_sharpL`: `∇(η♯) = (∇η)♯`.
* `CovariantDerivative.IsPseudoMetricCompatible.homBundle_flat`: `∇(σ♭) = (∇σ)♭`.
* `CovariantDerivative.IsPseudoMetricCompatible.inner_cov_self_eq_zero`: a section of locally
  constant length is orthogonal to its covariant derivatives.

## iii. Table of contents

- A. Metric compatibility and the dual connection

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Metric`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hom`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Trivial`
-/

/-!
## A. Metric compatibility and the dual connection
-/

public section

open Bundle FiberBundle
open scoped Manifold ContDiff Topology

namespace CovariantDerivative.IsPseudoMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, PseudoInnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I] [IsContMDiffPseudoRiemannianBundle I 1 F V]
  {cov : CovariantDerivative I F V} (hcov : cov.IsPseudoMetricCompatible)

variable [∀ x, T2Space (V x)] [∀ x, FiniteDimensional ℝ (V x)]

include hcov

local notation "Tη% " η =>
  fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] ℝ) y (η y)

/-- The pairing of `∇_u (η♯)` with `v` is the dual covariant derivative `(∇_u η)(v)`. -/
lemma inner_cov_sharpL {η : (x : M) → V x →L[ℝ] ℝ} {x : M}
    (hη : MDiffAt (Tη% η) x) (u : TangentSpace I x) (v : V x) :
    pseudoInner ℝ (cov (fun y ↦ PseudoInnerProductSpace.sharpL (V y) (η y)) x u) v =
      cov.homBundle (trivial I M ℝ) η x u v := by
  have hsharp := hη.sharpL_bundle
  have hv := mdifferentiableAt_extend I F v
  have h := hcov.mvfderiv_inner_eq (fun _ ↦ u) hsharp hv
  rw [homBundle_apply_eq_extend cov (trivial I M ℝ) hη u, trivial_apply]
  simp only [PseudoInnerProductSpace.pseudoInner_sharpL_left, extend_apply_self] at h
  linarith

/-- Raising an index commutes with a metric connection: `∇_u (η♯) = (∇_u η)♯`. -/
lemma cov_sharpL_apply {η : (x : M) → V x →L[ℝ] ℝ} {x : M}
    (hη : MDiffAt (Tη% η) x) (u : TangentSpace I x) :
    cov (fun y ↦ PseudoInnerProductSpace.sharpL (V y) (η y)) x u =
      PseudoInnerProductSpace.sharpL (V x) (cov.homBundle (trivial I M ℝ) η x u) := by
  apply (PseudoInnerProductSpace.flatEquiv ℝ (V x)).injective
  ext v
  simp only [PseudoInnerProductSpace.flatEquiv_apply,
    PseudoInnerProductSpace.pseudoInner_sharpL_left]
  exact hcov.inner_cov_sharpL hη u v

/-- Raising an index commutes with a metric connection: `∇(η♯) = ♯ ∘ ∇η`. -/
lemma cov_sharpL {η : (x : M) → V x →L[ℝ] ℝ} {x : M}
    (hη : MDiffAt (Tη% η) x) :
    cov (fun y ↦ PseudoInnerProductSpace.sharpL (V y) (η y)) x =
      (PseudoInnerProductSpace.sharpL (V x)).comp
        (cov.homBundle (trivial I M ℝ) η x) := by
  ext u
  exact hcov.cov_sharpL_apply hη u

/-- Lowering an index commutes with a metric connection: `∇_z σ♭ = (∇_z σ)♭`. -/
lemma homBundle_flat {σ : (x : M) → V x} {x : M} (hσ : MDiffAt (T% σ) x)
    (z : TangentSpace I x) :
    cov.homBundle (trivial I M ℝ) (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 :=
      ℝ) (σ y)) x z =
      PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (cov σ x z) := by
  have h := hcov.cov_sharpL_apply hσ.pseudoInnerSL_bundle z
  have hfun : (fun y ↦ PseudoInnerProductSpace.sharpL (V y)
      (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (σ y))) = σ :=
    funext fun y ↦ PseudoInnerProductSpace.sharpL_pseudoInnerSL _
  rw [hfun] at h
  rw [h, PseudoInnerProductSpace.pseudoInnerSL_sharpL]

omit [∀ x, T2Space (V x)] [∀ x, FiniteDimensional ℝ (V x)] in
/-- For a metric connection, a section `σ` with `⟪σ, σ⟫` constant near `x` satisfies
`⟪∇_z σ, σ⟫ = 0` at `x`. -/
lemma inner_cov_self_eq_zero {σ : (x : M) → V x} {x : M} (hσ : MDiffAt (T% σ) x) {c : ℝ}
    (hσσ : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (σ y) (σ y) = c) (z : TangentSpace I x) :
    pseudoInner ℝ (cov σ x z) (σ x) = 0 := by
  have h := hcov.mvfderiv_inner_eq (fun _ ↦ z) hσ hσ
  have h0 : mvfderiv I (fun y ↦ pseudoInner ℝ (σ y) (σ y)) x z = 0 := by
    change mfderiv I 𝓘(ℝ) (fun y ↦ pseudoInner ℝ (σ y) (σ y)) x z = 0
    rw [Filter.EventuallyEq.mfderiv_eq hσσ, mfderiv_const]
    rfl
  rw [h0] at h
  beta_reduce at h
  rw [real_pseudoInner_comm _ (σ x)] at h
  linarith

end CovariantDerivative.IsPseudoMetricCompatible
