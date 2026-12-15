/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Bochner
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.DivergenceIntegrals

/-!
# Integrated Bochner identity

The difference between the Hessian and Laplacian squares, corrected by Ricci, is a divergence.

## i. Overview

Compact support of the flux suffices for integrability and vanishing of the integral with
respect to the metric volume density. The argument works without orientation in every signature.

## ii. Key results

* `bochner_divergence`
* `densityIntegrable_bochner`
* `densityIntegral_bochner_of_flux`
* `densityIntegral_bochner`

## iii. Table of contents

- A. Integrated Bochner identity

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Bochner`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.DivergenceIntegrals`
-/

/-!
## A. Integrated Bochner identity
-/

open Bundle Module CovariantDerivative PseudoInnerProductSpace
open scoped Manifold ContDiff

public section

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {f : M → ℝ}

local notation "D" => pseudoLeviCivitaConnection I M

/-- The Hessian square plus Ricci minus the squared Laplacian is a divergence. -/
lemma bochner_divergence {x : M} (hf : CMDiffAt 3 f x) :
    metricNormSq ((D).hessian (trivial I M ℝ) f x) +
      (D).ricci x (gradient I f x) (gradient I f x) - laplacian I f x ^ 2 =
        (D).divergence ((2 : ℝ)⁻¹ • gradient I
          (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)) -
            laplacian I f • gradient I f) x := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num
    infer_instance
  have hg := hf.gradient (n := 2)
  have hd := (hg.inner_tangentSpace hg).mdifferentiableAt_gradient
  have hd' : MDiffAt (T% ((2 : ℝ)⁻¹ • gradient I
      (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)))) x :=
    mdifferentiableAt_const.smul_section hd
  have hdf := hg.mdifferentiableAt two_ne_zero
  have hreg : (1 + 1 : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)
  have hdl : MDiffAt (laplacian I f) x :=
    ((D).contMDiffAt_divergence (n := 1) hg hreg).mdifferentiableAt one_ne_zero
  have hdiv (a : M → ℝ) : (D).divergence (gradient I a) = laplacian I a := rfl
  rw [(D).divergence_sub hd' (hdl.smul_section hdf), (D).divergence_const_smul _ hd,
    smul_eq_mul, (D).divergence_smul hdf hdl, ← inner_gradient_right, hdiv, hdiv, bochner hf]
  ring

variable (I) in
/-- The flux in the integrated Bochner identity. -/
@[expose] noncomputable def bochnerFlux (f : M → ℝ) : Π x : M, TangentSpace I x :=
  (2 : ℝ)⁻¹ • gradient I (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)) -
    laplacian I f • gradient I f

omit [T2Space M] in
/-- Pointwise evaluation of the flux. -/
lemma bochnerFlux_apply (x : M) :
    bochnerFlux I f x =
      (2 : ℝ)⁻¹ • gradient I (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)) x -
        laplacian I f x • gradient I f x := rfl

omit [T2Space M] in
/-- Vanishing of the gradient off a closed set implies vanishing of the flux there. -/
lemma bochnerFlux_eq_zero_of_isClosed {K : Set M} (hK : IsClosed K)
    (hg : ∀ x ∉ K, gradient I f x = 0) {x : M} (hx : x ∉ K) : bochnerFlux I f x = 0 := by
  have hq : ∀ y ∉ K, pseudoInner ℝ (gradient I f y) (gradient I f y) = 0 :=
    fun y hy ↦ by rw [hg y hy, pseudoInner_zero_left]
  rw [bochnerFlux_apply, gradient_eq_zero_of_isClosed hK hq hx, hg x hx, smul_zero, smul_zero,
    sub_zero]

omit [T2Space M] in
/-- Three derivatives of the scalar give a continuously differentiable flux. -/
lemma contMDiff_bochnerFlux (hf : ContMDiff I 𝓘(ℝ) 3 f) :
    CMDiff 1 (T% (bochnerFlux I f)) := by
  have hq : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)) :=
    fun x ↦ ((hf x).gradient (n := 2)).inner_tangentSpace ((hf x).gradient (n := 2))
  have : IsContMDiffPseudoRiemannianBundle I (1 + 1) E (TangentSpace I : M → Type _) := by
    norm_num
    infer_instance
  have hl : ContMDiff I 𝓘(ℝ) 1 (laplacian I f) := (D).contMDiff_divergence_gradient hf
  exact fun x ↦ ((hq x).gradient (n := 1)).const_smul_section.sub_section
    ((hl x).smul_section (((hf x).of_le (by norm_num)).gradient (n := 1)))

variable (I) in
/-- The signed Bochner density, evaluated on `n` tangent vectors. -/
@[expose] noncomputable def bochnerDensity (n : ℕ) (f : M → ℝ) (x : M) :
    Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n) :=
  (metricNormSq ((D).hessian (trivial I M ℝ) f x) +
    (D).ricci x (gradient I f x) (gradient I f x) - laplacian I f x ^ 2) •
      Manifold.volumeDensity I (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x

/-- The density is the divergence of its flux times metric volume. -/
lemma bochnerDensity_eq_divergence (n : ℕ) {x : M} (hf : CMDiffAt 3 f x) :
    bochnerDensity I n f x = (D).divergence (bochnerFlux I f) x •
      Manifold.volumeDensity I (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x := by
  rw [bochnerDensity, bochner_divergence hf]
  rfl

/-- The density vanishes off every closed set outside which the flux vanishes. -/
lemma bochnerDensity_eq_zero_of_isClosed (n : ℕ) {K : Set M} (hK : IsClosed K)
    (hg : ∀ x ∉ K, bochnerFlux I f x = 0) {x : M} (hx : x ∉ K) (hf : CMDiffAt 3 f x) :
    bochnerDensity I n f x = 0 := by
  rw [bochnerDensity_eq_divergence n hf, (D).divergence_eq_zero_of_isClosed hK hg hx]
  ext b
  simp

variable [MeasurableSpace E] [BorelSpace E] {k : ℕ} [Fact (finrank ℝ E = k + 1)] {K : Set M}

/-- Integrability of the Bochner density also holds on manifolds with boundary. -/
lemma densityIntegrable_bochner (hK : IsCompact K) (hf : ContMDiff I 𝓘(ℝ) 3 f)
    (hg : ∀ x ∉ K, bochnerFlux I f x = 0) :
    Manifold.DensityIntegrable I (bochnerDensity I (k + 1) f) := by
  unfold bochnerDensity
  simp_rw [fun x ↦ bochner_divergence (hf x)]
  exact (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I
    ).densityIntegrable_divergence_mul_volumeDensity hK hg fun x _ ↦ contMDiff_bochnerFlux hf x

variable [BoundarylessManifold I M]

/-- The integrated identity needs support control only for the flux. -/
lemma densityIntegral_bochner_of_flux (hK : IsCompact K) (hf : ContMDiff I 𝓘(ℝ) 3 f)
    (hg : ∀ x ∉ K, bochnerFlux I f x = 0) :
    Manifold.densityIntegral I (bochnerDensity I (k + 1) f) = 0 := by
  unfold bochnerDensity
  simp_rw [fun x ↦ bochner_divergence (hf x)]
  exact (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I
    ).densityIntegral_divergence_mul_volumeDensity_eq_zero hK hg
      fun x _ ↦ contMDiff_bochnerFlux hf x

/-- Integrated Bochner for a function whose gradient vanishes off a compact set. -/
lemma densityIntegral_bochner (hK : IsCompact K)
    (hf : ContMDiff I 𝓘(ℝ) 3 f) (hg : ∀ x ∉ K, gradient I f x = 0) :
    let ρ := fun x ↦ (metricNormSq ((D).hessian (trivial I M ℝ) f x) +
      (D).ricci x (gradient I f x) (gradient I f x) - laplacian I f x ^ 2) •
        Manifold.volumeDensity (n := k + 1) I
          (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x
    Manifold.DensityIntegrable I ρ ∧ Manifold.densityIntegral I ρ = 0 :=
  have hX : ∀ x ∉ K, bochnerFlux I f x = 0 :=
    fun _ hx ↦ bochnerFlux_eq_zero_of_isClosed hK.isClosed hg hx
  ⟨densityIntegrable_bochner hK hf hX, densityIntegral_bochner_of_flux hK hf hX⟩

end PseudoRiemannian
