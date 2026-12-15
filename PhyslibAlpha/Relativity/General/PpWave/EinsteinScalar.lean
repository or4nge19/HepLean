/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Relativity.General.PpWave

/-!
# Einstein–scalar waves

A massless scalar `f ∘ u` solves the wave equation whenever `u` is null and harmonic, including
at critical points of either function.

## i. Overview

Its stress is `(f' ∘ u)² du ⊗ du`. Thus the full system
on a pp-wave with `Λ = 0` is the transverse Poisson equation `Δₓ H = -2κ f'²`.

## ii. Key results

* `isEinsteinScalarSolution_rescaleMetric_iff` transfers the system under constant rescaling.
* `laplacian_comp_of_null` and `scalarFieldStress_comp_of_null` work in any signature.
* `PpWave.isEinsteinScalarSolution_iff` characterizes all profiles for a fixed scalar.
* `PpWave.isEinsteinScalarSolution_radial` gives the isotropic quadratic profile. In these
  coordinates the coefficient of `‖x‖²` must itself be `C²`.

## iii. Table of contents

- A. Einstein–scalar waves
- B. Isotropic plane waves

## iv. References

* `PhyslibAlpha.Relativity.General.PpWave`
-/

/-!
## A. Einstein–scalar waves
-/

open ContinuousLinearMap Bundle NormedSpace CovariantDerivative PseudoInnerProductSpace Module
open scoped Manifold ContDiff Topology InnerProductSpace Laplacian

noncomputable section

namespace PseudoRiemannian

public section

section Rescale

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {N : Type*} [TopologicalSpace N] {I : ModelWithCorners ℝ F N}
  {M : Type*} [TopologicalSpace M] [ChartedSpace N M]
  [∀ p : M, PseudoInnerProductSpace ℝ (TangentSpace I p)]
  (c : ℝ) [NeZero c]

/-- A constant rescaling of the metric multiplies just the potential in the stress tensor. -/
lemma scalarFieldStress_rescaleMetric (φ : M → ℝ) (V : ℝ → ℝ) :
    (letI := rescaleMetric I M c; scalarFieldStress I φ V) =
      scalarFieldStress I φ (fun t ↦ c * V t) := by
  funext p
  refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ?_
  have ht := (letI := rescaleMetric I M c; scalarFieldStress_apply (φ := φ) (V := V) a b)
  rw [ht, scalarFieldStress_apply]
  unfold gradient
  rw [sharpL_rescale c, pseudoInner_rescale c, pseudoInner_rescale c,
    real_pseudoInner_smul_left, pseudoInner_smul_right]
  have hc : c ≠ 0 := NeZero.ne c
  field_simp

variable [IsManifold I 2 M]
  [IsContMDiffPseudoRiemannianBundle I 1 F (TangentSpace I : M → Type _)]

/-- Constant rescaling divides the wave operator by the scale factor. -/
lemma laplacian_rescaleMetric {φ : M → ℝ} {p : M} (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ p) :
    (letI := rescaleMetric I M c; laplacian I φ p) = c⁻¹ * laplacian I φ p := by
  have hc :
      (letI := rescaleMetric I M c; pseudoLeviCivitaConnection I M).IsPseudoLeviCivitaConnection :=
    (isPseudoLeviCivitaConnection_rescaleMetric_iff _ c).mp
      (letI := rescaleMetric I M c; isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I)
  have hg : (letI := rescaleMetric I M c; gradient I φ) = c⁻¹ • gradient I φ :=
    funext fun _ ↦ sharpL_rescale c _
  have hd := hφ.mdifferentiableAt_gradient
  rw [laplacian, hg, divergence_const_smul _ _ hd, hc.divergence_gradient_eq_laplacian hd,
    smul_eq_mul]

variable [T2Space M] [ContMDiffVectorBundle 2 F (TangentSpace I : M → Type _) I]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]

/-- Changing the metric from `g` to `c g` scales both the cosmological constant and the
potential in the equations for `g`. The massless system at `Λ = 0` is therefore identical
in the two Lorentzian signature conventions. -/
lemma isEinsteinScalarSolution_rescaleMetric_iff (Λ κ : ℝ) (φ : M → ℝ) (V : ℝ → ℝ) :
    (letI := rescaleMetric I M c; IsEinsteinScalarSolution I M Λ κ φ V) ↔
      IsEinsteinScalarSolution I M (c * Λ) κ φ (fun t ↦ c * V t) := by
  rw [IsEinsteinScalarSolution, IsEinsteinScalarSolution, scalarFieldStress_rescaleMetric,
    satisfiesEinstein_rescaleMetric_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun p ↦ and_congr_right fun hp ↦ ?_
  rw [laplacian_rescaleMetric c hp]
  have hc : c ≠ 0 := NeZero.ne c
  constructor
  · intro h
    simpa only [mul_inv_cancel_left₀ hc] using h.const_mul c
  · intro h
    simpa only [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹

end Rescale

section Null

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {N : Type*} [TopologicalSpace N] {I : ModelWithCorners ℝ F N}
  {M : Type*} [TopologicalSpace M] [ChartedSpace N M]
  [∀ p : M, PseudoInnerProductSpace ℝ (TangentSpace I p)]
  {u : M → ℝ} {f : ℝ → ℝ} {p : M}

/-- Stress of a massless scalar depending on a single null coordinate, also where `du = 0`. -/
lemma scalarFieldStress_comp_of_null (hu : MDifferentiableAt I 𝓘(ℝ) u p)
    (hn : pseudoInner ℝ (gradient I u p) (gradient I u p) = 0)
    (hf : DifferentiableAt ℝ f (u p)) :
    scalarFieldStress I (f ∘ u) (fun _ ↦ 0) p =
      (deriv f (u p) ^ 2) • (mvfderiv I u p).smulRight (mvfderiv I u p) := by
  refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ?_
  rw [scalarFieldStress_apply, gradient_comp hf.hasDerivAt hu, real_pseudoInner_smul_left,
    pseudoInner_smul_right, hn, smul_apply, smul_apply, smulRight_apply, smul_apply]
  simp only [Function.comp_def, mvfderiv_comp_apply_eq_deriv_mul hf hu, smul_eq_mul]
  ring

variable [IsManifold I 2 M]
  [IsContMDiffPseudoRiemannianBundle I 1 F (TangentSpace I : M → Type _)]

/-- A function of a null coordinate has no second-derivative term in its wave equation. -/
lemma laplacian_comp_of_null (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hn : pseudoInner ℝ (gradient I u p) (gradient I u p) = 0) (hf : ContDiff ℝ 2 f) :
    laplacian I (f ∘ u) p = deriv f (u p) * laplacian I u p := by
  have he : gradient I (f ∘ u) = (deriv f ∘ u) • gradient I u :=
    funext fun y ↦ gradient_comp (hf.differentiable two_ne_zero _).hasDerivAt
      ((hu y).mdifferentiableAt two_ne_zero)
  have hd := hf.differentiable_deriv_two (u p)
  have hdu := (hu p).mdifferentiableAt two_ne_zero
  have hc := hd.mdifferentiableAt.comp p hdu
  rw [laplacian, he, divergence_smul _ (hu p).mdifferentiableAt_gradient hc,
    ← inner_gradient_left (deriv f ∘ u), gradient_comp hd.hasDerivAt hdu,
    real_pseudoInner_smul_left, hn, mul_zero, add_zero]
  rfl

end Null

namespace PpWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : ℝ × E → ℝ} {f : ℝ → ℝ} {κ : ℝ}

local notation "W" => ℝ × ℝ × E
local notation "𝓙" => 𝓘(ℝ, W)
local notation "K" => constField ((0, 1, 0) : W)

/-- At any point with nonzero `f'`, the differential on the wave is nonzero. -/
lemma mvfderiv_ne_zero (p : W) (hf : deriv f p.1 ≠ 0) :
    mvfderiv 𝓙 (f ∘ Prod.fst) p ≠ 0 := by
  have hd : DifferentiableAt ℝ f p.1 := by
    by_contra h
    exact hf (deriv_zero_of_not_differentiableAt h)
  have hu : MDifferentiableAt 𝓙 𝓘(ℝ) Prod.fst p :=
    differentiableAt_fst.mdifferentiableAt
  have he := mvfderiv_comp_apply_eq_deriv_mul hd hu (constField ((1, 0, 0) : W) p)
  intro h
  rw [mvfderiv_fst] at he
  simp only [Function.comp_def] at h
  rw [h] at he
  exact hf (by simpa [constField] using he.symm)

variable [FiniteDimensional ℝ E]

section Rays

variable [∀ p : ℝ × ℝ × E, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × E) p)]
  [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ × E) 1 (ℝ × ℝ × E)
    (TangentSpace 𝓘(ℝ, ℝ × ℝ × E) : ℝ × ℝ × E → Type _)]
  [ContMDiffCovariantDerivative
    (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ × E) (ℝ × ℝ × E)) 1]

/-- With parallel rays dual to `du` and Ricci proportional to its square, the coupled
system reduces to equality of two scalar functions. -/
lemma isEinsteinScalarSolution_iff_of_ricci
    (hg : ∀ p : W, gradient 𝓙 Prod.fst p = K p)
    (hp : ∀ p : W, pseudoLeviCivitaConnection 𝓙 W K p = 0)
    (ρ : W → ℝ) (hr : ∀ p : W, (pseudoLeviCivitaConnection 𝓙 W).ricci p =
      ρ p • (mvfderiv 𝓙 Prod.fst p).smulRight (mvfderiv 𝓙 Prod.fst p))
    (hf : ContDiff ℝ 2 f) (κ : ℝ) :
    IsEinsteinScalarSolution 𝓙 W 0 κ (f ∘ Prod.fst) (fun _ ↦ 0) ↔
      ∀ p : W, ρ p = κ * deriv f p.1 ^ 2 := by
  have hu : ContMDiff 𝓙 𝓘(ℝ) 2 Prod.fst := contMDiff_iff_contDiff.mpr contDiff_fst
  have hn (p : W) : pseudoInner ℝ (gradient 𝓙 Prod.fst p) (gradient 𝓙 Prod.fst p) = 0 := by
    rw [inner_gradient_left, hg, mvfderiv_fst]
    simp [constField]
  have hs (p : W) : (pseudoLeviCivitaConnection 𝓙 W).scalarCurvature p = 0 := by
    rw [scalarCurvature_eq_metricTrace, hr, metricTrace_smul, metricTrace_smulRight]
    exact (congrArg (ρ p * ·) ((inner_gradient_left _ _ _).symm.trans (hn p))).trans
      (mul_zero _)
  have hT (p : W) := scalarFieldStress_comp_of_null ((hu p).mdifferentiableAt two_ne_zero)
    (hn p) (hf.differentiable two_ne_zero (Prod.fst p))
  constructor
  · intro h p
    have huu := h.1.apply p (constField ((1, 0, 0) : W) p) (constField ((1, 0, 0) : W) p)
    rw [einsteinTensor_apply, hs, hr, hT] at huu
    simpa only [smul_apply, smulRight_apply, smul_eq_mul, mvfderiv_fst, constField,
      ContinuousLinearEquiv.apply_symm_apply, zero_div, zero_mul, sub_zero, add_zero,
      mul_one] using huu
  · intro h
    refine ⟨satisfiesEinstein_iff_apply.mpr fun p a b ↦ ?_, fun p ↦
      ⟨(hf.comp_contMDiff hu) p, ?_⟩⟩
    · rw [einsteinTensor_apply, hs, hr, hT, h]
      simp only [smul_apply, smul_eq_mul, zero_div, zero_mul, sub_zero,
        add_zero, mul_assoc]
    · rw [laplacian_comp_of_null hu (hn p) hf, laplacian_apply, funext hg, hp]
      simpa using hasDerivAt_const (f (Prod.fst p)) (0 : ℝ)

end Rays

/-- All profiles for a given massless scalar, with the library's coupling `G = κ T`. -/
lemma isEinsteinScalarSolution_iff (hH : ContDiff ℝ 2 H) (hf : ContDiff ℝ 2 f) (κ : ℝ) :
    letI := (metric hH).toPseudoInnerProductSpace
    IsEinsteinScalarSolution 𝓙 W 0 κ (f ∘ Prod.fst) (fun _ ↦ 0) ↔
      ∀ u x, Δ (fun y ↦ H (u, y)) x = -2 * κ * deriv f u ^ 2 := by
  let _ := (metric hH).toPseudoInnerProductSpace
  rw [isEinsteinScalarSolution_iff_of_ricci (gradient_fst hH)
    (parallel_constField (hH.of_le one_le_two)) _ (ricci hH) hf]
  constructor
  · intro h u x
    have he := h (u, 0, x)
    dsimp at he
    linarith
  · intro h p
    rw [h]
    ring

/-!
## B. Isotropic plane waves
-/

omit [FiniteDimensional ℝ E] in
/-- Regularity of a radial quadratic wave with a time-dependent coefficient. -/
lemma contDiff_radial {r : ℕ∞ω} {a : ℝ → ℝ} (ha : ContDiff ℝ r a) :
    ContDiff ℝ r (fun z : ℝ × E ↦ a z.1 * ‖z.2‖ ^ 2) :=
  (ha.comp contDiff_fst).mul ((contDiff_norm_sq ℝ).comp contDiff_snd)

omit [FiniteDimensional ℝ E] in
/-- On a nontrivial transverse space the regularity of the radial coefficient is necessary. -/
lemma contDiff_radial_iff [Nontrivial E] {r : ℕ∞ω} {a : ℝ → ℝ} :
    ContDiff ℝ r (fun z : ℝ × E ↦ a z.1 * ‖z.2‖ ^ 2) ↔ ContDiff ℝ r a := by
  refine ⟨fun h ↦ ?_, contDiff_radial⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have he : a = fun t ↦ a t * ‖x‖ ^ 2 / ‖x‖ ^ 2 :=
    funext fun _ ↦ (mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).symm
  rw [he]
  exact (h.comp (contDiff_id.prodMk (contDiff_const (c := x)))).div_const _

/-- The factor `2n` in the transverse Poisson equation for a radial quadratic. -/
lemma laplacian_radial (c : ℝ) (x : E) :
    Δ (fun y : E ↦ c * ‖y‖ ^ 2) x = 2 * (c * finrank ℝ E) := by
  have he : (fun y : E ↦ c * ‖y‖ ^ 2) =
      fun y ↦ (c • (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ)) y y := by
    funext y
    rw [smul_apply, smul_apply, smul_eq_mul,
      pseudoInnerSL_apply, pseudoInner_eq_inner, real_inner_self_eq_norm_sq]
  rw [he, laplacian_quadratic, metricTrace_smul_pseudoInnerSL]

/-- Radial waves solve the coupled system iff `n a = -κ f'²`, also for zero coupling or
zero transverse dimension. -/
lemma isEinsteinScalarSolution_radial_iff {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    (hf : ContDiff ℝ 2 f) (κ : ℝ) :
    letI := (metric (contDiff_radial (E := E) ha)).toPseudoInnerProductSpace
    IsEinsteinScalarSolution 𝓙 W 0 κ (f ∘ Prod.fst) (fun _ ↦ 0) ↔
      ∀ u, a u * finrank ℝ E = -κ * deriv f u ^ 2 := by
  let _ := (metric (contDiff_radial (E := E) ha)).toPseudoInnerProductSpace
  rw [isEinsteinScalarSolution_iff (contDiff_radial ha) hf]
  simp only [laplacian_radial]
  constructor
  · intro h u
    linarith [h u (0 : E)]
  · intro h u _
    linarith [h u]

/-- The massless Einstein–scalar plane wave. The coefficient includes the coupling, so
this also applies when `κ = 0` and only the field has limited regularity. -/
lemma isEinsteinScalarSolution_radial [Nontrivial E] (hf : ContDiff ℝ 2 f)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hc : ∀ u, a u = -κ / finrank ℝ E * deriv f u ^ 2) :
    letI := (metric (contDiff_radial (E := E) ha)).toPseudoInnerProductSpace
    IsEinsteinScalarSolution 𝓙 W 0 κ (f ∘ Prod.fst) (fun _ ↦ 0) := by
  let _ := (metric (contDiff_radial (E := E) ha)).toPseudoInnerProductSpace
  refine (isEinsteinScalarSolution_radial_iff ha hf κ).mpr fun u ↦ ?_
  have hn : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [hc, mul_right_comm, div_mul_cancel₀ _ hn]

/-- Every `C³` scalar profile gives a solution directly in the displayed Brinkmann coordinates. -/
lemma isEinsteinScalarSolution_of_contDiff_three [Nontrivial E]
    (hf : ContDiff ℝ 3 f) (κ : ℝ) :
    let a := fun u ↦ -κ / finrank ℝ E * deriv f u ^ 2
    let ha : ContDiff ℝ 2 a := contDiff_const.mul ((hf.deriv' (n := 2)).pow 2)
    letI := (metric (contDiff_radial (E := E) ha)).toPseudoInnerProductSpace
    IsEinsteinScalarSolution 𝓙 W 0 κ (f ∘ Prod.fst) (fun _ ↦ 0) := by
  exact isEinsteinScalarSolution_radial (hf.of_le (by norm_num))
    (contDiff_const.mul ((hf.deriv' (n := 2)).pow 2)) (fun _ ↦ rfl)

end PpWave

end

end PseudoRiemannian
