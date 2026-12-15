/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Induced.AlongCurve

/-!
# Geodesics of quadrics

For a quadric `ι : M → W`, `⟪ι, ι⟫ = c ≠ 0`, isometrically immersed, the Gauss formula holds along
curves: `dι (∇_t γ') = (ι ∘ γ)'' + (⟪(ι ∘ γ)', (ι ∘ γ)'⟫ / c) ι ∘ γ` for every Levi-Civita
connection of the induced metric.

## i. Overview

The tangential part of `(ι ∘ γ)''` is the acceleration
(`IsPseudoLeviCivitaConnection.inner_acceleration_eq_inner_deriv_deriv`), and its normal part is
`-(⟪(ι ∘ γ)', (ι ∘ γ)'⟫ / c) ι`, by differentiating `⟪(ι ∘ γ)', ι ∘ γ⟫ = 0`. So a curve is a
geodesic exactly when its ambient acceleration is normal,
`(ι ∘ γ)'' = -(⟪(ι ∘ γ)', (ι ∘ γ)'⟫ / c) ι ∘ γ` (O'Neill, Corollary 4.9 with Lemma 4.27). Nothing
depends on the signature of `W` or on the sign of `c`.

## ii. Key results

In `PseudoRiemannian.IsQuadricImmersion`:
* `inner_velocity`: the speed is the ambient speed, `⟪γ', γ'⟫ = ⟪(ι ∘ γ)', (ι ∘ γ)'⟫`.
* `inner_deriv_deriv_self`: the normal part of the ambient acceleration.
* `mvfderiv_acceleration`: **the Gauss formula along curves**.
* `acceleration_eq_zero_iff`: the geodesic equation of a quadric.

## iii. Table of contents

- A. Geodesics of quadrics

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 4 (Corollary 4.9, Lemma 4.27, Proposition 4.28).
-/

/-!
## A. Geodesics of quadrics
-/

public section

open Bundle NormedSpace Filter CovariantDerivative
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian.IsQuadricImmersion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯} {m : ℕ∞ω} {c : ℝ}

attribute [local instance] tangentPseudoInnerProductSpace

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] [PseudoInnerProductSpace ℝ W]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- The ambient velocity of a curve is the pushforward of its velocity. -/
lemma deriv_comp_eq_mvfderiv_velocity {γ : ℝ → M} {t : ℝ}
    (hι : MDifferentiableAt I 𝓘(ℝ, W) ι (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) :
    deriv (ι ∘ γ) t = mvfderiv I ι (γ t) (velocity I γ t).2 := by
  have h := mvfderiv_comp_apply t hι hγ ((fromTangentSpace (𝕜 := ℝ) t).symm 1)
  rw [mvfderiv_eq_fderiv] at h
  exact h

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- The speed of a curve is its ambient speed: `⟪γ', γ'⟫ = ⟪(ι ∘ γ)', (ι ∘ γ)'⟫`. -/
lemma inner_velocity (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) :
    pseudoInner ℝ (velocity I γ t).2 (velocity I γ t).2 =
      pseudoInner ℝ (deriv (ι ∘ γ) t) (deriv (ι ∘ γ) t) := by
  rw [deriv_comp_eq_mvfderiv_velocity ((hι.contMDiff (γ t)).mdifferentiableAt (by simp)) hγ]
  exact (hι.inner_mvfderiv (γ t) _ _).symm

omit [FiniteDimensional ℝ E] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- The normal part of the ambient acceleration of a curve in a quadric:
`⟪(ι ∘ γ)'', ι ∘ γ⟫ = -⟪(ι ∘ γ)', (ι ∘ γ)'⟫`, by differentiating `⟪(ι ∘ γ)', ι ∘ γ⟫ = 0`. -/
lemma inner_deriv_deriv_self (h : IsQuadricImmersion I m ι c) (hm : 2 ≤ m)
    {γ : ℝ → M} {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    pseudoInner ℝ (deriv (deriv (ι ∘ γ)) t) (ι (γ t)) =
      -pseudoInner ℝ (deriv (ι ∘ γ) t) (deriv (ι ∘ γ) t) := by
  have hι2 : ContMDiffAt I 𝓘(ℝ, W) 2 ι (γ t) := h.contMDiffAt (γ t) hm
  have hz : ContDiffAt ℝ 2 (ι ∘ γ) t := contMDiffAt_iff_contDiffAt.mp (hι2.comp t hγ)
  have hdd : DifferentiableAt ℝ (deriv (ι ∘ γ)) t :=
    ((hz.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hzero : (fun u ↦ pseudoInner ℝ (deriv (ι ∘ γ) u) ((ι ∘ γ) u)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
    have hιev : ∀ᶠ u in 𝓝 t, MDifferentiableAt I 𝓘(ℝ, W) ι (γ u) :=
      hγ.continuousAt.eventually
        (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hι2).mono
          fun y hy ↦ hy.mdifferentiableAt two_ne_zero)
    have hγev : ∀ᶠ u in 𝓝 t, MDifferentiableAt 𝓘(ℝ) I γ u :=
      ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hγ).mono
        fun u hu ↦ hu.mdifferentiableAt two_ne_zero
    filter_upwards [hιev, hγev] with u hu hγu
    rw [deriv_comp_eq_mvfderiv_velocity hu hγu, real_pseudoInner_comm,
      Function.comp_apply]
    exact h.inner_mvfderiv (γ u) _
  have hd := ((PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
    W)).hasFDerivAt.comp_hasDerivAt t
    hdd.hasDerivAt).clm_apply (hz.differentiableAt two_ne_zero).hasDerivAt
  have hd' := hd.congr_of_eventuallyEq (f₁ := fun _ ↦ (0 : ℝ)) (by
    filter_upwards [hzero] with u hu
    simp only [Function.comp_apply, PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ)] at hu ⊢
    exact hu.symm)
  have h0 := (hasDerivAt_const t (0 : ℝ)).unique hd'
  simp only [Function.comp_apply, PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ)] at h0
  linarith

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- **The Gauss formula along curves** for a quadric `⟪ι, ι⟫ = c` (O'Neill, Corollary 4.9 with
Lemma 4.27): `dι (∇_t γ') = (ι ∘ γ)'' + (⟪(ι ∘ γ)', (ι ∘ γ)'⟫ / c) ι ∘ γ`, for every Levi-Civita
connection of the induced metric. -/
lemma mvfderiv_acceleration (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I m ι c)
    (hm : 2 ≤ m) (hcov : cov.IsPseudoLeviCivitaConnection) (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    mvfderiv I ι (γ t) (cov.acceleration γ t) =
      deriv (deriv (ι ∘ γ)) t +
        (pseudoInner ℝ (deriv (ι ∘ γ) t) (deriv (ι ∘ γ) t) / c) • ι (γ t) := by
  have hg (y : M) (u v : TangentSpace I y) := (hι.inner_mvfderiv y u v).symm
  have hι2 : ContMDiffAt I 𝓘(ℝ, W) 2 ι (γ t) := h.contMDiffAt (γ t) hm
  have htan (w : TangentSpace I (γ t)) :=
    hcov.inner_acceleration_eq_inner_deriv_deriv hg γ hι2 hγ w
  have hnor := h.inner_deriv_deriv_self hm hγ
  refine sub_eq_zero.mp (PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun z ↦ ?_)
  obtain ⟨w, hw⟩ := h.exists_eq_smul_add_mvfderiv (γ t) z
  rw [hw]
  simp only [pseudoInner_sub_left, pseudoInner_add_left,
    pseudoInner_add_right, pseudoInner_smul_right,
    real_pseudoInner_smul_left]
  rw [real_pseudoInner_comm (ι (γ t)) (mvfderiv I ι (γ t) (cov.acceleration γ t)),
    h.inner_mvfderiv, ← hg, ← htan, hnor, h.inner_self, h.inner_mvfderiv]
  field_simp [h.ne_zero]
  ring

/-- The geodesic equation of a quadric (O'Neill, Corollary 4.9 with Lemma 4.27): a curve has
zero acceleration at `t` exactly when its ambient acceleration is normal,
`(ι ∘ γ)'' = -(⟪(ι ∘ γ)', (ι ∘ γ)'⟫ / c) ι ∘ γ`. -/
lemma acceleration_eq_zero_iff (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I m ι c)
    (hm : 2 ≤ m) (hcov : cov.IsPseudoLeviCivitaConnection) (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    cov.acceleration γ t = 0 ↔
      deriv (deriv (ι ∘ γ)) t =
        -(pseudoInner ℝ (deriv (ι ∘ γ) t) (deriv (ι ∘ γ) t) / c) • ι (γ t) := by
  rw [← (h.injective (γ t)).eq_iff, map_zero, h.mvfderiv_acceleration hι hm hcov γ hγ,
    neg_smul, eq_neg_iff_add_eq_zero]

end PseudoRiemannian.IsQuadricImmersion
