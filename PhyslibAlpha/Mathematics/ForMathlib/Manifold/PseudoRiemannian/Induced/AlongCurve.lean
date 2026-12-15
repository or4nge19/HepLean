/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Induced
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Acceleration
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Pullback

/-!
# Induced metrics along curves

For a metric induced by a map `ι : M → W` into a pseudo-inner product space,
`⟪u, v⟫ = ⟪dι u, dι v⟫`, the Levi-Civita derivative along a curve is the tangential part of the
ambient derivative: for a section `σ` along a curve `γ`, `⟪∇_t σ, w⟫ = ⟪(dι σ)'(t), dι w⟫`, where
`dι σ : ℝ → W` is the pushforward. In particular `⟪∇_t γ', w⟫ = ⟪(ι ∘ γ)''(t), dι w⟫`. This is
the along-curve form of
`CovariantDerivative.IsPseudoLeviCivitaConnection.inner_apply_eq_inner_mvfderiv`, valid in every
signature and codimension, and the tangential part of O'Neill's Proposition 4.8 and Corollary 4.9
for a flat ambient space.

## i. Overview

The difference of the two sides is tensorial in `σ`: both obey the Leibniz rule with the same
correction term, `⟪σ t, w⟫ = ⟪dι σ t, dι w⟫`. On a section `Y ∘ γ` pulled back from a vector field
it vanishes by the chain rule and the vector-field statement, and pulled-back sections attain every
value (`TensorialAt.pointwise`).

## ii. Key results

* `ContMDiffAt.differentiableAt_mvfderiv_section_along`: the pushforward of a differentiable section
  along a curve is differentiable.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.inner_covDerivAlong_eq_inner_deriv`: the
  derivative along a curve of an induced metric is the tangential part of the ambient derivative.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.inner_acceleration_eq_inner_deriv_deriv`:
  `⟪∇_t γ', w⟫ = ⟪(ι ∘ γ)'', dι w⟫`.

## iii. Table of contents

- A. Induced metrics along curves

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Proposition 4.8 and Corollary 4.9.
-/

/-!
## A. Induced metrics along curves
-/

public section

open Bundle NormedSpace FiberBundle Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ E] in
/-- The pushforward of a differentiable section along a curve is differentiable: for `ι` of
class `C²` at `γ t` and a section `σ` along `γ` differentiable at `t`, the map
`u ↦ dι (σ u) : ℝ → W` is differentiable at `t`. -/
lemma ContMDiffAt.differentiableAt_mvfderiv_section_along {ι : M → W}
    {γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯} {t : ℝ} (hι : ContMDiffAt I 𝓘(ℝ, W) 2 ι (γ t))
    {σ : Π u : ℝ, ((γ : ℝ → M) *ᵖ (TangentSpace I : M → Type _)) u}
    (hσ : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, E))
      (fun u ↦ (⟨u, σ u⟩ : TotalSpace E ((γ : ℝ → M) *ᵖ (TangentSpace I : M → Type _)))) t) :
    DifferentiableAt ℝ (fun u ↦ _root_.mvfderiv I ι (γ u) (σ u)) t := by
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ t := (γ.contMDiff t).mdifferentiableAt one_ne_zero
  have hg : MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun u ↦ (⟨γ u, σ u⟩ : TangentBundle I M)) t :=
    (mdifferentiableAt_section_pullback_iff hγ).mp hσ
  exact mdifferentiableAt_iff_differentiableAt.mp
    (ContMDiffAt.mdifferentiableAt_mvfderiv_comp (g := fun u ↦ (⟨γ u, σ u⟩ : TangentBundle I M))
      hι hg)

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [PseudoInnerProductSpace ℝ W] {ι : M → W}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The derivative along a curve of an induced metric is the tangential part of the ambient
derivative: if `⟪u, v⟫ = ⟪dι u, dι v⟫`, then for every Levi-Civita connection, every curve `γ`
and every section `σ` along `γ` differentiable at `t`, `⟪∇_t σ, w⟫ = ⟪(dι σ)'(t), dι w⟫`. Only `ι`
of class `C²` at `γ t` is needed. -/
lemma inner_covDerivAlong_eq_inner_deriv (hcov : cov.IsPseudoLeviCivitaConnection)
    (hg : ∀ y (u v : TangentSpace I y),
      pseudoInner ℝ u v = pseudoInner ℝ (mvfderiv I ι y u) (mvfderiv I ι y v))
    (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) {t : ℝ} (hι : ContMDiffAt I 𝓘(ℝ, W) 2 ι (γ t))
    {σ : Π u : ℝ, ((γ : ℝ → M) *ᵖ (TangentSpace I : M → Type _)) u}
    (hσ : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, E))
      (fun u ↦ (⟨u, σ u⟩ : TotalSpace E ((γ : ℝ → M) *ᵖ (TangentSpace I : M → Type _)))) t)
    (w : TangentSpace I (γ t)) :
    pseudoInner ℝ (cov.covDerivAlong γ σ t) w =
      pseudoInner ℝ (deriv (fun u ↦ mvfderiv I ι (γ u) (σ u)) t) (mvfderiv I ι (γ t) w) := by
  have : ContMDiffVectorBundle 1 E ((γ : ℝ → M) *ᵖ (TangentSpace I : M → Type _)) 𝓘(ℝ) :=
    ContMDiffVectorBundle.pullback_of_contMDiff γ.contMDiff
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ t := (γ.contMDiff t).mdifferentiableAt one_ne_zero
  let Φ : (Π u : ℝ, ((γ : ℝ → M) *ᵖ (TangentSpace I : M → Type _)) u) → ℝ := fun τ ↦
    pseudoInner ℝ (cov.covDerivAlong γ τ t) w -
      pseudoInner ℝ (deriv (fun u ↦ mvfderiv I ι (γ u) (τ u)) t) (mvfderiv I ι (γ t) w)
  have hai (x y : ((γ : ℝ → M) *ᵖ (TangentSpace I : M → Type _)) t) :
      pseudoInner ℝ (x + y) w = pseudoInner ℝ x w + pseudoInner ℝ y w :=
    pseudoInner_add_left x y w
  have hsi (a : ℝ) (x : ((γ : ℝ → M) *ᵖ (TangentSpace I : M → Type _)) t) :
      pseudoInner ℝ (a • x) w = a * pseudoInner ℝ x w :=
    real_pseudoInner_smul_left a x w
  have hΦ : TensorialAt 𝓘(ℝ) E Φ t := by
    refine ⟨fun {f τ} hf hτ ↦ ?_, fun {τ τ'} hτ hτ' ↦ ?_⟩
    · have hf' : DifferentiableAt ℝ f t := mdifferentiableAt_iff_differentiableAt.mp hf
      have hS := hι.differentiableAt_mvfderiv_section_along hτ
      have hfS : (fun u ↦ mvfderiv I ι (γ u) ((f • τ) u)) =
          fun u ↦ f u • mvfderiv I ι (γ u) (τ u) :=
        funext fun u ↦ map_smul (mvfderiv I ι (γ u)) (f u) (τ u)
      have hgτ : pseudoInner ℝ (E := ((γ : ℝ → M) *ᵖ (TangentSpace I : M → Type _)) t) (τ t) w =
          pseudoInner ℝ (mvfderiv I ι (γ t) (τ t)) (mvfderiv I ι (γ t) w) :=
        hg (γ t) (τ t) w
      simp only [Φ]
      rw [cov.covDerivAlong_smul γ ((mdifferentiableAt_section_pullback_iff hγ).mp hτ) hf', hfS,
        deriv_fun_smul hf' hS, hai, hsi, hsi, hgτ, pseudoInner_add_left,
        real_pseudoInner_smul_left, real_pseudoInner_smul_left, smul_eq_mul]
      ring
    · have hS := hι.differentiableAt_mvfderiv_section_along hτ
      have hS' := hι.differentiableAt_mvfderiv_section_along hτ'
      have hadd : (fun u ↦ mvfderiv I ι (γ u) ((τ + τ') u)) =
          fun u ↦ mvfderiv I ι (γ u) (τ u) + mvfderiv I ι (γ u) (τ' u) :=
        funext fun u ↦ map_add (mvfderiv I ι (γ u)) (τ u) (τ' u)
      simp only [Φ]
      rw [cov.covDerivAlong_add γ ((mdifferentiableAt_section_pullback_iff hγ).mp hτ)
        ((mdifferentiableAt_section_pullback_iff hγ).mp hτ'), hadd, deriv_fun_add hS hS', hai,
        pseudoInner_add_left]
      ring
  -- the comparison vanishes on the pullback of a vector field through `σ t`
  set Y : Π x : M, TangentSpace I x := extend E (show TangentSpace I (γ t) from σ t)
  have hY : MDifferentiableAt I I.tangent (T% Y) (γ t) := mdifferentiableAt_extend I E _
  have hYγ : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, E))
      (fun u ↦ (⟨u, Y (γ u)⟩ :
        TotalSpace E ((γ : ℝ → M) *ᵖ (TangentSpace I : M → Type _)))) t :=
    hY.pullback_section hγ
  have hG : MDifferentiableAt I 𝓘(ℝ, W) (fun y ↦ mvfderiv I ι y (Y y)) (γ t) :=
    hι.mdifferentiableAt_mvfderiv hY
  have hΦY : Φ (fun u ↦ Y (γ u)) = 0 := by
    simp only [Φ]
    rw [cov.covDerivAlong_apply_section γ hY hγ]
    have hd : deriv (fun u ↦ mvfderiv I ι (γ u) (Y (γ u))) t =
        mvfderiv I (fun y ↦ mvfderiv I ι y (Y y)) (γ t)
          (mfderiv 𝓘(ℝ) I γ t ((fromTangentSpace (𝕜 := ℝ) t).symm 1)) := by
      rw [← mvfderiv_comp_apply t hG hγ]
      rw [mvfderiv_eq_fderiv]
      rfl
    rw [hd, sub_eq_zero]
    exact hcov.inner_apply_eq_inner_mvfderiv hg hι hY _ w
  have hval : (fun u ↦ Y (γ u)) t = σ t := extend_apply_self E _
  have key := hΦ.pointwise hσ hYγ hval.symm
  rw [hΦY, sub_eq_zero] at key
  exact key

/-- The acceleration of a curve for an induced metric is the tangential part of the ambient
acceleration: `⟪∇_t γ', w⟫ = ⟪(ι ∘ γ)''(t), dι w⟫`, for every Levi-Civita connection and every
curve of class `C²` at `t`, with `ι` of class `C²` at `γ t`. -/
lemma inner_acceleration_eq_inner_deriv_deriv (hcov : cov.IsPseudoLeviCivitaConnection)
    (hg : ∀ y (u v : TangentSpace I y),
      pseudoInner ℝ u v = pseudoInner ℝ (mvfderiv I ι y u) (mvfderiv I ι y v))
    (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) {t : ℝ} (hι : ContMDiffAt I 𝓘(ℝ, W) 2 ι (γ t))
    (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) (w : TangentSpace I (γ t)) :
    pseudoInner ℝ (cov.acceleration γ t) w =
      pseudoInner ℝ (deriv (deriv (ι ∘ γ)) t) (mvfderiv I ι (γ t) w) := by
  have hv := (hγ.velocity_pullback (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
  have h := hcov.inner_covDerivAlong_eq_inner_deriv hg γ hι hv w
  have hev : (fun u ↦ mvfderiv I ι (γ u) (velocity I γ u).2) =ᶠ[𝓝 t] deriv (ι ∘ γ) := by
    have hιev : ∀ᶠ u in 𝓝 t, MDifferentiableAt I 𝓘(ℝ, W) ι (γ u) :=
      γ.contMDiff.continuous.continuousAt.eventually
        (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hι).mono
          fun y hy ↦ hy.mdifferentiableAt two_ne_zero)
    filter_upwards [hιev] with u hu
    have hγu : MDifferentiableAt 𝓘(ℝ) I γ u := (γ.contMDiff u).mdifferentiableAt one_ne_zero
    have h1 := mvfderiv_comp_apply u hu hγu ((fromTangentSpace (𝕜 := ℝ) u).symm 1)
    rw [mvfderiv_eq_fderiv] at h1
    exact h1.symm
  rw [hev.deriv_eq] at h
  rw [acceleration_eq_covDerivAlong]
  exact h

end CovariantDerivative.IsPseudoLeviCivitaConnection
