/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Relativity.General.JT.Dilaton
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LocalIsometry
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-!
# The dilaton equation in null coordinates

In the null coordinates, `ds² = -4 du dv / (1 - u v)²`, the only Christoffel symbols
are `Γ^u_{uu} = 2v / (1 - u v)` and `Γ^v_{vv} = 2u / (1 - u v)` (`christoffel_nullForm`).

## i. Overview

The null
chart is a local isometry onto the null patch of `dS₂` (`isIsometricImmersion_nullChart`), so
`IsIsometricImmersion.hessian_coord_opens` reads the Hessian of a function on `dS₂` in the chart:
`Hess φ (∂_a, ∂_b) = ∂_a ∂_b Φ - ∂_{Γ(a, b)} Φ` for `Φ = φ ∘ X`. The frame `∂_u, ∂_v` is null with
`⟪∂_u, ∂_v⟫ = -2 / (1 - u v)²`, so the metric trace of a symmetric source is `2 T_uv / g_uv`
(`PseudoInnerProductSpace.metricTrace_eq_of_isotropic_pair`), and the dilaton equation is
equivalent to its three components (`isSolutionOn_nullPatch_iff`):
`-∂²_u Φ + 2v/(1 - u v) ∂_u Φ = κ T_uu`, `-∂²_v Φ + 2u/(1 - u v) ∂_v Φ = κ T_vv` and
`∂_u ∂_v Φ - 2/(1 - u v)² Φ = κ T_uv`.

* `PseudoRiemannian.JT.nullFrame p a`: the coordinate vector `dX (a)` at `X p`.

## ii. Key results

* `christoffel_nullForm`: the Christoffel symbols of the null metric.
* `inner_nullFrame`: the frame pairs by the null form.
* `hessian_nullFrame`: the Hessian in the null frame.
* `dilatonOperator_nullChart_eq_iff`: the equation at a point in components.
* `isSolutionOn_nullPatch_iff`: the dilaton equation on the null patch is its three components.
* `pulseStress_nullFrame`, `pulseDilaton_components`, `pulseDilaton_eq_associated_η_dS2Null`:
  the null pulse has `T_vv = ρ`, `T_uu = T_uv = 0`, and the pulse dilaton solves the components.

## iii. Table of contents

- A. The dilaton equation in null coordinates
- B. The null pulse in components

## iv. References

* `PhyslibAlpha.Relativity.General.JT.Dilaton`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LocalIsometry`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth`
-/

/-!
## A. The dilaton equation in null coordinates
-/

open QuadraticMap PseudoRiemannian CovariantDerivative PseudoInnerProductSpace Set Filter
  TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian.JT

public section

/-- The Christoffel symbols of `-4 du dv / (1 - u v)²`: `Γ(a, b) = (2v/(1 - u v) a₁ b₁,
2u/(1 - u v) a₂ b₂)`, i.e. `Γ^u_{uu} = 2v/(1 - u v)`, `Γ^v_{vv} = 2u/(1 - u v)`, and all others
vanish. -/
lemma christoffel_nullForm {p : ℝ × ℝ} (hp : p ∈ nullDomain) (a b : ℝ × ℝ) :
    christoffel nullForm p a b =
      (2 * p.2 / (1 - p.1 * p.2) * (a.1 * b.1), 2 * p.1 / (1 - p.1 * p.2) * (a.2 * b.2)) := by
  have hD := one_sub_ne_zero_of_mem_nullDomain hp
  have hd : DifferentiableAt ℝ nullForm p :=
    (contDiffOn_nullForm.differentiableOn (by simp)).differentiableAt
      (nullDomain.isOpen.mem_nhds hp)
  have hDer (h a b : ℝ × ℝ) : fderiv ℝ nullForm p h a b =
      -(4 * (a.1 * b.2 + a.2 * b.1) * (h.1 * p.2 + p.1 * h.2)) / (1 - p.1 * p.2) ^ 3 := by
    have he : (fun y ↦ nullForm y a b) =
        fun y : ℝ × ℝ ↦ -2 * (a.1 * b.2 + a.2 * b.1) / (1 - y.1 * y.2) ^ 2 :=
      funext fun y ↦ nullForm_apply y a b
    have hq : HasFDerivAt (fun y : ℝ × ℝ ↦ 1 - y.1 * y.2)
        (-(p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      (hasFDerivAt_fst.mul hasFDerivAt_snd).const_sub 1
    have hs := ((hasDerivAt_const (1 - p.1 * p.2) (-2 * (a.1 * b.2 + a.2 * b.1))).div
      ((hasDerivAt_id (1 - p.1 * p.2)).pow 2) (by simpa using pow_ne_zero 2 hD)).comp_hasFDerivAt
        p hq
    rw [fderiv_apply₂ hd, he,
      HasFDerivAt.fderiv (f := fun y : ℝ × ℝ ↦ -2 * (a.1 * b.2 + a.2 * b.1) / (1 - y.1 * y.2) ^ 2)
        hs]
    simp only [Pi.pow_apply, id_eq, zero_mul, neg_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      mul_one, sub_neg_eq_add, zero_add, neg_add_rev, smul_add, smul_neg, add_apply, neg_apply,
      smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, ContinuousLinearMap.coe_snd']
    field_simp
    ring
  have hinv : (nullForm p).IsInvertible :=
    isInvertible_of_nondegenerate fun v hv ↦ eq_zero_of_nullForm hp hv
  refine hinv.injective (ContinuousLinearMap.ext fun w ↦ ?_)
  rw [apply_christoffel hinv, hDer, hDer, hDer, nullForm_apply]
  simp only
  field_simp
  ring

end

@[expose] public section

/-- The _coordinate frame_ of the null chart: `nullFrame p a = dX (a)` at `X p`, so that
`nullFrame p (1, 0) = ∂_u` and `nullFrame p (0, 1) = ∂_v`. -/
noncomputable def nullFrame (p : nullDomain) (a : ℝ × ℝ) : TangentSpace (𝓡 2) (nullChart p) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) nullChart p ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p).symm a)

end

public section

/-- The null frame pairs by the null form: `⟪∂_a, ∂_b⟫ = -2 (a₁ b₂ + a₂ b₁) / (1 - u v)²`. -/
lemma inner_nullFrame (p : nullDomain) (a b : ℝ × ℝ) :
    pseudoInner ℝ (nullFrame p a) (nullFrame p b) = nullForm p a b := by
  rw [nullFrame, nullFrame, isIsometricImmersion_nullChart.inner_mfderiv, inner_nullDomain,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

lemma nullFrame_add (p : nullDomain) (a b : ℝ × ℝ) :
    nullFrame p (a + b) = nullFrame p a + nullFrame p b := by
  simp [nullFrame]

lemma nullFrame_smul (p : nullDomain) (c : ℝ) (a : ℝ × ℝ) :
    nullFrame p (c • a) = c • nullFrame p a := by
  simp [nullFrame]

/-- Every tangent vector at `X p` is a combination of the null frame. -/
lemma exists_nullFrame_eq (p : nullDomain) (w : TangentSpace (𝓡 2) (nullChart p)) :
    ∃ a, nullFrame p a = w := by
  have hs : Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) nullChart p) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) by simp)
      (f := (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) nullChart p).toLinearMap)).mp
      (isIsometricImmersion_nullChart.injective p)
  obtain ⟨u, rfl⟩ := hs w
  exact ⟨tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u, by simp [nullFrame]⟩

/-- Two bilinear forms at `X p` agree when they agree on the null frame. -/
lemma ext_nullFrame {p : nullDomain}
    {A B : TangentSpace (𝓡 2) (nullChart p) →L[ℝ] TangentSpace (𝓡 2) (nullChart p) →L[ℝ] ℝ}
    (h : ∀ a b : ℝ × ℝ, (a = (1, 0) ∨ a = (0, 1)) → (b = (1, 0) ∨ b = (0, 1)) →
      A (nullFrame p a) (nullFrame p b) = B (nullFrame p a) (nullFrame p b)) : A = B := by
  have hdec (a : ℝ × ℝ) : nullFrame p a = a.1 • nullFrame p (1, 0) + a.2 • nullFrame p (0, 1) := by
    rw [← nullFrame_smul, ← nullFrame_smul, ← nullFrame_add]
    congr 1
    ext <;> simp
  ext u w
  obtain ⟨a, rfl⟩ := exists_nullFrame_eq p u
  obtain ⟨b, rfl⟩ := exists_nullFrame_eq p w
  rw [hdec a, hdec b]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [h _ _ (.inl rfl) (.inl rfl), h _ _ (.inl rfl) (.inr rfl), h _ _ (.inr rfl) (.inl rfl),
    h _ _ (.inr rfl) (.inr rfl)]

variable {cov : CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
  (TangentSpace (𝓡 2) : dS₂ → Type _)}

/-- The Hessian in the null frame (`IsIsometricImmersion.hessian_coord_opens`):
`Hess φ (∂_a, ∂_b) = D²Φ(a, b) - DΦ(Γ(a, b))` for `Φ` agreeing with `φ ∘ X` on the null domain. -/
lemma hessian_nullFrame (hcov : cov.IsPseudoLeviCivitaConnection) {φ : dS₂ → ℝ} {Φ : ℝ × ℝ → ℝ}
    (hΦ : ∀ p : nullDomain, φ (nullChart p) = Φ p) {p : nullDomain}
    (hφ : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 φ (nullChart p)) (a b : ℝ × ℝ) :
    cov.hessian (trivial (𝓡 2) dS₂ ℝ) φ (nullChart p) (nullFrame p a) (nullFrame p b) =
      fderiv ℝ (fderiv ℝ Φ) p a b - fderiv ℝ Φ p (christoffel nullForm p a b) := by
  exact IsIsometricImmersion.hessian_coord_opens (g := nullForm) inner_nullDomain
    isIsometricImmersion_nullChart (by simp) hcov
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) (funext hΦ) hφ a b

/-- The dilaton equation at a point of the null patch, in components: for a symmetric source
`S`, `(□φ + φ) g - Hess φ = S` at `X p` exactly when `-∂²_u Φ + 2v/(1 - u v) ∂_u Φ = S_uu`,
`-∂²_v Φ + 2u/(1 - u v) ∂_v Φ = S_vv` and `∂_u ∂_v Φ - 2/(1 - u v)² Φ = S_uv`,
with `∂_u Φ = DΦ(1, 0)`, `∂_v Φ = DΦ(0, 1)` and `S_ab = S(∂_a, ∂_b)`. The trace of `S` is
`2 S_uv / g_uv` in the null frame, and `Γ(∂_u, ∂_v) = 0`. -/
lemma dilatonOperator_nullChart_eq_iff (hcov : cov.IsPseudoLeviCivitaConnection) {φ : dS₂ → ℝ}
    {Φ : ℝ × ℝ → ℝ} (hΦ : ∀ p : nullDomain, φ (nullChart p) = Φ p) {p : nullDomain}
    (hφ : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 φ (nullChart p))
    {S : TangentSpace (𝓡 2) (nullChart p) →L[ℝ] TangentSpace (𝓡 2) (nullChart p) →L[ℝ] ℝ}
    (hS : ∀ a b, S a b = S b a) :
    dilatonOperator cov 1 φ (nullChart p) = S ↔
      -fderiv ℝ (fderiv ℝ Φ) p (1, 0) (1, 0) +
          2 * p.1.2 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (1, 0) =
        S (nullFrame p (1, 0)) (nullFrame p (1, 0)) ∧
      -fderiv ℝ (fderiv ℝ Φ) p (0, 1) (0, 1) +
          2 * p.1.1 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (0, 1) =
        S (nullFrame p (0, 1)) (nullFrame p (0, 1)) ∧
      fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, 1) - 2 / (1 - p.1.1 * p.1.2) ^ 2 * Φ p =
        S (nullFrame p (1, 0)) (nullFrame p (0, 1)) := by
  have hD := one_sub_ne_zero_of_mem_nullDomain p.2
  have hL (c d : ℝ) : fderiv ℝ Φ p (c, d) = c * fderiv ℝ Φ p (1, 0) + d * fderiv ℝ Φ p (0, 1) := by
    rw [show ((c, d) : ℝ × ℝ) = c • ((1 : ℝ), (0 : ℝ)) + d • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hg (a b : ℝ × ℝ) : pseudoInner ℝ (nullFrame p a) (nullFrame p b) =
      -2 * (a.1 * b.2 + a.2 * b.1) / (1 - p.1.1 * p.1.2) ^ 2 := by
    rw [inner_nullFrame, nullForm_apply]
  have huu : pseudoInner ℝ (nullFrame p (1, 0)) (nullFrame p (1, 0)) = 0 := by rw [hg]; norm_num
  have hvv : pseudoInner ℝ (nullFrame p (0, 1)) (nullFrame p (0, 1)) = 0 := by rw [hg]; norm_num
  have huv : pseudoInner ℝ (nullFrame p (1, 0)) (nullFrame p (0,
    1)) = -2 / (1 - p.1.1 * p.1.2) ^ 2 := by
    rw [hg]; norm_num
  have huv0 : pseudoInner ℝ (nullFrame p (1, 0)) (nullFrame p (0, 1)) ≠ 0 := by
    rw [huv]; exact div_ne_zero (by norm_num) (pow_ne_zero 2 hD)
  have htr : metricTrace S = 2 * S (nullFrame p (1, 0)) (nullFrame p (0, 1)) /
      (-2 / (1 - p.1.1 * p.1.2) ^ 2) := by
    rw [metricTrace_eq_of_isotropic_pair
      (show Module.finrank ℝ (TangentSpace (𝓡 2) (nullChart p)) = 2 from
        finrank_euclideanSpace_fin) huu hvv huv0 S,
      hS (nullFrame p (0, 1)), huv]
    ring
  have H11 : cov.hessian (trivial (𝓡 2) dS₂ ℝ) φ (nullChart p) (nullFrame p (1, 0))
      (nullFrame p (1, 0)) = fderiv ℝ (fderiv ℝ Φ) p (1, 0) (1, 0) -
        2 * p.1.2 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (1, 0) := by
    rw [hessian_nullFrame hcov hΦ hφ, christoffel_nullForm p.2, hL]
    ring
  have H22 : cov.hessian (trivial (𝓡 2) dS₂ ℝ) φ (nullChart p) (nullFrame p (0, 1))
      (nullFrame p (0, 1)) = fderiv ℝ (fderiv ℝ Φ) p (0, 1) (0, 1) -
        2 * p.1.1 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (0, 1) := by
    rw [hessian_nullFrame hcov hΦ hφ, christoffel_nullForm p.2, hL]
    ring
  have H12 : cov.hessian (trivial (𝓡 2) dS₂ ℝ) φ (nullChart p) (nullFrame p (1, 0))
      (nullFrame p (0, 1)) = fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, 1) := by
    rw [hessian_nullFrame hcov hΦ hφ, christoffel_nullForm p.2, hL]
    ring
  have hφx : φ (nullChart p) = Φ p := hΦ p
  have hi (a b : TangentSpace (𝓡 2) (nullChart p)) : (PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace (𝓡 2) (nullChart p) →L[ℝ] TangentSpace (𝓡 2) (nullChart p) →L[ℝ] ℝ) a b =
        pseudoInner ℝ a b := pseudoInnerSL_apply a b
  rw [dilatonOperator_eq_iff_of_finrank_eq_two hcov.isPseudoMetricCompatible
    finrank_euclideanSpace_fin
    hφ]
  constructor
  · intro h
    have e (a b : ℝ × ℝ) := congrArg (fun L : TangentSpace (𝓡 2) (nullChart p) →L[ℝ]
      TangentSpace (𝓡 2) (nullChart p) →L[ℝ] ℝ ↦ L (nullFrame p a) (nullFrame p b)) h
    have e11 := e (1, 0) (1, 0)
    have e22 := e (0, 1) (0, 1)
    have e12 := e (1, 0) (0, 1)
    simp only [sub_apply, smul_apply, smul_eq_mul, hi, H11, H22, H12, huu, hvv,
      huv, htr, hφx] at e11 e22 e12
    refine ⟨by linarith, by linarith, ?_⟩
    field_simp at e12 ⊢
    linarith
  · rintro ⟨h1, h2, h3⟩
    have key12 : cov.hessian (trivial (𝓡 2) dS₂ ℝ) φ (nullChart p) (nullFrame p (1, 0))
        (nullFrame p (0, 1)) = ((metricTrace S - 1 * φ (nullChart p)) * pseudoInner ℝ
          (nullFrame p (1, 0)) (nullFrame p (0, 1))) -
            S (nullFrame p (1, 0)) (nullFrame p (0, 1)) := by
      have hne : -2 / (1 - p.1.1 * p.1.2) ^ 2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hD)
      rw [H12, huv, htr, hφx, sub_mul, div_mul_cancel₀ _ hne]
      linear_combination h3
    refine ext_nullFrame fun a b ha hb ↦ ?_
    simp only [sub_apply, smul_apply, smul_eq_mul, hi]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [H11, huu]
      linarith
    · exact key12
    · rw [cov.hessian_trivial_symm hcov.torsion hφ, key12, real_pseudoInner_comm,
        hS (nullFrame p (0, 1))]
    · rw [H22, hvv]
      linarith

/-- The dilaton equation on the null patch is its components: for a symmetric source
`T` and `φ` `C²` on the patch, `(□φ + φ) g - Hess φ = κ T` holds on the null patch exactly when, at
every `(u, v)` with `u v < 1`, with `Φ = φ ∘ X`,
`-∂²_u Φ + 2v/(1 - u v) ∂_u Φ = κ T_uu`, `-∂²_v Φ + 2u/(1 - u v) ∂_v Φ = κ T_vv` and
`∂_u ∂_v Φ - 2/(1 - u v)² Φ = κ T_uv`. -/
lemma isSolutionOn_nullPatch_iff (hcov : cov.IsPseudoLeviCivitaConnection) {κ : ℝ}
    {T : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ}
    (hT : ∀ x a b, T x a b = T x b a) {φ : dS₂ → ℝ} {Φ : ℝ × ℝ → ℝ}
    (hΦ : ∀ p : nullDomain, φ (nullChart p) = Φ p)
    (hφ : ∀ x ∈ nullPatch, ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 φ x) :
    IsSolutionOn cov 1 κ T nullPatch φ ↔ ∀ p : nullDomain,
      -fderiv ℝ (fderiv ℝ Φ) p (1, 0) (1, 0) +
          2 * p.1.2 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (1, 0) =
        κ * T (nullChart p) (nullFrame p (1, 0)) (nullFrame p (1, 0)) ∧
      -fderiv ℝ (fderiv ℝ Φ) p (0, 1) (0, 1) +
          2 * p.1.1 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (0, 1) =
        κ * T (nullChart p) (nullFrame p (0, 1)) (nullFrame p (0, 1)) ∧
      fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, 1) - 2 / (1 - p.1.1 * p.1.2) ^ 2 * Φ p =
        κ * T (nullChart p) (nullFrame p (1, 0)) (nullFrame p (0, 1)) := by
  have hpt (p : nullDomain) := dilatonOperator_nullChart_eq_iff hcov hΦ
    (hφ _ (nullChart_mem_nullPatch p)) (S := κ • T (nullChart p))
    (fun a b ↦ by simp only [smul_apply, smul_eq_mul, hT _ a b])
  simp only [smul_apply, smul_eq_mul] at hpt
  constructor
  · exact fun h p ↦ (hpt p).mp (h _ (nullChart_mem_nullPatch p)).2
  · intro h x hx
    obtain ⟨p, rfl⟩ := exists_nullChart_eq hx
    exact ⟨hφ _ hx, (hpt p).mpr (h p)⟩

/-!
## B. The null pulse in components
-/

/-- `dv (∂_a) = a₂`: the null coordinate `v` reads the second component of the frame. -/
lemma mvfderiv_nullV_nullFrame (p : nullDomain) (a : ℝ × ℝ) :
    mvfderiv (𝓡 2) (fun y : dS₂ ↦ nullV y) (nullChart p) (nullFrame p a) = a.2 := by
  have hv := (contMDiffAt_nullV (nullChart_mem_nullPatch p) (m := 1)).mdifferentiableAt
    one_ne_zero
  have hX := (contMDiff_nullChart p).mdifferentiableAt (by simp)
  have hc := mvfderiv_comp_apply (g := fun y : dS₂ ↦ nullV y) (f := nullChart) p hv hX
    ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p).symm a)
  have he : (fun y : dS₂ ↦ nullV y) ∘ nullChart =
      (fun q : ℝ × ℝ ↦ nullV (dS2Null q.1 q.2)) ∘ Subtype.val := rfl
  have hloc : (fun q : ℝ × ℝ ↦ nullV (dS2Null q.1 q.2)) =ᶠ[𝓝 (p : ℝ × ℝ)] Prod.snd := by
    filter_upwards [nullDomain.isOpen.mem_nhds p.2] with q hq
    exact nullV_dS2Null (ne_of_lt hq)
  rw [nullFrame, ← hc, he, Opens.mvfderiv_comp_val, hloc.fderiv_eq, fderiv_snd,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The null pulse in the null frame: `T_uu = T_uv = 0` and `T_vv = ρ(v)`. -/
lemma pulseStress_nullFrame (ρ : ℝ → ℝ) (p : nullDomain) (a b : ℝ × ℝ) :
    pulseStress ρ (nullChart p) (nullFrame p a) (nullFrame p b) = ρ p.1.2 * (a.2 * b.2) := by
  rw [pulseStress]
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    mvfderiv_nullV_nullFrame]
  rw [show nullV (nullChart p : Fin 3 → ℝ) = p.1.2 from nullV_dS2Null (ne_of_lt p.2)]

/-- The pulse dilaton solves the components with `T_vv = ρ`, `T_uu = T_uv = 0`: for
`Φ` agreeing with the pulse dilaton in null coordinates (for instance
`Φ(u, v) = η (Y(v), X(u, v))`, `pulseDilaton_eq_associated_η_dS2Null`),
`-∂²_u Φ + 2v/(1 - u v) ∂_u Φ = 0`, `-∂²_v Φ + 2u/(1 - u v) ∂_v Φ = κ ρ(v)` and
`∂_u ∂_v Φ - 2/(1 - u v)² Φ = 0` on `u v < 1` (by `isSolutionOn_pulseDilaton`
and `isSolutionOn_nullPatch_iff`). -/
lemma pulseDilaton_components (hcov : cov.IsPseudoLeviCivitaConnection) (Y₀ : Fin 3 → ℝ)
    (v₀ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ∀ q : nullDomain, pulseDilaton Y₀ v₀ κ ρ (nullChart q) = Φ q) (p : nullDomain) :
    -fderiv ℝ (fderiv ℝ Φ) p (1, 0) (1, 0) +
          2 * p.1.2 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (1, 0) = 0 ∧
      -fderiv ℝ (fderiv ℝ Φ) p (0, 1) (0, 1) +
          2 * p.1.1 / (1 - p.1.1 * p.1.2) * fderiv ℝ Φ p (0, 1) = κ * ρ p.1.2 ∧
      fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, 1) - 2 / (1 - p.1.1 * p.1.2) ^ 2 * Φ p = 0 := by
  have h := (isSolutionOn_nullPatch_iff hcov (fun x a b ↦ by
      simp only [pulseStress, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      ring) hΦ (fun x hx ↦ contMDiffAt_pulseDilaton Y₀ v₀ κ hρ hx)).mp
    (isSolutionOn_pulseDilaton hcov Y₀ v₀ κ hρ) p
  simp only [pulseStress_nullFrame] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩

/-- The pulse dilaton in null coordinates is `η (Y(v), X(u, v))`. -/
lemma pulseDilaton_eq_associated_η_dS2Null (Y₀ : Fin 3 → ℝ) (v₀ κ : ℝ) (ρ : ℝ → ℝ)
    (q : nullDomain) :
    pulseDilaton Y₀ v₀ κ ρ (nullChart q) =
      associated η (pulseCharge Y₀ v₀ κ ρ q.1.2) (dS2Null q.1.1 q.1.2) := by
  simp only [pulseDilaton, coe_nullChart, nullV_dS2Null (ne_of_lt q.2)]

end

end PseudoRiemannian.JT
