/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Pseudosphere
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric.Hessian
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.SphericalHarmonics.Laplacian

/-!
# Spherical harmonics and the Laplace–Beltrami operator of the round sphere

The round sphere of a Euclidean space `EuclideanSpace ℝ ι` is the pseudosphere
`pseudosphere (EuclideanSpace ℝ ι) 1`, with the metric induced by its inclusion and any
Levi-Civita connection.

## i. Overview

Its Laplace–Beltrami operator is `PseudoRiemannian.laplacian`, the
metric trace of the covariant Hessian. On the restriction of a harmonic homogeneous polynomial `p`
of degree `ℓ` in `card ι = n + 1` variables it is multiplication by `−ℓ (ℓ + n − 1)`
(`PseudoRiemannian.divergence_gradient_eval_coe_of_mem_harmonicSubmodule`): on a quadric
`Δ (f ∘ ι) = tr D²f − D²f(ι, ι) − n Df(ι)`
(`IsQuadricImmersion.divergence_gradient_comp`, `c = 1`). The trace is the Euclidean
Laplacian `Δ p = 0` while Euler's identities give
`Dp(x)(x) = ℓ p(x)` and `D²p(x)(x, x) = ℓ (ℓ − 1) p(x)`. On `S²` (`n = 2`) this is
`−Δ_{S²} Y = ℓ (ℓ + 1) Y`.

**Conventions**

The Laplacian is `Δ f = div (grad f)` (O'Neill, Definition 3.50); the geometer's positive
Laplacian `-div grad` is its negative.

## ii. Key results

* `PseudoInnerProductSpace.metricTrace_eq_sum_orthonormalBasis`,
  `InnerProductSpace.laplacian_eq_metricTrace`: on a Euclidean space the metric trace is the sum
  over an orthonormal basis, so the Laplacian is the metric trace of the second derivative.
* `MvPolynomial.IsHomogeneous.fderiv_eval_ofLp_self`, `fderiv_fderiv_eval_ofLp_self`:
  **Euler's identities**.
* `PseudoRiemannian.divergence_gradient_eval_coe_of_mem_harmonicSubmodule`: spherical harmonics are
  eigenfunctions of the Laplace–Beltrami operator of the round sphere.
* `EuclideanSpace.fact_finrank_fin_succ`: the instance that makes
  `pseudosphere (EuclideanSpace ℝ (Fin (n + 1))) 1` an `n`-manifold.

## iii. Table of contents

- A. Spherical harmonics and the Laplace–Beltrami operator of the round sphere

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definition 3.50.
-/

/-!
## A. Spherical harmonics and the Laplace–Beltrami operator of the round sphere
-/

open Module MvPolynomial PseudoInnerProductSpace PseudoRiemannian CovariantDerivative
open scoped Manifold ContDiff InnerProductSpace Laplacian

public section

section Trace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace PseudoInnerProductSpace

/-- The metric trace in an orthonormal basis: on a Euclidean space,
`tr_g h = ∑ᵢ h(bᵢ, bᵢ)`. -/
lemma metricTrace_eq_sum_orthonormalBasis {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ V) (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace h = ∑ i, h (b i) (b i) := by
  rw [metricTrace_eq_sum b.toBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : LinearMap.toContinuousLinearMap (b.toBasis.coord i) =
      PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V) (b i) := by
    ext w
    simp [OrthonormalBasis.repr_apply_apply]
  rw [hc, sharpL_pseudoInnerSL, OrthonormalBasis.coe_toBasis]

end PseudoInnerProductSpace

/-- The Laplacian is the metric trace of the second derivative, on a Euclidean space. -/
lemma InnerProductSpace.laplacian_eq_metricTrace (f : V → ℝ) (x : V) :
    Δ f x = metricTrace (fderiv ℝ (fderiv ℝ f) x) := by
  classical
  rw [metricTrace_eq_sum_orthonormalBasis (stdOrthonormalBasis ℝ V),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply]
  rfl

end Trace

section Euler

variable {ι : Type*} [Fintype ι] {ℓ : ℕ} {p : MvPolynomial ι ℝ}

/-- **Euler's identity**: for `p` homogeneous of degree `ℓ`, `Dp(x)(x) = ℓ p(x)`. -/
lemma MvPolynomial.IsHomogeneous.fderiv_eval_ofLp_self (hh : p.IsHomogeneous ℓ)
    (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ eval (⇑y) p) x x = ℓ * eval (⇑x) p := by
  rw [(hasStrictFDerivAt_eval_ofLp p x).hasFDerivAt.fderiv]
  have h := congrArg (eval (⇑x)) hh.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul] at h
  simpa [mul_comm] using h

/-- **Euler's identity, second order**: for `p` homogeneous of degree `ℓ`,
`D²p(x)(x, x) = ℓ (ℓ − 1) p(x)`, the derivative of `y ↦ Dp(y)(y) = ℓ p(y)` along `x`. -/
lemma MvPolynomial.IsHomogeneous.fderiv_fderiv_eval_ofLp_self (hh : p.IsHomogeneous ℓ)
    (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ eval (⇑y) p)) x x x =
      ℓ * (ℓ - 1) * eval (⇑x) p := by
  set P : EuclideanSpace ℝ ι → ℝ := fun y ↦ eval (⇑y) p with hP
  have hPd : ContDiff ℝ 2 P := contDiff_eval_ofLp p
  have hd1 : Differentiable ℝ (fderiv ℝ P) :=
    (hPd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have heq : (fun y ↦ fderiv ℝ P y y) = fun y ↦ (ℓ : ℝ) * P y :=
    _root_.funext fun y ↦ hh.fderiv_eval_ofLp_self y
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ P y y) x x =
      fderiv ℝ (fderiv ℝ P) x x x + fderiv ℝ P x x := by
    have h : HasFDerivAt (fun y ↦ fderiv ℝ P y y)
        (fderiv ℝ P x ∘L ContinuousLinearMap.id ℝ _ + (fderiv ℝ (fderiv ℝ P) x).flip x) x :=
      (hd1 x).hasFDerivAt.clm_apply (hasFDerivAt_id x)
    rw [h.fderiv]
    simp [add_comm]
  have h2 : fderiv ℝ (fun y ↦ (ℓ : ℝ) * P y) x x = ℓ * fderiv ℝ P x x := by
    rw [fderiv_const_mul ((hPd.differentiable two_ne_zero) x)]
    rfl
  rw [heq, h2, hh.fderiv_eval_ofLp_self x] at h1
  linear_combination -h1

end Euler

section Sphere

/-- `EuclideanSpace ℝ (Fin (n + 1))` has dimension `n + 1`: its unit sphere is
`pseudosphere (EuclideanSpace ℝ (Fin (n + 1))) 1`, modelled on `EuclideanSpace ℝ (Fin n)`. -/
instance EuclideanSpace.fact_finrank_fin_succ (n : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] tangentPseudoInnerProductSpace

namespace PseudoRiemannian

variable {ι : Type*} [Fintype ι] {n : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ ι) = n + 1)]
  {cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n) : pseudosphere (EuclideanSpace ℝ ι) 1 → Type _)}

/-- Spherical harmonics are eigenfunctions of the Laplace–Beltrami operator of the round
sphere: on the unit sphere of `EuclideanSpace ℝ ι`, `card ι = n + 1`, for any Levi-Civita
connection, the restriction of a harmonic homogeneous polynomial `p` of degree `ℓ` has intrinsic
Laplacian `−ℓ (ℓ + n − 1) p`; on `S²`, `−Δ_{S²} Y = ℓ (ℓ + 1) Y`. It is
`IsQuadricImmersion.divergence_gradient_comp` with `Δ p = 0` and Euler's identities. -/
lemma divergence_gradient_eval_coe_of_mem_harmonicSubmodule
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {ℓ : ℕ} {p : MvPolynomial ι ℝ} (hp : p ∈ harmonicSubmodule ι ℝ ℓ)
    (x : pseudosphere (EuclideanSpace ℝ ι) 1) :
    cov.divergence (gradient (𝓡 n) (fun y : pseudosphere (EuclideanSpace ℝ ι) 1 ↦
        eval (⇑(y : EuclideanSpace ℝ ι)) p)) x =
      -((ℓ : ℝ) * (ℓ + n - 1)) * eval (⇑(x : EuclideanSpace ℝ ι)) p := by
  obtain ⟨hh, hΔ⟩ := mem_harmonicSubmodule.1 hp
  have hq := isQuadricImmersion_coe_pseudosphere (V := EuclideanSpace ℝ ι) (c := 1) (n := n)
  have hι := isIsometricImmersion_coe_pseudosphere (V := EuclideanSpace ℝ ι) (c := 1) (n := n)
  have hf : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ eval (⇑y) p)
      (x : EuclideanSpace ℝ ι) := (contDiff_eval_ofLp p).contDiffAt
  have h := hq.divergence_gradient_comp hι hcov hf (x := x)
  have htr : metricTrace (fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ eval (⇑y) p))
      (x : EuclideanSpace ℝ ι)) = 0 := by
    rw [← InnerProductSpace.laplacian_eq_metricTrace, laplacian_eval_ofLp, hΔ]
    simp
  simp only [ContMDiffMap.coeFn_mk] at h
  refine h.trans ?_
  rw [htr, hh.fderiv_fderiv_eval_ofLp_self, hh.fderiv_eval_ofLp_self,
    finrank_euclideanSpace_fin]
  ring

/-- The intrinsic spherical Laplacian acts on degree `ℓ` by `-ℓ(ℓ + n - 1)`. -/
lemma laplacian_eval_coe_of_mem_harmonicSubmodule
    {ℓ : ℕ} {p : MvPolynomial ι ℝ} (hp : p ∈ harmonicSubmodule ι ℝ ℓ)
    (x : pseudosphere (EuclideanSpace ℝ ι) 1) :
    laplacian (𝓡 n) (fun y : pseudosphere (EuclideanSpace ℝ ι) 1 ↦
        eval (⇑(y : EuclideanSpace ℝ ι)) p) x =
      -((ℓ : ℝ) * (ℓ + n - 1)) * eval (⇑(x : EuclideanSpace ℝ ι)) p :=
  divergence_gradient_eval_coe_of_mem_harmonicSubmodule (ι := ι) (n := n)
    (CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (𝓡 n)) hp x

end PseudoRiemannian

end Sphere
