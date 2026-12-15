/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric.Bilinear
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.VectorValued
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hessian
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian.Function
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.LocallyConstant
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricTrace

/-!
# Hessians of restricted linear functions on a quadric

Let `ι : M → W` be an isometric quadric immersion, `⟪ι, ι⟫ = c ≠ 0`, with Levi-Civita connection
`∇`.

## i. Overview

The restriction `⟪Z, ι⟫` of a linear function of `W` has Hessian
`Hess ⟪Z, ι⟫ = -(⟪Z, ι⟫ / c) g`: the Gauss formula `dι (∇_a Y) = D_a (dι Y) + (⟪a, Y⟫ / c) ι`
leaves only the normal term. On the round sphere these are the first spherical harmonics. In
two-dimensional de Sitter space (`c = 1`), `Hess f = -f g` is the vacuum dilaton equation of
Jackiw–Teitelboim gravity, and these are its solutions (Cui–Kolchmeyer, (4.62)).

The same computation allows a varying coefficient: if `⟪dZ, ι⟫ = 0` near `x`, then
`d ⟪Z, ι⟫ = ⟪Z, dι⟫` and `Hess ⟪Z, ι⟫(a, b) = ⟪dZ a, dι b⟫ - (⟪a, b⟫ / c) ⟪Z, ι⟫`. Only
differentiability of `Z` is used, not a second derivative: the differential `⟪Z, dι⟫` is then
differentiable, which is what the Hessian needs.

Conversely, the solutions of `Hess f = -(f / c) g` are exactly these, with no ODE: the vector
`F = (f / c) ι + dι (grad f)` has `dF(a) = dι (∇_a grad f + (f / c) a)`, which vanishes for a
solution, so `F` is constant on a preconnected open set, and `⟪F, ι⟫ = f`. The coefficient is
unique, since `ι x` and the image of `dι` span `W`.

## ii. Key results

* `PseudoInnerProductSpace.contMDiffAt_inner_of_inner_mvfderiv_eq_zero`: `⟪Z, ι⟫` is `C²` when
  `Z` is `C¹` and `⟪dZ, ι⟫ = 0`, on a boundaryless manifold.

In `PseudoRiemannian.IsQuadricImmersion`:
* `hessian_inner_apply`: `Hess ⟪Z, ι⟫(a, b) = ⟪dZ a, dι b⟫ - (⟪a, b⟫ / c) ⟪Z, ι⟫` when
  `⟪dZ, ι⟫ = 0` near the point.
* `hessian_inner_const`, `divergence_gradient_inner_const`: `Hess ⟪Z, ι⟫ = -(⟪Z, ι⟫ / c) g` and
  `Δ ⟪Z, ι⟫ = -(n / c) ⟪Z, ι⟫` for constant `Z`.
* `hessian_comp_apply`, `divergence_gradient_comp`: the Hessian and Laplacian of any restricted `C²`
  function, `Hess (f ∘ ι) = ι^* D²f - (g / c) Df(ι)` and
  `Δ (f ∘ ι) = tr D²f - D²f(ι, ι) / c - (n / c) Df(ι)`.
* `mvfderiv_smul_add_mvfderiv_gradient`: `dF(a) = dι (∇_a grad f + (f / c) a)` for
  `F = (f / c) ι + dι (grad f)`; `mvfderiv_smul_add_mvfderiv_gradient_eq_zero`: it vanishes
  when `Hess f = -(f / c) g`.
* `eq_of_inner_eq_inner`: a coefficient is determined by `⟪Z, ι⟫` on a nonempty open set.
* `exists_eq_inner_of_hessian_eq`: on a preconnected open set every solution of
  `Hess f = -(f / c) g` is `⟪Z, ι⟫`.
* `hessian_eq_smul_pseudoInnerSL_iff`, `existsUnique_eq_inner_of_hessian_eq`: on a preconnected
  quadric the solutions are exactly the `⟪Z, ι⟫`, for a unique `Z`.

## iii. Table of contents

- A. Regularity of `⟪Z, ι⟫`
- B. Uniqueness of the coefficient
- C. Hessians of restricted linear functions
- D. Hessians of restricted functions
- E. Solutions are restricted linear functions

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 3 (Hessian, Definition 3.48) and chapter 4 (hyperquadrics, Lemma 4.27).
* W. Cui and D. K. Kolchmeyer, *A de Sitter anti-scrambling algebra*, arXiv:2607.13665 (2026),
  §4.3, equation (4.62).
-/

open Bundle Filter NormedSpace PseudoInnerProductSpace CovariantDerivative
open scoped Manifold ContDiff Topology

/-!
## A. Regularity of `⟪Z, ι⟫`
-/

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]

public section

/-- `⟪Z, ι⟫` is `C²` when `Z` is `C¹`, `ι` is `C²` and `⟪dZ, ι⟫ = 0` near the point, on a
boundaryless manifold, although `Z` need not be `C²`: the differential is `⟪Z, dι⟫`, a `C¹` section
(`CovariantDerivative.contMDiffAt_clm_comp_trivial`), and a map with `C¹` differential is `C²`
(`CovariantDerivative.contMDiffAt_of_contMDiffAt_trivial`). -/
lemma PseudoInnerProductSpace.contMDiffAt_inner_of_inner_mvfderiv_eq_zero [I.Boundaryless]
    {Z ι : M → W} {x : M} (hZ : CMDiffAt 1 Z x) (hι : CMDiffAt 2 ι x)
    (hZι : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y, pseudoInner ℝ (mvfderiv I Z y v) (ι y) = 0) :
    CMDiffAt 2 (fun y ↦ pseudoInner ℝ (Z y) (ι y)) x := by
  have hZev : ∀ᶠ y in 𝓝 x, MDiffAt Z y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (1 : ℕ∞ω) ≠ ∞)).mp hZ).mono
      fun y hy ↦ hy.mdifferentiableAt one_ne_zero
  have hιev : ∀ᶠ y in 𝓝 x, MDiffAt ι y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hι).mono
      fun y hy ↦ hy.mdifferentiableAt two_ne_zero
  have hd : ∀ᶠ y in 𝓝 x, mvfderiv I (fun y ↦ pseudoInner ℝ (Z y) (ι y)) y =
      (pseudoInnerSL (𝕜 := ℝ) (Z y)).comp (mvfderiv I ι y) := by
    filter_upwards [hZev, hιev, hZι] with y hy hy' hyι
    ext v
    rw [mvfderiv_inner_apply hy hy' v, hyι v, zero_add]
    simp [pseudoInnerSL_apply]
  have hf : ∀ᶠ y in 𝓝 x, MDiffAt (fun y ↦ pseudoInner ℝ (Z y) (ι y)) y := by
    filter_upwards [hZev, hιev] with y hy hy'
    exact (((pseudoInnerSL (𝕜 := ℝ) (E := W)).differentiableAt.comp_mdifferentiableAt hy).clm_apply
      hy').congr_of_eventuallyEq (.of_forall fun z ↦ (pseudoInnerSL_apply (𝕜 := ℝ) _ _).symm)
  have hA : CMDiffAt 1 (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := W) (Z y)) x :=
    (pseudoInnerSL (𝕜 := ℝ) (E := W)).contDiff.contMDiff.contMDiffAt.comp x hZ
  have hdf : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (1 : ℕ)
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y) y
        (CovariantDerivative.trivial I M ℝ (fun y ↦ pseudoInner ℝ (Z y) (ι y)) y)) x :=
    (CovariantDerivative.contMDiffAt_clm_comp_trivial (n := 1) hA
      (hι.of_le (by norm_num))).congr_of_eventuallyEq (hd.mono fun y hy ↦ by
        simp only [CovariantDerivative.trivial_apply, hy])
  have : IsManifold I (1 : ℕ) M := .of_le (n := 2) (by norm_num)
  exact (CovariantDerivative.contMDiffAt_of_contMDiffAt_trivial (k := 1) hf hdf).of_le
    (by norm_num)

end

end Regularity

namespace PseudoRiemannian.IsQuadricImmersion

attribute [local instance] tangentPseudoInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {n : ℕ∞ω} {c : ℝ}

public section

/-!
## B. Uniqueness of the coefficient
-/

/-- A coefficient is determined on a nonempty open set: if `⟪Z, ι⟫ = ⟪Z', ι⟫` on a nonempty
open set, then `Z = Z'`. Differentiating `⟪Z - Z', ι⟫ = 0` gives `⟪Z - Z', dι⟫ = 0` at a point,
and `ι x` with the image of `dι` spans `W`. -/
lemma eq_of_inner_eq_inner {ι : M → W} (h : IsQuadricImmersion I n ι c) {U : Set M}
    (hU : IsOpen U) (hne : U.Nonempty) {Z Z' : W}
    (hZ : ∀ x ∈ U, pseudoInner ℝ Z (ι x) = pseudoInner ℝ Z' (ι x)) : Z = Z' := by
  obtain ⟨x, hx⟩ := hne
  have hzero : (fun y ↦ pseudoInner ℝ (Z - Z') (ι y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [pseudoInner_sub_left, hZ y hy, sub_self]
  have hd (v : TangentSpace I x) : pseudoInner ℝ (Z - Z') (mvfderiv I ι x v) = 0 := by
    have hv := mvfderiv_inner_apply (I := I) (mdifferentiableAt_const (c := Z - Z'))
      (h.mdifferentiableAt x) v
    rw [hzero.mvfderiv_eq, mvfderiv_const, mvfderiv_const] at hv
    simpa using hv.symm
  refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  obtain ⟨u, hu⟩ := h.exists_eq_smul_add_mvfderiv x w
  rw [hu, pseudoInner_add_right, pseudoInner_smul_right, hd,
    add_zero, pseudoInner_sub_left, hZ x hx, sub_self, mul_zero]

end

variable [IsManifold I 2 M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯}

public section

/-!
## C. Hessians of restricted linear functions
-/

/-- The Hessian of `⟪Z, ι⟫` for a varying coefficient: if `⟪dZ, ι⟫ = 0` near `x`, with `Z`
differentiable there, then `Hess ⟪Z, ι⟫(a, b) = ⟪dZ a, dι b⟫ - (⟪a, b⟫ / c) ⟪Z, ι⟫`. The
differential of `⟪Z, ι⟫` is `⟪Z, dι⟫` near `x`, which is differentiable
(`CovariantDerivative.mdifferentiableAt_clm_comp_trivial`), and the Gauss formula
(`IsQuadricImmersion.mvfderiv_cov`) turns `dι (∇_a Y)` into `D_a (dι Y) + (⟪a, Y⟫ / c) ι`. No
second derivative of `Z` is needed. -/
lemma hessian_inner_apply (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) {Z : M → W} {x : M} (hZ : ∀ᶠ y in 𝓝 x, MDiffAt Z y)
    (hZι : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y, pseudoInner ℝ (mvfderiv I Z y v) (ι y) = 0)
    (a b : TangentSpace I x) :
    cov.hessian (trivial I M ℝ) (fun y ↦ pseudoInner ℝ (Z y) (ι y)) x a b =
      pseudoInner ℝ (mvfderiv I Z x a) (mvfderiv I ι x b) - pseudoInner ℝ a b / c *
        pseudoInner ℝ (Z x) (ι x) := by
  have hι2 : CMDiffAt 2 ι x := hι.contMDiffAt x (by simp)
  have hd : ∀ᶠ y in 𝓝 x, mvfderiv I (fun y ↦ pseudoInner ℝ (Z y) (ι y)) y =
      (pseudoInnerSL (𝕜 := ℝ) (Z y)).comp (mvfderiv I ι y) := by
    filter_upwards [hZ, hZι] with y hy hyι
    ext v
    rw [mvfderiv_inner_apply hy (h.mdifferentiableAt y) v, hyι v, zero_add]
    simp [pseudoInnerSL_apply]
  have hv : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y) y
      (trivial I M ℝ (fun y ↦ pseudoInner ℝ (Z y) (ι y)) y)) x := by
    refine (mdifferentiableAt_clm_comp_trivial
      ((pseudoInnerSL (𝕜 := ℝ) (E := W)).differentiableAt.comp_mdifferentiableAt hZ.self_of_nhds)
      hι2).congr_of_eventuallyEq ?_
    filter_upwards [hd] with y hy
    rw [trivial_apply, hy]
    rfl
  have hY := FiberBundle.mdifferentiableAt_extend I E b
  have hdY : (fun y ↦ mvfderiv I (fun y ↦ pseudoInner ℝ (Z y) (ι y)) y (FiberBundle.extend E b y))
    =ᶠ[𝓝 x]
      fun y ↦ pseudoInner ℝ (Z y) (mvfderiv I ι y (FiberBundle.extend E b y)) := by
    filter_upwards [hd] with y hy
    rw [hy]
    simp [pseudoInnerSL_apply]
  rw [← FiberBundle.extend_apply_self E b, hessian_apply cov (trivial I M ℝ) _ hv hY a]
  simp only [trivial_apply]
  rw [hdY.mvfderiv_eq, mvfderiv_inner_apply hZ.self_of_nhds (hι2.mdifferentiableAt_mvfderiv hY) a,
    hd.self_of_nhds, ContinuousLinearMap.comp_apply, pseudoInnerSL_apply, h.mvfderiv_cov hι hcov hY
      a,
    pseudoInner_add_right, pseudoInner_smul_right]
  ring

/-- The Hessian of a restricted linear function: `Hess ⟪Z, ι⟫ = -(⟪Z, ι⟫ / c) g` for constant
`Z`, the case `dZ = 0` of `hessian_inner_apply`. -/
lemma hessian_inner_const (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) (Z : W) (x : M) :
    cov.hessian (trivial I M ℝ) (fun y ↦ pseudoInner ℝ Z (ι y)) x =
      (-(pseudoInner ℝ Z (ι x) / c)) • PseudoInnerProductSpace.pseudoInnerSL := by
  ext a b
  rw [h.hessian_inner_apply hι hcov (Z := fun _ ↦ Z) (.of_forall fun _ ↦ mdifferentiableAt_const)
    (.of_forall fun y v ↦ by simp [mvfderiv_const]) a b]
  simp only [mvfderiv_const, zero_apply, pseudoInner_zero_left, zero_sub,
    smul_apply, smul_eq_mul]
  rw [real_pseudoInnerSL_apply]
  ring

/-- A restricted linear function is an eigenfunction of the Laplacian,
`Δ ⟪Z, ι⟫ = -(n / c) ⟪Z, ι⟫` in dimension `n`: the metric trace of
`hessian_inner_const`. On the round sphere these are the first spherical harmonics; in
Lorentzian signature `Δ` is the d'Alembertian. -/
lemma divergence_gradient_inner_const (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) (Z : W) (x : M) :
    cov.divergence (gradient I (fun y ↦ pseudoInner ℝ Z (ι y))) x =
      -(Module.finrank ℝ E / c) * pseudoInner ℝ Z (ι x) := by
  have hf : CMDiffAt 2 (fun y ↦ pseudoInner ℝ Z (ι y)) x := by
    have := ((pseudoInnerSL (𝕜 := ℝ) (E := W) Z).contDiff.contMDiff (n := 2)).contMDiffAt.comp x
      (hι.contMDiffAt x (by simp))
    simpa [Function.comp_def, pseudoInnerSL_apply] using this
  rw [hcov.isPseudoMetricCompatible.divergence_gradient_eq_trace_hessian hf,
      h.hessian_inner_const hι hcov]
  change metricTrace _ = _
  rw [metricTrace_smul_pseudoInnerSL]
  change -(pseudoInner ℝ Z (ι x) / c) * (Module.finrank ℝ E : ℝ) = _
  ring

/-!
## D. Hessians of restricted functions
-/

/-- The Hessian of a restricted function on a quadric: for `f : W → ℝ`, `C²` at `ι x`,
`Hess (f ∘ ι)(a, b) = D²f(dι a, dι b) - (⟪a, b⟫ / c) Df(ι)`: the Gauss formula
`dι (∇_a Y) = D_a (dι Y) + (⟪a, Y⟫ / c) ι` (`IsQuadricImmersion.mvfderiv_cov`) leaves the
second fundamental form `-(g / c) ι` as the only correction to the ambient Hessian. -/
lemma hessian_comp_apply (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) {f : W → ℝ} {x : M} (hf : ContDiffAt ℝ 2 f (ι x))
    (a b : TangentSpace I x) :
    cov.hessian (trivial I M ℝ) (f ∘ ι) x a b =
      fderiv ℝ (fderiv ℝ f) (ι x) (mvfderiv I ι x a) (mvfderiv I ι x b) -
        pseudoInner ℝ a b / c * fderiv ℝ f (ι x) (ι x) := by
  have hι2 : CMDiffAt 2 ι x := hι.contMDiffAt x (by simp)
  have hιd (y : M) : MDiffAt ι y := (hι.contMDiffAt y (n := 1) (by simp)).mdifferentiableAt
    one_ne_zero
  have hfc : CMDiffAt 2 (f ∘ ι) x := hf.contMDiffAt.comp x hι2
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (ι x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (ι y) :=
    hι2.continuousAt.eventually ((hf.eventually (by simp)).mono fun z hz ↦
      hz.differentiableAt two_ne_zero)
  have hY := FiberBundle.mdifferentiableAt_extend I E b
  have hYx : FiberBundle.extend E b x = b := FiberBundle.extend_apply_self E b
  have hev : (fun y ↦ mvfderiv I (f ∘ ι) y (FiberBundle.extend E b y)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f (ι y) (mvfderiv I ι y (FiberBundle.extend E b y)) := by
    filter_upwards [hfev] with y hy
    rw [mvfderiv_comp_apply y hy.mdifferentiableAt (hιd y), mvfderiv_eq_fderiv]
    rfl
  have hL : MDiffAt (fun y ↦ fderiv ℝ f (ι y)) x := hdf.mdifferentiableAt.comp x (hιd x)
  have hLd : mvfderiv I (fun y ↦ fderiv ℝ f (ι y)) x a =
      fderiv ℝ (fderiv ℝ f) (ι x) (mvfderiv I ι x a) := by
    rw [show (fun y ↦ fderiv ℝ f (ι y)) = fderiv ℝ f ∘ ι from rfl,
      mvfderiv_comp_apply x hdf.mdifferentiableAt (hιd x), mvfderiv_eq_fderiv]
    rfl
  have hfd : mvfderiv I (f ∘ ι) x (cov (FiberBundle.extend E b) x a) =
      fderiv ℝ f (ι x) (mvfderiv I ι x (cov (FiberBundle.extend E b) x a)) := by
    rw [mvfderiv_comp_apply x (hf.differentiableAt two_ne_zero).mdifferentiableAt (hιd x),
      mvfderiv_eq_fderiv]
    rfl
  have h1 := cov.hessian_trivial_apply hfc hY a
  rw [hYx] at h1
  rw [h1, hev.mvfderiv_eq, mvfderiv_clm_apply hL (hι2.mdifferentiableAt_mvfderiv hY) a, hLd, hfd,
    h.mvfderiv_cov hι hcov hY a, map_add, map_smul, hYx, smul_eq_mul]
  ring

/-- The Laplacian of a restricted function on a quadric:
`Δ (f ∘ ι) = tr D²f - D²f(ι, ι) / c - (n / c) Df(ι)` in dimension `n`, the metric trace of
`hessian_comp_apply` (`IsQuadricImmersion.metricTrace_pullbackBilin`). On the unit sphere of
a Euclidean space this is the classical formula for the Laplace–Beltrami operator of a
restriction. -/
lemma divergence_gradient_comp [FiniteDimensional ℝ W]
    (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) {f : W → ℝ} {x : M} (hf : ContDiffAt ℝ 2 f (ι x)) :
    cov.divergence (gradient I (f ∘ ι)) x = metricTrace (fderiv ℝ (fderiv ℝ f) (ι x)) -
      fderiv ℝ (fderiv ℝ f) (ι x) (ι x) (ι x) / c -
        Module.finrank ℝ E / c * fderiv ℝ f (ι x) (ι x) := by
  have hfc : CMDiffAt 2 (f ∘ ι) x := hf.contMDiffAt.comp x (hι.contMDiffAt x (by simp))
  rw [hcov.isPseudoMetricCompatible.divergence_gradient_eq_trace_hessian hfc]
  change metricTrace (cov.hessian (trivial I M ℝ) (f ∘ ι) x) = _
  have hH : cov.hessian (trivial I M ℝ) (f ∘ ι) x =
      pullbackBilin I ι (fun y ↦ fderiv ℝ (fderiv ℝ f) (ι y)) x -
        (fderiv ℝ f (ι x) (ι x) / c) • PseudoInnerProductSpace.pseudoInnerSL := by
    ext a b
    rw [h.hessian_comp_apply hι hcov hf a b]
    simp only [sub_apply, smul_apply, pullbackBilin_apply, smul_eq_mul]
    rw [real_pseudoInnerSL_apply]
    ring
  rw [hH, metricTrace_sub, h.metricTrace_pullbackBilin hι, metricTrace_smul_pseudoInnerSL]
  change _ - _ - fderiv ℝ f (ι x) (ι x) / c * (Module.finrank ℝ E : ℝ) = _
  ring

/-!
## E. Solutions are restricted linear functions
-/

/-- The derivative of `F = (f / c) ι + dι (grad f)` is `dF(a) = dι (∇_a grad f + (f / c) a)`:
the Gauss formula for `D_a (dι grad f)` cancels the derivative of the coefficient `f / c`. -/
lemma mvfderiv_smul_add_mvfderiv_gradient (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c) (hcov : cov.IsPseudoLeviCivitaConnection) {f : M → ℝ} {x : M}
    (hf : CMDiffAt 2 f x) (a : TangentSpace I x) :
    mvfderiv I (fun y ↦ (f y / c) • ι y + mvfderiv I ι y (gradient I f y)) x a =
      mvfderiv I ι x (cov (gradient I f) x a + (f x / c) • a) := by
  have hgrad : MDiffAt (T% (gradient I f)) x := hf.mdifferentiableAt_gradient
  have hfc : MDiffAt (fun y ↦ f y / c) x :=
    (differentiableAt_id.div_const c).comp_mdifferentiableAt (hf.mdifferentiableAt two_ne_zero)
  have hdfc : mvfderiv I (fun y ↦ f y / c) x a = mvfderiv I f x a / c := by
    rw [mvfderiv_comp_apply_eq_deriv_mul (g := fun t ↦ t / c) (differentiableAt_id.div_const c)
      (hf.mdifferentiableAt two_ne_zero) a, deriv_div_const, deriv_id'']
    ring
  have hs : MDiffAt (fun y ↦ (f y / c) • ι y) x := hfc.smul (h.mdifferentiableAt x)
  have hg : MDiffAt (fun y ↦ mvfderiv I ι y (gradient I f y)) x :=
    (hι.contMDiffAt x (n := 2) (by simp)).mdifferentiableAt_mvfderiv hgrad
  rw [mvfderiv_fun_add hs hg, mvfderiv_fun_smul hfc (h.mdifferentiableAt x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul, hdfc]
  rw [h.mvfderiv_cov hι hcov hgrad a, inner_gradient_right]
  abel

/-- `F = (f / c) ι + dι (grad f)` is parallel for a solution: if
`Hess f = -(f / c) g` at `x` then `dF = 0` there, since `∇_a grad f = -(f / c) a`
(`IsPseudoMetricCompatible.cov_gradient`). -/
lemma mvfderiv_smul_add_mvfderiv_gradient_eq_zero (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c) (hcov : cov.IsPseudoLeviCivitaConnection) {f : M → ℝ} {x : M}
    (hf : CMDiffAt 2 f x)
    (hH : cov.hessian (trivial I M ℝ) f x = (-(f x / c)) • PseudoInnerProductSpace.pseudoInnerSL) :
    mvfderiv I (fun y ↦ (f y / c) • ι y + mvfderiv I ι y (gradient I f y)) x = 0 := by
  ext a
  rw [h.mvfderiv_smul_add_mvfderiv_gradient hι hcov hf a,
    hcov.isPseudoMetricCompatible.cov_gradient hf,
    ContinuousLinearMap.comp_apply, hH, smul_apply, map_smul, sharpL_pseudoInnerSL, neg_smul,
    neg_add_cancel, map_zero, zero_apply]

/-- Solutions of `Hess f = -(f / c) g` on a preconnected open set are restricted linear
functions, `f = ⟪Z, ι⟫`, with no ODE: `F = (f / c) ι + dι (grad f)` has vanishing derivative
(`mvfderiv_smul_add_mvfderiv_gradient_eq_zero`), so it is a constant `Z` on the set
(`IsOpen.exists_is_const_of_mfderiv_eq_zero`), and `⟪F, ι⟫ = (f / c) c = f`. -/
lemma exists_eq_inner_of_hessian_eq (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c) (hcov : cov.IsPseudoLeviCivitaConnection)
    {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hU' : IsPreconnected U) (hf : ∀ x ∈ U, CMDiffAt 2 f x)
    (hH : ∀ x ∈ U,
      cov.hessian (trivial I M ℝ) f x = (-(f x / c)) • PseudoInnerProductSpace.pseudoInnerSL) :
    ∃ Z : W, ∀ x ∈ U, f x = pseudoInner ℝ Z (ι x) := by
  set F : M → W := fun y ↦ (f y / c) • ι y + mvfderiv I ι y (gradient I f y) with hF
  have hFd (x : M) (hx : x ∈ U) : MDiffAt F x := by
    have hfc : MDiffAt (fun y ↦ f y / c) x :=
      (differentiableAt_id.div_const c).comp_mdifferentiableAt
        ((hf x hx).mdifferentiableAt two_ne_zero)
    have hs : MDiffAt (fun y ↦ (f y / c) • ι y) x := hfc.smul (h.mdifferentiableAt x)
    have hg : MDiffAt (fun y ↦ mvfderiv I ι y (gradient I f y)) x :=
      (hι.contMDiffAt x (n := 2) (by simp)).mdifferentiableAt_mvfderiv
        (hf x hx).mdifferentiableAt_gradient
    exact hs.add hg
  obtain ⟨Z, hZ⟩ := hU.exists_is_const_of_mfderiv_eq_zero hU'
    (fun x hx ↦ (hFd x hx).mdifferentiableWithinAt) fun x hx ↦
      mvfderiv_eq_zero_iff.mp (h.mvfderiv_smul_add_mvfderiv_gradient_eq_zero hι hcov (hf x hx)
        (hH x hx))
  refine ⟨Z, fun x hx ↦ ?_⟩
  rw [← hZ x hx, hF, pseudoInner_add_left,
    real_pseudoInner_smul_left, h.inner_self,
    real_pseudoInner_comm (ι x) _, h.inner_mvfderiv, add_zero]
  field_simp [h.ne_zero]

/-- The solutions of `Hess f = -(f / c) g` on a preconnected quadric are exactly the restricted
linear functions `⟪Z, ι⟫`, among `C²` functions (`exists_eq_inner_of_hessian_eq` and
`hessian_inner_const`). -/
lemma hessian_eq_smul_pseudoInnerSL_iff [PreconnectedSpace M]
    (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c) (hcov : cov.IsPseudoLeviCivitaConnection) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    (∀ x, cov.hessian (trivial I M ℝ) f x = (-(f x / c)) • PseudoInnerProductSpace.pseudoInnerSL) ↔
      ∃ Z : W, ∀ x, f x = pseudoInner ℝ Z (ι x) := by
  refine ⟨fun hH ↦ ?_, fun ⟨Z, hZ⟩ x ↦ ?_⟩
  · obtain ⟨Z, hZ⟩ := h.exists_eq_inner_of_hessian_eq hι hcov isOpen_univ isPreconnected_univ
      (fun x _ ↦ hf x) fun x _ ↦ hH x
    exact ⟨Z, fun x ↦ hZ x trivial⟩
  · obtain rfl : f = fun y ↦ pseudoInner ℝ Z (ι y) := funext hZ
    exact h.hessian_inner_const hι hcov Z x

/-- A solution of `Hess f = -(f / c) g` on a nonempty preconnected quadric is `⟪Z, ι⟫` for a
unique `Z` (`exists_eq_inner_of_hessian_eq`, `eq_of_inner_eq_inner`). -/
lemma existsUnique_eq_inner_of_hessian_eq [PreconnectedSpace M] [Nonempty M]
    (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hH : ∀ x, cov.hessian (trivial I M ℝ) f x = (-(f x / c)) •
      PseudoInnerProductSpace.pseudoInnerSL) :
    ∃! Z : W, ∀ x, f x = pseudoInner ℝ Z (ι x) := by
  obtain ⟨Z, hZ⟩ := (h.hessian_eq_smul_pseudoInnerSL_iff hι hcov hf).mp hH
  exact ⟨Z, hZ, fun Z' hZ' ↦ h.eq_of_inner_eq_inner isOpen_univ Set.univ_nonempty
    fun x _ ↦ (hZ' x).symm.trans (hZ x)⟩

end

end PseudoRiemannian.IsQuadricImmersion
