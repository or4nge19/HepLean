/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.DivergenceTheorem
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Laplacian
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricDivergence
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.DensityDerivative
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Killing

/-!
# Integral identities for the divergence

On a pseudo-Riemannian manifold without boundary, of any signature, with volume density
`dvol_g = Manifold.volumeDensity I g`, the divergence theorem
(`IsPseudoLeviCivitaConnection.densityIntegral_divergence_mul_volumeDensity_eq_zero`)
gives `∫_M Δf dvol_g = 0` for `f` of class `C²` and compact support, Green's first identity
`∫ ψ Δφ dvol_g = -∫ ⟪grad φ, grad ψ⟫ dvol_g`, and `∫_M div div h dvol_g = 0` for a field of
bilinear forms `h` of class `C²` and compact support, `div div h = div ((div h)♯)`. The integrands
`Δ f` and `div div h` are the total divergences in the first variation of the scalar curvature,
`δ scal = -⟨Ric, h⟩ + div div h - Δ (tr_g h)`
(`CovariantDerivative.IsPseudoLeviCivitaConnection.hasDerivAt_scalarCurvature`).

## i. Overview

On a compact Riemannian manifold without boundary, a divergence-free Lie derivative of the metric
vanishes: if `h = 𝓛_X g` and `div h = 0`, the field `(h(X, ·))♯` has divergence `½ |h|² ≥ 0`
(`PseudoRiemannian.divergence_sharpL_eq_add_metricInner_lieDerivativeMetric`) and integral `0`, so
`h = 0`.

**Implementation notes**

The metric is `C¹`, and `C²` with a `C¹` connection for the double divergence, so that the field
`(div h)♯` is `C¹` (`CovariantDerivative.IsPseudoMetricCompatible.contMDiffOn_divergenceBilin`).
Compact support of `ψ` cannot be dropped from Green's identity
(`EinsteinScalarTest.green_deleted_false`).

## ii. Key results

In the namespace `CovariantDerivative.IsPseudoLeviCivitaConnection`:

* `densityIntegrable_divergence_mul_volumeDensity`: `div X dvol_g` is integrable for `X` of class
  `C¹` vanishing off a compact set; likewise `densityIntegrable_laplacian_mul_volumeDensity` and
  `densityIntegrable_divergence_sharpL_divergenceBilin_mul_volumeDensity`.
* `densityIntegral_laplacian_mul_volumeDensity_eq_zero`: `∫_M Δf dvol_g = 0` for `f` of class `C²`
  vanishing off a compact set.
* `densityIntegral_mul_laplacian_mul_volumeDensity`: **Green's first identity**, for `ψ` of class
  `C¹` vanishing off a compact set `K` and `φ` of class `C²` at the points of `K`;
  `densityIntegral_mul_laplacian_sub_mul_volumeDensity` adds a potential term.
* `densityIntegral_divergence_sharpL_divergenceBilin_mul_volumeDensity_eq_zero`:
  `∫_M div div h dvol_g = 0` for `h` of class `C²` vanishing off a compact set.
* `eq_zero_of_eq_lieDerivativeMetric`: a divergence-free Lie derivative of a Riemannian metric on
  a compact manifold without boundary vanishes.

## iii. Table of contents

- A. Integral identities for the divergence

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.DivergenceTheorem`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Laplacian`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricDivergence`
-/

/-!
## A. Integral identities for the divergence
-/

open Bundle Set Filter Module PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

public section

namespace PseudoRiemannian

/-- The gradient of a function vanishing off a closed set vanishes off it. -/
lemma gradient_eq_zero_of_isClosed {f : M → ℝ} {K : Set M} (hK : IsClosed K)
    (hfK : ∀ x ∉ K, f x = 0) {x : M} (hx : x ∉ K) : gradient I f x = 0 := by
  refine gradient_eq_zero_iff.2 ?_
  have h0 : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact hfK y hy
  rw [h0.mvfderiv_eq, mvfderiv_const]

end PseudoRiemannian

namespace CovariantDerivative

omit [FiniteDimensional ℝ E] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- The divergence vanishes off a closed set off which the vector field vanishes: there the
field is the zero section near the point. -/
lemma divergence_eq_zero_of_isClosed [IsManifold I 1 M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {X : Π x : M, TangentSpace I x}
    {K : Set M} (hK : IsClosed K) (hXK : ∀ x ∉ K, X x = 0) {x : M} (hx : x ∉ K) :
    cov.divergence X x = 0 := by
  have h0 : X =ᶠ[𝓝 x] 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact hXK y hy
  have hd : MDiffAt (T% X) x := by
    refine (mdifferentiableAt_zeroSection ℝ (TangentSpace I : M → Type _)).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    rw [hXK y hy]
    rfl
  rw [cov.divergence_congr_of_eventuallyEq hd (mdifferentiableAt_zeroSection ℝ _) h0]
  exact congrFun cov.divergence_zero x

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- `(div h)♯` vanishes off a closed set off which the field `h` vanishes, at points where `h` is
differentiable. -/
lemma sharpL_divergenceBilin_eq_zero_of_isClosed
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {K : Set M} (hK : IsClosed K)
    (hhK : ∀ x ∉ K, h x = 0) {x : M}
    (hh : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)) x) (hx : x ∉ K) :
    sharpL (TangentSpace I x) (cov.divergenceBilin h x) = 0 := by
  rw [cov.divergenceBilin_eq_zero_of_eventually hh
    (by filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using hhK y hy), map_zero]

end CovariantDerivative

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

variable [BoundarylessManifold I M] [IsManifold I 2 M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {k : ℕ} [Fact (finrank ℝ E = k + 1)] [T2Space M] [MeasurableSpace E] [BorelSpace E]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

omit [BoundarylessManifold I M] in
/-- `div X dvol_g` is integrable for a Levi-Civita connection and a field `X` of class `C¹`
vanishing off a compact set: `div X` is continuous (the connection of a `C¹` metric is `C⁰`) and
vanishes off the compact set, where `X` vanishes near every point. -/
lemma densityIntegrable_divergence_mul_volumeDensity (hcov : cov.IsPseudoLeviCivitaConnection)
    {X : Π x : M, TangentSpace I x} {K : Set M} (hK : IsCompact K) (hXK : ∀ x ∉ K, X x = 0)
    (hX : ∀ x ∈ K, CMDiffAt 1 (T% X) x) :
    Manifold.DensityIntegrable I (fun x ↦ cov.divergence X x •
      Manifold.volumeDensity (n := k + 1) I (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
        x) := by
  have : IsManifold I (0 + 2) M := by rw [zero_add]; infer_instance
  have : IsManifold I (0 + 1) M := by rw [zero_add]; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (0 + 1) E (TangentSpace I : M → Type _) := by
    rw [zero_add]; infer_instance
  have : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I := by
    rw [zero_add]; infer_instance
  have : ContMDiffCovariantDerivative cov 0 := hcov.contMDiffCovariantDerivative
  exact Manifold.densityIntegrable_mul_volumeDensity I hK
    (fun _ hx ↦ cov.divergence_eq_zero_of_isClosed hK.isClosed hXK hx)
    (fun x hx ↦ (cov.contMDiffAt_divergence (n := 0) (hX x hx) (by simp)).continuousAt)
    fun _ _ ↦ (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt

omit [BoundarylessManifold I M] in
/-- `Δ f dvol_g` is integrable for `f` of class `C²` vanishing off a compact set. -/
lemma densityIntegrable_laplacian_mul_volumeDensity (hcov : cov.IsPseudoLeviCivitaConnection)
    {f : M → ℝ} {K : Set M} (hK : IsCompact K) (hfK : ∀ x ∉ K, f x = 0)
    (hf : ∀ x ∈ K, ContMDiffAt I 𝓘(ℝ) 2 f x) :
    Manifold.DensityIntegrable I (fun x ↦ cov.divergence (gradient I f) x •
      Manifold.volumeDensity (n := k + 1) I (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
        x) :=
  hcov.densityIntegrable_divergence_mul_volumeDensity hK
    (fun _ hx ↦ PseudoRiemannian.gradient_eq_zero_of_isClosed hK.isClosed hfK hx)
    fun x hx ↦ (hf x hx).gradient (n := 1)

/-- The Laplacian integrates to zero: `∫_M Δ f dvol_g = 0` for a Levi-Civita connection and `f`
of class `C²` vanishing off a compact set, in every signature, with `Δ f = div (grad f)` (O'Neill,
Definition 3.50). The divergence theorem for `X = grad f`, of class `C¹` and vanishing off the
compact set. -/
lemma densityIntegral_laplacian_mul_volumeDensity_eq_zero
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {f : M → ℝ} {K : Set M} (hK : IsCompact K) (hfK : ∀ x ∉ K, f x = 0)
    (hf : ∀ x ∈ K, ContMDiffAt I 𝓘(ℝ) 2 f x) :
    Manifold.densityIntegral I (fun x ↦ cov.divergence (gradient I f) x •
      Manifold.volumeDensity (n := k + 1) I (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
        x) = 0 :=
  hcov.densityIntegral_divergence_mul_volumeDensity_eq_zero hK
    (fun _ hx ↦ PseudoRiemannian.gradient_eq_zero_of_isClosed hK.isClosed hfK hx)
    fun x hx ↦ (hf x hx).gradient (n := 1)

section Green

/-- The volume density of the metric instance. -/
local notation "dvol" => Manifold.volumeDensity (n := k + 1) I
  (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))

/-- **Green's first identity** with a potential term: for a Levi-Civita connection, `ψ` of class
`C¹` vanishing off a compact set `K`, `φ` of class `C²` and `f` continuous at the points of `K`,
`∫ ψ (Δφ - f) dvol_g = -∫ (⟪∇φ, ∇ψ⟫ + f ψ) dvol_g`, in every signature. The integrands differ by
`div (ψ ∇φ) = ψ Δφ + ⟪∇φ, ∇ψ⟫` (`divergence_smul`), which integrates to zero
(`densityIntegral_divergence_mul_volumeDensity_eq_zero`); off `K` both vanish. -/
lemma densityIntegral_mul_laplacian_sub_mul_volumeDensity
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {φ ψ : M → ℝ} {K : Set M} (hφ : ∀ x ∈ K, ContMDiffAt I 𝓘(ℝ) 2 φ x)
    (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (hK : IsCompact K) (hψK : ∀ x ∉ K, ψ x = 0) {f : M → ℝ}
    (hf : ∀ x ∈ K, ContinuousAt f x) :
    Manifold.densityIntegral I (fun x ↦ (ψ x * (cov.divergence (gradient I φ) x - f x)) • dvol x) =
      -Manifold.densityIntegral I (fun x ↦
        (pseudoInner ℝ (gradient I φ x) (gradient I ψ x) + f x * ψ x) • dvol x) := by
  have hXK : ∀ x ∉ K, (ψ • gradient I φ) x = 0 := fun x hx ↦ by
    rw [Pi.smul_apply', hψK x hx, zero_smul]
  have hX : ∀ x ∈ K, CMDiffAt 1 (T% (ψ • gradient I φ)) x := fun x hx ↦
    (hψ x).smul_section ((hφ x hx).gradient (n := 1))
  have hdiv (x : M) (hx : x ∈ K) : cov.divergence (ψ • gradient I φ) x =
      ψ x * cov.divergence (gradient I φ) x + pseudoInner ℝ (gradient I φ x) (gradient I ψ x) := by
    rw [cov.divergence_smul ((hφ x hx).mdifferentiableAt_gradient)
      ((hψ x).mdifferentiableAt one_ne_zero), ← inner_gradient_left,
      real_pseudoInner_comm]
  have hc : ∀ x ∈ K, ContinuousAt (fun x ↦ pseudoInner ℝ (gradient I φ x) (gradient I ψ x) +
      f x * ψ x) x := fun x hx ↦
    ((((hφ x hx).of_le one_le_two).gradient (n := 0)).pseudoInner_bundle
      ((hψ x).gradient (n := 0))).continuousAt.add ((hf x hx).mul hψ.continuous.continuousAt)
  have hcK : ∀ x ∉ K, pseudoInner ℝ (gradient I φ x) (gradient I ψ x) + f x * ψ x = 0 :=
    fun x hx ↦ by
    rw [gradient_eq_zero_of_isClosed hK.isClosed hψK hx, pseudoInner_zero_right,
      hψK x hx, mul_zero, add_zero]
  obtain ⟨-, h⟩ := Manifold.densityIntegrable_sub_and_densityIntegral_sub I
    (hcov.densityIntegrable_divergence_mul_volumeDensity (k := k) hK hXK hX)
    (Manifold.densityIntegrable_mul_volumeDensity (n := k + 1) I hK hcK hc
      fun _ _ ↦ (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt)
  rw [hcov.densityIntegral_divergence_mul_volumeDensity_eq_zero hK hXK hX, zero_sub] at h
  rw [← h]
  congr 1
  funext x
  ext b
  simp only [Pi.sub_apply, Module.Density.sub_apply, Module.Density.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ K
  · rw [hdiv x hx]
    ring
  · rw [cov.divergence_eq_zero_of_isClosed hK.isClosed hXK hx, hψK x hx,
      gradient_eq_zero_of_isClosed hK.isClosed hψK hx, pseudoInner_zero_right]
    ring

/-- **Green's first identity**, the integrated product rule for `div (ψ ∇φ)`: for a
Levi-Civita connection, `ψ` of class `C¹` vanishing off a compact set `K` and `φ` of class `C²` at
the points of `K`, `∫ ψ Δφ dvol_g = -∫ ⟪∇φ, ∇ψ⟫ dvol_g`, in every signature. -/
lemma densityIntegral_mul_laplacian_mul_volumeDensity (hcov : cov.IsPseudoLeviCivitaConnection)
    {φ ψ : M → ℝ} {K : Set M} (hφ : ∀ x ∈ K, ContMDiffAt I 𝓘(ℝ) 2 φ x)
    (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (hK : IsCompact K) (hψK : ∀ x ∉ K, ψ x = 0) :
    Manifold.densityIntegral I (fun x ↦ (ψ x * cov.divergence (gradient I φ) x) • dvol x) =
      -Manifold.densityIntegral I (fun x ↦
        pseudoInner ℝ (gradient I φ x) (gradient I ψ x) • dvol x) := by
  simpa using hcov.densityIntegral_mul_laplacian_sub_mul_volumeDensity hφ hψ hK hψK
    (f := 0) fun _ _ ↦ continuousAt_const

end Green

section DoubleDivergence

variable [IsManifold I 3 M] [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative cov 1]
  {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {K : Set M}

omit [BoundarylessManifold I M] [Fact (finrank ℝ E = k + 1)] [MeasurableSpace E] [BorelSpace E] in
/-- `(div h)♯` is of class `C¹` for `h` of class `C²`
(`IsPseudoMetricCompatible.contMDiffOn_divergenceBilin`). -/
lemma contMDiffAt_sharpL_divergenceBilin (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h)) (x : M) :
    CMDiffAt 1 (T% fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x :=
  ((hcov.isPseudoMetricCompatible.contMDiffOn_divergenceBilin isOpen_univ hh.contMDiffOn x
    (mem_univ x)).contMDiffAt univ_mem).sharpL_bundle

omit [BoundarylessManifold I M] in
/-- `div div h dvol_g` is integrable for `h` of class `C²` vanishing off a compact set. -/
lemma densityIntegrable_divergence_sharpL_divergenceBilin_mul_volumeDensity
    (hcov : cov.IsPseudoLeviCivitaConnection) (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h)) :
    Manifold.DensityIntegrable I (fun x ↦
      cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x •
        Manifold.volumeDensity (n := k + 1) I
          (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x) :=
  hcov.densityIntegrable_divergence_mul_volumeDensity hK
    (fun x hx ↦ cov.sharpL_divergenceBilin_eq_zero_of_isClosed hK.isClosed hhK
      ((hh x).mdifferentiableAt (by norm_num)) hx)
    fun x _ ↦ contMDiffAt_sharpL_divergenceBilin hcov hh x

/-- The double divergence integrates to zero: `∫_M div div h dvol_g = 0` for a Levi-Civita
connection of a `C²` metric and a field of bilinear forms `h` of class `C²` vanishing off a compact
set, in every signature, with `div div h = div ((div h)♯)`. The divergence theorem for
`X = (div h)♯`, of class `C¹` (`IsPseudoMetricCompatible.contMDiffOn_divergenceBilin`) and vanishing
off the compact set. -/
lemma densityIntegral_divergence_sharpL_divergenceBilin_mul_volumeDensity_eq_zero
    (hcov : cov.IsPseudoLeviCivitaConnection) (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h)) :
    Manifold.densityIntegral I (fun x ↦
      cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x •
        Manifold.volumeDensity (n := k + 1) I
          (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x) = 0 :=
  hcov.densityIntegral_divergence_mul_volumeDensity_eq_zero hK
    (fun x hx ↦ cov.sharpL_divergenceBilin_eq_zero_of_isClosed hK.isClosed hhK
      ((hh x).mdifferentiableAt (by norm_num)) hx)
    fun x _ ↦ contMDiffAt_sharpL_divergenceBilin hcov hh x

end DoubleDivergence

section LieDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- A divergence-free Lie derivative of a Riemannian metric on a closed manifold vanishes:
if `h = 𝓛_X g` is of class `C¹` and divergence-free, `X` of class `C¹`, then `h = 0`. The
current `Y = (h(X, ·))♯` has `div Y = (div h)(X) + ½ ⟨h, 𝓛_X g⟩ = ½ |h|² ≥ 0`
(`divergence_sharpL_eq_add_metricInner_lieDerivativeMetric`, `metricNormSq_nonneg`) and
`∫ div Y dvol_g = 0` (the divergence theorem), so `|h|²` vanishes, and with it `h`
(`metricNormSq_pos`, `Manifold.densityIntegral_pos`). -/
lemma eq_zero_of_eq_lieDerivativeMetric [CompactSpace M] (hcov : cov.IsPseudoLeviCivitaConnection)
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < pseudoInner ℝ v v)
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1 (TB% h))
    (hdiv : ∀ x, cov.divergenceBilin h x = 0) {X : Π x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (T% X)) (hhX : ∀ x, h x = lieDerivativeMetric I X x) :
    h = 0 := by
  have hsymm (x : M) (u v : TangentSpace I x) : h x u v = h x v u := by
    rw [hhX x]
    exact lieDerivativeMetric_symm u v
  set Y : Π x : M, TangentSpace I x := fun y ↦ sharpL (TangentSpace I y) (h y (X y)) with hY
  have hYc : ContMDiff I I.tangent 1 (T% Y) :=
    fun x ↦ ((hh x).clm_bundle_apply (hX x)).sharpL_bundle
  have hdivY (x : M) : cov.divergence Y x = 2⁻¹ * metricNormSq (h x) := by
    rw [hY, divergence_sharpL_eq_add_metricInner_lieDerivativeMetric hcov.isPseudoMetricCompatible
      hcov.torsion hsymm ((hh x).mdifferentiableAt one_ne_zero)
      ((hX x).mdifferentiableAt one_ne_zero), hdiv x, ← hhX x, metricNormSq]
    simp
  by_contra hne
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, h x₀ ≠ 0 := by
    by_contra hall
    exact hne (funext fun x ↦ not_not.1 fun hx ↦ hall ⟨x, hx⟩)
  -- A density needs a top degree `k + 1`; in dimension `0` every form vanishes.
  obtain ⟨k, hk⟩ : ∃ k, finrank ℝ E = k + 1 := by
    refine Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun h0 ↦ hx₀ ?_)
    have hE : Subsingleton E := finrank_zero_iff.1 h0
    have : Subsingleton (TangentSpace I x₀) := hE
    ext u v
    rw [Subsingleton.elim u 0, map_zero, zero_apply, zero_apply, zero_apply]
  have : Fact (finrank ℝ E = k + 1) := ⟨hk⟩
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hint := hcov.densityIntegral_divergence_mul_volumeDensity_eq_zero (k := k) isCompact_univ
    (X := Y) (fun x hx ↦ (hx (mem_univ x)).elim) fun x _ ↦ hYc x
  have : IsManifold I (0 + 2) M := by rw [zero_add]; infer_instance
  have : IsManifold I (0 + 1) M := by rw [zero_add]; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (0 + 1) E (TangentSpace I : M → Type _) := by
    rw [zero_add]; infer_instance
  have : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I := by
    rw [zero_add]; infer_instance
  have : ContMDiffCovariantDerivative cov 0 := hcov.contMDiffCovariantDerivative
  have hcont (x : M) : ContinuousAt (cov.divergence Y) x :=
    (cov.contMDiffAt_divergence (n := 0) (hYc x) (by simp)).continuousAt
  have hnn (x : M) : 0 ≤ cov.divergence Y x := by
    rw [hdivY]
    exact mul_nonneg (by norm_num) (metricNormSq_nonneg (hpos x))
  have hi := hcov.densityIntegrable_divergence_mul_volumeDensity (k := k) isCompact_univ
    (X := Y) (fun x hx ↦ (hx (mem_univ x)).elim) fun x _ ↦ hYc x
  have hne0 : cov.divergence Y x₀ • Manifold.volumeDensity (n := k + 1) I
      (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x₀ ≠ 0 := by
    intro h0
    have h1 : cov.divergence Y x₀ * Manifold.volumeDensity (n := k + 1) I
        (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x₀
          (finBasisOfFinrankEq ℝ E hk) = 0 :=
      DFunLike.congr_fun h0 ⇑(finBasisOfFinrankEq ℝ E hk)
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [hdivY] at h2
      exact (mul_pos (by norm_num) (metricNormSq_pos (hpos x₀) hx₀)).ne' h2
    · exact (Manifold.volumeDensity_ne_zero_iff I _ x₀ _).2
        ⟨(finBasisOfFinrankEq ℝ E hk).linearIndependent, fun v hv ↦
          PseudoInnerProductSpace.pseudoInner_nondegenerate v hv⟩ h2
  have hpos' := Manifold.densityIntegral_pos I hi
    (fun x b ↦ mul_nonneg (hnn x) (Manifold.volumeDensity_nonneg I _ x b)) hne0
    (Manifold.continuousWithinAt_chartDensity_mul_volumeDensity I (hcont x₀)
      (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt)
  exact hpos'.ne' hint

end LieDerivative

end CovariantDerivative.IsPseudoLeviCivitaConnection

namespace PseudoRiemannian

variable [IsManifold I 2 M] [T2Space M] [MeasurableSpace E] [BorelSpace E]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)] {K : Set M} {f : M → ℝ}

/-- The metric Laplacian is integrable when the gradient has compact support.
The local second derivative assumption supplies the regularity of the gradient. -/
lemma densityIntegrable_laplacian_mul_volumeDensity (hK : IsCompact K)
    (hg : ∀ x ∉ K, gradient I f x = 0) (hf : ∀ x ∈ K, CMDiffAt 2 f x) :
    Manifold.DensityIntegrable I (fun x ↦ laplacian I f x •
      Manifold.volumeDensity (n := k + 1) I
        (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x) :=
  (CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I
    ).densityIntegrable_divergence_mul_volumeDensity hK hg fun x hx ↦ (hf x hx).gradient (n := 1)

/-- The integral of the intrinsic Laplacian vanishes for compactly supported gradient. -/
lemma densityIntegral_laplacian_mul_volumeDensity_eq_zero [BoundarylessManifold I M]
    (hK : IsCompact K) (hg : ∀ x ∉ K, gradient I f x = 0) (hf : ∀ x ∈ K, CMDiffAt 2 f x) :
    Manifold.densityIntegral I (fun x ↦ laplacian I f x •
      Manifold.volumeDensity (n := k + 1) I
        (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x) = 0 :=
  (CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I
    ).densityIntegral_divergence_mul_volumeDensity_eq_zero hK hg
      fun x hx ↦ (hf x hx).gradient (n := 1)

variable [BoundarylessManifold I M] {φ ψ : M → ℝ}

/-- The metric volume density for Green's identity. -/
local notation "dvol" => Manifold.volumeDensity (n := k + 1) I
  (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))

/-- Green's first identity with a source and the intrinsic Laplacian. All regularity
hypotheses are local to the compact set supporting the test function. -/
lemma densityIntegral_mul_laplacian_sub_mul_volumeDensity
    (hφ : ∀ x ∈ K, CMDiffAt 2 φ x) (hψ : ∀ x ∈ K, CMDiffAt 1 ψ x)
    (hK : IsCompact K) (hψK : ∀ x ∉ K, ψ x = 0) (hf : ∀ x ∈ K, ContinuousAt f x) :
    Manifold.densityIntegral I (fun x ↦ (ψ x * (laplacian I φ x - f x)) • dvol x) =
      -Manifold.densityIntegral I (fun x ↦
        (pseudoInner ℝ (gradient I φ x) (gradient I ψ x) + f x * ψ x) • dvol x) := by
  refine (CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I
    ).densityIntegral_mul_laplacian_sub_mul_volumeDensity hφ ?_ hK hψK hf
  intro x
  by_cases hx : x ∈ K
  · exact hψ x hx
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hψK y hy

/-- Green's first identity with the intrinsic Laplacian, in arbitrary signature. -/
lemma densityIntegral_mul_laplacian_mul_volumeDensity
    (hφ : ∀ x ∈ K, CMDiffAt 2 φ x) (hψ : ∀ x ∈ K, CMDiffAt 1 ψ x)
    (hK : IsCompact K) (hψK : ∀ x ∉ K, ψ x = 0) :
    Manifold.densityIntegral I (fun x ↦ (ψ x * laplacian I φ x) • dvol x) =
      -Manifold.densityIntegral I (fun x ↦
        pseudoInner ℝ (gradient I φ x) (gradient I ψ x) • dvol x) := by
  simpa using densityIntegral_mul_laplacian_sub_mul_volumeDensity hφ hψ hK hψK
    (f := 0) fun _ _ ↦ continuousAt_const

end PseudoRiemannian
