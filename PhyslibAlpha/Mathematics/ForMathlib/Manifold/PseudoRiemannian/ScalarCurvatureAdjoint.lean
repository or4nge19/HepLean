/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.DivergenceIntegrals
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Variation

/-!
# Green's formula for the linearized scalar curvature

The first variation of the scalar curvature along `g + s h` is
`δ scal = -⟨Ric, h⟩ + div div h - Δ tr_g h`
(`IsPseudoLeviCivitaConnection.hasDerivAt_scalarCurvature`).

## i. Overview

Its formal adjoint (Fischer–Marsden)
moves the two derivatives of the divergence terms onto a weight `φ`:
`φ (div div h - Δ tr_g h) = ⟨h, Hess φ⟩ - (Δ φ) tr_g h + div J` for the explicit current
`J = φ (div h)♯ - (h(grad φ, ·))♯ - φ grad (tr_g h) + (tr_g h) grad φ`. By the divergence theorem,
`∫ φ (div div h - Δ tr_g h) dvol_g = ∫ ⟨h, Hess φ - (Δ φ) g⟩ dvol_g` for `h` vanishing off a compact
set, in every signature and with no orientation of `M`.

**Implementation notes**

The integral theorem uses a manifold without boundary, as the
divergence theorem
`IsPseudoLeviCivitaConnection.densityIntegral_divergence_mul_volumeDensity_eq_zero` does, and `h` of
class `C²` vanishing off a compact set, which makes `(div h)♯` and `grad (tr_g h)` of class `C¹`.
The weight `φ` is `C²`, so that `J` is `C¹` and `Hess φ` is the classical Hessian, and needs no
support condition, since `J` vanishes with `h`.

## ii. Key results

In the namespace `CovariantDerivative`:

* `IsPseudoMetricCompatible.divergence_eq_mul_divergence_sub_laplacian_sub_metricTrace_comp`: the
  pointwise identity `div J = φ (div div h - Δ tr_g h) - (tr_g h(∇ grad φ, ·) - (Δ φ) tr_g h)`,
  for any metric connection and any `h`; the middle term is `⟨h, Hess φ⟩_g` when the connection
  is torsion-free.

In the namespace `CovariantDerivative.IsPseudoLeviCivitaConnection`:

* `densityIntegrable_mul_divergence_sub_laplacian_mul_volumeDensity`:
  `φ (div div h - Δ tr_g h) dvol_g` is integrable.
* `densityIntegrable_and_densityIntegral_mul_divergence_sub_laplacian_mul_volumeDensity`:
  **Green's formula** `∫ φ (div div h - Δ tr_g h) dvol_g = ∫ (⟨h, Hess φ⟩ - (Δ φ) tr_g h) dvol_g`,
  the right integrand being integrable.

## iii. Table of contents

- A. Green's formula for the linearized scalar curvature

## iv. References

* A. E. Fischer, J. E. Marsden, *Deformations of the scalar curvature*, Duke Math. J. 42 (1975),
  519–547 (the formal adjoint `L*_g φ = Hess φ - (Δ φ) g - φ Ric`).
* Arthur L. Besse, *Einstein Manifolds*, Springer (1987), 1.174(e) and 4.C.
-/

/-!
## A. Green's formula for the linearized scalar curvature
-/

open Bundle Set Filter Module PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

public section

namespace CovariantDerivative

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

variable (cov) in
/-- The boundary flux in the scalar-curvature Green identity. -/
@[expose] noncomputable def scalarCurvatureFlux
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (φ : M → ℝ) : Π x : M, TangentSpace I x :=
  (φ • fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) -
    (fun y ↦ sharpL (TangentSpace I y) (h y (gradient I φ y))) -
    φ • gradient I (fun y ↦ metricTrace (h y)) +
    (fun y ↦ metricTrace (h y)) • gradient I φ

omit [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- Evaluation of the boundary flux before taking its divergence. -/
lemma scalarCurvatureFlux_apply
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (φ : M → ℝ) (x : M) :
    cov.scalarCurvatureFlux h φ x =
      φ x • sharpL (TangentSpace I x) (cov.divergenceBilin h x) -
        sharpL (TangentSpace I x) (h x (gradient I φ x)) -
        φ x • gradient I (fun y ↦ metricTrace (h y)) x +
        metricTrace (h x) • gradient I φ x := rfl

/-- The adjoint current of the linearized scalar curvature, pointwise (Fischer–Marsden): for a
metric connection, a field of bilinear forms `h` and a function `φ`, the current
`J = φ (div h)♯ - (h(grad φ, ·))♯ - φ grad (tr_g h) + (tr_g h) grad φ` has
`div J = φ (div div h - Δ tr_g h) - (tr_g h(∇ grad φ, ·) - (Δ φ) tr_g h)`, in every signature.
The two cross terms `(div h)(grad φ)` and `⟪grad φ, grad tr_g h⟫` cancel. For a torsion-free
connection or a symmetric `h` the middle term is `⟨h, Hess φ⟩_g`, since `∇ (grad φ)♭ = Hess φ`
(`IsPseudoMetricCompatible.hessian_eq_inner_cov_gradient`). -/
lemma IsPseudoMetricCompatible.divergence_eq_mul_divergence_sub_laplacian_sub_metricTrace_comp
    (hcov : cov.IsPseudoMetricCompatible)
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {φ : M → ℝ} {x : M} (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (hh : MDiffAt (TB% h) x)
    (hdh : MDiffAt (T% fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x)
    (htr : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ metricTrace (h y)) x) :
    cov.divergence (cov.scalarCurvatureFlux h φ) x =
      φ x * (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
          cov.divergence (gradient I (fun y ↦ metricTrace (h y))) x) -
        (metricTrace ((h x).comp (cov (gradient I φ) x)) -
          cov.divergence (gradient I φ) x * metricTrace (h x)) := by
  have hφd : MDiffAt φ x := hφ.mdifferentiableAt two_ne_zero
  have htrd : MDiffAt (fun y ↦ metricTrace (h y)) x := htr.mdifferentiableAt two_ne_zero
  have hgφ : MDiffAt (T% (gradient I φ)) x := hφ.mdifferentiableAt_gradient
  have hgtr : MDiffAt (T% (gradient I (fun y ↦ metricTrace (h y)))) x :=
    htr.mdifferentiableAt_gradient
  have hJ₂ : MDiffAt (T% fun y ↦ sharpL (TangentSpace I y) (h y (gradient I φ y))) x :=
    (hh.clm_bundle_apply hgφ).sharpL_bundle
  have hA : MDiffAt (T% (φ • fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y))) x :=
    hφd.smul_section hdh
  have hC : MDiffAt (T% (φ • gradient I (fun y ↦ metricTrace (h y)))) x := hφd.smul_section hgtr
  have hD : MDiffAt (T% ((fun y ↦ metricTrace (h y)) • gradient I φ)) x := htrd.smul_section hgφ
  have hAB := mdifferentiableAt_sub_section hA hJ₂
  rw [scalarCurvatureFlux, cov.divergence_add (mdifferentiableAt_sub_section hAB hC) hD,
    cov.divergence_sub hAB hC, cov.divergence_sub hA hJ₂,
    cov.divergence_smul hdh hφd, hcov.divergence_sharpL hh hgφ, cov.divergence_smul hgtr hφd,
    cov.divergence_smul hgφ htrd, ← inner_gradient_left, ← inner_gradient_left,
    ← inner_gradient_left, pseudoInner_sharpL_right, real_pseudoInner_comm _
      (gradient I (fun y ↦ metricTrace (h y)) x)]
  ring

end CovariantDerivative

namespace CovariantDerivative

section Adjoint

local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

variable [IsManifold I 2 M] [T2Space M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]

variable (cov) in
/-- The formal adjoint of the linearized scalar curvature for a Levi-Civita connection.
The metric Laplacian uses the divergence-of-gradient sign. -/
@[expose] noncomputable def scalarCurvatureAdjoint (φ : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  cov.hessian (trivial I M ℝ) φ x - laplacian I φ x • pseudoInnerSL - φ x • cov.ricci x

/-- Pairing the adjoint with a variation isolates its trace and Ricci terms. -/
lemma metricInner_scalarCurvatureAdjoint {x : M}
    (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (φ : M → ℝ) :
    metricInner h (cov.scalarCurvatureAdjoint φ x) =
      metricInner h (cov.hessian (trivial I M ℝ) φ x) -
        laplacian I φ x * metricTrace h - φ x * metricInner h (cov.ricci x) := by
  rw [scalarCurvatureAdjoint, metricInner_sub_right, metricInner_sub_right,
    metricInner_smul_right, metricInner_smul_right, metricInner_pseudoInnerSL]

/-- Pointwise Green identity including both Ricci terms. The two derivatives of the trace
and differentiability of the raised divergence supply the product rules for the flux. -/
lemma IsPseudoLeviCivitaConnection.divergence_scalarCurvatureFlux
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {φ : M → ℝ} {x : M} (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (hh : MDiffAt (TB% h) x)
    (hdh : MDiffAt (T% fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x)
    (htr : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ metricTrace (h y)) x) :
    cov.divergence (cov.scalarCurvatureFlux h φ) x =
      φ x * cov.linearizedScalarCurvature h x -
        metricInner (h x) (cov.scalarCurvatureAdjoint φ x) := by
  have hHess : cov.hessian (trivial I M ℝ) φ x =
      (pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) ∘L
        cov (gradient I φ) x := by
    ext u v
    rw [hcov.isPseudoMetricCompatible.hessian_eq_inner_cov_gradient hφ u v,
      ContinuousLinearMap.comp_apply, real_pseudoInnerSL_apply]
  have hJ :=
    hcov.isPseudoMetricCompatible.divergence_eq_mul_divergence_sub_laplacian_sub_metricTrace_comp
      hφ hh hdh htr
  rw [hJ, linearizedScalarCurvature, metricInner_scalarCurvatureAdjoint,
    ← hcov.divergence_gradient_eq_laplacian hφ.mdifferentiableAt_gradient, hHess,
    metricInner_pseudoInnerSL_comp_of_isSelfAdjoint _ fun u v ↦ by
      rw [← hcov.isPseudoMetricCompatible.hessian_eq_inner_cov_gradient hφ,
        ← hcov.isPseudoMetricCompatible.hessian_eq_inner_cov_gradient hφ,
        cov.hessian_trivial_symm hcov.torsion hφ]]
  ring

end Adjoint

end CovariantDerivative

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

variable [BoundarylessManifold I M] [IsManifold I 3 M]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)] [T2Space M] [MeasurableSpace E] [BorelSpace E]
  {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {K : Set M} {φ : M → ℝ}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

omit [BoundarylessManifold I M] in
/-- `φ (div div h - Δ tr_g h) dvol_g` is integrable for `φ` continuous and `h` of class `C²`
vanishing off a compact set: the integrand is continuous and vanishes off the compact set
(`divergence_eq_zero_of_isClosed`). -/
lemma densityIntegrable_mul_divergence_sub_laplacian_mul_volumeDensity
    (hcov : cov.IsPseudoLeviCivitaConnection) (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h)) (hφ : Continuous φ) :
    Manifold.DensityIntegrable I (fun x ↦ (φ x *
      (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
        cov.divergence (gradient I (fun y ↦ metricTrace (h y))) x)) •
      Manifold.volumeDensity (n := k + 1) I (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
        x) := by
  have : IsManifold I (0 + 2) M := by rw [zero_add]; infer_instance
  have : IsManifold I (0 + 1) M := by rw [zero_add]; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (0 + 1) E (TangentSpace I : M → Type _) := by
    rw [zero_add]; infer_instance
  have : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I := by
    rw [zero_add]; infer_instance
  have : ContMDiffCovariantDerivative cov 0 := hcov.contMDiffCovariantDerivative
  have htrK : ∀ x ∉ K, metricTrace (h x) = 0 := fun x hx ↦ by rw [hhK x hx, metricTrace_zero]
  have htr2 : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ metricTrace (h y)) := by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_metricTrace isOpen_univ hh.contMDiffOn
  have hV₁K : ∀ x ∉ K, sharpL (TangentSpace I x) (cov.divergenceBilin h x) = 0 := fun x hx ↦
    cov.sharpL_divergenceBilin_eq_zero_of_isClosed hK.isClosed hhK
      ((hh x).mdifferentiableAt (by norm_num)) hx
  have hV₂K : ∀ x ∉ K, gradient I (fun y ↦ metricTrace (h y)) x = 0 := fun _ hx ↦
    PseudoRiemannian.gradient_eq_zero_of_isClosed hK.isClosed htrK hx
  refine Manifold.densityIntegrable_mul_volumeDensity I hK (fun x hx ↦ ?_) (fun x _ ↦ ?_)
    fun _ _ ↦ (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  · rw [cov.divergence_eq_zero_of_isClosed hK.isClosed hV₁K hx,
      cov.divergence_eq_zero_of_isClosed hK.isClosed hV₂K hx, sub_zero, mul_zero]
  · refine hφ.continuousAt.mul (ContinuousAt.sub ?_ ?_)
    · exact (cov.contMDiffAt_divergence (n := 0)
        (contMDiffAt_sharpL_divergenceBilin hcov hh x) (by simp)).continuousAt
    · exact (cov.contMDiffAt_divergence (n := 0) ((htr2 x).gradient (n := 1))
        (by simp)).continuousAt

/-- Green's formula for the linearized scalar curvature (Fischer–Marsden): for a Levi-Civita
connection of a `C²` metric, a field of bilinear forms `h` of class `C²` vanishing off a compact
set and `φ` of class `C²`, `⟨h, Hess φ⟩ - (Δ φ) tr_g h` is integrable against the volume density and
`∫ φ (div div h - Δ tr_g h) dvol_g = ∫ (⟨h, Hess φ⟩ - (Δ φ) tr_g h) dvol_g`, in every signature.
The integrands differ by the divergence of the current `J`
(`IsPseudoMetricCompatible.divergence_eq_mul_divergence_sub_laplacian_sub_metricTrace_comp`), of
class `C¹` and vanishing off the compact set, which integrates to zero by the divergence theorem
(`densityIntegral_divergence_mul_volumeDensity_eq_zero`). -/
lemma densityIntegrable_and_densityIntegral_mul_divergence_sub_laplacian_mul_volumeDensity
    (hcov : cov.IsPseudoLeviCivitaConnection) (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h))
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) :
    Manifold.DensityIntegrable I (fun x ↦
        (metricInner (h x) (cov.hessian (trivial I M ℝ) φ x) -
          cov.divergence (gradient I φ) x * metricTrace (h x)) •
        Manifold.volumeDensity (n := k + 1) I
          (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x) ∧
      Manifold.densityIntegral I (fun x ↦ (φ x *
        (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
          cov.divergence (gradient I (fun y ↦ metricTrace (h y))) x)) •
        Manifold.volumeDensity (n := k + 1) I
          (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x) =
      Manifold.densityIntegral I (fun x ↦
        (metricInner (h x) (cov.hessian (trivial I M ℝ) φ x) -
          cov.divergence (gradient I φ) x * metricTrace (h x)) •
        Manifold.volumeDensity (n := k + 1) I
          (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x) := by
  set vol : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) :=
    Manifold.volumeDensity (n := k + 1) I (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
  have htrK : ∀ x ∉ K, metricTrace (h x) = 0 := fun x hx ↦ by rw [hhK x hx, metricTrace_zero]
  have htr2 : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ metricTrace (h y)) := by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_metricTrace isOpen_univ hh.contMDiffOn
  let J := cov.scalarCurvatureFlux h φ
  -- `J` vanishes off `K` and is of class `C¹`.
  have hJK : ∀ x ∉ K, J x = 0 := fun x hx ↦ by
    have h1 := cov.sharpL_divergenceBilin_eq_zero_of_isClosed hK.isClosed hhK
      ((hh x).mdifferentiableAt (by norm_num)) hx
    have h2 := PseudoRiemannian.gradient_eq_zero_of_isClosed (I := I) hK.isClosed htrK hx
    have h3 : h x (gradient I φ x) = 0 := by rw [hhK x hx]; rfl
    simp only [J, scalarCurvatureFlux_apply, h1, h2, h3, htrK x hx,
      map_zero, smul_zero, zero_smul, sub_zero, add_zero]
  have hJ : ∀ x ∈ K, CMDiffAt 1 (T% J) x := fun x _ ↦ by
    have hφ1 : ContMDiffAt I 𝓘(ℝ) 1 φ x := (hφ x).of_le one_le_two
    have hgφ : CMDiffAt 1 (T% (gradient I φ)) x := (hφ x).gradient (n := 1)
    exact ((((hφ1.smul_section (contMDiffAt_sharpL_divergenceBilin hcov hh x)).sub_section
      ((((hh x).of_le one_le_two).clm_bundle_apply hgφ).sharpL_bundle)).sub_section
      (hφ1.smul_section ((htr2 x).gradient (n := 1)))).add_section
      (((htr2 x).of_le one_le_two).smul_section hgφ))
  have hdivJ (x : M) : cov.divergence J x =
      φ x * (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
          cov.divergence (gradient I (fun y ↦ metricTrace (h y))) x) -
        (metricInner (h x) (cov.hessian (trivial I M ℝ) φ x) -
          cov.divergence (gradient I φ) x * metricTrace (h x)) := by
    have hG := hcov.divergence_scalarCurvatureFlux (hφ x)
      ((hh x).mdifferentiableAt (by norm_num))
      ((contMDiffAt_sharpL_divergenceBilin hcov hh x).mdifferentiableAt one_ne_zero) (htr2 x)
    rw [linearizedScalarCurvature, metricInner_scalarCurvatureAdjoint,
      ← hcov.divergence_gradient_eq_laplacian (hφ x).mdifferentiableAt_gradient] at hG
    exact hG.trans (by ring)
  have hJi := hcov.densityIntegrable_divergence_mul_volumeDensity (k := k) hK hJK hJ
  have hJ0 := hcov.densityIntegral_divergence_mul_volumeDensity_eq_zero (k := k) hK hJK hJ
  have hLi := densityIntegrable_mul_divergence_sub_laplacian_mul_volumeDensity (k := k) hcov hK hhK
    hh hφ.continuous
  have h1 := Manifold.densityIntegrable_sub_and_densityIntegral_sub I hLi hJi
  have hR : (fun x ↦ (φ x *
        (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
          cov.divergence (gradient I (fun y ↦ metricTrace (h y))) x)) • vol x) -
      (fun x ↦ cov.divergence J x • vol x) = fun x ↦
        (metricInner (h x) (cov.hessian (trivial I M ℝ) φ x) -
          cov.divergence (gradient I φ) x * metricTrace (h x)) • vol x := by
    funext x
    ext b
    simp only [Pi.sub_apply, hdivJ, Module.Density.sub_apply, Module.Density.smul_apply,
      smul_eq_mul]
    ring
  rw [hR, hJ0, sub_zero] at h1
  exact ⟨h1.1, h1.2.symm⟩

end CovariantDerivative.IsPseudoLeviCivitaConnection
