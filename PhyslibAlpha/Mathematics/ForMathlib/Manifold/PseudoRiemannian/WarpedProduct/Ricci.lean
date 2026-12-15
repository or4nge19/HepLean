/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.Curvature
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Scalar

/-!
# Ricci and scalar curvature of a warped product

On a warped product `B ×_f F` (`PseudoRiemannian.IsWarpedProduct`) with `d = dim F`, for every
Levi-Civita connection (O'Neill, Corollary 7.43),
* `Ric(X, Y) = Ric^B(X, Y) - (d / f) H^f(X, Y)` on horizontal vectors;
* `Ric(X, V) = Ric(V, X) = 0`;
* `Ric(V, W) = Ric^F(V, W) - ⟪V, W⟫ f^#`, `f^# = Δf / f + (d - 1) ⟪grad f, grad f⟫ / f²`, on
  vertical vectors, with the warped pairing `⟪V, W⟫`;
* `scal = scal^B - 2 d Δf / f + scal^F / f² - d (d - 1) ⟪grad f, grad f⟫ / f²`.

## i. Overview

Here `H^f` is the covariant Hessian (`CovariantDerivative.hessian`) and `Δ` the Laplacian
(`PseudoRiemannian.laplacian`) of the base.

**Implementation notes**

Ricci curvature is the trace of `w ↦ R(w, u) v` (`CovariantDerivative.ricci_apply`), the same in
the library's and O'Neill's curvature conventions. The trace splits into horizontal and vertical
blocks (`PseudoRiemannian.trace_tangentSpace_prod`), which O'Neill 7.42 evaluates; raising an
index splits in the same way (`IsWarpedProduct.mfderiv_fst_sharpL`, `mfderiv_snd_sharpL`), which
gives the scalar curvature. O'Neill assumes `d > 1` and takes `f` and the metrics smooth; here `d`
and the signatures are arbitrary, the metrics are `C¹`, and `f` need only be `C²` at the base
point.

## ii. Key results

In `PseudoRiemannian.IsWarpedProduct`:
* `ricci_inlT_inlT`, `ricci_inlT_inrT`, `ricci_inrT_inlT`, `ricci_inrT_inrT`: O'Neill 7.43;
  `ricci_apply_eq` on arbitrary vectors.
* `scalarCurvature_eq`: the scalar curvature of a warped product.

## iii. Table of contents

- A. Ricci and scalar curvature of a warped product

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Corollary 7.43.
-/

/-!
## A. Ricci and scalar curvature of a warped product
-/
open Bundle NormedSpace VectorField FiberBundle Filter CovariantDerivative
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian.IsWarpedProduct

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB 2 B]
  [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [T2Space F] [IsManifold IF 2 F]
  [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffVectorBundle 2 (EB × EF) (TangentSpace (IB.prod IF) : B × F → Type _) (IB.prod IF)]
  [∀ b : B, PseudoInnerProductSpace ℝ (TangentSpace IB b)]
  [∀ p : F, PseudoInnerProductSpace ℝ (TangentSpace IF p)]
  [∀ x : B × F, PseudoInnerProductSpace ℝ (TangentSpace (IB.prod IF) x)]
  [IsContMDiffPseudoRiemannianBundle IB 1 EB (TangentSpace IB : B → Type _)]
  [IsContMDiffPseudoRiemannianBundle IF 1 EF (TangentSpace IF : F → Type _)]
  [IsContMDiffPseudoRiemannianBundle (IB.prod IF) 1 (EB × EF)
    (TangentSpace (IB.prod IF) : B × F → Type _)]
  {f : B → ℝ} (hW : IsWarpedProduct IB IF F f)
  {cov : CovariantDerivative (IB.prod IF) (EB × EF) (TangentSpace (IB.prod IF) : B × F → Type _)}
  {covB : CovariantDerivative IB EB (TangentSpace IB : B → Type _)}
  {covF : CovariantDerivative IF EF (TangentSpace IF : F → Type _)}
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative covB 1]
  [ContMDiffCovariantDerivative covF 1]
  (hcov : cov.IsPseudoLeviCivitaConnection) (hcovB : covB.IsPseudoLeviCivitaConnection)
  (hcovF : covF.IsPseudoLeviCivitaConnection)

include hW hcov hcovB hcovF

public section

variable {x : B × F}

omit [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffCovariantDerivative covF 1] in
/-- `Ric(X, Y) = Ric^B(X, Y) - (d / f) H^f(X, Y)` with `d = dim F`
(O'Neill, Corollary 7.43 (1)). -/
lemma ricci_inlT_inlT (hf : CMDiffAt 2 f x.1) (a b : TangentSpace IB x.1) :
    cov.ricci x (inlT IB IF x a) (inlT IB IF x b) =
      covB.ricci x.1 a b -
        (Module.finrank ℝ EF / f x.1) * (covB.hessian (trivial IB B ℝ) f x.1 a b : ℝ) := by
  suffices H : ∀ T : TangentSpace (IB.prod IF) x →ₗ[ℝ] TangentSpace (IB.prod IF) x,
      (∀ w, T w = cov.curvatureTensor x w (inlT IB IF x a) (inlT IB IF x b)) →
      LinearMap.trace ℝ _ T = covB.ricci x.1 a b -
        (Module.finrank ℝ EF / f x.1) * (covB.hessian (trivial IB B ℝ) f x.1 a b : ℝ) by
    rw [ricci_apply]
    exact H _ fun _ ↦ rfl
  intro T hT
  rw [trace_tangentSpace_prod]
  have e₁ : LinearMap.trace ℝ (TangentSpace IB x.1)
      ((mfderiv (IB.prod IF) IB Prod.fst x).toLinearMap ∘ₗ T ∘ₗ (inlT IB IF x).toLinearMap) =
      covB.ricci x.1 a b := by
    rw [ricci_apply]
    congr 1
    ext c
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hT, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [hW.curvatureTensor_inlT_inlT_inlT hcov hcovB hcovF hf, mfderiv_fst_inlT]
  have e₂ : (mfderiv (IB.prod IF) IF Prod.snd x).toLinearMap ∘ₗ T ∘ₗ (inrT IB IF x).toLinearMap =
      (-((covB.hessian (trivial IB B ℝ) f x.1 a b : ℝ) / f x.1)) • LinearMap.id := by
    ext z
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hT, LinearMap.smul_apply,
      LinearMap.id_apply]
    rw [hW.curvatureTensor_inrT_inlT_inlT hcov hcovB hcovF hf, map_smul, mfderiv_snd_inrT]
  rw [e₁, e₂, map_smul, LinearMap.trace_id, smul_eq_mul]
  change _ + _ * (Module.finrank ℝ EF : ℝ) = _
  ring

omit [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  [ContMDiffCovariantDerivative covB 1] in
/-- `Ric(X, V) = 0` (O'Neill, Corollary 7.43 (2)). -/
lemma ricci_inlT_inrT (hf : CMDiffAt 2 f x.1) (a : TangentSpace IB x.1)
    (v : TangentSpace IF x.2) :
    cov.ricci x (inlT IB IF x a) (inrT IB IF x v) = 0 := by
  suffices H : ∀ T : TangentSpace (IB.prod IF) x →ₗ[ℝ] TangentSpace (IB.prod IF) x,
      (∀ w, T w = cov.curvatureTensor x w (inlT IB IF x a) (inrT IB IF x v)) →
      LinearMap.trace ℝ _ T = 0 by
    rw [ricci_apply]
    exact H _ fun _ ↦ rfl
  intro T hT
  rw [trace_tangentSpace_prod]
  have e₁ : (mfderiv (IB.prod IF) IB Prod.fst x).toLinearMap ∘ₗ T ∘ₗ (inlT IB IF x).toLinearMap =
      0 := by
    ext c
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hT, LinearMap.zero_apply]
    rw [hW.curvatureTensor_inlT_inlT_inrT hcov hcovB hcovF hf, map_zero]
  have e₂ : (mfderiv (IB.prod IF) IF Prod.snd x).toLinearMap ∘ₗ T ∘ₗ (inrT IB IF x).toLinearMap =
      0 := by
    ext z
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hT, LinearMap.zero_apply]
    rw [cov.curvatureTensor_swap, neg_apply, hW.curvatureTensor_inlT_inrT_inrT hcov hcovB hcovF hf,
      map_neg, map_smul, mfderiv_snd_inlT, smul_zero, neg_zero]
  rw [e₁, e₂, map_zero, map_zero, add_zero]

omit [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffCovariantDerivative covF 1] in
/-- `Ric(V, X) = 0` (O'Neill, Corollary 7.43 (2)). -/
lemma ricci_inrT_inlT (hf : CMDiffAt 2 f x.1) (v : TangentSpace IF x.2)
    (a : TangentSpace IB x.1) :
    cov.ricci x (inrT IB IF x v) (inlT IB IF x a) = 0 := by
  suffices H : ∀ T : TangentSpace (IB.prod IF) x →ₗ[ℝ] TangentSpace (IB.prod IF) x,
      (∀ w, T w = cov.curvatureTensor x w (inrT IB IF x v) (inlT IB IF x a)) →
      LinearMap.trace ℝ _ T = 0 by
    rw [ricci_apply]
    exact H _ fun _ ↦ rfl
  intro T hT
  rw [trace_tangentSpace_prod]
  have e₁ : (mfderiv (IB.prod IF) IB Prod.fst x).toLinearMap ∘ₗ T ∘ₗ (inlT IB IF x).toLinearMap =
      0 := by
    ext c
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hT, LinearMap.zero_apply]
    rw [cov.curvatureTensor_swap, neg_apply, hW.curvatureTensor_inrT_inlT_inlT hcov hcovB hcovF hf,
      map_neg, map_smul, mfderiv_fst_inrT, smul_zero, neg_zero]
  have e₂ : (mfderiv (IB.prod IF) IF Prod.snd x).toLinearMap ∘ₗ T ∘ₗ (inrT IB IF x).toLinearMap =
      0 := by
    ext z
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hT, LinearMap.zero_apply]
    rw [hW.curvatureTensor_inrT_inrT_inlT hcov hcovB hcovF hf, map_zero]
  rw [e₁, e₂, map_zero, map_zero, add_zero]

omit [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  [ContMDiffCovariantDerivative covB 1] in
/-- `Ric(V, W) = Ric^F(V, W) - ⟪V, W⟫ f^#` (O'Neill, Corollary 7.43 (3)), with
`f^# = Δf / f + (d - 1) ⟪grad f, grad f⟫ / f²`, `d = dim F`, the warped pairing `⟪V, W⟫`, and
`Δ` the Laplacian (`PseudoRiemannian.laplacian`) of the base. -/
lemma ricci_inrT_inrT (hf : CMDiffAt 2 f x.1) (v w : TangentSpace IF x.2) :
    cov.ricci x (inrT IB IF x v) (inrT IB IF x w) =
      covF.ricci x.2 v w - pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x w) *
        (laplacian IB f x.1 / f x.1 + (Module.finrank ℝ EF - 1) *
          pseudoInner ℝ (gradient IB f x.1) (gradient IB f x.1) / f x.1 ^ 2) := by
  suffices H : ∀ T : TangentSpace (IB.prod IF) x →ₗ[ℝ] TangentSpace (IB.prod IF) x,
      (∀ u, T u = cov.curvatureTensor x u (inrT IB IF x v) (inrT IB IF x w)) →
      LinearMap.trace ℝ _ T = covF.ricci x.2 v w - pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x w) *
        (laplacian IB f x.1 / f x.1 + (Module.finrank ℝ EF - 1) *
          pseudoInner ℝ (gradient IB f x.1) (gradient IB f x.1) / f x.1 ^ 2) by
    rw [ricci_apply]
    exact H _ fun _ ↦ rfl
  intro T hT
  have hf0 := hW.ne_zero x.1
  set g := pseudoInner ℝ (gradient IB f x.1) (gradient IB f x.1)
  set c := pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x w)
  rw [trace_tangentSpace_prod]
  have e₁ : (mfderiv (IB.prod IF) IB Prod.fst x).toLinearMap ∘ₗ T ∘ₗ (inlT IB IF x).toLinearMap =
      (-(c / f x.1)) • (covB (gradient IB f) x.1).toLinearMap := by
    ext a
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hT, LinearMap.smul_apply]
    rw [hW.curvatureTensor_inlT_inrT_inrT hcov hcovB hcovF hf, map_smul, mfderiv_fst_inlT]
  have e₂ : LinearMap.trace ℝ (TangentSpace IF x.2)
      ((mfderiv (IB.prod IF) IF Prod.snd x).toLinearMap ∘ₗ T ∘ₗ (inrT IB IF x).toLinearMap +
        (g / f x.1 ^ 2 * c) • LinearMap.id -
        (g / f x.1 ^ 2 * f x.1 ^ 2) •
          (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) w).toLinearMap.smulRight v) =
      covF.ricci x.2 v w := by
    rw [ricci_apply]
    congr 1
    ext z
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, hT, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, LinearMap.coe_mk, AddHom.coe_mk,
      PseudoInnerProductSpace.pseudoInnerSL_apply]
    rw [hW.curvatureTensor_inrT_inrT_inrT hcov hcovB hcovF hf, map_sub, map_smul, map_sub,
      map_smul, map_smul, mfderiv_snd_inrT, mfderiv_snd_inrT, mfderiv_snd_inrT,
      hW.inner_inrT_inrT x z w, real_pseudoInner_comm w z]
    module
  rw [map_sub, map_add, map_smul, map_smul, LinearMap.trace_id,
    LinearMap.trace_smulRight] at e₂
  rw [e₁, map_smul, ← divergence_apply, smul_eq_mul,
    hcovB.divergence_gradient_eq_laplacian hf.mdifferentiableAt_gradient]
  simp only [ContinuousLinearMap.coe_coe, PseudoInnerProductSpace.pseudoInnerSL_apply,
    smul_eq_mul] at e₂
  have hfin : (Module.finrank ℝ (TangentSpace IF x.2) : ℝ) = Module.finrank ℝ EF := rfl
  rw [hfin, real_pseudoInner_comm v w] at e₂
  have hc : c = f x.1 ^ 2 * pseudoInner ℝ v w := hW.inner_inrT_inrT x v w
  linear_combination e₂ - g / f x.1 ^ 2 * hc

/-- O'Neill's Corollary 7.43 on arbitrary vectors: the Ricci curvature of `B ×_f F` evaluated on
the horizontal and vertical parts `dπ_B u`, `dπ_F u` of `u` and `v`. -/
lemma ricci_apply_eq (hf : CMDiffAt 2 f x.1) (u v : TangentSpace (IB.prod IF) x) :
    cov.ricci x u v =
      covB.ricci x.1 (mfderiv (IB.prod IF) IB Prod.fst x u)
          (mfderiv (IB.prod IF) IB Prod.fst x v) -
        (Module.finrank ℝ EF / f x.1) * (covB.hessian (trivial IB B ℝ) f x.1
          (mfderiv (IB.prod IF) IB Prod.fst x u) (mfderiv (IB.prod IF) IB Prod.fst x v) : ℝ) +
      (covF.ricci x.2 (mfderiv (IB.prod IF) IF Prod.snd x u)
          (mfderiv (IB.prod IF) IF Prod.snd x v) -
        pseudoInner ℝ (inrT IB IF x (mfderiv (IB.prod IF) IF Prod.snd x u))
            (inrT IB IF x (mfderiv (IB.prod IF) IF Prod.snd x v)) *
          (laplacian IB f x.1 / f x.1 + (Module.finrank ℝ EF - 1) *
            pseudoInner ℝ (gradient IB f x.1) (gradient IB f x.1) / f x.1 ^ 2)) := by
  conv_lhs => rw [← inlT_add_inrT x u, ← inlT_add_inrT x v]
  simp only [map_add, add_apply]
  rw [hW.ricci_inlT_inlT hcov hcovB hcovF hf,
    hW.ricci_inlT_inrT hcov hcovB hcovF hf, hW.ricci_inrT_inlT hcov hcovB hcovF hf,
    hW.ricci_inrT_inrT hcov hcovB hcovF hf]
  ring

/-- The scalar curvature of a warped product, the metric trace of O'Neill's Corollary 7.43:
`scal = scal^B - 2 d Δf / f + scal^F / f² - d (d - 1) ⟪grad f, grad f⟫ / f²`, `d = dim F`. -/
lemma scalarCurvature_eq (hf : CMDiffAt 2 f x.1) :
    cov.scalarCurvature x =
      covB.scalarCurvature x.1 - 2 * Module.finrank ℝ EF * laplacian IB f x.1 / f x.1 +
        covF.scalarCurvature x.2 / f x.1 ^ 2 -
        Module.finrank ℝ EF * (Module.finrank ℝ EF - 1) *
          pseudoInner ℝ (gradient IB f x.1) (gradient IB f x.1) / f x.1 ^ 2 := by
  have hf0 := hW.ne_zero x.1
  set d : ℝ := (Module.finrank ℝ EF : ℝ)
  set g := pseudoInner ℝ (gradient IB f x.1) (gradient IB f x.1)
  set c := laplacian IB f x.1 / f x.1 + (d - 1) * g / f x.1 ^ 2
  rw [scalarCurvature, trace_tangentSpace_prod]
  have eB : (mfderiv (IB.prod IF) IB Prod.fst x).toLinearMap ∘ₗ
      ((PseudoInnerProductSpace.sharpL (TangentSpace (IB.prod IF) x)) ∘L
        cov.ricci x).toLinearMap ∘ₗ (inlT IB IF x).toLinearMap =
      ((PseudoInnerProductSpace.sharpL (TangentSpace IB x.1)) ∘L covB.ricci x.1).toLinearMap -
        (d / f x.1) • (covB (gradient IB f) x.1).toLinearMap := by
    ext a
    have hR : (cov.ricci x (inlT IB IF x a)).comp (inlT IB IF x) =
        covB.ricci x.1 a - (d / f x.1) •
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (covB (gradient IB f) x.1 a) := by
      ext b
      rw [ContinuousLinearMap.comp_apply, hW.ricci_inlT_inlT hcov hcovB hcovF hf,
        hcovB.isPseudoMetricCompatible.hessian_eq_inner_cov_gradient hf, sub_apply, smul_apply,
        PseudoInnerProductSpace.pseudoInnerSL_apply, smul_eq_mul]
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.smul_apply]
    rw [hW.mfderiv_fst_sharpL, hR, map_sub, map_smul, PseudoInnerProductSpace.sharpL_pseudoInnerSL]
  have eF : (mfderiv (IB.prod IF) IF Prod.snd x).toLinearMap ∘ₗ
      ((PseudoInnerProductSpace.sharpL (TangentSpace (IB.prod IF) x)) ∘L
        cov.ricci x).toLinearMap ∘ₗ (inrT IB IF x).toLinearMap =
      (f x.1 ^ 2)⁻¹ •
          ((PseudoInnerProductSpace.sharpL (TangentSpace IF x.2)) ∘L covF.ricci x.2).toLinearMap -
        c • LinearMap.id := by
    ext z
    have hR : (cov.ricci x (inrT IB IF x z)).comp (inrT IB IF x) =
        covF.ricci x.2 z - (f x.1 ^ 2 * c) • PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) z := by
      ext w
      rw [ContinuousLinearMap.comp_apply, hW.ricci_inrT_inrT hcov hcovB hcovF hf,
        hW.inner_inrT_inrT, sub_apply, smul_apply, PseudoInnerProductSpace.pseudoInnerSL_apply,
        smul_eq_mul]
      ring
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hW.mfderiv_snd_sharpL, hR, map_sub, map_smul, PseudoInnerProductSpace.sharpL_pseudoInnerSL,
      smul_sub, smul_smul, inv_mul_cancel_left₀ (pow_ne_zero 2 hf0)]
  rw [eB, eF, map_sub, map_smul, map_sub, map_smul, map_smul, LinearMap.trace_id,
    ← divergence_apply, hcovB.divergence_gradient_eq_laplacian hf.mdifferentiableAt_gradient]
  change covB.scalarCurvature x.1 - _ + ((f x.1 ^ 2)⁻¹ • covF.scalarCurvature x.2 - c • d) = _
  simp only [smul_eq_mul, c]
  field_simp
  ring

end

end PseudoRiemannian.IsWarpedProduct
