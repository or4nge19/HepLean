/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.LeviCivita
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hessian
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Tensor
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian.Function

/-!
# The curvature of a warped product

On a warped product `B ×_f F` (`PseudoRiemannian.IsWarpedProduct`), the curvature tensor of every
Levi-Civita connection is expressed through the curvatures of `B` and `F`, the Hessian `H^f` of the
warping function and its gradient (O'Neill, Proposition 7.42). For `a, b, c` tangent to `B` and
`u, v, w` tangent to `F` at `x`, lifted by `inlT` and `inrT`,
* `R(a, b) c` is the lift of `R^B(a, b) c`;
* `R(v, a) b = -(H^f(a, b) / f) v`;
* `R(a, b) v = 0` and `R(v, w) a = 0`;
* `R(a, v) w = -(⟪v, w⟫ / f) ∇^B_a (grad f)`;
* `R(u, v) w = (R^F(u, v) w)~ - (⟪grad f, grad f⟫ / f²) (⟪v, w⟫ u - ⟪u, w⟫ v)`,

## i. Overview

with the warped pairing `⟪v, w⟫ = f² ⟪v, w⟫_F` of vertical vectors. By trilinearity and
antisymmetry these determine the curvature tensor.

**Conventions**

The curvature is `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]` (`CovariantDerivative.curvature_apply`),
the negative of O'Neill's `R_{XY} = ∇_[X, Y] - [∇_X, ∇_Y]` (O'Neill, Lemma 3.35 and Remark 3.55),
so each identity above is O'Neill's with both curvature tensors negated. Ricci and scalar curvature
are the same in both conventions.

**Implementation notes**

The proofs evaluate the curvature tensor on lifts of local extensions of the given vectors
(`CovariantDerivative.curvatureTensor_apply`), compute the inner covariant derivatives as fields
near `x` by O'Neill 7.35 (`PseudoRiemannian.IsWarpedProduct.cov_liftB_add_liftF`), and
differentiate once more with the Leibniz rule. The remaining terms cancel by the derivation
identity of the Lie bracket (`VectorField.mvfderiv_mlieBracket`), by metric compatibility and
vanishing torsion of the fibre connection, and by `f ≠ 0`. O'Neill takes the warping function and
the metrics smooth; here the metrics are `C¹` and `f` need only be `C²` at the base point.

## ii. Key results

In `PseudoRiemannian.IsWarpedProduct`, for Levi-Civita connections `cov`, `covB`, `covF` of
`B × F`, `B` and `F` of class `C¹`:
* `curvatureTensor_inlT_inlT_inlT`: O'Neill 7.42 (1).
* `curvatureTensor_inrT_inlT_inlT`: O'Neill 7.42 (2).
* `curvatureTensor_inlT_inlT_inrT`, `curvatureTensor_inrT_inrT_inlT`: O'Neill 7.42 (3).
* `curvatureTensor_inlT_inrT_inrT`: O'Neill 7.42 (4).
* `curvatureTensor_inrT_inrT_inrT`: O'Neill 7.42 (5).

## iii. Table of contents

- A. The curvature of a warped product

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 7.42; Lemma 3.35 and Remark 3.55 (the curvature sign).
-/

/-!
## A. The curvature of a warped product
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
/-- On horizontal vectors the curvature is the lift of the curvature of the base (O'Neill,
Proposition 7.42 (1)). -/
lemma curvatureTensor_inlT_inlT_inlT (hf : CMDiffAt 2 f x.1) (a b c : TangentSpace IB x.1) :
    cov.curvatureTensor x (inlT IB IF x a) (inlT IB IF x b) (inlT IB IF x c) =
      inlT IB IF x (covB.curvatureTensor x.1 a b c) := by
  have hX : CMDiffAt 2 (T% (extend EB a)) x.1 := contMDiffAt_extend IB EB a
  have hY : CMDiffAt 2 (T% (extend EB b)) x.1 := contMDiffAt_extend IB EB b
  have hZ : CMDiffAt 2 (T% (extend EB c)) x.1 := contMDiffAt_extend IB EB c
  set X : Π b : B, TangentSpace IB b := extend EB a
  set Y : Π b : B, TangentSpace IB b := extend EB b
  set Z : Π b : B, TangentSpace IB b := extend EB c
  have hX1 := hX.mdifferentiableAt two_ne_zero
  have hY1 := hY.mdifferentiableAt two_ne_zero
  have hZ1 := hZ.mdifferentiableAt two_ne_zero
  have hevB : ∀ᶠ b' in 𝓝 x.1, MDiffAt f b' ∧ MDiffAt (T% Z) b' :=
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hf).and
      ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hZ)).mono
      fun b' h ↦ ⟨h.1.mdifferentiableAt two_ne_zero, h.2.mdifferentiableAt two_ne_zero⟩
  have hev : ∀ᶠ y in 𝓝 x, MDiffAt f y.1 ∧ MDiffAt (T% Z) y.1 :=
    (continuous_fst.tendsto x).eventually hevB
  have hf1 : MDiffAt f x.1 := hf.mdifferentiableAt two_ne_zero
  -- the lifted fields and the fields `∇_Y Z`, `∇_X Z` of the base
  have hNY : MDiffAt (T% (fun b' ↦ covB Z b' (Y b'))) x.1 := covB.mdifferentiableAt_apply hZ hY1
  have hNX : MDiffAt (T% (fun b' ↦ covB Z b' (X b'))) x.1 := covB.mdifferentiableAt_apply hZ hX1
  have e₁ : (fun y ↦ cov (liftB IB IF Z) y (liftB IB IF Y y)) =ᶠ[𝓝 x]
      liftB IB IF (fun b' ↦ covB Z b' (Y b')) := by
    filter_upwards [hev] with y hy
    exact hW.cov_liftB_inlT hcov hcovB hcovF hy.1 hy.2 (Y y.1)
  have e₂ : (fun y ↦ cov (liftB IB IF Z) y (liftB IB IF X y)) =ᶠ[𝓝 x]
      liftB IB IF (fun b' ↦ covB Z b' (X b')) := by
    filter_upwards [hev] with y hy
    exact hW.cov_liftB_inlT hcov hcovB hcovF hy.1 hy.2 (X y.1)
  have hZ' := contMDiffAt_liftB (IF := IF) (F := F) (x := x) hZ
  rw [← extend_apply_self (F := EB) a, ← extend_apply_self (F := EB) b,
    ← extend_apply_self (F := EB) c]
  change cov.curvatureTensor x (liftB IB IF X x) (liftB IB IF Y x) (liftB IB IF Z x) =
    inlT IB IF x (covB.curvatureTensor x.1 (X x.1) (Y x.1) (Z x.1))
  rw [cov.curvatureTensor_apply (mdifferentiableAt_liftB hX1) (mdifferentiableAt_liftB hY1) hZ',
    covB.curvatureTensor_apply hX1 hY1 hZ, curvature_apply, curvature_apply,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply hZ' (mdifferentiableAt_liftB hY1))
      (mdifferentiableAt_liftB hNY) univ_mem e₁,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply hZ' (mdifferentiableAt_liftB hX1))
      (mdifferentiableAt_liftB hNX) univ_mem e₂,
    mlieBracket_liftB_liftB hX1 hY1]
  simp only [liftB_apply]
  rw [hW.cov_liftB_inlT hcov hcovB hcovF hf1 hNY, hW.cov_liftB_inlT hcov hcovB hcovF hf1 hNX,
    hW.cov_liftB_inlT hcov hcovB hcovF hf1 hZ1, map_sub, map_sub]

omit [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  [ContMDiffCovariantDerivative covB 1] [ContMDiffCovariantDerivative covF 1] in
/-- `R(X, Y) V = 0` (O'Neill, Proposition 7.42 (3)). The derivatives of the coefficients
`Y f / f` and `X f / f` cancel against the bracket term by the derivation identity of the Lie
bracket. -/
lemma curvatureTensor_inlT_inlT_inrT (hf : CMDiffAt 2 f x.1) (a b : TangentSpace IB x.1)
    (v : TangentSpace IF x.2) :
    cov.curvatureTensor x (inlT IB IF x a) (inlT IB IF x b) (inrT IB IF x v) = 0 := by
  have hX : CMDiffAt 2 (T% (extend EB a)) x.1 := contMDiffAt_extend IB EB a
  have hY : CMDiffAt 2 (T% (extend EB b)) x.1 := contMDiffAt_extend IB EB b
  have hV : CMDiffAt 2 (T% (extend EF v)) x.2 := contMDiffAt_extend IF EF v
  set X : Π b : B, TangentSpace IB b := extend EB a
  set Y : Π b : B, TangentSpace IB b := extend EB b
  set V : Π p : F, TangentSpace IF p := extend EF v
  have hX1 := hX.mdifferentiableAt two_ne_zero
  have hY1 := hY.mdifferentiableAt two_ne_zero
  have hV1 := hV.mdifferentiableAt two_ne_zero
  have hf1 : MDiffAt f x.1 := hf.mdifferentiableAt two_ne_zero
  have hf0 := hW.ne_zero x.1
  have hev : ∀ᶠ y in 𝓝 x, MDiffAt f y.1 ∧ MDiffAt (T% V) y.2 :=
    ((continuous_fst.tendsto x).eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hf)).and
    ((continuous_snd.tendsto x).eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hV)) |>.mono
      fun y h ↦ ⟨h.1.mdifferentiableAt two_ne_zero, h.2.mdifferentiableAt two_ne_zero⟩
  -- the coefficients `Y f / f` and `X f / f` and their derivatives
  set φY : B → ℝ := fun b' ↦ mvfderiv IB f b' (Y b') / f b'
  set φX : B → ℝ := fun b' ↦ mvfderiv IB f b' (X b') / f b'
  have hgY := hf.mdifferentiableAt_mvfderiv hY1
  have hgX := hf.mdifferentiableAt_mvfderiv hX1
  have hφY : MDiffAt φY x.1 := hgY.div hf1 hf0
  have hφX : MDiffAt φX x.1 := hgX.div hf1 hf0
  have hφY' : MDiffAt (fun y : B × F ↦ φY y.1) x := hφY.comp x mdifferentiableAt_fst
  have hφX' : MDiffAt (fun y : B × F ↦ φX y.1) x := hφX.comp x mdifferentiableAt_fst
  have hV' := contMDiffAt_liftF (IB := IB) (B := B) (x := x) hV
  have hV'1 := mdifferentiableAt_liftF (IB := IB) (B := B) (x := x) hV1
  have e₁ : (fun y ↦ cov (liftF IB IF V) y (liftB IB IF Y y)) =ᶠ[𝓝 x]
      (fun y : B × F ↦ φY y.1) • liftF IB IF V := by
    filter_upwards [hev] with y hy
    exact hW.cov_liftF_inlT hcov hcovB hcovF hy.1 hy.2 (Y y.1)
  have e₂ : (fun y ↦ cov (liftF IB IF V) y (liftB IB IF X y)) =ᶠ[𝓝 x]
      (fun y : B × F ↦ φX y.1) • liftF IB IF V := by
    filter_upwards [hev] with y hy
    exact hW.cov_liftF_inlT hcov hcovB hcovF hy.1 hy.2 (X y.1)
  rw [← extend_apply_self (F := EB) a, ← extend_apply_self (F := EB) b,
    ← extend_apply_self (F := EF) v]
  change cov.curvatureTensor x (liftB IB IF X x) (liftB IB IF Y x) (liftF IB IF V x) = 0
  rw [cov.curvatureTensor_apply (mdifferentiableAt_liftB hX1) (mdifferentiableAt_liftB hY1) hV',
    curvature_apply,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply hV' (mdifferentiableAt_liftB hY1))
      (hφY'.smul_section hV'1) univ_mem e₁,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply hV' (mdifferentiableAt_liftB hX1))
      (hφX'.smul_section hV'1) univ_mem e₂,
    cov.isCovariantDerivativeOnUniv.leibniz hV'1 hφY',
    cov.isCovariantDerivativeOnUniv.leibniz hV'1 hφX', mlieBracket_liftB_liftB hX1 hY1]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, liftB_apply,
    mvfderiv_comp_fst, mfderiv_fst_inlT]
  rw [hW.cov_liftF_inlT hcov hcovB hcovF hf1 hV1, hW.cov_liftF_inlT hcov hcovB hcovF hf1 hV1,
    hW.cov_liftF_inlT hcov hcovB hcovF hf1 hV1, hW.mvfderiv_div_apply hgY hf1,
    hW.mvfderiv_div_apply hgX hf1, liftF_apply, VectorField.mvfderiv_mlieBracket hf hX1 hY1]
  simp only [φY, φX]
  module

omit [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffCovariantDerivative covF 1] in
/-- `R(V, X) Y = -(H^f(X, Y) / f) V`, with `H^f` the Hessian of the warping function on the base
(O'Neill, Proposition 7.42 (2)). -/
lemma curvatureTensor_inrT_inlT_inlT (hf : CMDiffAt 2 f x.1) (v : TangentSpace IF x.2)
    (a b : TangentSpace IB x.1) :
    cov.curvatureTensor x (inrT IB IF x v) (inlT IB IF x a) (inlT IB IF x b) =
      -((covB.hessian (trivial IB B ℝ) f x.1 a b : ℝ) / f x.1) • inrT IB IF x v := by
  have hX : CMDiffAt 2 (T% (extend EB a)) x.1 := contMDiffAt_extend IB EB a
  have hY : CMDiffAt 2 (T% (extend EB b)) x.1 := contMDiffAt_extend IB EB b
  have hV : CMDiffAt 2 (T% (extend EF v)) x.2 := contMDiffAt_extend IF EF v
  set X : Π b : B, TangentSpace IB b := extend EB a
  set Y : Π b : B, TangentSpace IB b := extend EB b
  set V : Π p : F, TangentSpace IF p := extend EF v
  have hX1 := hX.mdifferentiableAt two_ne_zero
  have hY1 := hY.mdifferentiableAt two_ne_zero
  have hV1 := hV.mdifferentiableAt two_ne_zero
  have hf1 : MDiffAt f x.1 := hf.mdifferentiableAt two_ne_zero
  have hf0 := hW.ne_zero x.1
  have hevB : ∀ᶠ b' in 𝓝 x.1, MDiffAt f b' ∧ MDiffAt (T% Y) b' :=
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hf).and
      ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hY)).mono
      fun b' h ↦ ⟨h.1.mdifferentiableAt two_ne_zero, h.2.mdifferentiableAt two_ne_zero⟩
  have hev : ∀ᶠ y in 𝓝 x, MDiffAt f y.1 ∧ MDiffAt (T% Y) y.1 :=
    (continuous_fst.tendsto x).eventually hevB
  set φY : B → ℝ := fun b' ↦ mvfderiv IB f b' (Y b') / f b'
  have hgY := hf.mdifferentiableAt_mvfderiv hY1
  have hφY' : MDiffAt (fun y : B × F ↦ φY y.1) x :=
    (hgY.div hf1 hf0).comp x mdifferentiableAt_fst
  have hY' := contMDiffAt_liftB (IF := IF) (F := F) (x := x) hY
  have hV'1 := mdifferentiableAt_liftF (IB := IB) (B := B) (x := x) hV1
  have hN : MDiffAt (T% (fun b' ↦ covB Y b' (X b'))) x.1 := covB.mdifferentiableAt_apply hY hX1
  have e₁ : (fun y ↦ cov (liftB IB IF Y) y (liftB IB IF X y)) =ᶠ[𝓝 x]
      liftB IB IF (fun b' ↦ covB Y b' (X b')) := by
    filter_upwards [hev] with y hy
    exact hW.cov_liftB_inlT hcov hcovB hcovF hy.1 hy.2 (X y.1)
  have e₂ : (fun y ↦ cov (liftB IB IF Y) y (liftF IB IF V y)) =ᶠ[𝓝 x]
      (fun y : B × F ↦ φY y.1) • liftF IB IF V := by
    filter_upwards [hev] with y hy
    exact hW.cov_liftB_inrT hcov hcovB hcovF hy.1 hy.2 (V y.2)
  rw [← extend_apply_self (F := EB) a, ← extend_apply_self (F := EB) b,
    ← extend_apply_self (F := EF) v]
  change cov.curvatureTensor x (liftF IB IF V x) (liftB IB IF X x) (liftB IB IF Y x) =
    -((covB.hessian (trivial IB B ℝ) f x.1 (X x.1) (Y x.1) : ℝ) / f x.1) •
      inrT IB IF x (V x.2)
  rw [cov.curvatureTensor_apply hV'1 (mdifferentiableAt_liftB hX1) hY', curvature_apply,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply hY' (mdifferentiableAt_liftB hX1))
      (mdifferentiableAt_liftB hN) univ_mem e₁,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply hY' hV'1) (hφY'.smul_section hV'1) univ_mem e₂,
    cov.isCovariantDerivativeOnUniv.leibniz hV'1 hφY', mlieBracket_liftF_liftB hV1 hX1,
    map_zero, sub_zero, covB.hessian_trivial_apply hf hY1]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, liftB_apply, liftF_apply,
    mvfderiv_comp_fst, mfderiv_fst_inlT]
  rw [hW.cov_liftB_inrT hcov hcovB hcovF hf1 hN, hW.cov_liftF_inlT hcov hcovB hcovF hf1 hV1,
    hW.mvfderiv_div_apply hgY hf1]
  simp only [φY]
  module

omit [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffCovariantDerivative covB 1] [ContMDiffCovariantDerivative covF 1] in
/-- `R(V, W) X = 0`, by the vanishing torsion of the fibre (O'Neill, Proposition 7.42 (3)). -/
lemma curvatureTensor_inrT_inrT_inlT (hf : CMDiffAt 2 f x.1) (v w : TangentSpace IF x.2)
    (a : TangentSpace IB x.1) :
    cov.curvatureTensor x (inrT IB IF x v) (inrT IB IF x w) (inlT IB IF x a) = 0 := by
  have hX : CMDiffAt 2 (T% (extend EB a)) x.1 := contMDiffAt_extend IB EB a
  have hV : CMDiffAt 2 (T% (extend EF v)) x.2 := contMDiffAt_extend IF EF v
  have hW' : CMDiffAt 2 (T% (extend EF w)) x.2 := contMDiffAt_extend IF EF w
  set X : Π b : B, TangentSpace IB b := extend EB a
  set V : Π p : F, TangentSpace IF p := extend EF v
  set W : Π p : F, TangentSpace IF p := extend EF w
  have hX1 := hX.mdifferentiableAt two_ne_zero
  have hV1 := hV.mdifferentiableAt two_ne_zero
  have hW1 := hW'.mdifferentiableAt two_ne_zero
  have hf1 : MDiffAt f x.1 := hf.mdifferentiableAt two_ne_zero
  have hf0 := hW.ne_zero x.1
  have hevB : ∀ᶠ b' in 𝓝 x.1, MDiffAt f b' ∧ MDiffAt (T% X) b' :=
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hf).and
      ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hX)).mono
      fun b' h ↦ ⟨h.1.mdifferentiableAt two_ne_zero, h.2.mdifferentiableAt two_ne_zero⟩
  have hev : ∀ᶠ y in 𝓝 x, MDiffAt f y.1 ∧ MDiffAt (T% X) y.1 :=
    (continuous_fst.tendsto x).eventually hevB
  set φX : B → ℝ := fun b' ↦ mvfderiv IB f b' (X b') / f b'
  have hgX := hf.mdifferentiableAt_mvfderiv hX1
  have hφX' : MDiffAt (fun y : B × F ↦ φX y.1) x :=
    (hgX.div hf1 hf0).comp x mdifferentiableAt_fst
  have hX' := contMDiffAt_liftB (IF := IF) (F := F) (x := x) hX
  have hV'1 := mdifferentiableAt_liftF (IB := IB) (B := B) (x := x) hV1
  have hW'1 := mdifferentiableAt_liftF (IB := IB) (B := B) (x := x) hW1
  have e₁ : (fun y ↦ cov (liftB IB IF X) y (liftF IB IF W y)) =ᶠ[𝓝 x]
      (fun y : B × F ↦ φX y.1) • liftF IB IF W := by
    filter_upwards [hev] with y hy
    exact hW.cov_liftB_inrT hcov hcovB hcovF hy.1 hy.2 (W y.2)
  have e₂ : (fun y ↦ cov (liftB IB IF X) y (liftF IB IF V y)) =ᶠ[𝓝 x]
      (fun y : B × F ↦ φX y.1) • liftF IB IF V := by
    filter_upwards [hev] with y hy
    exact hW.cov_liftB_inrT hcov hcovB hcovF hy.1 hy.2 (V y.2)
  have htor := covF.torsion_apply hV1 hW1
  rw [hcovF.torsion, Pi.zero_apply, zero_apply, zero_apply] at htor
  have hbr : mlieBracket IF V W x.2 = covF W x.2 (V x.2) - covF V x.2 (W x.2) :=
    (sub_eq_zero.mp htor.symm).symm
  rw [← extend_apply_self (F := EB) a, ← extend_apply_self (F := EF) v,
    ← extend_apply_self (F := EF) w]
  change cov.curvatureTensor x (liftF IB IF V x) (liftF IB IF W x) (liftB IB IF X x) = 0
  rw [cov.curvatureTensor_apply hV'1 hW'1 hX', curvature_apply,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply hX' hW'1) (hφX'.smul_section hW'1) univ_mem e₁,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply hX' hV'1) (hφX'.smul_section hV'1) univ_mem e₂,
    cov.isCovariantDerivativeOnUniv.leibniz hW'1 hφX',
    cov.isCovariantDerivativeOnUniv.leibniz hV'1 hφX', mlieBracket_liftF_liftF hV1 hW1]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, liftF_apply,
    mvfderiv_comp_fst, mfderiv_fst_inrT, map_zero, zero_smul, add_zero]
  rw [hW.cov_liftF_inrT' hcov hcovB hcovF hf1 hW1, hW.cov_liftF_inrT' hcov hcovB hcovF hf1 hV1,
    hW.cov_liftB_inrT hcov hcovB hcovF hf1 hX1, hbr, map_sub,
    real_pseudoInner_comm (V x.2) (W x.2)]
  module

omit [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  [ContMDiffCovariantDerivative covB 1] in
/-- `R(X, V) W = -(⟪V, W⟫ / f) ∇_X (grad f)`, with the warped pairing (O'Neill,
Proposition 7.42 (4)). -/
lemma curvatureTensor_inlT_inrT_inrT (hf : CMDiffAt 2 f x.1) (a : TangentSpace IB x.1)
    (v w : TangentSpace IF x.2) :
    cov.curvatureTensor x (inlT IB IF x a) (inrT IB IF x v) (inrT IB IF x w) =
      -(pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x w) / f x.1) •
        inlT IB IF x (covB (gradient IB f) x.1 a) := by
  have hX : CMDiffAt 2 (T% (extend EB a)) x.1 := contMDiffAt_extend IB EB a
  have hV : CMDiffAt 2 (T% (extend EF v)) x.2 := contMDiffAt_extend IF EF v
  have hW' : CMDiffAt 2 (T% (extend EF w)) x.2 := contMDiffAt_extend IF EF w
  set X : Π b : B, TangentSpace IB b := extend EB a
  set V : Π p : F, TangentSpace IF p := extend EF v
  set W : Π p : F, TangentSpace IF p := extend EF w
  have hX1 := hX.mdifferentiableAt two_ne_zero
  have hV1 := hV.mdifferentiableAt two_ne_zero
  have hW1 := hW'.mdifferentiableAt two_ne_zero
  have hf1 : MDiffAt f x.1 := hf.mdifferentiableAt two_ne_zero
  have hf0 := hW.ne_zero x.1
  have hfev : ∀ᶠ b' in 𝓝 x.1, MDiffAt f b' :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hf).mono
      fun b' h ↦ h.mdifferentiableAt two_ne_zero
  have hWev : ∀ᶠ p in 𝓝 x.2, MDiffAt (T% W) p :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hW').mono
      fun p h ↦ h.mdifferentiableAt two_ne_zero
  have hev : ∀ᶠ y in 𝓝 x, MDiffAt f y.1 ∧ MDiffAt (T% W) y.2 :=
    ((continuous_fst.tendsto x).eventually hfev).and ((continuous_snd.tendsto x).eventually hWev)
  set G : Π b : B, TangentSpace IB b := gradient IB f
  have hG : MDiffAt (T% G) x.1 := hf.mdifferentiableAt_gradient
  set N : Π p : F, TangentSpace IF p := fun p ↦ covF W p (V p)
  have hN : MDiffAt (T% N) x.2 := covF.mdifferentiableAt_apply hW' hV1
  set ψ : B × F → ℝ := fun y ↦ -(f y.1 * pseudoInner ℝ (V y.2) (W y.2))
  have hψ : MDiffAt ψ x :=
    ((hf1.comp x mdifferentiableAt_fst).mul
      ((hV1.pseudoInner_bundle hW1).comp x mdifferentiableAt_snd)).neg
  set φX : B → ℝ := fun b' ↦ mvfderiv IB f b' (X b') / f b'
  have hφX' : MDiffAt (fun y : B × F ↦ φX y.1) x :=
    ((hf.mdifferentiableAt_mvfderiv hX1).div hf1 hf0).comp x mdifferentiableAt_fst
  have hW'2 := contMDiffAt_liftF (IB := IB) (B := B) (x := x) hW'
  have hV'1 := mdifferentiableAt_liftF (IB := IB) (B := B) (x := x) hV1
  have hW'1 := mdifferentiableAt_liftF (IB := IB) (B := B) (x := x) hW1
  have hN' := mdifferentiableAt_liftF (IB := IB) (B := B) (x := x) hN
  have hG' := mdifferentiableAt_liftB (IF := IF) (F := F) (x := x) hG
  have e₁ : (fun y ↦ cov (liftF IB IF W) y (liftF IB IF V y)) =ᶠ[𝓝 x]
      liftF IB IF N + ψ • liftB IB IF G := by
    filter_upwards [hev] with y hy
    change _ = liftF IB IF N y + ψ y • liftB IB IF G y
    rw [liftF_apply V y, hW.cov_liftF_inrT' hcov hcovB hcovF hy.1 hy.2, sub_eq_add_neg,
      ← neg_smul]
    rfl
  have e₂ : (fun y ↦ cov (liftF IB IF W) y (liftB IB IF X y)) =ᶠ[𝓝 x]
      (fun y : B × F ↦ φX y.1) • liftF IB IF W := by
    filter_upwards [hev] with y hy
    exact hW.cov_liftF_inlT hcov hcovB hcovF hy.1 hy.2 (X y.1)
  have hdψ : mvfderiv (IB.prod IF) ψ x (inlT IB IF x (X x.1)) =
      -(mvfderiv IB f x.1 (X x.1) * pseudoInner ℝ (V x.2) (W x.2)) := by
    simp only [ψ]
    rw [mvfderiv_fun_neg, neg_apply,
      mvfderiv_comp_fst_mul_comp_snd (ψ := fun p ↦ pseudoInner ℝ (V p) (W p)) hf1
        (hV1.pseudoInner_bundle hW1), mfderiv_fst_inlT, mfderiv_snd_inlT, map_zero,
          mul_zero, add_zero]
  rw [← extend_apply_self (F := EB) a, ← extend_apply_self (F := EF) v,
    ← extend_apply_self (F := EF) w]
  change cov.curvatureTensor x (liftB IB IF X x) (liftF IB IF V x) (liftF IB IF W x) =
    -(pseudoInner ℝ (inrT IB IF x (V x.2)) (inrT IB IF x (W x.2)) / f x.1) •
      inlT IB IF x (covB G x.1 (X x.1))
  rw [cov.curvatureTensor_apply (mdifferentiableAt_liftB hX1) hV'1 hW'2, curvature_apply,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply hW'2 hV'1)
      (mdifferentiableAt_add_section hN' (hψ.smul_section hG')) univ_mem e₁,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply hW'2 (mdifferentiableAt_liftB hX1))
      (hφX'.smul_section hW'1) univ_mem e₂,
    cov.isCovariantDerivativeOnUniv.add hN' (hψ.smul_section hG'),
    cov.isCovariantDerivativeOnUniv.leibniz hG' hψ,
    cov.isCovariantDerivativeOnUniv.leibniz hW'1 hφX', mlieBracket_liftB_liftF hX1 hV1,
    map_zero, sub_zero]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, liftB_apply,
    liftF_apply, mvfderiv_comp_fst, mfderiv_fst_inrT, map_zero, zero_smul, add_zero]
  rw [hdψ, hW.cov_liftF_inlT hcov hcovB hcovF hf1 hN, hW.cov_liftB_inlT hcov hcovB hcovF hf1 hG,
    hW.cov_liftF_inrT' hcov hcovB hcovF hf1 hW1, hW.inner_inrT_inrT]
  have h₁ : f x.1 ^ 2 * pseudoInner ℝ (V x.2) (W x.2) / f x.1 = f x.1 *
    pseudoInner ℝ (V x.2) (W x.2) := by
    field_simp
  have h₂ : mvfderiv IB f x.1 (X x.1) / f x.1 * (f x.1 * pseudoInner ℝ (V x.2) (W x.2)) =
      mvfderiv IB f x.1 (X x.1) * pseudoInner ℝ (V x.2) (W x.2) := by
    field_simp
  simp only [ψ, φX, N, G]
  linear_combination (norm := module) h₁ • inlT IB IF x (covB (gradient IB f) x.1 (X x.1)) +
    h₂ • inlT IB IF x (gradient IB f x.1)

omit [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  [ContMDiffCovariantDerivative covB 1] in
/-- On vertical vectors (O'Neill, Proposition 7.42 (5)),
`R(U, V) W = (R^F(U, V) W)~ - (⟪grad f, grad f⟫ / f²) (⟪V, W⟫ U - ⟪U, W⟫ V)`, with the warped
pairing. The normal components cancel by metric compatibility and vanishing torsion of the
fibre. -/
lemma curvatureTensor_inrT_inrT_inrT (hf : CMDiffAt 2 f x.1) (u v w : TangentSpace IF x.2) :
    cov.curvatureTensor x (inrT IB IF x u) (inrT IB IF x v) (inrT IB IF x w) =
      inrT IB IF x (covF.curvatureTensor x.2 u v w) -
        (pseudoInner ℝ (gradient IB f x.1) (gradient IB f x.1) / f x.1 ^ 2) •
          (pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x w) • inrT IB IF x u -
            pseudoInner ℝ (inrT IB IF x u) (inrT IB IF x w) • inrT IB IF x v) := by
  have hU : CMDiffAt 2 (T% (extend EF u)) x.2 := contMDiffAt_extend IF EF u
  have hV : CMDiffAt 2 (T% (extend EF v)) x.2 := contMDiffAt_extend IF EF v
  have hW' : CMDiffAt 2 (T% (extend EF w)) x.2 := contMDiffAt_extend IF EF w
  set U : Π p : F, TangentSpace IF p := extend EF u
  set V : Π p : F, TangentSpace IF p := extend EF v
  set W : Π p : F, TangentSpace IF p := extend EF w
  have hU1 := hU.mdifferentiableAt two_ne_zero
  have hV1 := hV.mdifferentiableAt two_ne_zero
  have hW1 := hW'.mdifferentiableAt two_ne_zero
  have hf1 : MDiffAt f x.1 := hf.mdifferentiableAt two_ne_zero
  have hf0 := hW.ne_zero x.1
  have hfev : ∀ᶠ b' in 𝓝 x.1, MDiffAt f b' :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hf).mono
      fun b' h ↦ h.mdifferentiableAt two_ne_zero
  have hWev : ∀ᶠ p in 𝓝 x.2, MDiffAt (T% W) p :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hW').mono
      fun p h ↦ h.mdifferentiableAt two_ne_zero
  have hev : ∀ᶠ y in 𝓝 x, MDiffAt f y.1 ∧ MDiffAt (T% W) y.2 :=
    ((continuous_fst.tendsto x).eventually hfev).and ((continuous_snd.tendsto x).eventually hWev)
  set G : Π b : B, TangentSpace IB b := gradient IB f
  have hG : MDiffAt (T% G) x.1 := hf.mdifferentiableAt_gradient
  set NV : Π p : F, TangentSpace IF p := fun p ↦ covF W p (V p)
  set NU : Π p : F, TangentSpace IF p := fun p ↦ covF W p (U p)
  have hNV : MDiffAt (T% NV) x.2 := covF.mdifferentiableAt_apply hW' hV1
  have hNU : MDiffAt (T% NU) x.2 := covF.mdifferentiableAt_apply hW' hU1
  set ψV : B × F → ℝ := fun y ↦ -(f y.1 * pseudoInner ℝ (V y.2) (W y.2))
  set ψU : B × F → ℝ := fun y ↦ -(f y.1 * pseudoInner ℝ (U y.2) (W y.2))
  have hψV : MDiffAt ψV x :=
    ((hf1.comp x mdifferentiableAt_fst).mul
      ((hV1.pseudoInner_bundle hW1).comp x mdifferentiableAt_snd)).neg
  have hψU : MDiffAt ψU x :=
    ((hf1.comp x mdifferentiableAt_fst).mul
      ((hU1.pseudoInner_bundle hW1).comp x mdifferentiableAt_snd)).neg
  have hW'2 := contMDiffAt_liftF (IB := IB) (B := B) (x := x) hW'
  have hU'1 := mdifferentiableAt_liftF (IB := IB) (B := B) (x := x) hU1
  have hV'1 := mdifferentiableAt_liftF (IB := IB) (B := B) (x := x) hV1
  have hNV' := mdifferentiableAt_liftF (IB := IB) (B := B) (x := x) hNV
  have hNU' := mdifferentiableAt_liftF (IB := IB) (B := B) (x := x) hNU
  have hG' := mdifferentiableAt_liftB (IF := IF) (F := F) (x := x) hG
  have e₁ : (fun y ↦ cov (liftF IB IF W) y (liftF IB IF V y)) =ᶠ[𝓝 x]
      liftF IB IF NV + ψV • liftB IB IF G := by
    filter_upwards [hev] with y hy
    change _ = liftF IB IF NV y + ψV y • liftB IB IF G y
    rw [liftF_apply V y, hW.cov_liftF_inrT' hcov hcovB hcovF hy.1 hy.2, sub_eq_add_neg,
      ← neg_smul]
    rfl
  have e₂ : (fun y ↦ cov (liftF IB IF W) y (liftF IB IF U y)) =ᶠ[𝓝 x]
      liftF IB IF NU + ψU • liftB IB IF G := by
    filter_upwards [hev] with y hy
    change _ = liftF IB IF NU y + ψU y • liftB IB IF G y
    rw [liftF_apply U y, hW.cov_liftF_inrT' hcov hcovB hcovF hy.1 hy.2, sub_eq_add_neg,
      ← neg_smul]
    rfl
  have hdψV : mvfderiv (IB.prod IF) ψV x (inrT IB IF x (U x.2)) =
      -(f x.1 * mvfderiv IF (fun p ↦ pseudoInner ℝ (V p) (W p)) x.2 (U x.2)) := by
    simp only [ψV]
    rw [mvfderiv_fun_neg, neg_apply,
      mvfderiv_comp_fst_mul_comp_snd (ψ := fun p ↦ pseudoInner ℝ (V p) (W p)) hf1
        (hV1.pseudoInner_bundle hW1), mfderiv_fst_inrT, mfderiv_snd_inrT, map_zero,
          zero_mul, zero_add]
  have hdψU : mvfderiv (IB.prod IF) ψU x (inrT IB IF x (V x.2)) =
      -(f x.1 * mvfderiv IF (fun p ↦ pseudoInner ℝ (U p) (W p)) x.2 (V x.2)) := by
    simp only [ψU]
    rw [mvfderiv_fun_neg, neg_apply,
      mvfderiv_comp_fst_mul_comp_snd (ψ := fun p ↦ pseudoInner ℝ (U p) (W p)) hf1
        (hU1.pseudoInner_bundle hW1), mfderiv_fst_inrT, mfderiv_snd_inrT, map_zero,
          zero_mul, zero_add]
  have hmV := hcovF.isPseudoMetricCompatible.mvfderiv_inner_eq U hV1 hW1
  have hmU := hcovF.isPseudoMetricCompatible.mvfderiv_inner_eq V hU1 hW1
  simp only at hmV hmU
  have htor := covF.torsion_apply hU1 hV1
  rw [hcovF.torsion, Pi.zero_apply, zero_apply, zero_apply] at htor
  have hbr : mlieBracket IF U V x.2 = covF V x.2 (U x.2) - covF U x.2 (V x.2) :=
    (sub_eq_zero.mp htor.symm).symm
  rw [← extend_apply_self (F := EF) u, ← extend_apply_self (F := EF) v,
    ← extend_apply_self (F := EF) w]
  change cov.curvatureTensor x (liftF IB IF U x) (liftF IB IF V x) (liftF IB IF W x) =
    inrT IB IF x (covF.curvatureTensor x.2 (U x.2) (V x.2) (W x.2)) -
      (pseudoInner ℝ (G x.1) (G x.1) / f x.1 ^ 2) •
        (pseudoInner ℝ (inrT IB IF x (V x.2)) (inrT IB IF x (W x.2)) • inrT IB IF x (U x.2) -
          pseudoInner ℝ (inrT IB IF x (U x.2)) (inrT IB IF x (W x.2)) • inrT IB IF x (V x.2))
  rw [cov.curvatureTensor_apply hU'1 hV'1 hW'2, covF.curvatureTensor_apply hU1 hV1 hW',
    curvature_apply, curvature_apply,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply hW'2 hV'1)
      (mdifferentiableAt_add_section hNV' (hψV.smul_section hG')) univ_mem e₁,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply hW'2 hU'1)
      (mdifferentiableAt_add_section hNU' (hψU.smul_section hG')) univ_mem e₂,
    cov.isCovariantDerivativeOnUniv.add hNV' (hψV.smul_section hG'),
    cov.isCovariantDerivativeOnUniv.add hNU' (hψU.smul_section hG'),
    cov.isCovariantDerivativeOnUniv.leibniz hG' hψV,
    cov.isCovariantDerivativeOnUniv.leibniz hG' hψU, mlieBracket_liftF_liftF hU1 hV1]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, liftB_apply,
    liftF_apply]
  rw [hdψV, hdψU, hW.cov_liftF_inrT' hcov hcovB hcovF hf1 hNV,
    hW.cov_liftF_inrT' hcov hcovB hcovF hf1 hNU, hW.cov_liftB_inrT hcov hcovB hcovF hf1 hG,
    hW.cov_liftB_inrT hcov hcovB hcovF hf1 hG, hW.cov_liftF_inrT' hcov hcovB hcovF hf1 hW1,
    hW.inner_inrT_inrT, hW.inner_inrT_inrT, inner_gradient_left, hmV, hmU, hbr]
  simp only [map_sub, pseudoInner_sub_left, ψV, ψU, NV, NU, G]
  set d := mvfderiv IB f x.1 (gradient IB f x.1)
  have k₁ (c : ℝ) : f x.1 * c * (d / f x.1) = c * d := by field_simp
  have k₂ (c : ℝ) : d / f x.1 ^ 2 * (f x.1 ^ 2 * c) = c * d := by field_simp
  linear_combination (norm := module)
    k₂ (pseudoInner ℝ (V x.2) (W x.2)) • inrT IB IF x (U x.2) -
      k₁ (pseudoInner ℝ (V x.2) (W x.2)) • inrT IB IF x (U x.2) +
      k₁ (pseudoInner ℝ (U x.2) (W x.2)) • inrT IB IF x (V x.2) -
      k₂ (pseudoInner ℝ (U x.2) (W x.2)) • inrT IB IF x (V x.2)

end

end PseudoRiemannian.IsWarpedProduct
