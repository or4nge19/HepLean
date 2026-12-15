/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.LeviCivita
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Divergence

/-!
# Divergence of lifted fields on warped products

On a warped product `B ×_f F` with `d = dim F`, the divergence of a lifted field `X̃ + Ṽ` is
`div^B X + div^F V + d X f / f`: tracing the horizontal and vertical blocks of the Levi-Civita
connection (O'Neill, Proposition 7.35), the horizontal flow dilates each of the `d` fibre
directions at the rate `X f / f`.

## i. Overview

This holds in every signature, and the warping function need
only be differentiable at the base point.

## ii. Key results

* `PseudoRiemannian.IsWarpedProduct.divergence_liftB_add_liftF`:
  `div (X̃ + Ṽ) = div^B X + div^F V + d X f / f`.
* `PseudoRiemannian.IsWarpedProduct.divergence_liftB`: `div X̃ = div^B X + d X f / f`.

## iii. Table of contents

- A. Divergence of lifted fields on warped products

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 7.35.
-/

/-!
## A. Divergence of lifted fields on warped products
-/

open Bundle NormedSpace VectorField FiberBundle
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian.IsWarpedProduct

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 2 B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF 2 F]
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
  (hcov : cov.IsPseudoLeviCivitaConnection) (hcovB : covB.IsPseudoLeviCivitaConnection)
  (hcovF : covF.IsPseudoLeviCivitaConnection)

include hW hcov hcovB hcovF

public section

/-- The divergence of a lifted field: `div (X̃ + Ṽ) = div^B X + div^F V + d X f / f`, with
`d = dim F`. The horizontal flow dilates each fibre direction at the rate `X f / f`, and a vertical
lift contributes the divergence on the fibre, unwarped. -/
lemma divergence_liftB_add_liftF {x : B × F} (hf : MDiffAt f x.1)
    {X : Π b : B, TangentSpace IB b} {V : Π p : F, TangentSpace IF p}
    (hX : MDiffAt (T% X) x.1) (hV : MDiffAt (T% V) x.2) :
    cov.divergence (liftB IB IF X + liftF IB IF V) x = covB.divergence X x.1 +
      covF.divergence V x.2 + Module.finrank ℝ EF * (mvfderiv IB f x.1 (X x.1) / f x.1) := by
  let T := (cov (liftB IB IF X + liftF IB IF V) x).toLinearMap
  change LinearMap.trace ℝ _ T = _
  rw [trace_tangentSpace_prod]
  have horizontal : (mfderiv (IB.prod IF) IB Prod.fst x).toLinearMap ∘ₗ T ∘ₗ
      (inlT IB IF x).toLinearMap = (covB X x.1).toLinearMap := by
    ext w
    change mfderiv _ _ Prod.fst x (cov _ x (inlT IB IF x w)) = _
    rw [← add_zero (inlT IB IF x w), ← (inrT IB IF x).map_zero,
      hW.cov_liftB_add_liftF hcov hcovB hcovF hf hX hV, map_add,
      mfderiv_fst_inlT, mfderiv_fst_inrT]
    simp
  have vertical : (mfderiv (IB.prod IF) IF Prod.snd x).toLinearMap ∘ₗ T ∘ₗ
      (inrT IB IF x).toLinearMap = (covF V x.2).toLinearMap +
        (mvfderiv IB f x.1 (X x.1) / f x.1) • LinearMap.id := by
    ext w
    change mfderiv _ _ Prod.snd x (cov _ x (inrT IB IF x w)) = _
    rw [← zero_add (inrT IB IF x w), ← (inlT IB IF x).map_zero,
      hW.cov_liftB_add_liftF hcov hcovB hcovF hf hX hV, map_add,
      mfderiv_snd_inlT, mfderiv_snd_inrT]
    simp
  rw [horizontal, vertical, map_add, map_smul, LinearMap.trace_id, smul_eq_mul]
  change _ + (_ + _ * (Module.finrank ℝ EF : ℝ)) = _ + _ + (Module.finrank ℝ EF : ℝ) * _
  unfold CovariantDerivative.divergence
  ring

omit hcovF in
/-- The divergence of a horizontal lift, `div X̃ = div^B X + d X f / f`: the extra term is the
logarithmic derivative `X (f^d) / f^d` of the warped fibre volume. -/
lemma divergence_liftB {x : B × F} (hf : MDiffAt f x.1)
    {X : Π b : B, TangentSpace IB b} (hX : MDiffAt (T% X) x.1) :
    cov.divergence (liftB IB IF (F := F) X) x = covB.divergence X x.1 +
      Module.finrank ℝ EF * (mvfderiv IB f x.1 (X x.1) / f x.1) := by
  simpa using hW.divergence_liftB_add_liftF hcov hcovB
    (CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection IF) hf (V := 0) hX
    (mdifferentiableAt_zeroSection ..)

end

end PseudoRiemannian.IsWarpedProduct
