/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Gradient

/-!
# The Levi-Civita connection of a warped product

On a warped product `B ×_f F` (`PseudoRiemannian.IsWarpedProduct`), every Levi-Civita connection is
computed from Levi-Civita connections of `B` and `F` (O'Neill, Proposition 7.35).

## i. Overview

For fields
`X, Y` on `B`, `V, W` on `F` and their lifts,
* `∇_X̃ Ỹ` is the lift of `∇^B_X Y`;
* `∇_X̃ Ṽ = ∇_Ṽ X̃ = (X f / f) Ṽ`;
* `∇_Ṽ W̃` has tangential part the lift of `∇^F_V W` and normal part `-(⟪Ṽ, W̃⟫ / f) grad f`,
  where `⟪Ṽ, W̃⟫ = f² ⟪V, W⟫_F` is the warped pairing.

**Implementation notes**

No candidate connection is built. The warped Koszul formula evaluates the Koszul formula
(`CovariantDerivative.IsPseudoLeviCivitaConnection.apply_eq`) on three lifted fields `X̃ᵢ + Ṽᵢ`: the
warped pairings and the brackets of lifts reduce it to the Koszul formulas of `B` and `F` plus the
derivatives of `f²`. Nondegeneracy then gives `∇` on every tangent vector, and O'Neill's four
cases are its specializations. O'Neill takes the warping function and the metrics smooth; here
the metrics are `C¹` and `f` need only be differentiable at the base point.

## ii. Key results

In `PseudoRiemannian.IsWarpedProduct`, for Levi-Civita connections `cov`, `covB`, `covF` of
`B × F`, `B` and `F`:
* `inner_cov_liftB_add_liftF`: the **warped Koszul formula**.
* `cov_liftB_add_liftF`: O'Neill's Proposition 7.35 on a tangent vector `a + v` and a lifted
  field,
  `∇_(a + v) (Ỹ + Ṽ) = (∇^B_a Y - f ⟪v, V⟫_F grad f) + (∇^F_v V + (a f / f) V + (Y f / f) v)`.
* `cov_liftB_inlT`: `∇_X̃ Ỹ = (∇^B_X Y)~` (7.35 (1)).
* `cov_liftF_inlT`, `cov_liftB_inrT`: `∇_X̃ Ṽ = ∇_Ṽ X̃ = (X f / f) Ṽ` (7.35 (2)).
* `cov_liftF_inrT`: `∇_Ṽ W̃ = (∇^F_V W)~ - (⟪Ṽ, W̃⟫ / f) (grad f)~`, with normal and tangential
  parts `mfderiv_fst_cov_liftF_inrT` (7.35 (3)) and `mfderiv_snd_cov_liftF_inrT` (7.35 (4));
  `cov_liftF_inrT'` is the same identity with the pairing of `F`.

## iii. Table of contents

- A. The Levi-Civita connection of a warped product

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 7.35.
-/

/-!
## A. The Levi-Civita connection of a warped product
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

/-- **The warped Koszul formula.** For lifted fields `Sᵢ = X̃ᵢ + Ṽᵢ`,
`⟪∇_S₁ S₂, S₃⟫ = ⟪∇^B_X₁ X₂, X₃⟫ + f² ⟪∇^F_V₁ V₂, V₃⟫
  + f (X₁ f ⟪V₂, V₃⟫ + X₂ f ⟪V₃, V₁⟫ - X₃ f ⟪V₁, V₂⟫)`.
The Koszul formula of `B × F` splits along the warped pairing and the brackets of lifts, and the
cross terms are the derivatives of `f²`. -/
lemma inner_cov_liftB_add_liftF {x : B × F} (hf : MDiffAt f x.1)
    {X₁ X₂ X₃ : Π b : B, TangentSpace IB b} {V₁ V₂ V₃ : Π p : F, TangentSpace IF p}
    (hX₁ : MDiffAt (T% X₁) x.1) (hX₂ : MDiffAt (T% X₂) x.1) (hX₃ : MDiffAt (T% X₃) x.1)
    (hV₁ : MDiffAt (T% V₁) x.2) (hV₂ : MDiffAt (T% V₂) x.2) (hV₃ : MDiffAt (T% V₃) x.2) :
    pseudoInner ℝ (cov (liftB IB IF X₂ + liftF IB IF V₂) x (liftB IB IF X₁ x + liftF IB IF V₁ x))
        (liftB IB IF X₃ x + liftF IB IF V₃ x) =
      pseudoInner ℝ (covB X₂ x.1 (X₁ x.1)) (X₃ x.1) +
        f x.1 ^ 2 * pseudoInner ℝ (covF V₂ x.2 (V₁ x.2)) (V₃ x.2) +
        f x.1 * (mvfderiv IB f x.1 (X₁ x.1) * pseudoInner ℝ (V₂ x.2) (V₃ x.2) +
          mvfderiv IB f x.1 (X₂ x.1) * pseudoInner ℝ (V₃ x.2) (V₁ x.2) -
          mvfderiv IB f x.1 (X₃ x.1) * pseudoInner ℝ (V₁ x.2) (V₂ x.2)) := by
  have K := hcov.apply_eq (IB.prod IF) (mdifferentiableAt_liftB_add_liftF hX₁ hV₁)
    (mdifferentiableAt_liftB_add_liftF hX₂ hV₂) (mdifferentiableAt_liftB_add_liftF hX₃ hV₃)
  simp only [Pi.add_apply] at K
  rw [mlieBracket_liftB_add_liftF hX₁ hX₃ hV₁ hV₃, mlieBracket_liftB_add_liftF hX₂ hX₁ hV₂ hV₁,
    mlieBracket_liftB_add_liftF hX₃ hX₂ hV₃ hV₂] at K
  rw [hW.mvfderiv_inner_liftB_add_liftF x hX₂ hX₃ hV₂ hV₃ hf,
    hW.mvfderiv_inner_liftB_add_liftF x hX₃ hX₁ hV₃ hV₁ hf,
    hW.mvfderiv_inner_liftB_add_liftF x hX₁ hX₂ hV₁ hV₂ hf, hW.inner_liftB_add_liftF,
    hW.inner_liftB_add_liftF, hW.inner_liftB_add_liftF] at K
  simp only [mfderiv_fst_liftB_add_liftF, mfderiv_snd_liftB_add_liftF] at K
  have KB := hcovB.apply_eq IB hX₁ hX₂ hX₃
  have KF := hcovF.apply_eq IF hV₁ hV₂ hV₃
  simp only at KB KF
  rw [K, KB, KF]
  ring

/-- O'Neill's Proposition 7.35 on a tangent vector `a + v` and a lifted field `Ỹ + Ṽ`:
`∇_(a + v) (Ỹ + Ṽ) = (∇^B_a Y - f ⟪v, V⟫ grad f) + (∇^F_v V + (a f / f) V + (Y f / f) v)`.
The four cases of O'Neill follow by setting fields and vectors to zero. -/
lemma cov_liftB_add_liftF {x : B × F} (hf : MDiffAt f x.1) {Y : Π b : B, TangentSpace IB b}
    {V : Π p : F, TangentSpace IF p} (hY : MDiffAt (T% Y) x.1) (hV : MDiffAt (T% V) x.2)
    (a : TangentSpace IB x.1) (v : TangentSpace IF x.2) :
    cov (liftB IB IF Y + liftF IB IF V) x (inlT IB IF x a + inrT IB IF x v) =
      inlT IB IF x (covB Y x.1 a - (f x.1 * pseudoInner ℝ v (V x.2)) • gradient IB f x.1) +
        inrT IB IF x (covF V x.2 v + (mvfderiv IB f x.1 a / f x.1) • V x.2 +
          (mvfderiv IB f x.1 (Y x.1) / f x.1) • v) := by
  have hK (X₃ : Π b : B, TangentSpace IB b) (V₃ : Π p : F, TangentSpace IF p)
      (hX₃ : MDiffAt (T% X₃) x.1) (hV₃ : MDiffAt (T% V₃) x.2) :=
    hW.inner_cov_liftB_add_liftF hcov hcovB hcovF hf (mdifferentiableAt_extend IB EB a) hY hX₃
      (mdifferentiableAt_extend IF EF v) hV hV₃
  have hf0 := hW.ne_zero x.1
  apply eq_of_inner_inlT_of_inner_inrT
  · intro b
    have h := hK (extend EB b) 0 (mdifferentiableAt_extend IB EB b)
      (mdifferentiableAt_zeroSection ..)
    simp only [liftB_apply, liftF_apply, extend_apply_self, Pi.zero_apply, map_zero,
      add_zero] at h
    rw [h, pseudoInner_add_left, hW.inner_inlT_inlT, hW.inner_inrT_inlT,
      add_zero, pseudoInner_sub_left,
      real_pseudoInner_smul_left, inner_gradient_left]
    simp only [pseudoInner_zero_right, pseudoInner_zero_left]
    ring
  · intro w
    have h := hK 0 (extend EF w) (mdifferentiableAt_zeroSection ..)
      (mdifferentiableAt_extend IF EF w)
    simp only [liftB_apply, liftF_apply, extend_apply_self, Pi.zero_apply, map_zero,
      zero_add] at h
    rw [h, pseudoInner_add_left, hW.inner_inlT_inrT, hW.inner_inrT_inrT,
      zero_add, pseudoInner_add_left, pseudoInner_add_left,
      real_pseudoInner_smul_left, real_pseudoInner_smul_left,
      real_pseudoInner_comm v w]
    simp only [pseudoInner_zero_right]
    field_simp
    ring

variable {x : B × F} (hf : MDiffAt f x.1) {Y : Π b : B, TangentSpace IB b}
  {V : Π p : F, TangentSpace IF p}

include hf

/-- `∇_X̃ Ỹ` is the lift of `∇^B_X Y` (O'Neill, Proposition 7.35 (1)). -/
lemma cov_liftB_inlT (hY : MDiffAt (T% Y) x.1) (a : TangentSpace IB x.1) :
    cov (liftB IB IF Y) x (inlT IB IF x a) = inlT IB IF x (covB Y x.1 a) := by
  simpa using hW.cov_liftB_add_liftF hcov hcovB hcovF hf (V := 0) hY
    (mdifferentiableAt_zeroSection ..) a 0

/-- `∇_X̃ Ṽ = (X f / f) Ṽ` (O'Neill, Proposition 7.35 (2)). -/
lemma cov_liftF_inlT (hV : MDiffAt (T% V) x.2) (a : TangentSpace IB x.1) :
    cov (liftF IB IF V) x (inlT IB IF x a) =
      (mvfderiv IB f x.1 a / f x.1) • inrT IB IF x (V x.2) := by
  simpa using hW.cov_liftB_add_liftF hcov hcovB hcovF hf (Y := 0)
    (mdifferentiableAt_zeroSection ..) hV a 0

/-- `∇_Ṽ X̃ = (X f / f) Ṽ` (O'Neill, Proposition 7.35 (2)). -/
lemma cov_liftB_inrT (hY : MDiffAt (T% Y) x.1) (v : TangentSpace IF x.2) :
    cov (liftB IB IF Y) x (inrT IB IF x v) =
      (mvfderiv IB f x.1 (Y x.1) / f x.1) • inrT IB IF x v := by
  simpa using hW.cov_liftB_add_liftF hcov hcovB hcovF hf (V := 0) hY
    (mdifferentiableAt_zeroSection ..) 0 v

/-- `∇_Ṽ W̃ = (∇^F_V W)~ - f ⟪V, W⟫_F (grad f)~`: `cov_liftF_inrT` with the pairing of `F`. -/
lemma cov_liftF_inrT' (hV : MDiffAt (T% V) x.2) (v : TangentSpace IF x.2) :
    cov (liftF IB IF V) x (inrT IB IF x v) =
      inrT IB IF x (covF V x.2 v) -
        (f x.1 * pseudoInner ℝ v (V x.2)) • inlT IB IF x (gradient IB f x.1) := by
  have h := hW.cov_liftB_add_liftF hcov hcovB hcovF hf (Y := 0)
    (mdifferentiableAt_zeroSection ..) hV 0 v
  simp only [liftB_zero, zero_add, map_zero, CovariantDerivative.zero, Pi.zero_apply, zero_sub,
    zero_div, zero_smul, add_zero] at h
  rw [h, map_neg, map_smul, sub_eq_add_neg, add_comm]

/-- `∇_Ṽ W̃ = (∇^F_V W)~ - (⟪Ṽ, W̃⟫ / f) (grad f)~`, with the warped pairing
`⟪Ṽ, W̃⟫ = f² ⟪V, W⟫` (O'Neill, Proposition 7.35 (3), (4)): the fibres are umbilic with second
fundamental form `-(⟪Ṽ, W̃⟫ / f) grad f`. -/
lemma cov_liftF_inrT (hV : MDiffAt (T% V) x.2) (v : TangentSpace IF x.2) :
    cov (liftF IB IF V) x (inrT IB IF x v) =
      inrT IB IF x (covF V x.2 v) -
        (pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x (V x.2)) / f x.1) •
          inlT IB IF x (gradient IB f x.1) := by
  have h := hW.cov_liftB_add_liftF hcov hcovB hcovF hf (Y := 0)
    (mdifferentiableAt_zeroSection ..) hV 0 v
  simp only [liftB_zero, zero_add, map_zero, CovariantDerivative.zero, Pi.zero_apply, zero_sub,
    zero_div, zero_smul, add_zero] at h
  rw [h, hW.inner_inrT_inrT, map_neg, map_smul, sq, mul_assoc, mul_div_cancel_left₀ _
    (hW.ne_zero x.1)]
  abel

/-- The tangential part of `∇_Ṽ W̃` is the lift of `∇^F_V W` (O'Neill, Proposition 7.35 (4)). -/
lemma mfderiv_snd_cov_liftF_inrT (hV : MDiffAt (T% V) x.2) (v : TangentSpace IF x.2) :
    mfderiv (IB.prod IF) IF Prod.snd x (cov (liftF IB IF V) x (inrT IB IF x v)) =
      covF V x.2 v := by
  rw [hW.cov_liftF_inrT hcov hcovB hcovF hf hV, map_sub, map_smul, mfderiv_snd_inrT,
    mfderiv_snd_inlT, smul_zero, sub_zero]

/-- The normal part of `∇_Ṽ W̃` is `-(⟪Ṽ, W̃⟫ / f) grad f` (O'Neill, Proposition 7.35 (3)). -/
lemma mfderiv_fst_cov_liftF_inrT (hV : MDiffAt (T% V) x.2) (v : TangentSpace IF x.2) :
    mfderiv (IB.prod IF) IB Prod.fst x (cov (liftF IB IF V) x (inrT IB IF x v)) =
      -(pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x (V x.2)) / f x.1) • gradient IB f x.1 := by
  rw [hW.cov_liftF_inrT hcov hcovB hcovF hf hV, map_sub, map_smul, mfderiv_fst_inrT,
    mfderiv_fst_inlT, zero_sub, neg_smul]

end

end PseudoRiemannian.IsWarpedProduct
