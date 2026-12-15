/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Velocity
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.LeviCivita
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Null lifts in a warped product

On a warped product `B ×_f F`, a field `Ỹ + φ̃ Ṽ` with a coefficient `φ̃ = φ ∘ π_B` from the base is
differentiated by O'Neill's Proposition 7.35 and the Leibniz rule: since `φ̃` is constant along
`F`, only `(a φ) Ṽ` is added.

## i. Overview

Its bracket with a vertical lift is `φ̃ [V, W]~`.

The null lift `k = f⁻¹ Ũ + f⁻² P̃` of a field `U` on `B` and a field `P` on `F` (`nullLift`) has
`⟪k, k⟫ = (⟪U, U⟫ + ⟪P, P⟫_F) / f²` and
`∇_k k = f⁻² (∇^B_U U - (U f / f) U - (⟪P, P⟫_F / f) grad f)~ + f⁻⁴ (∇^F_P P)~`
for any `U`, `P` and `f`: the vertical terms of `k (f⁻²)` and of O'Neill's
`∇_Ũ P̃ = (U f / f) P̃` cancel. In a Robertson–Walker spacetime with `U = ∂_t` and a unit
geodesic field `P` of the fibre, `k` is therefore an affinely parametrized null geodesic field
(`PseudoRiemannian.RobertsonWalker.cov_nullLift_self`), with `dt / dλ = 1 / f`. Its derivative
across `F` is `∇_w k = f⁻² (∇^F_w P + (U f) w)~ - (f⁻¹ ⟪w, P⟫_F) (grad f)~`, and its bracket with
a vertical lift is `f⁻² [P, W]~`.

* `PseudoRiemannian.nullLift IB IF f U P`: the field `f⁻¹ Ũ + f⁻² P̃` of `B × F`.

## ii. Key results

* `PseudoRiemannian.IsWarpedProduct.cov_liftB_add_comp_fst_smul_liftF`: O'Neill 7.35 with a
  base coefficient.
* `PseudoRiemannian.mlieBracket_liftB_add_comp_fst_smul_liftF_liftF`,
  `PseudoRiemannian.mlieBracket_nullLift_liftF`: brackets with vertical lifts.
* `PseudoRiemannian.IsWarpedProduct.inner_nullLift`,
  `PseudoRiemannian.IsWarpedProduct.cov_nullLift_self`,
  `PseudoRiemannian.IsWarpedProduct.cov_nullLift_inrT`: the norm, the geodesic curvature and the
  vertical derivative of the null lift.
* `PseudoRiemannian.contMDiffAt_nullLift`, `PseudoRiemannian.velocity_eq_nullLift`: the null lift
  is as regular as its data, and a curve whose components have velocities `f⁻¹ U` and `f⁻² P` is
  one of its integral curves.

## iii. Table of contents

- A. Null lifts in a warped product

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Propositions 7.35 and 7.38.
-/

/-!
## A. Null lifts in a warped product
-/

open Bundle NormedSpace VectorField FiberBundle
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]

section Lift

@[expose] public section

variable (IB IF) in
/-- The _null lift_ `f⁻¹ Ũ + f⁻² P̃` of a field `U` on the base and a field `P` on the fibre of
`B × F`. In a warped product `B ×_f F` it is null when `⟪U, U⟫ = -⟪P, P⟫_F`
(`IsWarpedProduct.inner_nullLift`); with `U = ∂_t` on a time axis and `P` a unit geodesic field
of the fibre it is an affinely parametrized null geodesic field
(`PseudoRiemannian.RobertsonWalker.cov_nullLift_self`). -/
noncomputable def nullLift (f : B → ℝ) (U : Π b : B, TangentSpace IB b)
    (P : Π p : F, TangentSpace IF p) : Π x : B × F, TangentSpace (IB.prod IF) x :=
  liftB IB IF (fun b ↦ (f b)⁻¹ • U b) + (fun x : B × F ↦ (f x.1 ^ 2)⁻¹) • liftF IB IF P

end

public section

lemma nullLift_apply (f : B → ℝ) (U : Π b : B, TangentSpace IB b)
    (P : Π p : F, TangentSpace IF p) (x : B × F) :
    nullLift IB IF f U P x =
      inlT IB IF x ((f x.1)⁻¹ • U x.1) + inrT IB IF x ((f x.1 ^ 2)⁻¹ • P x.2) := by
  simp [nullLift, liftB_apply, liftF_apply, map_smul]

/-- A curve with component velocities `f⁻¹ U` and `f⁻² P` is an integral curve of the null lift. -/
lemma velocity_eq_nullLift {f : B → ℝ} {U : Π b : B, TangentSpace IB b}
    {P : Π p : F, TangentSpace IF p} {γ : ℝ → B × F} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (IB.prod IF) γ t)
    (h₁ : (velocity IB (Prod.fst ∘ γ) t).2 = (f (γ t).1)⁻¹ • U (γ t).1)
    (h₂ : (velocity IF (Prod.snd ∘ γ) t).2 = (f (γ t).1 ^ 2)⁻¹ • P (γ t).2) :
    (velocity (IB.prod IF) γ t).2 = nullLift IB IF f U P (γ t) := by
  rw [velocity_prod hγ, nullLift_apply]
  exact congrArg₂ (fun u w ↦ inlT IB IF (γ t) u + inrT IB IF (γ t) w) h₁ h₂

section Regularity

variable [IsManifold IB 1 B] [IsManifold IF 1 F]

/-- The null lift is as regular as its data, where the warping function does not vanish. -/
lemma contMDiffAt_nullLift {n : ℕ∞ω} {f : B → ℝ} {U : Π b : B, TangentSpace IB b}
    {P : Π p : F, TangentSpace IF p} {x : B × F} (hf : ContMDiffAt IB 𝓘(ℝ) n f x.1)
    (hf0 : f x.1 ≠ 0) (hU : CMDiffAt n (T% U) x.1) (hP : CMDiffAt n (T% P) x.2) :
    CMDiffAt n (T% (nullLift IB IF f U P)) x := by
  have hY : CMDiffAt n (T% (fun b ↦ (f b)⁻¹ • U b)) x.1 := (hf.inv₀ hf0).smul_section hU
  have hφ : ContMDiffAt (IB.prod IF) 𝓘(ℝ) n (fun y : B × F ↦ (f y.1 ^ 2)⁻¹) x :=
    ((hf.pow 2).inv₀ (pow_ne_zero 2 hf0)).comp x contMDiffAt_fst
  exact (contMDiffAt_liftB hY).add_section (hφ.smul_section (contMDiffAt_liftF hP))

end Regularity

variable [CompleteSpace EB] [CompleteSpace EF] [IsManifold IB 2 B] [IsManifold IF 2 F]
  {x : B × F} {Y : Π b : B, TangentSpace IB b} {φ : B → ℝ} {V W : Π p : F, TangentSpace IF p}

/-- The bracket of `Ỹ + φ̃ Ṽ` with a vertical lift is `φ̃ [V, W]~`: horizontal and vertical
lifts commute, and `W̃ φ̃ = 0` since `φ̃ = φ ∘ π_B`. -/
lemma mlieBracket_liftB_add_comp_fst_smul_liftF_liftF (hY : MDiffAt (T% Y) x.1)
    (hφ : MDiffAt φ x.1) (hV : MDiffAt (T% V) x.2) (hW : MDiffAt (T% W) x.2) :
    mlieBracket (IB.prod IF) (liftB IB IF Y + (fun y : B × F ↦ φ y.1) • liftF IB IF V)
        (liftF IB IF W) x =
      φ x.1 • liftF IB IF (mlieBracket IF V W) x := by
  have hφ' : MDiffAt (fun y : B × F ↦ φ y.1) x := hφ.comp x mdifferentiableAt_fst
  have hV' := mdifferentiableAt_liftF (IB := IB) (B := B) (x := x) hV
  rw [mlieBracket_add_left (mdifferentiableAt_liftB hY) (hφ'.smul_section hV'),
    mlieBracket_smul_left hφ' hV', mlieBracket_liftB_liftF hY hW, mlieBracket_liftF_liftF hV hW,
    mvfderiv_comp_fst, mfderiv_fst_liftF, map_zero, neg_zero, zero_smul, zero_add, zero_add]

/-- The bracket of the null lift with a vertical lift is `f⁻² [P, W]~`. -/
lemma mlieBracket_nullLift_liftF {f : B → ℝ} {U : Π b : B, TangentSpace IB b}
    {P : Π p : F, TangentSpace IF p} (hf : MDiffAt f x.1) (hf0 : f x.1 ≠ 0)
    (hU : MDiffAt (T% U) x.1) (hP : MDiffAt (T% P) x.2) (hW : MDiffAt (T% W) x.2) :
    mlieBracket (IB.prod IF) (nullLift IB IF f U P) (liftF IB IF W) x =
      (f x.1 ^ 2)⁻¹ • liftF IB IF (mlieBracket IF P W) x := by
  have hY : MDiffAt (T% (fun b ↦ (f b)⁻¹ • U b)) x.1 := (hf.inv hf0).smul_section hU
  exact mlieBracket_liftB_add_comp_fst_smul_liftF_liftF (φ := fun b ↦ (f b ^ 2)⁻¹) hY
    ((hf.pow 2).inv (pow_ne_zero 2 hf0)) hP hW

end

end Lift

namespace IsWarpedProduct

variable [FiniteDimensional ℝ EB] [IsManifold IB 2 B] [FiniteDimensional ℝ EF]
  [IsManifold IF 2 F]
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
  {x : B × F} {Y : Π b : B, TangentSpace IB b} {φ : B → ℝ} {V : Π p : F, TangentSpace IF p}

public section

omit [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EF] [IsManifold IB 2 B] [IsManifold IF 2 F]
  [IsContMDiffPseudoRiemannianBundle IB 1 EB (TangentSpace IB : B → Type _)]
  [IsContMDiffPseudoRiemannianBundle IF 1 EF (TangentSpace IF : F → Type _)]
  [IsContMDiffPseudoRiemannianBundle (IB.prod IF) 1 (EB × EF)
    (TangentSpace (IB.prod IF) : B × F → Type _)] in
include hW in
/-- The norm of the null lift: `⟪k, k⟫ = (⟪U, U⟫ + ⟪P, P⟫_F) / f²`. -/
lemma inner_nullLift (U : Π b : B, TangentSpace IB b) (P : Π p : F, TangentSpace IF p)
    (x : B × F) :
    pseudoInner ℝ (nullLift IB IF f U P x) (nullLift IB IF f U P x) =
      (pseudoInner ℝ (U x.1) (U x.1) + pseudoInner ℝ (P x.2) (P x.2)) / f x.1 ^ 2 := by
  have hf0 := hW.ne_zero x.1
  rw [nullLift_apply, hW.inner_inlT_add_inrT, real_pseudoInner_smul_left,
    real_pseudoInner_smul_left, pseudoInner_smul_right,
    pseudoInner_smul_right]
  field_simp

include hW hcov hcovB hcovF

/-- O'Neill's Proposition 7.35 with a base coefficient: for `φ` on `B`,
`∇_(a + v) (Ỹ + φ̃ Ṽ) = (∇^B_a Y - φ f ⟪v, V⟫_F grad f)~ +
  (φ ∇^F_v V + (φ (a f) / f + a φ) V + (Y f / f) v)~`.
The Leibniz rule adds `(a φ) Ṽ` to O'Neill's formula, since `φ̃ = φ ∘ π_B` is constant along
`F`. -/
lemma cov_liftB_add_comp_fst_smul_liftF (hf : MDiffAt f x.1) (hY : MDiffAt (T% Y) x.1)
    (hφ : MDiffAt φ x.1) (hV : MDiffAt (T% V) x.2) (a : TangentSpace IB x.1)
    (v : TangentSpace IF x.2) :
    cov (liftB IB IF Y + (fun y : B × F ↦ φ y.1) • liftF IB IF V) x
        (inlT IB IF x a + inrT IB IF x v) =
      inlT IB IF x (covB Y x.1 a - (φ x.1 * f x.1 * pseudoInner ℝ v (V x.2)) • gradient IB f x.1) +
        inrT IB IF x (φ x.1 • covF V x.2 v +
          (φ x.1 * mvfderiv IB f x.1 a / f x.1 + mvfderiv IB φ x.1 a) • V x.2 +
          (mvfderiv IB f x.1 (Y x.1) / f x.1) • v) := by
  have hφ' : MDiffAt (fun y : B × F ↦ φ y.1) x := hφ.comp x mdifferentiableAt_fst
  have hV' := mdifferentiableAt_liftF (IB := IB) (B := B) (x := x) hV
  have h₁ := hW.cov_liftB_add_liftF hcov hcovB hcovF hf (V := 0) hY
    (mdifferentiableAt_zeroSection ..) a v
  have h₂ := hW.cov_liftB_add_liftF hcov hcovB hcovF hf (Y := 0)
    (mdifferentiableAt_zeroSection ..) hV a v
  simp only [liftF_zero, liftB_zero, add_zero, zero_add, Pi.zero_apply,
    pseudoInner_zero_right, mul_zero, zero_smul, sub_zero, smul_zero,
    CovariantDerivative.zero, map_zero, zero_div, zero_apply] at h₁ h₂
  rw [cov.isCovariantDerivativeOnUniv.add (mdifferentiableAt_liftB hY) (hφ'.smul_section hV'),
    cov.isCovariantDerivativeOnUniv.leibniz hV' hφ']
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [h₁, h₂, mvfderiv_comp_fst, liftF_apply]
  simp only [map_add, map_smul, map_sub, zero_sub, map_neg, mfderiv_fst_inlT, mfderiv_fst_inrT,
    add_zero]
  module

/-- The geodesic curvature of the null lift:
`∇_k k = f⁻² (∇^B_U U - (U f / f) U - (⟪P, P⟫_F / f) grad f)~ + f⁻⁴ (∇^F_P P)~` for any fields `U`
on `B` and `P` on `F`. The vertical terms of `k (f⁻²)` and of `∇_Ũ P̃ = (U f / f) P̃` cancel. -/
lemma cov_nullLift_self (hf : MDiffAt f x.1) {U : Π b : B, TangentSpace IB b}
    {P : Π p : F, TangentSpace IF p} (hU : MDiffAt (T% U) x.1) (hP : MDiffAt (T% P) x.2) :
    cov (nullLift IB IF f U P) x (nullLift IB IF f U P x) =
      inlT IB IF x ((f x.1 ^ 2)⁻¹ • (covB U x.1 (U x.1) -
          (mvfderiv IB f x.1 (U x.1) / f x.1) • U x.1 -
          (pseudoInner ℝ (P x.2) (P x.2) / f x.1) • gradient IB f x.1)) +
        inrT IB IF x ((f x.1 ^ 4)⁻¹ • covF P x.2 (P x.2)) := by
  have hf0 := hW.ne_zero x.1
  have hfi : MDiffAt (fun b ↦ (f b)⁻¹) x.1 := hf.inv hf0
  have hY : MDiffAt (T% (fun b ↦ (f b)⁻¹ • U b)) x.1 := hfi.smul_section hU
  have hφ : MDiffAt (fun b ↦ (f b ^ 2)⁻¹) x.1 := (hf.pow 2).inv (pow_ne_zero 2 hf0)
  have hdi (w : TangentSpace IB x.1) :
      mvfderiv IB (fun b ↦ (f b)⁻¹) x.1 w = -((f x.1 ^ 2)⁻¹ * mvfderiv IB f x.1 w) := by
    rw [mvfderiv_comp_apply_eq_deriv_mul (g := fun t ↦ t⁻¹) (differentiableAt_inv hf0) hf w,
      deriv_inv]
    ring
  have hdφ (w : TangentSpace IB x.1) :
      mvfderiv IB (fun b ↦ (f b ^ 2)⁻¹) x.1 w = -(2 * (f x.1 ^ 3)⁻¹ * mvfderiv IB f x.1 w) := by
    have hg : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹)
        (-(((2 : ℕ) : ℝ) * f x.1 ^ (2 - 1)) / (f x.1 ^ 2) ^ 2) (f x.1) :=
      HasDerivAt.inv (c := fun t : ℝ ↦ t ^ 2) (hasDerivAt_pow 2 (f x.1)) (pow_ne_zero 2 hf0)
    rw [mvfderiv_comp_apply_eq_deriv_mul (g := fun t ↦ (t ^ 2)⁻¹) hg.differentiableAt hf w,
      hg.deriv]
    field_simp
    ring
  have hcovY : covB (fun b ↦ (f b)⁻¹ • U b) x.1 ((f x.1)⁻¹ • U x.1) =
      (f x.1 ^ 2)⁻¹ • covB U x.1 (U x.1) -
        ((f x.1 ^ 3)⁻¹ * mvfderiv IB f x.1 (U x.1)) • U x.1 := by
    rw [show (fun b ↦ (f b)⁻¹ • U b) = (fun b ↦ (f b)⁻¹) • U from rfl,
      covB.isCovariantDerivativeOnUniv.leibniz hU hfi]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_smul, hdi]
    module
  rw [nullLift_apply, nullLift, hW.cov_liftB_add_comp_fst_smul_liftF hcov hcovB hcovF hf hY hφ hP,
    hcovY]
  congr 1
  · congr 1
    simp only [real_pseudoInner_smul_left]
    have e₁ : (f x.1 ^ 2)⁻¹ * f x.1 * ((f x.1 ^ 2)⁻¹ * pseudoInner ℝ (P x.2) (P x.2)) =
        (f x.1 ^ 2)⁻¹ * (pseudoInner ℝ (P x.2) (P x.2) / f x.1) := by field_simp
    have e₂ : (f x.1 ^ 3)⁻¹ * mvfderiv IB f x.1 (U x.1) =
        (f x.1 ^ 2)⁻¹ * (mvfderiv IB f x.1 (U x.1) / f x.1) := by field_simp
    rw [e₁, e₂]
    module
  · congr 1
    simp only [map_smul, hdφ, smul_eq_mul]
    have e : (f x.1 ^ 2)⁻¹ * ((f x.1)⁻¹ * mvfderiv IB f x.1 (U x.1)) / f x.1 +
        -(2 * (f x.1 ^ 3)⁻¹ * ((f x.1)⁻¹ * mvfderiv IB f x.1 (U x.1))) +
        (f x.1)⁻¹ * mvfderiv IB f x.1 (U x.1) / f x.1 * (f x.1 ^ 2)⁻¹ = 0 := by
      field_simp
      ring
    linear_combination (norm := module) e • P x.2

/-- The vertical derivative of the null lift:
`∇_w k = f⁻² (∇^F_w P + (U f) w)~ - (f⁻¹ ⟪w, P⟫_F) (grad f)~`. On vectors `w ⊥ P` only the
vertical part remains: the second fundamental form of the fibres times the radial speed. -/
lemma cov_nullLift_inrT (hf : MDiffAt f x.1) {U : Π b : B, TangentSpace IB b}
    {P : Π p : F, TangentSpace IF p} (hU : MDiffAt (T% U) x.1) (hP : MDiffAt (T% P) x.2)
    (w : TangentSpace IF x.2) :
    cov (nullLift IB IF f U P) x (inrT IB IF x w) =
      inlT IB IF x (-((f x.1)⁻¹ * pseudoInner ℝ w (P x.2)) • gradient IB f x.1) +
        inrT IB IF x ((f x.1 ^ 2)⁻¹ • (covF P x.2 w + mvfderiv IB f x.1 (U x.1) • w)) := by
  have hf0 := hW.ne_zero x.1
  have hfi : MDiffAt (fun b ↦ (f b)⁻¹) x.1 := hf.inv hf0
  have hY : MDiffAt (T% (fun b ↦ (f b)⁻¹ • U b)) x.1 := hfi.smul_section hU
  have hφ : MDiffAt (fun b ↦ (f b ^ 2)⁻¹) x.1 := (hf.pow 2).inv (pow_ne_zero 2 hf0)
  have h := hW.cov_liftB_add_comp_fst_smul_liftF hcov hcovB hcovF hf hY hφ hP 0 w
  rw [map_zero, zero_add] at h
  rw [nullLift, h]
  congr 1
  · congr 1
    simp only [map_zero, zero_sub, neg_smul]
    congr 2
    field_simp
  · congr 1
    simp only [map_zero, mul_zero, zero_div, zero_add, map_smul, smul_eq_mul]
    have e : (f x.1)⁻¹ * mvfderiv IB f x.1 (U x.1) / f x.1 =
        (f x.1 ^ 2)⁻¹ * mvfderiv IB f x.1 (U x.1) := by
      field_simp
    rw [e]
    module

end

end IsWarpedProduct

end PseudoRiemannian
