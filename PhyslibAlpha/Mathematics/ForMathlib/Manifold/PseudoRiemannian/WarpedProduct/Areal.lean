/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullCoordinates
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.Mass

/-!
# The local metric of a vacuum warped product

## i. Overview

For a two-dimensional Lorentzian base the radius and a complementary null coordinate
give the Eddington–Finkelstein form of the metric wherever the radius differential
is nonzero. Its only free coefficient is fixed by the mass at the point. No division
by the lapse occurs, so this includes regular points of a horizon.

It suffices to test the horizontal vacuum equation above one fixed fibre point
on a neighbourhood in the base. Only the scalar curvature at that fibre point
enters the formula. Neither a vertical field equation nor an orientation is required.

## ii. Key results

* `horizontal_vacuum_iff_exists_areal_coordinates` characterizes the local metric.

## iii. Table of contents

- A. Areal coordinates

## iv. References

The metric coefficient is normalized by `PseudoRiemannian.tangherliniMass`.
-/

public section

open Bundle Module Filter FiberBundle CovariantDerivative ContinuousLinearMap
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
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection (IB.prod IF) (B × F)) 1]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IB B) 1]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IF F) 1]

local notation "D" => pseudoLeviCivitaConnection (IB.prod IF) (B × F)
local notation "DB" => pseudoLeviCivitaConnection IB B
local notation "DF" => pseudoLeviCivitaConnection IF F

/-!
## A. Areal coordinates
-/

variable [Fact (finrank ℝ EB = 2)]
  [IsContMDiffPseudoRiemannianBundle IB 2 EB (TangentSpace IB : B → Type _)]
  {f : B → ℝ} (hW : IsWarpedProduct IB IF F f) {b : B} {q : F} {n : ℕ} {Λ : ℝ}

include hW

/-- Local vacuum normal form, including at a null radius gradient. The two coordinates
are on the base. The formula determines the total metric, with the original fibre
left unchanged. The mass is computed at the centre of the chart. -/
lemma horizontal_vacuum_iff_exists_areal_coordinates (hp : IB.IsInteriorPoint b)
    (hi : PseudoInnerProductSpace.index (TangentSpace IB b) = 1)
    (hd : finrank ℝ EF = n + 1) (hf : ContMDiffAt IB 𝓘(ℝ) 2 f b) :
    let k := (DF).scalarCurvature q / (n * (n + 1) : ℝ)
    let m := tangherliniMass n k Λ (f b) (pseudoInner ℝ (gradient IB f b) (gradient IB f b))
    mvfderiv IB f b ≠ 0 ∧
    (∀ᶠ y in 𝓝 b, ∀ u w : TangentSpace IB y,
      (D).einsteinTensor (y, q) (inlT IB IF (y, q) u) (inlT IB IF (y, q) w) +
        Λ * pseudoInner ℝ (inlT IB IF (y, q) u) (inlT IB IF (y, q) w) = 0) ↔
    ∃ v : B → ℝ, IsLocalDiffeomorphAt IB 𝓘(ℝ, ℝ × ℝ) 2 (fun y ↦ (v y, f y)) b ∧
      ∀ᶠ y in 𝓝 b, ∀ (z : F) (u w : TangentSpace IB y) (a c : TangentSpace IF z),
        pseudoInner ℝ (inlT IB IF (y, z) u + inrT IB IF (y, z) a)
          (inlT IB IF (y, z) w + inrT IB IF (y, z) c) =
          mvfderiv IB v y u * mvfderiv IB f y w + mvfderiv IB f y u * mvfderiv IB v y w -
          (k - 2 * m / f y ^ n - 2 * Λ * f y ^ 2 / ((n + 1) * (n + 2))) *
            (mvfderiv IB v y u * mvfderiv IB v y w) + f y ^ 2 * pseudoInner ℝ a c := by
  let k := (DF).scalarCurvature q / (n * (n + 1) : ℝ)
  let A := fun y ↦ pseudoInner ℝ (gradient IB f y) (gradient IB f y)
  let mass := fun y ↦ tangherliniMass n k Λ (f y) (A y)
  have hc := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := B) IB
  have hf' := (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf
  have : Nontrivial EF := Module.nontrivial_of_finrank_eq_succ hd
  have hF := (DF).scalarCurvature_eq_normalized hd q
  have he (y : B) (hy : ContMDiffAt IB 𝓘(ℝ) 2 f y) :=
    hW.einsteinTensor_inlT_add_smul_eq_zero_iff_of_finrank_eq_two
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (IB.prod IF))
      hc (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection IF)
      Fact.out (x := (y, q)) hF hy Λ
  have ha : ∀ᶠ y in 𝓝 b, MDiffAt A y := hf'.mono fun _ hy ↦
    hy.mdifferentiableAt_gradient.pseudoInner_bundle hy.mdifferentiableAt_gradient
  have hmiff := eventuallyEq_tangherliniMass_iff n k Λ (hW.ne_zero b)
    (hf'.mono fun _ hy ↦ hy.mdifferentiableAt two_ne_zero) ha
  constructor
  · rintro ⟨hne, h⟩
    have hr := (hf'.and h).mono fun y hy ↦ (he y hy.1).mp hy.2
    have hm : mass =ᶠ[𝓝 b] fun _ ↦ mass b := by
      apply hmiff.mpr
      filter_upwards [hf', hr] with y hy hry
      intro u
      rw [hd] at hry
      unfold A
      rw [hc.isPseudoMetricCompatible.mvfderiv_gradient_sq_of_hessian hy hry.1, hry.2]
      push_cast
      ring
    have hs : ∀ᶠ y in 𝓝 b, ∃ t : ℝ, ∀ u w : TangentSpace IB y,
        ((DB).hessian (trivial IB B ℝ) f y u w : ℝ) = t * pseudoInner ℝ u w := by
      filter_upwards [hr] with y hy
      refine ⟨laplacian IB f y / 2, fun u w ↦ ?_⟩
      rw [hy.1]
      rfl
    obtain ⟨v, hv, hg⟩ := (exists_null_coordinates_iff_of_hessian hc hp hi hf hs).mp hne
    refine ⟨v, hv, ?_⟩
    filter_upwards [hg, hm] with y hy hy'
    intro z u w a c
    have hl := (tangherliniMass_eq_iff (n := n) (k := k) (Λ := Λ) (a := A y)
      (hW.ne_zero y)).mp hy'
    rw [hW.inner_inlT_add_inrT, hy]
    exact congrArg (fun t ↦ mvfderiv IB v y u * mvfderiv IB f y w +
      mvfderiv IB f y u * mvfderiv IB v y w - t * (mvfderiv IB v y u * mvfderiv IB v y w) +
        f y ^ 2 * pseudoInner ℝ a c) hl
  · rintro ⟨v, hv, hg⟩
    refine ⟨hv.mvfderiv_snd_ne_zero two_ne_zero, ?_⟩
    have hv' : ContMDiffAt IB 𝓘(ℝ) 2 v b :=
      ((contMDiffAt_prod_module_iff _).mp hv.contMDiffAt).1
    have hp' : ∀ᶠ y in 𝓝 b,
        pseudoInner ℝ (gradient IB v y) (gradient IB v y) = 0 ∧
        pseudoInner ℝ (gradient IB v y) (gradient IB f y) = 1 ∧ mass y = mass b := by
      filter_upwards [hg] with y hy
      unfold mass A
      rw [tangherliniMass_eq_iff (hW.ne_zero y)]
      have hy' : finrank ℝ (TangentSpace IB y) = 2 := (Fact.out : finrank ℝ EB = 2)
      apply (PseudoInnerProductSpace.inner_eq_null_iff hy').mp
      intro u w
      have h := hy q u w 0 0
      rw [hW.inner_inlT_add_inrT, add_left_inj] at h
      rw [inner_gradient_left, inner_gradient_left, inner_gradient_left, inner_gradient_left]
      exact h
    have hm := hmiff.mp (hp'.mono fun _ hy ↦ hy.2.2)
    filter_upwards [hf', (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hv', hm,
      hp'.eventually_nhds] with y hy hy' ha' hpair
    have hh := hessian_eq_smul_of_null_gradient hc hy' hy
      (hpair.mono fun _ hz ↦ ⟨hz.1, hz.2.1⟩) ha'
    have hl := hc.laplacian_eq_of_hessian_eq_smul hy hh
    rw [show finrank ℝ EB = 2 from Fact.out, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero] at hl
    apply (he y hy).mpr
    refine ⟨by rw [hl]; exact hh, ?_⟩
    rw [hl, hd]
    unfold k A
    push_cast
    ring

end PseudoRiemannian.IsWarpedProduct
