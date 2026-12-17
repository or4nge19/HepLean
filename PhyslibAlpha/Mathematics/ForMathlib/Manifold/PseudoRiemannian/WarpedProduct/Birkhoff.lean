/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Surface
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.Mass

/-!
# The Birkhoff symmetry of warped products

## i. Overview

On a surface the area dual of the gradient of the warping function is tangent to its
level sets. Its horizontal lift is the Kodama vector field, with sign chosen by the
orientation. The Killing equation for this field is equivalent to pure trace of the
horizontal Ricci tensor. The fibre can have any positive dimension and any signature.

In vacuum this gives a Killing field over an oriented base and a local Killing field
near every point without an orientability hypothesis. The field vanishes precisely at
critical points of the radius. In particular a null, nonzero gradient still gives a
nonzero symmetry. For constant radius the construction gives the zero field.

## ii. Key results

* `lieDerivativeMetric_liftB_eq_zero_iff` transports the Killing equation for base fields
  preserving the warping function.
* `lieDerivativeMetric_areaDual_lift_eq_zero_iff` characterizes the symmetry by Ricci curvature.
* `isKilling_liftB_areaDual_of_vacuum` gives the oriented version.
* `exists_local_killing_of_vacuum` needs vacuum only in a neighbourhood.
* `IsReducedEinsteinAt.cov_areaDual_gradient` gives the derivative in terms of the mass.

## iii. Table of contents

- A. Lifting a symmetry
- B. Horizontal Ricci curvature
- C. Vacuum
- D. The derivative of the symmetry

## iv. References

The Ricci formula used here is proved in `IsWarpedProduct.ricci_inlT_inlT`.
-/

public section

open Bundle Module NormedSpace Filter FiberBundle CovariantDerivative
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
  {f : B → ℝ} (hW : IsWarpedProduct IB IF F f) {p : B × F}

include hW

/-!
## A. Lifting a symmetry
-/

/-- A horizontal field preserving the warping function satisfies the Killing equation
at a point precisely when its projection does. -/
lemma lieDerivativeMetric_liftB_eq_zero_iff {X : Π x : B, TangentSpace IB x}
    (hf : MDiffAt f p.1) (hX : MDiffAt (T% X) p.1) (h : mvfderiv IB f p.1 (X p.1) = 0) :
    lieDerivativeMetric (IB.prod IF) (liftB IB IF X) p = 0 ↔
      lieDerivativeMetric IB X p.1 = 0 := by
  have hc := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := B × F) (IB.prod IF)
  have hB := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := B) IB
  have hF := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := F) IF
  have hd : MDiffAt (T% (liftB IB IF (F := F) X)) p := mdifferentiableAt_liftB hX
  have he (a b : TangentSpace IB p.1) (v w : TangentSpace IF p.2) :
      lieDerivativeMetric (IB.prod IF) (liftB IB IF X) p
        (inlT IB IF p a + inrT IB IF p v) (inlT IB IF p b + inrT IB IF p w) =
        lieDerivativeMetric IB X p.1 a b := by
    rw [lieDerivativeMetric_eq_cov hc.isPseudoMetricCompatible hc.torsion hd,
      lieDerivativeMetric_eq_cov hB.isPseudoMetricCompatible hB.torsion hX]
    simp only [map_add, hW.cov_liftB_inlT hc hB hF hf hX,
      hW.cov_liftB_inrT hc hB hF hf hX, h, zero_div, zero_smul, add_zero, pseudoInner_add_left,
      pseudoInner_add_right, hW.inner_inlT_inlT, hW.inner_inlT_inrT, hW.inner_inrT_inlT]
  constructor
  · intro h'
    ext u v
    rw [← he u v 0 0, h']
    rfl
  · intro h'
    ext u v
    rw [← inlT_add_inrT p u, ← inlT_add_inrT p v, he, h']
    rfl

/-!
## B. Horizontal Ricci curvature
-/

variable [T2Space B] [T2Space F] [Nontrivial EF] [Fact (finrank ℝ EB = 2)]
  [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  [ContMDiffVectorBundle 2 (EB × EF) (TangentSpace (IB.prod IF) : B × F → Type _) (IB.prod IF)]
  [IsContMDiffPseudoRiemannianBundle IB 2 EB (TangentSpace IB : B → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IB B) 1]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection (IB.prod IF) (B × F)) 1]

/-- Pointwise criterion for the Kodama field. The horizontal restriction of Ricci
alone controls this symmetry, with no curvature assumption on the fibre. -/
lemma lieDerivativeMetric_areaDual_lift_eq_zero_iff
    {o : B → Orientation ℝ EB (Fin 2)} {U : Set B}
    (ho : Manifold.IsOrientationOn IB o U) (hU : IsOpen U) (hp : p.1 ∈ U)
    (hf : ContMDiffAt IB 𝓘(ℝ) 2 f p.1) :
    lieDerivativeMetric (IB.prod IF)
      (liftB IB IF (fun b ↦ areaDual (o b) (gradient IB f b))) p = 0 ↔
      ∃ c : ℝ, ∀ u v : TangentSpace IB p.1,
        (pseudoLeviCivitaConnection (IB.prod IF) (B × F)).ricci p
          (inlT IB IF p u) (inlT IB IF p v) = c * pseudoInner ℝ u v := by
  have hc := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := B × F) (IB.prod IF)
  have hB := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := B) IB
  have hF := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := F) IF
  have hd := (cov_areaDual hB.isPseudoMetricCompatible ho hU hp hf.mdifferentiableAt_gradient).1
  rw [hW.lieDerivativeMetric_liftB_eq_zero_iff (hf.mdifferentiableAt two_ne_zero) hd
    (mvfderiv_areaDual_gradient _ _ _), lieDerivativeMetric_areaDual_gradient_eq_zero_iff
      hB ho hU hp hf]
  let D := pseudoLeviCivitaConnection IB B
  have hRic := hB.isPseudoMetricCompatible.ricci_eq_smul_of_finrank_eq_two Fact.out p.1
  have he (u v : TangentSpace IB p.1) :
      (pseudoLeviCivitaConnection (IB.prod IF) (B × F)).ricci p (inlT IB IF p u) (inlT IB IF p v) =
        D.scalarCurvature p.1 / 2 * pseudoInner ℝ u v -
          finrank ℝ EF / f p.1 * (D.hessian (trivial IB B ℝ) f p.1 u v : ℝ) := by
    rw [hW.ricci_inlT_inlT hc hB hF hf, hRic]
    rfl
  constructor
  · rintro ⟨c, h⟩
    refine ⟨D.scalarCurvature p.1 / 2 - finrank ℝ EF / f p.1 * c, fun u v ↦ ?_⟩
    rw [he, show (D.hessian (trivial IB B ℝ) f p.1 u v : ℝ) = _ from h u v]
    ring
  · rintro ⟨c, h⟩
    have hn : (finrank ℝ EF : ℝ) / f p.1 ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') (hW.ne_zero p.1)
    refine ⟨(D.scalarCurvature p.1 / 2 - c) / (finrank ℝ EF / f p.1), fun u v ↦ ?_⟩
    have hh := h u v
    rw [he] at hh
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination -hh

/-!
## C. Vacuum
-/

variable {Λ κ : ℝ}

/-- The Kodama field solves the Killing equation on any oriented part of the base.
The vacuum equation is needed only at the given point. -/
lemma lieDerivativeMetric_areaDual_lift_eq_zero_of_vacuum
    {o : B → Orientation ℝ EB (Fin 2)} {U : Set B}
    (ho : Manifold.IsOrientationOn IB o U) (hU : IsOpen U) (hp : p.1 ∈ U)
    (hf : ContMDiffAt IB 𝓘(ℝ) 2 f p.1)
    (h : (pseudoLeviCivitaConnection (IB.prod IF) (B × F)).einsteinTensor p +
      (Λ • PseudoInnerProductSpace.pseudoInnerSL : TangentSpace (IB.prod IF) p →L[ℝ]
        TangentSpace (IB.prod IF) p →L[ℝ] ℝ) = 0) :
    lieDerivativeMetric (IB.prod IF)
      (liftB IB IF (fun b ↦ areaDual (o b) (gradient IB f b))) p = 0 := by
  apply (hW.lieDerivativeMetric_areaDual_lift_eq_zero_iff ho hU hp hf).mpr
  have hd : finrank ℝ (EB × EF) ≠ 2 := by
    have hpos : 0 < finrank ℝ EF := Module.finrank_pos
    rw [finrank_prod, (Fact.out : finrank ℝ EB = 2)]
    omega
  refine ⟨2 * Λ / ((finrank ℝ (EB × EF) : ℝ) - 2), fun u v ↦ ?_⟩
  rw [(einsteinTensor_add_smul_eq_zero_iff hd).mp h, ← hW.inner_inlT_inlT p u v]
  rfl

/-- On an oriented base the local symmetries agree to give a Killing field on the
entire warped product. Neither time independence nor a metric normal form is assumed. -/
lemma isKilling_liftB_areaDual_of_vacuum
    (o : VectorBundleOrientation EB (TangentSpace IB : B → Type _) (Fin 2))
    (hf : ContMDiff IB 𝓘(ℝ) 2 f) (h : SatisfiesEinstein (IB.prod IF) (B × F) Λ κ 0) :
    IsKilling (IB.prod IF) (liftB IB IF (F := F)
      (fun b ↦ areaDual (I := IB) (o b) (gradient IB f b))) := by
  have ho := o.isOrientationOn_univ IB
  have hB := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := B) IB
  refine ⟨fun p ↦ mdifferentiableAt_liftB ?_, funext fun p ↦ ?_⟩
  · exact (cov_areaDual hB.isPseudoMetricCompatible ho isOpen_univ (Set.mem_univ p.1)
      (hf p.1).mdifferentiableAt_gradient).1
  · exact hW.lieDerivativeMetric_areaDual_lift_eq_zero_of_vacuum ho isOpen_univ
      (Set.mem_univ p.1) (hf p.1) (satisfiesEinstein_zero_iff.mp h p)

/-- Local Birkhoff symmetry without a global orientation. Near every point the lift
preserves the radius and solves the Killing equation. It is nonzero exactly where the
differential of the radius is nonzero. -/
lemma exists_local_killing_of_vacuum (p : B × F)
    (hf : ContMDiffAt IB 𝓘(ℝ) 2 f p.1)
    (h : ∀ᶠ y in 𝓝 p, (pseudoLeviCivitaConnection (IB.prod IF) (B × F)).einsteinTensor y +
      (Λ • PseudoInnerProductSpace.pseudoInnerSL : TangentSpace (IB.prod IF) y →L[ℝ]
        TangentSpace (IB.prod IF) y →L[ℝ] ℝ) = 0) :
    ∃ K : Π b : B, TangentSpace IB b, ∀ᶠ y in 𝓝 p,
      MDiffAt (T% (liftB IB IF (F := F) K)) y ∧
      lieDerivativeMetric (IB.prod IF) (liftB IB IF K) y = 0 ∧
      mvfderiv IB f y.1 (K y.1) = 0 ∧
      (liftB IB IF K y = 0 ↔ mvfderiv IB f y.1 = 0) ∧
      pseudoInner ℝ (liftB IB IF K y) (liftB IB IF K y) =
        (-1 : ℝ) ^ PseudoInnerProductSpace.index (TangentSpace IB y.1) *
          pseudoInner ℝ (gradient IB f y.1) (gradient IB f y.1) := by
  let e := finBasisOfFinrankEq ℝ EB (Fact.out : finrank ℝ EB = 2)
  let o := fun b : B ↦ if 0 < (tangentCoordChange IB p.1 b b).det then
    e.orientation else -e.orientation
  have ho : Manifold.IsOrientationOn IB o (extChartAt IB p.1).source :=
    Manifold.isOrientationOn_of_eventually_eq IB fun _ hb ↦
      (Manifold.eventually_ite_det_tangentCoordChange IB hb e.orientation).filter_mono
        nhdsWithin_le_nhds
  let K := fun b ↦ areaDual (o b) (gradient IB f b)
  refine ⟨K, ?_⟩
  filter_upwards [continuousAt_fst.eventually (extChartAt_source_mem_nhds (I := IB) p.1),
    continuousAt_fst.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf),
    h] with y hy hf' h'
  have hB := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := B) IB
  have hu := isOpen_extChartAt_source (I := IB) p.1
  have hd : MDiffAt (T% K) y.1 :=
    (cov_areaDual hB.isPseudoMetricCompatible ho hu hy hf'.mdifferentiableAt_gradient).1
  refine ⟨mdifferentiableAt_liftB hd,
    hW.lieDerivativeMetric_areaDual_lift_eq_zero_of_vacuum ho hu hy hf' h',
    mvfderiv_areaDual_gradient _ _ _, ?_, ?_⟩
  · rw [liftB_apply, ← gradient_eq_zero_iff, ← areaDual_eq_zero_iff (o y.1)]
    constructor
    · intro hz
      have he := congrArg (mfderiv (IB.prod IF) IB Prod.fst y) hz
      rw [mfderiv_fst_inlT, map_zero] at he
      exact he
    · exact fun hz ↦ (congrArg (inlT IB IF y) hz).trans (map_zero _)
  · rw [liftB_apply, hW.inner_inlT_inlT]
    exact inner_areaDual_areaDual _ _ _

end PseudoRiemannian.IsWarpedProduct

/-!
## D. The derivative of the symmetry
-/

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] [Fact (finrank ℝ E = 2)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The full derivative on the base is half the radial derivative of the Tangherlini
lapse times the area dual. The reduced vacuum equations give this identity also at
a critical radius, where differentiating the first integral alone would lose it. -/
lemma IsReducedEinsteinAt.cov_areaDual_gradient {n : ℕ} {k Λ : ℝ} {f : M → ℝ} {x : M}
    (h : IsReducedEinsteinAt cov (n + 1) (n * k) Λ f x) (hc : cov.IsPseudoMetricCompatible)
    {o : M → Orientation ℝ E (Fin 2)} {U : Set M}
    (ho : Manifold.IsOrientationOn I o U) (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hr : f x ≠ 0) (u : TangentSpace I x) :
    let m := tangherliniMass n k Λ (f x) (pseudoInner ℝ (gradient I f x) (gradient I f x))
    cov (fun y ↦ areaDual (o y) (gradient I f y)) x u =
      (n * m / f x ^ (n + 1) - 2 * Λ * f x / ((n + 1) * (n + 2))) • areaDual (o x) u := by
  rw [cov_areaDual_gradient_of_hessian hc ho hU hx hf h.hessian_eq]
  congr 1
  rw [h.laplacian_eq, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  simp only [tangherliniMass, pow_add, pow_one]
  field_simp
  ring

end PseudoRiemannian
