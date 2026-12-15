/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Causal
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.LocalTime
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Neg

/-!
# Causality of warped products

On a warped product `B ×_f F` with `F` negative definite, time-oriented by the horizontal lift of a
time orientation `TB` of `B`, a causal curve moves in `F` at most at speed `√(g_B(ȧ, ȧ)) / f`: the
vertical part `w` of a future causal vector `a + w` has `-f² g_F(w, w) ≤ g_B(a, a)`. Hence, for a
function `τ` on `B` growing at least like this bound and a function `ζ` on `F`, `1`-Lipschitz for
`-g_F`, `τ ∘ π_B + ζ ∘ π_F` does not decrease along the causal relation. For a Robertson–Walker
spacetime `dt² - s(t)² h` with `h` Riemannian, `τ` is the conformal time `∫ dt / s`: a causal curve
travels in `F` no farther than the conformal time it uses
(`PseudoRiemannian.RobertsonWalker.arccos_inner_le_of_causalLE`).

## i. Overview

Negating the three metrics of a warped product gives a warped product
(`PseudoRiemannian.IsWarpedProduct.negMetric`), which carries O'Neill's warped products, with a
Riemannian fibre, to this convention.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`.

## ii. Key results

* `PseudoRiemannian.IsWarpedProduct.negMetric`: `-g` is the warped product of `-g_B` and `-g_F`.
* `PseudoRiemannian.IsWarpedProduct.causalLE_le`: `τ ∘ π_B + ζ ∘ π_F` is non-decreasing along
  the causal relation.

## iii. Table of contents

- A. Causality of warped products

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Definition 7.33 (warped products) and chapter 14 (causality).
-/

/-!
## A. Causality of warped products
-/

public section

open Set Function PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  [∀ b : B, PseudoInnerProductSpace ℝ (TangentSpace IB b)]
  [∀ p : F, PseudoInnerProductSpace ℝ (TangentSpace IF p)]
  [∀ x : B × F, PseudoInnerProductSpace ℝ (TangentSpace (IB.prod IF) x)]
  {f : B → ℝ}

/-- Negating the metrics of base, fibre and total space of a warped product gives a warped
product with the same warping function. -/
lemma IsWarpedProduct.negMetric (hW : IsWarpedProduct IB IF F f) :
    letI := negMetric IB B
    letI := negMetric IF F
    letI := negMetric (IB.prod IF) (B × F)
    IsWarpedProduct IB IF F f := by
  have hpos := hW.pos
  have hinner (x : B × F) (u v : TangentSpace (IB.prod IF) x) :
      (letI := PseudoRiemannian.negMetric (IB.prod IF) (B × F); pseudoInner ℝ u v) =
        (letI := PseudoRiemannian.negMetric IB B;
          pseudoInner ℝ (mfderiv (IB.prod IF) IB Prod.fst x u)
            (mfderiv (IB.prod IF) IB Prod.fst x v)) +
        f x.1 ^ 2 * (letI := PseudoRiemannian.negMetric IF F;
          pseudoInner ℝ (mfderiv (IB.prod IF) IF Prod.snd x u)
            (mfderiv (IB.prod IF) IF Prod.snd x v)) := by
    simp only [pseudoInner_rescale]
    rw [hW.inner_eq x u v]
    ring
  let _ := PseudoRiemannian.negMetric IB B
  let _ := PseudoRiemannian.negMetric IF F
  let _ := PseudoRiemannian.negMetric (IB.prod IF) (B × F)
  exact ⟨hpos, hinner⟩

/-- Monotone functions of warped products: on `B ×_f F`, for a cone structure whose cones are
future causal for the horizontal lift of `TB`, the function `τ ∘ π_B + ζ ∘ π_F` is non-decreasing
along the causal relation `J` when the metric of `F` is negative semidefinite, `ζ` is `1`-Lipschitz
for `-g_F` (`(dζ w)² ≤ -g_F(w, w)`), and `τ` grows at least like proper length over `f` on future
causal vectors of `B` (`dτ(v) ≥ 0` and `g_B(v, v) ≤ f² (dτ v)²`). A future causal `u = a + w` has
`a` future causal in `B` and `-f² g_F(w, w) ≤ g_B(a, a)`, so `|dζ(w)| ≤ dτ(a)`. -/
lemma IsWarpedProduct.causalLE_le [IsManifold IB 1 B] [IsManifold IF 1 F]
    (hW : IsWarpedProduct IB IF F f)
    {TB : Π b : B, TangentSpace IB b} {τ : B → ℝ} {ζ : F → ℝ}
    (hτ : ContMDiff IB 𝓘(ℝ) 1 τ) (hζ : ContMDiff IF 𝓘(ℝ) 1 ζ)
    (hF : ∀ (p : F) (w : TangentSpace IF p), pseudoInner ℝ w w ≤ 0)
    (hdζ : ∀ (p : F) (w : TangentSpace IF p), mvfderiv IF ζ p w ^ 2 ≤ -pseudoInner ℝ w w)
    (hdτ : ∀ (b : B) (v : TangentSpace IB b), IsFutureCausal (TB b) v →
      0 ≤ mvfderiv IB τ b v ∧ pseudoInner ℝ v v ≤ f b ^ 2 * mvfderiv IB τ b v ^ 2)
    {C : Manifold.ConeStructure (IB.prod IF) (B × F)}
    (hC : ∀ x, ∀ u ∈ C.cone x, IsFutureCausal (liftB IB IF TB x) u)
    {p q : B × F} (h : C.CausalLE p q) :
    τ p.1 + ζ p.2 ≤ τ q.1 + ζ q.2 := by
  refine h.le_of_mvfderiv_nonneg (f := fun x : B × F ↦ τ x.1 + ζ x.2)
    ((hτ.comp contMDiff_fst).add (hζ.comp contMDiff_snd)) (ContinuousLinearMap.id ℝ ℝ)
    fun x u hu' ↦ ?_
  have hu := hC x u hu'
  rw [ContinuousLinearMap.id_apply]
  set a := mfderiv (IB.prod IF) IB Prod.fst x u
  set w := mfderiv (IB.prod IF) IF Prod.snd x u
  have hτx : MDiffAt (fun y : B × F ↦ τ y.1) x :=
    ((hτ.comp contMDiff_fst) x).mdifferentiableAt one_ne_zero
  have hζx : MDiffAt (fun y : B × F ↦ ζ y.2) x :=
    ((hζ.comp contMDiff_snd) x).mdifferentiableAt one_ne_zero
  have hd : mvfderiv (IB.prod IF) (fun y ↦ τ y.1 + ζ y.2) x u =
      mvfderiv IB τ x.1 a + mvfderiv IF ζ x.2 w := by
    rw [show (fun y : B × F ↦ τ y.1 + ζ y.2) = (fun y ↦ τ y.1) + (fun y ↦ ζ y.2) from rfl,
      mvfderiv_add hτx hζx, add_apply, mvfderiv_comp_fst, mvfderiv_comp_snd]
  rw [hd]
  have huu : pseudoInner ℝ u u = pseudoInner ℝ a a + f x.1 ^ 2 * pseudoInner ℝ w w :=
    hW.inner_eq x u u
  have huT : pseudoInner ℝ u (liftB IB IF TB x) = pseudoInner ℝ a (TB x.1) := by
    rw [hW.inner_eq x u, mfderiv_fst_liftB, mfderiv_snd_liftB,
      pseudoInner_zero_right, mul_zero, add_zero]
  have hw0 := hF x.2 w
  have hf2 : 0 < f x.1 ^ 2 := pow_pos (hW.pos x.1) 2
  have haT : 0 < pseudoInner ℝ a (TB x.1) := huT ▸ hu.2
  have haa : 0 ≤ pseudoInner ℝ a a := by
    have := hu.1.1
    nlinarith
  have ha : IsFutureCausal (TB x.1) a := ⟨⟨haa, fun h0 ↦ by
    rw [h0, pseudoInner_zero_left] at haT
    exact lt_irrefl 0 haT⟩, haT⟩
  obtain ⟨h1, h2⟩ := hdτ x.1 a ha
  have hww : -pseudoInner ℝ w w ≤ mvfderiv IB τ x.1 a ^ 2 := by
    have := hu.1.1
    have h3 : f x.1 ^ 2 * -pseudoInner ℝ w w ≤ f x.1 ^ 2 * mvfderiv IB τ x.1 a ^ 2 := by linarith
    exact le_of_mul_le_mul_left h3 hf2
  have h4 := (hdζ x.2 w).trans hww
  nlinarith [sq_nonneg (mvfderiv IB τ x.1 a + mvfderiv IF ζ x.2 w)]

end PseudoRiemannian
