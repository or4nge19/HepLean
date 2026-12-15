/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.RobertsonWalker
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.Causal

/-!
# The causal speed bound in a round Robertson–Walker metric

## i. Overview

On the warped product `g` of a time axis `(J, -dt²)` and the round sphere `Sⁿ ⊆ V`, `J ×_f Sⁿ`,
time-oriented by `∂_t`, the velocity of a differentiable curve `(t(s), x(s))` is future causal for
the spacetime metric `-g = dt² - f² g_{Sⁿ}` iff `t' > 0` and `f(t)² ‖x'‖² ≤ t'²`, where `x'` is
computed in `V`: in conformal time `η` the angular speed is at most one.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`. The
warped product `g` is O'Neill's, and the causal predicates are those of the spacetime metric `-g`
(`PseudoRiemannian.negMetric`), so that their physical meaning is his.

## ii. Key results

* `PseudoRiemannian.RobertsonWalker.isFutureCausal_velocity_iff`: the causal speed bound.

## iii. Table of contents

- A. The causal speed bound in a round Robertson–Walker metric

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.RobertsonWalker`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.Causal`
-/

/-!
## A. The causal speed bound in a round Robertson–Walker metric
-/

public section

open TopologicalSpace PseudoRiemannian Function
open scoped Manifold ContDiff

namespace PseudoRiemannian.RobertsonWalker

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (Module.finrank ℝ V = n + 1)] {J : Opens ℝ}
local notation "S" => Metric.sphere (0 : V) 1
local notation "Iₜ" => 𝓘(ℝ, ℝ)
local notation "Iₛ" => 𝓡 n
local notation "Iₘ" => (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 n))

/-- For any differentiable curve in a round Robertson–Walker metric `g`, the velocity is
future causal for `-g` exactly when coordinate time increases and the spatial speed obeys the
bound in conformal time. The spatial speed is computed in the ambient inner product space. -/
lemma isFutureCausal_velocity_iff {f : J → ℝ}
    [∀ p : J × S, PseudoInnerProductSpace ℝ (TangentSpace Iₘ p)]
    (hW : letI := (base J).toPseudoInnerProductSpace
      IsWarpedProduct Iₜ Iₛ S f)
    {γ : ℝ → J × S} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) Iₘ γ t) :
    (letI := negMetric Iₘ (J × S);
      PseudoInnerProductSpace.IsFutureCausal (liftB Iₜ Iₛ (unitTime J) (γ t))
        (velocity Iₘ γ t).2) ↔
      0 < deriv (fun u ↦ ((γ u).1 : ℝ)) t ∧
        f (γ t).1 ^ 2 * ‖deriv (fun u ↦ ((γ u).2 : V)) t‖ ^ 2 ≤
          deriv (fun u ↦ ((γ u).1 : ℝ)) t ^ 2 := by
  let _ := (base J).toPseudoInnerProductSpace
  let v : TangentSpace Iₘ (γ t) := (velocity Iₘ γ t).2
  let b := mfderiv Iₘ Iₜ Prod.fst (γ t) v
  let w := mfderiv Iₘ Iₛ Prod.snd (γ t) v
  have hb := hasDerivAt_comp_velocity (I := Iₜ) (f := id ∘ (Subtype.val : J → ℝ))
    ((contMDiff_subtype_val (n := 1) _).mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_fst.comp t hγ)
  rw [velocity_comp_left mdifferentiableAt_fst hγ, Opens.mvfderiv_comp_val] at hb
  have hb' : deriv (fun u ↦ ((γ u).1 : ℝ)) t = tangentSpaceCastModel Iₜ (γ t).1 b := by
    simpa only [Function.comp_def, id_eq, fderiv_id, ContinuousLinearMap.id_apply, b, v] using
        hb.deriv
  have hw := hasDerivAt_comp_velocity (I := Iₛ) (f := (Subtype.val : S → V))
    ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero)
        (mdifferentiableAt_snd.comp t hγ)
  rw [velocity_comp_left mdifferentiableAt_snd hγ] at hw
  have hw' : pseudoInner ℝ w w = ‖deriv (fun u ↦ ((γ u).2 : V)) t‖ ^ 2 := by
    calc
      pseudoInner ℝ w w = pseudoInner ℝ (mvfderiv Iₛ (Subtype.val : S → V) (γ t).2 w)
          (mvfderiv Iₛ (Subtype.val : S → V) (γ t).2 w) :=
        (isQuadricImmersion_coe_sphere (V := V) (n := n)).inner_metric (γ t).2 w w
      _ = _ := by
          rw [pseudoInner_eq_inner, real_inner_self_eq_norm_sq]; exact congrArg
            (fun ξ : V ↦ ‖ξ‖ ^ 2) hw.deriv.symm
  have hnorm := hW.inner_eq (γ t) v v
  change pseudoInner ℝ v v = pseudoInner ℝ b b + f (γ t).1 ^ 2 * pseudoInner ℝ w w at hnorm
  rw [inner_base, timeForm_apply, ← hb', hw', ← sq] at hnorm
  have horient : pseudoInner ℝ v (liftB Iₜ Iₛ (unitTime J) (γ t)) =
      -deriv (fun u ↦ ((γ u).1 : ℝ)) t := by
    rw [hW.inner_eq (γ t) v _, mfderiv_fst_liftB, mfderiv_snd_liftB,
      pseudoInner_zero_right, mul_zero, add_zero, inner_base, unitTime,
      ContinuousLinearEquiv.apply_symm_apply, timeForm_apply, mul_one, ← hb']
  change (letI := negMetric Iₘ (J × S); PseudoInnerProductSpace.IsFutureCausal _ v) ↔ _
  rw [PseudoInnerProductSpace.isFutureCausal_rescale_neg_iff]
  constructor
  · intro h
    exact ⟨by linarith [h.2], by linarith [h.1.1]⟩
  · rintro ⟨ht, he⟩
    have htime : pseudoInner ℝ v (liftB Iₜ Iₛ (unitTime J) (γ t)) < 0 := by linarith
    refine ⟨⟨by linarith, ?_⟩, htime⟩
    intro h
    simp [h, pseudoInner_zero_left] at htime

end PseudoRiemannian.RobertsonWalker
