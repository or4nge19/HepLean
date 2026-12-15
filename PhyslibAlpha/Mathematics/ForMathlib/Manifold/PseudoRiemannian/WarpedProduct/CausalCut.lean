/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.ConformalSpeed
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Euclidean.Angle.Unoriented.GreatCircle
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric.SphereAngle
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PartitionOfUnity

/-!
# Causality in spatially closed Robertson–Walker metrics

Let `g` be the warped product `J ×_f Sⁿ` of a time axis `(J, -dt²)` and the round sphere `Sⁿ`,
and consider the spacetime `-g = dt² - f² g_{Sⁿ}`, time-oriented by `∂_t`, with `η` a conformal
time (`η' = 1 / f`).

## i. Overview

Along the causal relation the
angular separation is bounded by the elapsed conformal time, and when `J` is an interval and
`n ≥ 1` this bound characterizes the causal relation: `(u, x)` causally precedes `(v, y)` iff
`arccos ⟪x, y⟫ ≤ η v - η u`. Nothing is assumed of the scale `f` beyond positivity, so the
statement covers expanding, contracting and static metrics on bounded or unbounded intervals.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`. The
warped product `g` is O'Neill's Robertson–Walker metric, and the causal relation is that of `-g`
(`PseudoRiemannian.negMetric`).

## ii. Key results

* `PseudoRiemannian.RobertsonWalker.strictMonoOn_conformalParameter`: a primitive of `1 / f` is
  strictly increasing.
* `PseudoRiemannian.RobertsonWalker.arccos_inner_le_of_causalLE`: angular separation is bounded
  by elapsed conformal time along the causal relation `J` of every cone structure whose cones are
  future causal for `∂_t`.
* `PseudoRiemannian.RobertsonWalker.causalLE_iff_arccos_inner_le`: the causal relation of a round
  Robertson–Walker metric, for the cone structure of its future causal cones.

## iii. Table of contents

- A. Causality in spatially closed Robertson–Walker metrics

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Definition 12.7 (Robertson–Walker spacetimes).
-/

/-!
## A. Causality in spatially closed Robertson–Walker metrics
-/

public section

open Set Filter Function Real TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian.RobertsonWalker

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (Module.finrank ℝ V = n + 1)] {J : Opens ℝ}
local notation "S" => Metric.sphere (0 : V) 1
local notation "Iₜ" => 𝓘(ℝ, ℝ)
local notation "Iₛ" => 𝓡 n
local notation "Iₘ" => (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 n))

/-- A primitive of an inverse positive scale is a strictly increasing conformal-time
coordinate on a convex time set. Only positivity of the scale is used; for a warped product it
is `IsWarpedProduct.pos`. -/
lemma strictMonoOn_conformalParameter {f : J → ℝ} (hf : ∀ b, 0 < f b) {η : ℝ → ℝ}
    (hη : ∀ b : J, HasDerivAt η (f b)⁻¹ b) (hJ : Convex ℝ (J : Set ℝ)) :
    StrictMonoOn η (J : Set ℝ) :=
  strictMonoOn_of_deriv_pos hJ (fun t ht ↦ (hη ⟨t, ht⟩).continuousAt.continuousWithinAt)
    fun t ht ↦ by
      rw [(hη ⟨t, interior_subset ht⟩).deriv]
      exact inv_pos.mpr (hf _)

variable {f : J → ℝ} [∀ p : J × Metric.sphere (0 : V) 1,
    PseudoInnerProductSpace ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) p)]
  (hW : letI := (base J).toPseudoInnerProductSpace
    IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 n) (Metric.sphere (0 : V) 1) f)
  {η : ℝ → ℝ} (hη : ∀ b : J, HasDerivAt η (f b)⁻¹ b)
  (hηC : ContMDiff Iₜ 𝓘(ℝ) 1 (η ∘ (Subtype.val : J → ℝ)))

include hW hη hηC

/-- Angular separation is bounded by elapsed conformal time along the causal relation `J` of a
cone structure whose cones are future causal for `∂_t` and `-g`. -/
lemma arccos_inner_le_of_causalLE {C : Manifold.ConeStructure Iₘ (J × S)}
    (hC : ∀ p, ∀ w ∈ C.cone p, letI := negMetric Iₘ (J × S)
      PseudoInnerProductSpace.IsFutureCausal (liftB Iₜ Iₛ (unitTime J) p) w)
    {u v : J} {x y : S} (hc : C.CausalLE (u,x) (v,y)) :
    arccos (inner ℝ (y : V) (x : V)) ≤ η v - η u := by
  let _ := (base J).toPseudoInnerProductSpace
  have hW' := hW.negMetric
  have hy : ‖(y : V)‖ = 1 := by simp
  have hF (p : S) (w : TangentSpace Iₛ p) :
      (letI := negMetric Iₛ S; pseudoInner ℝ w w) ≤ 0 := by
    have h1 : pseudoInner ℝ w w = inner ℝ (mvfderiv Iₛ ((↑) : S → V) p w)
        (mvfderiv Iₛ ((↑) : S → V) p w) :=
      (isQuadricImmersion_coe_sphere (V := V) (n := n)).inner_metric p w w
    rw [PseudoInnerProductSpace.pseudoInner_rescale, h1, neg_one_mul, neg_nonpos]
    exact real_inner_self_nonneg
  have hdτ (b : J) (v : TangentSpace 𝓘(ℝ, ℝ) b)
      (hv : letI := negMetric Iₜ J; PseudoInnerProductSpace.IsFutureCausal (unitTime J b) v) :
      0 ≤ mvfderiv 𝓘(ℝ, ℝ) (η ∘ Subtype.val) b v ∧
        (letI := negMetric Iₜ J; pseudoInner ℝ v v) ≤ f b ^ 2 *
          mvfderiv 𝓘(ℝ, ℝ) (η ∘ Subtype.val) b v ^ 2 := by
    set cv := tangentSpaceCastModel 𝓘(ℝ, ℝ) b v
    have hsb := hW.pos b
    have hd : mvfderiv 𝓘(ℝ, ℝ) (η ∘ Subtype.val) b v = (f b)⁻¹ * cv := by
      rw [Opens.mvfderiv_comp_val, (hη b).hasFDerivAt.fderiv]
      simp [cv, mul_comm]
    have hvT := hv.2
    rw [PseudoInnerProductSpace.pseudoInner_rescale, inner_base, unitTime,
      ContinuousLinearEquiv.apply_symm_apply, timeForm_apply] at hvT
    have hcv : 0 < cv := by simpa [cv] using hvT
    rw [hd, PseudoInnerProductSpace.pseudoInner_rescale, inner_base, timeForm_apply]
    refine ⟨mul_nonneg (inv_pos.mpr hsb).le hcv.le, le_of_eq ?_⟩
    rw [mul_pow, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hsb.ne')]
    ring
  have hbound (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
      arccos (c * inner ℝ (y : V) (x : V)) - arccos c ≤
        η v - η u := by
    have hc' : |c| < 1 := by rw [abs_of_pos hc0]; exact hc1
    have hdζ (p : S) (w : TangentSpace Iₛ p) :
        mvfderiv Iₛ (fun z : S ↦ arccos (c * inner ℝ (y : V) (z : V))) p w ^ 2 ≤
          -(letI := negMetric Iₛ S; pseudoInner ℝ w w) := by
      simpa only [PseudoInnerProductSpace.pseudoInner_rescale, neg_one_mul, neg_neg] using
        mvfderiv_arccos_inner_sphere_sq_le (y : V) hy hc' p w
    have key := (letI := negMetric Iₜ J; letI := negMetric Iₛ S; letI := negMetric Iₘ (J × S)
      hW'.causalLE_le (TB := unitTime J) (τ := η ∘ Subtype.val)
        (ζ := fun z : S ↦ arccos (c * inner ℝ (y : V) (z : V))) hηC
        ((contMDiff_arccos_inner_sphere (y : V) hy hc').of_le (by simp)) hF hdζ hdτ hC hc)
    simp only [Function.comp_apply, real_inner_self_eq_norm_sq, hy, one_pow, mul_one] at key
    linarith
  have hlim : Tendsto (fun c : ℝ ↦ arccos (c * inner ℝ (y : V) (x : V)) - arccos c) (𝓝[<] 1)
      (𝓝 (arccos (1 * inner ℝ (y : V) (x : V)) - arccos 1)) :=
    (((continuous_arccos.comp (continuous_id.mul continuous_const)).sub
      continuous_arccos).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_mul, arccos_one, sub_zero] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with c hc
  exact hbound c hc.1 hc.2

/-- Exact causal order on a round Robertson–Walker spacetime `-g` over any open time interval, for
the cone structure of the future causal cones of `∂_t`. -/
lemma causalLE_iff_arccos_inner_le (hJ : Convex ℝ (J : Set ℝ)) (hr : 1 < Module.rank ℝ V)
    {C : Manifold.ConeStructure Iₘ (J × S)}
    (hC : ∀ (p : J × S) (w : TangentSpace Iₘ p), w ∈ C.cone p ↔ letI := negMetric Iₘ (J × S)
      PseudoInnerProductSpace.IsFutureCausal (liftB Iₜ Iₛ (unitTime J) p) w)
    {u v : J} {x y : S} :
    C.CausalLE (u,x) (v,y) ↔ arccos (inner ℝ (y : V) (x : V)) ≤ η v - η u := by
  let _ := (base J).toPseudoInnerProductSpace
  refine ⟨arccos_inner_le_of_causalLE hW hη hηC fun p w hw ↦ (hC p w).1 hw, fun had ↦ ?_⟩
  have hmono := strictMonoOn_conformalParameter hW.pos hη hJ
  let δ := arccos (inner ℝ (y : V) (x : V))
  have hδ : 0 ≤ δ := arccos_nonneg _
  have huv : (u : ℝ) ≤ v := (hmono.le_iff_le u.2 v.2).mp
    (sub_nonneg.mp (hδ.trans had))
  rcases huv.eq_or_lt with he | he
  · have huv' : u = v := Subtype.ext he
    subst v
    have h0 : δ = 0 := le_antisymm (by simpa only [sub_self] using had) hδ
    have hip := (real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere y)
      (norm_eq_of_mem_sphere x)).antisymm (arccos_eq_zero.mp h0)
    have hyx : y = x := Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
      (norm_eq_of_mem_sphere y) (norm_eq_of_mem_sphere x)).mp hip)
    subst y
    exact C.causalLE_refl _
  have htpos : 0 < η v - η u := sub_pos.mpr (hmono u.2 v.2 he)
  let k := δ / (η v - η u)
  have hk : k ∈ Icc 0 1 := ⟨div_nonneg hδ htpos.le, (div_le_one htpos).mpr had⟩
  obtain ⟨g, hg, hg0, hgend, hspeed⟩ := InnerProductGeometry.exists_unitSpeed_greatCircle
    (V := V) (m := n) hr x y
  obtain ⟨b, hb, hbval, hbder⟩ := Opens.exists_contDiff_eqOn_Icc hJ he
  let q (z : ℝ) := k * (η (b z) - η u)
  let γ (z : ℝ) := (b z, g (q z))
  have hq : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 q := contMDiff_const.mul
    ((hηC.comp (hb.of_le (by simp))).sub contMDiff_const)
  have hγ : ContMDiff 𝓘(ℝ) Iₘ 1 γ := (hb.of_le (by simp)).prodMk ((hg.of_le (by simp)).comp hq)
  have hbu : b u = u := Subtype.ext (hbval (left_mem_Icc.mpr he.le))
  have hbv : b v = v := Subtype.ext (hbval (right_mem_Icc.mpr he.le))
  have hu' : γ u = (u, x) := by
    change (b u, g (k * (η (b u) - η u))) = _
    simp only [hbu, sub_self, mul_zero, hg0]
  have hv' : γ v = (v, y) := by
    change (b v, g (k * (η (b v) - η u))) = _
    rw [hbv, div_mul_cancel₀ δ htpos.ne', hgend]
  have hprec := C.causalPrec_of_contMDiff he hγ fun z hz ↦
    (hC (γ z) (velocity Iₘ γ z).2).2 ?_
  · rw [hu', hv'] at hprec
    exact hprec.causalLE
  · apply (isFutureCausal_velocity_iff hW (hγ.mdifferentiableAt one_ne_zero)).mpr
    have hq' : HasDerivAt q (k * ((f (b z))⁻¹ * 1)) z :=
      (((hη (b z)).comp z (hbder z hz)).sub_const (η u)).const_mul k
    have hg' : DifferentiableAt ℝ (fun r ↦ (g r : V)) (q z) :=
      ((contMDiff_coe_sphere.comp hg).contDiff.differentiable (by simp)) _
    have hs := (hg'.hasDerivAt.scomp z hq').deriv
    change 0 < deriv (fun z ↦ (b z : ℝ)) z ∧
      f (b z) ^ 2 * ‖deriv ((fun r ↦ (g r : V)) ∘ q) z‖ ^ 2 ≤ deriv (fun z ↦ (b z : ℝ)) z ^ 2
    rw [(hbder z hz).deriv, hs, norm_smul, hspeed, mul_one, Real.norm_eq_abs, sq_abs, mul_one,
        one_pow]
    refine ⟨one_pos, ?_⟩
    have hf := hW.pos (b z)
    calc
      _ = k ^ 2 := by field_simp
      _ ≤ 1 := by nlinarith [hk.1, hk.2]

end PseudoRiemannian.RobertsonWalker
