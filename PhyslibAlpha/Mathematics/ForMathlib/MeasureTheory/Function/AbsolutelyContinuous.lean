/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Lipschitz images of absolutely continuous curves and Kato's inequality

This file proves the one-variable **Kato (diamagnetic) inequality**: the norm of a curve
`u : ℝ → E` moves no faster than the curve, `|(‖u‖)'| ≤ ‖u'‖`, so the kinetic energy of `‖u‖`
is at most that of `u`.

## i. Overview

Energy bounds proved for real functions (Hardy, Wirtinger,
Heisenberg–Weyl) thus transfer to vector-valued curves through `‖u‖`.

Mathlib proves that a Lipschitz map preserves absolute continuity
(`LipschitzWith.comp_absolutelyContinuousOnInterval`); hence `‖u‖`, `re u` and `im u` are
absolutely continuous. An absolutely continuous curve has bounded variation, so in finite
dimension it is differentiable almost everywhere; this extends Mathlib's real-valued
`AbsolutelyContinuousOnInterval.ae_differentiableAt`. Pointwise, a `K`-Lipschitz map multiplies
speeds by at most `K`, `‖(g ∘ u)'‖ ≤ K ‖u'‖`; the norm is `1`-Lipschitz, which gives Kato's
inequality.

**Implementation notes**

Kato's inequality needs differentiability of `u` itself: the spiral
`t ↦ (1 + t) (cos √|t|, sin √|t|)` has norm `1 + t` near `0`, smooth, but no derivative at `0`.

## ii. Key results

- `LocallyLipschitzOn.comp_absolutelyContinuousOnInterval`: a map locally Lipschitz on the image
  of an absolutely continuous curve preserves absolute continuity.
- `AbsolutelyContinuousOnInterval.norm`, `AbsolutelyContinuousOnInterval.re`,
  `AbsolutelyContinuousOnInterval.im`: the norm and the real and imaginary parts of an
  absolutely continuous curve are absolutely continuous.
- `AbsolutelyContinuousOnInterval.ae_differentiableAt_of_finiteDimensional`: absolutely
  continuous curves in a finite-dimensional space are differentiable a.e.
- `LipschitzWith.norm_deriv_comp_le`: `‖(g ∘ u)'(t)‖ ≤ K ‖u'(t)‖` for `K`-Lipschitz `g`,
  wherever `u` is differentiable.
- `abs_deriv_norm_le`: `|(‖u‖)'(t)| ≤ ‖u'(t)‖` wherever `u` is differentiable.
- `AbsolutelyContinuousOnInterval.ae_abs_deriv_norm_le`,
  `LocallyBoundedVariationOn.ae_abs_deriv_norm_le`: the same a.e. on an interval, and on `ℝ` for
  curves of locally bounded variation.
- `LocallyBoundedVariationOn.lintegral_enorm_deriv_norm_pow_le`:
  `∫⁻ ‖(‖u‖)'‖ₑ ^ n ∂μ ≤ ∫⁻ ‖u'‖ₑ ^ n ∂μ` for every `μ ≪ volume`.
- `sq_deriv_sqrt_mul_sq_add_mul_sq_le`, `AbsolutelyContinuousOnInterval.sqrt_mul_sq_add_mul_sq`,
  `LocallyBoundedVariationOn.lintegral_enorm_deriv_sqrt_mul_sq_add_mul_sq_le`: Kato
  interpolation, `√(a u² + b v²)` is absolutely continuous with kinetic energy at most
  `a ‖u'‖² + b ‖v'‖²`, the norm of the plane curve `√a u + i √b v`.
- `AbsolutelyContinuousOnInterval.of_dist_le`, `AbsolutelyContinuousOnInterval.comp_neg`,
  `IntervalIntegrable.absolutelyContinuousOnInterval_primitive`,
  `MeasureTheory.LocallyIntegrable.absolutelyContinuousOnInterval_intervalIntegral`,
  `continuous_of_forall_absolutelyContinuousOnInterval`: domination, reflection, primitives of
  integrable and locally integrable curves, and continuity of curves absolutely continuous on
  every interval.

## iii. Table of contents

- A. Lipschitz images of absolutely continuous curves and Kato's inequality

## iv. References

* `Mathlib.MeasureTheory.Function.AbsolutelyContinuous`
* `Mathlib.Analysis.Calculus.FDeriv.Measurable`
* `Mathlib.Analysis.Complex.RealDeriv`
-/

/-!
## A. Lipschitz images of absolutely continuous curves and Kato's inequality
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

public section

variable {E F : Type*}

namespace AbsolutelyContinuousOnInterval

/-- Pairing two absolutely continuous curves preserves absolute continuity for the product
metric. -/
lemma prodMk {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : ℝ → X} {g : ℝ → Y} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (f t, g t)) a b := by
  apply squeeze_zero (fun t ↦ ?_) (fun t ↦ ?_) (by simpa using Tendsto.add hf hg)
  · exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

/-- The norm of an absolutely continuous curve is absolutely continuous, since the norm is
`1`-Lipschitz (reverse triangle inequality). -/
lemma norm [SeminormedAddCommGroup E] {u : ℝ → E} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ‖u t‖) a b :=
  lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hu

/-- The real part of an absolutely continuous complex curve is absolutely continuous, since
`Complex.re` is a continuous `ℝ`-linear map, hence Lipschitz. -/
lemma re {u : ℝ → ℂ} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (u t).re) a b :=
  Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hu

/-- The imaginary part of an absolutely continuous complex curve is absolutely continuous, since
`Complex.im` is a continuous `ℝ`-linear map, hence Lipschitz. -/
lemma im {u : ℝ → ℂ} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (u t).im) a b :=
  Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hu

/-- **Lebesgue's theorem** on a.e. differentiability, for absolutely continuous curves in a
finite-dimensional real space: they have bounded variation, hence are differentiable a.e. on
`uIcc a b`. This extends the real-valued `AbsolutelyContinuousOnInterval.ae_differentiableAt`.
Some hypothesis on `E` is needed (finite dimension here; the Radon–Nikodym property suffices in
general): `t ↦ 𝟙_[0, t]` into `L¹[0, 1]` is an isometry that is nowhere differentiable. -/
lemma ae_differentiableAt_of_finiteDimensional [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u : ℝ → E} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b) :
    ∀ᵐ t, t ∈ uIcc a b → DifferentiableAt ℝ u t :=
  hu.boundedVariationOn.ae_differentiableAt_of_mem_uIcc

/-- Domination: a curve whose increments on `uIcc a b` are at most those of an absolutely
continuous curve is absolutely continuous; the sums `∑ dist (f aᵢ) (f bᵢ)` are squeezed. -/
lemma of_dist_le [PseudoMetricSpace E] [PseudoMetricSpace F] {f : ℝ → E} {g : ℝ → F}
    {a b : ℝ} (hg : AbsolutelyContinuousOnInterval g a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (f x) (f y) ≤ dist (g x) (g y)) :
    AbsolutelyContinuousOnInterval f a b := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    ?_ hg
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with E hE
  exact Finset.sum_le_sum fun i hi ↦ h _ (hE.1 i hi).1 _ (hE.1 i hi).2

/-- Reflection preserves absolute continuity: the reflected intervals are disjoint exactly
when the original ones are (`Set.Ioc_disjoint_Ioc`), with the same lengths and increments. -/
lemma comp_neg [SeminormedAddCommGroup E] {f : ℝ → E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (-t)) (-a) (-b) := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hlen ↦ ?_⟩
  have hmem {x : ℝ} (hx : x ∈ uIcc (-a) (-b)) : -x ∈ uIcc a b := by
    rw [← image_neg_uIcc] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy
  have hdisj {x y x' y' : ℝ} (hxy : Disjoint (uIoc x y) (uIoc x' y')) :
      Disjoint (uIoc (-x) (-y)) (uIoc (-x') (-y')) := by
    simp only [uIoc, Ioc_disjoint_Ioc] at hxy ⊢
    have := neg_le_neg hxy
    simp only [neg_sup, neg_inf] at this
    simpa [max_neg_neg, min_neg_neg] using this
  have hE' : ((E.1, fun i ↦ (-(E.2 i).1, -(E.2 i).2)) : ℕ × (ℕ → ℝ × ℝ)) ∈ disjWithin a b :=
    ⟨fun i hi ↦ ⟨hmem (hE.1 i hi).1, hmem (hE.1 i hi).2⟩,
      fun i hi j hj hij ↦ hdisj (hE.2 hi hj hij)⟩
  simpa [dist_neg_neg] using h _ hE' (by simpa [dist_neg_neg] using hlen)

end AbsolutelyContinuousOnInterval

/-- The primitive of an interval-integrable vector-valued function is absolutely continuous up to
the endpoints. Mathlib's `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral` is
the real-valued case. -/
lemma IntervalIntegrable.absolutelyContinuousOnInterval_primitive [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in c..t, f s) a b := by
  have hi {t : ℝ} (ht : t ∈ uIcc a b) := hf.mono_set (ordConnected_uIcc.uIcc_subset hc ht)
  apply (hf.norm.absolutelyContinuousOnInterval_intervalIntegral hc).of_dist_le
  intro x hx y hy
  rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left (hi hx) (hi hy),
    intervalIntegral.integral_interval_sub_left (hi hx).norm (hi hy).norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- A locally Lipschitz function on the image of an absolutely continuous compact
path preserves absolute continuity. -/
lemma LocallyLipschitzOn.comp_absolutelyContinuousOnInterval {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {g : ℝ → X} {f : X → Y} {a b : ℝ}
    (hf : LocallyLipschitzOn (g '' uIcc a b) f) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (f ∘ g) a b := by
  have hgc : ContinuousOn g (uIcc a b) := by
    intro t ht
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h : AbsolutelyContinuousOnInterval (fun s ↦ dist (g s) (g t)) a b :=
      (LipschitzWith.dist_left (g t)).comp_absolutelyContinuousOnInterval hg
    simpa using (h.continuousOn t ht).tendsto
  have hc : IsCompact (g '' uIcc a b) := isCompact_uIcc.image_of_continuousOn hgc
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hf
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hg


/-- Primitives of locally integrable curves are absolutely continuous on every interval: their
increments are dominated by those of the real primitive of `‖g‖`
(`IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`,
`AbsolutelyContinuousOnInterval.of_dist_le`). -/
lemma MeasureTheory.LocallyIntegrable.absolutelyContinuousOnInterval_intervalIntegral
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F} (hg : LocallyIntegrable g) (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∫ t in c..x, g t) a b := by
  have hii (x y : ℝ) : IntervalIntegrable g volume x y :=
    (hg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hG := (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
    (hii a b).norm (left_mem_uIcc (a := a) (b := b)))
  refine hG.of_dist_le fun x _ y _ ↦ ?_
  rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left (hii c x) (hii c y),
    intervalIntegral.integral_interval_sub_left (hii a x).norm (hii a y).norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- A curve absolutely continuous on every interval is continuous: each point is interior to an
interval on which the curve is uniformly continuous. -/
lemma continuous_of_forall_absolutelyContinuousOnInterval [SeminormedAddCommGroup E]
    {f : ℝ → E}
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) : Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ (hf (x - 1) (x + 1)).continuousOn.continuousAt <| by
    rw [uIcc_of_le (by linarith)]
    exact Icc_mem_nhds (by linarith) (by linarith)

/-- A `K`-Lipschitz map multiplies the speed of a curve by at most `K`: each difference quotient
of `g ∘ u` is at most `K` times that of `u`, and the bound passes to the limit. Where `g ∘ u` is
not differentiable its `deriv` is the junk value `0`, so only `u` is assumed differentiable. -/
lemma LipschitzWith.norm_deriv_comp_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {K : ℝ≥0} (hg : LipschitzWith K g)
    {u : ℝ → E} {t : ℝ} (hu : DifferentiableAt ℝ u t) :
    ‖deriv (fun s ↦ g (u s)) t‖ ≤ K * ‖deriv u t‖ := by
  by_cases hn : DifferentiableAt ℝ (fun s ↦ g (u s)) t
  · refine le_of_tendsto_of_tendsto' (hasDerivAt_iff_tendsto_slope.mp hn.hasDerivAt).norm
      ((hasDerivAt_iff_tendsto_slope.mp hu.hasDerivAt).norm.const_mul (K : ℝ)) fun s ↦ ?_
    rw [slope_def_module, slope_def_module, norm_smul, norm_smul, mul_left_comm]
    gcongr
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hg.dist_le_mul _ _
  · rw [deriv_zero_of_not_differentiableAt hn, norm_zero]
    positivity

/-- **Kato's inequality** in one variable: the norm of a curve changes no faster than the curve,
since the norm is `1`-Lipschitz (`LipschitzWith.norm_deriv_comp_le`). Only `u` is assumed
differentiable, and that hypothesis is needed: a spiral can have a smooth norm and no
derivative. -/
lemma abs_deriv_norm_le [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) : |deriv (fun s ↦ ‖u s‖) t| ≤ ‖deriv u t‖ := by
  simpa using lipschitzWith_one_norm.norm_deriv_comp_le hu

/-- **Kato's inequality** a.e. on an interval: an absolutely continuous curve in a
finite-dimensional space is differentiable a.e. on `uIcc a b`, and `abs_deriv_norm_le` applies at
each such point. -/
lemma AbsolutelyContinuousOnInterval.ae_abs_deriv_norm_le [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {u : ℝ → E} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) :
    ∀ᵐ t, t ∈ uIcc a b → |deriv (fun s ↦ ‖u s‖) t| ≤ ‖deriv u t‖ := by
  filter_upwards [hu.ae_differentiableAt_of_finiteDimensional] with t ht hab
  exact abs_deriv_norm_le (ht hab)

namespace LocallyBoundedVariationOn

/-- **Kato's inequality** a.e. on `ℝ` for a curve of locally bounded variation in a
finite-dimensional space: it is differentiable a.e., and `abs_deriv_norm_le` applies at each such
point. A curve absolutely continuous on every interval qualifies, through
`AbsolutelyContinuousOnInterval.boundedVariationOn` on `uIcc a b ⊇ Icc a b`. -/
lemma ae_abs_deriv_norm_le [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : ℝ → E} (hu : LocallyBoundedVariationOn u univ) :
    ∀ᵐ t, |deriv (fun s ↦ ‖u s‖) t| ≤ ‖deriv u t‖ := by
  filter_upwards [hu.ae_differentiableAt] with t ht
  exact abs_deriv_norm_le ht

/-- **Diamagnetic inequality** in one variable: for every measure `μ ≪ volume` (e.g. Lebesgue
measure restricted to a set) and every power, the kinetic energy of `‖u‖` is at most that of `u`,
by integrating the a.e. Kato inequality `ae_abs_deriv_norm_le`. Both sides may be `∞`. -/
lemma lintegral_enorm_deriv_norm_pow_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u : ℝ → E} (hu : LocallyBoundedVariationOn u univ) (n : ℕ)
    {μ : Measure ℝ} (hμ : μ ≪ volume) :
    ∫⁻ t, ‖deriv (fun s ↦ ‖u s‖) t‖ₑ ^ n ∂μ ≤ ∫⁻ t, ‖deriv u t‖ₑ ^ n ∂μ := by
  refine lintegral_mono_ae (hμ.ae_le ?_)
  filter_upwards [hu.ae_abs_deriv_norm_le] with t ht
  gcongr
  rwa [eNorm_le_iff_norm_le, Real.norm_eq_abs]

end LocallyBoundedVariationOn

/-- Kato interpolation, pointwise: where `u` and `v` are differentiable, the speed of
`√(a u² + b v²)` is at most `√(a u'² + b v'²)`. It is the norm of the plane curve
`√a u + i √b v`, whose speed is `√(a u'² + b v'²)` (`abs_deriv_norm_le`). -/
lemma sq_deriv_sqrt_mul_sq_add_mul_sq_le {u v : ℝ → ℝ} {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ √(a * u s ^ 2 + b * v s ^ 2)) t ^ 2 ≤
      a * deriv u t ^ 2 + b * deriv v t ^ 2 := by
  set F : ℝ → ℂ := fun s ↦ ((√a * u s : ℝ) : ℂ) + ((√b * v s : ℝ) : ℂ) * Complex.I
  have hF : (fun s ↦ √(a * u s ^ 2 + b * v s ^ 2)) = fun s ↦ ‖F s‖ := by
    funext s
    rw [Complex.norm_add_mul_I, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hdF : HasDerivAt F (((√a * deriv u t : ℝ) : ℂ) + ((√b * deriv v t : ℝ) : ℂ) * Complex.I)
      t := by
    have h1 := HasDerivAt.ofReal_comp (hu.hasDerivAt.const_mul √a)
    have h2 := (HasDerivAt.ofReal_comp (hv.hasDerivAt.const_mul √b)).mul_const Complex.I
    exact h1.add h2
  have hk := abs_deriv_norm_le hdF.differentiableAt
  rw [← hF, hdF.deriv, Complex.norm_add_mul_I, mul_pow, mul_pow, Real.sq_sqrt ha,
    Real.sq_sqrt hb] at hk
  calc deriv (fun s ↦ √(a * u s ^ 2 + b * v s ^ 2)) t ^ 2
      = |deriv (fun s ↦ √(a * u s ^ 2 + b * v s ^ 2)) t| ^ 2 := (sq_abs _).symm
    _ ≤ √(a * deriv u t ^ 2 + b * deriv v t ^ 2) ^ 2 := by gcongr
    _ = a * deriv u t ^ 2 + b * deriv v t ^ 2 := Real.sq_sqrt (by positivity)

namespace AbsolutelyContinuousOnInterval

/-- `√(a u² + b v²)` is absolutely continuous with `u` and `v`: it is the norm of the
absolutely continuous plane curve `√a u + i √b v` (`AbsolutelyContinuousOnInterval.norm`). -/
lemma sqrt_mul_sq_add_mul_sq {u v : ℝ → ℝ} {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : AbsolutelyContinuousOnInterval u x y) (hv : AbsolutelyContinuousOnInterval v x y) :
    AbsolutelyContinuousOnInterval (fun s ↦ √(a * u s ^ 2 + b * v s ^ 2)) x y := by
  have hF : AbsolutelyContinuousOnInterval
      (fun s ↦ ((√a * u s : ℝ) : ℂ) + ((√b * v s : ℝ) : ℂ) * Complex.I) x y := by
    have h1 := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hu.const_mul √a)
    have h2 := (Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hv.const_mul √b)).const_smul Complex.I
    refine (h1.add h2).congr ?_
    intro s _
    simp [mul_comm Complex.I]
  refine hF.norm.congr fun s _ ↦ ?_
  simp only
  rw [Complex.norm_add_mul_I, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]

end AbsolutelyContinuousOnInterval

/-- Kato interpolation of densities: for `a, b ≥ 0` the kinetic energy of
`√(a u² + b v²)` is at most `a` times that of `u` plus `b` times that of `v`, for every measure
`μ ≪ volume`. The profile `√(a u² + b v²)` has density `a u² + b v²`, linear in `(a, b)`, while
its kinetic energy is convex (`sq_deriv_sqrt_mul_sq_add_mul_sq_le` a.e.). This is the
convexity of the minimal energy at fixed density, the step behind Lagrangian duality for
quadratic forms. -/
lemma LocallyBoundedVariationOn.lintegral_enorm_deriv_sqrt_mul_sq_add_mul_sq_le
    {u v : ℝ → ℝ} (hu : LocallyBoundedVariationOn u univ) (hv : LocallyBoundedVariationOn v univ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {μ : Measure ℝ} (hμ : μ ≪ volume) :
    ∫⁻ t, ‖deriv (fun s ↦ √(a * u s ^ 2 + b * v s ^ 2)) t‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal a * ∫⁻ t, ‖deriv u t‖ₑ ^ 2 ∂μ +
        ENNReal.ofReal b * ∫⁻ t, ‖deriv v t‖ₑ ^ 2 ∂μ := by
  rw [← lintegral_const_mul _ ((measurable_deriv u).eNorm.pow_const 2),
    ← lintegral_const_mul _ ((measurable_deriv v).eNorm.pow_const 2),
    ← lintegral_add_left (((measurable_deriv u).eNorm.pow_const 2).const_mul _)]
  refine lintegral_mono_ae (hμ.ae_le ?_)
  filter_upwards [hu.ae_differentiableAt, hv.ae_differentiableAt] with t htu htv
  have h := sq_deriv_sqrt_mul_sq_add_mul_sq_le ha hb htu htv
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq_abs, sq_abs,
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h
