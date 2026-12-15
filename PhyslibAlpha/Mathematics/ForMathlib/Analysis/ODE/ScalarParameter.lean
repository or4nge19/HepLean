/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.Transform
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Dependence of scalar integral curves on a parameter

Uniform first-order estimates and Gronwall’s inequality give the parameter derivative
on an unoriented interval.

## i. Overview

The integrating factor solves the resulting linear equation.

## ii. Key results

* `exists_mem_nhds_forall_norm_sub_le_of_continuousOn_prod`
* `ContDiff.hasDerivAt_of_isIntegralCurveOn_uIcc`
* `Continuous.hasDerivAt_exp_integral_mul_integral`
* `sub_eq_exp_mul_sub_sub_integral_of_hasDerivAt`

## iii. Table of contents

- A. Dependence of scalar integral curves on a parameter
- B. Elementary estimates

## iv. References

* `Mathlib.Analysis.Calculus.Deriv.Prod`
* `Mathlib.Analysis.Calculus.MeanValue`
* `Mathlib.Analysis.ODE.Basic`
-/

/-!
## A. Dependence of scalar integral curves on a parameter
-/

@[expose] public section

open Set Filter Metric
open scoped Topology NNReal ContDiff Pointwise


section CompactUniform

variable {T : Type*} [TopologicalSpace T] {X : Type*} [TopologicalSpace X]
  {G : Type*} [NormedAddCommGroup G]

/-- **Uniform local control over a compact slice, on an arbitrary parameter set.** A function
continuous on `k ×ˢ s` with `k` compact varies by at most `ε` in its second slot, uniformly in the
first, on a neighbourhood of any point of `s`.
-/
lemma exists_mem_nhds_forall_norm_sub_le_of_continuousOn_prod {k : Set T} (hk : IsCompact k)
    {s : Set X} {g : T × X → G} (hg : ContinuousOn g (k ×ˢ s)) {z : X} (hz : z ∈ s) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ v ∈ 𝓝 z, ∀ t ∈ k, ∀ w ∈ s ∩ v, ‖g (t, w) - g (t, z)‖ ≤ ε := by
  have hswap : ContinuousOn (Function.uncurry fun (w : X) (t : T) => g (t, w)) (s ×ˢ k) := by
    have hmaps : MapsTo (Prod.swap : X × T → T × X) (s ×ˢ k) (k ×ˢ s) :=
      fun q hq => ⟨hq.2, hq.1⟩
    exact hg.comp (continuous_swap (X := X) (Y := T)).continuousOn hmaps
  obtain ⟨v₀, hv₀, hbound⟩ := hk.mem_uniformity_of_prod hswap hz (dist_mem_uniformity hε)
  obtain ⟨v, hvopen, hzv, hsub⟩ := mem_nhdsWithin.1 hv₀
  refine ⟨v, hvopen.mem_nhds hzv, fun t ht w hw => ?_⟩
  have hd := hbound w (hsub ⟨hw.2, hw.1⟩) t ht
  rw [Set.mem_ofPred_eq, dist_eq_norm] at hd
  exact hd.le

end CompactUniform

/-!
## B. Elementary estimates

The arithmetic of the tube argument: a norm bound, a coordinate expansion and the bounds a
first-order expansion gives. They have no home in Mathlib beyond this proof, hence the namespace.
-/

namespace ParameterDependence

/-- The linear map `(σ, y) ↦ (σ, 0, y)` has norm at most one. -/
lemma norm_fst_prod_zero_prod_snd_le :
    ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    simp [Prod.norm_def]

/-- A linear map on `ℝ × ℝ × ℝ` on `(σ, 0, y)`. -/
lemma apply_mk_zero_eq (D : ℝ × ℝ × ℝ →L[ℝ] ℝ) (σ y : ℝ) :
    D (σ, 0, y) = σ * D (1, 0, 0) + y * D (0, 0, 1) := by
  have h : ((σ, 0, y) : ℝ × ℝ × ℝ) = σ • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + y • (0, 0, 1) := by simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- `|x| ≤ (K + ε) |d|` from `|x - d e| ≤ ε |d|` and `|e| ≤ K`. -/
lemma abs_le_add_mul_of_abs_sub_mul_le {x d e K ε : ℝ} (h : |x - d * e| ≤ ε * |d|)
    (he : |e| ≤ K) : |x| ≤ (K + ε) * |d| :=
  calc |x| = |(x - d * e) + d * e| := by rw [sub_add_cancel]
    _ ≤ |x - d * e| + |d| * |e| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ ε * |d| + |d| * K := add_le_add h (mul_le_mul_of_nonneg_left he (abs_nonneg _))
    _ = (K + ε) * |d| := by ring

variable {f : ℝ → ℝ → ℝ} {A B M δ ε : ℝ}

/-- **Lipschitz in the second slot from a first-order expansion**: if
`f σ' y' - f σ y = (σ' - σ) A + (y' - y) B` up to `ε max |σ' - σ| |y' - y|` on the `δ`-square and
`|B| ≤ M`, then `|f s y' - f s y| ≤ (M + ε) |y' - y|` there. -/
lemma abs_sub_le_of_forall_abs_sub_sub_le
    (hT : ∀ σ y σ' y' : ℝ, |σ| ≤ δ → |y| ≤ δ → |σ'| ≤ δ → |y'| ≤ δ →
      |f σ' y' - f σ y - ((σ' - σ) * A + (y' - y) * B)| ≤ ε * max |σ' - σ| |y' - y|)
    (hB : |B| ≤ M) {s y y' : ℝ} (hs : |s| ≤ δ) (hy : |y| ≤ δ) (hy' : |y'| ≤ δ) :
    |f s y' - f s y| ≤ (M + ε) * |y' - y| := by
  have h := hT s y s y' hs hy hs hy'
  rw [sub_self, zero_mul, zero_add, abs_zero, max_eq_right (abs_nonneg _)] at h
  exact abs_le_add_mul_of_abs_sub_mul_le h hB

/-- **The first slot from a first-order expansion**: `|f s 0 - f 0 0| ≤ (M + ε) |s|` for
`|A| ≤ M` and `|s| ≤ δ`. -/
lemma abs_sub_le_of_forall_abs_sub_sub_le_fst (hδ : 0 ≤ δ)
    (hT : ∀ σ y σ' y' : ℝ, |σ| ≤ δ → |y| ≤ δ → |σ'| ≤ δ → |y'| ≤ δ →
      |f σ' y' - f σ y - ((σ' - σ) * A + (y' - y) * B)| ≤ ε * max |σ' - σ| |y' - y|)
    (hA : |A| ≤ M) {s : ℝ} (hs : |s| ≤ δ) :
    |f s 0 - f 0 0| ≤ (M + ε) * |s| := by
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using hδ
  have h := hT 0 0 s 0 h0 h0 hs h0
  simp only [sub_zero, sub_self, zero_mul, add_zero, abs_zero, max_eq_left (abs_nonneg s)] at h
  exact abs_le_add_mul_of_abs_sub_mul_le h hA

/-- **A bound from a first-order expansion**: `|f s y - f 0 0| ≤ (2 M + ε) δ` on the `δ`-square,
for `|A|, |B| ≤ M`. -/
lemma abs_sub_le_of_forall_abs_sub_sub_le_two_mul (hδ : 0 ≤ δ)
    (hT : ∀ σ y σ' y' : ℝ, |σ| ≤ δ → |y| ≤ δ → |σ'| ≤ δ → |y'| ≤ δ →
      |f σ' y' - f σ y - ((σ' - σ) * A + (y' - y) * B)| ≤ ε * max |σ' - σ| |y' - y|)
    (hε : 0 ≤ ε) (hA : |A| ≤ M) (hB : |B| ≤ M) {s y : ℝ} (hs : |s| ≤ δ) (hy : |y| ≤ δ) :
    |f s y - f 0 0| ≤ (2 * M + ε) * δ := by
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using hδ
  have h := hT 0 0 s y h0 h0 hs hy
  simp only [sub_zero] at h
  calc |f s y - f 0 0| = |(f s y - f 0 0 - (s * A + y * B)) + (s * A + y * B)| := by
        rw [sub_add_cancel]
    _ ≤ ε * max |s| |y| + (|s| * |A| + |y| * |B|) := (abs_add_le _ _).trans (add_le_add h
        ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])))
    _ ≤ ε * δ + (δ * M + δ * M) := add_le_add (mul_le_mul_of_nonneg_left (max_le hs hy) hε)
        (add_le_add (mul_le_mul hs hA (abs_nonneg _) hδ) (mul_le_mul hy hB (abs_nonneg _) hδ))
    _ = (2 * M + ε) * δ := by ring

/-- `∃ ε > 0, ε ≤ 1 ∧ ε C ≤ e` for `e > 0` and `C ≥ 0`. -/
lemma exists_pos_le_one_mul_le {e C : ℝ} (he : 0 < e) (hC : 0 ≤ C) :
    ∃ ε > 0, ε ≤ 1 ∧ ε * C ≤ e :=
  ⟨min 1 (e / (C + 1)), lt_min one_pos (div_pos he (by linarith)), min_le_left _ _,
    (mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one) hC
      (div_pos he (by linarith)).le).trans_eq (div_mul_cancel₀ _ (by positivity))⟩

end ParameterDependence

open ParameterDependence

/-- `gronwallBound 0 K ε x` is linear in `ε`. -/
lemma gronwallBound_zero_eq_mul (K ε x : ℝ) :
    gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp [gronwallBound_K0]
  · simp only [gronwallBound_of_K_ne_0 hK]
    ring

section Tube

variable {V : ℝ × ℝ × ℝ → ℝ}

/-- **A uniform first-order expansion on a tube** around a continuous curve: for `V` of class
`C¹` on `ℝ × ℝ × ℝ`, `c` continuous and `ε > 0`, there is `δ > 0` such that for every
`t ∈ Icc a b` and `w, w'` in the closed `δ`-ball of `ℝ × ℝ`,
`V (w'₁, t, c t + w'₂) - V (w₁, t, c t + w₂)` is `DV (0, t, c t) (w'₁ - w₁, 0, w'₂ - w₂)` up to
`ε ‖w' - w‖`. -/
lemma ContDiff.exists_pos_forall_norm_sub_sub_le (hV : ContDiff ℝ 1 V) {c : ℝ → ℝ}
    (hc : Continuous c) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ w ∈ closedBall (0 : ℝ × ℝ) δ, ∀ w' ∈ closedBall (0 : ℝ × ℝ) δ,
      ‖V (w'.1, t, c t + w'.2) - V (w.1, t, c t + w.2) -
        fderiv ℝ V (0, t, c t) (w'.1 - w.1, 0, w'.2 - w.2)‖ ≤ ε * ‖w' - w‖ := by
  have hg : Continuous fun p : ℝ × (ℝ × ℝ) => fderiv ℝ V (p.2.1, p.1, c p.1 + p.2.2) :=
    (hV.continuous_fderiv one_ne_zero).comp (continuous_snd.fst.prodMk
      (continuous_fst.prodMk ((hc.comp continuous_fst).add continuous_snd.snd)))
  obtain ⟨W, hW, hWb⟩ := exists_mem_nhds_forall_norm_sub_le_of_continuousOn_prod isCompact_Icc
    hg.continuousOn (mem_univ ((0 : ℝ), (0 : ℝ))) hε
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
  refine ⟨r / 2, half_pos hr, fun t ht w hw w' hw' => ?_⟩
  -- `J` stays a local definition: the derivative of `x ↦ V (x.1, t, c t + x.2)` below is
  -- `(fderiv ℝ V _).comp J` only up to unfolding `J`
  set J : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) with hJ
  have hball : closedBall (0 : ℝ × ℝ) (r / 2) ⊆ W := fun x hx =>
    hrW (Metric.closedBall_subset_ball (half_lt_self hr) hx)
  have key := (convex_closedBall (0 : ℝ × ℝ) (r / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x : ℝ × ℝ => V (x.1, t, c t + x.2) - fderiv ℝ V (0, t, c t) (J x))
    (fun x _ => ((((hV.differentiable one_ne_zero) _).hasFDerivAt.comp x
      (hasFDerivAt_fst.prodMk ((hasFDerivAt_const t x).prodMk
        (hasFDerivAt_snd.const_add (c t))))).sub
          ((fderiv ℝ V (0, t, c t)).comp J).hasFDerivAt).hasFDerivWithinAt.congr_fderiv
            (ContinuousLinearMap.sub_comp _ _ _).symm)
    (fun x hx => (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
      (by simpa only [add_zero] using hWb t ht x ⟨mem_univ _, hball hx⟩)
      norm_fst_prod_zero_prod_snd_le (norm_nonneg _) hε.le).trans_eq (mul_one ε))) hw hw'
  have hJw : ((w'.1 - w.1, (0 : ℝ), w'.2 - w.2) : ℝ × ℝ × ℝ) = J w' - J w := by simp [hJ]
  refine le_of_eq_of_le ?_ key
  congr 1
  rw [hJw, map_sub]
  abel

end Tube


section Reversal

/-- **Reversing time along an integral curve**: if `γ` is an integral curve of `v` on `s`, then
`t ↦ γ (-t)` is an integral curve of `(t, x) ↦ -v (-t) x` on `-s`; Mathlib's scaling
`IsIntegralCurveOn.comp_mul` at `-1`, in the form the reversed field is used. -/
lemma IsIntegralCurveOn.comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {v : ℝ → E → E} {s : Set ℝ} (hγ : IsIntegralCurveOn γ v s) :
    IsIntegralCurveOn (fun t ↦ γ (-t)) (fun t x ↦ -v (-t) x) (-s) := by
  have h := hγ.comp_mul (-1)
  simp only [Function.comp_def, mul_neg_one, neg_smul, one_smul] at h
  exact h

/-- **Time reversal is an involution on integral curves**: `t ↦ γ (-t)` is an integral curve of
`(t, x) ↦ -v (-t) x` on `-s` iff `γ` is an integral curve of `v` on `s`. -/
lemma isIntegralCurveOn_comp_neg_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {v : ℝ → E → E} {s : Set ℝ} :
    IsIntegralCurveOn (fun t ↦ γ (-t)) (fun t x ↦ -v (-t) x) (-s) ↔ IsIntegralCurveOn γ v s :=
  ⟨fun h ↦ by simpa using h.comp_neg, IsIntegralCurveOn.comp_neg⟩

variable {V : ℝ × ℝ × ℝ → ℝ}

/-- **The time-reversed field** `(s, t, y) ↦ -V (s, -t, y)` is of class `C^n` with `V`. -/
lemma ContDiff.neg_comp_neg_time {n : ℕ∞ω} (hV : ContDiff ℝ n V) :
    ContDiff ℝ n fun p : ℝ × ℝ × ℝ ↦ -V (p.1, -p.2.1, p.2.2) :=
  (hV.comp (contDiff_fst.prodMk (contDiff_snd.fst.neg.prodMk contDiff_snd.snd))).neg

/-- **The derivative of the time-reversed field** at `(σ, τ, y)` on `(w₁, w₂, w₃)` is
`-DV (σ, -τ, y) (w₁, -w₂, w₃)`. -/
lemma DifferentiableAt.fderiv_neg_comp_neg_time {p : ℝ × ℝ × ℝ}
    (hV : DifferentiableAt ℝ V (p.1, -p.2.1, p.2.2)) (w : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ -V (p.1, -p.2.1, p.2.2)) p w =
      -fderiv ℝ V (p.1, -p.2.1, p.2.2) (w.1, -w.2.1, w.2.2) := by
  refine (congrArg (· w) (hV.hasFDerivAt.comp p ((ContinuousLinearMap.id ℝ ℝ).prodMap
    ((-ContinuousLinearMap.id ℝ ℝ).prodMap
      (ContinuousLinearMap.id ℝ ℝ))).hasFDerivAt).neg.fderiv).trans ?_
  simp only [neg_apply, ContinuousLinearMap.comp_apply]
  rfl

/-- **Time reversal of a parametric scalar ODE on a compact interval**: `t ↦ y (-t)` solves
`y' = -V (s, -t, y)` on `Icc (-a) (-b)` iff `y` solves `y' = V (s, t, y)` on `Icc b a`. -/
lemma ParameterDependence.isIntegralCurveOn_neg_Icc_iff {s a b : ℝ} {y : ℝ → ℝ} :
    IsIntegralCurveOn (fun t ↦ y (-t)) (fun t z ↦ -V (s, -t, z)) (Icc (-a) (-b)) ↔
      IsIntegralCurveOn y (fun t z ↦ V (s, t, z)) (Icc b a) := by
  rw [← Set.neg_Icc]
  exact isIntegralCurveOn_comp_neg_iff (v := fun t z ↦ V (s, t, z))

end Reversal

section Parameter

variable {V : ℝ × ℝ × ℝ → ℝ} {a b : ℝ}

/-- **The uniform first-order expansion, in coordinates**: for `|σ|, |y|, |σ'|, |y'| ≤ δ` and
`t ∈ Icc a b`, `V (σ', t, c t + y') - V (σ, t, c t + y)` is
`(σ' - σ) ∂ₛ V + (y' - y) ∂_y V` at `(0, t, c t)` up to `ε max |σ' - σ| |y' - y|`. -/
lemma ContDiff.exists_pos_forall_abs_sub_sub_le (hV : ContDiff ℝ 1 V) {c : ℝ → ℝ}
    (hc : Continuous c) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ σ y σ' y' : ℝ, |σ| ≤ δ → |y| ≤ δ → |σ'| ≤ δ → |y'| ≤ δ →
      |V (σ', t, c t + y') - V (σ, t, c t + y) - ((σ' - σ) * fderiv ℝ V (0, t, c t) (1, 0, 0) +
        (y' - y) * fderiv ℝ V (0, t, c t) (0, 0, 1))| ≤ ε * max |σ' - σ| |y' - y| := by
  obtain ⟨δ, hδ, hT⟩ := hV.exists_pos_forall_norm_sub_sub_le hc a b hε
  refine ⟨δ, hδ, fun t ht σ y σ' y' hσ hy hσ' hy' => ?_⟩
  have h := hT t ht (σ, y) (by simpa [Prod.norm_def] using ⟨hσ, hy⟩) (σ', y')
    (by simpa [Prod.norm_def] using ⟨hσ', hy'⟩)
  rwa [apply_mk_zero_eq, Prod.norm_def, Real.norm_eq_abs,
    Real.norm_eq_abs] at h

/-- The partial derivatives of a `C¹` function along `(0, t, c t)` are bounded on a compact
interval. -/
lemma ContDiff.exists_forall_abs_fderiv_le (hV : ContDiff ℝ 1 V) {c : ℝ → ℝ}
    (hc : Continuous c) (a b : ℝ) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc a b, |fderiv ℝ V (0, t, c t) (1, 0, 0)| ≤ M ∧
      |fderiv ℝ V (0, t, c t) (0, 0, 1)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    ((hV.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk (continuous_id.prodMk hc))).continuousOn
  have hb : ∀ t ∈ Icc a b, ∀ e : ℝ × ℝ × ℝ, ‖e‖ ≤ 1 → |fderiv ℝ V (0, t, c t) e| ≤ max M 0 :=
    fun t ht e he => calc |fderiv ℝ V (0, t, c t) e| = ‖fderiv ℝ V (0, t, c t) e‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ V (0, t, c t)‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max M 0 * 1 := mul_le_mul ((hM t ht).trans (le_max_left M 0)) he (norm_nonneg _)
          (le_max_right M 0)
      _ = max M 0 := mul_one _
  exact ⟨⟨max M 0, le_max_right _ _⟩, fun t ht => ⟨hb t ht _ (by simp [Prod.norm_def]),
    hb t ht _ (by simp [Prod.norm_def])⟩⟩

/-- **Solutions of a perturbed scalar ODE exist on the whole interval, near a curve**: for `V` of
class `C¹` and `c` continuous, there is `C` such that for every small `s` the deviation equation
`y' = V (s, t, c t + y) - V (0, t, c t)` has a solution on `Icc a b` with `y a = 0` and
`|y| ≤ C |s|`. The field is cut off outside a tube, where it is globally Lipschitz and bounded,
and Picard–Lindelöf (`IsPicardLindelof`) applies on the whole interval; Grönwall keeps the
solution inside the tube. (For `b < a` the interval is empty and `y = 0` will do.) -/
lemma ContDiff.exists_forall_hasDerivWithinAt_Icc_sub (hV : ContDiff ℝ 1 V)
    {c : ℝ → ℝ} (hc : Continuous c) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝 (0 : ℝ), ∃ y : ℝ → ℝ, y a = 0 ∧
      IsIntegralCurveOn y (fun t y ↦ V (s, t, c t + y) - V (0, t, c t)) (Icc a b) ∧
      ∀ t ∈ Icc a b, |y t| ≤ C * |s| := by
  rcases lt_or_ge b a with hba | hab
  · exact ⟨0, Eventually.of_forall fun s ↦ ⟨0, rfl, fun t ht ↦ absurd (ht.1.trans ht.2)
      (not_le.2 hba), fun t ht ↦ absurd (ht.1.trans ht.2) (not_le.2 hba)⟩⟩
  obtain ⟨δ, hδ, hT⟩ := hV.exists_pos_forall_abs_sub_sub_le hc a b one_pos
  obtain ⟨M, hM⟩ := hV.exists_forall_abs_fderiv_le hc a b
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, K = M + 1 := ⟨_, rfl⟩
  have hKr : (K : ℝ) = M + 1 := by rw [hK]; push_cast; ring
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = gronwallBound 0 K 1 (b - a) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    simpa [hG, gronwallBound_x0] using
      gronwallBound_mono le_rfl zero_le_one K.2 (sub_nonneg.2 hab)
  refine ⟨K * G, ?_⟩
  have hs₀ : (0 : ℝ) < min δ (δ / (K * G + 1)) :=
    lt_min hδ (div_pos hδ (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hs₀] with s hs
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at hs
  have hsδ : |s| ≤ δ := hs.1.le
  have hsG := (lt_div_iff₀ (by positivity : (0 : ℝ) < K * G + 1)).1 hs.2
  have hcl : ∀ y : ℝ, |max (-δ) (min δ y)| ≤ δ := fun y =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl_eq : ∀ y : ℝ, |y| ≤ δ → max (-δ) (min δ y) = y := fun y hy => by
    rw [min_eq_right (abs_le.1 hy).2, max_eq_right (abs_le.1 hy).1]
  have hcl_lip : LipschitzWith 1 fun y : ℝ => max (-δ) (min δ y) :=
    (LipschitzWith.id.const_min δ).const_max (-δ)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℝ,
      f = fun t y => V (s, t, c t + max (-δ) (min δ y)) - V (0, t, c t) := ⟨_, rfl⟩
  have hlip : ∀ t ∈ Icc a b, LipschitzWith K (f t) := fun t ht =>
    LipschitzWith.of_dist_le_mul fun y y' => by
      rw [Real.dist_eq, Real.dist_eq, hKr]
      simp only [hf, sub_sub_sub_cancel_right]
      exact (abs_sub_le_of_forall_abs_sub_sub_le (hT t ht) (hM t ht).2 hsδ (hcl y')
        (hcl y)).trans (mul_le_mul_of_nonneg_left (by
          simpa [Real.dist_eq] using hcl_lip.dist_le_mul y y') (by positivity))
  have hbd : ∀ t ∈ Icc a b, ∀ y, |f t y| ≤ (2 * M + 1) * δ := fun t ht y => by
    simpa [hf] using abs_sub_le_of_forall_abs_sub_sub_le_two_mul hδ.le (hT t ht) zero_le_one
      (hM t ht).1 (hM t ht).2 hsδ (hcl y)
  have hL0 : 0 ≤ (2 * (M : ℝ) + 1) * δ := by positivity
  have hPL : IsPicardLindelof f (tmin := a) (tmax := b) ⟨a, left_mem_Icc.2 hab⟩ 0
      ⟨(2 * M + 1) * δ * (b - a), mul_nonneg hL0 (sub_nonneg.2 hab)⟩ 0
      ⟨(2 * M + 1) * δ, hL0⟩ K :=
    { lipschitzOnWith := fun t ht => (hlip t ht).lipschitzOnWith
      continuousOn := fun y _ => by
        rw [hf]
        exact ((hV.continuous.comp (continuous_const.prodMk (continuous_id.prodMk
          (hc.add continuous_const)))).sub (hV.continuous.comp (continuous_const.prodMk
            (continuous_id.prodMk hc)))).continuousOn
      norm_le := fun t ht y _ => (Real.norm_eq_abs _).trans_le (hbd t ht y)
      mul_max_le := by
        simp only [sub_self, NNReal.coe_zero, sub_zero]
        rw [max_eq_left (sub_nonneg.2 hab)]
        exact le_rfl }
  obtain ⟨Y, hY0, hY⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hYc : ContinuousOn Y (Icc a b) := fun t ht => (hY t ht).continuousWithinAt
  have hf0 : ∀ t ∈ Icc a b, |f t 0| ≤ K * |s| := fun t ht => by
    simpa [hf, hcl_eq 0 (by simp [hδ.le]), hKr] using
      abs_sub_le_of_forall_abs_sub_sub_le_fst hδ.le (hT t ht) (hM t ht).1 hsδ
  have hgr := dist_le_of_approx_trajectories_ODE_of_mem (v := f) (s := fun _ => univ) (K := K)
    (δ := 0)
    (fun t ht => (hlip t (Ico_subset_Icc_self ht)).lipschitzOnWith) hYc
    (fun t ht => (hY t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun t _ => (dist_self _).le) (fun _ _ => mem_univ _)
    (continuousOn_const (c := (0 : ℝ))) (fun t _ => hasDerivWithinAt_const t _ (0 : ℝ))
    (fun t ht => (dist_comm _ _).trans_le ((Real.dist_eq _ _).trans_le
      (by simpa using hf0 t (Ico_subset_Icc_self ht)))) (fun _ _ => mem_univ _)
    (by simp [hY0])
  have hYb : ∀ t ∈ Icc a b, |Y t| ≤ K * G * |s| := fun t ht =>
    calc |Y t| ≤ gronwallBound 0 K (K * |s|) (t - a) := by simpa [Real.dist_eq] using hgr t ht
      _ = K * |s| * gronwallBound 0 K 1 (t - a) := gronwallBound_zero_eq_mul _ _ _
      _ ≤ K * |s| * G := mul_le_mul_of_nonneg_left ((gronwallBound_mono le_rfl zero_le_one
          K.2 (sub_le_sub_right ht.2 a)).trans_eq hG.symm) (by positivity)
      _ = K * G * |s| := by ring
  have hYδ : ∀ t ∈ Icc a b, |Y t| ≤ δ := fun t ht => (hYb t ht).trans (by
    nlinarith [abs_nonneg s, mul_nonneg K.2 hG0])
  refine ⟨Y, hY0, fun t ht => ?_, fun t ht => (hYb t ht).trans_eq (by ring)⟩
  simpa only [hf, hcl_eq _ (hYδ t ht)] using hY t ht

/-- **Uniqueness on a compact interval for a `C¹` scalar field**: two solutions of
`y' = V (s, t, y)` on `Icc a b` with the same initial value agree there; the Lipschitz constant on
the bounded set their values lie in comes from compactness. -/
lemma ContDiff.eqOn_of_isIntegralCurveOn_Icc (hV : ContDiff ℝ 1 V) {s : ℝ} {y₁ y₂ : ℝ → ℝ}
    (h₁ : IsIntegralCurveOn y₁ (fun t y ↦ V (s, t, y)) (Icc a b))
    (h₂ : IsIntegralCurveOn y₂ (fun t y ↦ V (s, t, y)) (Icc a b)) (ha : y₁ a = y₂ a) :
    EqOn y₁ y₂ (Icc a b) := by
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h₁.continuousOn
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h₂.continuousOn
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_closedBall (0 : ℝ) (max R₁ R₂))).exists_bound_of_continuousOn
      (((hV.continuous_fderiv one_ne_zero).comp ((continuous_const :
        Continuous fun _ : ℝ × ℝ => s).prodMk continuous_id)).continuousOn
          (s := Icc a b ×ˢ closedBall (0 : ℝ) (max R₁ R₂)))
  refine ODE_solution_unique_of_mem_Icc_right (v := fun t z => V (s, t, z))
    (s := fun _ => closedBall 0 (max R₁ R₂)) (K := ⟨max K 0, le_max_right _ _⟩)
    (fun t ht => ?_) h₁.continuousOn
    (fun t ht => (h₁ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => mem_closedBall_zero_iff.2 ((hR₁ t (Ico_subset_Icc_self ht)).trans
      (le_max_left _ _))) h₂.continuousOn
    (fun t ht => (h₂ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => mem_closedBall_zero_iff.2 ((hR₂ t (Ico_subset_Icc_self ht)).trans
      (le_max_right _ _))) ha
  refine (convex_closedBall (0 : ℝ) _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun z => fderiv ℝ V (s, t, z) (0, 0, 1)) (fun z _ =>
      (((hV.differentiable one_ne_zero) (s, t, z)).hasFDerivAt.comp_hasDerivAt z
        (HasDerivAt.prodMk (hasDerivAt_const z s) (HasDerivAt.prodMk (hasDerivAt_const z t)
          (hasDerivAt_id' z)))).hasDerivWithinAt) (fun z hz => NNReal.coe_le_coe.1 ?_)
  rw [coe_nnNorm]
  exact calc ‖fderiv ℝ V (s, t, z) (0, 0, 1)‖
        ≤ ‖fderiv ℝ V (s, t, z)‖ * ‖((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ max K 0 * 1 := mul_le_mul ((hK (t, z) ⟨Ico_subset_Icc_self ht, hz⟩).trans
          (le_max_left _ _)) (by simp [Prod.norm_def]) (norm_nonneg _) (le_max_right _ _)
      _ = max K 0 := mul_one _

/-- **Solutions near a solution, as a family**: for `V` of class `C¹` and `z` a solution of
`y' = V (0, t, y)` on `Icc a b`, there are solutions `Z s` of `y' = V (s, t, y)` on `Icc a b`
with `Z s a = z a`, for every `s` near `0` (for `b < a` the interval is empty and `Z s = z`). -/
lemma ContDiff.exists_forall_isIntegralCurveOn_Icc (hV : ContDiff ℝ 1 V)
    {z : ℝ → ℝ} (hz : IsIntegralCurveOn z (fun t y ↦ V (0, t, y)) (Icc a b)) :
    ∃ Z : ℝ → ℝ → ℝ, ∀ᶠ s in 𝓝 (0 : ℝ), Z s a = z a ∧
      IsIntegralCurveOn (Z s) (fun t y ↦ V (s, t, y)) (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · exact ⟨fun _ ↦ z, Eventually.of_forall fun s ↦ ⟨rfl, fun t ht ↦ absurd (ht.1.trans ht.2)
      (not_le.2 hba)⟩⟩
  have hcl : ∀ τ, max a (min b τ) ∈ Icc a b := fun τ =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hceq : ∀ τ ∈ Icc a b, max a (min b τ) = τ := fun τ hτ => by
    rw [min_eq_right hτ.2, max_eq_right hτ.1]
  obtain ⟨C, hC⟩ := hV.exists_forall_hasDerivWithinAt_Icc_sub (c := fun τ ↦ z (max a (min b τ)))
    (hz.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      hcl)
  obtain ⟨Y, hY⟩ := hC.choice
  refine ⟨fun s τ ↦ z (max a (min b τ)) + Y s τ, hY.mono fun s hs ↦ ⟨?_, fun τ hτ ↦ ?_⟩⟩
  · beta_reduce
    rw [hs.1, add_zero, hceq a ⟨le_rfl, hab⟩]
  · refine (((hz τ hτ).congr_of_mem (fun x hx ↦ by rw [hceq x hx]) hτ).add
      (hs.2.1 τ hτ)).congr_deriv ?_
    simp only [hceq τ hτ]
    ring

/-- **The derivative of a solution in the parameter solves the variational equation** (Hartman,
*Ordinary Differential Equations*, Ch. V, Theorem 3.1, scalar case): for `V` of class `C¹` and a
family `Z s` of solutions of `z' = V (s, t, z)` on `Icc a b` with a common initial value for `s`
near `0`, `s ↦ Z s t` has at `0` the derivative `ζ t`, for any `ζ` with `ζ a = 0` solving the
linear equation `ζ' = ∂ₛ V + ∂_z V · ζ` along `Z 0`. No differentiability of `Z` in `s` is
assumed: it is proved, by Grönwall against `s ζ` inside a tube where `V` is uniformly
differentiable, after the solutions are located in the tube by uniqueness and the cut-off
existence theorem. -/
lemma ContDiff.hasDerivAt_of_isIntegralCurveOn_Icc (hV : ContDiff ℝ 1 V) {Z : ℝ → ℝ → ℝ}
    (hZ : ∀ᶠ s in 𝓝 (0 : ℝ), Z s a = Z 0 a ∧
      IsIntegralCurveOn (Z s) (fun t y ↦ V (s, t, y)) (Icc a b))
    {ζ : ℝ → ℝ} (hζa : ζ a = 0)
    (hζ : IsIntegralCurveOn ζ (fun t y ↦ fderiv ℝ V (0, t, Z 0 t) (1, 0, 0) +
      fderiv ℝ V (0, t, Z 0 t) (0, 0, 1) * y) (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (fun s => Z s t) (ζ t) 0 := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hz := hZ.self_of_nhds.2
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ → ℝ, c = fun τ => Z 0 (max a (min b τ)) := ⟨_, rfl⟩
  have hc : Continuous c := hc_def ▸ hz.continuousOn.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun τ => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hceq : ∀ τ ∈ Icc a b, c τ = Z 0 τ := fun τ hτ => by
    simp only [hc_def, min_eq_right hτ.2, max_eq_right hτ.1]
  obtain ⟨C, hC⟩ := hV.exists_forall_hasDerivWithinAt_Icc_sub hc
  obtain ⟨M, hM⟩ := hV.exists_forall_abs_fderiv_le hc a b
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ.continuousOn
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, K = M + 1 := ⟨_, rfl⟩
  have hKr : (K : ℝ) = M + 1 := by rw [hK]; push_cast; ring
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = gronwallBound 0 K 1 (b - a) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    simpa [hG, gronwallBound_x0] using
      gronwallBound_mono le_rfl zero_le_one K.2 (sub_nonneg.2 hab)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB a ⟨le_rfl, hab⟩)
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro e he
  obtain ⟨ε, hε, hε1, hεe⟩ := exists_pos_le_one_mul_le he (by positivity : 0 ≤ (1 + B) * G)
  obtain ⟨δ, hδ, hT⟩ := hV.exists_pos_forall_abs_sub_sub_le hc a b hε
  have hT0 : ∀ τ ∈ Icc a b, ∀ σ y : ℝ, |σ| ≤ δ → |y| ≤ δ →
      |V (σ, τ, c τ + y) - V (0, τ, c τ) - (σ * fderiv ℝ V (0, τ, c τ) (1, 0, 0) +
        y * fderiv ℝ V (0, τ, c τ) (0, 0, 1))| ≤ ε * max |σ| |y| := fun τ hτ σ y hσ hy ↦ by
    simpa using hT τ hτ 0 0 σ y (by simp [hδ.le]) (by simp [hδ.le]) hσ hy
  have hr : (0 : ℝ) < min δ (δ / (|C| + B + 1)) := lt_min hδ (div_pos hδ (by positivity))
  filter_upwards [hZ, hC, Metric.ball_mem_nhds (0 : ℝ) hr] with s hZs hYs hs
  obtain ⟨Y, hY0, hY, hYb⟩ := hYs
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at hs
  have hsδ : |s| ≤ δ := hs.1.le
  have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < |C| + B + 1)).1 hs.2
  have hCs : |C| * |s| ≤ δ := by nlinarith [abs_nonneg s, abs_nonneg C]
  have hBs : |s| * B ≤ δ := by nlinarith [abs_nonneg s, abs_nonneg C]
  have hYδ : ∀ τ ∈ Icc a b, |Y τ| ≤ δ := fun τ hτ =>
    (hYb τ hτ).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg s)).trans hCs)
  have hζδ : ∀ τ ∈ Icc a b, |s * ζ τ| ≤ δ := fun τ hτ => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hB τ hτ) (abs_nonneg s)).trans hBs
  have hZY : EqOn (Z s) (fun τ => c τ + Y τ) (Icc a b) :=
    hV.eqOn_of_isIntegralCurveOn_Icc (s := s) hZs.2 (fun τ hτ => (((hz τ hτ).congr_of_mem
      (fun x hx => hceq x hx) hτ).add (hY τ hτ)).congr_deriv (by simp only [hceq τ hτ]; ring))
      (by rw [hZs.1, hY0, add_zero, hceq a ⟨le_rfl, hab⟩])
  have hgr := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun τ y => V (s, τ, c τ + y) - V (0, τ, c τ)) (s := fun _ => closedBall 0 δ) (K := K)
    (f := Y) (g := fun τ => s * ζ τ) (εf := 0) (εg := ε * (|s| * (1 + B))) (δ := 0)
    (fun τ hτ => LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hy hy'
      rw [Real.dist_eq, Real.dist_eq, hKr, sub_sub_sub_cancel_right]
      exact (abs_sub_le_of_forall_abs_sub_sub_le (hT τ (Ico_subset_Icc_self hτ))
        (hM τ (Ico_subset_Icc_self hτ)).2 hsδ hy' hy).trans
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
    hY.continuousOn
    (fun τ hτ => (hY τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hτ)) (fun τ _ => (dist_self _).le)
    (fun τ hτ => mem_closedBall_zero_iff.2 ((Real.norm_eq_abs _).trans_le
      (hYδ τ (Ico_subset_Icc_self hτ))))
    (fun τ hτ => (hζ.continuousOn τ hτ).const_smul s)
    (fun τ hτ => ((hζ τ (Ico_subset_Icc_self hτ)).const_mul s).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hτ))
    (fun τ hτ => by
      beta_reduce
      rw [← hceq τ (Ico_subset_Icc_self hτ), Real.dist_eq, abs_sub_comm]
      refine le_trans (le_of_eq (congrArg abs ?_)) ((hT0 τ (Ico_subset_Icc_self hτ) s
        (s * ζ τ) hsδ (hζδ τ (Ico_subset_Icc_self hτ))).trans (mul_le_mul_of_nonneg_left
          (max_le (le_mul_of_one_le_right (abs_nonneg s) (by linarith)) ?_) hε.le))
      · ring
      rw [abs_mul, mul_add, mul_one]
      exact le_add_of_nonneg_of_le (abs_nonneg s)
        (mul_le_mul_of_nonneg_left (hB τ (Ico_subset_Icc_self hτ)) (abs_nonneg s)))
    (fun τ hτ => mem_closedBall_zero_iff.2 ((Real.norm_eq_abs _).trans_le
      (hζδ τ (Ico_subset_Icc_self hτ)))) (by simp [hY0, hζa]) t ht
  rw [zero_add, gronwallBound_zero_eq_mul, Real.dist_eq] at hgr
  rw [zero_add, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, hZY ht]
  calc |c t + Y t - Z 0 t - s * ζ t| = |Y t - s * ζ t| := by rw [hceq t ht]; ring_nf
    _ ≤ ε * (|s| * (1 + B)) * gronwallBound 0 K 1 (t - a) := hgr
    _ ≤ ε * (|s| * (1 + B)) * G := by
        rw [hG]
        exact mul_le_mul_of_nonneg_left (gronwallBound_mono le_rfl zero_le_one K.2
          (sub_le_sub_right ht.2 a)) (by positivity)
    _ = ε * ((1 + B) * G) * |s| := by ring
    _ ≤ e * |s| := mul_le_mul_of_nonneg_right hεe (abs_nonneg s)

/-- **Uniqueness on `uIcc a b`** (either orientation): two solutions of `y' = V (s, t, y)` on
`uIcc a b` with the same value at `a` agree there. -/
lemma ContDiff.eqOn_of_isIntegralCurveOn_uIcc (hV : ContDiff ℝ 1 V) {s : ℝ} {y₁ y₂ : ℝ → ℝ}
    (h₁ : IsIntegralCurveOn y₁ (fun t y ↦ V (s, t, y)) (uIcc a b))
    (h₂ : IsIntegralCurveOn y₂ (fun t y ↦ V (s, t, y)) (uIcc a b)) (ha : y₁ a = y₂ a) :
    EqOn y₁ y₂ (uIcc a b) := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at h₁ h₂ ⊢
    exact hV.eqOn_of_isIntegralCurveOn_Icc h₁ h₂ ha
  · rw [uIcc_of_ge hba] at h₁ h₂ ⊢
    refine fun t ht ↦ ?_
    simpa using hV.neg_comp_neg_time.eqOn_of_isIntegralCurveOn_Icc
      (isIntegralCurveOn_neg_Icc_iff.2 h₁) (isIntegralCurveOn_neg_Icc_iff.2 h₂)
        (by simpa using ha) (⟨neg_le_neg ht.2, neg_le_neg ht.1⟩ : -t ∈ Icc (-a) (-b))

/-- **Solutions near a solution on `uIcc a b`** (either orientation): for `V` of class `C¹` and `z`
a solution of `y' = V (0, t, y)` on `uIcc a b`, there are solutions `Z s` of `y' = V (s, t, y)` on
`uIcc a b` with `Z s a = z a`, for every `s` near `0`; for `b < a` the backward initial value
problem, by time reversal. -/
lemma ContDiff.exists_forall_isIntegralCurveOn_uIcc (hV : ContDiff ℝ 1 V) {z : ℝ → ℝ}
    (hz : IsIntegralCurveOn z (fun t y ↦ V (0, t, y)) (uIcc a b)) :
    ∃ Z : ℝ → ℝ → ℝ, ∀ᶠ s in 𝓝 (0 : ℝ), Z s a = z a ∧
      IsIntegralCurveOn (Z s) (fun t y ↦ V (s, t, y)) (uIcc a b) := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hz ⊢
    exact hV.exists_forall_isIntegralCurveOn_Icc hz
  · rw [uIcc_of_ge hba] at hz ⊢
    obtain ⟨Z, hZ⟩ := hV.neg_comp_neg_time.exists_forall_isIntegralCurveOn_Icc
      (isIntegralCurveOn_neg_Icc_iff.2 hz)
    exact ⟨fun s t ↦ Z s (-t), hZ.mono fun s hs ↦ ⟨by simpa using hs.1,
      isIntegralCurveOn_neg_Icc_iff.1 (by simpa using hs.2)⟩⟩

/-- **The derivative of a solution in the parameter on `uIcc a b`** (either orientation; Hartman,
Ch. V, Theorem 3.1, scalar case): for `V` of class `C¹` and a family `Z s` of solutions of
`z' = V (s, t, z)` on `uIcc a b` with a common value at `a`, `s ↦ Z s t` has at `0` the derivative
`ζ t`, for any `ζ` with `ζ a = 0` solving `ζ' = ∂ₛ V + ∂_z V · ζ` along `Z 0`. -/
lemma ContDiff.hasDerivAt_of_isIntegralCurveOn_uIcc (hV : ContDiff ℝ 1 V) {Z : ℝ → ℝ → ℝ}
    (hZ : ∀ᶠ s in 𝓝 (0 : ℝ), Z s a = Z 0 a ∧
      IsIntegralCurveOn (Z s) (fun t y ↦ V (s, t, y)) (uIcc a b))
    {ζ : ℝ → ℝ} (hζa : ζ a = 0)
    (hζ : IsIntegralCurveOn ζ (fun t y ↦ fderiv ℝ V (0, t, Z 0 t) (1, 0, 0) +
      fderiv ℝ V (0, t, Z 0 t) (0, 0, 1) * y) (uIcc a b)) {t : ℝ} (ht : t ∈ uIcc a b) :
    HasDerivAt (fun s => Z s t) (ζ t) 0 := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hZ hζ ht
    exact hV.hasDerivAt_of_isIntegralCurveOn_Icc hZ hζa hζ ht
  · rw [uIcc_of_ge hba] at hZ hζ ht
    have hd : ∀ p w : ℝ × ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ -V (p.1, -p.2.1, p.2.2)) p w =
        -fderiv ℝ V (p.1, -p.2.1, p.2.2) (w.1, -w.2.1, w.2.2) := fun p w ↦
      ((hV.differentiable one_ne_zero) _).fderiv_neg_comp_neg_time w
    have hζ' : IsIntegralCurveOn (fun t ↦ ζ (-t))
        (fun t y ↦ -(fderiv ℝ V (0, -t, Z 0 (-t)) (1, 0, 0) +
          fderiv ℝ V (0, -t, Z 0 (-t)) (0, 0, 1) * y)) (Icc (-a) (-b)) := by
      rw [← Set.neg_Icc]
      exact isIntegralCurveOn_comp_neg_iff.2 hζ
    simpa using hV.neg_comp_neg_time.hasDerivAt_of_isIntegralCurveOn_Icc
      (Z := fun s t ↦ Z s (-t)) (ζ := fun t ↦ ζ (-t))
      (hZ.mono fun s hs ↦ ⟨by simpa using hs.1, isIntegralCurveOn_neg_Icc_iff.2 hs.2⟩)
      (by simpa using hζa) (fun τ hτ ↦ (hζ' τ hτ).congr_deriv (by simp only [hd]; simp; ring))
      (⟨neg_le_neg ht.2, neg_le_neg ht.1⟩ : -t ∈ Icc (-a) (-b))

end Parameter

section Linear

open intervalIntegral

/-- **The integrating factor solves the linear equation**: for `A`, `B` continuous,
`ζ t = e^{β t} ∫_a^t e^{-β τ} A τ dτ`, `β t = ∫_a^t B`, has `ζ' = A + B ζ` everywhere (and
`ζ a = 0`). -/
lemma Continuous.hasDerivAt_exp_integral_mul_integral {A B : ℝ → ℝ} (hA : Continuous A)
    (hB : Continuous B) (a t : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (∫ τ in a..t, B τ) *
        ∫ τ in a..t, Real.exp (-∫ σ in a..τ, B σ) * A τ)
      (A t + B t * (Real.exp (∫ τ in a..t, B τ) *
        ∫ τ in a..t, Real.exp (-∫ σ in a..τ, B σ) * A τ)) t := by
  have hβ : ∀ t, HasDerivAt (fun t ↦ ∫ τ in a..t, B τ) (B t) t := fun t ↦
    (hB.integral_hasStrictDerivAt a t).hasDerivAt
  have hβc : Continuous fun t ↦ ∫ τ in a..t, B τ :=
    continuous_iff_continuousAt.2 fun t ↦ (hβ t).continuousAt
  have hI : Continuous fun τ ↦ Real.exp (-∫ σ in a..τ, B σ) * A τ := hβc.neg.rexp.mul hA
  have hexp : ∀ x y : ℝ, Real.exp x * (Real.exp (-x) * y) = y := fun x y ↦ by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine (((hβ t).exp).mul (hI.integral_hasStrictDerivAt a t).hasDerivAt).congr_deriv ?_
  rw [hexp]
  ring

/-- **Variation of constants against a source**: if `β' = B`, `ζ' = A + B ζ` and
`v' = A + B v + e` on `uIoo a b`, with `ζ`, `v`, `e` continuous on `uIcc a b`, then
`ζ b - v b = e^{β b - β a} (ζ a - v a) - ∫_a^b e^{β b - β t} e t dt`, `a` and `b` in either order:
the integrating factor `e^{-β}` makes `e^{-β} (ζ - v)` a primitive of `-e^{-β} e`. -/
lemma sub_eq_exp_mul_sub_sub_integral_of_hasDerivAt {β B A e ζ v : ℝ → ℝ} {a b : ℝ}
    (hβ : ∀ t, HasDerivAt β (B t) t) (hζc : ContinuousOn ζ (uIcc a b))
    (hvc : ContinuousOn v (uIcc a b)) (hec : ContinuousOn e (uIcc a b))
    (hζ : ∀ t ∈ uIoo a b, HasDerivAt ζ (A t + B t * ζ t) t)
    (hv : ∀ t ∈ uIoo a b, HasDerivAt v (A t + B t * v t + e t) t) :
    ζ b - v b = Real.exp (β b - β a) * (ζ a - v a) -
      ∫ t in a..b, Real.exp (β b - β t) * e t := by
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun t ↦ (hβ t).continuousAt
  have hFc : ContinuousOn (fun t ↦ Real.exp (-β t) * (ζ t - v t)) (uIcc a b) :=
    hβc.neg.rexp.continuousOn.mul (hζc.sub hvc)
  have hFd : ∀ t ∈ uIoo a b, HasDerivAt (fun t ↦ Real.exp (-β t) * (ζ t - v t))
      (-(Real.exp (-β t) * e t)) t := fun t ht ↦
    (((hβ t).neg.exp).mul ((hζ t ht).sub (hv t ht))).congr_deriv (by
      simp only [Pi.neg_apply, Pi.sub_apply]
      ring)
  have hFi : IntervalIntegrable (fun t ↦ -(Real.exp (-β t) * e t)) MeasureTheory.volume a b :=
    (hβc.neg.rexp.continuousOn.mul hec).neg.intervalIntegrable
  have hF : ∫ t in a..b, -(Real.exp (-β t) * e t) =
      Real.exp (-β b) * (ζ b - v b) - Real.exp (-β a) * (ζ a - v a) := by
    rcases le_total a b with hab | hba
    · rw [uIcc_of_le hab] at hFc
      rw [uIoo_of_le hab] at hFd
      exact integral_eq_sub_of_hasDerivAt_of_le hab hFc hFd hFi
    · rw [uIcc_of_ge hba] at hFc
      rw [uIoo_of_ge hba] at hFd
      rw [integral_symm, integral_eq_sub_of_hasDerivAt_of_le hba hFc hFd hFi.symm, neg_sub]
  rw [integral_neg] at hF
  have hexp : ∀ x y : ℝ, Real.exp x * (Real.exp (-x) * y) = y := fun x y ↦ by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  calc ζ b - v b = Real.exp (β b) * (Real.exp (-β b) * (ζ b - v b)) := (hexp _ _).symm
    _ = Real.exp (β b) * (Real.exp (-β a) * (ζ a - v a) -
        ∫ t in a..b, Real.exp (-β t) * e t) := congrArg (Real.exp (β b) * ·) (by linarith)
    _ = _ := by
      rw [mul_sub, ← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg, ← integral_const_mul]
      simp only [← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]

end Linear
