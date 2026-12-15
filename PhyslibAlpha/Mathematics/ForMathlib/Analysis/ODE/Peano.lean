/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# One-sided Peano existence at an inward direction

A cone about the initial direction suffices for existence inside an arbitrary
set.

## i. Overview

The proof uses delayed integral equations, compactness of closed balls
and the mean value estimate on short chords. No extension of the field across
the boundary and no uniqueness theorem are used.

## ii. Key results

* `norm_sub_smul_le_of_hasDerivWithinAt`
* `hasDerivWithinAt_of_tendsto_of_eventually_bound`
* `exists_integralCurve_of_tube`
* `exists_integralCurve_of_inward`

## iii. Table of contents

- A. One-sided Peano existence at an inward direction

## iv. References

* `Mathlib.Analysis.ODE.PicardLindelof`
* `Mathlib.Analysis.Calculus.Deriv.Slope`
* `Mathlib.Analysis.Normed.Module.FiniteDimension`
-/

/-!
## A. One-sided Peano existence at an inward direction
-/

public section

open Set Filter Metric MeasureTheory
open scoped Topology

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {F : E → E} {x : E} {r T : ℝ}

/-- If the derivative stays in a ball, every chord has slope in that ball.
The estimate without division also covers degenerate chords. -/
lemma norm_sub_smul_le_of_hasDerivWithinAt {a b : ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (ha : a ∈ I) (hb : b ∈ I) {g v : ℝ → E} {w : E}
    (hd : ∀ t ∈ I, HasDerivWithinAt g (v t) I t) (hv : ∀ t ∈ I, ‖v t - w‖ ≤ r) :
    ‖g b - g a - (b - a) • w‖ ≤ r * ‖b - a‖ := by
  have h (t) (ht : t ∈ I) :
      HasDerivWithinAt (fun z ↦ g z - z • w) (v t - w) I t := by
    simpa using! (hd t ht).sub ((hasDerivAt_id' t).smul_const w).hasDerivWithinAt
  rw [sub_smul, sub_sub_sub_comm]
  exact hI.norm_image_sub_le_of_norm_hasDerivWithin_le h hv ha hb

/-- Method of steps for a positive delay. The tube with section at time `t`
given by the ball about `x + t • F x` of radius `r * t` is invariant. -/
lemma exists_delayed_integralCurve [CompleteSpace E] (hT : 0 < T)
    (hF : ContinuousOn F s)
    (htube : ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (x + t • F x) (r * t),
      z ∈ s ∧ ‖F z - F x‖ ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → E, g 0 = x ∧ ∀ t ∈ Icc 0 T,
      g t ∈ closedBall (x + t • F x) (r * t) ∧
      HasDerivWithinAt g (F (g (max 0 (t - δ)))) (Icc 0 T) t := by
  let I := Icc 0 T
  have h₀ : (0 : ℝ) ∈ I := left_mem_Icc.mpr hT.le
  let d := fun t : ℝ ↦ max 0 (t - δ)
  have hm : MapsTo d I I := fun t ht ↦
    ⟨le_max_left _ _, max_le hT.le ((sub_le_self t hδ.le).trans ht.2)⟩
  let P := fun g : ℝ → E ↦ fun t : ℝ ↦ x + ∫ u in (0 : ℝ)..t, F (g (d u))
  have step {g : ℝ → E} (hc : ContinuousOn g I)
      (hg : ∀ t ∈ I, g t ∈ closedBall (x + t • F x) (r * t)) :
      P g 0 = x ∧ ∀ t ∈ I, P g t ∈ closedBall (x + t • F x) (r * t) ∧
        HasDerivWithinAt (P g) (F (g (d t))) I t := by
    have hz : P g 0 = x := by simp [P]
    have hgd := hc.comp (f := d) (by unfold d; fun_prop) hm
    have hfd := hF.comp hgd (fun t ht ↦ (htube _ (hm ht) _ (hg _ (hm ht))).1)
    have hd (t) (ht : t ∈ I) : HasDerivWithinAt (P g) (F (g (d t))) I t := by
      have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
      exact (intervalIntegral.integral_hasDerivWithinAt_right
        (hfd.mono (uIcc_subset_Icc h₀ ht) |>.intervalIntegrable)
        (hfd.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (hfd t ht)).const_add x
    refine ⟨hz, fun t ht ↦ ⟨?_, hd t ht⟩⟩
    have h := norm_sub_smul_le_of_hasDerivWithinAt (convex_Icc 0 T) h₀ ht hd
      (fun u hu ↦ (htube _ (hm hu) _ (hg _ (hm hu))).2)
    rw [mem_closedBall, dist_eq_norm, ← sub_sub]
    simpa only [hz, sub_zero, Real.norm_of_nonneg ht.1] using h
  have iter (n : ℕ) : ∃ g : ℝ → E, ContinuousOn g I ∧
      (∀ t ∈ I, g t ∈ closedBall (x + t • F x) (r * t)) ∧
      ∀ t ∈ I, t ≤ n * δ → g t = P g t := by
    induction n with
    | zero =>
      refine ⟨fun t ↦ x + t • F x, by fun_prop, fun t ht ↦ ?_, fun t ht h ↦ ?_⟩
      · have hr : 0 ≤ r := by
          have h := htube 0 h₀ x (by simp)
          exact (norm_nonneg _).trans h.2
        exact mem_closedBall_self (mul_nonneg hr ht.1)
      · have ht' := ht.1.antisymm (by simpa using h)
        simp [← ht', P]
    | succ n ih =>
      obtain ⟨g, hc, hg, he⟩ := ih
      obtain ⟨-, hd⟩ := step hc hg
      refine ⟨P g, fun t ht ↦ (hd t ht).2.continuousWithinAt, fun t ht ↦ (hd t ht).1,
        fun t ht h ↦ congrArg (x + ·) (intervalIntegral.integral_congr ?_)⟩
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      have hd' : d u ≤ n * δ := by
        rw [Nat.cast_succ, add_mul, one_mul] at h
        exact max_le (by positivity) (sub_le_iff_le_add.mpr (hu.2.trans h))
      exact congrArg F (he _ (hm ⟨hu.1, hu.2.trans ht.2⟩) hd')
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  rw [div_lt_iff₀ hδ] at hn
  obtain ⟨g, hc, hg, he⟩ := iter n
  obtain ⟨hz, hd⟩ := step hc hg
  refine ⟨P g, hz, fun t ht ↦ ⟨(hd t ht).1, ?_⟩⟩
  have he' : P g (d t) = g (d t) := (he _ (hm ht) ((hm ht).2.trans hn.le)).symm
  rw [he']
  exact (hd t ht).2

/-- A pointwise limit has the prescribed derivative if the approximating
derivatives approach it uniformly on shrinking relative neighbourhoods. -/
lemma hasDerivWithinAt_of_tendsto_of_eventually_bound
    {ι : Type*} {l : Filter ι} [l.NeBot] {g v : ι → ℝ → E} {f : ℝ → E}
    {I : Set ℝ} (hI : Convex ℝ I) {t : ℝ} (ht : t ∈ I)
    (hg : ∀ u ∈ I, Tendsto (fun i ↦ g i u) l (𝓝 (f u)))
    (hd : ∀ᶠ i in l, ∀ u ∈ I, HasDerivWithinAt (g i) (v i u) I u)
    {w : E} (hv : ∀ ε > 0, ∃ d > 0, ∀ᶠ i in l, ∀ u ∈ I ∩ ball t d, ‖v i u - w‖ ≤ ε) :
    HasDerivWithinAt f w I t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨d, hd', h⟩ := hv (ε / 2) (half_pos hε)
  refine ⟨d, hd', fun u hu hum ↦ ?_⟩
  have hn : u - t ≠ 0 := sub_ne_zero.mpr hu.2
  have hle : ‖f u - f t - (u - t) • w‖ ≤ ε / 2 * ‖u - t‖ := by
    refine le_of_tendsto (((hg u hu.1).sub (hg t ht)).sub_const ((u - t) • w)).norm ?_
    filter_upwards [h, hd] with i hi hi'
    exact norm_sub_smul_le_of_hasDerivWithinAt (hI.inter (convex_ball _ _))
      ⟨ht, mem_ball_self hd'⟩ ⟨hu.1, hum⟩ (fun z hz ↦ (hi' z hz.1).mono inter_subset_left) hi
  rw [dist_eq_norm, slope_def_module, ← inv_smul_smul₀ hn w, ← smul_sub, norm_smul, norm_inv]
  exact lt_of_le_of_lt ((inv_mul_le_iff₀ (norm_pos_iff.mpr hn)).mpr
    (by rwa [mul_comm])) (half_lt_self hε)

/-- **Peano existence inside a tube.** A continuous field which carries the
tube back into its ball of allowed velocities has a solution in the tube.
Finite dimension supplies compactness of the sections of the tube. -/
lemma exists_integralCurve_of_tube [FiniteDimensional ℝ E] (hT : 0 < T)
    (hF : ContinuousOn F s)
    (htube : ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (x + t • F x) (r * t),
      z ∈ s ∧ ‖F z - F x‖ ≤ r) :
    ∃ f : ℝ → E, f 0 = x ∧ ∀ t ∈ Icc 0 T, f t ∈ s ∧
      HasDerivWithinAt f (F (f t)) (Icc 0 T) t := by
  let I := Icc 0 T
  have h₀ : (0 : ℝ) ∈ I := left_mem_Icc.mpr hT.le
  let l := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have hl : (l : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hp : ∀ᶠ δ in (l : Filter ℝ), 0 < δ := hl self_mem_nhdsWithin
  have hn : (l : Filter ℝ) ≤ 𝓝 0 := hl.trans nhdsWithin_le_nhds
  choose! g hg hg' using fun δ (hδ : 0 < δ) ↦ exists_delayed_integralCurve hT hF htube hδ
  have hlim (t) (ht : t ∈ I) : ∃ z ∈ closedBall (x + t • F x) (r * t),
      Tendsto (fun δ ↦ g δ t) (l : Filter ℝ) (𝓝 z) :=
    (isCompact_closedBall _ _).ultrafilter_le_nhds' (l.map (fun δ ↦ g δ t))
      (hp.mono fun δ hδ ↦ (hg' δ hδ t ht).1)
  choose! f hf hf' using hlim
  have hfx : f 0 = x := tendsto_nhds_unique (hf' _ h₀)
    (tendsto_const_nhds.congr' (hp.mono fun δ hδ ↦ (hg δ hδ).symm))
  let v := fun δ t ↦ F (g δ (max 0 (t - δ)))
  have hd (δ) (hδ : 0 < δ) (t) (ht : t ∈ I) : HasDerivWithinAt (g δ) (v δ t) I t :=
    (hg' δ hδ t ht).2
  have hm (δ) (hδ : 0 < δ) (u) (hu : u ∈ I) : max 0 (u - δ) ∈ I :=
    ⟨le_max_left _ _, max_le hT.le ((sub_le_self u hδ.le).trans hu.2)⟩
  have hr : 0 ≤ r := (norm_nonneg _).trans (htube _ h₀ _ (hf _ h₀)).2
  let C := r + ‖F x‖ + 1
  have hC : 0 < C := by unfold C; positivity
  have hbound (δ) (hδ : 0 < δ) (u) (hu : u ∈ I) : ‖v δ u‖ ≤ C := by
    have hu' := hm δ hδ u hu
    have h : ‖v δ u - F x‖ ≤ r := (htube _ hu' _ (hg' δ hδ _ hu').1).2
    exact (norm_le_norm_sub_add (v δ u) (F x)).trans (by unfold C; linarith)
  refine ⟨f, hfx, fun t ht ↦ ⟨(htube _ ht _ (hf _ ht)).1,
    hasDerivWithinAt_of_tendsto_of_eventually_bound (convex_Icc 0 T) ht hf'
      (hp.mono hd) ?_⟩⟩
  intro ε hε
  obtain ⟨a, ha, h⟩ := Metric.continuousWithinAt_iff.mp
    (hF _ (htube _ ht _ (hf _ ht)).1) ε hε
  let d := a / (4 * C)
  have hd' : 0 < d := by unfold d; positivity
  refine ⟨d, hd', ?_⟩
  filter_upwards [hp, hn (gt_mem_nhds hd'), (hf' t ht).eventually
    (ball_mem_nhds _ (half_pos ha))] with δ hδ hδ' htδ
  intro u hu
  have hu' := hm δ hδ u hu.1
  rw [← dist_eq_norm]
  refine (h (htube _ hu' _ (hg' δ hδ _ hu').1).1 ?_).le
  have hu₁ : ‖max 0 (u - δ) - t‖ ≤ 2 * d := by
    have hu₂ := hu.2
    rw [mem_ball, Real.dist_eq, abs_lt] at hu₂
    rw [Real.norm_eq_abs, abs_le]
    have hδd : δ < d := hδ'
    exact ⟨by linarith [le_max_right (0 : ℝ) (u - δ)],
      sub_le_iff_le_add.mpr (max_le (by linarith [ht.1]) (by linarith))⟩
  have h₁ := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (hd δ hδ)
    (hbound δ hδ) ht hu'
  have he : C * (2 * d) = a / 2 := by unfold d; field_simp; norm_num
  have h₂ := h₁.trans ((mul_le_mul_of_nonneg_left hu₁ hC.le).trans he.le)
  rw [← dist_eq_norm] at h₂
  exact lt_of_le_of_lt (dist_triangle _ (g δ t) _) (by
    linarith [mem_ball.mp htδ])

/-- A cone with axis the initial velocity admits a one-sided integral curve.
Only relative continuity inside the domain is needed. -/
lemma exists_integralCurve_of_inward [FiniteDimensional ℝ E] (hx : x ∈ s)
    (hF : ContinuousOn F s)
    (hc : ∀ᶠ q : ℝ × E in 𝓝 (0, F x), 0 ≤ q.1 → x + q.1 • q.2 ∈ s) :
    ∃ T > (0 : ℝ), ∃ f : ℝ → E, f 0 = x ∧ ∀ t ∈ Icc 0 T, f t ∈ s ∧
      HasDerivWithinAt f (F (f t)) (Icc 0 T) t := by
  obtain ⟨b, hb, h⟩ := Metric.mem_nhds_iff.mp hc
  let r := b / 2
  have hr : 0 < r := half_pos hb
  obtain ⟨a, ha, hf⟩ := Metric.continuousWithinAt_iff.mp (hF x hx) r hr
  let C := r + ‖F x‖ + 1
  have hC : 0 < C := by unfold C; positivity
  let T := min r (a / C)
  have hT : 0 < T := lt_min hr (div_pos ha hC)
  refine ⟨T, hT, exists_integralCurve_of_tube (r := r) hT hF ?_⟩
  intro t ht z hz
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    simp at hz
    subst z
    exact ⟨hx, by simpa using hr.le⟩
  let v := t⁻¹ • (z - x)
  have hv : dist v (F x) ≤ r := by
    unfold v
    rw [dist_eq_norm, ← inv_smul_smul₀ hp.ne' (F x), ← smul_sub, norm_smul, norm_inv,
      Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp, mul_comm t]
    simpa only [mem_closedBall, dist_eq_norm, ← sub_sub] using hz
  have hz' : x + t • v = z := by simp [v, smul_inv_smul₀ hp.ne']
  have hz₁ : z ∈ s := by
    rw [← hz']
    apply h (a := (t, v)) _ hp.le
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_pos hp]
    exact ⟨(ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hb),
      hv.trans_lt (half_lt_self hb)⟩
  refine ⟨hz₁, ?_⟩
  rw [← dist_eq_norm]
  apply le_of_lt (hf hz₁ _)
  rw [← hz', dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp.le]
  have hv' : ‖v‖ < C := by
    rw [dist_eq_norm] at hv
    unfold C
    linarith [norm_le_norm_sub_add v (F x)]
  exact (mul_lt_mul_of_pos_left hv' hp).trans_le
    ((le_div_iff₀ hC).mp (ht.2.trans (min_le_right _ _)))

end ODE
