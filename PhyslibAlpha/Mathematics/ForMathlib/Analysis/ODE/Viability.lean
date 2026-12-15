/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Flow invariance of a convex body under a tangent field

Let `K` be a closed convex set with nonempty interior in a real Banach space, and `f` a field,
Lipschitz on `K` near a point `z₀ ∈ K`, such that `f z` and `-f z` lie in the positive tangent cone
of `K` at every point `z ∈ K` near `z₀`.

## i. Overview

Then near `z₀` the solutions of `ż = f z` starting in `K`
exist on one time interval `(-ε, ε)`, stay in `K`, and depend continuously on the initial point
(`exists_continuousOn_forall_mem_hasDerivAt_of_mem_posTangentConeAt`). Only `f` on `K` enters.

The field is extended off `K` through the *radial retraction* onto `K` about an interior point
(`radialRetraction`), which is Lipschitz on bounded sets. Along a solution of the extended field
the gauge of `K` has upper right Dini derivative at most `0` where it is at least `1`
(`gauge_add_smul_le_of_mem_posTangentConeAt`), so it never exceeds `1`
(`mem_of_forall_hasDerivWithinAt_of_mem_posTangentConeAt`).

* `radialRetraction K p`: the retraction of the ambient space onto `K` along the rays from `p`.

**Implementation notes**

The tangent cone is Mathlib's positive cone `posTangentConeAt`. The symmetric cone
`tangentConeAt ℝ` does not work: at the end point of `[0, ∞)` it is all of `ℝ`, and the field `1`
has no backward solution in `[0, ∞)` from `0`.

## ii. Key results

* `radialRetraction_mem`, `radialRetraction_of_mem`, `norm_radialRetraction_sub_le`: the
  retraction lands in `K`, fixes `K`, and is Lipschitz on bounded sets.
* `mem_of_forall_hasDerivWithinAt_of_mem_posTangentConeAt`: forward invariance.
* `exists_continuousOn_forall_mem_hasDerivAt_of_mem_posTangentConeAt`: local solutions in `K` in
  both time directions.

## iii. Table of contents

- A. The radial retraction onto a convex body
- B. The gauge along a tangent direction
- C. Forward invariance
- D. Local solutions in the convex body

## iv. References

* `Mathlib.Analysis.ODE.ExistUnique`
* `Mathlib.Analysis.Convex.Gauge`
* `Mathlib.Analysis.Calculus.TangentCone.Real`
-/

@[expose] public noncomputable section

open Set Filter Metric Function
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-!
## A. The radial retraction onto a convex body
-/

section Retraction

variable {K : Set E} {p : E}

/-- The *radial retraction* onto `K` about `p`: the point `y` moved towards `p` along the ray from
`p` until the gauge of `K` about `p` is at most `1`. For a closed convex `K` containing a ball
about `p` it lands in `K` (`radialRetraction_mem`), fixes `K` (`radialRetraction_of_mem`), and is
Lipschitz on bounded sets (`norm_radialRetraction_sub_le`). -/
def radialRetraction (K : Set E) (p y : E) : E :=
  p + (max (gauge ((p + ·) ⁻¹' K) (y - p)) 1)⁻¹ • (y - p)

variable {r : ℝ≥0}

lemma one_le_max_gauge (K : Set E) (p y : E) : 1 ≤ max (gauge ((p + ·) ⁻¹' K) (y - p)) 1 :=
  le_max_right _ _

omit [NormedSpace ℝ E] in
lemma ball_subset_preimage_add (hball : ball p r ⊆ K) : ball (0 : E) r ⊆ (p + ·) ⁻¹' K :=
  fun z hz ↦ hball (by simpa [dist_eq_norm] using hz)

omit [NormedSpace ℝ E] in
lemma preimage_add_mem_nhds_zero (hr : 0 < r) (hball : ball p r ⊆ K) :
    (p + ·) ⁻¹' K ∈ 𝓝 (0 : E) :=
  mem_of_superset (ball_mem_nhds 0 (by exact_mod_cast hr)) (ball_subset_preimage_add hball)

/-- A point of `K` has gauge at most `1` about `p`. -/
lemma gauge_sub_le_one_of_mem {y : E} (hy : y ∈ K) : gauge ((p + ·) ⁻¹' K) (y - p) ≤ 1 :=
  gauge_le_one_of_mem (by simpa using hy)

/-- A point of gauge at most `1` about `p` is in `K`, for a closed convex `K` containing a ball
about `p`. -/
lemma mem_of_gauge_sub_le_one (hKc : Convex ℝ K) (hKcl : IsClosed K) (hr : 0 < r)
    (hball : ball p r ⊆ K) {y : E} (hy : gauge ((p + ·) ⁻¹' K) (y - p) ≤ 1) : y ∈ K := by
  have hS : (p + ·) ⁻¹' K ∈ 𝓝 (0 : E) := preimage_add_mem_nhds_zero hr hball
  have h := (gauge_le_one_iff_mem_closure (hKc.translate_preimage_right p) hS).1 hy
  have hcl : IsClosed ((p + ·) ⁻¹' K) :=
    hKcl.preimage (continuous_const.add continuous_id : Continuous fun x : E ↦ p + x)
  rw [hcl.closure_eq] at h
  simpa using h

lemma radialRetraction_mem (hKc : Convex ℝ K) (hKcl : IsClosed K) (hr : 0 < r)
    (hball : ball p r ⊆ K) (y : E) : radialRetraction K p y ∈ K := by
  refine mem_of_gauge_sub_le_one hKc hKcl hr hball ?_
  have hm := one_le_max_gauge K p y
  have hpos : 0 < (max (gauge ((p + ·) ⁻¹' K) (y - p)) 1)⁻¹ := inv_pos.2 (by linarith)
  rw [radialRetraction, add_sub_cancel_left, gauge_smul_of_nonneg hpos.le, smul_eq_mul,
    inv_mul_le_iff₀ (by linarith), mul_one]
  exact le_max_left _ _

lemma radialRetraction_of_mem {y : E} (hy : y ∈ K) : radialRetraction K p y = y := by
  rw [radialRetraction, max_eq_right (gauge_sub_le_one_of_mem hy), inv_one, one_smul,
    add_sub_cancel]

/-- The radial retraction is Lipschitz on bounded sets: with `ball p r ⊆ K`,
`‖R y - R y'‖ ≤ (1 + ‖y' - p‖ / r) ‖y - y'‖`. -/
lemma norm_radialRetraction_sub_le (hKc : Convex ℝ K) (hr : 0 < r) (hball : ball p r ⊆ K)
    (y y' : E) :
    ‖radialRetraction K p y - radialRetraction K p y'‖ ≤ (1 + ‖y' - p‖ / r) * ‖y - y'‖ := by
  set S : Set E := (p + ·) ⁻¹' K with hS
  obtain ⟨m, hmdef⟩ : ∃ m, m = max (gauge S (y - p)) 1 := ⟨_, rfl⟩
  obtain ⟨m', hm'def⟩ : ∃ m', m' = max (gauge S (y' - p)) 1 := ⟨_, rfl⟩
  have hR : radialRetraction K p y = p + m⁻¹ • (y - p) := by rw [hmdef]; rfl
  have hR' : radialRetraction K p y' = p + m'⁻¹ • (y' - p) := by rw [hm'def]; rfl
  have hm1 : 1 ≤ m := hmdef ▸ le_max_right _ _
  have hm1' : 1 ≤ m' := hm'def ▸ le_max_right _ _
  have hm0 : 0 < m := by linarith
  have hm0' : 0 < m' := by linarith
  have hlip : LipschitzWith r⁻¹ (gauge S) :=
    (hKc.translate_preimage_right p).lipschitzWith_gauge hr (ball_subset_preimage_add hball)
  have hmm' : |m - m'| ≤ ‖y - y'‖ / r := by
    rw [hmdef, hm'def]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have h := hlip.dist_le_mul (y - p) (y' - p)
    rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] at h
    rwa [div_eq_inv_mul, ← NNReal.coe_inv]
  have hinv : |m⁻¹ - m'⁻¹| ≤ ‖y - y'‖ / r := by
    rw [inv_sub_inv hm0.ne' hm0'.ne', abs_div, abs_of_pos (mul_pos hm0 hm0'), abs_sub_comm]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hm1 hm1')).trans hmm'
  have hsplit : radialRetraction K p y - radialRetraction K p y' =
      m⁻¹ • (y - y') + (m⁻¹ - m'⁻¹) • (y' - p) := by
    rw [hR, hR']
    simp only [sub_smul, smul_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hm0]
  have h1 : m⁻¹ * ‖y - y'‖ ≤ ‖y - y'‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hm1)
  have h2 : |m⁻¹ - m'⁻¹| * ‖y' - p‖ ≤ ‖y - y'‖ / r * ‖y' - p‖ :=
    mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  have h3 : ‖y - y'‖ / r * ‖y' - p‖ = ‖y' - p‖ / r * ‖y - y'‖ := by ring
  have h4 : (1 + ‖y' - p‖ / r) * ‖y - y'‖ = ‖y - y'‖ + ‖y' - p‖ / r * ‖y - y'‖ := by ring
  linarith

end Retraction

/-!
## B. The gauge along a tangent direction
-/

section Gauge

variable {K : Set E} {p : E} {r : ℝ≥0}

/-- Moving from a point of `K` in a direction of its positive tangent cone raises the gauge of `K`
about an interior point by `o(h)`: for every `η > 0`, by at most `η h` for small `h ≥ 0`. -/
lemma gauge_add_smul_le_of_mem_posTangentConeAt (hKc : Convex ℝ K) (hr : 0 < r)
    (hball : ball p r ⊆ K) {z w : E} (hz : z ∈ K) (hw : w ∈ posTangentConeAt K z) {η : ℝ}
    (hη : 0 < η) : ∃ h₀ > (0 : ℝ), ∀ h ∈ Icc 0 h₀,
      gauge ((p + ·) ⁻¹' K) (z - p + h • w) ≤ 1 + η * h := by
  set S : Set E := (p + ·) ⁻¹' K with hS
  have hSc : Convex ℝ S := hKc.translate_preimage_right p
  have hSa : Absorbent ℝ S := absorbent_nhds_zero (preimage_add_mem_nhds_zero hr hball)
  have hgS (u : E) : gauge S u ≤ ‖u‖ / r := by
    rw [le_div_iff₀ (by exact_mod_cast hr), mul_comm]
    exact mul_gauge_le_norm (ball_subset_preimage_add hball)
  -- the estimate from a direction `u` with `z + h • u ∈ K` for `h ∈ [0, h₀]` and `‖w - u‖ < η r`
  have key {u : E} {h₀ : ℝ} (hu : ∀ h ∈ Icc 0 h₀, z + h • u ∈ K) (hwu : ‖w - u‖ < η * r)
      (h : ℝ) (hh : h ∈ Icc 0 h₀) : gauge S (z - p + h • w) ≤ 1 + η * h := by
    have hsplit : z - p + h • w = (z + h • u - p) + h • (w - u) := by
      rw [smul_sub]
      abel
    rw [hsplit]
    refine (gauge_add_le hSc hSa _ _).trans ?_
    have h1 : gauge S (z + h • u - p) ≤ 1 := gauge_sub_le_one_of_mem (hu h hh)
    have h2 : gauge S (h • (w - u)) ≤ η * h := by
      rw [gauge_smul_of_nonneg hh.1, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left (hgS _) hh.1).trans ?_
      rw [mul_comm η h]
      refine mul_le_mul_of_nonneg_left ?_ hh.1
      rw [div_le_iff₀ (by exact_mod_cast hr)]
      exact hwu.le
    linarith
  rcases exists_fun_of_mem_tangentConeAt hw with ⟨ι, l, hl, c, d, hd₀, hds, hcd⟩
  have hηr : 0 < η * r := mul_pos hη (by exact_mod_cast hr)
  obtain ⟨n, hn1, hn2⟩ := (hds.and ((Metric.tendsto_nhds.1 hcd) _ hηr)).exists
  rw [dist_eq_norm, norm_sub_rev] at hn2
  rcases eq_or_ne (c n) 0 with hc | hc
  · rw [hc, zero_smul, sub_zero] at hn2
    refine ⟨1, one_pos, key (u := 0) (fun h _ ↦ by simpa using hz) (by simpa using hn2)⟩
  · have hcpos : (0 : ℝ) < c n := by exact_mod_cast pos_iff_ne_zero.2 hc
    refine ⟨(c n : ℝ)⁻¹, inv_pos.2 hcpos, key (u := c n • d n) (fun h hh ↦ ?_) hn2⟩
    have ht : h * c n ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hh.1 hcpos.le,
        (mul_le_mul_of_nonneg_right hh.2 hcpos.le).trans_eq (inv_mul_cancel₀ hcpos.ne')⟩
    rw [NNReal.smul_def, smul_smul]
    exact hKc.add_smul_mem hz hn1 ht

end Gauge

/-!
## C. Forward invariance
-/

section Invariance

variable {K : Set E} {p : E} {r : ℝ≥0}

/-- **Forward invariance of a convex body.** A solution on `[0, T]`, starting in `K`, of an
equation `α̇ = G α` whose right side at each point `α t` lies in the positive tangent cone of `K`
at the radial retraction of `α t` stays in `K`. The gauge `φ` of `K` along the solution has upper
right Dini derivative at most `0` wherever `φ ≥ 1`, so `φ ≤ 1 + κ t` for every `κ > 0`. -/
lemma mem_of_forall_hasDerivWithinAt_of_mem_posTangentConeAt (hKc : Convex ℝ K)
    (hKcl : IsClosed K) (hr : 0 < r) (hball : ball p r ⊆ K) {G : E → E} {α : ℝ → E} {T : ℝ}
    (hα : ∀ t ∈ Icc 0 T, HasDerivWithinAt α (G (α t)) (Icc 0 T) t)
    (hG : ∀ t ∈ Icc 0 T, G (α t) ∈ posTangentConeAt K (radialRetraction K p (α t)))
    (h0 : α 0 ∈ K) : ∀ t ∈ Icc 0 T, α t ∈ K := by
  set S : Set E := (p + ·) ⁻¹' K with hS
  have hSc : Convex ℝ S := hKc.translate_preimage_right p
  have hSa : Absorbent ℝ S := absorbent_nhds_zero (preimage_add_mem_nhds_zero hr hball)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hgS (u : E) : gauge S u ≤ ‖u‖ / r := by
    rw [le_div_iff₀ hr', mul_comm]
    exact mul_gauge_le_norm (ball_subset_preimage_add hball)
  have hlip : LipschitzWith r⁻¹ (gauge S) :=
    hSc.lipschitzWith_gauge hr (ball_subset_preimage_add hball)
  set φ : ℝ → ℝ := fun t ↦ gauge S (α t - p) with hφ
  have hαc : ContinuousOn α (Icc 0 T) := fun t ht ↦ (hα t ht).continuousWithinAt
  have hφc : ContinuousOn φ (Icc 0 T) :=
    hlip.continuous.comp_continuousOn (hαc.sub continuousOn_const)
  -- the right slopes of `α` at `t < T` tend to `G (α t)`
  have hslope {t : ℝ} (ht : t ∈ Ico 0 T) :
      Tendsto (slope α t) (𝓝[>] t) (𝓝 (G (α t))) := by
    have hd := (hα t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ht : Icc 0 T ∈ 𝓝[>] t)
    exact (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1 hd
  -- for every `κ > 0`, `φ t ≤ 1 + κ t`
  have hκ : ∀ κ > (0 : ℝ), ∀ t ∈ Icc 0 T, φ t ≤ 1 + κ * t := by
    intro κ hκ
    refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f' := fun t ↦
      if 1 ≤ φ t then 0 else ‖G (α t)‖ / r + 1) (B := fun t ↦ 1 + κ * t) (B' := fun _ ↦ κ)
      hφc (fun t ht ρ hρ ↦ ?_) ?_
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (fun t _ ↦ (((hasDerivAt_id' t).const_mul κ).const_add 1).hasDerivWithinAt.congr_deriv
        (mul_one κ)) (fun t ht hφt ↦ ?_)
    · refine Eventually.frequently ?_
      by_cases h1 : 1 ≤ φ t
      · simp only [h1, ↓reduceIte] at hρ
        obtain ⟨m, hmdef⟩ : ∃ m, m = max (gauge S (α t - p)) 1 := ⟨_, rfl⟩
        have hmφ : m = φ t := hmdef.trans (max_eq_left h1)
        have hm0 : 0 < m := by linarith
        have hzm : m • (radialRetraction K p (α t) - p) = α t - p := by
          rw [radialRetraction, add_sub_cancel_left, ← hmdef, smul_smul,
            mul_inv_cancel₀ hm0.ne', one_smul]
        have hρ4 : 0 < ρ / 4 := by linarith
        obtain ⟨h₀, hh₀, hgauge⟩ := gauge_add_smul_le_of_mem_posTangentConeAt hKc hr hball
          (radialRetraction_mem hKc hKcl hr hball (α t)) (hG t (Ico_subset_Icc_self ht)) hρ4
        -- the remainder `α s - α t - (s - t) • G (α t)` is `o(s - t)`
        have hrem : Tendsto (fun s ↦ ‖slope α t s - G (α t)‖) (𝓝[>] t) (𝓝 0) := by
          simpa using ((hslope ht).sub_const (G (α t))).norm
        have hev1 : ∀ᶠ s in 𝓝[>] t, ‖slope α t s - G (α t)‖ < r * (ρ / 4) :=
          (tendsto_order.1 hrem).2 _ (mul_pos hr' hρ4)
        have hev2 : ∀ᶠ s in 𝓝[>] t, s - t ≤ m * h₀ :=
          eventually_of_mem (Ioc_mem_nhdsGT (by nlinarith : t < t + m * h₀)) fun s hs ↦ by
            linarith [hs.2]
        filter_upwards [hev1, hev2, self_mem_nhdsWithin] with s hs1 hs2 hs3
        have hst : 0 < s - t := sub_pos.2 hs3
        have h2 : m • (((s - t) / m) • G (α t)) = (s - t) • G (α t) := by
          rw [smul_smul, mul_div_cancel₀ _ hm0.ne']
        have hdecomp : α s - p = m • (radialRetraction K p (α t) - p + ((s - t) / m) • G (α t)) +
            (s - t) • (slope α t s - G (α t)) := by
          rw [smul_add, h2, hzm, smul_sub, sub_smul_slope, vsub_eq_sub]
          abel
        have hφs : φ s ≤ m * (1 + ρ / 4 * ((s - t) / m)) + (s - t) * (ρ / 4) := by
          have hφs' : φ s = gauge S (α s - p) := rfl
          rw [hφs', hdecomp]
          refine (gauge_add_le hSc hSa _ _).trans (add_le_add ?_ ?_)
          · rw [gauge_smul_of_nonneg hm0.le, smul_eq_mul]
            refine mul_le_mul_of_nonneg_left (hgauge _ ⟨div_nonneg hst.le hm0.le, ?_⟩) hm0.le
            rw [div_le_iff₀ hm0]
            linarith
          · rw [gauge_smul_of_nonneg hst.le, smul_eq_mul]
            refine mul_le_mul_of_nonneg_left ((hgS _).trans ?_) hst.le
            rw [div_le_iff₀ hr']
            linarith
        have hmid : m * (1 + ρ / 4 * ((s - t) / m)) = m + ρ / 4 * (s - t) := by
          field_simp
        rw [hmid, hmφ] at hφs
        have hpos : 0 < ρ * (s - t) := mul_pos (by linarith) hst
        rw [slope_def_field, div_lt_iff₀ hst]
        linarith
      · simp only [h1, ↓reduceIte] at hρ
        have hρ' : ‖G (α t)‖ < (ρ - 1) * r := by
          rw [← div_lt_iff₀ hr']
          linarith
        have hev : ∀ᶠ s in 𝓝[>] t, ‖slope α t s‖ < ‖G (α t)‖ + r :=
          (tendsto_order.1 (hslope ht).norm).2 _ (by linarith)
        filter_upwards [hev, self_mem_nhdsWithin] with s hs hst
        have hst' : 0 < s - t := sub_pos.2 hst
        have hd : φ s - φ t ≤ ‖α s - α t‖ / r := by
          have h := hlip.dist_le_mul (α s - p) (α t - p)
          rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] at h
          rw [div_eq_inv_mul, ← NNReal.coe_inv]
          exact (le_abs_self _).trans h
        have hnorm : ‖α s - α t‖ = (s - t) * ‖slope α t s‖ := by
          rw [← vsub_eq_sub, ← sub_smul_slope α t s, norm_smul, Real.norm_eq_abs,
            abs_of_pos hst']
        have h3 : ‖α s - α t‖ / r < (s - t) * ρ := by
          rw [hnorm, div_lt_iff₀ hr']
          calc (s - t) * ‖slope α t s‖ < (s - t) * (‖G (α t)‖ + r) :=
                mul_lt_mul_of_pos_left hs hst'
            _ ≤ (s - t) * (ρ * r) := mul_le_mul_of_nonneg_left (by linarith) hst'.le
            _ = (s - t) * ρ * r := by ring
        rw [slope_def_field, div_lt_iff₀ hst']
        linarith
    · exact (gauge_sub_le_one_of_mem (p := p) h0).trans_eq (by simp)
    · have hφ1 : 1 ≤ φ t := by
        rw [hφt]
        have := mul_nonneg hκ.le ht.1
        linarith
      simp only [hφ1, ↓reduceIte]
      exact hκ
  intro t ht
  have hle : φ t ≤ 1 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]
      exact (gauge_sub_le_one_of_mem (p := p) h0).trans (le_add_of_nonneg_right hε.le)
    · have := hκ (ε / t) (div_pos hε h) t ht
      rwa [div_mul_cancel₀ _ h.ne'] at this
  exact mem_of_gauge_sub_le_one hKc hKcl hr hball hle

end Invariance

/-!
## D. Local solutions in the convex body
-/

section Existence

variable [CompleteSpace E] {K : Set E}

/-- **Flow invariance of a convex body** (Nagumo's theorem for convex bodies, both time
directions). Let `K` be a closed convex set with nonempty interior in a real Banach space, and `f`
Lipschitz on `K ∩ W` for a neighbourhood `W` of `z₀ ∈ K` within `K`, with `f z` and `-f z` in the
positive tangent cone of `K` at every `z ∈ K ∩ W`. Then there are `ε, δ > 0` and a map `α`,
continuous on `closedBall z₀ δ × [-ε, ε]`, such that from every `z ∈ K ∩ closedBall z₀ δ` the
curve `α (z, ·)` solves `ż = f z` on `(-ε, ε)` with values in `K ∩ W`. -/
lemma exists_continuousOn_forall_mem_hasDerivAt_of_mem_posTangentConeAt (hKc : Convex ℝ K)
    (hKcl : IsClosed K) (hKi : (interior K).Nonempty) {f : E → E} {z₀ : E} (hz₀ : z₀ ∈ K)
    {W : Set E} (hW : W ∈ 𝓝[K] z₀) {L : ℝ≥0} (hf : LipschitzOnWith L f (K ∩ W))
    (htan : ∀ z ∈ K ∩ W, f z ∈ posTangentConeAt K z ∧ -f z ∈ posTangentConeAt K z) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ α : E × ℝ → E,
      ContinuousOn α (closedBall z₀ δ ×ˢ Icc (-ε) ε) ∧
      ∀ z ∈ K ∩ closedBall z₀ δ, α (z, 0) = z ∧ ∀ t ∈ Ioo (-ε) ε,
        α (z, t) ∈ K ∩ W ∧ HasDerivAt (fun s ↦ α (z, s)) (f (α (z, t))) t := by
  -- an interior point `p` of `K` with a ball `ball p r ⊆ K`
  obtain ⟨p, hp⟩ := hKi
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  set r : ℝ≥0 := ⟨r₀, hr₀.le⟩ with hrdef
  have hr : 0 < r := by
    rw [← NNReal.coe_pos]
    exact hr₀
  have hball : ball p r ⊆ K := hball₀.trans interior_subset
  -- a radius `ρ` with `K ∩ closedBall z₀ ρ ⊆ W`
  obtain ⟨ρ₀, hρ₀, hρW⟩ := Metric.mem_nhdsWithin_iff.1 hW
  set ρ : ℝ := ρ₀ / 2 with hρdef
  have hρ : 0 < ρ := half_pos hρ₀
  have hKρ {y : E} (hyK : y ∈ K) (hy : y ∈ closedBall z₀ ρ) : y ∈ W :=
    hρW ⟨closedBall_subset_ball (half_lt_self hρ₀) hy, hyK⟩
  have hz₀W : z₀ ∈ K ∩ W := ⟨hz₀, hKρ hz₀ (mem_closedBall_self hρ.le)⟩
  -- the retraction is `Λ`-Lipschitz on `closedBall z₀ a`
  set Λ : ℝ := 1 + (‖z₀ - p‖ + 1) / r with hΛdef
  have hΛ : 1 ≤ Λ := le_add_of_nonneg_right (by positivity)
  set a : ℝ := min 1 (ρ / Λ) with hadef
  have ha : 0 < a := lt_min one_pos (div_pos hρ (by linarith))
  have ha1 : a ≤ 1 := min_le_left _ _
  have haρ : Λ * a ≤ ρ := by
    have h := min_le_right 1 (ρ / Λ)
    rw [← hadef, le_div_iff₀ (by linarith)] at h
    linarith
  have haρ' : a ≤ ρ := le_trans (le_mul_of_one_le_left ha.le hΛ) haρ
  set R : E → E := radialRetraction K p with hRdef
  have hRlip {y y' : E} (hy : y ∈ closedBall z₀ a) (hy' : y' ∈ closedBall z₀ a) :
      ‖R y - R y'‖ ≤ Λ * ‖y - y'‖ := by
    refine (norm_radialRetraction_sub_le hKc hr hball y y').trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1 : ‖y' - p‖ ≤ ‖z₀ - p‖ + 1 := by
      calc ‖y' - p‖ = ‖(y' - z₀) + (z₀ - p)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y' - z₀‖ + ‖z₀ - p‖ := norm_add_le _ _
        _ ≤ 1 + ‖z₀ - p‖ := by
          gcongr
          exact (mem_closedBall_iff_norm.1 hy').trans ha1
        _ = ‖z₀ - p‖ + 1 := add_comm _ _
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [hΛdef]
    gcongr
  have hRz₀ : R z₀ = z₀ := radialRetraction_of_mem hz₀
  have hRball {y : E} (hy : y ∈ closedBall z₀ a) : R y ∈ K ∩ W ∧ R y ∈ closedBall z₀ ρ := by
    have hRK : R y ∈ K := radialRetraction_mem hKc hKcl hr hball y
    have hd : ‖R y - z₀‖ ≤ ρ := by
      have h := hRlip hy (mem_closedBall_self ha.le)
      rw [hRz₀] at h
      calc ‖R y - z₀‖ ≤ Λ * ‖y - z₀‖ := h
        _ ≤ Λ * a := by
          gcongr
          exact mem_closedBall_iff_norm.1 hy
        _ ≤ ρ := haρ
    have hc : R y ∈ closedBall z₀ ρ := mem_closedBall_iff_norm.2 hd
    exact ⟨⟨hRK, hKρ hRK hc⟩, hc⟩
  -- the radial projection onto `closedBall z₀ a`
  obtain ⟨P, hP⟩ : ∃ P : E → E, ∀ y, P y = z₀ + (max (‖y - z₀‖ / a) 1)⁻¹ • (y - z₀) :=
    ⟨_, fun _ ↦ rfl⟩
  have hPball (y : E) : P y ∈ closedBall z₀ a := by
    have hm : 0 < max (‖y - z₀‖ / a) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    rw [mem_closedBall_iff_norm, hP, add_sub_cancel_left, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos hm, inv_mul_le_iff₀ hm]
    exact (div_le_iff₀ ha).1 (le_max_left _ _)
  have hPid {y : E} (hy : y ∈ closedBall z₀ a) : P y = y := by
    have h : ‖y - z₀‖ / a ≤ 1 := by
      rw [div_le_one ha]
      exact mem_closedBall_iff_norm.1 hy
    rw [hP, max_eq_right h, inv_one, one_smul, add_sub_cancel]
  -- the extended field: bounded everywhere, Lipschitz on `closedBall z₀ a`
  obtain ⟨F, hF⟩ : ∃ F : E → E, ∀ y, F y = f (R (P y)) := ⟨_, fun _ ↦ rfl⟩
  set ρ' : ℝ≥0 := ⟨ρ, hρ.le⟩ with hρ'def
  have hρ' : (ρ' : ℝ) = ρ := rfl
  set B : ℝ≥0 := ‖f z₀‖₊ + L * ρ' with hBdef
  have hFb (y : E) : ‖F y‖ ≤ B := by
    have hmem := hRball (hPball y)
    have h := hf.dist_le_mul _ hmem.1 _ hz₀W
    rw [dist_eq_norm, dist_eq_norm] at h
    have hd : ‖R (P y) - z₀‖ ≤ ρ := mem_closedBall_iff_norm.1 hmem.2
    calc ‖F y‖ = ‖f z₀ + (f (R (P y)) - f z₀)‖ := by rw [hF, add_sub_cancel]
      _ ≤ ‖f z₀‖ + ‖f (R (P y)) - f z₀‖ := norm_add_le _ _
      _ ≤ ‖f z₀‖ + L * ρ := by
        gcongr
        exact h.trans (mul_le_mul_of_nonneg_left hd L.2)
      _ = B := by rw [hBdef, NNReal.coe_add, NNReal.coe_mul, coe_nnNorm, hρ']
  have hFeq {y : E} (hy : y ∈ closedBall z₀ a) : F y = f (R y) := by
    rw [hF, hPid hy]
  set Λ' : ℝ≥0 := ⟨Λ, by linarith⟩ with hΛ'def
  have hΛ' : (Λ' : ℝ) = Λ := rfl
  have hFlip : LipschitzOnWith (L * Λ') F (closedBall z₀ a) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' ↦ ?_
    rw [hFeq hy, hFeq hy', dist_eq_norm, dist_eq_norm]
    have h := hf.dist_le_mul _ (hRball hy).1 _ (hRball hy').1
    rw [dist_eq_norm, dist_eq_norm] at h
    calc ‖f (R y) - f (R y')‖ ≤ L * ‖R y - R y'‖ := h
      _ ≤ L * (Λ * ‖y - y'‖) := mul_le_mul_of_nonneg_left (hRlip hy hy') L.2
      _ = ((L * Λ' : ℝ≥0) : ℝ) * ‖y - y'‖ := by
        rw [NNReal.coe_mul, hΛ']
        ring
  -- Picard-Lindelöf on `[-T, T]` from `closedBall z₀ (a / 2)`
  set T : ℝ := a / (2 * (B + 1)) with hTdef
  have hB0 : (0 : ℝ) ≤ B := B.2
  have hT : 0 < T := div_pos ha (by positivity)
  have hBT : (B : ℝ) * T ≤ a / 2 := by
    rw [hTdef, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  set a' : ℝ≥0 := ⟨a, ha.le⟩ with ha'def
  have ha' : (a' : ℝ) = a := rfl
  set a₂ : ℝ≥0 := ⟨a / 2, by linarith⟩ with ha₂def
  have ha₂ : (a₂ : ℝ) = a / 2 := rfl
  have hPL : IsPicardLindelof (fun _ ↦ F) (tmin := -T) (tmax := T)
      ⟨0, by constructor <;> linarith⟩ z₀ a' a₂ B (L * Λ') :=
    { lipschitzOnWith := fun _ _ ↦ hFlip
      continuousOn := fun _ _ ↦ continuousOn_const
      norm_le := fun _ _ y _ ↦ hFb y
      mul_max_le := by
        simp only [sub_zero, zero_sub, neg_neg, max_self]
        rw [ha', ha₂]
        linarith }
  obtain ⟨α, hα, hαc⟩ := hPL.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨T, hT, a / 2, half_pos ha, α, hαc, fun z ⟨hzK, hzb⟩ ↦ ?_⟩
  obtain ⟨hα0, hαd⟩ := hα z hzb
  have hα0' : α (z, 0) = z := hα0
  -- the solution stays in `closedBall z₀ a`
  have hbound {t : ℝ} (ht : t ∈ Icc (-T) T) : ‖α (z, t) - z‖ ≤ B * |t| := by
    have hd (u v : ℝ) (huv : Icc u v ⊆ Icc (-T) T) : ∀ s ∈ Icc u v,
        HasDerivWithinAt (fun s ↦ α (z, s)) (F (α (z, s))) (Icc u v) s := fun s hs ↦
      (hαd s (huv hs)).mono huv
    rcases le_total 0 t with h0 | h0
    · have h := norm_image_sub_le_of_norm_deriv_le_segment' (hd 0 t
        (Icc_subset_Icc (by linarith [ht.1]) ht.2)) (fun s _ ↦ hFb _) t ⟨h0, le_rfl⟩
      beta_reduce at h
      rw [hα0', sub_zero] at h
      rwa [abs_of_nonneg h0]
    · have h := norm_image_sub_le_of_norm_deriv_le_segment' (hd t 0
        (Icc_subset_Icc ht.1 (by linarith [ht.2]))) (fun s _ ↦ hFb _) 0 ⟨h0, le_rfl⟩
      beta_reduce at h
      rw [hα0', norm_sub_rev, zero_sub] at h
      rwa [abs_of_nonpos h0]
  have hin {t : ℝ} (ht : t ∈ Icc (-T) T) : α (z, t) ∈ closedBall z₀ a := by
    rw [mem_closedBall_iff_norm]
    have h1 : ‖α (z, t) - z‖ ≤ B * T :=
      (hbound ht).trans (mul_le_mul_of_nonneg_left (abs_le.2 ht) hB0)
    have h2 : ‖z - z₀‖ ≤ a / 2 := mem_closedBall_iff_norm.1 hzb
    calc ‖α (z, t) - z₀‖ = ‖(α (z, t) - z) + (z - z₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖α (z, t) - z‖ + ‖z - z₀‖ := norm_add_le _ _
      _ ≤ a := by linarith
  -- forward and backward invariance of `K`
  have hfwd : ∀ t ∈ Icc 0 T, α (z, t) ∈ K :=
    mem_of_forall_hasDerivWithinAt_of_mem_posTangentConeAt hKc hKcl hr hball
      (G := F) (α := fun s ↦ α (z, s))
      (fun t ht ↦ (hαd t ⟨by linarith [ht.1], ht.2⟩).mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun t ht ↦ by
        rw [hFeq (hin ⟨by linarith [ht.1], ht.2⟩)]
        exact (htan _ (hRball (hin ⟨by linarith [ht.1], ht.2⟩)).1).1)
      (by rw [hα0']; exact hzK)
  have hbwd : ∀ t ∈ Icc 0 T, α (z, -t) ∈ K :=
    mem_of_forall_hasDerivWithinAt_of_mem_posTangentConeAt hKc hKcl hr hball
      (G := fun y ↦ -F y) (α := fun s ↦ α (z, -s))
      (fun t ht ↦ by
        have hmem : -t ∈ Icc (-T) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have h := (hαd (-t) hmem).scomp t (hasDerivAt_neg t).hasDerivWithinAt
          (fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩ : MapsTo Neg.neg (Icc 0 T)
            (Icc (-T) T))
        simpa [Function.comp_def] using h)
      (fun t ht ↦ by
        have hmem : -t ∈ Icc (-T) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [hFeq (hin hmem)]
        exact (htan _ (hRball (hin hmem)).1).2)
      (by rw [neg_zero, hα0']; exact hzK)
  have hK' {t : ℝ} (ht : t ∈ Icc (-T) T) : α (z, t) ∈ K := by
    rcases le_total 0 t with h0 | h0
    · exact hfwd t ⟨h0, ht.2⟩
    · have h := hbwd (-t) ⟨by linarith, by linarith [ht.1]⟩
      rwa [neg_neg] at h
  refine ⟨hα0, fun t ht ↦ ⟨⟨hK' (Ioo_subset_Icc_self ht), hKρ (hK' (Ioo_subset_Icc_self ht))
    (closedBall_subset_closedBall haρ' (hin (Ioo_subset_Icc_self ht)))⟩, ?_⟩⟩
  have hd : HasDerivAt (fun s ↦ α (z, s)) (F (α (z, t))) t :=
    (hαd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rwa [hFeq (hin (Ioo_subset_Icc_self ht)), hRdef,
    radialRetraction_of_mem (hK' (Ioo_subset_Icc_self ht))] at hd

end Existence
