/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ImplicitContDiff
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.PicardFunctional
public import Mathlib.Analysis.ODE.Basic

/-!
# The smooth local flow of a vector field on a Banach space

A `C^n` vector field `f` (`1 ≤ n ≤ ∞`) on an open set `U` of a Banach space has a _local flow_
which is `C^n` jointly in time and initial point: near every `x₀ ∈ U` there are `ε > 0`, an open
`V ∋ x₀` and `F : ℝ × E → E`, `C^n` on `(-ε, ε) × V` with values in `U`, such that `F (0, x) = x`
and `t ↦ F (t, x)` is an integral curve of `f` on `(-ε, ε)` for every `x ∈ V`
(`ContDiffOn.exists_contDiffOn_isIntegralCurveOn`).

## i. Overview

Only these two properties are proved; the
group law `F (s + t, x) = F (s, F (t, x))` is not.

**Implementation notes**

Robbin's implicit-function solution map `ODE.localFlow` gives `C^n` dependence of the solution
*curve* on the initial point, as a map into `C(Icc a b, E)`; evaluation at a time is `C^n`, but not
jointly in the time. Joint regularity comes from the _time-rescaling suspension_
`G (s, x) = (0, s • f x)` on `ℝ × E`: its solution from `(s, x)` is `u ↦ (s, φ_{s u} x)`, so its
value at the fixed time `T` is `(s, φ_{s T} x)`, and the time `s T` of `f` becomes the initial
coordinate `s` of `G`. The implicit-function solution map of `G` at the constant solution through
`(0, x₀)` is `C^n` near `(0, x₀)` (`ODE.eventually_contDiffAt_localFlow`), and its local uniqueness
identifies the solution from `(r s, x)` with the rescaling `w ↦ (r s, φ_{s r w} x)` of the solution
from `(s, x)` (`|r| ≤ 1`), which is what makes `t ↦ F (t, x)` an integral curve of `f`. At the
constant solution `‖DG‖ = ‖f x₀‖`, so the interval `T = 1 / (‖DG (0, x₀)‖ + 1)` makes the
Neumann condition of `ODE.localFlow` hold.

## ii. Key results

* `ODE.eventually_contDiffAt_localFlow`: the implicit-function solution map is `C^n` near the
  base initial point, for every `n` (including `∞`).
* `ContDiffOn.exists_contDiffOn_isIntegralCurveOn`: **the smooth local flow**.

## iii. Table of contents

- A. The smooth local flow of a vector field on a Banach space

## iv. References

* `Mathlib.Analysis.ODE.Basic`
-/

/-!
## A. The smooth local flow of a vector field on a Banach space
-/

public section

open Function Set Filter Topology ContinuousMap Metric
open scoped ContDiff

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ}
  {f : E → E} {U : Set E} {γ₀ : C(Icc a b, E)} {n : ℕ∞ω}

/-- The local solution map is `C^n` near the base initial point, for every `n` including `∞`:
the Picard functional is `C^n` at every point whose curve stays in `U`, an open condition, so
`ContDiffAt.eventually_contDiffAt_implicitFunction` applies. -/
lemma eventually_contDiffAt_localFlow (t₀ : Icc a b) (hn : n ≠ 0) (hnω : n ≠ ω)
    (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E)
    (hlt : ‖(volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderiv ℝ f) γ₀))‖ < 1) :
    ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ n (localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt) x := by
  have hev : ∀ᶠ q in 𝓝 (x₀, γ₀), ContDiffAt ℝ n (picardFunctional t₀ f) q := by
    have hmem : {q : E × C(Icc a b, E) | range ⇑q.2 ⊆ U} ∈ 𝓝 (x₀, γ₀) :=
      (continuous_snd.isOpen_preimage _ (isOpen_setOfPred_range_subset hU)).mem_nhds hγ₀
    filter_upwards [hmem] with q hq
    exact contDiffAt_picardFunctional t₀ hnω hU hf hq q.1
  exact (contDiffAt_picardFunctional t₀ hnω hU hf hγ₀ x₀).eventually_contDiffAt_implicitFunction
    hn _ hev

end ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : E → E} {U : Set E}

open ODE in
/-- The smooth local flow of a `C^n` vector field (`1 ≤ n ≤ ∞`) on an open subset `U` of a
Banach space: near `x₀ ∈ U` there are `ε > 0`, an open `V ∋ x₀` and `F : ℝ × E → E`, jointly `C^n`
on `(-ε, ε) × V` with values in `U`, with `F (0, x) = x` and `t ↦ F (t, x)` an integral curve of
`f` on `(-ε, ε)` for `x ∈ V`. The proof applies Robbin's implicit-function solution map to the
time-rescaling suspension `(s, x) ↦ (0, s • f x)`, whose initial coordinate `s` is the time. -/
lemma ContDiffOn.exists_contDiffOn_isIntegralCurveOn {n : ℕ∞} (hn : 1 ≤ n) (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ε > (0 : ℝ), ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧ ∃ F : ℝ × E → E,
      ContDiffOn ℝ n F (Ioo (-ε) ε ×ˢ V) ∧ MapsTo F (Ioo (-ε) ε ×ˢ V) U ∧
      (∀ x ∈ V, F (0, x) = x) ∧
      ∀ x ∈ V, IsIntegralCurveOn (fun t ↦ F (t, x)) (fun _ ↦ f) (Ioo (-ε) ε) := by
  have hn0 : ((n : ℕ∞ω)) ≠ 0 := by
    have h : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
    exact (lt_of_lt_of_le zero_lt_one h).ne'
  have hnω : ((n : ℕ∞ω)) ≠ ω := WithTop.coe_ne_top
  -- the time-rescaling suspension `G (s, x) = (0, s • f x)` on `ℝ × E`
  set G : ℝ × E → ℝ × E := fun p ↦ ((0 : ℝ), p.1 • f p.2) with hG
  set W : Set (ℝ × E) := univ ×ˢ U with hW
  have hWo : IsOpen W := isOpen_univ.prod hU
  have hGW : ContDiffOn ℝ n G W :=
    contDiffOn_const.prodMk (contDiffOn_fst.smul (hf.comp contDiffOn_snd fun p hp ↦ hp.2))
  have hGc : ContinuousOn G W := hGW.continuousOn
  set p₀ : ℝ × E := (0, x₀) with hp₀
  -- the interval `Icc (-T) T`, with `T ‖DG p₀‖ < 1`
  have hK0 : 0 ≤ ‖fderiv ℝ G p₀‖ := norm_nonneg _
  obtain ⟨T, hT0, hTK⟩ : ∃ T > (0 : ℝ), T * ‖fderiv ℝ G p₀‖ < 1 := by
    refine ⟨1 / (‖fderiv ℝ G p₀‖ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  have hTle : -T ≤ T := by linarith
  set t₀ : Icc (-T) T := ⟨0, by constructor <;> linarith⟩ with ht₀
  set tT : Icc (-T) T := ⟨T, by constructor <;> linarith⟩ with htT
  set γ₀ : C(Icc (-T) T, ℝ × E) := ContinuousMap.const _ p₀ with hγ₀def
  have hγ₀ : range ⇑γ₀ ⊆ W := by
    rintro _ ⟨t, rfl⟩
    exact ⟨mem_univ _, hx₀⟩
  have hDG : ContinuousOn (fderiv ℝ G) W :=
    hGW.continuousOn_fderiv_of_isOpen hWo (by exact_mod_cast hn)
  have hlt : ‖(volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderiv ℝ G) γ₀))‖ < 1 := by
    refine norm_volterraCLM_comp_clmApplyL_lt_one t₀ hK0 (fun t ↦ ?_) ?_
    · rw [nemytskii_apply_of_range_subset hDG hγ₀ t]
      rfl
    · have hmax : max (T - (t₀ : ℝ)) ((t₀ : ℝ) - -T) = T := by simp [ht₀]
      rw [hmax]
      exact hTK
  -- the constant curve at `p₀` solves the suspended equation
  have hzero : picardFunctional t₀ G (p₀, γ₀) = 0 := by
    rw [picardFunctional_eq_zero_iff t₀ hGc hγ₀]
    refine ⟨rfl, fun t ↦ ?_⟩
    have h : G (γ₀ t) = 0 := by simp [hG, hγ₀def, hp₀]
    rw [h]
    exact hasDerivWithinAt_const (t : ℝ) (Icc (-T) T) p₀
  -- Robbin's solution map `ψ` of the suspension, and what is used of it
  have hψ0 := localFlow_apply_self t₀ hn0 hnω hWo hGW hγ₀ p₀ hlt
  have hψc := (contDiffAt_localFlow t₀ hn0 hnω hWo hGW hγ₀ p₀ hlt).continuousAt
  have hψd := eventually_contDiffAt_localFlow t₀ hn0 hnω hWo hGW hγ₀ p₀ hlt
  have hsol := eventually_localFlow_solves t₀ hn0 hnω hWo hGW hγ₀ p₀ hlt hzero
  have huniq0 :=
    eventually_picardFunctional_eq_zero_iff_localFlow t₀ hn0 hnω hWo hGW hγ₀ p₀ hlt hzero
  generalize localFlow t₀ hn0 hnω hWo hGW hγ₀ p₀ hlt = ψ at hψ0 hψc hψd hsol huniq0
  have hψt : Tendsto ψ (𝓝 p₀) (𝓝 γ₀) := by
    have h := hψc.tendsto
    rwa [hψ0] at h
  have htube : ∀ᶠ p in 𝓝 p₀, range ⇑(ψ p) ⊆ W :=
    hψt.eventually_mem ((isOpen_setOfPred_range_subset hWo).mem_nhds hγ₀)
  obtain ⟨ρ, hρ, huniq⟩ := Metric.eventually_nhds_iff.1 huniq0
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff.1
    (hψd.and (hsol.and (htube.and (hψt.eventually (Metric.ball_mem_nhds γ₀ hρ)))))
  obtain ⟨δ₁, hδ₁0, hδ₁δ, hδ₁ρ⟩ : ∃ δ₁ > (0 : ℝ), δ₁ ≤ δ ∧ δ₁ ≤ ρ :=
    ⟨min δ ρ, lt_min hδ hρ, min_le_left _ _, min_le_right _ _⟩
  -- along a solution of the suspension, the first coordinate is constant
  have hfst {p : ℝ × E} (hp : dist p p₀ < δ₁) (t : Icc (-T) T) : (ψ p t).1 = p.1 := by
    obtain ⟨-, ⟨hη0, hηd⟩, -, -⟩ := hgood (lt_of_lt_of_le hp hδ₁δ)
    have hd : ∀ s ∈ Icc (-T) T, HasDerivWithinAt
        (fun s ↦ (ψ p (projIcc (-T) T hTle s)).1) (0 : ℝ) (Icc (-T) T) s := fun s hs ↦
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt s (hηd ⟨s, hs⟩)
    have h := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (fun _ _ ↦ by simp) t₀.2 t.2
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, projIcc_val, projIcc_val] at h
    rw [h, hη0]
  -- the rescaling identity: the solution from `(r s, x)` is the rescaled solution from `(s, x)`
  set F₀ : ℝ × E → E := fun q ↦ (ψ (q.1 / T, q.2) tT).2 with hF₀
  have hscale {σ : ℝ} {y : E} (hp : dist ((σ, y) : ℝ × E) p₀ < δ₁) {u : ℝ}
      (hu : u ∈ Icc (-T) T) : F₀ (σ * u, y) = (ψ (σ, y) ⟨u, hu⟩).2 := by
    obtain ⟨-, ⟨hη0, hηd⟩, hηW, hηρ⟩ := hgood (lt_of_lt_of_le hp hδ₁δ)
    set η := ψ (σ, y) with hηdef
    set r := u / T with hr
    have hr1 : |r| ≤ 1 := by
      rw [hr, abs_div, abs_of_pos hT0, div_le_one hT0]
      exact abs_le.2 hu
    have hrmaps : MapsTo (fun w ↦ r * w) (Icc (-T) T) (Icc (-T) T) := by
      intro w hw
      have h : |r * w| ≤ T := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg w) hr1).trans (abs_le.2 hw)
      exact abs_le.1 h
    set L : ℝ × E →L[ℝ] ℝ × E :=
      (r • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E) with hL
    let c : C(Icc (-T) T, ℝ × E) :=
      ⟨fun w ↦ L (η (projIcc (-T) T hTle (r * w))), L.continuous.comp (η.continuous.comp
        (continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)))⟩
    have hc : ∀ w : Icc (-T) T, c w = L (η ⟨r * w, hrmaps w.2⟩) := fun w ↦ by
      simp only [c, ContinuousMap.coe_mk, projIcc_of_mem hTle (hrmaps w.2)]
    have hcW : range ⇑c ⊆ W := by
      rintro _ ⟨w, rfl⟩
      exact ⟨mem_univ _, (hηW (mem_range_self _)).2⟩
    -- `c` solves the suspended equation from `(r σ, y)`
    have hczero : picardFunctional t₀ G ((r * σ, y), c) = 0 := by
      rw [picardFunctional_eq_zero_iff t₀ hGc hcW]
      refine ⟨?_, fun w ↦ ?_⟩
      · rw [hc]
        have h0 : (⟨r * (t₀ : ℝ), hrmaps t₀.2⟩ : Icc (-T) T) = t₀ := by
          ext
          simp [ht₀]
        rw [h0, hη0]
        simp [hL]
      · have h2 : HasDerivWithinAt (fun s ↦ η (projIcc (-T) T hTle (r * s)))
            ((r * 1) • G (η ⟨r * w, hrmaps w.2⟩)) (Icc (-T) T) w :=
          (hηd ⟨r * w, hrmaps w.2⟩).scomp (w : ℝ) ((hasDerivWithinAt_id _ _).const_mul r)
            hrmaps
        have h3 := L.hasFDerivAt.comp_hasDerivWithinAt (w : ℝ) h2
        refine (h3.congr (fun s hs ↦ ?_) ?_).congr_deriv ?_
        · simp [c, projIcc_of_mem hTle hs]
        · simp [c, projIcc_of_mem hTle w.2]
        · rw [hc]
          ext <;> simp [hL, hG, smul_smul, mul_comm]
    -- `((r σ, y), c)` is close to the base point, so local uniqueness applies
    have hcρ : dist (((r * σ, y), c) : (ℝ × E) × C(Icc (-T) T, ℝ × E)) (p₀, γ₀) < ρ := by
      have h1 : dist ((r * σ, y) : ℝ × E) p₀ < ρ := by
        refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hp hδ₁ρ)
        simp only [Prod.dist_eq, hp₀, Real.dist_eq, sub_zero, abs_mul]
        exact max_le_max_right _ (mul_le_of_le_one_left (abs_nonneg σ) hr1)
      have h2 : dist c γ₀ < ρ := by
        refine lt_of_le_of_lt ((ContinuousMap.dist_le dist_nonneg).2 fun w ↦ ?_) hηρ
        refine le_trans ?_ (dist_apply_le_dist ⟨r * w, hrmaps w.2⟩)
        rw [hc]
        simp only [hγ₀def, ContinuousMap.const_apply, hp₀, Prod.dist_eq, Real.dist_eq, sub_zero,
          hL, ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, abs_mul]
        exact max_le_max_right _ (mul_le_of_le_one_left (abs_nonneg _) hr1)
      rw [Prod.dist_eq]
      exact max_lt h1 h2
    have hψc : ψ (r * σ, y) = c := (huniq hcρ).1 hczero
    have hq : σ * u / T = r * σ := by rw [hr]; ring
    simp only [hF₀]
    rw [hq, hψc, hc]
    have hT1 : (⟨r * (tT : ℝ), hrmaps tT.2⟩ : Icc (-T) T) = ⟨u, hu⟩ := by
      ext
      simp only [htT, hr]
      field_simp
    rw [hT1]
    simp [hL]
  -- the local flow
  obtain ⟨σ, hσ0, hσδ⟩ : ∃ σ > (0 : ℝ), σ < δ₁ := ⟨δ₁ / 2, by positivity, by linarith⟩
  refine ⟨σ * T, by positivity, ball x₀ δ₁, isOpen_ball, mem_ball_self hδ₁0, F₀, ?_, ?_, ?_, ?_⟩
  · -- smoothness: `(t, y) ↦ (t / T, y)` lands in the good ball
    intro q hq
    have hp : dist ((q.1 / T, q.2) : ℝ × E) p₀ < δ₁ := by
      rw [Prod.dist_eq, hp₀, Real.dist_eq, sub_zero]
      refine max_lt ?_ hq.2
      rw [abs_div, abs_of_pos hT0, div_lt_iff₀ hT0]
      have := abs_lt.2 ⟨hq.1.1, hq.1.2⟩
      nlinarith
    have hψq := (hgood (lt_of_lt_of_le hp hδ₁δ)).1
    have hlin : ContDiffAt ℝ n (fun q : ℝ × E ↦ ((q.1 / T, q.2) : ℝ × E)) q :=
      (contDiff_fst.div_const T).prodMk contDiff_snd |>.contDiffAt
    have hev : ContDiffAt ℝ n (fun γ : C(Icc (-T) T, ℝ × E) ↦ (γ tT).2) (ψ (q.1 / T, q.2)) :=
      (contDiff_snd.comp (ContinuousMap.evalCLM ℝ tT :
        C(Icc (-T) T, ℝ × E) →L[ℝ] ℝ × E).contDiff).contDiffAt
    exact (hev.comp q (hψq.comp q hlin)).contDiffWithinAt
  · -- values stay in `U`
    intro q hq
    have hp : dist ((q.1 / T, q.2) : ℝ × E) p₀ < δ₁ := by
      rw [Prod.dist_eq, hp₀, Real.dist_eq, sub_zero]
      refine max_lt ?_ hq.2
      rw [abs_div, abs_of_pos hT0, div_lt_iff₀ hT0]
      have := abs_lt.2 ⟨hq.1.1, hq.1.2⟩
      nlinarith
    exact ((hgood (lt_of_lt_of_le hp hδ₁δ)).2.2.1 (mem_range_self tT)).2
  · -- the identity at time `0`
    intro y hy
    have hp : dist (((0 : ℝ), y) : ℝ × E) p₀ < δ₁ := by
      rw [Prod.dist_eq, hp₀, dist_self]
      exact max_lt hδ₁0 hy
    have h := hscale hp t₀.2
    rw [zero_mul] at h
    rw [h]
    obtain ⟨-, ⟨hη0, -⟩, -, -⟩ := hgood (lt_of_lt_of_le hp hδ₁δ)
    have ht : (⟨(t₀ : ℝ), t₀.2⟩ : Icc (-T) T) = t₀ := rfl
    rw [ht, hη0]
  · -- the orbits are integral curves: near `t`, `F₀ (·, y)` is the solution from `(σ, y)`
    intro y hy t ht
    have hp : dist ((σ, y) : ℝ × E) p₀ < δ₁ := by
      rw [Prod.dist_eq, hp₀, Real.dist_eq, sub_zero, abs_of_pos hσ0]
      exact max_lt hσδ hy
    obtain ⟨-, ⟨-, hηd⟩, -, -⟩ := hgood (lt_of_lt_of_le hp hδ₁δ)
    have hmem {t' : ℝ} (ht' : t' ∈ Ioo (-(σ * T)) (σ * T)) : t' / σ ∈ Ioo (-T) T := by
      constructor
      · rw [lt_div_iff₀ hσ0]
        linarith [ht'.1]
      · rw [div_lt_iff₀ hσ0]
        linarith [ht'.2]
    have heq : (fun t' ↦ F₀ (t', y)) =ᶠ[𝓝 t]
        fun t' ↦ (ψ (σ, y) (projIcc (-T) T hTle (t' / σ))).2 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with t' ht'
      have h := hscale hp (Ioo_subset_Icc_self (hmem ht'))
      rw [mul_div_cancel₀ _ hσ0.ne'] at h
      rw [h, projIcc_of_mem hTle (Ioo_subset_Icc_self (hmem ht'))]
    have hts := hmem ht
    have h1 := ((hηd ⟨t / σ, Ioo_subset_Icc_self hts⟩).hasDerivAt
      (Icc_mem_nhds hts.1 hts.2)).scomp t ((hasDerivAt_id' t).div_const σ)
    have h2 := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t' ↦ F₀ (t', y)) (f (F₀ (t, y))) t := by
      refine (h2.congr_of_eventuallyEq heq).congr_deriv ?_
      rw [heq.eq_of_nhds]
      have hf1 := hfst hp ⟨t / σ, Ioo_subset_Icc_self hts⟩
      simp only [ContinuousLinearMap.coe_snd', Prod.smul_snd, hG, hf1, smul_smul,
        projIcc_of_mem hTle (Ioo_subset_Icc_self hts)]
      rw [one_div, inv_mul_cancel₀ hσ0.ne', one_smul]
    exact h3.hasDerivWithinAt
