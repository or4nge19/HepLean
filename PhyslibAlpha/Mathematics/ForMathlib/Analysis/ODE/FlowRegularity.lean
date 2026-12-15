/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Transform
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.LocalFlow
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.ParameterDependence

/-!
# Joint regularity and uniqueness of local flows

On any common time interval the parameter dependence theorem applies to a rescaled
equation.

## i. Overview

Thus one neighbourhood works for every order of regularity of the field.

## ii. Key results

* `IsPreconnected.eqOn_of_eventuallyEq_nhdsWithin`
* `IsIntegralCurveOn.eqOn_of_contDiffAt`
* `ContDiffOn.flow_of_isIntegralCurveOn`
* `ContDiffOn.exists_localFlow_all_orders`

## iii. Table of contents

- A. Joint regularity and uniqueness of local flows

## iv. References

* `Mathlib.Analysis.Calculus.ContDiff.RCLike`
* `Mathlib.Analysis.Calculus.Deriv.Prod`
* `Mathlib.Analysis.ODE.ExistUnique`
-/

/-!
## A. Joint regularity and uniqueness of local flows
-/

@[expose] public section

open Function Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Identity principle on a preconnected set.** Two maps into a Hausdorff space, continuous on a
preconnected set `s`, agree on `s` once they agree at one point of it, if agreement at a point of
`s` propagates to a neighbourhood of that point within `s`. -/
lemma IsPreconnected.eqOn_of_eventuallyEq_nhdsWithin {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f g : X → Y} {s : Set X} (hs : IsPreconnected s)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hloc : ∀ x ∈ s, f x = g x → f =ᶠ[𝓝[s] x] g) {x₀ : X} (hx₀ : x₀ ∈ s) (h : f x₀ = g x₀) :
    EqOn f g s := by
  refine fun x hx ↦ (hs.induction₂ (fun x y ↦ (f x = g x ↔ f y = g y)) (fun z hz ↦ ?_)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) (fun _ _ _ _ h₁ ↦ h₁.symm) hx₀ hx).mp h
  by_cases hfg : f z = g z
  · exact Eventually.mono (hloc z hz hfg) fun y hy ↦ iff_of_true hfg hy
  · exact Eventually.mono ((Tendsto.prodMk_nhds (hf z hz) (hg z hz)).eventually
      (p := fun q : Y × Y ↦ q.1 ≠ q.2)
      (isClosed_diagonal.isOpen_compl.mem_nhds (hfg : (f z, g z) ∈ (diagonal Y)ᶜ)))
      fun y hy ↦ iff_of_false hfg hy

/-- **Local uniqueness within an interval, for a time-dependent Lipschitz field.** Two integral
curves of `v` on an interval `I ∋ t` that agree at `t` agree near `t` within `I`, also when `t` is
an endpoint of `I`, if near `t` within `I` both lie in `s r` and `v r` is `K`-Lipschitz on `s r`. -/
lemma IsIntegralCurveOn.eventuallyEq_nhdsWithin_of_lipschitzOnWith {v : ℝ → E → E}
    {s : ℝ → Set E} {K : NNReal} {γ γ' : ℝ → E} {I : Set ℝ} {t : ℝ} (hI : I.OrdConnected)
    (ht : t ∈ I) (hγ : IsIntegralCurveOn γ v I) (hγ' : IsIntegralCurveOn γ' v I)
    (hv : ∀ᶠ r in 𝓝[I] t, LipschitzOnWith K (v r) (s r) ∧ γ r ∈ s r ∧ γ' r ∈ s r)
    (h : γ t = γ' t) : γ =ᶠ[𝓝[I] t] γ' := by
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.mp hv
  rw [Real.ball_eq_Ioo] at hδs
  have ht' : t ∈ Ioo (t - δ) (t + δ) ∩ I := ⟨⟨by linarith, by linarith⟩, ht⟩
  filter_upwards [(mem_nhdsWithin.mpr ⟨_, isOpen_Ioo, ht'.1, subset_rfl⟩ :
    Ioo (t - δ) (t + δ) ∩ I ∈ 𝓝[I] t)] with τ hτ
  rcases le_total t τ with htτ | hτt
  · have hJ := (ordConnected_Ioo.inter hI).out ht' hτ
    exact ODE_solution_unique_of_mem_Icc_right (fun r hr ↦ (hδs (hJ (Ico_subset_Icc_self hr))).1)
      (hγ.continuousOn.mono (hJ.trans inter_subset_right))
      (fun r hr ↦ ((hγ r (hJ (Ico_subset_Icc_self hr)).2).mono
        (hJ.trans inter_subset_right)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr))
      (fun r hr ↦ (hδs (hJ (Ico_subset_Icc_self hr))).2.1)
      (hγ'.continuousOn.mono (hJ.trans inter_subset_right))
      (fun r hr ↦ ((hγ' r (hJ (Ico_subset_Icc_self hr)).2).mono
        (hJ.trans inter_subset_right)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr))
      (fun r hr ↦ (hδs (hJ (Ico_subset_Icc_self hr))).2.2) h ⟨htτ, le_rfl⟩
  · have hJ := (ordConnected_Ioo.inter hI).out hτ ht'
    exact ODE_solution_unique_of_mem_Icc_left (fun r hr ↦ (hδs (hJ (Ioc_subset_Icc_self hr))).1)
      (hγ.continuousOn.mono (hJ.trans inter_subset_right))
      (fun r hr ↦ ((hγ r (hJ (Ioc_subset_Icc_self hr)).2).mono
        (hJ.trans inter_subset_right)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hr))
      (fun r hr ↦ (hδs (hJ (Ioc_subset_Icc_self hr))).2.1)
      (hγ'.continuousOn.mono (hJ.trans inter_subset_right))
      (fun r hr ↦ ((hγ' r (hJ (Ioc_subset_Icc_self hr)).2).mono
        (hJ.trans inter_subset_right)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hr))
      (fun r hr ↦ (hδs (hJ (Ioc_subset_Icc_self hr))).2.2) h ⟨le_rfl, hτt⟩

/-- **Local uniqueness within an interval of times.** Two integral curves of `f` on an interval
`I ∋ t` that agree at `t`, with `f` of class `C¹` at their common value, agree near `t` within `I`,
also when `t` is an endpoint of `I`. -/
lemma IsIntegralCurveOn.eventuallyEq_nhdsWithin_of_contDiffAt {f : E → E} {γ γ' : ℝ → E}
    {I : Set ℝ} {t : ℝ} (hI : I.OrdConnected) (ht : t ∈ I)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ f) I) (hγ' : IsIntegralCurveOn γ' (fun _ ↦ f) I)
    (hf : ContDiffAt ℝ 1 f (γ' t)) (h : γ t = γ' t) : γ =ᶠ[𝓝[I] t] γ' := by
  obtain ⟨K, s, hs, hK⟩ := hf.exists_lipschitzOnWith
  exact hγ.eventuallyEq_nhdsWithin_of_lipschitzOnWith (s := fun _ ↦ s) hI ht hγ'
    ((Eventually.of_forall fun _ ↦ hK).and (((hγ.continuousWithinAt ht).tendsto.eventually_mem
      (h ▸ hs)).and ((hγ'.continuousWithinAt ht).tendsto.eventually_mem hs))) h

/-- **Uniqueness of integral curves of a `C¹` field.** On a preconnected set of times, an integral
curve of `f` agrees with an integral curve `γ'` along which `f` is `C¹` as soon as they agree at
one time. No Lipschitz region is assumed, only `γ'` is constrained, and the set of times need not
be open. -/
lemma IsIntegralCurveOn.eqOn_of_contDiffAt {f : E → E} {γ γ' : ℝ → E} {I : Set ℝ} {t₀ : ℝ}
    (hI : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ f) I) (hγ' : IsIntegralCurveOn γ' (fun _ ↦ f) I)
    (hf : ∀ t ∈ I, ContDiffAt ℝ 1 f (γ' t)) (h : γ t₀ = γ' t₀) : EqOn γ γ' I :=
  hI.eqOn_of_eventuallyEq_nhdsWithin hγ.continuousOn hγ'.continuousOn
    (fun t ht ↦ hγ.eventuallyEq_nhdsWithin_of_contDiffAt hI.ordConnected ht hγ' (hf t ht)) ht₀ h


/-- Joint regularity on the entire domain of a family of integral curves.
Time rescaling turns evaluation at a variable time into evaluation at time one for
the autonomous field `(s, y) ↦ (0, s • f y)`. The set of initial points is arbitrary. -/
lemma ContDiffOn.flow_of_isIntegralCurveOn [CompleteSpace E] {n : ℕ∞} (hn : 1 ≤ n)
    {f : E → E} {U V : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ n f U)
    {ε : ℝ} {F : ℝ × E → E} (hF : MapsTo F (Ioo (-ε) ε ×ˢ V) U)
    (h₀ : ∀ x ∈ V, F (0, x) = x)
    (hsol : ∀ x ∈ V, IsIntegralCurveOn (fun t ↦ F (t, x)) (fun _ ↦ f) (Ioo (-ε) ε)) :
    ContDiffOn ℝ n F (Ioo (-ε) ε ×ˢ V) := by
  let G : ℝ × E → ℝ × E := fun p ↦ (0, p.1 • f p.2)
  let w : ℝ × E → ℝ → ℝ × E := fun p t ↦ (p.1, F (t * p.1, p.2))
  have hG : ContDiffOn ℝ n G (univ ∩ (univ ×ˢ U)) :=
    contDiffOn_const.prodMk (contDiffOn_fst.smul (hf.comp contDiffOn_snd fun _ hp ↦ hp.2.2))
  have hw (p : ℝ × E) (hp : p ∈ Ioo (-ε) ε ×ˢ V) :
      w p 0 = id p ∧ ∀ t ∈ Icc (0 : ℝ) 1, w p t ∈ univ ∩ (univ ×ˢ U) ∧
        HasDerivWithinAt (w p) (G (w p t)) (Icc 0 1) t := by
    refine ⟨by simp [w, h₀ _ hp.2], fun t ht ↦ ?_⟩
    have htime : MapsTo (· * p.1) (Icc (0 : ℝ) 1) (Ioo (-ε) ε) := by
      intro r hr
      apply abs_lt.mp
      rw [abs_mul, abs_of_nonneg hr.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hr.2) (abs_lt.mpr hp.1)
    exact ⟨⟨mem_univ _, mem_univ _, hF ⟨htime ht, hp.2⟩⟩,
      (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) p.1).prodMk
        (((hsol _ hp.2).comp_mul p.1).mono htime t ht)⟩
  intro p hp
  have h := ODE.contDiffWithinAt_apply_of_hasDerivWithinAt (q := id) (w := w) hn
    (left_mem_Icc.mpr zero_le_one) (convex_univ) uniqueDiffOn_univ
    (isOpen_univ.prod hU) hG hp (eventually_of_mem self_mem_nhdsWithin hw)
    contDiffWithinAt_id (right_mem_Icc.mpr zero_le_one)
  simpa only [w, one_mul] using h.snd

/-- A common neighbourhood for every order of regularity of an autonomous local flow.
The values outside the time interval are taken in the prescribed open set as well. -/
lemma ContDiffOn.exists_localFlow_all_orders [CompleteSpace E] {f : E → E} {U : Set E}
    {x₀ : E} (hf : ContDiffOn ℝ 1 f U) (hU : U ∈ 𝓝 x₀) (t₀ : ℝ) :
    ∃ ε > 0, ∃ V ∈ 𝓝 x₀, IsOpen V ∧ ∃ ψ : E → ℝ → E,
      (∀ x ∈ V, ψ x t₀ = x ∧ (∀ t, ψ x t ∈ interior U) ∧
        ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt (ψ x) (f (ψ x t)) t) ∧
      ∀ n : ℕ∞, ContDiffOn ℝ n f U →
        ContDiffOn ℝ n (fun p : ℝ × E ↦ ψ p.2 p.1) (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) := by
  classical
  obtain ⟨ε, hε, V, hV, hx, F, hF, hmaps, h₀, hsol⟩ :=
    ContDiffOn.exists_contDiffOn_isIntegralCurveOn (n := 1) le_rfl isOpen_interior
      (hf.mono interior_subset) (mem_interior_iff_mem_nhds.mpr hU)
  let ψ := fun x t ↦ if t - t₀ ∈ Ioo (-ε) ε then F (t - t₀, x) else x
  have ht' {t : ℝ} (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) : t - t₀ ∈ Ioo (-ε) ε :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨ε, hε, V, hV.mem_nhds hx, hV, ψ, fun x hx ↦ ?_, fun n hn ↦ ?_⟩
  · have hz : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
    refine ⟨by simp [ψ, h₀ x hx], fun t ↦ ?_, fun t ht ↦ ?_⟩
    · by_cases h : t - t₀ ∈ Ioo (-ε) ε
      · simpa only [ψ, ite_eq_left h] using hmaps (x := (t - t₀, x)) ⟨h, hx⟩
      · simpa only [ψ, ite_eq_right h, h₀ x hx] using hmaps (x := (0, x)) ⟨hz, hx⟩
    · have h := ((hsol x hx _ (ht' ht)).hasDerivAt (isOpen_Ioo.mem_nhds (ht' ht))).scomp t
        ((hasDerivAt_id' t).sub_const t₀)
      simp only [one_smul, Function.comp_def] at h
      have he : ψ x t = F (t - t₀, x) := ite_eq_left (ht' ht)
      rw [he]
      exact h.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds ht)
        fun r hr ↦ ite_eq_left (ht' hr))
  · have hFn : ContDiffOn ℝ n F (Ioo (-ε) ε ×ˢ V) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact hF.of_le (by simp)
      · exact ContDiffOn.flow_of_isIntegralCurveOn (Order.one_le_iff_ne_zero.mpr hn0)
          isOpen_interior (hn.mono interior_subset) hmaps h₀ hsol
    have hm : MapsTo (fun p : ℝ × E ↦ (p.1 - t₀, p.2)) (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V)
        (Ioo (-ε) ε ×ˢ V) := fun _ hp ↦ ⟨ht' hp.1, hp.2⟩
    exact (hFn.comp (f := fun p : ℝ × E ↦ (p.1 - t₀, p.2))
      ((contDiffOn_fst.sub contDiffOn_const).prodMk contDiffOn_snd)
      hm).congr fun p hp ↦ ite_eq_left (ht' hp.1)
