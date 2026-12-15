/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.ODE.Gronwall

/-!
# Uniqueness of ODE solutions with derivatives in the interior

`ODE_solution_unique_of_mem_Icc_right` asks for right derivatives on `[a, b)`.

## i. Overview

Often a solution is
only known to solve the equation on the open interval `(a, b)` and to be continuous on `[a, b]`,
for instance when the initial time is a singular point of the formulas, such as `t = 0` for a
Jacobi field `t dG(t v) a` in normal coordinates. Grönwall's bound on `[ε, t]`, with `ε → a⁺`,
gives uniqueness in this setting too.

## ii. Key results

* `ODE_solution_unique_of_mem_Icc_right_of_hasDerivAt`: two solutions on `(a, b)`, continuous
  on `[a, b]` and equal at `a`, agree on `[a, b]`.

## iii. Table of contents

- A. Uniqueness of ODE solutions with derivatives in the interior

## iv. References

* `Mathlib.Analysis.ODE.Gronwall`
-/

/-!
## A. Uniqueness of ODE solutions with derivatives in the interior
-/

public section

open Set Filter Topology Metric

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ℝ → E → E} {s : ℝ → Set E} {K : ℝ≥0} {f g : ℝ → E} {a b : ℝ}

/-- Uniqueness of ODE solutions solving the equation in the interior: two solutions of
`ẋ = v(t, x)` on `(a, b)`, continuous on `[a, b]` and equal at `a`, agree on `[a, b]`, provided
the right-hand side is Lipschitz in `x` on `s t` for `t ∈ (a, b)`. -/
lemma ODE_solution_unique_of_mem_Icc_right_of_hasDerivAt
    (hv : ∀ t ∈ Ioo a b, LipschitzOnWith K (v t) (s t))
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (v t (f t)) t)
    (hfs : ∀ t ∈ Ioo a b, f t ∈ s t)
    (hg : ContinuousOn g (Icc a b)) (hg' : ∀ t ∈ Ioo a b, HasDerivAt g (v t (g t)) t)
    (hgs : ∀ t ∈ Ioo a b, g t ∈ s t) (ha : f a = g a) :
    EqOn f g (Icc a b) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact ha
  have hab : a < b := hat.trans_le ht.2
  -- Grönwall's bound on `[ε, t]` for `a < ε < t`
  have hbound (ε : ℝ) (hε : ε ∈ Ioo a t) :
      dist (f t) (g t) ≤ dist (f ε) (g ε) * Real.exp (K * (t - ε)) := by
    have hsub : Ico ε t ⊆ Ioo a b := fun x hx ↦ ⟨hε.1.trans_le hx.1, hx.2.trans_le ht.2⟩
    have hsub' : Icc ε t ⊆ Icc a b := Icc_subset_Icc hε.1.le ht.2
    exact dist_le_of_trajectories_ODE_of_mem (fun x hx ↦ hv x (hsub hx)) (hf.mono hsub')
      (fun x hx ↦ (hf' x (hsub hx)).hasDerivWithinAt) (fun x hx ↦ hfs x (hsub hx))
      (hg.mono hsub') (fun x hx ↦ (hg' x (hsub hx)).hasDerivWithinAt)
      (fun x hx ↦ hgs x (hsub hx)) le_rfl t ⟨hε.2.le, le_rfl⟩
  -- the bound tends to `0` as `ε → a⁺`
  have hF (φ : ℝ → E) (hφ : ContinuousOn φ (Icc a b)) : Tendsto φ (𝓝[>] a) (𝓝 (φ a)) := by
    have h := (hφ a (left_mem_Icc.2 hab.le)).mono Ioo_subset_Icc_self
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hab] at h
  have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (K * (t - ε))) (𝓝[>] a)
      (𝓝 (Real.exp (K * (t - a)))) :=
    ((by fun_prop : Continuous fun ε : ℝ ↦ Real.exp (K * (t - ε))).tendsto a).mono_left
      nhdsWithin_le_nhds
  have hlim := ((hF f hf).dist (hF g hg)).mul hexp
  rw [ha, dist_self, zero_mul] at hlim
  have hev : ∀ᶠ ε in 𝓝[>] a, dist (f t) (g t) ≤ dist (f ε) (g ε) * Real.exp (K * (t - ε)) := by
    filter_upwards [Ioo_mem_nhdsGT hat] with ε hε using hbound ε hε
  exact dist_le_zero.1 (ge_of_tendsto hlim hev)
