/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.PicardFunctional
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ImplicitFunction.Branch
public import Mathlib.Analysis.ODE.Gronwall
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.Gronwall

/-!
# Differentiable dependence of a family of solutions on parameters

Let `f` be `C^n` (`1 ≤ n ≤ ∞`) within `K ∩ U`, `K` convex with unique derivatives and `U` open, in
a Banach space `E`.

## i. Overview

Let `z u` solve `z' = f (z)`, `z (t₀) = q u` on the whole compact interval
`Icc a b`, with values in `K ∩ U`, for every parameter `u` of a set `s` in a normed space. If `q`
is `C^n` within `s`, then `u ↦ z u`, valued in `C(Icc a b, E)`, is `C^n` within `s`
(`ODE.contDiffOn_of_solutions`), and its derivative in the direction `h` solves the variational
equation `Z' = fderivWithin ℝ f K (z u) Z`, `Z t₀ = q' h` (`ODE.hasFDerivWithinAt_of_solutions`,
with `ODE.linearSolution_apply_self` and `ODE.hasDerivWithinAt_linearSolution`).

The solutions are given, not constructed, and nothing is assumed of how long they live beyond
`Icc a b`: this is the form needed for the exponential map on its whole domain, where the
geodesics are known to exist up to time `1`. Corners are included: `K` may be the range of a model
with corners, along which a vector field is only `C^n` within, and the solutions may run along
the boundary.

The proof is Robbin's, read along the given family instead of through the implicit function
theorem. The zeros of the Picard functional `Φ (x, γ) = γ - const x - V (f ∘ γ)` are the solutions
(`ODE.picardFunctional_eq_zero_iff`). Its curve-slot derivative `1 - V ∘ (fderivWithin ℝ f K ∘ γ)`
is invertible on the whole interval, the Volterra operator being quasinilpotent
(`ODE.isInvertible_one_sub_volterraCLM_comp_clmApplyL`). Grönwall's inequality in a tube around
`z u₀`, by first exit, makes `u ↦ z u` continuous
(`ODE.exists_forall_norm_sub_le_of_hasDerivWithinAt`). The family is then a continuous branch of
zeros of `Φ (q u, ·)`, hence differentiable with the implicit derivative
(`HasFDerivWithinAt.of_comp_prodMk_eq`). That derivative is
`linearSolution t₀ (fderivWithin ℝ f K ∘ z u) ∘ q'`, a composition of `C^m` maps when `z` is
`C^m`, which bootstraps `C^n`.

* `ODE.linearSolution t₀ g`: the solution operator `w ↦ Z` of the linear equation
  `Z' = g t (Z t)`, `Z t₀ = w`, on `Icc a b`.

**Implementation notes**

Completeness of `E` is used twice: by the Volterra primitive (a Bochner integral) and by the
Neumann inverse of `1 - V ∘ g`. `C¹` is forced: for the continuous field `2 √|x|` on `ℝ` the
solutions `0` and `(t + √u)²` from `0` and `u > 0` do not depend continuously on `u`
(`Counterexample.PeanoFamily`). The exponent `ω` is not covered.

## ii. Key results

* `norm_sub_le_of_trajectories_ODE_of_tube`, `norm_sub_le_of_trajectories_ODE_of_tube_Icc`:
  Grönwall's inequality for a trajectory near another, with the Lipschitz bound only in a tube
  around the second.
* `ODE.linearSolution_eq_iff`, `ODE.hasDerivWithinAt_linearSolution`,
  `ODE.linearSolution_apply_self`, `ODE.eq_linearSolution_of_hasDerivWithinAt`,
  `ODE.contDiff_linearSolution`: the linear solution operator solves the linear equation, uniquely,
  and depends smoothly on the coefficient.
* `ODE.exists_hasDerivWithinAt_Icc`, `ODE.eqOn_Icc_of_hasDerivWithinAt`,
  `ODE.contDiffOn_add_one_of_hasDerivWithinAt`: existence, uniqueness and regularity for curves
  solving a linear equation with a continuous coefficient on a compact interval.
* `ODE.exists_forall_norm_sub_le_of_hasDerivWithinAt`: solutions near a solution depend
  Lipschitz on their initial value.
* `ODE.hasFDerivWithinAt_of_solutions`: the family is differentiable, with derivative the
  solution of the variational equation.
* `ODE.contDiffOn_of_solutions`, `ODE.contDiffWithinAt_of_solutions`: **`C^n` dependence on
  parameters**, `1 ≤ n ≤ ∞`.
* `ODE.contDiffWithinAt_apply_of_hasDerivWithinAt`: the same at a fixed time, for curves
  `ℝ → E`; `ODE.exists_hasFDerivWithinAt_apply_of_hasDerivWithinAt`: their derivatives solve the
  variational equation.
* `ODE.contDiffWithinAt_apply_of_hasDerivWithinAt_of_time`: time-dependent equations.

Beats Lang (*Differential and Riemannian Manifolds*, IV §1: open domain, local flow near a point)
by taking a given family on any compact interval, within a convex set with corners; Mathlib has
no dependence on parameters along a compact interval.

## iii. Table of contents

- A. Trajectories in a tube
- B. The solution operator of a linear equation
- C. Dependence on parameters

## iv. References

* J. W. Robbin, *On the existence theorem for differential equations*,
  Proc. Amer. Math. Soc. 19 (1968), 1005–1006.
* Serge Lang, *Differential and Riemannian Manifolds*, Springer (1995), Chapter IV, §1.
-/

@[expose] public section

open Function Set Filter Topology ContinuousMap Metric
open scoped ContDiff NNReal

/-!
## A. Trajectories in a tube
-/

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E} {S : ℝ → Set E}
  {w₀ w : ℝ → E} {a b δ : ℝ} {L : ℝ≥0}

/-- **Grönwall's inequality in a tube.** Let `w₀` and `w` solve `x' = v t x` on `[a, b]`, with
`w` in `S t`, and let `v t` be `L`-Lipschitz from `w₀ t` to the points of `S t` closer than `δ`
to it. If `‖w a - w₀ a‖ * exp (L * (b - a)) < δ`, then `w` never leaves the tube, and
`‖w t - w₀ t‖ ≤ ‖w a - w₀ a‖ * exp (L * (t - a))`. The proof follows `w` up to its first exit
from the tube, which cannot happen. -/
lemma norm_sub_le_of_trajectories_ODE_of_tube
    (hlip : ∀ t ∈ Ico a b, ∀ y ∈ S t, ‖y - w₀ t‖ < δ → ‖v t y - v t (w₀ t)‖ ≤ L * ‖y - w₀ t‖)
    (hw₀ : ContinuousOn w₀ (Icc a b))
    (hw₀' : ∀ t ∈ Ico a b, HasDerivWithinAt w₀ (v t (w₀ t)) (Ici t) t)
    (hw : ContinuousOn w (Icc a b)) (hw' : ∀ t ∈ Ico a b, HasDerivWithinAt w (v t (w t)) (Ici t) t)
    (hwS : ∀ t ∈ Ico a b, w t ∈ S t) (hδ : ‖w a - w₀ a‖ * Real.exp (L * (b - a)) < δ) :
    ∀ t ∈ Icc a b, ‖w t - w₀ t‖ ≤ ‖w a - w₀ a‖ * Real.exp (L * (t - a)) := by
  have hgron : ∀ c ≤ b, (∀ t ∈ Ico a c, ‖w t - w₀ t‖ < δ) →
      ∀ t ∈ Icc a c, ‖w t - w₀ t‖ ≤ ‖w a - w₀ a‖ * Real.exp (L * (t - a)) := by
    intro c hc htube t ht
    have hIco : Ico a c ⊆ Ico a b := Ico_subset_Ico_right hc
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun t => w t - w₀ t) (f' := fun t => v t (w t) - v t (w₀ t)) (ε := 0)
      ((hw.sub hw₀).mono (Icc_subset_Icc_right hc))
      (fun t ht => (hw' t (hIco ht)).sub (hw₀' t (hIco ht))) le_rfl
      (fun t ht => by simpa using hlip t (hIco ht) (w t) (hwS t (hIco ht)) (htube t ht)) t ht
    rwa [gronwallBound_ε0] at h
  refine hgron b le_rfl fun t ht => not_le.1 fun hcon => ?_
  set A := Icc a b ∩ (fun t => ‖w t - w₀ t‖) ⁻¹' Ici δ
  have hA : IsClosed A :=
    (hw.sub hw₀).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hbdd : BddBelow A := ⟨a, fun x hx => hx.1.1⟩
  have hmA : sInf A ∈ A := hA.csInf_mem ⟨t, Ico_subset_Icc_self ht, hcon⟩ hbdd
  have hbefore : ∀ τ ∈ Ico a (sInf A), ‖w τ - w₀ τ‖ < δ := fun τ hτ =>
    not_le.1 fun h' => not_le.2 hτ.2 (csInf_le hbdd ⟨⟨hτ.1, hτ.2.le.trans hmA.1.2⟩, h'⟩)
  have h1 := hgron _ hmA.1.2 hbefore _ ⟨hmA.1.1, le_rfl⟩
  have h2 : ‖w a - w₀ a‖ * Real.exp (L * (sInf A - a)) ≤
      ‖w a - w₀ a‖ * Real.exp (L * (b - a)) := by
    gcongr
    exact hmA.1.2
  exact (lt_irrefl δ) ((hmA.2.trans h1).trans_lt (h2.trans_lt hδ))

/-- **Grönwall's inequality in a tube, both directions of time.** The two-sided form of
`norm_sub_le_of_trajectories_ODE_of_tube` from a time `t₀ ∈ [a, b]`, for solutions on `[a, b]`
with derivatives within `[a, b]`. -/
lemma norm_sub_le_of_trajectories_ODE_of_tube_Icc {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hlip : ∀ t ∈ Icc a b, ∀ y ∈ S t, ‖y - w₀ t‖ < δ → ‖v t y - v t (w₀ t)‖ ≤ L * ‖y - w₀ t‖)
    (hw₀ : ∀ t ∈ Icc a b, HasDerivWithinAt w₀ (v t (w₀ t)) (Icc a b) t)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (v t (w t)) (Icc a b) t)
    (hwS : ∀ t ∈ Icc a b, w t ∈ S t) (hδ : ‖w t₀ - w₀ t₀‖ * Real.exp (L * (b - a)) < δ) :
    ∀ t ∈ Icc a b, ‖w t - w₀ t‖ ≤ ‖w t₀ - w₀ t₀‖ * Real.exp (L * |t - t₀|) := by
  have hexp {c : ℝ} (hc : c ≤ b - a) :
      ‖w t₀ - w₀ t₀‖ * Real.exp (L * c) ≤ ‖w t₀ - w₀ t₀‖ * Real.exp (L * (b - a)) := by
    gcongr
  -- the derivatives within `[a, b]` are right derivatives away from `b`
  have hright {g : ℝ → E} (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (v t (g t)) (Icc a b) t)
      {t : ℝ} (ht : t ∈ Ico a b) : HasDerivWithinAt g (v t (g t)) (Ici t) t :=
    (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  have hcont {g : ℝ → E} (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (v t (g t)) (Icc a b) t) :
      ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousWithinAt
  intro t ht
  rcases le_total t₀ t with htt | htt
  · have h := norm_sub_le_of_trajectories_ODE_of_tube (b := b) (v := v) (S := S)
      (fun τ hτ => hlip τ ⟨ht₀.1.trans hτ.1, hτ.2.le⟩)
      ((hcont hw₀).mono (Icc_subset_Icc_left ht₀.1))
      (fun τ hτ => hright hw₀ ⟨ht₀.1.trans hτ.1, hτ.2⟩)
      ((hcont hw).mono (Icc_subset_Icc_left ht₀.1)) (fun τ hτ => hright hw ⟨ht₀.1.trans hτ.1, hτ.2⟩)
      (fun τ hτ => hwS τ ⟨ht₀.1.trans hτ.1, hτ.2.le⟩)
      ((hexp (by linarith [ht₀.1])).trans_lt hδ) t ⟨htt, ht.2⟩
    rwa [abs_of_nonneg (sub_nonneg.2 htt)]
  · -- reflect time
    have hneg (τ : ℝ) (hτ : τ ∈ Icc (-b) (-a)) : -τ ∈ Icc a b :=
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hrefl {g : ℝ → E} (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (v t (g t)) (Icc a b) t)
        (τ : ℝ) (hτ : τ ∈ Icc (-b) (-a)) :
        HasDerivWithinAt (fun σ => g (-σ)) (-v (-τ) (g (-τ))) (Icc (-b) (-a)) τ := by
      have h := (hg (-τ) (hneg τ hτ)).scomp τ (hasDerivAt_neg τ).hasDerivWithinAt
        fun σ hσ => hneg σ hσ
      simpa [Function.comp_def] using h
    have hw₀' : ∀ τ ∈ Icc (-b) (-a), HasDerivWithinAt (fun σ => w₀ (-σ))
        ((fun σ y => -v (-σ) y) τ ((fun σ => w₀ (-σ)) τ)) (Icc (-b) (-a)) τ := hrefl hw₀
    have hw' : ∀ τ ∈ Icc (-b) (-a), HasDerivWithinAt (fun σ => w (-σ))
        ((fun σ y => -v (-σ) y) τ ((fun σ => w (-σ)) τ)) (Icc (-b) (-a)) τ := hrefl hw
    have hright' {g : ℝ → E} (hg : ∀ τ ∈ Icc (-b) (-a), HasDerivWithinAt (fun σ => g (-σ))
        ((fun σ y => -v (-σ) y) τ ((fun σ => g (-σ)) τ)) (Icc (-b) (-a)) τ) {τ : ℝ}
        (hτ : τ ∈ Ico (-b) (-a)) : HasDerivWithinAt (fun σ => g (-σ))
          ((fun σ y => -v (-σ) y) τ ((fun σ => g (-σ)) τ)) (Ici τ) τ :=
      (hg τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hτ.2) (Icc_subset_Icc_left hτ.1))
    have h := norm_sub_le_of_trajectories_ODE_of_tube (a := -t₀) (b := -a) (δ := δ) (L := L)
      (v := fun σ y => -v (-σ) y) (S := fun σ => S (-σ)) (w₀ := fun σ => w₀ (-σ))
      (w := fun σ => w (-σ))
      (fun τ hτ y hy hyδ => by
        have h := hlip (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1, ht₀.2]⟩ y hy hyδ
        simp only [neg_sub_neg]
        rwa [norm_sub_rev])
      (fun τ hτ => (hw₀' τ ⟨by linarith [hτ.1, ht₀.2], hτ.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_left (by linarith [ht₀.2])))
      (fun τ hτ => hright' hw₀' ⟨by linarith [hτ.1, ht₀.2], hτ.2⟩)
      (fun τ hτ => (hw' τ ⟨by linarith [hτ.1, ht₀.2], hτ.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_left (by linarith [ht₀.2])))
      (fun τ hτ => hright' hw' ⟨by linarith [hτ.1, ht₀.2], hτ.2⟩)
      (fun τ hτ => hwS (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1, ht₀.2]⟩)
      (by simpa using (hexp (c := -a - -t₀) (by linarith [ht₀.2])).trans_lt hδ) (-t)
      ⟨by linarith, by linarith [ht.1]⟩
    simp only [neg_neg, neg_sub_neg] at h
    rwa [abs_of_nonpos (sub_nonpos.2 htt), neg_sub]

end Tube

namespace ODE

/-!
## B. The solution operator of a linear equation
-/

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

/-- The solution operator of the linear equation `Z' = g t (Z t)`, `Z t₀ = w`, on `Icc a b`: the
inverse of `1 - V ∘ (g ·)` (`V` the Volterra primitive from `t₀`) applied to the constant curve
`w`. The inverse exists on every compact interval
(`ODE.isInvertible_one_sub_volterraCLM_comp_clmApplyL`). Along a solution `γ` of `γ' = f γ` and
for `g = fderiv f ∘ γ`, it is the derivative of the solution in its initial value
(`ODE.hasFDerivWithinAt_of_solutions`). -/
noncomputable def linearSolution (t₀ : Icc a b) (g : C(Icc a b, E →L[ℝ] E)) :
    E →L[ℝ] C(Icc a b, E) :=
  (1 - (volterraCLM ℝ t₀).comp (clmApplyL g)).inverse.comp
    (ContinuousLinearMap.const ℝ (Icc a b))

lemma linearSolution_apply (t₀ : Icc a b) (g : C(Icc a b, E →L[ℝ] E)) (w : E) :
    linearSolution t₀ g w =
      (1 - (volterraCLM ℝ t₀).comp (clmApplyL g)).inverse (ContinuousLinearMap.const ℝ _ w) :=
  rfl

@[simp]
lemma linearSolution_zero (t₀ : Icc a b) :
    linearSolution t₀ (0 : C(Icc a b, E →L[ℝ] E)) = ContinuousLinearMap.const ℝ (Icc a b) := by
  rw [linearSolution, map_zero, ContinuousLinearMap.comp_zero, sub_zero,
    ContinuousLinearMap.one_def, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_comp]

variable [CompleteSpace E] (t₀ : Icc a b) (g : C(Icc a b, E →L[ℝ] E)) (w : E)

/-- The linear solution solves the integral equation `Z = w + V (g Z)`. -/
lemma linearSolution_eq_add :
    linearSolution t₀ g w =
      ContinuousLinearMap.const ℝ (Icc a b) w +
        volterraCLM ℝ t₀ (clmApplyL g (linearSolution t₀ g w)) := by
  have h := (isInvertible_one_sub_volterraCLM_comp_clmApplyL t₀ g).self_apply_inverse
    (ContinuousLinearMap.const ℝ (Icc a b) w)
  rw [_root_.sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply] at h
  rw [linearSolution_apply]
  exact sub_eq_iff_eq_add.1 h

/-- The linear solution is the unique solution of the integral equation `Z = w + V (g Z)`. -/
lemma linearSolution_eq_iff {Z : C(Icc a b, E)} :
    linearSolution t₀ g w = Z ↔
      Z = ContinuousLinearMap.const ℝ (Icc a b) w + volterraCLM ℝ t₀ (clmApplyL g Z) := by
  rw [linearSolution_apply, (isInvertible_one_sub_volterraCLM_comp_clmApplyL t₀ g).inverse_apply_eq,
    _root_.sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, eq_sub_iff_add_eq,
    eq_comm, add_comm]

/-- **Uniqueness for the linear equation**: a curve solving `Z' = g t (Z t)` on `Icc a b` with
`Z t₀ = w` is the linear solution. -/
lemma eq_linearSolution_of_hasDerivWithinAt {Z : C(Icc a b, E)} (h₀ : Z t₀ = w)
    (hZ : ∀ t : Icc a b, HasDerivWithinAt
      (fun τ => Z (projIcc a b (le_trans t₀.2.1 t₀.2.2) τ)) (g t (Z t)) (Icc a b) t) :
    Z = linearSolution t₀ g w := by
  set h := le_trans t₀.2.1 t₀.2.2
  set f : ℝ → E → E := fun s y => g (projIcc a b h s) y
  have hfc : Continuous fun s : Icc a b => f s (Z s) :=
    (g.continuous.comp (continuous_projIcc.comp continuous_subtype_val)).clm_apply Z.continuous
  have hM : (⟨fun s : Icc a b => f s (Z s), hfc⟩ : C(Icc a b, E)) = clmApplyL g Z := by
    ext s
    simp [f]
  refine ((linearSolution_eq_iff t₀ g w).2 ?_).symm
  ext t
  have hpic := ODE.picard_eq_of_hasDerivAt (f := f) (t₀ := (t₀ : ℝ))
    (α := fun s => Z (projIcc a b h s)) (u := univ) (t := t)
    ((g.continuous.comp (continuous_projIcc.comp continuous_fst)).clm_apply
      continuous_snd).continuousOn
    (fun t' ht' => by
      have ht'' : t' ∈ Icc a b := uIcc_subset_Icc t₀.2 t.2 ht'
      have h1 := (hZ ⟨t', ht''⟩).mono (uIcc_subset_Icc t₀.2 t.2)
      simpa [f, projIcc_of_mem h ht''] using h1)
    (mapsTo_univ _ _)
  rw [projIcc_val, picard_eq_add_volterraCLM ℝ f t₀ _ Z hfc, hM, projIcc_val, h₀] at hpic
  rw [← hpic]
  simp

@[simp]
lemma linearSolution_apply_self : linearSolution t₀ g w t₀ = w := by
  rw [linearSolution_eq_add, ContinuousMap.add_apply, volterraCLM_apply₀, add_zero]
  rfl

/-- The linear solution solves `Z' = g t (Z t)` on `Icc a b`. -/
lemma hasDerivWithinAt_linearSolution {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt
      (fun τ => linearSolution t₀ g w (projIcc a b (le_trans t₀.2.1 t₀.2.2) τ))
      (g ⟨t, ht⟩ (linearSolution t₀ g w ⟨t, ht⟩)) (Icc a b) t := by
  have h := (hasDerivWithinAt_volterraCLM_apply ℝ t₀
    (clmApplyL g (linearSolution t₀ g w)) ht).const_add w
  rw [clmApplyL_apply] at h
  refine h.congr (fun τ _ => ?_) ?_ <;>
  · conv_lhs => rw [linearSolution_eq_add]
    rfl

/-- The linear solution operator is smooth, indeed `C^n` for every `n`, in the coefficient. -/
lemma contDiff_linearSolution {n : WithTop ℕ∞} :
    ContDiff ℝ n (linearSolution (E := E) t₀) := by
  refine contDiff_iff_contDiffAt.2 fun g => ?_
  have hA : ContDiff ℝ n
      (clmApplyL : C(Icc a b, E →L[ℝ] E) →L[ℝ] C(Icc a b, E) →L[ℝ] C(Icc a b, E)) :=
    ContinuousLinearMap.contDiff _
  have h1 : ContDiff ℝ n
      fun g : C(Icc a b, E →L[ℝ] E) => 1 - (volterraCLM ℝ t₀).comp (clmApplyL g) :=
    (contDiff_const (c := (1 : C(Icc a b, E) →L[ℝ] C(Icc a b, E)))).sub
      ((contDiff_const (c := (volterraCLM ℝ t₀ : C(Icc a b, E) →L[ℝ] C(Icc a b, E)))).clm_comp hA)
  exact ((isInvertible_one_sub_volterraCLM_comp_clmApplyL t₀ g).contDiffAt_map_inverse.comp g
    h1.contDiffAt).clm_comp (contDiffAt_const (c := (ContinuousLinearMap.const ℝ (Icc a b) :
      E →L[ℝ] C(Icc a b, E))))

/-- **Existence for the linear equation on a compact interval**, for curves `ℝ → E`: if `A` is
continuous on `Icc a b`, then from every point `t₀` of `Icc a b` and every initial value `w`, a
curve with `z t₀ = w` solves `z' = A t (z t)` within `Icc a b` at every point of `Icc a b`. -/
lemma exists_hasDerivWithinAt_Icc {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Icc a b))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (w : E) :
    ∃ z : ℝ → E, z t₀ = w ∧ ∀ t ∈ Icc a b, HasDerivWithinAt z (A t (z t)) (Icc a b) t := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  let g : C(Icc a b, E →L[ℝ] E) :=
    ⟨fun t ↦ A t, hA.comp_continuous continuous_subtype_val Subtype.prop⟩
  refine ⟨fun τ ↦ linearSolution ⟨t₀, ht₀⟩ g w (projIcc a b hab τ), ?_, fun t ht ↦ ?_⟩
  · simp only [projIcc_of_mem hab ht₀, linearSolution_apply_self]
  · have hzt : linearSolution ⟨t₀, ht₀⟩ g w (projIcc a b hab t) =
        linearSolution ⟨t₀, ht₀⟩ g w ⟨t, ht⟩ := by
      rw [projIcc_of_mem hab ht]
    exact (hasDerivWithinAt_linearSolution ⟨t₀, ht₀⟩ g w ht).congr_deriv
      (by simp only [hzt, g, ContinuousMap.coe_mk])

omit [CompleteSpace E] in
/-- **Uniqueness for the linear equation on a compact interval**, for curves `ℝ → E`: if `A` is
continuous on `Icc a b`, two curves solving `z' = A t (z t)` within `Icc a b` at every point of
`Icc a b` that agree at one point of `Icc a b` agree on `Icc a b`. No completeness of `E` is
asked: Grönwall's inequality with the bound `‖A t‖` applies to `z - w`. -/
lemma eqOn_Icc_of_hasDerivWithinAt {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Icc a b))
    {z w : ℝ → E} (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (A t (z t)) (Icc a b) t)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (A t (w t)) (Icc a b) t) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (h : z t₀ = w t₀) : EqOn z w (Icc a b) := by
  intro t ht
  have hd (τ : ℝ) (hτ : τ ∈ Icc a b) :
      HasDerivWithinAt (z - w) (A τ ((z - w) τ)) (Icc a b) τ := by
    simpa only [Pi.sub_apply, map_sub] using (hz τ hτ).sub (hw τ hτ)
  have hJ : Icc (min t₀ t) (max t₀ t) ⊆ Icc a b := uIcc_subset_Icc ht₀ ht
  have hint (τ : ℝ) (hτ : τ ∈ Ioo (min t₀ t) (max t₀ t)) : HasDerivAt (z - w)
      (A τ ((z - w) τ)) τ :=
    (hd τ (hJ (Ioo_subset_Icc_self hτ))).hasDerivAt (Icc_mem_nhds
      ((hJ (left_mem_Icc.mpr min_le_max)).1.trans_lt hτ.1)
      (hτ.2.trans_le (hJ (right_mem_Icc.mpr min_le_max)).2))
  have key := eq_zero_iff_of_norm_deriv_le_mul_of_intervalIntegrable (f := z - w)
    (k := fun τ ↦ ‖A τ‖) min_le_max
    (fun τ hτ ↦ (hd τ (hJ hτ)).continuousWithinAt.mono hJ)
    (fun τ hτ ↦ (hint τ hτ).differentiableAt.differentiableWithinAt)
    ((hA.mono hJ).norm.intervalIntegrable_of_Icc min_le_max)
    (Filter.Eventually.of_forall fun τ hτ ↦ by
      rw [(hint τ hτ).deriv]
      exact (A τ).le_opNorm _)
  have h0 : (z - w) t₀ = 0 := sub_eq_zero.mpr h
  rcases le_total t₀ t with htt | htt
  · rw [min_eq_left htt, max_eq_right htt] at key
    exact sub_eq_zero.mp (key.mp h0)
  · rw [min_eq_right htt, max_eq_left htt] at key
    exact sub_eq_zero.mp (key.mpr h0)

omit [CompleteSpace E] in
/-- **Regularity for the linear equation**: on a set `s` of unique derivatives, a curve solving
`z' = A t (z t)` within `s` at every point of `s` is `C^(n+1)` on `s` when `A` is `C^n` on `s`,
for every `n ≤ ∞`. -/
lemma contDiffOn_add_one_of_hasDerivWithinAt {A : ℝ → E →L[ℝ] E} {z : ℝ → E} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) {n : ℕ∞} (hA : ContDiffOn ℝ n A s)
    (hz : ∀ t ∈ s, HasDerivWithinAt z (A t (z t)) s t) : ContDiffOn ℝ (n + 1 : ℕ∞) z s := by
  have hderiv : EqOn (derivWithin z s) (fun t ↦ A t (z t)) s :=
    fun t ht ↦ (hz t ht).derivWithin (hs t ht)
  have hdiff : DifferentiableOn ℝ z s := fun t ht ↦ (hz t ht).differentiableWithinAt
  have hz0 : ContDiffOn ℝ ((0 : ℕ) : WithTop ℕ∞) z s := by
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hdiff.continuousOn
  have step (m : ℕ) (hm : (m : ℕ∞) ≤ n) (hzm : ContDiffOn ℝ m z s) :
      ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) z s := by
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hs]
    exact ⟨hdiff, fun h ↦ absurd h (by simp),
      ((hA.of_le (by exact_mod_cast hm)).clm_apply hzm).congr hderiv⟩
  have key (m : ℕ) (hm : (m : ℕ∞) ≤ n) : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) z s := by
    induction m with
    | zero => exact step 0 hm hz0
    | succ m ih =>
      exact step (m + 1) hm (ih ((by exact_mod_cast m.le_succ : (m : ℕ∞) ≤ _).trans hm))
  refine contDiffOn_iff_forall_nat_le.mpr fun k hk ↦ ?_
  rcases k with _ | k
  · exact hz0
  · refine key k ((ENat.add_le_add_iff_right ENat.one_ne_top).mp ?_)
    exact_mod_cast hk

end Linear

/-!
## C. Dependence on parameters
-/

section Dependence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a b : ℝ} {f : E → E} {K U : Set E} {z : G → C(Icc a b, E)} {q : G → E} {s : Set G} {u₀ : G}

omit [CompleteSpace E] in
/-- **Lipschitz dependence on the initial value**, corners included: for `f` `C¹` within `K ∩ U`,
`K` convex with unique derivatives and `U` open, the solutions in `K ∩ U` on `Icc a b` whose value
at `t₀` is close to that of a solution `γ₀` stay uniformly close to it, by a constant factor. -/
lemma exists_forall_norm_sub_le_of_hasDerivWithinAt (t₀ : Icc a b) (hK : Convex ℝ K)
    (hK' : UniqueDiffOn ℝ K) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f (K ∩ U))
    {γ₀ : C(Icc a b, E)} (hγ₀ : range γ₀ ⊆ K ∩ U)
    (hγ₀' : ∀ t : Icc a b, HasDerivWithinAt
      (fun τ => γ₀ (projIcc a b (le_trans t₀.2.1 t₀.2.2) τ)) (f (γ₀ t)) (Icc a b) t) :
    ∃ δ > 0, ∃ C : ℝ, ∀ γ : C(Icc a b, E), range γ ⊆ K ∩ U →
      (∀ t : Icc a b, HasDerivWithinAt
        (fun τ => γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) τ)) (f (γ t)) (Icc a b) t) →
      ‖γ t₀ - γ₀ t₀‖ < δ → ‖γ - γ₀‖ ≤ C * ‖γ t₀ - γ₀ t₀‖ := by
  obtain ⟨δ, hδ, L, hL⟩ :=
    hf.exists_forall_norm_sub_le_mul hK hK' hU (isCompact_range γ₀.continuous) hγ₀
  set h₀ := le_trans t₀.2.1 t₀.2.2
  set C := Real.exp (L * (b - a))
  have hC : 0 < C := Real.exp_pos _
  refine ⟨δ / C, div_pos hδ hC, C, fun γ hγ hγ' hclose => ?_⟩
  have hderiv {g : C(Icc a b, E)} (hg : ∀ t : Icc a b, HasDerivWithinAt
      (fun τ => g (projIcc a b h₀ τ)) (f (g t)) (Icc a b) t) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun τ => g (projIcc a b h₀ τ))
        ((fun _ => f) t ((fun τ => g (projIcc a b h₀ τ)) t)) (Icc a b) t := by
    simpa only [projIcc_of_mem h₀ ht] using hg ⟨t, ht⟩
  have h := norm_sub_le_of_trajectories_ODE_of_tube_Icc (v := fun _ => f) (S := fun _ => K ∩ U)
    (L := L) (δ := δ) t₀.2 (fun t _ y hy hyδ => (hL _ (mem_range_self _) y hy.1 hyδ).2)
    (hderiv hγ₀') (hderiv hγ') (fun t _ => hγ (mem_range_self _))
    (by simpa only [projIcc_val] using (lt_div_iff₀ hC).1 hclose)
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  have ht := h t t.2
  simp only [projIcc_val] at ht
  rw [ContinuousMap.sub_apply]
  refine ht.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_
    L.2)) (norm_nonneg _)).trans_eq (mul_comm _ _))
  rw [← Real.dist_eq]
  exact Real.dist_le_of_mem_Icc t.2 t₀.2

/-- **Differentiability of a family of solutions in the parameter**, corners included. Let `f`
be `C¹` within `K ∩ U`, `K` convex with unique derivatives and `U` open, and let each `z u`,
`u ∈ s`, solve `z' = f (z)` on `Icc a b` with values in `K ∩ U` and `z u t₀ = q u`. If `q` has
derivative `q'` at `u₀ ∈ s` within `s`, then `u ↦ z u` has derivative
`linearSolution t₀ (fderivWithin ℝ f K ∘ z u₀) ∘ q'`: in the direction `h`, the solution of the
variational equation `Z' = fderivWithin ℝ f K (z u₀) Z` with `Z t₀ = q' h`. -/
lemma hasFDerivWithinAt_of_solutions (t₀ : Icc a b) (hK : Convex ℝ K)
    (hK' : UniqueDiffOn ℝ K) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f (K ∩ U))
    (hz : ∀ u ∈ s, range (z u) ⊆ K ∩ U ∧ z u t₀ = q u ∧ ∀ t : Icc a b, HasDerivWithinAt
      (fun τ => z u (projIcc a b (le_trans t₀.2.1 t₀.2.2) τ)) (f (z u t)) (Icc a b) t)
    {q' : G →L[ℝ] E} (hq : HasFDerivWithinAt q q' s u₀) (hu₀ : u₀ ∈ s) :
    HasFDerivWithinAt z ((linearSolution t₀ (nemytskii (fderivWithin ℝ f K) (z u₀))).comp q')
      s u₀ := by
  obtain ⟨hz₀, -, hz₀'⟩ := hz u₀ hu₀
  -- continuity of the family
  have hcont : ContinuousWithinAt z s u₀ := by
    obtain ⟨δ, hδ, C, hC⟩ :=
      exists_forall_norm_sub_le_of_hasDerivWithinAt t₀ hK hK' hU hf hz₀ hz₀'
    have hq₀ : Tendsto (fun u => ‖q u - q u₀‖) (𝓝[s] u₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hq.continuousWithinAt
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ (by simpa using hq₀.const_mul C))
    filter_upwards [hq₀.eventually (gt_mem_nhds hδ), self_mem_nhdsWithin] with u hu hus
    obtain ⟨hzu, hzu₀, hzu'⟩ := hz u hus
    have h := hC (z u) hzu hzu' (by rwa [hzu₀, (hz u₀ hu₀).2.1])
    rwa [hzu₀, (hz u₀ hu₀).2.1] at h
  -- the implicit derivative of the branch `u ↦ (q u, z u)` of zeros of the Picard functional
  have hΦ := hasFDerivWithinAt_picardFunctional t₀ hK hK' hU hf hz₀ (q u₀)
  have hinr : (ContinuousLinearMap.snd ℝ E C(Icc a b, E) -
      (ContinuousLinearMap.const ℝ (Icc a b)).comp (ContinuousLinearMap.fst ℝ E C(Icc a b, E)) -
      (volterraCLM ℝ t₀).comp ((clmApplyL (nemytskii (fderivWithin ℝ f K) (z u₀))).comp
        (ContinuousLinearMap.snd ℝ E C(Icc a b, E)))).comp
      (ContinuousLinearMap.inr ℝ E C(Icc a b, E)) =
      1 - (volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderivWithin ℝ f K) (z u₀))) := by
    ext γ t
    simp
  have hinl : (ContinuousLinearMap.snd ℝ E C(Icc a b, E) -
      (ContinuousLinearMap.const ℝ (Icc a b)).comp (ContinuousLinearMap.fst ℝ E C(Icc a b, E)) -
      (volterraCLM ℝ t₀).comp ((clmApplyL (nemytskii (fderivWithin ℝ f K) (z u₀))).comp
        (ContinuousLinearMap.snd ℝ E C(Icc a b, E)))).comp
      (ContinuousLinearMap.inl ℝ E C(Icc a b, E)) = -ContinuousLinearMap.const ℝ (Icc a b) := by
    ext x t
    simp
  have hzero (u : G) (hu : u ∈ s) : picardFunctional t₀ f (q u, z u) = 0 :=
    (picardFunctional_eq_zero_iff t₀ hf.continuousOn (hz u hu).1 (q u)).2
      ⟨(hz u hu).2.1, (hz u hu).2.2⟩
  have h := HasFDerivWithinAt.of_comp_prodMk_eq hΦ
    (hinr ▸ isInvertible_one_sub_volterraCLM_comp_clmApplyL t₀ _) hq hcont
    (eventually_nhdsWithin_of_forall fun u hu => ⟨mem_univ _, (hz u hu).1⟩)
    (eventually_nhdsWithin_of_forall fun u hu => (hzero u hu).trans (hzero u₀ hu₀).symm)
  rw [hinr, hinl] at h
  convert h using 1
  ext h t
  simp [linearSolution_apply]

/-- **`C^n` dependence of a family of solutions on parameters**, `1 ≤ n ≤ ∞`, corners included:
if `f` is `C^n` within `K ∩ U`, `K` convex with unique derivatives and `U` open, each `z u`,
`u ∈ s`, solves `z' = f (z)` on the whole interval `Icc a b` with values in `K ∩ U` and
`z u t₀ = q u`, and `q` is `C^n` within `s`, then `u ↦ z u`, valued in `C(Icc a b, E)`, is `C^n`
within `s`. -/
lemma contDiffOn_of_solutions {n : ℕ∞} (hn : 1 ≤ n) (t₀ : Icc a b) (hK : Convex ℝ K)
    (hK' : UniqueDiffOn ℝ K) (hU : IsOpen U) (hf : ContDiffOn ℝ n f (K ∩ U))
    (hz : ∀ u ∈ s, range (z u) ⊆ K ∩ U ∧ z u t₀ = q u ∧ ∀ t : Icc a b, HasDerivWithinAt
      (fun τ => z u (projIcc a b (le_trans t₀.2.1 t₀.2.2) τ)) (f (z u t)) (Icc a b) t)
    (hq : ContDiffOn ℝ n q s) : ContDiffOn ℝ n z s := by
  have hn' : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hf1 : ContDiffOn ℝ 1 f (K ∩ U) := hf.of_le hn'
  refine contDiffOn_iff_forall_nat_le.2 fun m hm => ?_
  induction m with
  | zero =>
    exact contDiffOn_zero.2 fun u hu => (hasFDerivWithinAt_of_solutions t₀ hK hK' hU hf1 hz
      ((hq.differentiableOn (zero_lt_one.trans_le hn').ne' u hu).hasFDerivWithinAt)
      hu).continuousWithinAt
  | succ m ih =>
    have hm' : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast hm
    have ih' : ContDiffOn ℝ m z s := ih (le_trans (by exact_mod_cast Nat.le_succ m) hm)
    have hDf : ContDiffOn ℝ m (fderivWithin ℝ f K) (K ∩ U) :=
      ((hf.of_le hm').fderivWithin (hK'.inter hU) (by push_cast; exact le_rfl)).congr
        fun y hy => (fderivWithin_inter (hU.mem_nhds hy.2)).symm
    have hN : ContDiffOn ℝ m (fun u => nemytskii (fderivWithin ℝ f K) (z u)) s :=
      (contDiffOn_nemytskii (by simp) hK hK' hU hDf).comp ih' fun u hu => (hz u hu).1
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_hasFDerivWithinAt (by simp)).2 fun u hu => ?_
    obtain ⟨v, hv, -, q', hq', hq'm⟩ :=
      (contDiffOn_succ_iff_hasFDerivWithinAt (n := (m : WithTop ℕ∞)) (by simp)).1
        (by rw [← Nat.cast_succ]; exact hq.of_le hm') u hu
    rw [insert_eq_of_mem hu] at hv ⊢
    refine ⟨v ∩ s, inter_mem hv self_mem_nhdsWithin, fun h => absurd h (by simp),
      fun u' => (linearSolution t₀ (nemytskii (fderivWithin ℝ f K) (z u'))).comp (q' u'),
      fun u' hu' => ?_, ?_⟩
    · exact hasFDerivWithinAt_of_solutions (s := v ∩ s) t₀ hK hK' hU hf1
        (fun u'' hu'' => hz u'' hu''.2) ((hq' u' hu'.1).mono inter_subset_left) hu'
    · exact ((contDiff_linearSolution t₀).comp_contDiffOn (hN.mono inter_subset_right)).clm_comp
        (hq'm.mono inter_subset_left)

/-- **`C^n` dependence of a family of solutions on parameters at a point**, `1 ≤ n ≤ ∞`, corners
included: the form of `ODE.contDiffOn_of_solutions` at `u₀ ∈ s`, the solutions being given for
the parameters of `s` near `u₀` and `q` being `C^n` within `s` at `u₀`. -/
lemma contDiffWithinAt_of_solutions {n : ℕ∞} (hn : 1 ≤ n) (t₀ : Icc a b) (hK : Convex ℝ K)
    (hK' : UniqueDiffOn ℝ K) (hU : IsOpen U) (hf : ContDiffOn ℝ n f (K ∩ U)) (hu₀ : u₀ ∈ s)
    (hz : ∀ᶠ u in 𝓝[s] u₀, range (z u) ⊆ K ∩ U ∧ z u t₀ = q u ∧ ∀ t : Icc a b, HasDerivWithinAt
      (fun τ => z u (projIcc a b (le_trans t₀.2.1 t₀.2.2) τ)) (f (z u t)) (Icc a b) t)
    (hq : ContDiffWithinAt ℝ n q s u₀) : ContDiffWithinAt ℝ n z s u₀ := by
  obtain ⟨V, hV, hVz⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hz
  refine contDiffWithinAt_iff_forall_nat_le.2 fun m hm => ?_
  -- the order `max m 1 ≤ n` on a neighbourhood
  have hm1 : ((max m 1 : ℕ) : ℕ∞) ≤ n := by
    rcases le_total m 1 with h | h
    · rw [max_eq_right h]; exact_mod_cast hn
    · rwa [max_eq_left h]
  obtain ⟨O, hO, hu₀O, hqO⟩ := (hq.of_le (m := ((max m 1 : ℕ) : WithTop ℕ∞))
    (by exact_mod_cast hm1)).contDiffOn' le_rfl
    fun h => absurd h (by exact_mod_cast ENat.natCast_ne_top (max m 1))
  have hs' : s ∩ (O ∩ V) ∈ 𝓝[s] u₀ :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (inter_mem (hO.mem_nhds hu₀O) hV))
  have h := contDiffOn_of_solutions (n := (max m 1 : ℕ)) (s := s ∩ (O ∩ V))
    (by exact_mod_cast le_max_right m 1) t₀ hK hK' hU (hf.of_le (by exact_mod_cast hm1))
    (fun u hu => hVz ⟨hu.2.2, hu.1⟩)
    (hqO.mono fun u hu => ⟨mem_insert_of_mem _ hu.1, hu.2.1⟩) u₀ ⟨hu₀, hu₀O, mem_of_mem_nhds hV⟩
  exact (h.mono_of_mem_nhdsWithin hs').of_le (by exact_mod_cast le_max_left m 1)

/-- **`C^n` dependence of solution curves on parameters at a fixed time**, `1 ≤ n ≤ ∞`, corners
included: the form of `ODE.contDiffWithinAt_of_solutions` for curves `w u : ℝ → E` solving
`w' = f (w)` on `Icc a b` with values in `K ∩ U` and `w u t₀ = q u`. -/
lemma contDiffWithinAt_apply_of_hasDerivWithinAt {n : ℕ∞} (hn : 1 ≤ n) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hK : Convex ℝ K) (hK' : UniqueDiffOn ℝ K) (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f (K ∩ U)) (hu₀ : u₀ ∈ s) {w : G → ℝ → E}
    (hw : ∀ᶠ u in 𝓝[s] u₀, w u t₀ = q u ∧
      ∀ t ∈ Icc a b, w u t ∈ K ∩ U ∧ HasDerivWithinAt (w u) (f (w u t)) (Icc a b) t)
    (hq : ContDiffWithinAt ℝ n q s u₀) {t : ℝ} (ht : t ∈ Icc a b) :
    ContDiffWithinAt ℝ n (fun u => w u t) s u₀ := by
  classical
  set z : G → C(Icc a b, E) := fun u =>
    if h : ContinuousOn (w u) (Icc a b) then ⟨(Icc a b).domRestrict (w u), h.domRestrict⟩ else 0
  have hzw {u : G} (hu : ∀ t ∈ Icc a b, w u t ∈ K ∩ U ∧
      HasDerivWithinAt (w u) (f (w u t)) (Icc a b) t) (τ : Icc a b) : z u τ = w u τ := by
    have hc : ContinuousOn (w u) (Icc a b) := fun t ht => (hu t ht).2.continuousWithinAt
    simp [z, hc]
  have hz : ∀ᶠ u in 𝓝[s] u₀, range (z u) ⊆ K ∩ U ∧ z u ⟨t₀, ht₀⟩ = q u ∧
      ∀ τ : Icc a b, HasDerivWithinAt
        (fun σ => z u (projIcc a b (le_trans ht₀.1 ht₀.2) σ)) (f (z u τ)) (Icc a b) τ := by
    filter_upwards [hw] with u hu'
    obtain ⟨hu0, hu⟩ := hu'
    refine ⟨?_, by rw [hzw hu, hu0], fun τ => ?_⟩
    · rintro _ ⟨τ, rfl⟩
      rw [hzw hu]
      exact (hu τ τ.2).1
    · rw [hzw hu]
      exact (hu τ τ.2).2.congr (fun σ hσ => by rw [hzw hu, projIcc_of_mem _ hσ])
        (by rw [hzw hu, projIcc_val])
  have h := (ContinuousMap.evalCLM ℝ (⟨t, ht⟩ : Icc a b) :
    C(Icc a b, E) →L[ℝ] E).contDiff.comp_contDiffWithinAt
    (contDiffWithinAt_of_solutions hn ⟨t₀, ht₀⟩ hK hK' hU hf hu₀ hz hq)
  refine h.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hw] with u hu
    exact (hzw hu.2 ⟨t, ht⟩).symm
  · exact (hzw (hw.self_of_nhdsWithin hu₀).2 ⟨t, ht⟩).symm

/-- **The variational equation**, for curves: let `f` be `C¹` within `K ∩ U`, `K` convex with
unique derivatives and `U` open, and let the curves `w u`, `u ∈ s`, solve `w' = f (w)` on
`Icc a b` with values in `K ∩ U` and `w u t₀ = q u`. If `q` has derivative `q'` at `u₀ ∈ s`
within `s`, then `u ↦ w u t` has a derivative `Z t` at `u₀` within `s` for every `t ∈ Icc a b`,
and for every direction `h`, `Z · h` solves the variational equation
`Z' = fderivWithin ℝ f K (w u₀ t) Z` with `Z t₀ h = q' h`. -/
lemma exists_hasFDerivWithinAt_apply_of_hasDerivWithinAt {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hK : Convex ℝ K) (hK' : UniqueDiffOn ℝ K) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f (K ∩ U))
    {w : G → ℝ → E} (hw : ∀ u ∈ s, w u t₀ = q u ∧
      ∀ t ∈ Icc a b, w u t ∈ K ∩ U ∧ HasDerivWithinAt (w u) (f (w u t)) (Icc a b) t)
    {q' : G →L[ℝ] E} (hq : HasFDerivWithinAt q q' s u₀) (hu₀ : u₀ ∈ s) :
    ∃ Z : ℝ → G →L[ℝ] E, (∀ t ∈ Icc a b, HasFDerivWithinAt (fun u => w u t) (Z t) s u₀) ∧
      (∀ h, Z t₀ h = q' h) ∧ ∀ h, ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun τ => Z τ h) (fderivWithin ℝ f K (w u₀ t) (Z t h)) (Icc a b) t := by
  classical
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set z : G → C(Icc a b, E) := fun u =>
    if h : ContinuousOn (w u) (Icc a b) then ⟨(Icc a b).domRestrict (w u), h.domRestrict⟩ else 0
  have hzw {u : G} (hu : u ∈ s) (τ : Icc a b) : z u τ = w u τ := by
    have hc : ContinuousOn (w u) (Icc a b) := fun t ht => ((hw u hu).2 t ht).2.continuousWithinAt
    simp [z, hc]
  have hz : ∀ u ∈ s, range (z u) ⊆ K ∩ U ∧ z u ⟨t₀, ht₀⟩ = q u ∧
      ∀ τ : Icc a b, HasDerivWithinAt
        (fun σ => z u (projIcc a b (le_trans ht₀.1 ht₀.2) σ)) (f (z u τ)) (Icc a b) τ := by
    intro u hu
    obtain ⟨hu0, hu'⟩ := hw u hu
    refine ⟨?_, by rw [hzw hu, hu0], fun τ => ?_⟩
    · rintro _ ⟨τ, rfl⟩
      rw [hzw hu]
      exact (hu' τ τ.2).1
    · rw [hzw hu]
      exact (hu' τ τ.2).2.congr (fun σ hσ => by rw [hzw hu, projIcc_of_mem _ hσ])
        (by rw [hzw hu, projIcc_val])
  set D := (linearSolution ⟨t₀, ht₀⟩ (nemytskii (fderivWithin ℝ f K) (z u₀))).comp q'
  have hD := hasFDerivWithinAt_of_solutions ⟨t₀, ht₀⟩ hK hK' hU hf hz hq hu₀
  refine ⟨fun τ => (ContinuousMap.evalCLM ℝ (projIcc a b hab τ)).comp D, fun t ht => ?_,
    fun h => ?_, fun h t ht => ?_⟩
  · refine HasFDerivWithinAt.congr' ((ContinuousMap.evalCLM ℝ (projIcc a b hab t) :
      C(Icc a b, E) →L[ℝ] E).hasFDerivAt.comp_hasFDerivWithinAt u₀ hD) (fun u hu => ?_) hu₀
    rw [Function.comp_apply, ContinuousMap.evalCLM_apply, projIcc_of_mem hab ht, hzw hu]
  · simp [D, projIcc_of_mem hab ht₀]
  · have h1 := hasDerivWithinAt_linearSolution ⟨t₀, ht₀⟩
      (nemytskii (fderivWithin ℝ f K) (z u₀)) (q' h) ht
    have hfc : ContinuousOn (fderivWithin ℝ f K) (K ∩ U) :=
      (hf.continuousOn_fderivWithin (hK'.inter hU) le_rfl).congr fun y hy =>
        (fderivWithin_inter (hU.mem_nhds hy.2)).symm
    rw [nemytskii_apply_of_range_subset hfc (hz u₀ hu₀).1, hzw hu₀] at h1
    simpa [D, projIcc_of_mem hab ht] using h1

/-- **`C^n` dependence on parameters for a time-dependent equation**, `1 ≤ n ≤ ∞`, corners
included: if `f` is `C^n` in `(t, x)` within `Icc a b ×ˢ (K ∩ U)`, `K` convex with unique
derivatives and `U` open, the curves `w u`, `u ∈ s` near `u₀ ∈ s`, solve `w' = f t (w)` on
`Icc a b` with values in `K ∩ U` and `w u t₀ = q u`, and `q` is `C^n` within `s` at `u₀`, then so
is `u ↦ w u t` for every `t ∈ Icc a b`. The time is a coordinate of the suspended autonomous
equation on `ℝ × E`. -/
lemma contDiffWithinAt_apply_of_hasDerivWithinAt_of_time {n : ℕ∞} (hn : 1 ≤ n) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hK : Convex ℝ K) (hK' : UniqueDiffOn ℝ K) (hU : IsOpen U)
    {f : ℝ → E → E} (hf : ContDiffOn ℝ n (uncurry f) (Icc a b ×ˢ (K ∩ U))) (hu₀ : u₀ ∈ s)
    {w : G → ℝ → E} (hw : ∀ᶠ u in 𝓝[s] u₀, w u t₀ = q u ∧
      ∀ t ∈ Icc a b, w u t ∈ K ∩ U ∧ HasDerivWithinAt (w u) (f t (w u t)) (Icc a b) t)
    (hq : ContDiffWithinAt ℝ n q s u₀) {t : ℝ} (ht : t ∈ Icc a b) :
    ContDiffWithinAt ℝ n (fun u => w u t) s u₀ := by
  rcases (ht₀.1.trans ht₀.2).eq_or_lt with hab | hab
  · -- a degenerate interval: `t = t₀`
    have htt : t = t₀ := by linarith [ht.1, ht.2, ht₀.1, ht₀.2]
    subst htt
    exact hq.congr_of_eventuallyEq (hw.mono fun u hu => hu.1) (hw.self_of_nhdsWithin hu₀).1
  · have h := contDiffWithinAt_apply_of_hasDerivWithinAt (f := fun p : ℝ × E => (1, f p.1 p.2))
      (K := Icc a b ×ˢ K) (U := univ ×ˢ U) (q := fun u => (t₀, q u))
      (w := fun u τ => (τ, w u τ)) hn ht₀ ((convex_Icc a b).prod hK)
      ((uniqueDiffOn_Icc hab).prod hK') (isOpen_univ.prod hU)
      (by
        rw [prod_inter_prod, inter_univ]
        exact contDiffOn_const.prodMk hf)
      hu₀ (hw.mono fun u hu => ⟨by rw [hu.1], fun τ hτ =>
        ⟨⟨⟨hτ, (hu.2 τ hτ).1.1⟩, mem_univ _, (hu.2 τ hτ).1.2⟩,
          (hasDerivWithinAt_id τ _).prodMk (hu.2 τ hτ).2⟩⟩)
      (contDiffWithinAt_const.prodMk hq) ht
    exact h.snd

end Dependence

end ODE
