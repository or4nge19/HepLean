/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# Variations with prescribed endpoint curves

To glue variations in different charts, prescribe the two endpoint curves exactly.

## i. Overview

Subtract
the affine interpolant of the endpoint values from each of the three coefficient fields,
take the quadratic Taylor polynomial of the residuals and add the moving interpolant.
This works for one-sided derivatives and needs only one derivative in the curve variable.

## ii. Key results

* `ContDiffAt.hasDerivAt_deriv_comp`
* `exists_variation_with_endpoints`

## iii. Table of contents

- A. Variations with prescribed endpoint curves

## iv. References

* `Mathlib.Analysis.Calculus.ContDiff.Deriv`
* `Mathlib.Analysis.Calculus.ContDiff.Operations`
* `Mathlib.Analysis.Calculus.Deriv.Add`
-/

/-!
## A. Variations with prescribed endpoint curves
-/

public section

open Filter Set
open scoped Topology ContDiff

/-- Differentiate the derivative of a composite using two successive curve derivatives.
No continuity of the second curve derivative is required. -/
lemma ContDiffAt.hasDerivAt_deriv_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {x v : 𝕜 → E} {a : E} {r : 𝕜}
    (hf : ContDiffAt 𝕜 2 f (x r)) (hx : ∀ᶠ u in 𝓝 r, HasDerivAt x (v u) u)
    (hv : HasDerivAt v a r) :
    HasDerivAt (deriv (f ∘ x))
      (fderiv 𝕜 (fderiv 𝕜 f) (x r) (v r) (v r) + fderiv 𝕜 f (x r) a) r := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hx₀ := hx.self_of_nhds
  refine ((hd.hasFDerivAt.comp_hasDerivAt r hx₀).clm_apply hv).congr_of_eventuallyEq ?_
  filter_upwards [hx, hx₀.continuousAt.eventually (hf.eventually (by simp))] with u hu hf'
  exact ((hf'.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt u hu).deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Realise the prescribed point, first and second variation fields `x, v, w` with endpoint
curves `L, R`. Each pair records a field and its derivative in the curve parameter `t`.
Differentiating the pairs twice in `r` therefore gives both mixed derivatives, even at
a one-sided endpoint. All six fields are jointly continuous along the central slice. -/
lemma exists_variation_with_endpoints {s : Set ℝ} {a b : ℝ} (hab : a ≠ b)
    (hs : UniqueDiffOn ℝ s) {x v w L R : ℝ → E}
    (hx : ContDiffOn ℝ 1 x s) (hv : ContDiffOn ℝ 1 v s) (hw : ContDiffOn ℝ 1 w s)
    (hL : ContDiffAt ℝ 2 L 0) (hR : ContDiffAt ℝ 2 R 0)
    (hl : L 0 = x a) (hr : R 0 = x b)
    (hl₁ : deriv L 0 = v a) (hr₁ : deriv R 0 = v b)
    (hl₂ : deriv (deriv L) 0 = w a) (hr₂ : deriv (deriv R) 0 = w b) :
    ∃ X V A : ℝ → ℝ → E × E,
      (∀ r, (X r a).1 = L r ∧ (X r b).1 = R r) ∧
      (∀ t, X 0 t = (x t, derivWithin x s t) ∧ V 0 t = (v t, derivWithin v s t) ∧
        A 0 t = (w t, derivWithin w s t)) ∧
      (∀ t, ContDiffAt ℝ 2 (fun r ↦ X r t) 0) ∧
      (∀ᶠ r in 𝓝 (0 : ℝ), ∀ t,
        HasDerivAt (fun u ↦ X u t) (V r t) r ∧ HasDerivAt (fun u ↦ V u t) (A r t) r) ∧
      ∀ F ∈ ({X, V, A} : Set (ℝ → ℝ → E × E)),
        (∀ r, ContDiffOn ℝ 1 (fun t ↦ (F r t).1) s ∧
          ∀ t ∈ s, HasDerivWithinAt (fun z ↦ (F r z).1) (F r t).2 s t) ∧
        ∀ t ∈ s, ContinuousWithinAt (Function.uncurry F) (univ ×ˢ s) (0, t) := by
  let c := (b - a)⁻¹
  let q (t : ℝ) := (t - a) * c
  let J (u z : E) (t : ℝ) := (u + q t • (z - u), c • (z - u))
  let D (f : ℝ → E) (t : ℝ) := (f t, derivWithin f s t) - J (f a) (f b) t
  let X (r t : ℝ) := D x t + r • D v t + (r ^ 2 / 2) • D w t + J (L r) (R r) t
  let V (r t : ℝ) := D v t + r • D w t + J (deriv L r) (deriv R r) t
  let A (r t : ℝ) := D w t + J (deriv (deriv L) r) (deriv (deriv R) r) t
  refine ⟨X, V, A, ?_, ?_, ?_, ?_, ?_⟩
  · have hq : q b = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hab.symm)
    have hq' : q a = 0 := by simp [q]
    intro r
    simp [X, D, J, hq, hq']
  · intro t
    simp [X, V, A, D, hl, hr, hl₁, hr₁, hl₂, hr₂]
  · intro t
    unfold X J
    fun_prop
  · have hJ {f g : ℝ → E} {r : ℝ} {u z : E} (hf : HasDerivAt f u r)
        (hg : HasDerivAt g z r) (t : ℝ) :
        HasDerivAt (fun y ↦ J (f y) (g y) t) (J u z t) r :=
      (hf.add ((hg.sub hf).const_smul (q t))).prodMk ((hg.sub hf).const_smul c)
    filter_upwards [hL.eventually (by simp), hR.eventually (by simp)] with r hLr hRr t
    have h₁ := hJ (hLr.differentiableAt two_ne_zero).hasDerivAt
      (hRr.differentiableAt two_ne_zero).hasDerivAt t
    have h₂ := hJ ((hLr.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
      ((hRr.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt t
    have hq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) r r := by
      convert (hasDerivAt_pow 2 r).div_const 2 using 1
      norm_num
    constructor
    · simpa only [one_smul] using!
        ((((hasDerivAt_id' r).smul_const (D v t)).const_add (D x t)).add
          (hq.smul_const (D w t))).add h₁
    · simpa only [one_smul] using!
        (((hasDerivAt_id' r).smul_const (D w t)).const_add (D v t)).add h₂
  let P (F : ℝ → ℝ → E × E) :=
    (∀ r, ContDiffOn ℝ 1 (fun t ↦ (F r t).1) s ∧
      ∀ t ∈ s, HasDerivWithinAt (fun z ↦ (F r z).1) (F r t).2 s t) ∧
    ∀ t ∈ s, ContinuousWithinAt (Function.uncurry F) (univ ×ˢ s) (0, t)
  have hJ {f g : ℝ → E} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) :
      P (fun r ↦ J (f r) (g r)) := by
    refine ⟨fun r ↦ ⟨by unfold J q; fun_prop, fun t _ ↦ ?_⟩, fun t _ ↦ ?_⟩
    · have hq : HasDerivAt q c t := by
        simpa using! ((hasDerivAt_id' t).sub_const a).mul_const c
      exact ((hq.smul_const (g r - f r)).const_add (f r)).hasDerivWithinAt
    · have hf' : ContinuousAt (fun z : ℝ × ℝ ↦ f z.1) (0, t) :=
        hf.comp (f := Prod.fst) (x := (0, t)) continuousAt_fst
      have hg' : ContinuousAt (fun z : ℝ × ℝ ↦ g z.1) (0, t) :=
        hg.comp (f := Prod.fst) (x := (0, t)) continuousAt_fst
      apply ContinuousAt.continuousWithinAt
      simp only [J, q]
      fun_prop
  have hD {f : ℝ → E} (hf : ContDiffOn ℝ 1 f s) : P (fun _ ↦ D f) := by
    have hj := hJ (continuousAt_const (y := f a)) (continuousAt_const (y := f b))
    refine ⟨fun r ↦ ⟨hf.sub (hj.1 r).1, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
    · exact ((hf.differentiableOn one_ne_zero t ht).hasDerivWithinAt).sub ((hj.1 r).2 t ht)
    · have hc := hf.continuousOn.prodMk (hf.continuousOn_derivWithin hs le_rfl)
      have hm : MapsTo Prod.snd ((univ : Set ℝ) ×ˢ s) s := fun _ hz ↦ hz.2
      exact ((hc.comp continuous_snd.continuousOn hm) (0, t)
        ⟨mem_univ _, ht⟩).sub (hj.2 t ht)
  have add {F G : ℝ → ℝ → E × E} (hf : P F) (hg : P G) :
      P (fun r t ↦ F r t + G r t) :=
    ⟨fun r ↦ ⟨(hf.1 r).1.add (hg.1 r).1, fun t ht ↦
      ((hf.1 r).2 t ht).add ((hg.1 r).2 t ht)⟩, fun t ht ↦ (hf.2 t ht).add (hg.2 t ht)⟩
  have smul {F : ℝ → ℝ → E × E} (hf : P F) {k : ℝ → ℝ} (hk : Continuous k) :
      P (fun r t ↦ k r • F r t) :=
    ⟨fun r ↦ ⟨contDiffOn_const.smul (hf.1 r).1, fun t ht ↦
      ((hf.1 r).2 t ht).const_smul (k r)⟩, fun t ht ↦
        (hk.comp continuous_fst).continuousWithinAt.smul (hf.2 t ht)⟩
  have hL₁ := hL.derivWithin (m := 1) (by norm_num)
  have hR₁ := hR.derivWithin (m := 1) (by norm_num)
  intro F hF
  rcases hF with rfl | rfl | h
  · exact add (add (add (hD hx) (smul (hD hv) continuous_id))
      (smul (hD hw) (k := fun r ↦ r ^ 2 / 2) (by fun_prop)))
        (hJ hL.continuousAt hR.continuousAt)
  · exact add (add (hD hv) (smul (hD hw) continuous_id))
      (hJ hL₁.continuousAt hR₁.continuousAt)
  · obtain rfl : F = A := h
    exact add (hD hw) (hJ (hL₁.derivWithin (m := 0) le_rfl).continuousAt
      (hR₁.derivWithin (m := 0) le_rfl).continuousAt)
