/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Arithmetic of `minSmoothness`, and Schwarz along a fibre

`minSmoothness 𝕜 n` is `n` over `ℝ`- or `ℂ`-like fields and `ω` otherwise.

## i. Overview

This file records
the second case (`minSmoothness_of_not_isRCLikeNormedField`) and inequalities at natural orders,
consequences of Mathlib's `minSmoothness_add` and `minSmoothness_of_isRCLikeNormedField`, and two
applications of the symmetry of second derivatives within a set accumulated by its interior, so
that corners are included.

## ii. Key results

* `fderivWithin_fderiv_comp_prodMk_apply_eq`: differentiating an identity along one fibre of
  `s ×ˢ univ`. If `D g (y, w') (c, A w') = D w'` for every `w'`, the fibre derivative `∂_w g`
  moves in the direction `(c, A w)` by `-∂_w g (y, w) ∘ A + D`.
* `hasDerivAt_fderivWithin_apply_of_hasDerivAt`: a time derivative through a space derivative
  within `s`. If `∂_t K (t₀, y) = X y` near `y₀` in `s`, then `t ↦ ∂_y K (t, y₀) w` has derivative
  `D X (y₀) w` at `t₀`.

## iii. Table of contents

- A. Arithmetic of `minSmoothness`, and Schwarz along a fibre

## iv. References

* `Mathlib.Analysis.Calculus.FDeriv.Symmetric`
* `Mathlib.Analysis.Calculus.TangentCone.Prod`
-/

/-!
## A. Arithmetic of `minSmoothness`, and Schwarz along a fibre
-/

@[expose] public section

open Set
open scoped ContDiff

/-- Adding `n` derivatives to the order `m` commutes with `minSmoothness` up to `≤`: Mathlib's
`minSmoothness_add` at natural orders, as an inequality. -/
lemma minSmoothness_nat_add_nat_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (m n : ℕ) :
    minSmoothness 𝕜 m + n ≤ minSmoothness 𝕜 (m + n) :=
  minSmoothness_add.ge

/-- Off `ℝ`- or `ℂ`-like fields `minSmoothness 𝕜 n` is `ω`: the companion of Mathlib's
`minSmoothness_of_isRCLikeNormedField`. -/
lemma minSmoothness_of_not_isRCLikeNormedField {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (h : ¬IsRCLikeNormedField 𝕜) (n : ℕ∞ω) : minSmoothness 𝕜 n = ω := by
  by_contra hn
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hn
  refine h ((minSmoothness_eq_infty (n := n + ∞)).1 ?_).2
  rw [minSmoothness_add, ← hk]
  exact congrArg WithTop.some (add_top k)

/-- `minSmoothness 𝕜 2 + n ≤ minSmoothness 𝕜 (n + 2)`: Mathlib's `minSmoothness_add` at `2` and
`n`, as an inequality. -/
lemma minSmoothness_two_add_nat_le {𝕜 : Type*} [NontriviallyNormedField 𝕜] (n : ℕ) :
    minSmoothness 𝕜 2 + n ≤ minSmoothness 𝕜 (n + 2) := by
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, add_assoc, add_comm, add_left_comm] using
    minSmoothness_nat_add_nat_le (𝕜 := 𝕜) 2 n

/-- Over `ℝ`- or `ℂ`-like fields `minSmoothness 𝕜 k ≤ ∞` at every natural order: a consequence of
Mathlib's `minSmoothness_of_isRCLikeNormedField`. -/
lemma minSmoothness_natCast_le_infty
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] (k : ℕ) :
    minSmoothness 𝕜 k ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact_mod_cast le_top

section Fibre

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Differentiating an identity along one fibre. If `D g (y, w') (c, A w') = D w'` for every
`w'`, then the derivative of the fibre derivative `∂_w g` in the direction `(c, A w)` is
`-∂_w g (y, w) ∘ A + D` (Schwarz within `s ×ˢ univ`, `s` accumulated by its interior at `y`). -/
lemma fderivWithin_fderiv_comp_prodMk_apply_eq {n : ℕ∞ω} {s : Set E} {g : E × F → G}
    {y : E} {w : F} (hg : ContDiffWithinAt 𝕜 n g (s ×ˢ univ) (y, w))
    (hn : minSmoothness 𝕜 2 ≤ n) (hs : UniqueDiffOn 𝕜 s) (hyc : y ∈ closure (interior s))
    (hy : y ∈ s) {c : E} {A : F →L[𝕜] F} {D : F →L[𝕜] G}
    (h : ∀ w' : F, fderivWithin 𝕜 g (s ×ˢ univ) (y, w') (c, A w') = D w') :
    fderivWithin 𝕜 (fun p : E × F ↦ fderiv 𝕜 (fun u : F ↦ g (p.1, u)) p.2) (s ×ˢ univ) (y, w)
        (c, A w) = -(fderiv 𝕜 (fun u : F ↦ g (y, u)) w).comp A + D := by
  have hS : UniqueDiffOn 𝕜 (s ×ˢ (univ : Set F)) := hs.prod uniqueDiffOn_univ
  have hmem : (y, w) ∈ s ×ˢ (univ : Set F) := ⟨hy, mem_univ w⟩
  have h2 : ContDiffWithinAt 𝕜 2 g (s ×ˢ univ) (y, w) := hg.of_le (le_minSmoothness.trans hn)
  have hD := ((h2.fderivWithin_right hS (m := 1) (by norm_num) hmem).differentiableWithinAt
    one_ne_zero).hasFDerivWithinAt
  refine ContinuousLinearMap.ext fun a ↦ ?_
  have h0 := DFunLike.congr_fun (((hD.comp_hasFDerivAt_of_eq w (hasFDerivAt_prodMk_right y w)
    (Filter.Eventually.of_forall fun u ↦ ⟨hy, mem_univ u⟩) rfl).clm_apply
      ((hasFDerivAt_const c w).prodMk A.hasFDerivAt)).unique
        (D.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall h))) a
  rw [Filter.EventuallyEq.fderivWithin_eq_of_mem
    (f₁ := fun p : E × F ↦ fderiv 𝕜 (fun u : F ↦ g (p.1, u)) p.2)
    (f := fun p ↦ (fderivWithin 𝕜 g (s ×ˢ univ) p).comp (ContinuousLinearMap.inr 𝕜 E F))
    (by
      filter_upwards [self_mem_nhdsWithin, (h2.eventually (by simp)).filter_mono
        (nhdsWithin_mono _ (subset_insert _ _))] with p hp hp2
      exact ((hp2.differentiableWithinAt (by simp)).hasFDerivAt_curry_prod_univ hp.1).fderiv)
    hmem, HasFDerivWithinAt.fderivWithin
    (f := fun p ↦ (fderivWithin 𝕜 g (s ×ˢ univ) p).comp (ContinuousLinearMap.inr 𝕜 E F))
    (((ContinuousLinearMap.compL 𝕜 F (E × F) G).flip
      (ContinuousLinearMap.inr 𝕜 E F)).hasFDerivAt.comp_hasFDerivWithinAt (y, w) hD)
    (hS _ hmem), ((h2.differentiableWithinAt (by simp)).hasFDerivAt_curry_prod_univ hy).fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply, _root_.neg_apply, _root_.zero_apply,
    ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.compL_apply, Function.comp_apply] at h0 ⊢
  rw [hg.isSymmSndFDerivWithinAt hn hS (by
    rw [interior_prod_eq, interior_univ, closure_prod_eq, closure_univ]
    exact ⟨hyc, mem_univ w⟩) hmem (c, A w) (0, a), ← h0]
  abel

open Filter Topology in
/-- A time derivative through a space derivative. If `K` is `C²` within `univ ×ˢ s` at
`(t₀, y₀)` and `t ↦ K (t, y)` has derivative `X y` at `t₀` for `y` near `y₀` in `s`, with `X`
differentiable within `s` at `y₀`, then `t ↦ ∂_y K (t, y₀) w` has derivative `D X (y₀) w` at `t₀`
(Schwarz within `univ ×ˢ s`, `s` accumulated by its interior at `y₀`). -/
lemma hasDerivAt_fderivWithin_apply_of_hasDerivAt {n : ℕ∞ω} {s : Set E} {K : 𝕜 × E → G}
    {t₀ : 𝕜} {y₀ : E} (hK : ContDiffWithinAt 𝕜 n K (univ ×ˢ s) (t₀, y₀))
    (hn : minSmoothness 𝕜 2 ≤ n) (hs : UniqueDiffOn 𝕜 s) (hyc : y₀ ∈ closure (interior s))
    (hy : y₀ ∈ s) {X : E → G} {X' : E →L[𝕜] G}
    (hX : ∀ᶠ y in 𝓝[s] y₀, HasDerivAt (fun t ↦ K (t, y)) (X y) t₀)
    (hX' : HasFDerivWithinAt X X' s y₀) (w : E) :
    HasDerivAt (fun t ↦ fderivWithin 𝕜 (fun y ↦ K (t, y)) s y₀ w) (X' w) t₀ := by
  have hS : UniqueDiffOn 𝕜 ((univ : Set 𝕜) ×ˢ s) := uniqueDiffOn_univ.prod hs
  have hmem : (t₀, y₀) ∈ (univ : Set 𝕜) ×ˢ s := ⟨mem_univ t₀, hy⟩
  have h2 : ContDiffWithinAt 𝕜 2 K (univ ×ˢ s) (t₀, y₀) := hK.of_le (le_minSmoothness.trans hn)
  have hD := ((h2.fderivWithin_right hS (m := 1) (by norm_num) hmem).differentiableWithinAt
    one_ne_zero).hasFDerivWithinAt
  have hev : ∀ᶠ x in 𝓝[univ ×ˢ s] (t₀, y₀), DifferentiableWithinAt 𝕜 K (univ ×ˢ s) x :=
    ((h2.eventually (by simp)).filter_mono (nhdsWithin_mono _ (subset_insert _ _))).mono
      fun x hx ↦ hx.differentiableWithinAt (by simp)
  have hXG : X =ᶠ[𝓝[s] y₀] fun y ↦ fderivWithin 𝕜 K (univ ×ˢ s) (t₀, y) (1, 0) := by
    filter_upwards [hX, ((Continuous.prodMk_right t₀).continuousWithinAt.tendsto_nhdsWithin
      fun ⦃_⦄ hy ↦ mk_mem_prod (mem_univ t₀) hy).eventually hev,
      self_mem_nhdsWithin] with y hXy hy hys
    exact hXy.unique (((hy.hasFDerivWithinAt.comp_hasFDerivAt_of_eq t₀
      (hasFDerivAt_prodMk_left t₀ y) (Eventually.of_forall fun t ↦ ⟨mem_univ t, hys⟩)
        rfl).hasDerivAt).congr_deriv (by simp))
  refine (((hD.comp_hasFDerivAt_of_eq t₀ (hasFDerivAt_prodMk_left t₀ y₀)
    (Eventually.of_forall fun t ↦ ⟨mem_univ t, hy⟩) rfl).clm_apply
      (hasFDerivAt_const ((0 : 𝕜), w) t₀)).hasDerivAt.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [(hs y₀ hy).eq hX' (((hD.comp y₀ (hasFDerivAt_prodMk_right t₀ y₀).hasFDerivWithinAt
      fun y hy ↦ ⟨mem_univ t₀, hy⟩).clm_apply (hasFDerivWithinAt_const ((1 : 𝕜), (0 : E)) y₀ s)
        ).congr_of_eventuallyEq hXG (hXG.self_of_nhdsWithin hy))]
    simpa using hK.isSymmSndFDerivWithinAt hn hS (by
      rw [interior_prod_eq, interior_univ, closure_prod_eq, closure_univ]
      exact ⟨mem_univ t₀, hyc⟩) hmem (1, 0) (0, w)
  · filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨(Continuous.prodMk_left y₀).tendsto
      t₀, Eventually.of_forall (fun t ↦ ⟨mem_univ t, hy⟩ :
        ∀ t : 𝕜, (t, y₀) ∈ (univ : Set 𝕜) ×ˢ s)⟩).eventually hev] with t ht
    exact congrArg (fun L : E →L[𝕜] G ↦ L w) ((ht.hasFDerivWithinAt.comp y₀
      (hasFDerivAt_prodMk_right t y₀).hasFDerivWithinAt fun y hy ↦ ⟨mem_univ t, hy⟩).fderivWithin
        (hs y₀ hy))

end Fibre
