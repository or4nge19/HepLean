/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import PhyslibAlpha.Mathematics.ForMathlib.Logic.Equiv.Fin.Basic

/-!
# Symmetry of the iterated derivatives of a `C^n` map

If `f` is `C^n` at `x` and `minSmoothness 𝕜 j ≤ n` (`j ≤ n` over `ℝ` or `ℂ`, `n = ω` over other
fields), then `iteratedFDeriv 𝕜 j f x` is symmetric.

## i. Overview

This contains Mathlib's two cases: analytic
maps over any field (`ContDiffAt.domDomCongr_iteratedFDeriv`) and `j = 2`
(`ContDiffAt.isSymmSndFDerivAt`, with the same hypothesis `minSmoothness 𝕜 2 ≤ n`). Derivatives
within a set are symmetric at the points of `closure (interior s)`.

**Implementation notes**

The induction on the order replaces `F` by `E →L[𝕜] F`, so it runs in
`iteratedFDeriv_comp_swap_aux` with `F : Type (max u v)`, as in
`contDiffOn_convolution_right_with_param_aux`; the two `_aux` theorems are the only statements
with named universes. Transpositions generate the symmetric group, and a transposition of two
slots is either one avoiding the last slot (the induction hypothesis for `fderiv f`) or the last
two slots (`ContDiffAt.isSymmSndFDerivAt` applied under `D^j`). Over other fields the hypothesis
forces `n = ω` (`eq_omega_of_minSmoothness_le`, from the public lemmas on `minSmoothness`), where
Mathlib's analytic statement applies.

## ii. Key results

* `ContDiffAt.iteratedFDeriv_comp_perm_of_le`: `D^j f(x) (v ∘ σ) = D^j f(x) v`.
* `eq_omega_of_minSmoothness_le`: off `ℝ` and `ℂ`, `minSmoothness 𝕜 j ≤ n` forces `n = ω`.
* `ContDiffAt.domDomCongr_iteratedFDeriv_of_le`: the same, as an equality of maps.
* `ContDiffOn.domDomCongr_iteratedFDerivWithin_of_le` and its `ContDiffWithinAt` version, at
  points of `closure (interior s)`.

## iii. Table of contents

- A. Symmetry of the iterated derivatives of a `C^n` map

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 2.4.1.
-/

/-!
## A. Symmetry of the iterated derivatives of a `C^n` map
-/

public section

open Filter
open scoped Topology ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section Order2

variable [IsRCLikeNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}

/-- The values of `Dʲ(D²f)` at `x` are symmetric bilinear maps when `f` is `C²` at `x`. -/
lemma ContDiffAt.iteratedFDeriv_fderiv_fderiv_apply_symm (hf : ContDiffAt 𝕜 2 f x) {j : ℕ}
    (u : Fin j → E) (a b : E) :
    iteratedFDeriv 𝕜 j (fun y => fderiv 𝕜 (fun z => fderiv 𝕜 f z) y) x u a b =
      iteratedFDeriv 𝕜 j (fun y => fderiv 𝕜 (fun z => fderiv 𝕜 f z) y) x u b a := by
  -- `D²f` agrees near `x` with its composite with the flip isometry `Φ`, and `Dʲ` commutes with
  -- post-composition by `Φ` without any differentiability assumption on `D²f`.
  set Φ : (E →L[𝕜] E →L[𝕜] F) ≃L[𝕜] (E →L[𝕜] E →L[𝕜] F) :=
    (ContinuousLinearMap.flipₗᵢ 𝕜 E E F).toContinuousLinearEquiv with hΦ
  have hev : (fun y => fderiv 𝕜 (fun z => fderiv 𝕜 f z) y) =ᶠ[𝓝 x]
      ⇑Φ ∘ fun y => fderiv 𝕜 (fun z => fderiv 𝕜 f z) y := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact ContinuousLinearMap.ext fun p => ContinuousLinearMap.ext fun q =>
      hy.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) p q
  have h1 : iteratedFDeriv 𝕜 j (fun y => fderiv 𝕜 (fun z => fderiv 𝕜 f z) y) x =
      (Φ : (E →L[𝕜] E →L[𝕜] F) →L[𝕜] E →L[𝕜] E →L[𝕜] F).compContinuousMultilinearMap
        (iteratedFDeriv 𝕜 j (fun y => fderiv 𝕜 (fun z => fderiv 𝕜 f z) y) x) := by
    conv_lhs => rw [(hev.iteratedFDeriv (𝕜 := 𝕜) j).eq_of_nhds]
    exact ContinuousLinearEquiv.iteratedFDeriv_comp_left (𝕜 := 𝕜) (E := E)
      (F := E →L[𝕜] E →L[𝕜] F) (G := E →L[𝕜] E →L[𝕜] F) (g := Φ)
      (f := fun y => fderiv 𝕜 (fun z => fderiv 𝕜 f z) y) (x := x) (i := j)
  conv_lhs => rw [h1]
  simp [hΦ]

/-- Swapping the last two arguments of `iteratedFDeriv 𝕜 (j + 2) f x` changes nothing when `f` is
`C²` at `x`. -/
lemma ContDiffAt.iteratedFDeriv_comp_swap_last (hf : ContDiffAt 𝕜 2 f x) {j : ℕ}
    (w : Fin (j + 2) → E) :
    iteratedFDeriv 𝕜 (j + 2) f x (w ∘ Equiv.swap (Fin.last j).castSucc (Fin.last (j + 1))) =
      iteratedFDeriv 𝕜 (j + 2) f x w := by
  simp only [iteratedFDeriv_succ_apply_right, Fin.init_init_comp_swap_castSucc_last,
    Fin.init_comp_swap_castSucc_last_apply_last, Function.comp_apply, Equiv.swap_apply_right]
  exact hf.iteratedFDeriv_fderiv_fderiv_apply_symm _ _ _

end Order2

section Carrier

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Transpositions only, over `IsRCLikeNormedField`, with `F : Type (max u v)`: the induction on
the order replaces `F` by `E →L[𝕜] F`, which stays in this universe family. Use
`ContDiffAt.iteratedFDeriv_comp_perm_of_le` instead. -/
lemma iteratedFDeriv_comp_swap_aux [IsRCLikeNormedField 𝕜] :
    ∀ (j : ℕ) {F : Type (max u v)} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
      {f : E → F} {x : E}, ContDiffAt 𝕜 j f x → ∀ (a b : Fin j) (v : Fin j → E),
      iteratedFDeriv 𝕜 j f x (v ∘ Equiv.swap a b) = iteratedFDeriv 𝕜 j f x v := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => intro F _ _ f x _ a; exact a.elim0
  | one =>
    intro F _ _ f x _ a b v
    rw [Subsingleton.elim (Equiv.swap a b) (Equiv.refl (Fin 1))]
    simp
  | more j _ ih =>
    intro F _ _ f x hf a b v
    -- Transpositions avoiding the last slot peel once to the induction hypothesis for `fderiv`;
    -- the last two slots are `ContDiffAt.iteratedFDeriv_comp_swap_last`.
    refine Fin.apply_comp_swap_of_invariant (fun c d hc hd w => ?_)
      (hf.of_le (by exact_mod_cast Nat.le_add_left 2 j)).iteratedFDeriv_comp_swap_last a b v
    rw [iteratedFDeriv_succ_apply_right (m := w ∘ Equiv.swap c d),
      iteratedFDeriv_succ_apply_right (m := w), ← Fin.castSucc_castPred c hc,
      ← Fin.castSucc_castPred d hd, Fin.comp_swap_castSucc_apply_last,
      Fin.init_comp_swap_castSucc, ih (hf.fderiv_right (by exact_mod_cast le_rfl) :
        ContDiffAt 𝕜 (j + 1 : ℕ) (fun y => fderiv 𝕜 f y) x)]

/-- Version of `ContDiffAt.iteratedFDeriv_comp_perm_of_le` with `E : Type u`, to name the universe
of the transport to `iteratedFDeriv_comp_swap_aux`. Use
`ContDiffAt.iteratedFDeriv_comp_perm_of_le` instead. -/
lemma iteratedFDeriv_comp_perm_aux [IsRCLikeNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : E → F} {x : E} {j : ℕ} (hf : ContDiffAt 𝕜 j f x)
    (σ : Equiv.Perm (Fin j)) (v : Fin j → E) :
    iteratedFDeriv 𝕜 j f x (v ∘ σ) = iteratedFDeriv 𝕜 j f x v := by
  -- Move `F` into the carrier's universe family, then induct on `σ` by transpositions.
  set g : F ≃L[𝕜] ULift.{u} F := ContinuousLinearEquiv.ulift.symm
  have hgf : ContDiffAt 𝕜 j (⇑g ∘ f) x :=
    (g : F →L[𝕜] ULift.{u} F).contDiff.comp_contDiffAt x hf
  have h : iteratedFDeriv 𝕜 j (⇑g ∘ f) x (v ∘ σ) = iteratedFDeriv 𝕜 j (⇑g ∘ f) x v := by
    induction σ using Equiv.Perm.swap_induction_on generalizing v with
    | one => simp
    | swap_mul τ a b _ ihτ =>
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ihτ,
        iteratedFDeriv_comp_swap_aux j hgf a b v]
  rw [g.iteratedFDeriv_comp_left] at h
  exact g.injective h

end Carrier

section Public

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E} {x : E}
  {n : ℕ∞ω} {j : ℕ}

variable (𝕜) in
/-- Off `ℝ` and `ℂ`, `minSmoothness 𝕜 j ≤ n` forces `n = ω`. -/
lemma eq_omega_of_minSmoothness_le (h𝕜 : ¬ IsRCLikeNormedField 𝕜)
    (hj : minSmoothness 𝕜 j ≤ n) : n = ω := by
  have hω : ∀ a : ℕ∞ω, a + ∞ = ω → a = ω := fun a ha ↦ by
    induction a using WithTop.recTopCoe with
    | top => rfl
    | coe b => exact absurd ha (by rw [← WithTop.coe_add, add_top]; exact WithTop.coe_ne_top)
  have hinf : minSmoothness 𝕜 ∞ = ω := by
    have h1 : minSmoothness 𝕜 ∞ ≠ ∞ := fun h ↦ h𝕜 (minSmoothness_eq_infty.1 h).2
    induction h : minSmoothness 𝕜 ∞ using WithTop.recTopCoe with
    | top => rfl
    | coe b =>
      have h2 : ∞ ≤ minSmoothness 𝕜 ∞ := le_minSmoothness
      rw [h] at h1 h2
      exact absurd (congrArg WithTop.some (top_le_iff.1 (WithTop.coe_le_coe.1 h2))) h1
  have hjω : minSmoothness 𝕜 j = ω := hω _ (by
    rw [← minSmoothness_add, ← hinf]
    congr 1)
  exact top_le_iff.1 (hjω ▸ hj)

/-- If `f` is `C^n` at `x` and `minSmoothness 𝕜 j ≤ n` (that is, `j ≤ n` over `ℝ` or `ℂ`, and
`n = ω` otherwise), then `iteratedFDeriv 𝕜 j f x` is invariant under permuting its arguments. This
is Mathlib's `ContDiffAt.iteratedFDeriv_comp_perm` for `n = ω`, and
`ContDiffAt.isSymmSndFDerivAt` for `j = 2`. -/
lemma ContDiffAt.iteratedFDeriv_comp_perm_of_le (hf : ContDiffAt 𝕜 n f x)
    (hj : minSmoothness 𝕜 j ≤ n) (σ : Equiv.Perm (Fin j)) (v : Fin j → E) :
    iteratedFDeriv 𝕜 j f x (v ∘ σ) = iteratedFDeriv 𝕜 j f x v := by
  by_cases h𝕜 : IsRCLikeNormedField 𝕜
  · rw [minSmoothness_of_isRCLikeNormedField] at hj
    exact iteratedFDeriv_comp_perm_aux (hf.of_le hj) σ v
  · rw [eq_omega_of_minSmoothness_le 𝕜 h𝕜 hj] at hf
    exact hf.iteratedFDeriv_comp_perm v σ

/-- The `domDomCongr` form of `ContDiffAt.iteratedFDeriv_comp_perm_of_le`. -/
lemma ContDiffAt.domDomCongr_iteratedFDeriv_of_le (hf : ContDiffAt 𝕜 n f x)
    (hj : minSmoothness 𝕜 j ≤ n) (σ : Equiv.Perm (Fin j)) :
    (iteratedFDeriv 𝕜 j f x).domDomCongr σ = iteratedFDeriv 𝕜 j f x :=
  ContinuousMultilinearMap.ext (hf.iteratedFDeriv_comp_perm_of_le hj σ)

/-- At a point of `closure (interior s)`, the derivative within `s` is the limit of derivatives at
interior points, where symmetry holds. -/
lemma ContDiffOn.domDomCongr_iteratedFDerivWithin_of_le (hf : ContDiffOn 𝕜 n f s)
    (hs : UniqueDiffOn 𝕜 s) (hj : minSmoothness 𝕜 j ≤ n) (hx : x ∈ s)
    (hxi : x ∈ closure (interior s)) (σ : Equiv.Perm (Fin j)) :
    (iteratedFDerivWithin 𝕜 j f s x).domDomCongr σ = iteratedFDerivWithin 𝕜 j f s x := by
  have hj' : (j : ℕ∞ω) ≤ n := le_minSmoothness.trans hj
  have hc := (hf.continuousOn_iteratedFDerivWithin hj' hs x hx).mono interior_subset
  have : NeBot (𝓝[interior s] x) := mem_closure_iff_nhdsWithin_neBot.mp hxi
  ext v
  apply tendsto_nhds_unique_of_eventuallyEq
    ((continuous_eval_const (v ∘ σ)).continuousAt.tendsto.comp hc)
    ((continuous_eval_const v).continuousAt.tendsto.comp hc)
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyf := hf.contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset)
  simp only [Function.comp_apply,
    iteratedFDerivWithin_eq_iteratedFDeriv hs (hyf.of_le hj') (interior_subset hy)]
  exact hyf.iteratedFDeriv_comp_perm_of_le hj σ v

/-- The `ContDiffWithinAt` version of `ContDiffOn.domDomCongr_iteratedFDerivWithin_of_le`. -/
lemma ContDiffWithinAt.domDomCongr_iteratedFDerivWithin_of_le (hf : ContDiffWithinAt 𝕜 n f s x)
    (hs : UniqueDiffOn 𝕜 s) (hj : minSmoothness 𝕜 j ≤ n) (hx : x ∈ s)
    (hxi : x ∈ closure (interior s)) (σ : Equiv.Perm (Fin j)) :
    (iteratedFDerivWithin 𝕜 j f s x).domDomCongr σ = iteratedFDerivWithin 𝕜 j f s x := by
  obtain ⟨n', hjn', hn'n, hn'⟩ := exist_minSmoothness_le_ne_infty hj
  obtain ⟨U, hU, hxU, hfU⟩ := (hf.of_le hn'n).contDiffOn' le_rfl (by simp [hn'])
  rw [Set.insert_eq_of_mem hx] at hfU
  simpa only [iteratedFDerivWithin_inter_open hU hxU] using
    hfU.domDomCongr_iteratedFDerivWithin_of_le (hs.inter hU) hjn' ⟨hx, hxU⟩
      (by simpa only [interior_inter, hU.interior_eq] using hU.closure_inter ⟨hxi, hxU⟩) σ

end Public
