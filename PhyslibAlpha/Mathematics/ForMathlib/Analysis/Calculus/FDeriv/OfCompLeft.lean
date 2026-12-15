/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# A map carrying a germ onto a germ carries positive tangent cones onto each other

`HasFDerivWithinAt.posTangentConeAt_eq_image`: if `f` has the invertible derivative `f'` within
`s` at `x ∈ s` and `map f (𝓝[s] x) = 𝓝[t] (f x)`, then `f'` carries the positive tangent cone of
`s` at `x` onto that of `t` at `f x`.

## i. Overview

The inclusion `⊇` is
`HasFDerivWithinAt.mapsTo_posTangentConeAt`; for `⊆`, a local inverse of `f` on `s` is continuous
at `f x` by Mathlib's lower bound `HasFDerivWithinAt.isTheta_sub` and differentiable there by the
easy half of the inverse function theorem (`HasFDerivWithinAt.of_local_left_inverse`).

## ii. Key results

* `HasFDerivWithinAt.posTangentConeAt_eq_image`

## iii. Table of contents

- A. A map carrying a germ onto a germ carries positive tangent cones onto each other

## iv. References

* `Mathlib.Analysis.Calculus.FDeriv.OfCompLeft`
-/

/-!
## A. A map carrying a germ onto a germ carries positive tangent cones onto each other
-/

@[expose] public section

open Set Filter Function
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {s : Set E} {t : Set F} {x : E}

/-- A map carrying a germ onto a germ carries positive tangent cones onto each other: if `f`
has the invertible derivative `f'` within `s` at `x ∈ s` and carries the germ of `s` at `x` onto
the germ of `t` at `f x`, then `f'` carries the positive tangent cone of `s` at `x` onto that of
`t` at `f x`. -/
lemma HasFDerivWithinAt.posTangentConeAt_eq_image {f' : E ≃L[ℝ] F}
    (h : HasFDerivWithinAt f (f' : E →L[ℝ] F) s x) (hx : x ∈ s)
    (hst : map f (𝓝[s] x) = 𝓝[t] (f x)) :
    posTangentConeAt t (f x) = f' '' posTangentConeAt s x := by
  refine Subset.antisymm (fun w hw ↦ ?_) ?_
  · obtain ⟨K, hK⟩ := (h.isTheta_sub f'.toHomeomorph.isInducing).isBigO_symm.bound
    have hS : ∀ᶠ z in 𝓝[t] (f x), z ∈ f '' (s ∩ {y | ‖y - x‖ ≤ K * ‖f y - f x‖}) :=
      hst.ge (image_mem_map (inter_mem self_mem_nhdsWithin hK))
    have hg : ∀ᶠ z in 𝓝[t] (f x),
        invFunOn f (s ∩ {y | ‖y - x‖ ≤ K * ‖f y - f x‖}) z ∈
          s ∩ {y | ‖y - x‖ ≤ K * ‖f y - f x‖} ∧
        f (invFunOn f (s ∩ {y | ‖y - x‖ ≤ K * ‖f y - f x‖}) z) = z :=
      hS.mono fun z hz ↦ invFunOn_pos (let ⟨a, ha, haz⟩ := hz; ⟨a, ha, haz⟩)
    have htx : f x ∈ t :=
      (mem_of_mem_nhdsWithin hx (mem_map.1 (hst.le self_mem_nhdsWithin)) : x ∈ f ⁻¹' t)
    have hgx : invFunOn f (s ∩ {y | ‖y - x‖ ≤ K * ‖f y - f x‖}) (f x) = x := by
      obtain ⟨⟨-, hle⟩, heq⟩ := invFunOn_pos (f := f)
        (s := s ∩ {y | ‖y - x‖ ≤ K * ‖f y - f x‖}) (b := f x) ⟨x, ⟨hx, by simp⟩, rfl⟩
      rw [mem_ofPred_eq, heq, sub_self, norm_zero, mul_zero] at hle
      exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)
    have hgt : Tendsto (invFunOn f (s ∩ {y | ‖y - x‖ ≤ K * ‖f y - f x‖})) (𝓝[t] (f x))
        (𝓝[s] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
        (g := fun z ↦ K * ‖z - f x‖) (Eventually.of_forall fun z ↦ norm_nonneg _)
        (hg.mono fun z hz ↦ le_of_le_of_eq hz.1.2 (by rw [hz.2])) ?_),
        hg.mono fun z hz ↦ hz.1.1⟩
      exact ((by fun_prop : Continuous fun z : F ↦ K * ‖z - f x‖).tendsto' (f x) 0
        (by simp)).mono_left nhdsWithin_le_nhds
    have hgd := HasFDerivWithinAt.of_local_left_inverse (by rw [hgx]; exact hgt)
      (by rw [hgx]; exact h) htx (hg.mono fun z hz ↦ hz.2)
    have hw' := hgd.mapsTo_posTangentConeAt (hg.mono fun z hz ↦ hz.1.1) hw
    rw [hgx] at hw'
    exact ⟨f'.symm w, hw', f'.apply_symm_apply w⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact h.mapsTo_posTangentConeAt (mem_map.1 (hst.le self_mem_nhdsWithin)) hv
