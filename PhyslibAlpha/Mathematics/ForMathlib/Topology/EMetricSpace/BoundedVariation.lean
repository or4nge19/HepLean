/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Real

/-!
# Comparison and covering bounds for the variation

## i. Overview

Three bounds for `eVariationOn` that compare a function with another one, or an interval with a
finite cover by intervals.

## ii. Key results

* `eVariationOn.le_mul_of_edist_le`: if `f` moves at most `A` times as much as `g` between any two
  points of `s`, its variation on `s` is at most `A` times that of `g`.
* `eVariationOn.Icc_le_sum_of_subset`: the variation on `[a, b]` is at most the sum of the
  variations on finitely many closed intervals covering `[a, b]`.
* `eVariationOn.Icc_le_ofReal_sub`: if `dist (f s) (f t) ≤ g t - g s` for `s ≤ t` in `[a, b]`, the
  variation of `f` on `[a, b]` is at most `g b - g a`.

## iii. Table of contents

- A. Comparison and covering bounds for the variation

## iv. References

* `Mathlib.Topology.EMetricSpace.BoundedVariation`
* `Mathlib.Topology.Order.Real`
-/

/-!
## A. Comparison and covering bounds for the variation
-/

public section

open Set
open scoped ENNReal

namespace eVariationOn

variable {α : Type*} [LinearOrder α] {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]

/-- If `f` moves at most `A` times as much as `g` between any two points of `s`, the variation of
`f` on `s` is at most `A` times that of `g`. -/
lemma le_mul_of_edist_le {f : α → E} {g : α → F} {s : Set α} {A : ℝ≥0∞}
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) ≤ A * edist (g x) (g y)) :
    eVariationOn f s ≤ A * eVariationOn g s := by
  refine iSup_le fun ⟨n, ⟨u, hu, us⟩⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, A * edist (g (u (i + 1))) (g (u i)) :=
        Finset.sum_le_sum fun i _ ↦ h _ (us _) _ (us _)
    _ = A * ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := by rw [Finset.mul_sum]
    _ ≤ A * eVariationOn g s := by grw [eVariationOn.sum_le hu us]

/-- If `f` moves at most as much as `g` between any two points of `s`, its variation on `s` is at
most that of `g`. -/
lemma le_of_edist_le {f : α → E} {g : α → F} {s : Set α}
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) ≤ edist (g x) (g y)) :
    eVariationOn f s ≤ eVariationOn g s := by
  simpa using le_mul_of_edist_le (A := 1) (by simpa using h)

/-- The variation on `[a, b]` is at most the sum of the variations on finitely many closed intervals
that cover `[a, b]`. -/
lemma Icc_le_sum_of_subset {f : ℝ → E} {ι : Type*} (t : Finset ι) (l r : ι → ℝ) {a b : ℝ}
    (h : Icc a b ⊆ ⋃ i ∈ t, Icc (l i) (r i)) :
    eVariationOn f (Icc a b) ≤ ∑ i ∈ t, eVariationOn f (Icc (l i) (r i)) := by
  classical
  induction t using Finset.strongInduction generalizing a with
  | H t ih =>
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty (not_le.2 hba), eVariationOn.subsingleton f subsingleton_empty]
    exact zero_le
  obtain ⟨i, hi, hai⟩ := mem_iUnion₂.1 (h ⟨le_rfl, hab⟩)
  rcases le_or_gt b (r i) with hbr | hrb
  · exact (eVariationOn.mono f (Icc_subset_Icc hai.1 hbr)).trans
      (Finset.single_le_sum (f := fun j ↦ eVariationOn f (Icc (l j) (r j)))
        (fun j _ ↦ zero_le) hi)
  have hsub : Icc (r i) b ⊆ ⋃ j ∈ t.erase i, Icc (l j) (r j) := by
    have hcl : IsClosed (⋃ j ∈ t.erase i, Icc (l j) (r j)) :=
      isClosed_biUnion_finset fun j _ ↦ isClosed_Icc
    rw [← closure_Ioc hrb.ne]
    refine closure_minimal (fun x hx ↦ ?_) hcl
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (h ⟨hai.2.trans hx.1.le, hx.2⟩)
    refine mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨?_, hj⟩, hxj⟩
    rintro rfl
    exact (lt_irrefl _ (hx.1.trans_le hxj.2))
  have hsplit := eVariationOn.Icc_add_Icc f (s := univ) hai.2 hrb.le (mem_univ _)
  simp only [univ_inter] at hsplit
  rw [← hsplit, ← Finset.add_sum_erase t _ hi]
  exact add_le_add (eVariationOn.mono f (Icc_subset_Icc_left hai.1))
    (ih _ (Finset.erase_ssubset hi) hsub)

/-- If `dist (f s) (f t) ≤ g t - g s` whenever `s ≤ t` in `[a, b]`, the variation of `f` on `[a, b]`
is at most `g b - g a`. -/
lemma Icc_le_ofReal_sub {E : Type*} [PseudoMetricSpace E] {f : ℝ → E} {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → dist (f s) (f t) ≤ g t - g s) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (g b - g a) := by
  have hmono : MonotoneOn g (Icc a b) := fun s hs t ht hst ↦
    sub_nonneg.1 (dist_nonneg.trans (h s hs t ht hst))
  have hfg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, edist (f x) (f y) ≤ edist (g x) (g y) := by
    intro x hx y hy
    rw [edist_dist, edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono hx hy hxy))]
      exact h x hx y hy hxy
    · rw [abs_of_nonneg (sub_nonneg.2 (hmono hy hx hyx)), dist_comm]
      exact h y hy x hx hyx
  calc eVariationOn f (Icc a b) ≤ eVariationOn g (Icc a b) := le_of_edist_le hfg
    _ = ENNReal.ofReal (g b - g a) := by
      simpa using hmono.eVariationOn_eq (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)

end eVariationOn
