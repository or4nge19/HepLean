/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Uniqueness of invariant measures carried by one orbit

## i. Overview

`MeasureTheory.Measure.exists_ae_eq_const_of_smul` makes a measurable function invariant
  almost everywhere under each group element constant almost everywhere on a transitive set.

## ii. Key results

* `MeasureTheory.Measure.exists_eq_smul_of_transitive` gives uniqueness up to scale for
  σ-finite invariant measures. The proof uses a nonzero s-finite left invariant measure on
  the group and works without a quotient topology or a discrete stabilizer.

## iii. Table of contents

- A. Uniqueness of invariant measures carried by one orbit

## iv. References

* `Mathlib.MeasureTheory.Group.Prod`
* `Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym`
-/

/-!
## A. Uniqueness of invariant measures carried by one orbit
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {G Y : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace Y] [MulAction G Y] [MeasurableSMul₂ G Y]
  (η : Measure G) [SFinite η] [NeZero η] [η.IsMulLeftInvariant]
  {s : Set Y} {μ ν : Measure Y}

/-- A nonzero σ-finite measure determines its scale, even for infinite multipliers. -/
lemma smul_left_injective_of_ne_zero [SigmaFinite ν] (hn : ν ≠ 0) :
    Function.Injective fun c : ℝ≥0∞ ↦ c • ν := by
  have : NeZero ν := ⟨hn⟩
  intro c d h
  dsimp only at h
  rw [← withDensity_const, ← withDensity_const] at h
  exact ((withDensity_eq_iff_of_sigmaFinite measurable_const.aemeasurable
    measurable_const.aemeasurable).1 h).exists.choose_spec

include η

/-- Fubini gives invariance for almost every group element at almost every point. Right
translation preserves the null sets of a left invariant measure, so two such points in one
orbit have the same value. -/
lemma exists_ae_eq_const_of_ae_smul [SFinite ν]
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∃ g : G, g • x = y) (hν : ∀ᵐ x ∂ν, x ∈ s)
    {Z : Type*} [MeasurableSpace Z] [MeasurableEq Z] [Nonempty Z] {f : Y → Z} (hf : Measurable f)
    (hi : ∀ᵐ g ∂η, ∀ᵐ x ∂ν, f (g • x) = f x) : ∃ c, ∀ᵐ x ∂ν, f x = c := by
  by_cases hn : ν = 0
  · exact ⟨Classical.arbitrary Z, by simp [hn]⟩
  have : NeZero ν := ⟨hn⟩
  have ha : ∀ᵐ x ∂ν, ∀ᵐ g ∂η, f (g • x) = f x := by
    refine (ae_ae_comm (p := fun g x ↦ f (g • x) = f x) ?_).1
      hi
    exact measurableSet_eq_fun (hf.comp (measurable_fst.smul measurable_snd))
      (hf.comp measurable_snd)
  obtain ⟨x, hx, hx'⟩ := (hν.and ha).exists
  refine ⟨f x, ?_⟩
  filter_upwards [hν, ha] with y hy hy'
  obtain ⟨g, rfl⟩ := hs x hx y hy
  obtain ⟨a, ha₁, ha₂⟩ := (hy'.and ((quasiMeasurePreserving_mul_right η g).ae hx')).exists
  rw [← ha₁, ← mul_smul]
  exact ha₂

/-- Pointwise invariance in the group variable supplies the almost everywhere hypothesis.
A point in the full-measure set supplies a value even for a possibly empty codomain. -/
lemma exists_ae_eq_const_of_smul [SFinite ν] [NeZero ν]
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∃ g : G, g • x = y) (hν : ∀ᵐ x ∂ν, x ∈ s)
    {Z : Type*} [MeasurableSpace Z] [MeasurableEq Z] {f : Y → Z} (hf : Measurable f)
    (hi : ∀ g : G, ∀ᵐ x ∂ν, f (g • x) = f x) : ∃ c, ∀ᵐ x ∂ν, f x = c := by
  have : Nonempty Z := ⟨f hν.exists.choose⟩
  exact exists_ae_eq_const_of_ae_smul η hs hν hf (Filter.Eventually.of_forall hi)

/-- **Uniqueness on a transitive set.** Two σ-finite invariant measures carried by the
same orbit are proportional if the reference measure is nonzero. Taking both densities
relative to the sum avoids any prior absolute continuity assumption. -/
lemma exists_eq_smul_of_transitive [SigmaFinite μ] [SigmaFinite ν] (hn : ν ≠ 0)
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∃ g : G, g • x = y)
    (hμ : ∀ᵐ x ∂μ, x ∈ s) (hν : ∀ᵐ x ∂ν, x ∈ s)
    (hi : ∀ g : G, μ.map (g • ·) = μ) (hj : ∀ g : G, ν.map (g • ·) = ν) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ μ = c • ν := by
  have hsum : ∀ᵐ x ∂μ + ν, x ∈ s := ae_add_measure_iff.2 ⟨hμ, hν⟩
  have hne : NeZero (μ + ν) := by
    refine ⟨fun h ↦ hn (measure_univ_eq_zero.1 ?_)⟩
    rw [← measure_univ_eq_zero, _root_.add_apply, add_eq_zero] at h
    exact h.2
  have hmap (g : G) : (μ + ν).map (g • ·) = μ + ν := by
    rw [Measure.map_add _ _ (measurable_const_smul g), hi, hj]
  have aux (ρ : Measure Y) [SigmaFinite ρ] (hρ : ρ ≤ μ + ν)
      (hinv : ∀ g : G, ρ.map (g • ·) = ρ) :
      ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ρ = c • (μ + ν) := by
    have hd (g : G) : ∀ᵐ x ∂μ + ν, ρ.rnDeriv (μ + ν) (g • x) = ρ.rnDeriv (μ + ν) x := by
      have he : MeasurableEmbedding (fun x : Y ↦ g • x) :=
        (MeasurableEquiv.smul g).measurableEmbedding
      have h := he.rnDeriv_map ρ (μ + ν)
      rw [hinv, hmap] at h
      exact h
    obtain ⟨c, hc⟩ := exists_ae_eq_const_of_smul η hs hsum (measurable_rnDeriv _ _) hd
    obtain ⟨x, hx, hxc⟩ := ((rnDeriv_lt_top ρ (μ + ν)).and hc).exists
    refine ⟨c, hxc ▸ hx.ne, ?_⟩
    exact (withDensity_rnDeriv_eq _ _ hρ.absolutelyContinuous).symm.trans
      ((withDensity_congr_ae hc).trans (withDensity_const c))
  obtain ⟨a, ha, ha'⟩ := aux μ (Measure.le_add_right le_rfl) hi
  obtain ⟨b, hb, hb'⟩ := aux ν (Measure.le_add_left le_rfl) hj
  have hb₀ : b ≠ 0 := fun h ↦ hn (by simpa [h] using hb')
  refine ⟨a / b, ENNReal.div_ne_top ha hb₀, ?_⟩
  calc
    μ = a • (μ + ν) := ha'
    _ = (a / b) • (b • (μ + ν)) := by rw [smul_smul, ENNReal.div_mul_cancel hb₀ hb]
    _ = _ := congrArg ((a / b) • ·) hb'.symm

/-- Uniqueness of the finite multiplier, with no topological or regularity hypotheses. -/
lemma existsUnique_eq_smul_of_transitive [SigmaFinite μ] [SigmaFinite ν] (hn : ν ≠ 0)
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∃ g : G, g • x = y)
    (hμ : ∀ᵐ x ∂μ, x ∈ s) (hν : ∀ᵐ x ∂ν, x ∈ s)
    (hi : ∀ g : G, μ.map (g • ·) = μ) (hj : ∀ g : G, ν.map (g • ·) = ν) :
    ∃! c : ℝ≥0∞, c ≠ ∞ ∧ μ = c • ν := by
  obtain ⟨c, hc, he⟩ := exists_eq_smul_of_transitive η hn hs hμ hν hi hj
  exact ⟨c, ⟨hc, he⟩, fun _ hd ↦ smul_left_injective_of_ne_zero hn (hd.2.symm.trans he)⟩

/-- Two nonzero measures on the orbit have the same null sets and positive relative scale. -/
lemma existsUnique_pos_smul_of_transitive [SigmaFinite μ] [SigmaFinite ν]
    (hm : μ ≠ 0) (hn : ν ≠ 0) (hs : ∀ x ∈ s, ∀ y ∈ s, ∃ g : G, g • x = y)
    (hμ : ∀ᵐ x ∂μ, x ∈ s) (hν : ∀ᵐ x ∂ν, x ∈ s)
    (hi : ∀ g : G, μ.map (g • ·) = μ) (hj : ∀ g : G, ν.map (g • ·) = ν) :
    μ ≪ ν ∧ ν ≪ μ ∧ ∃! c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ μ = c • ν := by
  obtain ⟨c, ⟨hc, he⟩, hu⟩ := existsUnique_eq_smul_of_transitive η hn hs hμ hν hi hj
  have h : c ≠ 0 := fun h ↦ hm (by simpa [h] using he)
  exact ⟨he.symm ▸ smul_absolutelyContinuous (c := c) (μ := ν),
    he.symm ▸ absolutelyContinuous_smul (μ := ν) h,
    c, ⟨pos_iff_ne_zero.2 h, hc.lt_top, he⟩, fun d hd ↦ hu d ⟨hd.2.1.ne, hd.2.2⟩⟩

/-- Restricting to an invariant measurable orbit only needs σ-finiteness there. -/
lemma existsUnique_restrict_eq_smul_of_transitive [SigmaFinite (μ.restrict s)]
    [SigmaFinite (ν.restrict s)] (hn : ν s ≠ 0) (hm : MeasurableSet s)
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∃ g : G, g • x = y) (ho : ∀ g : G, (g • ·) ⁻¹' s = s)
    (hi : ∀ g : G, μ.map (g • ·) = μ) (hj : ∀ g : G, ν.map (g • ·) = ν) :
    ∃! c : ℝ≥0∞, c ≠ ∞ ∧ μ.restrict s = c • ν.restrict s := by
  have aux {ρ : Measure Y} (h : ∀ g : G, ρ.map (g • ·) = ρ) (g : G) :
      (ρ.restrict s).map (g • ·) = ρ.restrict s := by
    have e := restrict_map (μ := ρ) (measurable_const_smul g) hm
    rwa [ho, h, eq_comm] at e
  exact existsUnique_eq_smul_of_transitive η (restrict_eq_zero.not.2 hn) hs
    (ae_restrict_mem hm) (ae_restrict_mem hm) (aux hi) (aux hj)

end MeasureTheory.Measure
