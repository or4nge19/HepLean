/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Module.Bases
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Module.Bases.Ultrametric

/-!
# Orthogonal bases over a discretely normed field

Over a complete field whose nonzero norms all lie in `ρ ^ ℤ` for some `1 < ρ`, every ultrametric
normed space has an unconditional Schauder basis whose coordinates obey
`‖b.coord i y‖ * ‖b i‖ ≤ ρ * ‖y‖`, with no restriction on its size, on its completeness, or on
the characteristic.

## i. Overview

Applying this to `ρ ^ (1 / m)` pushes the constant down to any `C > 1`, and
below `1` no basis at all can be bounded.

**Implementation notes**

The proof rounds the norm up to the next power of `ρ`, a gauge for which the triangle inequality
is exact on the value group, and runs Zorn's lemma on the sets that are orthogonal for that
gauge: discreteness makes the infimum of the gauge over a coset attained, so a maximal orthogonal
set has dense span and no constant is lost. Completeness of `𝕜` is needed: over an incomplete
ultrametric field the completion of `𝕜` has no Schauder basis
(`UniformSpace.Completion.isEmpty_unconditionalSchauderBasis_of_not_completeSpace`).

## ii. Key results

* `exists_tOrthogonal_set_of_norm_mem_zpow`: a `ρ⁻¹`-orthogonal subset with dense span, indexed
  by itself.
* `exists_unconditionalSchauderBasis_of_norm_mem_zpow`: a form of **Serre's theorem**, the same
  set as an unconditional Schauder basis, with the coordinate bound `ρ`.
* `exists_unconditionalSchauderBasis_of_norm_mem_zpow_of_one_lt`: the constant improved to any
  `C > 1`.
* `one_le_of_norm_coord_mul_norm_le`: no Schauder basis obeys the bound with a constant `< 1`.
* `isUltrametricDist_of_ne_zero`: an ultrametric normed space with a nonzero vector has an
  ultrametric scalar field, so `𝕜` need not be assumed ultrametric.

## iii. Table of contents

- A. Orthogonal bases over a discretely normed field
- B. The rounding gauge
- C. Zorn's lemma on gauge-orthogonal sets
- D. Serre's theorem
- E. Sharpness

## iv. References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*, Publ. Math.
  IHÉS 12 (1962), 69–85.
-/

/-!
## A. Orthogonal bases over a discretely normed field
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A single nonzero vector transports the ultrametric inequality from an ultrametric normed
space back to its scalar field: test it on `(a + b) • x` and divide by `‖x‖`. -/
lemma isUltrametricDist_of_ne_zero [IsUltrametricDist X] {x : X} (hx : x ≠ 0) :
    IsUltrametricDist 𝕜 := by
  have hx0 : (0 : ℝ) < ‖x‖ := norm_pos_iff.2 hx
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b ↦ ?_
  have h : ‖a • x + b • x‖ ≤ max ‖a • x‖ ‖b • x‖ := IsUltrametricDist.norm_add_le_max _ _
  rw [← add_smul, norm_smul, norm_smul, norm_smul, ← max_mul_of_nonneg _ _ hx0.le] at h
  exact le_of_mul_le_mul_right h hx0

/-!
## B. The rounding gauge
-/

namespace NormedAddCommGroup

/-- For `1 < ρ`, round each positive norm up to the least power of `ρ` above or equal
to it, and keep zero fixed. -/
noncomputable def roundedNorm (ρ : ℝ) (x : X) : ℝ :=
  if ‖x‖ = 0 then 0 else ρ ^ ⌈Real.logb ρ ‖x‖⌉

/-- The rounded norm vanishes at zero. -/
@[simp] lemma roundedNorm_zero (ρ : ℝ) : roundedNorm ρ (0 : X) = 0 := by simp [roundedNorm]

/-- For a nonzero vector the exponent is the ceiling of its logarithmic norm. -/
lemma roundedNorm_of_ne_zero {ρ : ℝ} {x : X} (hx : x ≠ 0) :
    roundedNorm ρ x = ρ ^ ⌈Real.logb ρ ‖x‖⌉ := by simp [roundedNorm, hx]

/-- Rounding with base greater than one preserves positivity away from zero. -/
lemma roundedNorm_pos {ρ : ℝ} (hρ : 1 < ρ) {x : X} (hx : x ≠ 0) : 0 < roundedNorm ρ x := by
  rw [roundedNorm_of_ne_zero hx]
  exact zpow_pos (one_pos.trans hρ) _

/-- The rounded norm is nonnegative when the base exceeds one. -/
lemma roundedNorm_nonneg {ρ : ℝ} (hρ : 1 < ρ) (x : X) : 0 ≤ roundedNorm ρ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact (roundedNorm_zero ρ).ge
  · exact (roundedNorm_pos hρ hx).le

/-- At every nonzero base the gauge detects the zero vector. -/
@[simp] lemma roundedNorm_eq_zero_iff {ρ : ℝ} (hρ : ρ ≠ 0) {x : X} :
    roundedNorm ρ x = 0 ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [roundedNorm_of_ne_zero hx]
  exact iff_of_false (zpow_ne_zero _ hρ) hx

/-- Rounding preserves every upper bound that is an integral power of the base. -/
lemma roundedNorm_le_zpow_iff {ρ : ℝ} (hρ : 1 < ρ) {x : X} (z : ℤ) :
    roundedNorm ρ x ≤ ρ ^ z ↔ ‖x‖ ≤ ρ ^ z := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [roundedNorm_of_ne_zero hx, zpow_le_zpow_iff_right₀ hρ, Int.ceil_le,
    Real.logb_le_iff_le_rpow hρ (norm_pos_iff.2 hx), Real.rpow_intCast]

/-- The rounded norm dominates the original norm. -/
lemma norm_le_roundedNorm {ρ : ℝ} (hρ : 1 < ρ) (x : X) : ‖x‖ ≤ roundedNorm ρ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [roundedNorm_zero]
  · have h := (roundedNorm_le_zpow_iff hρ ⌈Real.logb ρ ‖x‖⌉).1 (roundedNorm_of_ne_zero hx).le
    rwa [← roundedNorm_of_ne_zero hx] at h

/-- Rounding up to `ρ ^ ℤ` distorts the norm by at most `ρ`. -/
lemma roundedNorm_le_mul {ρ : ℝ} (hρ : 1 < ρ) (x : X) : roundedNorm ρ x ≤ ρ * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [roundedNorm_zero]
  · have hρ0 : ρ ≠ 0 := (one_pos.trans hρ).ne'
    set m := ⌈Real.logb ρ ‖x‖⌉ with hm
    have hnot : ¬ ‖x‖ ≤ ρ ^ (m - 1) := fun h ↦ by
      have h' := (roundedNorm_le_zpow_iff hρ (m - 1)).2 h
      rw [roundedNorm_of_ne_zero hx, zpow_le_zpow_iff_right₀ hρ] at h'
      omega
    have hsplit : ρ ^ m = ρ * ρ ^ (m - 1) := by
      rw [mul_comm, ← zpow_add_one₀ hρ0, sub_add_cancel]
    rw [roundedNorm_of_ne_zero hx, ← hm, hsplit]
    exact mul_le_mul_of_nonneg_left (not_le.1 hnot).le (one_pos.trans hρ).le

/-- Rounding preserves comparisons of norms. -/
lemma roundedNorm_mono {ρ : ℝ} (hρ : 1 < ρ) {x y : X} (h : ‖x‖ ≤ ‖y‖) :
    roundedNorm ρ x ≤ roundedNorm ρ y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp at h
    simp [h]
  rw [roundedNorm_of_ne_zero hy, roundedNorm_le_zpow_iff hρ, ← roundedNorm_of_ne_zero hy]
  exact h.trans (norm_le_roundedNorm hρ y)

/-- Homogeneity needs a power representation only for the scalar being used. -/
lemma roundedNorm_smul_of_norm_mem_zpow {ρ : ℝ} (hρ : 1 < ρ) {a : 𝕜}
    (hdisc : a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k) (x : X) :
    roundedNorm ρ (a • x) = ‖a‖ * roundedNorm ρ x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [roundedNorm_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [roundedNorm_zero]
  obtain ⟨j, hj⟩ := hdisc ha
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hlog : Real.logb ρ ‖a • x‖ = (j : ℝ) + Real.logb ρ ‖x‖ := by
    rw [norm_smul, Real.logb_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hx), hj,
      ← Real.rpow_intCast, Real.logb_rpow hρ0 hρ.ne']
  rw [roundedNorm_of_ne_zero (smul_ne_zero ha hx), roundedNorm_of_ne_zero hx, hlog,
    Int.ceil_intCast_add, zpow_add₀ hρ0.ne', hj]

/-- Homogeneity over a field with discrete scalar norms. -/
lemma roundedNorm_smul {ρ : ℝ} (hρ : 1 < ρ)
    (hdisc : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k) (a : 𝕜) (x : X) :
    roundedNorm ρ (a • x) = ‖a‖ * roundedNorm ρ x :=
  roundedNorm_smul_of_norm_mem_zpow hρ (hdisc a) x

/-- The gauge inherits the ultrametric inequality from the norm, without loss. -/
lemma roundedNorm_add_le_max [IsUltrametricDist X] {ρ : ℝ} (hρ : 1 < ρ) (x y : X) :
    roundedNorm ρ (x + y) ≤ max (roundedNorm ρ x) (roundedNorm ρ y) := by
  have h := IsUltrametricDist.norm_add_le_max x y
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact le_max_of_le_right (roundedNorm_mono hρ (h.trans (max_le hxy le_rfl)))
  · exact le_max_of_le_left (roundedNorm_mono hρ (h.trans (max_le le_rfl hyx)))

/-- Negation preserves the rounded norm. -/
@[simp] lemma roundedNorm_neg (ρ : ℝ) (x : X) : roundedNorm ρ (-x) = roundedNorm ρ x := by
  simp only [roundedNorm, norm_neg]

/-- The rounded norm of a difference satisfies the ultrametric inequality. -/
lemma roundedNorm_sub_le_max [IsUltrametricDist X] {ρ : ℝ} (hρ : 1 < ρ) (x y : X) :
    roundedNorm ρ (x - y) ≤ max (roundedNorm ρ x) (roundedNorm ρ y) := by
  have h := roundedNorm_add_le_max hρ x (-y)
  rwa [roundedNorm_neg, ← sub_eq_add_neg] at h

end NormedAddCommGroup

open NormedAddCommGroup

/-!
## C. Zorn's lemma on gauge-orthogonal sets
-/

section Zorn

namespace Set

variable (𝕜) in
/-- A set is gauge-orthogonal when every finite combination of its elements dominates each of
its terms for the gauge, with no constant lost. -/
def IsGaugeOrthogonal (ρ : ℝ) (S : Set X) : Prop :=
  ∀ l : X →₀ 𝕜, (↑l.support : Set X) ⊆ S → ∀ x : X,
    roundedNorm ρ (l x • x) ≤ roundedNorm ρ (Finsupp.linearCombination 𝕜 id l)

/-- The empty set is orthogonal for the rounded norm. -/
lemma isGaugeOrthogonal_empty {ρ : ℝ} : IsGaugeOrthogonal 𝕜 ρ (∅ : Set X) := by
  intro l hl x
  have hl0 : l = 0 := by
    rw [← Finsupp.support_eq_empty]
    exact Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hl)
  simp [hl0]

/-- Every subset of a gauge-orthogonal set is gauge-orthogonal. -/
lemma IsGaugeOrthogonal.mono {ρ : ℝ} {S T : Set X} (hS : IsGaugeOrthogonal 𝕜 ρ S)
    (h : T ⊆ S) : IsGaugeOrthogonal 𝕜 ρ T :=
  fun l hl ↦ hS l (hl.trans h)

/-- The gauge inequality for a family without repetitions in the set. -/
lemma IsGaugeOrthogonal.reindex {ρ : ℝ} {S : Set X} (hS : IsGaugeOrthogonal 𝕜 ρ S)
    {ι : Type*} {v : ι → X} (hv : Function.Injective v) (h : ∀ i, v i ∈ S)
    (l : ι →₀ 𝕜) (i : ι) :
    roundedNorm ρ (l i • v i) ≤ roundedNorm ρ (Finsupp.linearCombination 𝕜 v l) := by
  classical
  have hL : (↑(l.mapDomain v).support : Set X) ⊆ S := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finset.mem_coe.1 hy))
    exact h j
  have key := hS (l.mapDomain v) hL (v i)
  rw [Finsupp.mapDomain_apply_of_injective hv, Finsupp.linearCombination_mapDomain] at key
  exact key

/-- Gauge orthogonality implies inverse-base orthogonality in the original norm. -/
lemma IsGaugeOrthogonal.tOrthogonal {ρ : ℝ} {S : Set X} (hS : IsGaugeOrthogonal 𝕜 ρ S)
    (hρ : 1 < ρ) : TOrthogonal 𝕜 ρ⁻¹ (fun i : S ↦ (i : X)) := by
  intro l i
  have hρ0 := one_pos.trans hρ
  rw [inv_mul_le_iff₀ hρ0, ← norm_smul]
  exact (norm_le_roundedNorm hρ _).trans
    ((hS.reindex Subtype.val_injective (fun j : S ↦ j.property) l i).trans
      (roundedNorm_le_mul hρ _))

/-- A vector of minimal rounded norm in its coset modulo the span can be adjoined
to a gauge-orthogonal set while preserving orthogonality. -/
lemma IsGaugeOrthogonal.insert [IsUltrametricDist X] {ρ : ℝ} (hρ : 1 < ρ)
    (hdisc : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k) {S : Set X}
    (hS : IsGaugeOrthogonal 𝕜 ρ S) {x' : X}
    (hx' : ∀ w ∈ Submodule.span 𝕜 S, roundedNorm ρ x' ≤ roundedNorm ρ (x' - w)) :
    IsGaugeOrthogonal 𝕜 ρ (insert x' S) := by
  classical
  intro l hl x
  have hl'S : (↑(l.erase x').support : Set X) ⊆ S := by
    intro y hy
    rw [Finsupp.support_erase, Finset.mem_coe, Finset.mem_erase] at hy
    rcases hl (Finset.mem_coe.2 hy.2) with h | h
    · exact absurd h hy.1
    · exact h
  have hv : Finsupp.linearCombination 𝕜 id l =
      Finsupp.linearCombination 𝕜 id (l.erase x') + l x' • x' := by
    conv_lhs => rw [← Finsupp.erase_add_single x' l]
    rw [map_add, Finsupp.linearCombination_single]
    rfl
  have hwmem : Finsupp.linearCombination 𝕜 id (l.erase x') ∈ Submodule.span 𝕜 S := by
    rw [← Set.image_id S, Finsupp.mem_span_image_iff_linearCombination]
    exact ⟨l.erase x', (Finsupp.mem_supported 𝕜 _).2 hl'S, rfl⟩
  have htop : roundedNorm ρ (l x' • x') ≤ roundedNorm ρ (Finsupp.linearCombination 𝕜 id l) := by
    rcases eq_or_ne (l x') 0 with h0 | h0
    · rw [h0, zero_smul, roundedNorm_zero]
      exact roundedNorm_nonneg hρ _
    · have hfac : Finsupp.linearCombination 𝕜 id l =
          l x' • (x' - (-(l x')⁻¹) • Finsupp.linearCombination 𝕜 id (l.erase x')) := by
        rw [hv, smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ h0, neg_smul, one_smul,
          sub_neg_eq_add, add_comm]
      rw [hfac, roundedNorm_smul hρ hdisc, roundedNorm_smul hρ hdisc]
      exact mul_le_mul_of_nonneg_left (hx' _ (Submodule.smul_mem _ _ hwmem)) (norm_nonneg _)
  have hwle : roundedNorm ρ (Finsupp.linearCombination 𝕜 id (l.erase x')) ≤
      roundedNorm ρ (Finsupp.linearCombination 𝕜 id l) := by
    have h1 : Finsupp.linearCombination 𝕜 id (l.erase x') =
        Finsupp.linearCombination 𝕜 id l - l x' • x' := by rw [hv, add_sub_cancel_right]
    rw [h1]
    exact (roundedNorm_sub_le_max hρ _ _).trans (max_le le_rfl htop)
  by_cases hx : x = x'
  · rw [hx]
    exact htop
  · have h2 : l x = (l.erase x') x := by rw [Finsupp.erase_ne hx]
    rw [h2]
    exact (hS (l.erase x') hl'S x).trans hwle

/-- There is a gauge-orthogonal set of nonzero vectors with span dense for the rounded norm. -/
lemma exists_isGaugeOrthogonal_dense [IsUltrametricDist X] {ρ : ℝ} (hρ : 1 < ρ)
    (hdisc : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k) :
    ∃ S : Set X, (0 : X) ∉ S ∧ IsGaugeOrthogonal 𝕜 ρ S ∧
      ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ w ∈ Submodule.span 𝕜 S, roundedNorm ρ (x - w) < ε := by
  classical
  obtain ⟨S, -, hmax⟩ := zorn_subset_nonempty {S : Set X | (0 : X) ∉ S ∧ IsGaugeOrthogonal 𝕜 ρ S}
    (fun c hc hchain hne ↦ ⟨⋃₀ c, ⟨by
        rintro ⟨s, hs, h0⟩
        exact (hc hs).1 h0, by
        intro l hl x
        obtain ⟨s, hs, hls⟩ := hchain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
          l.support.finite_toSet hl
        exact (hc hs).2 l hls x⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩)
    ∅ ⟨Set.notMem_empty _, isGaugeOrthogonal_empty⟩
  have hS := hmax.prop
  refine ⟨S, hS.1, hS.2, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨x, ε, hε, hfar⟩ := hcon
  have hne : ∀ w ∈ Submodule.span 𝕜 S, x - w ≠ 0 := fun w hw h0 ↦ by
    have h := hfar w hw
    rw [h0, roundedNorm_zero] at h
    linarith
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ρ ^ b < ε := by
    obtain ⟨n, hn, -⟩ := exists_mem_Ioc_zpow hε hρ
    exact ⟨n, hn⟩
  obtain ⟨k, ⟨w₀, hw₀, hk⟩, hleast⟩ := Int.exists_least_of_bdd
    (P := fun k ↦ ∃ w ∈ Submodule.span 𝕜 S, roundedNorm ρ (x - w) = ρ ^ k)
    ⟨b, fun z ⟨w, hw, hz⟩ ↦
      ((zpow_lt_zpow_iff_right₀ hρ).1 (hb.trans_le (hz ▸ hfar w hw))).le⟩
    ⟨_, 0, Submodule.zero_mem _, roundedNorm_of_ne_zero (ρ := ρ) (hne 0 (Submodule.zero_mem _))⟩
  have hx'ne : x - w₀ ≠ 0 := hne w₀ hw₀
  have key : ∀ w ∈ Submodule.span 𝕜 S, roundedNorm ρ (x - w₀) ≤ roundedNorm ρ (x - w₀ - w) := by
    intro w hw
    have hmem : w₀ + w ∈ Submodule.span 𝕜 S := Submodule.add_mem _ hw₀ hw
    have hj : roundedNorm ρ (x - (w₀ + w)) = ρ ^ ⌈Real.logb ρ ‖x - (w₀ + w)‖⌉ :=
      roundedNorm_of_ne_zero (hne _ hmem)
    have hkj : k ≤ ⌈Real.logb ρ ‖x - (w₀ + w)‖⌉ := hleast _ ⟨w₀ + w, hmem, hj⟩
    rw [sub_sub, hk, hj]
    exact zpow_le_zpow_right₀ hρ.le hkj
  have hins : insert (x - w₀) S ∈ {S : Set X | (0 : X) ∉ S ∧ IsGaugeOrthogonal 𝕜 ρ S} := by
    refine ⟨fun h0 ↦ ?_, IsGaugeOrthogonal.insert hρ hdisc hS.2 key⟩
    rcases h0 with h0 | h0
    · exact hx'ne h0.symm
    · exact hS.1 h0
  have hsub : insert (x - w₀) S ⊆ S := hmax.le_of_ge hins (Set.subset_insert _ _)
  have hxS : x - w₀ ∈ Submodule.span 𝕜 S := Submodule.subset_span (hsub (Set.mem_insert _ _))
  have hzero := key (x - w₀) hxS
  rw [sub_self, roundedNorm_zero] at hzero
  exact absurd (roundedNorm_pos hρ hx'ne) (not_lt.2 hzero)

end Set

end Zorn

/-!
## D. Serre's theorem
-/

/-- Over a field whose nonzero norms lie in `ρ ^ ℤ`, an ultrametric normed space of any size has
a `ρ⁻¹`-orthogonal subset with dense span, indexed by itself. -/
lemma exists_tOrthogonal_set_of_norm_mem_zpow [IsUltrametricDist X] {ρ : ℝ} (hρ : 1 < ρ)
    (hdisc : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k) :
    ∃ S : Set X, (0 : X) ∉ S ∧ TOrthogonal 𝕜 ρ⁻¹ (fun i : S ↦ (i : X)) ∧
      Dense (Submodule.span 𝕜 S : Set X) := by
  classical
  obtain ⟨S, h0, hNO, hdense⟩ := Set.exists_isGaugeOrthogonal_dense (𝕜 := 𝕜) (X := X) hρ hdisc
  refine ⟨S, h0, hNO.tOrthogonal hρ, ?_⟩
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hw, hlt⟩ := hdense x ε hε
  exact ⟨w, hw, by rw [dist_eq_norm]; exact (norm_le_roundedNorm hρ _).trans_lt hlt⟩

/-- **Serre's theorem.** Over a complete field whose nonzero norms lie in `ρ ^ ℤ`, `1 < ρ`,
every ultrametric normed space has an unconditional Schauder basis, indexed by a subset of the
space itself, whose coordinates obey `‖b.coord i y‖ * ‖b i‖ ≤ ρ * ‖y‖`. No countability, no
completeness of `X`, no hypothesis on the characteristic. -/
lemma exists_unconditionalSchauderBasis_of_norm_mem_zpow [CompleteSpace 𝕜]
    [IsUltrametricDist X] {ρ : ℝ} (hρ : 1 < ρ)
    (hdisc : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k) :
    ∃ (S : Set X) (b : UnconditionalSchauderBasis S 𝕜 X),
      TOrthogonal 𝕜 ρ⁻¹ b ∧ ∀ (i : S) (y : X), ‖b.coord i y‖ * ‖b i‖ ≤ ρ * ‖y‖ := by
  obtain ⟨S, h0, hT, hd⟩ := exists_tOrthogonal_set_of_norm_mem_zpow (X := X) hρ hdisc
  have hρ0 : (0 : ℝ) < ρ := one_pos.trans hρ
  have ht : (0 : ℝ) < ρ⁻¹ := inv_pos.2 hρ0
  have ht1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ.le
  have he : ∀ i : S, (i : X) ≠ 0 := fun i hi ↦ h0 (hi ▸ i.2)
  have hd' : Dense (Submodule.span 𝕜 (Set.range fun i : S ↦ (i : X)) : Set X) := by
    rwa [Subtype.range_coe]
  refine ⟨S, hT.toUnconditionalSchauderBasis ht ht1 he hd', hT, fun i y ↦ ?_⟩
  simpa [inv_inv] using
    hT.norm_coord_toUnconditionalSchauderBasis_mul_norm_le ht ht1 he hd' i y

/-- The constant of Serre's theorem can be pushed to any `C > 1`: the norms lie in `ρ ^ ℤ` as
soon as they lie in `(ρ ^ (1 / m)) ^ ℤ`, and `ρ ^ (1 / m) ≤ C` for `m` large. -/
lemma exists_unconditionalSchauderBasis_of_norm_mem_zpow_of_one_lt [CompleteSpace 𝕜]
    [IsUltrametricDist X] {ρ C : ℝ} (hρ : 1 < ρ) (hC : 1 < C)
    (hdisc : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k) :
    ∃ (S : Set X) (b : UnconditionalSchauderBasis S 𝕜 X),
      ∀ (i : S) (y : X), ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖ := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ρ < C ^ m := pow_unbounded_of_one_lt ρ hC
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hm
    linarith
  have hρ0 : (0 : ℝ) < ρ := one_pos.trans hρ
  set σ : ℝ := ρ ^ ((m : ℝ)⁻¹) with hσ
  have hσm : σ ^ m = ρ := Real.rpow_inv_natCast_pow hρ0.le hm0
  have hσ0 : (0 : ℝ) < σ := Real.rpow_pos_of_pos hρ0 _
  have hσ1 : 1 < σ := by
    rw [hσ]
    exact Real.one_lt_rpow_iff_of_pos hρ0 |>.2 (Or.inl ⟨hρ, by positivity⟩)
  have hσC : σ < C := lt_of_pow_lt_pow_left₀ m (by linarith) (by rw [hσm]; exact hm)
  have hdisc' : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = σ ^ k := by
    intro a ha
    obtain ⟨k, hk⟩ := hdisc a ha
    refine ⟨m * k, ?_⟩
    rw [zpow_mul, zpow_natCast, hσm, hk]
  obtain ⟨S, b, -, hb⟩ :=
    exists_unconditionalSchauderBasis_of_norm_mem_zpow (X := X) hσ1 hdisc'
  exact ⟨S, b, fun i y ↦ (hb i y).trans (mul_le_mul_of_nonneg_right hσC.le (norm_nonneg y))⟩

/-!
## E. Sharpness
-/

/-- No Schauder basis obeys the coordinate bound with a constant below `1`: the bound at the
basis vector `b i` itself reads `‖b i‖ ≤ C * ‖b i‖`. -/
lemma one_le_of_norm_coord_mul_norm_le {β : Type*} {L : SummationFilter β}
    (b : GeneralSchauderBasis β 𝕜 X L) (i : β) {C : ℝ}
    (h : ∀ y : X, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖) : 1 ≤ C := by
  have hne : b i ≠ 0 := fun h0 ↦ by
    have h1 : (1 : 𝕜) = 0 := by rw [← b.coord_apply_self i, h0, map_zero]
    exact one_ne_zero h1
  have hpos : 0 < ‖b i‖ := norm_pos_iff.2 hne
  have h1 := h (b i)
  rw [b.coord_apply_self i, norm_one, one_mul] at h1
  exact le_of_mul_le_mul_right (by linarith) hpos
