/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MassShellMeasure
public import PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Measure.Haar.Orbit

/-!
# Uniqueness of the Lorentz-invariant measure on a mass shell

`exists_eq_smul_massShellMeasure` classifies σ-finite invariant measures on a single sheet.

## i. Overview

The null-coordinate boosts enter through transitivity along each null ray.

## ii. Key results

* `exists_eq_smul_massShellMeasure_iff` characterizes all invariant measures finite on compact
  subsets of the sheet. For the punctured light cone this extends the dimension-three result
  to every spacetime dimension at least three, without light-front coordinates.
* `exists_pos_smul_massShellMeasure` gives a strictly positive finite scale for nonzero measures.

We use the existing proper orthochronous group via its inverse image in the units of the
continuous endomorphism algebra. It is closed there, hence admits Haar measure. This avoids
choosing a measure on a stabilizer, which can be noncompact for null momentum.

## iii. Table of contents

- A. Uniqueness of the Lorentz-invariant measure on a mass shell

## iv. References

* `Mathlib.Topology.Algebra.Group.Units`
-/

/-!
## A. Uniqueness of the Lorentz-invariant measure on a mass shell
-/

@[expose] public section

open MeasureTheory Module Set
open scoped ENNReal NNReal

namespace PseudoInnerProductSpace

section Group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PseudoInnerProductSpace ℝ E] {t : E}

/-- The proper orthochronous group is closed in the units of the endomorphism algebra.
Within the isometry group the weak and strict time inequalities coincide. -/
lemma isClosed_properOrthochronousGroup (hE : coindex E = 1) (ht : IsTimelike t) :
    IsClosed {g : (E →L[ℝ] E)ˣ |
      (ContinuousLinearEquiv.unitsEquiv ℝ E g).toLinearEquiv ∈ properOrthochronousGroup t} := by
  have := finiteDimensional_of_coindex_eq_one hE
  let f := (ContinuousLinearEquiv.toLinearEquivMonoidHom (R := ℝ) (V := E)).comp
    (ContinuousLinearEquiv.unitsEquiv ℝ E).toMonoidHom
  have he : {g | f g ∈ properOrthochronousGroup t} =
      {g | ∀ x y, pseudoInner ℝ (f g x) (f g y) = pseudoInner ℝ x y} ∩
      ({g | (g.val).det = 1} ∩ {g | 0 ≤ pseudoInner ℝ (f g t) t}) := by
    ext g
    simp only [mem_inter_iff, mem_ofPred_eq, mem_properOrthochronousGroup_iff hE ht]
    have hd : LinearEquiv.det (f g) = 1 ↔ g.val.det = 1 := by
      rw [Units.ext_iff, LinearEquiv.coe_det, Units.val_one]
      rfl
    rw [hd]
    refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.le⟩, fun h ↦ ⟨h.1, h.2.1, ?_⟩⟩
    have hu : IsTimelike (f g t) := by rw [IsTimelike, h.1]; exact ht
    exact lt_of_le_of_ne h.2.2 (hu.inner_ne_zero hE ht.isCausal).symm
  have hc (x : E) : Continuous fun g ↦ f g x :=
    (Units.continuous_val : Continuous (Units.val : (E →L[ℝ] E)ˣ → _)).clm_apply continuous_const
  refine he.symm ▸ IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq ((hc x).pseudoInner (hc y)) continuous_const
  · exact isClosed_eq (ContinuousLinearMap.continuous_det.comp Units.continuous_val)
      continuous_const
  · exact isClosed_le continuous_const ((hc t).pseudoInner continuous_const)

/-- Invariance under the proper orthochronous group determines a σ-finite measure carried by
one orbit up to scale, including when a stabilizer is noncompact. -/
lemma exists_eq_smul_of_properOrthochronousGroup [MeasurableSpace E] [BorelSpace E]
    (hE : coindex E = 1) (ht : IsTimelike t) {s : Set E} {μ ν : Measure E}
    [SigmaFinite μ] [SigmaFinite ν] (hn : ν ≠ 0)
    (hs : ∀ p ∈ s, ∀ q ∈ s, ∃ L ∈ properOrthochronousGroup t, L p = q)
    (hμ : ∀ᵐ p ∂μ, p ∈ s) (hν : ∀ᵐ p ∂ν, p ∈ s)
    (hi : ∀ L ∈ properOrthochronousGroup t, μ.map L = μ)
    (hj : ∀ L ∈ properOrthochronousGroup t, ν.map L = ν) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ μ = c • ν := by
  have := finiteDimensional_of_coindex_eq_one hE
  let f := (ContinuousLinearEquiv.toLinearEquivMonoidHom (R := ℝ) (V := E)).comp
    (ContinuousLinearEquiv.unitsEquiv ℝ E).toMonoidHom
  let H := (properOrthochronousGroup t).comap f
  have hc : IsClosed (H : Set (E →L[ℝ] E)ˣ) := isClosed_properOrthochronousGroup hE ht
  have : LocallyCompactSpace (E →L[ℝ] E) := .of_finiteDimensional_of_complete ℝ _
  have : SecondCountableTopology (E →L[ℝ] E)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  have : LocallyCompactSpace H := hc.locallyCompactSpace
  have : SecondCountableTopology H :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have : MeasurableMul₂ H := ⟨continuous_mul.measurable⟩
  have : MeasurableInv H := ⟨continuous_inv.measurable⟩
  let act : MulAction H E := MulAction.compHom E (f.comp H.subtype)
  have hact : @MeasurableSMul₂ H E act.toSMul _ _ := by
    have he : Continuous fun z : H × E ↦ z.1.val.val z.2 :=
      (Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
        continuous_snd
    exact ⟨he.measurable⟩
  refine @Measure.exists_eq_smul_of_transitive H E _ _ _ _ _ act hact
    Measure.haar _ _ _ s μ ν _ _ hn ?_ hμ hν
    (fun g ↦ hi (f g.val) g.property) (fun g ↦ hj (f g.val) g.property)
  intro p hp q hq
  obtain ⟨L, hL, he⟩ := hs p hp q hq
  exact ⟨⟨L.toContinuousLinearEquiv.toUnit, hL⟩, he⟩

end Group

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E] [MeasurableSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [BorelSpace E] [T2Space E] {t : E} {m : ℝ} {μ : Measure E}

omit [BorelSpace E] in
/-- Local finiteness on the shell itself suffices for σ-finiteness in the ambient space.
The punctured cone is locally closed. -/
lemma sigmaFinite_of_ae_mem_massShell [FiniteDimensional ℝ E]
    (hμ : ∀ᵐ p ∂μ, p ∈ massShell t m)
    (hf : ∀ K, IsCompact K → K ⊆ massShell t m → μ K < ∞) : SigmaFinite μ := by
  have : LocallyCompactSpace E := .of_finiteDimensional_of_complete ℝ E
  have : SecondCountableTopology E :=
    (finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph.isEmbedding.secondCountableTopology
  have hs : IsLocallyClosed (massShell t m) :=
    (isClosed_eq (continuous_id.pseudoInner continuous_id) continuous_const).isLocallyClosed.inter
      (isOpen_lt continuous_const (continuous_pseudoInner_left t)).isLocallyClosed
  have : LocallyCompactSpace (massShell t m) := hs.locallyCompactSpace
  obtain ⟨K, hK, he⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr
    (inferInstance : SigmaCompactSpace (massShell t m))
  refine ⟨⟨⟨fun n ↦ K n ∪ (massShell t m)ᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · have hsub : K n ⊆ massShell t m := (subset_iUnion K n).trans_eq he
    have hz : μ (massShell t m)ᶜ = 0 := hμ
    exact lt_of_le_of_lt (measure_union_le _ _) (by rw [hz, add_zero]; exact hf _ (hK n) hsub)
  · rw [← iUnion_union, he, union_compl_self]

/-- Every shell measure is σ-finite, including the punctured cone in dimension two. -/
lemma sigmaFinite_massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t) (m : ℝ) :
    SigmaFinite (massShellMeasure hE ht m) := by
  have := finiteDimensional_of_coindex_eq_one hE
  refine sigmaFinite_of_ae_mem_massShell (ae_mem_massShell hE ht m) fun K hK hs ↦
    massShellMeasure_lt_top_of_isCompact hE ht hK (.inr ?_)
  exact fun hz ↦ (IsFutureCausal.of_mem_massShell (hs hz)).ne_zero rfl

/-- **Uniqueness for σ-finite measures** carried by one future shell. The dimension condition
is precisely the transitivity range of the proper orthochronous group. -/
lemma exists_eq_smul_massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t)
    (horb : m ≠ 0 ∨ finrank ℝ E ≠ 2) [SigmaFinite μ] (hμ : ∀ᵐ p ∂μ, p ∈ massShell t m)
    (hi : ∀ L ∈ properOrthochronousGroup t, μ.map L = μ) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ μ = c • massShellMeasure hE ht m := by
  by_cases hn : μ = 0
  · exact ⟨0, ENNReal.zero_ne_top, by rw [hn, zero_smul]⟩
  have : NeZero μ := ⟨hn⟩
  have hne := (massShellMeasure_ne_zero_iff hE ht m).2 hμ.exists
  have := finiteDimensional_of_coindex_eq_one hE
  have := sigmaFinite_massShellMeasure hE ht m
  have : IsNormableSpace ℝ E := isNormableSpace_of_finiteDimensional
  let := IsNormableSpace.toSeminormedAddCommGroup ℝ E
  let := IsNormableSpace.toNormedSpace ℝ E
  let : NormedAddCommGroup E := NormedAddCommGroup.ofSeparation fun x hx ↦
    (Metric.inseparable_iff.2 (by rwa [dist_zero_right] : dist x 0 = 0)).eq
  exact exists_eq_smul_of_properOrthochronousGroup hE ht hne
    (fun _ hp _ hq ↦ exists_mem_properOrthochronousGroup_apply_eq_of_ne hE ht horb hp hq)
    hμ (ae_mem_massShell hE ht m) hi (fun _ hL ↦ map_massShellMeasure hE ht hL m)

/-- Nonzero invariant measures have strictly positive finite scale. -/
lemma exists_pos_smul_massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t)
    (horb : m ≠ 0 ∨ finrank ℝ E ≠ 2) [SigmaFinite μ] (hn : μ ≠ 0)
    (hμ : ∀ᵐ p ∂μ, p ∈ massShell t m) (hi : ∀ L ∈ properOrthochronousGroup t, μ.map L = μ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ μ = c • massShellMeasure hE ht m := by
  obtain ⟨c, hc, he⟩ := exists_eq_smul_massShellMeasure hE ht horb hμ hi
  exact ⟨c, pos_iff_ne_zero.2 fun h ↦ hn (by simpa [h] using he), hc.lt_top, he⟩

/-- **Characterization by concentration, local finiteness on the orbit, and invariance.**
This includes the zero measure and, in spacetime dimension at least three, mass zero. -/
lemma exists_eq_smul_massShellMeasure_iff (hE : coindex E = 1) (ht : IsTimelike t)
    (horb : m ≠ 0 ∨ finrank ℝ E ≠ 2) :
    (∃ c : ℝ≥0∞, c ≠ ∞ ∧ μ = c • massShellMeasure hE ht m) ↔
      μ (massShell t m)ᶜ = 0 ∧
      (∀ K, IsCompact K → K ⊆ massShell t m → μ K < ∞) ∧
      ∀ L ∈ properOrthochronousGroup t, μ.map L = μ := by
  have := finiteDimensional_of_coindex_eq_one hE
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨Measure.ae_smul_measure (ae_mem_massShell hE ht m) c, fun K hK hs ↦ ?_, fun L hL ↦ ?_⟩
    · rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hc.lt_top (massShellMeasure_lt_top_of_isCompact hE ht hK
        (.inr fun hz ↦ (IsFutureCausal.of_mem_massShell (hs hz)).ne_zero rfl))
    · have h : Measurable L := L.continuous_of_finiteDimensional.measurable
      rw [Measure.map_smul c h.aemeasurable, map_massShellMeasure hE ht hL m]
  · rintro ⟨hμ, hf, hi⟩
    have hs : ∀ᵐ p ∂μ, p ∈ massShell t m := hμ
    have := sigmaFinite_of_ae_mem_massShell hs hf
    exact exists_eq_smul_massShellMeasure hE ht horb hs hi

omit [T2Space E] in
/-- The nonzero σ-finite case already determines the positive multiplier uniquely. -/
lemma existsUnique_pos_smul_massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t)
    (horb : m ≠ 0 ∨ finrank ℝ E ≠ 2) [SigmaFinite μ] (hn : μ ≠ 0)
    (hμ : ∀ᵐ p ∂μ, p ∈ massShell t m) (hi : ∀ L ∈ properOrthochronousGroup t, μ.map L = μ) :
    ∃! c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ μ = c • massShellMeasure hE ht m := by
  have := t2Space_of_pseudoInner ℝ E
  have : NeZero μ := ⟨hn⟩
  have := sigmaFinite_massShellMeasure hE ht m
  have hν := (massShellMeasure_ne_zero_iff hE ht m).2 hμ.exists
  obtain ⟨c, hc⟩ := exists_pos_smul_massShellMeasure hE ht horb hn hμ hi
  exact ⟨c, hc, fun _ hd ↦ Measure.smul_left_injective_of_ne_zero hν
    (hd.2.2.symm.trans hc.2.2)⟩

/-- **Radon uniqueness with a unique normalization.** For a nonzero invariant Radon measure
supported on a massive future sheet, the proportionality constant is positive and finite.
The zero measure would force zero scale. -/
lemma existsUnique_pos_smul_massShellMeasure_of_regular (hE : coindex E = 1)
    (ht : IsTimelike t) (hm : m ≠ 0) [μ.Regular] (hn : μ ≠ 0)
    (hs : μ.support ⊆ massShell t m) (hi : ∀ L ∈ properOrthochronousGroup t, μ.map L = μ) :
    ∃! c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ μ = c • massShellMeasure hE ht m := by
  have := finiteDimensional_of_coindex_eq_one hE
  have hμ : ∀ᵐ p ∂μ, p ∈ massShell t m :=
    Filter.mem_of_superset Measure.support_mem_ae_of_regular hs
  have := sigmaFinite_of_ae_mem_massShell hμ fun _ hK _ ↦ hK.measure_lt_top
  exact existsUnique_pos_smul_massShellMeasure hE ht (.inl hm) hn hμ hi

section Rays

variable {p q : E}

/-- The ray of a future null vector, with the vertex removed by the shell condition. -/
def futureNullRay (t p : E) : Set E := {z | z ∈ massShell t 0 ∧ SameRay ℝ p z}

omit [MeasurableSpace E] [BorelSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [T2Space E] in
/-- Changing the nonzero representative preserves the ray. -/
lemma futureNullRay_congr (hp : p ∈ massShell t 0) (hq : q ∈ massShell t 0)
    (h : SameRay ℝ p q) : futureNullRay t p = futureNullRay t q := by
  ext z
  exact and_congr_right fun _ ↦
    ⟨fun hz ↦ h.symm.trans hz fun e ↦ ((IsFutureCausal.of_mem_massShell hp).ne_zero e).elim,
     fun hz ↦ h.trans hz fun e ↦ ((IsFutureCausal.of_mem_massShell hq).ne_zero e).elim⟩

omit [MeasurableSpace E] [BorelSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [T2Space E] in
/-- Distinct rays have empty intersection, since neither contains zero. -/
lemma disjoint_futureNullRay (h : ¬ SameRay ℝ p q) :
    Disjoint (futureNullRay t p) (futureNullRay t q) :=
  disjoint_left.2 fun _ hz hw ↦ h (hz.2.trans hw.2.symm fun e ↦
    ((IsFutureCausal.of_mem_massShell hz.1).ne_zero e).elim)

omit [T2Space E] in
/-- A ray is the intersection of the shell with a closed hyperplane. -/
lemma measurableSet_futureNullRay (hE : coindex E = 1) (ht : IsTimelike t)
    (hp : p ∈ massShell t 0) : MeasurableSet (futureNullRay t p) := by
  have := t2Space_of_pseudoInner ℝ E
  have := finiteDimensional_of_coindex_eq_one hE
  have he : futureNullRay t p = massShell t 0 ∩ {z | pseudoInner ℝ p z = 0} := by
    ext z
    exact and_congr_right fun hz ↦
      sameRay_iff_pseudoInner_eq_zero_of_mem_massShell_zero hE ht hp hz
  rw [he]
  exact (measurableSet_massShell _ _).inter
    (isClosed_eq (continuous_pseudoInner_right p) continuous_const).measurableSet

omit [T2Space E] in
/-- Each component carries nonzero reference measure. The complement of the other null
hyperplane is an open neighborhood of the representative. -/
lemma restrict_futureNullRay_ne_zero (hE : coindex E = 1) (ht : IsTimelike t)
    (hdim : finrank ℝ E = 2) (hp : p ∈ massShell t 0) :
    (massShellMeasure hE ht 0).restrict (futureNullRay t p) ≠ 0 := by
  have := t2Space_of_pseudoInner ℝ E
  obtain ⟨q, hq, hpq⟩ := exists_mem_massShell_zero_pseudoInner_ne_zero ht hp
  have h := mt (sameRay_iff_pseudoInner_eq_zero_of_mem_massShell_zero hE ht hp hq).1 hpq
  have hs : p ∈ (massShellMeasure hE ht 0).support := by
    rw [support_massShellMeasure]
    exact subset_closure hp
  have hu := (Measure.mem_support_iff_forall _).1 hs {z | pseudoInner ℝ z q ≠ 0}
    ((isOpen_ne_fun (continuous_pseudoInner_left q) continuous_const).mem_nhds hpq)
  refine Measure.restrict_eq_zero.not.2 (hu.trans_le (measure_mono_ae ?_)).ne'
  filter_upwards [ae_mem_massShell hE ht 0] with z hz hn
  exact ⟨hz, (sameRay_or_sameRay_of_mem_massShell_zero hE ht hdim hp hq h hz).resolve_right
    fun he ↦ hn ((sameRay_iff_pseudoInner_eq_zero_of_mem_massShell_zero hE ht hz hq).1
      he.symm)⟩

omit [T2Space E] in
/-- On a Lorentz plane restriction to a null ray preserves invariance. -/
lemma map_restrict_futureNullRay (hE : coindex E = 1) (ht : IsTimelike t)
    (hdim : finrank ℝ E = 2) (hp : p ∈ massShell t 0)
    (hμ : ∀ᵐ z ∂μ, z ∈ massShell t 0) {L : E ≃ₗ[ℝ] E}
    (hL : L ∈ properOrthochronousGroup t) (hi : μ.map L = μ) :
    (μ.restrict (futureNullRay t p)).map L = μ.restrict (futureNullRay t p) := by
  have := t2Space_of_pseudoInner ℝ E
  have := finiteDimensional_of_coindex_eq_one hE
  have he : L ⁻¹' futureNullRay t p =ᵐ[μ] futureNullRay t p := by
    filter_upwards [hμ] with z hz
    have hw := mapsTo_massShell hE ht hL 0 hz
    have hr := (exists_mem_properOrthochronousGroup_apply_eq_iff_sameRay hE ht hdim hz hw).1
      ⟨L, hL, rfl⟩
    exact ⟨fun h ↦ ⟨hz, h.2.trans hr.symm fun e ↦
      ((IsFutureCausal.of_mem_massShell hw).ne_zero e).elim⟩, fun h ↦
      ⟨hw, h.2.trans hr fun e ↦ ((IsFutureCausal.of_mem_massShell hz).ne_zero e).elim⟩⟩
  have hl : Measurable L := L.continuous_of_finiteDimensional.measurable
  rw [← Measure.restrict_congr_set he,
    ← Measure.restrict_map hl
      (measurableSet_futureNullRay hE ht hp), hi, Measure.restrict_congr_set he]

omit [T2Space E] in
/-- Every invariant measure on a Lorentz plane has a unique finite scale on each null ray.
The coefficient may vanish even for a nonzero measure on the cone. -/
lemma existsUnique_smul_restrict_futureNullRay (hE : coindex E = 1) (ht : IsTimelike t)
    (hdim : finrank ℝ E = 2) (hp : p ∈ massShell t 0) [SigmaFinite μ]
    (hμ : ∀ᵐ z ∂μ, z ∈ massShell t 0)
    (hi : ∀ L ∈ properOrthochronousGroup t, μ.map L = μ) :
    ∃! c : ℝ≥0, μ.restrict (futureNullRay t p) =
      (c : ℝ≥0∞) • (massShellMeasure hE ht 0).restrict (futureNullRay t p) := by
  have := t2Space_of_pseudoInner ℝ E
  have := finiteDimensional_of_coindex_eq_one hE
  have := sigmaFinite_massShellMeasure hE ht 0
  have hm := measurableSet_futureNullRay hE ht hp
  have hn := restrict_futureNullRay_ne_zero hE ht hdim hp
  have : IsNormableSpace ℝ E := isNormableSpace_of_finiteDimensional
  let := IsNormableSpace.toSeminormedAddCommGroup ℝ E
  let := IsNormableSpace.toNormedSpace ℝ E
  let : NormedAddCommGroup E := NormedAddCommGroup.ofSeparation fun x hx ↦
    (Metric.inseparable_iff.2 (by rwa [dist_zero_right] : dist x 0 = 0)).eq
  obtain ⟨c, hc, he⟩ := exists_eq_smul_of_properOrthochronousGroup
    (s := futureNullRay t p) (μ := μ.restrict (futureNullRay t p)) hE ht hn
    (fun _ hz _ hw ↦ exists_mem_properOrthochronousGroup_apply_eq_of_sameRay hE ht hz.1 hw.1
      (hz.2.symm.trans hw.2 fun e ↦ ((IsFutureCausal.of_mem_massShell hp).ne_zero e).elim))
    (ae_restrict_mem hm) (ae_restrict_mem hm)
    (fun L hL ↦ map_restrict_futureNullRay hE ht hdim hp hμ hL (hi L hL))
    (fun _ hL ↦ map_restrict_futureNullRay hE ht hdim hp (ae_mem_massShell hE ht 0) hL
      (map_massShellMeasure hE ht hL 0))
  rw [← ENNReal.coe_toNNReal hc] at he
  exact ⟨c.toNNReal, he, fun _ hd ↦ ENNReal.coe_injective
    (Measure.smul_left_injective_of_ne_zero hn (hd.symm.trans he))⟩

omit [T2Space E] in
/-- **Classification on the punctured null cone of a Lorentz plane.** The two coefficients
are recovered by restricting back to the respective components. -/
lemma existsUnique_smul_massShellMeasure_two_rays (hE : coindex E = 1) (ht : IsTimelike t)
    (hdim : finrank ℝ E = 2) (hp : p ∈ massShell t 0) (hq : q ∈ massShell t 0)
    (hpq : ¬ SameRay ℝ p q) [SigmaFinite μ] (hμ : ∀ᵐ z ∂μ, z ∈ massShell t 0)
    (hi : ∀ L ∈ properOrthochronousGroup t, μ.map L = μ) :
    ∃! c : ℝ≥0 × ℝ≥0, μ =
      (c.1 : ℝ≥0∞) • (massShellMeasure hE ht 0).restrict (futureNullRay t p) +
      (c.2 : ℝ≥0∞) • (massShellMeasure hE ht 0).restrict (futureNullRay t q) := by
  have hd := disjoint_futureNullRay (t := t) hpq
  have hm := measurableSet_futureNullRay hE ht hp
  have hn := measurableSet_futureNullRay hE ht hq
  have hu : ∀ᵐ z ∂μ, z ∈ futureNullRay t p ∪ futureNullRay t q := by
    filter_upwards [hμ] with z hz
    exact (sameRay_or_sameRay_of_mem_massShell_zero hE ht hdim hp hq hpq hz).imp
      (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩)
  obtain ⟨a, ha, ua⟩ := existsUnique_smul_restrict_futureNullRay hE ht hdim hp hμ hi
  obtain ⟨b, hb, ub⟩ := existsUnique_smul_restrict_futureNullRay hE ht hdim hq hμ hi
  refine ⟨(a, b), ?_, fun c hc ↦ Prod.ext (ua c.1 ?_) (ub c.2 ?_)⟩
  · dsimp only
    rw [← ha, ← hb, ← Measure.restrict_union hd hn, Measure.restrict_eq_self_of_ae_mem hu]
  · rw [hc, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      Measure.restrict_restrict_of_subset Subset.rfl, Measure.restrict_restrict hm,
      disjoint_iff_inter_eq_empty.1 hd, Measure.restrict_empty, smul_zero, add_zero]
  · rw [hc, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      Measure.restrict_restrict hn, disjoint_iff_inter_eq_empty.1 hd.symm,
      Measure.restrict_empty, smul_zero, zero_add, Measure.restrict_restrict_of_subset Subset.rfl]

omit [T2Space E] in
/-- The nonnegative quadrant parametrizes exactly the invariant measures on the two rays
that are finite on compact subsets of the punctured shell. Either coefficient may vanish. -/
lemma exists_smul_massShellMeasure_two_rays_iff (hE : coindex E = 1) (ht : IsTimelike t)
    (hdim : finrank ℝ E = 2) (hp : p ∈ massShell t 0) (hq : q ∈ massShell t 0)
    (hpq : ¬ SameRay ℝ p q) :
    (∃ c : ℝ≥0 × ℝ≥0, μ =
      (c.1 : ℝ≥0∞) • (massShellMeasure hE ht 0).restrict (futureNullRay t p) +
      (c.2 : ℝ≥0∞) • (massShellMeasure hE ht 0).restrict (futureNullRay t q)) ↔
      μ (massShell t 0)ᶜ = 0 ∧
      (∀ K, IsCompact K → K ⊆ massShell t 0 → μ K < ∞) ∧
      ∀ L ∈ properOrthochronousGroup t, μ.map L = μ := by
  have := t2Space_of_pseudoInner ℝ E
  have := finiteDimensional_of_coindex_eq_one hE
  constructor
  · rintro ⟨c, rfl⟩
    have hle (s A : Set E) :
        (massShellMeasure hE ht 0).restrict s A ≤ massShellMeasure hE ht 0 A :=
      Measure.restrict_le_self A
    have hz (s : Set E) : (massShellMeasure hE ht 0).restrict s (massShell t 0)ᶜ = 0 :=
      nonpos_iff_eq_zero.mp ((hle s _).trans (ae_mem_massShell hE ht 0).le)
    refine ⟨?_, fun K hK hs ↦ ?_, fun L hL ↦ ?_⟩
    · rw [add_apply, smul_apply, smul_apply, hz, hz, smul_zero, smul_zero, add_zero]
    · have hfin := massShellMeasure_lt_top_of_isCompact (m := 0) hE ht hK
        (.inr fun hz ↦ (IsFutureCausal.of_mem_massShell (hs hz)).ne_zero rfl)
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top ((hle _ _).trans_lt hfin),
          ENNReal.mul_lt_top ENNReal.coe_lt_top ((hle _ _).trans_lt hfin)⟩
    · have hl : Measurable L := L.continuous_of_finiteDimensional.measurable
      have hi := map_massShellMeasure hE ht hL 0
      have ha := ae_mem_massShell hE ht 0
      rw [Measure.map_add _ _ hl, Measure.map_smul _ hl.aemeasurable,
        Measure.map_smul _ hl.aemeasurable, map_restrict_futureNullRay hE ht hdim hp ha hL hi,
        map_restrict_futureNullRay hE ht hdim hq ha hL hi]
  · rintro ⟨ha, hf, hi⟩
    have hm : ∀ᵐ z ∂μ, z ∈ massShell t 0 := ha
    have := sigmaFinite_of_ae_mem_massShell hm hf
    exact (existsUnique_smul_massShellMeasure_two_rays hE ht hdim hp hq hpq hm hi).exists

end Rays

end PseudoInnerProductSpace
