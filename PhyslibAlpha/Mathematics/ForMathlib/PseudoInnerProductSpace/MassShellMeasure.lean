/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Support
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MassShellChart
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Minkowski
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.QuadraticForm

/-!
# Lorentz-invariant measure on the future mass shells

* `PseudoInnerProductSpace.massShellMeasure` is the measure on the ambient space obtained by
  integrating in spatial momentum with density `1 / (2 ω)`.

## i. Overview

Its normalization uses Euclidean
  volume in a Lorentz-orthonormal frame. No orientation of the spatial axes is required.

## ii. Key results

* `massShellMeasure_eq_map` evaluates the measure in **any** future Lorentz frame.
* `massShellMeasure_congr` makes the choice of a timelike vector within a time orientation
  immaterial.
* `map_massShellMeasure` proves invariance under the proper orthochronous group for all masses
  and all dimensions. The argument also covers improper time-preserving isometries.
* `ae_mem_massShell` and `support_massShellMeasure` distinguish concentration on the actual
  orbit from topological support on its closure. The massless vertex receives no atom.
* `massShellMeasure_fin_one_sum` evaluates the measure on coordinate Minkowski space
  `Fin 1 ⊕ q → ℝ` as `d^q p / (2 ω_p)` pushed along `p⃗ ↦ (ω_p, p⃗)`.

## iii. Table of contents

- A. Lorentz-invariant measure on the future mass shells

## iv. References

* `Mathlib.Analysis.SpecialFunctions.Integrability.Basic`
* `Mathlib.MeasureTheory.Constructions.HaarToSphere`
* `Mathlib.MeasureTheory.Measure.Support`
-/

/-!
## A. Lorentz-invariant measure on the future mass shells
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal Topology

namespace PseudoInnerProductSpace

attribute [local instance] prodDiff

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E] {t u : E} {m : ℝ}

/-- Sylvester's classification with a choice of future time direction. -/
lemma exists_future_linearEquiv (hE : coindex E = 1) (ht : IsTimelike t) :
    ∃ F : (ℝ × EuclideanSpace ℝ (Fin (index E))) ≃ₗ[ℝ] E,
      (∀ p q, pseudoInner ℝ (F p) (F q) = pseudoInner ℝ p q) ∧
        IsFutureTimelike t (F (1, 0)) := by
  have := finiteDimensional_of_coindex_eq_one hE
  let X := EuclideanSpace ℝ (Fin (index E))
  have hd : finrank ℝ (ℝ × X) = finrank ℝ E := by
    rw [← coindex_add_index_eq_finrank E, hE]
    simp [X]
  have hi : index (ℝ × X) = index E := by simp [index_prodDiff, X]
  obtain ⟨F, hF⟩ := exists_linearEquiv_inner_eq hd hi
  have h : IsTimelike (F (1, 0)) := by
    rw [IsTimelike, hF]
    simp
  rcases h.isCausal.isFutureCausal_or_neg hE ht with hp | hn
  · exact ⟨F, hF, h, hp.2⟩
  refine ⟨F.trans (LinearEquiv.neg ℝ), fun p q ↦ ?_, isTimelike_neg_iff.2 h, hn.2⟩
  simp [hF]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F G : (ℝ × X) ≃ₗ[ℝ] E}

/-- A future frame takes the model shell precisely onto the given shell. -/
lemma apply_mem_massShell_iff (hE : coindex E = 1) (ht : IsTimelike t)
    (hF : ∀ p q, pseudoInner ℝ (F p) (F q) = pseudoInner ℝ p q)
    (hf : IsFutureTimelike t (F (1, 0))) (m : ℝ) (p : ℝ × X) :
    F p ∈ massShell t m ↔ p ∈ massShell (1, 0) m := by
  rw [massShell_congr hE ht hf, mem_massShell, mem_massShell, hF, hF]

variable [MeasurableSpace E]

/-- Weighted graph pushforward in a future Lorentz frame, motivated by the formal notation
`δ(⟪p,p⟫ - m²) θ(⟪p,t⟫) dp`. See `massShellMeasure_eq_map` for frame independence. -/
def massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t) (m : ℝ) : Measure E :=
  (volume.withDensity (massShellDensity m)).map
    ((exists_future_linearEquiv hE ht).choose ∘ massShellPoint m)

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [BorelSpace E]

/-- The continuous functionals obtained by fixing one slot separate points. -/
lemma t2Space_of_pseudoInner (𝕜 V : Type*) [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] [PseudoInnerProductSpace 𝕜 V] : T2Space V :=
  T2Space.of_injective_continuous (f := fun x y : V ↦ pseudoInner 𝕜 y x)
    (fun _ _ h ↦ ext_pseudoInner_left fun y ↦ congrFun h y)
    (continuous_pi fun y ↦ (pseudoInnerSL (𝕜 := 𝕜) y).continuous)

section Frames

variable [MeasurableSpace X] [BorelSpace X]

/-- Changing the future frame preserves the weighted graph integral for every normalization
of Haar measure on the same spatial model. -/
lemma map_massShellPoint_eq (hE : coindex E = 1) (ht : IsTimelike t)
    (hF : ∀ p q, pseudoInner ℝ (F p) (F q) = pseudoInner ℝ p q)
    (hf : IsFutureTimelike t (F (1, 0)))
    (hG : ∀ p q, pseudoInner ℝ (G p) (G q) = pseudoInner ℝ p q)
    (hg : IsFutureTimelike t (G (1, 0))) (μ : Measure X) [μ.IsAddHaarMeasure] (m : ℝ) :
    (μ.withDensity (massShellDensity m)).map (F ∘ massShellPoint m) =
      (μ.withDensity (massShellDensity m)).map (G ∘ massShellPoint m) := by
  have := finiteDimensional_of_coindex_eq_one hE
  have := F.symm.finiteDimensional
  have : FiniteDimensional ℝ X := FiniteDimensional.of_injective
    (LinearMap.inr ℝ ℝ X) (LinearMap.inr_injective ..)
  let L := F.trans G.symm
  have he (p : ℝ × X) : G (L p) = F p := G.apply_symm_apply _
  have hL : L ∈ isometryGroup (ℝ × X) := fun p q ↦ by
    rw [← hG, he, he, hF]
  have hmem (p : ℝ × X) : L p ∈ massShell (1, 0) m ↔ p ∈ massShell (1, 0) m := by
    rw [← apply_mem_massShell_iff hE ht hG hg, he, apply_mem_massShell_iff hE ht hF hf]
  have hb : BijOn L (massShell (1, 0) m) (massShell (1, 0) m) := by
    refine ⟨fun p hp ↦ (hmem p).2 hp, L.injective.injOn, fun p hp ↦ ?_⟩
    exact ⟨L.symm p, (hmem _).1 (by rwa [L.apply_symm_apply]), L.apply_symm_apply p⟩
  have hc : Measurable (G ∘ massShellPoint m) :=
    (G.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)).measurable
  calc
    _ = (μ.withDensity (massShellDensity m)).map
        ((G ∘ massShellPoint m) ∘ massShellAction m L) := by
      apply Measure.map_congr
      filter_upwards [ae_massShellEnergy_pos μ m] with x hx
      simp only [Function.comp_apply, (massShellPoint_action hb.mapsTo hx).1, he]
    _ = _ := by
      rw [← Measure.map_map hc (continuous_massShellAction m L).measurable,
        map_massShellAction μ hL hb]

end Frames

/-- **Frame independence.** Every future Lorentz-orthonormal frame gives the same measure.
The spatial model can be any real inner product space of the appropriate dimension, which
is already implied by the frame. -/
lemma massShellMeasure_eq_map (hE : coindex E = 1) (ht : IsTimelike t)
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (hF : ∀ p q, pseudoInner ℝ (F p) (F q) = pseudoInner ℝ p q)
    (hf : IsFutureTimelike t (F (1, 0))) (m : ℝ) :
    massShellMeasure hE ht m =
      (volume.withDensity (massShellDensity m)).map (F ∘ massShellPoint m) := by
  have hd := F.finrank_eq
  have := finiteDimensional_of_coindex_eq_one hE
  rw [finrank_prod, finrank_self, ← coindex_add_index_eq_finrank E, hE] at hd
  let Y := EuclideanSpace ℝ (Fin (index E))
  let e : Y ≃ₗᵢ[ℝ] X := ((stdOrthonormalBasis ℝ X).reindex
    (finCongr (Nat.add_left_cancel hd))).repr.symm
  let G := ((LinearEquiv.refl ℝ ℝ).prodCongr e.toLinearEquiv).trans F
  have he (p : ℝ × Y) : G p = F (p.1, e p.2) := rfl
  have hG : ∀ p q, pseudoInner ℝ (G p) (G q) = pseudoInner ℝ p q := by
    intro p q
    rw [he, he, hF, prodDiff_pseudoInner, prodDiff_pseudoInner]
    exact congrArg (inner ℝ p.1 q.1 - ·) (e.inner_map_map _ _)
  have hg : IsFutureTimelike t (G (1, 0)) := by simpa only [he, map_zero] using hf
  have hvol : (volume.withDensity (massShellDensity m)).map e =
      volume.withDensity (massShellDensity m) := by
    ext A hA
    rw [Measure.map_apply e.continuous.measurable hA,
      withDensity_apply _ (e.continuous.measurable hA), withDensity_apply _ hA,
      ← e.measurePreserving.map_eq, setLIntegral_map hA (measurable_massShellDensity m)
        e.continuous.measurable]
    simp only [massShellDensity, massShellEnergy, e.norm_map]
  have hcomp : G ∘ massShellPoint m = (F ∘ massShellPoint m) ∘ e := by
    funext x
    simp only [Function.comp_apply, he, massShellPoint, massShellEnergy, e.norm_map]
  have hc : Measurable (F ∘ massShellPoint m) :=
    (F.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)).measurable
  have h := (exists_future_linearEquiv hE ht).choose_spec
  refine (map_massShellPoint_eq hE ht h.1 h.2 hG hg volume m).trans ?_
  rw [hcomp, ← Measure.map_map hc e.continuous.measurable, hvol]

/-- The measure depends on the time orientation alone. -/
lemma massShellMeasure_congr (hE : coindex E = 1) (ht : IsTimelike t)
    (hu : IsFutureTimelike t u) (m : ℝ) :
    massShellMeasure hE ht m = massShellMeasure hE hu.1 m := by
  obtain ⟨F, hF, hf⟩ := exists_future_linearEquiv hE ht
  rw [massShellMeasure_eq_map hE ht hF hf,
    massShellMeasure_eq_map hE hu.1 hF ((isFutureTimelike_congr hE ht.isCausal hu).1 hf)]

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [BorelSpace E] in
/-- Negating the mass parameter leaves the measure unchanged. -/
@[simp] lemma massShellMeasure_neg (hE : coindex E = 1) (ht : IsTimelike t) (m : ℝ) :
    massShellMeasure hE ht (-m) = massShellMeasure hE ht m := by
  have hp : massShellPoint (X := EuclideanSpace ℝ (Fin (index E))) (-m) = massShellPoint m :=
    funext (massShellPoint_neg m)
  have hd : massShellDensity (X := EuclideanSpace ℝ (Fin (index E))) (-m) = massShellDensity m :=
    funext fun x ↦ by simp [massShellDensity]
  rw [massShellMeasure, massShellMeasure, hp, hd]

/-- Every future linear isometry between Lorentz spaces transports the normalized measures. -/
lemma map_massShellMeasure_of_linearEquiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [PseudoInnerProductSpace ℝ V] [MeasurableSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [BorelSpace V] {v : V}
    (hE : coindex E = 1) (ht : IsTimelike t) (hV : coindex V = 1) (hv : IsTimelike v)
    {L : E ≃ₗ[ℝ] V} (hL : ∀ p q, pseudoInner ℝ (L p) (L q) = pseudoInner ℝ p q)
    (hl : 0 < pseudoInner ℝ (L t) v) (m : ℝ) :
    (massShellMeasure hE ht m).map L = massShellMeasure hV hv m := by
  have := finiteDimensional_of_coindex_eq_one hE
  have := t2Space_of_pseudoInner ℝ E
  obtain ⟨F, hF, hf⟩ := exists_future_linearEquiv hE ht
  have hu : IsFutureTimelike v (L t) := ⟨by rw [IsTimelike, hL]; exact ht, hl⟩
  have hG : ∀ p q, pseudoInner ℝ (F.trans L p) (F.trans L q) = pseudoInner ℝ p q :=
    fun p q ↦ (hL _ _).trans (hF p q)
  have hg : IsFutureTimelike v (F.trans L (1, 0)) := by
    apply (isFutureTimelike_congr hV hv.isCausal hu).2
    rw [LinearEquiv.trans_apply, IsFutureTimelike, IsTimelike, hL, hL]
    exact hf
  have hc : Measurable (F ∘ massShellPoint m) :=
    (F.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)).measurable
  have hlm : Measurable L := L.continuous_of_finiteDimensional.measurable
  rw [massShellMeasure_eq_map hE ht hF hf, Measure.map_map hlm hc,
    massShellMeasure_eq_map hV hv hG hg]
  rfl

section Integration

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- Nonnegative integration in any future frame. -/
lemma lintegral_massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t)
    (hF : ∀ p q, pseudoInner ℝ (F p) (F q) = pseudoInner ℝ p q)
    (hf : IsFutureTimelike t (F (1, 0))) {f : E → ℝ≥0∞}
    (hm : AEMeasurable f (massShellMeasure hE ht m)) :
    ∫⁻ p, f p ∂massShellMeasure hE ht m =
      ∫⁻ x, f (F (massShellPoint m x)) ∂volume.withDensity (massShellDensity m) := by
  rw [massShellMeasure_eq_map hE ht hF hf] at hm ⊢
  exact lintegral_map' hm
    (F.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)).measurable.aemeasurable

/-- Bochner integration in any future frame. -/
lemma integral_massShellMeasure {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hE : coindex E = 1) (ht : IsTimelike t)
    (hF : ∀ p q, pseudoInner ℝ (F p) (F q) = pseudoInner ℝ p q)
    (hf : IsFutureTimelike t (F (1, 0))) {f : E → V}
    (hm : AEStronglyMeasurable f (massShellMeasure hE ht m)) :
    ∫ p, f p ∂massShellMeasure hE ht m =
      ∫ x, f (F (massShellPoint m x)) ∂volume.withDensity (massShellDensity m) := by
  rw [massShellMeasure_eq_map hE ht hF hf] at hm ⊢
  exact integral_map
    (F.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)).measurable.aemeasurable
    hm

end Integration

/-- **Lorentz invariance**, including orientation-reversing spatial isometries. -/
lemma map_massShellMeasure_of_mem_isometryGroup (hE : coindex E = 1) (ht : IsTimelike t)
    {L : E ≃ₗ[ℝ] E} (hL : L ∈ isometryGroup E) (hl : 0 < pseudoInner ℝ (L t) t) (m : ℝ) :
    (massShellMeasure hE ht m).map L = massShellMeasure hE ht m := by
  exact map_massShellMeasure_of_linearEquiv hE ht hE ht (pseudoInner_map_map hL) hl m

/-- The proper orthochronous group preserves the massive and massless measures. -/
lemma map_massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t)
    {L : E ≃ₗ[ℝ] E} (hL : L ∈ properOrthochronousGroup t) (m : ℝ) :
    (massShellMeasure hE ht m).map L = massShellMeasure hE ht m :=
  let h := (mem_properOrthochronousGroup_iff hE ht).1 hL
  map_massShellMeasure_of_mem_isometryGroup hE ht h.1 h.2.2 m

variable [T2Space E]

/-- The shell is Borel, also at zero mass. -/
lemma measurableSet_massShell [FiniteDimensional ℝ E] (t : E) (m : ℝ) :
    MeasurableSet (massShell t m) :=
  (isClosed_eq (continuous_id.pseudoInner continuous_id) continuous_const).measurableSet.inter
    (isOpen_lt continuous_const (continuous_pseudoInner_left t)).measurableSet

/-- Concentration on the future shell, with the vertex excluded. -/
lemma ae_mem_massShell (hE : coindex E = 1) (ht : IsTimelike t) (m : ℝ) :
    ∀ᵐ p ∂massShellMeasure hE ht m, p ∈ massShell t m := by
  have := finiteDimensional_of_coindex_eq_one hE
  obtain ⟨F, hF, hf⟩ := exists_future_linearEquiv hE ht
  have hc : Measurable (F ∘ massShellPoint m) :=
    (F.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)).measurable
  rw [massShellMeasure_eq_map hE ht hF hf,
    ae_map_iff (p := fun p ↦ p ∈ massShell t m) hc.aemeasurable (measurableSet_massShell t m)]
  filter_upwards [ae_massShellEnergy_pos volume m] with x hx
  exact (apply_mem_massShell_iff hE ht hF hf _ _).2
    ((mem_massShell_prod_iff _).2 ⟨rfl, hx⟩)

omit [T2Space E] in
/-- Intrinsic frame independence. The graph homeomorphism in any future frame pushes the
spatial measure on the positive-energy locus to the pullback along the shell inclusion. -/
lemma map_massShellHomeomorph (hE : coindex E = 1) (ht : IsTimelike t)
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (hF : ∀ p q, pseudoInner ℝ (F p) (F q) = pseudoInner ℝ p q)
    (hf : IsFutureTimelike t (F (1, 0))) (m : ℝ) :
    ((volume.withDensity (massShellDensity m)).comap
      (Subtype.val : {x : X | 0 < massShellEnergy m x} → X)).map
        (fun x ↦ (⟨F (massShellHomeomorph m x).val,
          (apply_mem_massShell_iff hE ht hF hf m _).2 (massShellHomeomorph m x).property⟩ :
            massShell t m)) =
      (massShellMeasure hE ht m).comap (Subtype.val : massShell t m → E) := by
  have := t2Space_of_pseudoInner ℝ E
  have := finiteDimensional_of_coindex_eq_one hE
  have hs := measurableSet_massShell t m
  have hu : MeasurableSet {x : X | 0 < massShellEnergy m x} :=
    measurableSet_lt measurable_const (continuous_massShellEnergy m).measurable
  have hc : Measurable (F ∘ massShellPoint m) :=
    (F.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)).measurable
  have hg : Measurable (fun x : {x : X | 0 < massShellEnergy m x} ↦
      (⟨F (massShellHomeomorph m x).val,
        (apply_mem_massShell_iff hE ht hF hf m _).2 (massShellHomeomorph m x).property⟩ :
          massShell t m)) := (hc.comp measurable_subtype_coe).subtype_mk
  apply (MeasurableEmbedding.subtype_coe hs).map_injective
  rw [map_comap_subtype_coe hs, Measure.restrict_eq_self_of_ae_mem
    (ae_mem_massShell hE ht m), Measure.map_map measurable_subtype_coe hg,
      massShellMeasure_eq_map hE ht hF hf]
  have he := map_comap_subtype_coe hu
    (volume.withDensity (massShellDensity (X := X) m))
  rw [Measure.restrict_eq_self_of_ae_mem (ae_massShellEnergy_pos volume m)] at he
  exact (Measure.map_map hc measurable_subtype_coe).symm.trans (congrArg (Measure.map _) he)

/-- Topological support is the closure of the future sheet. Each open neighborhood of a shell
point pulls back to an open set meeting the positive-energy locus. -/
lemma support_massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t) (m : ℝ) :
    (massShellMeasure hE ht m).support = closure (massShell t m) := by
  refine Subset.antisymm (Measure.support_subset_of_isClosed isClosed_closure
    ((ae_mem_massShell hE ht m).mono fun _ hp ↦ subset_closure hp))
    (closure_minimal ?_ Measure.isClosed_support)
  obtain ⟨F, hF, hf⟩ := exists_future_linearEquiv hE ht
  have hc : Continuous (F ∘ massShellPoint m) :=
    F.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)
  rw [massShellMeasure_eq_map hE ht hF hf, Measure.support_eq_forall_isOpen]
  intro p hp U hU hUo
  obtain ⟨q, rfl⟩ := F.surjective p
  obtain ⟨hq, hq0⟩ := (mem_massShell_prod_iff _).1
    ((apply_mem_massShell_iff hE ht hF hf m q).1 hp)
  rw [Measure.map_apply hc.measurable hUo.measurableSet, pos_iff_ne_zero, ne_eq,
    withDensity_apply_eq_zero (measurable_massShellDensity m)]
  have he : {x : EuclideanSpace ℝ (Fin (index E)) | massShellDensity m x ≠ 0} =
      {x | 0 < massShellEnergy m x} := by
    ext x
    simp [massShellDensity, ENNReal.ofReal_eq_zero, not_le]
  rw [he]
  refine ((isOpen_lt continuous_const (continuous_massShellEnergy m) |>.inter
    (hUo.preimage hc)).measure_pos volume ⟨q.2, ?_, ?_⟩).ne'
  · exact lt_of_lt_of_eq hq0 (congrArg Prod.fst hq).symm
  · simpa only [mem_preimage, Function.comp_apply, hq] using hU

/-- The measure is nonzero exactly when the shell is inhabited. -/
lemma massShellMeasure_ne_zero_iff (hE : coindex E = 1) (ht : IsTimelike t) (m : ℝ) :
    massShellMeasure hE ht m ≠ 0 ↔ (massShell t m).Nonempty := by
  constructor
  · intro hn
    have : NeZero (massShellMeasure hE ht m) := ⟨hn⟩
    exact (ae_mem_massShell hE ht m).exists
  rintro ⟨p, hp⟩ h
  have hs : p ∈ (massShellMeasure hE ht m).support := by
    rw [support_massShellMeasure]
    exact subset_closure hp
  simp [h] at hs

omit [MeasurableSpace E] [BorelSpace E] in
/-- At nonzero mass the sheet is closed. The energy cannot vanish on the quadric. -/
lemma isClosed_massShell (hE : coindex E = 1) (ht : IsTimelike t) (hm : m ≠ 0) :
    IsClosed (massShell t m) := by
  have := finiteDimensional_of_coindex_eq_one hE
  have he : massShell t m = {p | pseudoInner ℝ p p = m ^ 2} ∩
      {p | 0 ≤ pseudoInner ℝ p t} := by
    ext p
    refine ⟨fun hp ↦ ⟨hp.1, hp.2.le⟩, fun ⟨hp, hpt⟩ ↦ ⟨hp, ?_⟩⟩
    have hu : IsTimelike p := by
      rw [IsTimelike, (hp : pseudoInner ℝ p p = m ^ 2)]
      positivity
    exact lt_of_le_of_ne hpt (hu.inner_ne_zero hE ht.isCausal).symm
  rw [he]
  exact (isClosed_eq (continuous_id.pseudoInner continuous_id) continuous_const).inter
    (isClosed_le continuous_const (continuous_pseudoInner_left t))

/-- The massive measure has full support on precisely one closed sheet. -/
lemma support_massShellMeasure_of_ne (hE : coindex E = 1) (ht : IsTimelike t) (hm : m ≠ 0) :
    (massShellMeasure hE ht m).support = massShell t m := by
  rw [support_massShellMeasure, (isClosed_massShell hE ht hm).closure_eq]

/-- Every massive future sheet carries nonzero measure, even with no spatial directions. -/
lemma massShellMeasure_ne_zero (hE : coindex E = 1) (ht : IsTimelike t) (hm : m ≠ 0) :
    massShellMeasure hE ht m ≠ 0 := by
  obtain ⟨F, hF, hf⟩ := exists_future_linearEquiv hE ht
  refine (massShellMeasure_ne_zero_iff hE ht m).2 ⟨F (massShellPoint m 0), ?_⟩
  rw [apply_mem_massShell_iff hE ht hF hf, mem_massShell_prod_iff]
  exact ⟨rfl, massShellEnergy_pos hm _⟩

/-- With at least one spatial direction the punctured null cone carries nonzero measure. -/
lemma massShellMeasure_zero_ne_zero (hE : coindex E = 1) (ht : IsTimelike t)
    (hd : 2 ≤ finrank ℝ E) : massShellMeasure hE ht 0 ≠ 0 := by
  obtain ⟨p, hp, hp0, -⟩ := exists_isNull_inner_nonpos hE ht hd
    (not_isFutureTimelike_zero (t := t))
  exact (massShellMeasure_ne_zero_iff hE ht 0).2 ⟨p, by simpa using hp0, hp.2⟩

/-- Finiteness on compact sets avoiding the vertex, and on all compact sets at nonzero mass.
The preimage is compact since spatial projection is a continuous left inverse to the chart. -/
lemma massShellMeasure_lt_top_of_isCompact (hE : coindex E = 1) (ht : IsTimelike t)
    {K : Set E} (hK : IsCompact K) (h : m ≠ 0 ∨ (0 : E) ∉ K) :
    massShellMeasure hE ht m K < ∞ := by
  have := finiteDimensional_of_coindex_eq_one hE
  obtain ⟨F, hF, hf⟩ := exists_future_linearEquiv hE ht
  let g := F ∘ massShellPoint m
  have hc : Continuous g := F.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)
  have hk : IsCompact (g ⁻¹' K) := by
    refine (hK.image F.symm.continuous_of_finiteDimensional.snd).of_isClosed_subset
      (hK.isClosed.preimage hc) fun x hx ↦ ⟨g x, hx, ?_⟩
    simp [g, massShellPoint]
  have hpos : ∀ x ∈ g ⁻¹' K, 0 < massShellEnergy m x := by
    intro x hx
    rcases eq_or_ne m 0 with rfl | hm
    · have hne : x ≠ 0 := by
        rintro rfl
        have hzero : g 0 = 0 := by
          have he : massShellPoint (X := EuclideanSpace ℝ (Fin (index E))) 0 0 = 0 :=
            Prod.ext (by simp [massShellPoint, massShellEnergy]) rfl
          simp only [g, Function.comp_apply, he, map_zero]
        exact (h.resolve_left (by simp)) (hzero ▸ (mem_preimage.mp hx))
      unfold massShellEnergy
      positivity
    exact massShellEnergy_pos hm _
  rw [massShellMeasure_eq_map hE ht hF hf, Measure.map_apply hc.measurable hK.measurableSet,
    withDensity_apply _ hk.measurableSet]
  rcases (g ⁻¹' K).eq_empty_or_nonempty with hem | hne
  · simp [hem]
  obtain ⟨a, ha, hmin⟩ := hk.exists_isMinOn hne (continuous_massShellEnergy m).continuousOn
  have hle : ∀ x ∈ g ⁻¹' K, massShellDensity m x ≤ massShellDensity m a := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    simpa only [one_div] using one_div_le_one_div_of_le
      (mul_pos two_pos (hpos a ha)) (mul_le_mul_of_nonneg_left (hmin hx) two_pos.le)

  refine lt_of_le_of_lt (setLIntegral_mono measurable_const hle) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk.measure_lt_top

/-- For any spatial Haar measure the massless density is integrable on a ball about zero
exactly outside spatial dimension one. In dimension zero the density itself is zero. -/
lemma withDensity_massShellDensity_zero_ball_lt_top_iff [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure] {r : ℝ}
    (hr : 0 < r) :
    μ.withDensity (massShellDensity 0) (Metric.ball 0 r) < ∞ ↔ finrank ℝ X ≠ 1 := by
  let f : X → ℝ := fun x ↦ 2⁻¹ * ‖x‖⁻¹
  have he : massShellDensity (X := X) 0 = fun x ↦ ENNReal.ofReal (f x) := by
    ext x
    simp [f, massShellDensity, massShellEnergy, Real.sqrt_sq, mul_comm]
  have hm : Measurable f := measurable_const.mul measurable_norm.inv
  have hn : ∀ x, 0 ≤ f x := fun x ↦ by unfold f; positivity
  have hi {ν : Measure X} : Integrable f ν ↔ HasFiniteIntegral f ν :=
    and_iff_right hm.aestronglyMeasurable
  rw [he, withDensity_apply _ measurableSet_ball,
    ← hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hn),
    ← hi]
  unfold f
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.2 (by norm_num : (2 : ℝ)⁻¹ ≠ 0))
      (fun x : X ↦ ‖x‖⁻¹)]
  by_cases hd : finrank ℝ X = 0
  · have : Subsingleton X := finrank_zero_iff.1 hd
    simp [Subsingleton.elim (α := X) _ 0, hd]
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hd)
  refine (integrableOn_fun_norm_addHaar μ (f := fun y : ℝ ↦ y⁻¹)).trans ?_
  by_cases h : finrank ℝ X = 1
  · simpa [h, Real.rpow_neg_one] using
      (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) hr)
  refine iff_of_true ?_ h
  have hd' : finrank ℝ X - 1 = finrank ℝ X - 2 + 1 := by omega
  refine ((continuous_id.pow (finrank ℝ X - 2)).integrableOn_Icc (a := 0) (b := r)
    |>.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
  intro y hy
  simp [hd', pow_succ, hy.1.ne']

omit [T2Space E] in
/-- The vertex in a Lorentz plane has neighborhoods of infinite mass at every scale.
The neighborhood need not be measurable. -/
lemma massShellMeasure_zero_eq_top_of_mem_nhds (hE : coindex E = 1) (ht : IsTimelike t)
    (hdim : finrank ℝ E = 2) {s : Set E} (hs : s ∈ 𝓝 (0 : E)) :
    massShellMeasure hE ht 0 s = ∞ := by
  have := finiteDimensional_of_coindex_eq_one hE
  obtain ⟨F, hF, hf⟩ := exists_future_linearEquiv hE ht
  let g := F ∘ massShellPoint 0
  have hc : Continuous g := F.continuous_of_finiteDimensional.comp (continuous_massShellPoint 0)
  have hg : g 0 = 0 := by simp [g, massShellPoint, massShellEnergy]
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds
    (hg.symm ▸ hs : s ∈ 𝓝 (g 0)))
  have he := coindex_add_index_eq_finrank E
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin (index E))) = 1 := by simp; omega
  rw [massShellMeasure_eq_map hE ht hF hf]
  apply top_unique
  refine le_trans ?_ ((measure_mono hsub).trans (Measure.le_map_apply hc.measurable.aemeasurable s))
  exact not_lt.1 (mt (withDensity_massShellDensity_zero_ball_lt_top_iff volume hr).1
    (not_not.2 hd))

omit [T2Space E] in
/-- The ambient compact-finiteness bound including the integrable vertex cases. -/
lemma massShellMeasure_lt_top_of_isCompact_of_ne_two (hE : coindex E = 1)
    (ht : IsTimelike t) (hdim : finrank ℝ E ≠ 2) {K : Set E} (hK : IsCompact K) :
    massShellMeasure hE ht m K < ∞ := by
  have := t2Space_of_pseudoInner ℝ E
  rcases eq_or_ne m 0 with rfl | hm
  · have := finiteDimensional_of_coindex_eq_one hE
    obtain ⟨F, hF, hf⟩ := exists_future_linearEquiv hE ht
    let g := F ∘ massShellPoint 0
    have hc : Continuous g := F.continuous_of_finiteDimensional.comp (continuous_massShellPoint 0)
    obtain ⟨r, hr, hsub⟩ :=
      (hK.image F.symm.continuous_of_finiteDimensional.snd).isBounded.exists_pos_norm_lt
    rw [massShellMeasure_eq_map hE ht hF hf, Measure.map_apply hc.measurable hK.measurableSet]
    refine lt_of_le_of_lt (measure_mono ?_)
      ((withDensity_massShellDensity_zero_ball_lt_top_iff volume hr).2 ?_)
    · intro x hx
      exact mem_ball_zero_iff.2 (hsub _ ⟨g x, hx, by simp [g, massShellPoint]⟩)
    · have he := coindex_add_index_eq_finrank E
      simp only [finrank_euclideanSpace, Fintype.card_fin, ne_eq]
      omega
  exact massShellMeasure_lt_top_of_isCompact hE ht hK (.inl hm)

omit [T2Space E] in
/-- The punctured cone of a Lorentz plane is the only shell whose ambient measure
is not regular. -/
lemma regular_massShellMeasure_iff (hE : coindex E = 1) (ht : IsTimelike t) (m : ℝ) :
    (massShellMeasure hE ht m).Regular ↔ m ≠ 0 ∨ finrank ℝ E ≠ 2 := by
  have := t2Space_of_pseudoInner ℝ E
  have := finiteDimensional_of_coindex_eq_one hE
  have : LocallyCompactSpace E := .of_finiteDimensional_of_complete ℝ E
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨rfl, hd⟩ := hbad
    obtain ⟨K, hK, hn⟩ := exists_compact_mem_nhds (0 : E)
    exact hK.measure_ne_top (massShellMeasure_zero_eq_top_of_mem_nhds hE ht hd hn)
  intro h
  have : IsFiniteMeasureOnCompacts (massShellMeasure hE ht m) := by
    refine ⟨fun _ hK ↦ h.elim (fun hm ↦ massShellMeasure_lt_top_of_isCompact hE ht hK (.inl hm))
      (fun hd ↦ massShellMeasure_lt_top_of_isCompact_of_ne_two hE ht hd hK)⟩
  have : SecondCountableTopology E :=
    (finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph.isEmbedding.secondCountableTopology
  have : TopologicalSpace.PseudoMetrizableSpace E :=
    (finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph.isEmbedding.toIsInducing
      |>.pseudoMetrizableSpace
  infer_instance

omit [T2Space E] in
/-- The massive measure is Radon on the ambient space. -/
lemma regular_massShellMeasure (hE : coindex E = 1) (ht : IsTimelike t) (hm : m ≠ 0) :
    (massShellMeasure hE ht m).Regular :=
  (regular_massShellMeasure_iff hE ht m).2 (.inl hm)

section Coordinates

attribute [local instance] ofIndefiniteDiagonal

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- On coordinate Minkowski space `Fin 1 ⊕ q → ℝ` the invariant measure is Euclidean volume in
the spatial momentum with density `1 / (2 ω_p)`, pushed along `p⃗ ↦ (ω_p, p⃗)`. -/
lemma massShellMeasure_fin_one_sum (m : ℝ) :
    massShellMeasure (coindex_fin_one_sum (q := q)) isTimelike_single m =
      ((volume : Measure (EuclideanSpace ℝ q)).withDensity (massShellDensity m)).map
        (fun x ↦ Sum.elim (fun _ ↦ massShellEnergy m x) fun i ↦ x i) := by
  let F : (ℝ × EuclideanSpace ℝ q) ≃ₗ[ℝ] (Fin 1 ⊕ q → ℝ) :=
    ((LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.prodCongr
      (WithLp.linearEquiv 2 ℝ (q → ℝ))).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin 1) q ℝ ℝ).symm
  have he (p : ℝ × EuclideanSpace ℝ q) : F p = Sum.elim (fun _ ↦ p.1) (fun i ↦ p.2 i) := rfl
  have hF (p r : ℝ × EuclideanSpace ℝ q) :
      pseudoInner ℝ (F p) (F r) = pseudoInner ℝ p r := by
    rw [pseudoInner_fin_one_sum, he, he, prodDiff_pseudoInner]
    simp only [Sum.elim_inl, Sum.elim_inr, Real.inner_apply, PiLp.inner_apply]
  have hf : IsFutureTimelike (Pi.single (Sum.inl 0) 1) (F (1, 0)) := by
    rw [IsFutureTimelike, IsTimelike, hF, pseudoInner_single_right, he]
    simp
  exact massShellMeasure_eq_map coindex_fin_one_sum isTimelike_single hF hf m

end Coordinates

end PseudoInnerProductSpace
