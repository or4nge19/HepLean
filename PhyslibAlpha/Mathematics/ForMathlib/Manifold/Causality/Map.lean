/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.BumpEmbedding
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Relation

/-!
# Causal maps

A `C¹` map whose differential carries the cones of a cone structure into the cones of another
carries causal curves to causal curves, so it preserves O'Neill's `<` and `J`; if it also carries
timelike vectors to timelike vectors, it preserves `≪`.

## i. Overview

A `C¹` map that reflects the cones and has
a `C¹` right inverse reflects the relations. In particular isometries preserving a time orientation
preserve and reflect the causal relations.

## ii. Key results

* `IsLocallyLipschitzCurveOn.comp`: a `C¹` map keeps a curve locally Lipschitz in charts.
* `ConeStructure.IsCausalCurveOn.map`, `ConeStructure.CausalPrec.map`,
  `ConeStructure.CausalLE.map`, `ConeStructure.ChronoLT.map`: cone-preserving maps preserve the
  relations.
* `ConeStructure.CausalLE.of_map`, `ConeStructure.ChronoLT.of_map`: cone-reflecting maps with a
  `C¹` right inverse reflect them.

## iii. Table of contents

- A. Causal maps

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 14, p. 402.
-/

/-!
## A. Causal maps
-/

@[expose] public section

open Set Filter
open scoped Topology Manifold ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {φ : M → M'} {γ : ℝ → M} {s : Set ℝ}

/-- A `C¹` map keeps a curve locally Lipschitz in charts. -/
lemma IsLocallyLipschitzCurveOn.comp (hφ : ContMDiff I I' 1 φ)
    (h : IsLocallyLipschitzCurveOn I γ s) : IsLocallyLipschitzCurveOn I' (φ ∘ γ) s := by
  intro t ht
  obtain ⟨U, hU, K, -, hlip⟩ := h t ht
  obtain ⟨N, hN, A, hA⟩ := (hφ (γ t)).exists_dist_extChartAt_le le_rfl
    (mem_extChartAt_source (γ t)) (mem_extChartAt_source (φ (γ t)))
  have hsrc : φ ⁻¹' (extChartAt I' (φ (γ t))).source ∈ 𝓝 (γ t) :=
    hφ.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (φ (γ t)))
  refine ⟨U ∩ γ ⁻¹' (N ∩ φ ⁻¹' (extChartAt I' (φ (γ t))).source), inter_mem hU
    ((h.continuousOn _ ht).preimage_mem_nhdsWithin (inter_mem hN hsrc)), A * K,
    fun u hu ↦ hu.2.2, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  calc dist (extChartAt I' (φ (γ t)) (φ (γ u))) (extChartAt I' (φ (γ t)) (φ (γ v)))
      ≤ A * dist (extChartAt I (γ t) (γ u)) (extChartAt I (γ t) (γ v)) :=
        hA (γ u) hu.2.1 (γ v) hv.2.1
    _ ≤ A * (K * dist u v) := by
        gcongr
        exact hlip.dist_le_mul u hu.1 v hv.1
    _ = (A * K : ℝ≥0) * dist u v := by push_cast; ring

namespace Manifold.ConeStructure

variable {C : ConeStructure I M} {C' : ConeStructure I' M'} {p q : M}

/-- A `C¹` map carrying the cones into the cones carries causal curves to causal curves. -/
lemma IsCausalCurveOn.map (hφ : ContMDiff I I' 1 φ)
    (hφC : ∀ x, ∀ v ∈ C.cone x, mfderiv I I' φ x v ∈ C'.cone (φ x))
    (h : C.IsCausalCurveOn γ s) : C'.IsCausalCurveOn (φ ∘ γ) s := by
  refine (C'.isCausalCurveOn_iff).2 ⟨h.ordConnected, h.isLocallyLipschitzCurveOn.comp hφ, ?_⟩
  filter_upwards [h.ae_velocity_mem] with t ⟨hd, hv⟩
  have hφd := (hφ (γ t)).mdifferentiableAt one_ne_zero
  refine ⟨hφd.comp t hd, ?_⟩
  rw [velocity_comp_left hφd hd]
  exact hφC _ _ hv

/-- Cone-preserving `C¹` maps preserve O'Neill's `<`. -/
lemma CausalPrec.map (hφ : ContMDiff I I' 1 φ)
    (hφC : ∀ x, ∀ v ∈ C.cone x, mfderiv I I' φ x v ∈ C'.cone (φ x)) (h : C.CausalPrec p q) :
    C'.CausalPrec (φ p) (φ q) := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  exact ⟨φ ∘ γ, hγ.map hφ hφC, rfl, rfl⟩

/-- **Cone-preserving `C¹` maps preserve `J`** (O'Neill, p. 402, for isometries). -/
lemma CausalLE.map (hφ : ContMDiff I I' 1 φ)
    (hφC : ∀ x, ∀ v ∈ C.cone x, mfderiv I I' φ x v ∈ C'.cone (φ x)) (h : C.CausalLE p q) :
    C'.CausalLE (φ p) (φ q) := by
  unfold CausalLE at h
  induction h with
  | refl => exact C'.causalLE_refl _
  | tail _ h ih => exact ih.trans (h.map hφ hφC).causalLE

/-- A `C¹` map carrying the timelike cones into the timelike cones carries timelike curves to
timelike curves. At a parameter of a closed piece of `φ ∘ γ`, the velocity within the piece is that
within a closed piece of `γ` through the parameter, mapped by `dφ`. -/
lemma IsTimelikeCurveOn.map (hφ : ContMDiff I I' 1 φ)
    (hφT : ∀ x, ∀ v ∈ C.timelike.cone x, mfderiv I I' φ x v ∈ C'.timelike.cone (φ x))
    (h : C.IsTimelikeCurveOn γ s) : C'.IsTimelikeCurveOn (φ ∘ γ) s := by
  refine ⟨IsPiecewiseConeCurveOn.ordConnected h, fun a b hab ↦
    hφ.comp_isPiecewiseContMDiffOn (IsPiecewiseConeCurveOn.isPiecewiseContMDiffOn h a b hab),
    fun c d hcd hsub hφγ t ht ↦ ?_⟩
  have hpw := IsPiecewiseConeCurveOn.isPiecewiseContMDiffOn h c d hsub
  obtain ⟨c', d', hc', hd', htc', htd', hcd', hγ'⟩ : ∃ c' d', c ≤ c' ∧ d' ≤ d ∧ c' ≤ t ∧ t ≤ d' ∧
      c' < d' ∧ ContMDiffOn 𝓘(ℝ) I 1 γ (Icc c' d') := by
    rcases ht.2.lt_or_eq with htd | rfl
    · obtain ⟨d', ⟨hd', hγd'⟩, htd'⟩ := (((hpw.mono ht.1 le_rfl).eventually_contMDiffOn_Icc_left
        htd).and self_mem_nhdsWithin).exists
      exact ⟨t, d', ht.1, hd', le_rfl, le_of_lt htd', htd', hγd'⟩
    · obtain ⟨c', ⟨hc', hγc'⟩, hc't⟩ := ((hpw.eventually_contMDiffOn_Icc_right hcd).and
        self_mem_nhdsWithin).exists
      exact ⟨c', _, hc', le_rfl, le_of_lt hc't, le_rfl, hc't, hγc'⟩
  have ht' : t ∈ Icc c' d' := ⟨htc', htd'⟩
  have hv := IsPiecewiseConeCurveOn.velocityWithin_mem h c' d' hcd'
    ((Icc_subset_Icc hc' hd').trans hsub) hγ' t ht'
  rw [← velocityWithin_subset (Icc_subset_Icc hc' hd') (uniqueDiffOn_Icc hcd' t ht')
    ((hφγ t ht).mdifferentiableWithinAt one_ne_zero), velocityWithin_comp_left
    ((hφ (γ t)).mdifferentiableAt one_ne_zero) ((hγ' t ht').mdifferentiableWithinAt one_ne_zero)
    (uniqueDiffOn_Icc hcd' t ht')]
  exact hφT _ _ hv

/-- **Timelike-cone-preserving `C¹` maps preserve `≪`**. -/
lemma ChronoLT.map (hφ : ContMDiff I I' 1 φ)
    (hφT : ∀ x, ∀ v ∈ C.timelike.cone x, mfderiv I I' φ x v ∈ C'.timelike.cone (φ x))
    (h : C.ChronoLT p q) : C'.ChronoLT (φ p) (φ q) := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  exact ⟨φ ∘ γ, hγ.map hφ hφT, rfl, rfl⟩

omit [IsManifold I 1 M] [IsManifold I' 1 M'] in
/-- A right inverse of a cone-reflecting map is cone-preserving: `dφ (dψ w) = w`. -/
lemma mfderiv_mem_of_rightInverse {S : ∀ x : M, Set (TangentSpace I x)}
    {S' : ∀ y : M', Set (TangentSpace I' y)} {ψ : M' → M} (hφ : ContMDiff I I' 1 φ)
    (hψ : ContMDiff I' I 1 ψ) (hφψ : ∀ y, φ (ψ y) = y)
    (hφS : ∀ x (v : TangentSpace I x), mfderiv I I' φ x v ∈ S' (φ x) → v ∈ S x) {y : M'}
    {w : TangentSpace I' y} (hw : w ∈ S' y) : mfderiv I' I ψ y w ∈ S (ψ y) := by
  have hid : φ ∘ ψ = id := funext hφψ
  have h := tangentMap_comp_at (I := I') (I' := I) (I'' := I') ⟨y, w⟩
    ((hφ (ψ y)).mdifferentiableAt one_ne_zero) ((hψ y).mdifferentiableAt one_ne_zero)
  rw [hid, tangentMap_id, id_eq] at h
  refine hφS _ _ ?_
  have hmem : (⟨y, w⟩ : TangentBundle I' M') ∈ {z : TangentBundle I' M' | z.2 ∈ S' z.1} := hw
  rw [h] at hmem
  exact hmem

/-- **Cone-reflecting maps with a `C¹` right inverse reflect `J`**: if `dφ v` in a cone forces `v`
in a cone and `φ ∘ ψ = id`, then `y ≤ y'` gives `ψ y ≤ ψ y'`. -/
lemma CausalLE.of_map {ψ : M' → M} (hφ : ContMDiff I I' 1 φ) (hψ : ContMDiff I' I 1 ψ)
    (hφψ : ∀ y, φ (ψ y) = y)
    (hφC : ∀ x (v : TangentSpace I x), mfderiv I I' φ x v ∈ C'.cone (φ x) → v ∈ C.cone x)
    {y y' : M'} (h : C'.CausalLE y y') : C.CausalLE (ψ y) (ψ y') :=
  h.map hψ fun _ _ hw ↦ mfderiv_mem_of_rightInverse (S := fun x ↦ (C.cone x : Set _))
    (S' := fun y ↦ (C'.cone y : Set _)) hφ hψ hφψ hφC hw

/-- **Timelike-cone-reflecting maps with a `C¹` right inverse reflect `≪`**. -/
lemma ChronoLT.of_map {ψ : M' → M} (hφ : ContMDiff I I' 1 φ) (hψ : ContMDiff I' I 1 ψ)
    (hφψ : ∀ y, φ (ψ y) = y)
    (hφT : ∀ x (v : TangentSpace I x), mfderiv I I' φ x v ∈ C'.timelike.cone (φ x) →
      v ∈ C.timelike.cone x)
    {y y' : M'} (h : C'.ChronoLT y y') : C.ChronoLT (ψ y) (ψ y') :=
  h.map hψ fun _ _ hw ↦ mfderiv_mem_of_rightInverse (S := fun x ↦ (C.timelike.cone x : Set _))
    (S' := fun y ↦ (C'.timelike.cone y : Set _)) hφ hψ hφψ hφT hw

end Manifold.ConeStructure
