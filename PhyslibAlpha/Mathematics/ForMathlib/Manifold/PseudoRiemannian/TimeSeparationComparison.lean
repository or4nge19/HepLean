/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LengthComparison
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TimeSeparation

/-!
# Time separation and ambient proper time

A map into a Lorentz vector space whose differential preserves future causality
and does not decrease proper time bounds the lengths of locally Lipschitz segments
by the proper time of their ambient displacements.

## i. Overview

In a Lorentz vector space the
bound is sharp on every causal pair.

## ii. Key results

* `lorentzianLength_le_sqrt_inner_sub`
* `timeSeparation_eq_top_of_chronoLT_self`
* `isCausalCurveOn_lineMap`
* `timeSeparation_ofField_const`

## iii. Table of contents

- A. Time separation and ambient proper time

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LengthComparison`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TimeSeparation`
-/

/-!
## A. Time separation and ambient proper time
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral Manifold Manifold.ConeStructure
open scoped Manifold Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {γ δ : ℝ → M} {a b c : ℝ}

open PseudoInnerProductSpace

namespace PseudoRiemannian.TimeOrientation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [PseudoInnerProductSpace ℝ W] {τ : W}

section Comparison

variable [IsManifold I 1 M] [IsLorentzian I M]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  (o : TimeOrientation I M)

/-- Ambient displacement bounds the length of a rough causal curve when the differential
preserves the future cone and dominates the metric on that cone. -/
lemma lorentzianLength_le_sqrt_inner_sub
    (hW : PseudoInnerProductSpace.coindex W = 1) (ht : IsTimelike τ)
    {ι : M → W} (hι : ContMDiff I 𝓘(ℝ, W) 1 ι)
    (hC : ∀ x, ∀ v ∈ o.coneStructure.cone x, IsFutureCausal τ (mvfderiv I ι x v))
    (hg : ∀ x, ∀ v ∈ o.coneStructure.cone x,
      pseudoInner ℝ v v ≤ pseudoInner ℝ (mvfderiv I ι x v) (mvfderiv I ι x v))
    (hab : a ≤ b) (hγ : o.coneStructure.IsCausalCurveOn γ (Icc a b)) :
    lorentzianLength I γ a b ≤
      √(pseudoInner ℝ (ι (γ b) - ι (γ a)) (ι (γ b) - ι (γ a))) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  have := finiteDimensional_of_isLorentzian (I := I) (γ a)
  have hc := (causalPrec_of_isCausalCurveOn hγ h).isFutureCausal_sub hW ht hι hC
  refine hc.le_sqrt_inner_of_forall ht fun u hu ↦ ?_
  let l := pseudoInnerSL (𝕜 := ℝ) u
  have hlip := isLocallyLipschitzCurveOn_iff_locallyLipschitzOn.1
    (hγ.isLocallyLipschitzCurveOn.comp hι)
  obtain ⟨K, hK⟩ := hlip.exists_lipschitzOnWith_of_compact isCompact_Icc
  rw [← uIcc_of_le h.le] at hK
  have ha := (l.lipschitzWith.comp_lipschitzOnWith hK).absolutelyContinuousOnInterval
  have he : pseudoInner ℝ (ι (γ b) - ι (γ a)) u =
      ∫ t in a..b, deriv (l ∘ ι ∘ γ) t := by
    rw [ha.integral_deriv_eq_sub, real_pseudoInner_comm, pseudoInner_sub_right]
    rfl
  rw [he, lorentzianLength, ← intervalIntegral.integral_mul_const]
  refine integral_mono_ae_restrict h.le
    (((intervalIntegrable_iff_integrableOn_Icc_of_le h.le).2
      hγ.isLocallyLipschitzCurveOn.integrableOn_sqrt_inner_velocity).mul_const _)
    ha.intervalIntegrable_deriv ?_
  filter_upwards [hγ.ae_velocity_mem] with t ⟨hd, hv⟩
  have hd' := l.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_comp_velocity ((hι _).mdifferentiableAt one_ne_zero) hd)
  rw [hd'.deriv]
  refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hg _ _ hv))
    (Real.sqrt_nonneg _)).trans ?_
  exact ((hC _ _ hv).sqrt_mul_sqrt_le_inner hW ht hu.isFutureCausal).trans_eq
    (real_pseudoInner_comm _ _)

/-- A single closed timelike curve gives infinite separation on its causal past
times its causal future. -/
lemma timeSeparation_eq_top_of_chronoLT_self {p q x : M}
    (hp : o.coneStructure.CausalLE p x) (h : o.coneStructure.ChronoLT x x)
    (hq : o.coneStructure.CausalLE x q) : o.timeSeparation p q = ∞ := by
  have htop : o.timeSeparation x x = ∞ := by
    by_contra hn
    have hlt := ENNReal.add_lt_add_left hn (o.timeSeparation_pos_of_chronoLT h)
    rw [add_zero] at hlt
    exact hlt.not_ge (o.add_timeSeparation_le h.causalLE h.causalLE)
  exact top_unique (htop.ge.trans ((le_add_self.trans (o.add_timeSeparation_le hp h.causalLE)).trans
    (le_self_add.trans (o.add_timeSeparation_le hp hq))))

end Comparison

attribute [local instance] tangentPseudoInnerProductSpace

/-- The affine segment of a nonzero future causal displacement is a causal curve. -/
lemma isCausalCurveOn_lineMap (hW : PseudoInnerProductSpace.coindex W = 1)
    (ht : IsTimelike τ) {p q : W} (hpq : IsFutureCausal τ (q - p)) :
    letI := isLorentzian_vectorSpace W hW
    (ofField (I := 𝓘(ℝ, W)) (fun _ ↦ τ) (continuous_mk_const τ)
      fun _ ↦ ht).coneStructure.IsCausalCurveOn (fun s : ℝ ↦ p + s • (q - p)) (Icc 0 1) := by
  let _ := isLorentzian_vectorSpace W hW
  have hd : ContMDiff 𝓘(ℝ) 𝓘(ℝ, W) 1 (fun s : ℝ ↦ p + s • (q - p)) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  refine (IsPiecewiseConeCurveOn.of_contMDiffOn ordConnected_Icc hd.contMDiffOn le_rfl
    ?_).isCausalCurveOn
  intro _ _ _ hsub t ht'
  rw [((hd t).mdifferentiableAt one_ne_zero).velocityWithin_eq
    (uniqueDiffOn_Icc zero_lt_one t (hsub ht')), velocity_model_space,
    (hasDerivAt_add_smul_sub p q t).deriv]
  exact mem_coneStructure_ofField_cone.2 hpq

/-- On a Lorentz vector space, causal separation is exactly the proper time of the
displacement. The supremum over all locally Lipschitz competitors is realized by a line. -/
lemma timeSeparation_ofField_const (hW : PseudoInnerProductSpace.coindex W = 1)
    (ht : IsTimelike τ) {p q : W} (hpq : IsFutureCausal τ (q - p)) :
    (letI := isLorentzian_vectorSpace W hW
     (ofField (I := 𝓘(ℝ, W)) (fun _ ↦ τ) (continuous_mk_const τ)
       fun _ ↦ ht).timeSeparation p q) = ENNReal.ofReal (√(pseudoInner ℝ (q - p) (q - p))) := by
  let _ := isLorentzian_vectorSpace W hW
  let o := ofField (I := 𝓘(ℝ, W)) (fun _ ↦ τ) (continuous_mk_const τ) fun _ ↦ ht
  have hC : ∀ x, ∀ v ∈ o.coneStructure.cone x, IsFutureCausal τ (mvfderiv 𝓘(ℝ, W) id x v) := by
    intro x v hv
    rw [mvfderiv_eq_fderiv, fderiv_id]
    exact mem_coneStructure_ofField_cone.1 hv
  have hg : ∀ x, ∀ v ∈ o.coneStructure.cone x, pseudoInner ℝ v v ≤
      pseudoInner ℝ (mvfderiv 𝓘(ℝ, W) id x v) (mvfderiv 𝓘(ℝ, W) id x v) := by
    intro x v _
    rw [mvfderiv_eq_fderiv, fderiv_id]
    exact le_rfl
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨γ, hγ, rfl, rfl, rfl⟩
    exact ENNReal.ofReal_le_ofReal (o.lorentzianLength_le_sqrt_inner_sub
      hW ht contMDiff_id hC hg zero_le_one hγ)
  · simpa [lorentzianLength_lineMap] using
      o.lorentzianLength_le_timeSeparation zero_le_one (isCausalCurveOn_lineMap hW ht hpq)

end PseudoRiemannian.TimeOrientation
