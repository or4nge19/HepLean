/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.IndexForm

/-!
# Index integrals across breaks

The values of the differentiands at finitely many break points do not affect the integral.

## i. Overview

The density on each piece can therefore be computed with the covariant derivative and
velocity within that piece, retaining its one-sided endpoint values.

## ii. Key results

* `CovariantDerivative.intervalIntegrable_indexFormIntegrand_of_isPiecewiseContMDiffOn`
  gives integrability on the common refinement of two finite sets of breaks.
* `CovariantDerivative.indexForm_add_adjacent` splits a piecewise index integral at any
  parameter, including a break point.
* `CovariantDerivative.exists_pairing_of_isPiecewiseContMDiffOn` solves the scalar endpoint
  problem for the index form on every closed regular piece.

## iii. Table of contents

- A. Index integrals across breaks

## iv. References

* `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`
-/

/-!
## A. Index integrals across breaks
-/

public section

open Bundle Set Filter Module MeasureTheory
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

variable {a b c d : ℝ}

/-- To establish a transitive property on a closed interval with finitely many marked points,
it suffices to establish it on every subinterval without an interior marked point. -/
lemma Finset.induction_Icc_of_forall_notMem_Ioo (S : Finset ℝ) (hab : a ≤ b)
    {P : ℝ → ℝ → Prop}
    (hjoin : ∀ x y z, a ≤ x → x ≤ y → y ≤ z → z ≤ b → P x y → P y z → P x z)
    (hpiece : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ t ∈ S, t ∉ Set.Ioo x y) → P x y) :
    P a b := by
  induction S using Finset.induction_on generalizing a b with
  | empty => exact hpiece a b le_rfl hab le_rfl (by simp)
  | @insert t S _ ih =>
    by_cases ht : t ∈ Set.Ioo a b
    · refine hjoin a t b le_rfl ht.1.le ht.2.le le_rfl
        (ih ht.1.le (fun x y z hx xy yz hz ↦ hjoin x y z hx xy yz (hz.trans ht.2.le)) ?_)
        (ih ht.2.le (fun x y z hx xy yz hz ↦ hjoin x y z (ht.1.le.trans hx) xy yz hz) ?_)
      · intro x y hx xy hy hs
        refine hpiece x y hx xy (hy.trans ht.2.le) fun u hu ↦ ?_
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact fun h ↦ (not_lt.mpr hy) h.2
        · exact hs u hu
      · intro x y hx xy hy hs
        refine hpiece x y (ht.1.le.trans hx) xy hy fun u hu ↦ ?_
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact fun h ↦ (not_lt.mpr hx) h.1
        · exact hs u hu
    · refine ih hab hjoin fun x y hx xy hy hs ↦ hpiece x y hx xy hy fun u hu ↦ ?_
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact fun h ↦ ht (Set.Ioo_subset_Ioo hx hy h)
      · exact hs u hu

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1] {γ : ℝ → M}
  {U V W : ∀ t, TangentSpace I (γ t)} {s : Set ℝ}

/-- Restricting the derivative domain to a closed interval preserves the index density in
its interior, without any regularity assumption. -/
lemma indexFormIntegrand_eqOn_Ioo (hs : Icc c d ⊆ s) :
    EqOn (cov.indexFormIntegrand γ (Icc c d) V W) (cov.indexFormIntegrand γ s V W) (Ioo c d) := by
  intro t ht
  have he : Icc c d =ᶠ[𝓝 t] s := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
    exact iff_of_true hu (hs hu)
  have hv : (velocityWithin I γ (Icc c d) t).2 = (velocityWithin I γ s t).2 :=
    TotalSpace.mk_inj.mp (velocityWithin_congr_set (I := I) (γ := γ) he)
  simp only [indexFormIntegrand, cov.covDerivWithin_congr_set he, hv]

/-- Integrating the original density over a subinterval computes the index form on the
subinterval with the one-sided derivatives there. -/
lemma indexForm_eq_integral_of_subset (hcd : c ≤ d) (hs : Icc c d ⊆ s) :
    cov.indexForm γ c d V W = ∫ t in c..d, cov.indexFormIntegrand γ s V W t := by
  rw [indexForm, uIcc_of_le hcd]
  exact intervalIntegral.integral_congr_Ioo_of_le hcd (cov.indexFormIntegrand_eqOn_Ioo hs)

variable [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]

/-- Piecewise `C¹` lifts give an integrable index density. The domain for the derivatives
can be any set containing the interval of integration. -/
lemma intervalIntegrable_indexFormIntegrand_of_isPiecewiseContMDiffOn
    (hab : a ≤ b) (hs : Icc a b ⊆ s)
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) a b)
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, W t⟩ : TangentBundle I M)) a b) :
    IntervalIntegrable (cov.indexFormIntegrand γ s V W) volume a b := by
  obtain ⟨-, S, hS⟩ := hV
  obtain ⟨-, T, hT⟩ := hW
  refine (S ∪ T).induction_Icc_of_forall_notMem_Ioo hab
    (P := fun x y ↦ IntervalIntegrable (cov.indexFormIntegrand γ s V W) volume x y)
    (fun _ _ _ _ _ _ _ hx hy ↦ hx.trans hy) ?_
  intro x y hx xy hy h
  rcases xy.eq_or_lt with rfl | hxy
  · exact IntervalIntegrable.refl
  have hv := hS x y hx hy fun u hu ↦ h u (Finset.mem_union_left _ hu)
  have hw := hT x y hx hy fun u hu ↦ h u (Finset.mem_union_right _ hu)
  have hc := cov.continuousOn_indexFormIntegrand (uniqueDiffOn_Icc hxy) hv hw
  refine (hc.intervalIntegrable_of_Icc hxy.le).congr_uIoo ?_
  rw [uIoo_of_lt hxy]
  exact cov.indexFormIntegrand_eqOn_Ioo ((Icc_subset_Icc hx hy).trans hs)

/-- Additivity under subdivision for piecewise `C¹` fields, including subdivisions at breaks. -/
lemma indexForm_add_adjacent (hac : a ≤ c) (hcb : c ≤ b)
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) a b)
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, W t⟩ : TangentBundle I M)) a b) :
    cov.indexForm γ a c V W + cov.indexForm γ c b V W = cov.indexForm γ a b V W := by
  have hl : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb
  have hr : Icc c b ⊆ Icc a b := Icc_subset_Icc hac le_rfl
  rw [cov.indexForm_eq_integral_of_subset hac hl, cov.indexForm_eq_integral_of_subset hcb hr,
    indexForm, uIcc_of_le (hac.trans hcb)]
  exact intervalIntegral.integral_add_adjacent_intervals
    (cov.intervalIntegrable_indexFormIntegrand_of_isPiecewiseContMDiffOn hac hl
      (hV.mono le_rfl hcb) (hW.mono le_rfl hcb))
    (cov.intervalIntegrable_indexFormIntegrand_of_isPiecewiseContMDiffOn hcb hr
      (hV.mono hac le_rfl) (hW.mono hac le_rfl))

end CovariantDerivative

namespace PseudoRiemannian

/-- An indefinite integral can be differentiated up to both ends of a piece on which the
integrand admits a continuous representative on the closure. The representative need only
agree on the interior, allowing jumps of the original integrand. -/
lemma hasDerivWithinAt_integral_of_eqOn_Ioo {L G : ℝ → ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (hL : IntervalIntegrable L volume a d) (hG : ContinuousOn G (Icc c d))
    (he : EqOn L G (Ioo c d)) {t : ℝ} (ht : t ∈ Icc c d) :
    HasDerivWithinAt (fun x ↦ ∫ u in a..x, L u) (G t) (Icc c d) t := by
  let F (u : ℝ) := G (projIcc c d hcd u)
  have hc : Continuous F := (continuousOn_iff_continuous_domRestrict.mp hG).comp continuous_projIcc
  have hf (u : ℝ) (hu : u ∈ Icc c d) : F u = G u := by
    simp only [F, projIcc_of_mem hcd hu]
  have hprim := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable c t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [hf t ht] at hprim
  refine (hprim.const_add (∫ u in a..c, L u)).hasDerivWithinAt.congr_of_mem (fun x hx ↦ ?_) ht
  have h₁ : IntervalIntegrable L volume a c := hL.mono_set (by
    simp only [uIcc_of_le hac, uIcc_of_le (hac.trans hcd)]
    exact Icc_subset_Icc le_rfl hcd)
  have h₂ : IntervalIntegrable L volume c x := hL.mono_set (by
    simp only [uIcc_of_le hx.1, uIcc_of_le (hac.trans hcd)]
    exact Icc_subset_Icc hac hx.2)
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  refine congrArg ((∫ u in a..c, L u) + ·) (intervalIntegral.integral_congr_Ioo_of_le hx.1 ?_)
  intro u hu
  have hu' := Ioo_subset_Ioo le_rfl hx.2 hu
  exact (he hu').trans (hf u (Ioo_subset_Icc_self hu')).symm

end PseudoRiemannian

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1] {γ : ℝ → M}
  {V W : ∀ t, TangentSpace I (γ t)}

/-- Longitudinal acceleration pairing for the piecewise index integral. Each closed regular
piece has its own one-sided derivative of the same scalar function at a break. The sum of that
derivative and the local density is the same constant on every piece. -/
lemma exists_pairing_of_isPiecewiseContMDiffOn (hab : a < b)
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) a b)
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, W t⟩ : TangentBundle I M)) a b)
    (B : ℝ) :
    ∃ q : ℝ → ℝ, q a = B ∧ q b = 0 ∧
      ∀ c d, a ≤ c → c < d → d ≤ b →
        ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (Icc c d) →
        ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, W t⟩ : TangentBundle I M)) (Icc c d) →
        ContDiffOn ℝ 1 q (Icc c d) ∧ ∀ t ∈ Icc c d,
          HasDerivWithinAt q ((cov.indexForm γ a b V W - B) / (b - a) -
            cov.indexFormIntegrand γ (Icc c d) V W t) (Icc c d) t := by
  let L := cov.indexFormIntegrand γ (Icc a b) V W
  let m := (cov.indexForm γ a b V W - B) / (b - a)
  let q (t : ℝ) := B + m * (t - a) - ∫ u in a..t, L u
  refine ⟨q, by simp [q], ?_, fun c d hac hcd hdb hv hw ↦ ?_⟩
  · unfold q m
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne'), indexForm, uIcc_of_le hab.le]
    unfold L
    ring
  · have hL : IntervalIntegrable L volume a d :=
      cov.intervalIntegrable_indexFormIntegrand_of_isPiecewiseContMDiffOn
        (hac.trans hcd.le) (Icc_subset_Icc le_rfl hdb) (hV.mono le_rfl hdb) (hW.mono le_rfl hdb)
    have hG := cov.continuousOn_indexFormIntegrand (uniqueDiffOn_Icc hcd) hv hw
    have hd (t : ℝ) (ht : t ∈ Icc c d) : HasDerivWithinAt q
        (m - cov.indexFormIntegrand γ (Icc c d) V W t) (Icc c d) t := by
      have hp := hasDerivWithinAt_integral_of_eqOn_Ioo hac hcd.le hL hG
        (cov.indexFormIntegrand_eqOn_Ioo (Icc_subset_Icc hac hdb)).symm ht
      have hm := (((hasDerivAt_id' t).sub_const a).const_mul m).const_add B
      simpa only [mul_one, Pi.sub_def] using! hm.hasDerivWithinAt.sub hp
    refine ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hcd)).mpr
      ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, ?_⟩, hd⟩
    exact (continuousOn_const.sub hG).congr fun t ht ↦
      (hd t ht).derivWithin (uniqueDiffOn_Icc hcd t ht)

end CovariantDerivative
