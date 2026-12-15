/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.HypersurfaceSeparation
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Variation.ProperTime
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TimelikeIndex

/-!
# Normal maximizers and the index inequality

A stationary reparametrization of an endpoint curve tests normality using
only second variation.

## i. Overview

A transverse field with positive submanifold index
would then increase proper time while keeping the initial point on the source.

## ii. Key results

* `TimeOrientation.lorentzianLength_le_of_eq_timeSeparationFrom`
* `inner_mfderiv_eq_zero_of_eq_timeSeparationFrom`
* `submanifoldIndexForm_nonpos_of_eq_timeSeparationFrom`
* `integral_ricci_le_of_eq_timeSeparationFrom`

## iii. Table of contents

- A. Normal maximizers and the index inequality

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.HypersurfaceSeparation`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Variation.ProperTime`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TimelikeIndex`
-/

/-!
## A. Normal maximizers and the index inequality
-/

public section

open Bundle Filter Set PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal

open Module MeasureTheory

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Length

variable [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsLorentzian I M] {o : TimeOrientation I M} {γ : ℝ → M} {b : ℝ}

local notation "S" => Icc 0 b
local notation "C" => TimeOrientation.coneStructure o

/-- A longer causal curve from the same set contradicts attainment. -/
lemma TimeOrientation.lorentzianLength_le_of_eq_timeSeparationFrom
    {P : Set M} {q : M} {d : ℝ} (hd : 0 ≤ d)
    (hm : ENNReal.ofReal d = o.timeSeparationFrom P q)
    (hb : 0 ≤ b) (hγ : (C).IsCausalCurveOn γ S) (hp : γ 0 ∈ P) (hq : γ b = q) :
    lorentzianLength I γ 0 b ≤ d := by
  apply (ENNReal.ofReal_le_ofReal_iff hd).mp
  rw [hm, ← hq]
  exact (o.lorentzianLength_le_timeSeparation hb hγ).trans
    (o.timeSeparation_le_timeSeparationFrom hp)

end Length

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsLorentzian I M] {o : TimeOrientation I M} {γ : ℝ → M} {b : ℝ}
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  {ι : N → M} {p : N} {k : TangentSpace I (ι p)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

local notation "S" => Icc 0 b
local notation "C" => TimeOrientation.coneStructure o
local notation "T" => fun t ↦ TotalSpace.snd (velocityWithin I γ S t)

/-- Endpoint inequality for a geodesic maximizing from an arbitrary set.
The endpoint curve need only visit the set along a right sequence. -/
lemma inner_velocity_nonneg_of_eq_timeSeparationFrom
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    {P : Set M}
    {c : ℝ → M} (hc : ContMDiffAt 𝓘(ℝ) I 2 c 0)
    (hP : ∃ᶠ r in 𝓝[>] (0 : ℝ), c r ∈ P)
    {w : TangentSpace I (c 0)} (hw : w ∈ (C).cone (c 0))
    (h0 : velocityWithin I γ S 0 = ⟨c 0, w⟩)
    (hmax : ENNReal.ofReal (b * √(pseudoInner ℝ w w)) = o.timeSeparationFrom P (γ b)) :
    0 ≤ pseudoInner ℝ (velocity I c 0).2 w := by
  by_contra! hlt
  have hw' : w ≠ 0 := by
    rintro rfl
    exact (C).blunt _ hw
  have hb := lt_of_velocityWithin_Icc_eq h0 hw'
  obtain ⟨δ, hs, hr, ht, hl⟩ := exists_longer_timelikeCurveOn_of_inner_velocity_neg
    hcov hint hg hc hP hw h0 hlt
  exact hl.not_ge (TimeOrientation.lorentzianLength_le_of_eq_timeSeparationFrom
    (mul_nonneg hb.le (Real.sqrt_nonneg _)) hmax hb.le ht.isCausalCurveOn hs hr)

omit [FiniteDimensional ℝ F] in
/-- A maximizing causal geodesic is normal to every twice differentiable source
parametrization at an interior initial preimage. -/
lemma inner_mfderiv_eq_zero_of_eq_timeSeparationFrom
    (hcov : cov.IsPseudoLeviCivitaConnection) (hi : ContMDiffAt J I 2 ι p)
    (hp : J.IsInteriorPoint p) (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S) (hk : k ∈ (C).cone (ι p))
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (hmax : ENNReal.ofReal (b * √(pseudoInner ℝ k k)) = o.timeSeparationFrom (range ι) (γ b))
    (u : TangentSpace J p) :
    pseudoInner ℝ k (mfderiv J I ι p u) = 0 := by
  have hnonneg (v : TangentSpace J p) : 0 ≤ pseudoInner ℝ k (mfderiv J I ι p v) := by
    obtain ⟨c, hc, hv⟩ := hp.exists_curve_velocity one_le_two v
    have hc0 : c 0 = p := congrArg TotalSpace.proj hv
    subst p
    have hu : (velocity J c 0).2 = v := TotalSpace.mk_inj.mp hv
    have h := inner_velocity_nonneg_of_eq_timeSeparationFrom hcov hint hg (hi.comp 0 hc)
      (Frequently.of_forall fun t ↦ mem_range_self (c t)) hk h0 hmax
    rw [velocity_comp_left (hi.mdifferentiableAt two_ne_zero)
      (hc.mdifferentiableAt two_ne_zero), hu] at h
    exact h.trans_eq (real_pseudoInner_comm _ _)
  have hneg := hnonneg (-u)
  rw [map_neg, pseudoInner_neg_right, neg_nonneg] at hneg
  exact le_antisymm hneg (hnonneg u)

section
variable [∀ x : N, PseudoInnerProductSpace ℝ (TangentSpace J x)]
  (h : IsIsometricImmersion J I 2 ι) (hcov : cov.IsPseudoLeviCivitaConnection)
include hcov
local notation "θ" => IsIsometricImmersion.nullExpansion h cov p k
local notation "d" => finrank ℝ F
local notation "R" => fun t ↦ CovariantDerivative.ricci cov (γ t) (T t) (T t)

/-- The submanifold index form is nonpositive on transverse fields of a
maximizer from an immersed submanifold. Piecewise regular fields are allowed. -/
lemma submanifoldIndexForm_nonpos_of_eq_timeSeparationFrom
    (hp : J.IsInteriorPoint p)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    (hk : k ∈ (C).cone (ι p))
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (V : ∀ t, TangentSpace I (γ t))
    (u : TangentSpace J p)
    (hV : IsPiecewiseContMDiffOn I.tangent 1
      (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) 0 b)
    (hv0 : (⟨γ 0, V 0⟩ : TangentBundle I M) =
      ⟨ι p, mfderiv J I ι p u⟩)
    (hvb : V b = 0)
    (hperp : ∀ t ∈ S, pseudoInner ℝ (V t) (T t) = 0)
    (hq : ENNReal.ofReal (b * √(pseudoInner ℝ k k)) = o.timeSeparationFrom (range ι) (γ b)) :
    h.submanifoldIndexForm cov p k γ 0 b u u V V ≤ 0 := by
  have hk' : k ≠ 0 := fun he ↦ (C).blunt _ (he ▸ hk)
  have hb := lt_of_velocityWithin_Icc_eq h0 hk'
  have hn := inner_mfderiv_eq_zero_of_eq_timeSeparationFrom hcov (h.contMDiff p)
    hp hint hg hk h0 hq
  by_contra! hpos
  obtain ⟨c, B, hc, hc0, hvel, hacc, hB⟩ :=
    h.exists_curve_inner_acceleration_eq_secondFundamentalFormAt cov hp u
      hn
  have he : c 0 = p := congrArg TotalSpace.proj hc0
  subst p
  have hlt : pseudoInner ℝ (cov.accelerationWithin (ι ∘ c) univ 0) k <
      cov.indexForm γ 0 b V V := by
    rw [TotalSpace.mk_inj.mp hacc, hB]
    exact sub_pos.mp hpos
  obtain ⟨X, -, he'⟩ := exists_longer_variation_of_inner_acceleration_lt_indexForm
    hcov hint hg ((h.contMDiff (c 0)).comp 0 hc) hk h0
    V hV (hvel.trans hv0.symm) hvb hperp hlt
  obtain ⟨r, hr, hr', ht, hl⟩ := he'.exists
  exact hl.not_ge (TimeOrientation.lorentzianLength_le_of_eq_timeSeparationFrom
    (mul_nonneg hb.le (Real.sqrt_nonneg _)) hq hb.le ht.isCausalCurveOn ⟨c r, hr.symm⟩ hr')

/-- The full weighted Ricci inequality on a maximizing timelike normal.
No curvature bound or causal assumption on the ambient manifold enters. -/
lemma integral_ricci_le_of_eq_timeSeparationFrom
    (hp : J.IsInteriorPoint p) (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S) (hk : k ∈ o.timecone (ι p))
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (hd : finrank ℝ E = finrank ℝ F + 1)
    (hneg : ∀ u : TangentSpace J p, u ≠ 0 → pseudoInner ℝ u u < 0)
    (hq : ENNReal.ofReal (b * √(pseudoInner ℝ k k)) = o.timeSeparationFrom (range ι) (γ b))
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f S) (hfb : f b = 0) :
    (∫ t in (0 : ℝ)..b, f t ^ 2 * R t) ≤ f 0 ^ 2 * θ +
      d * (∫ t in (0 : ℝ)..b, derivWithin f S t ^ 2) := by
  have ht := o.isTimelike_of_mem_timecone hk
  have hb := lt_of_velocityWithin_Icc_eq h0 ht.ne_zero
  have hc := o.timecone_subset_coneStructure_cone _ hk
  have hn := inner_mfderiv_eq_zero_of_eq_timeSeparationFrom hcov (h.contMDiff p)
    hp hint hg hc h0 hq
  by_contra! hlt
  obtain ⟨V, u, hV, hv0, hvb, hperp, hpos⟩ :=
    h.exists_submanifoldIndexForm_pos_of_nonnull hcov.isPseudoMetricCompatible hb hg
      h0 (ne_of_gt ht) hn hd hneg hf hfb hlt
  exact hpos.not_ge (submanifoldIndexForm_nonpos_of_eq_timeSeparationFrom h hcov hp hint hg
    hc h0 V u hV.isPiecewiseContMDiffOn hv0 hvb hperp hq)

end
end PseudoRiemannian
