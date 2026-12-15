/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.MaximizingCorner
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.MaximalCausalCurve
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NormalGenerator
public import Mathlib.Order.Monotone.Union

/-!
# Maximizers and the Avez–Seifert theorem

In a convex open set, replace the two arcs on either side of any chosen point
by radial geodesics.

## i. Overview

Rigidity at the join and uniqueness in the convex set put
that point on the radial geodesic between the original endpoints. Normal coordinates
recover the continuous parameter even for a null arc. A finite subdivision and
uniqueness for the spray continue the affine parameter across all joins.

## ii. Key results

* `IsPseudoLeviCivitaConnection.exists_pos_smul_of_add_eq_timeSeparation`
* `IsPseudoLeviCivitaConnection.exists_isGeodesicOn_reparam`
* `IsPseudoLeviCivitaConnection.exists_isGeodesicOn_timeSeparation`
* `IsPseudoLeviCivitaConnection.exists_isGeodesicOn_timeSeparation_of_causalLE`

## iii. Table of contents

- A. Maximizers and the Avez–Seifert theorem

## iv. References

* E. Minguzzi, *Lorentzian causality theory*, Theorems 2.9, 2.20 and 4.123.
-/

/-!
## A. Maximizers and the Avez–Seifert theorem
-/

public section

open Bundle Set Filter MeasureTheory Manifold
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace CovariantDerivative

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] [IsLorentzian I M]
  {o : TimeOrientation I M} {γ α β : ℝ → M} {a b c : ℝ} {V : Set M}

local notation "C" => TimeOrientation.coneStructure o

local notation "J" => Icc (0 : ℝ) 1

/-- Two consecutive geodesics realizing the separation by their total length
have positively proportional velocities at an interior join. -/
lemma IsPseudoLeviCivitaConnection.exists_pos_smul_of_add_eq_timeSeparation
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (ha : cov.IsGeodesicOn α J) (hb : cov.IsGeodesicOn β J)
    (hc : (C).IsCausalCurveOn α J) (hd : (C).IsCausalCurveOn β J)
    (he : α 1 = β 0) (hint : I.IsInteriorPoint (α 1))
    (hmax : ENNReal.ofReal (lorentzianLength I α 0 1 + lorentzianLength I β 0 1) =
      o.timeSeparation (α 0) (β 1)) :
    ∃ r : ℝ, 0 < r ∧ velocityWithin I β J 0 =
      ⟨α 1, r • (velocityWithin I α J 1).2⟩ := by
  let η := fun t : ℝ ↦ β (1 * t + -1)
  have hp : (fun t : ℝ ↦ 1 * t + -1) ⁻¹' J = Icc 1 2 := by
    rw [preimage_mul_add_Icc one_pos]
    norm_num
  have hh := hd.comp_mul_add_of_pos one_pos (-1)
  have hg := hb.comp_mul_add 1 (-1)
  have hv := hb.velocityWithin_comp_mul_add 1 (-1) (t := 1)
    (by rw [hp]; exact left_mem_Icc.mpr one_le_two)
  rw [hp] at hh hg hv
  have ht : α 1 = η 1 := by simp [η, he]
  let ζ := (Iic (1 : ℝ)).piecewise α η
  have hl : EqOn α ζ J := fun _ hx ↦ (piecewise_eq_of_mem _ _ _ hx.2).symm
  have hu : EqOn η ζ (Icc 1 2) := (eqOn_piecewise_Iic ht).mono Icc_subset_Ici_self
  have hz := (hc.congr hl).union_Icc (hh.congr hu)
  have hlen : lorentzianLength I η 1 2 = lorentzianLength I β 0 1 := by
    have hk := lorentzianLength_comp_mul_add (γ := β) (d := -1) one_pos one_le_two
      (by
        rw [(by norm_num : (1 : ℝ) * 1 + -1 = 0), (by norm_num : (1 : ℝ) * 2 + -1 = 1)]
        exact hd.ae_velocity_mem.mono fun _ h ↦ h.1)
    exact hk.trans (congrArg₂ (lorentzianLength I β) (by norm_num) (by norm_num))
  have hm : ENNReal.ofReal (lorentzianLength I ζ 0 2) = o.timeSeparation (ζ 0) (ζ 2) := by
    rw [← hz.isLocallyLipschitzCurveOn.lorentzianLength_add zero_le_one one_le_two,
      ← lorentzianLength_congr zero_le_one hl, ← lorentzianLength_congr one_le_two hu, hlen,
      ← hl (left_mem_Icc.mpr zero_le_one), ← hu (right_mem_Icc.mpr one_le_two),
      (by norm_num [η] : η 2 = β 1)]
    exact hmax
  have h1 := right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨r, hr, h⟩ := hcov.exists_pos_smul_of_maximizing zero_lt_one one_lt_two hz
    (by rw [← hl h1]; exact hint) (ha.congr hl.symm) (hg.congr hu.symm) hm
  have hv' : velocityWithin I η (Icc 1 2) 1 = velocityWithin I β J 0 := by
    have hx : (1 : ℝ) * 1 + -1 = 0 := by norm_num
    refine hv.trans ?_
    exact (congrArg (fun t ↦ (⟨β t, (1 : ℝ) • (velocityWithin I β J t).2⟩ :
      TangentBundle I M)) hx).trans (TotalSpace.mk_inj.mpr (one_smul ℝ _))
  have he' := velocityWithin_congr_of_mem (I := I) (fun _ hx ↦ hl hx) h1
  refine ⟨r, hr, hv'.symm.trans ((velocityWithin_congr_of_mem
    (fun _ hx ↦ hu hx) (left_mem_Icc.mpr one_le_two)).trans ?_)⟩
  exact (TotalSpace.mk_inj.mpr h).trans (congrArg
    (fun z : TangentBundle I M ↦ (⟨z.proj, r • z.2⟩ : TangentBundle I M)) he'.symm)

/-- Join two maximizing segments by a positive affine rescaling on each side.
Both parametrization identities hold throughout the closed unit interval. -/
lemma IsPseudoLeviCivitaConnection.exists_isGeodesicOn_join
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (ha : cov.IsGeodesicOn α J) (hb : cov.IsGeodesicOn β J)
    (hc : (C).IsCausalCurveOn α J) (hd : (C).IsCausalCurveOn β J)
    (he : α 1 = β 0) (hint : I.IsInteriorPoint (α 1))
    (hmax : ENNReal.ofReal (lorentzianLength I α 0 1 + lorentzianLength I β 0 1) =
      o.timeSeparation (α 0) (β 1)) :
    ∃ (δ : ℝ → M) (r : ℝ), 0 < r ∧ cov.IsGeodesicOn δ J ∧ (C).IsCausalCurveOn δ J ∧
      (∀ t ∈ J, δ (t / (1 + r)) = α t) ∧
      (∀ t ∈ J, δ ((1 + r * t) / (1 + r)) = β t) ∧
      lorentzianLength I δ 0 1 = lorentzianLength I α 0 1 + lorentzianLength I β 0 1 := by
  have : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  obtain ⟨r, hr, hv⟩ :=
    hcov.exists_pos_smul_of_add_eq_timeSeparation ha hb hc hd he hint hmax
  have hr' : 0 < 1 + r := by positivity
  let v := velocityWithin I α J 0
  let u := maximalIntegralCurve cov.geodesicSpray v 1
  let z : TangentBundle I M := ⟨v.proj, (1 + r) • v.2⟩
  have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have h1 := right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hdom := ha.subset_geodesicDomain isPreconnected_Icc h0 h1
  have hu : velocityWithin I α J 1 = u :=
    ((eqOn_maximalIntegralCurve cov.contMDiff_geodesicSpray_one
      isPreconnected_Icc h0 rfl ha).2 h1).symm
  have hw : velocityWithin I β J 0 = ⟨u.proj, r • u.2⟩ :=
    hv.trans (congrArg (fun w : TangentBundle I M ↦ (⟨w.proj, r • w.2⟩ : TangentBundle I M)) hu)
  have hjoin (t) (ht : t ∈ J) : 1 + r * t ∈ cov.geodesicDomain v ∧
      cov.maximalGeodesic v (1 + r * t) = β t := by
    have ht' := hb.subset_geodesicDomain isPreconnected_Icc h0 ht
    have heq := hb.eqOn_maximalGeodesic isPreconnected_Icc h0 ht
    rw [hw] at ht' heq
    have hrt := (cov.mem_geodesicDomain_smul (v := u)).mp ht'
    obtain ⟨h, h'⟩ := maximalIntegralCurve_add cov.contMDiff_geodesicSpray_one hdom hrt
    exact ⟨h, (congrArg TotalSpace.proj h'.symm).trans
      ((cov.maximalGeodesic_smul_apply (v := u) r t).symm.trans heq.symm)⟩
  have hz : (1 : ℝ) ∈ cov.geodesicDomain z := by
    apply (cov.mem_geodesicDomain_smul (v := v)).mpr
    simpa using (hjoin 1 h1).1
  obtain ⟨hg, hvel⟩ := cov.isGeodesicOn_maximalGeodesic_Icc zero_lt_one hz
  have hm := hcov.isPseudoMetricCompatible
  refine ⟨_, r, hr, hg, hg.isCausalCurveOn hm ordConnected_Icc h0 ?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun w : TangentBundle I M ↦ w.2 ∈ (C).cone w.proj) hvel).mpr
      (((C).cone _).smul_mem hr' (ha.velocityWithin_mem_cone hm hc zero_lt_one h0))
  · intro t ht
    exact (cov.maximalGeodesic_smul_apply (v := v) _ _).trans
      ((congrArg (cov.maximalGeodesic v) (mul_div_cancel₀ t hr'.ne')).trans
        (ha.eqOn_maximalGeodesic isPreconnected_Icc h0 ht).symm)
  · intro t ht
    exact (cov.maximalGeodesic_smul_apply (v := v) _ _).trans
      ((congrArg (cov.maximalGeodesic v) (mul_div_cancel₀ _ hr'.ne')).trans (hjoin t ht).2)
  · let F := fun w : TangentBundle I M ↦ √(pseudoInner ℝ w.2 w.2)
    have hvel' : F (velocityWithin I (cov.maximalGeodesic z) J 0) =
        (1 + r) * F v := (congrArg F hvel).trans
      ((sqrt_inner_smul (1 + r) v.2).trans (by rw [abs_of_pos hr']))
    have hb' : F (velocityWithin I β J 0) = r * F v := by
      refine (congrArg F hv).trans ((sqrt_inner_smul r _).trans ?_)
      rw [abs_of_pos hr]
      exact congrArg (fun a : ℝ ↦ r * √a)
        (ha.pseudoInner_velocityWithin_eq hm ha.isParallelOn_velocityWithin
          ordConnected_Icc h0 h1)
    rw [hg.lorentzianLength_eq hm zero_le_one, ha.lorentzianLength_eq hm zero_le_one,
      hb.lorentzianLength_eq hm zero_le_one, sub_zero, one_mul, one_mul, one_mul]
    exact hvel'.trans (by rw [add_mul, one_mul, ← hb'])

/-- Replacing a maximizing arc inside a convex neighbourhood by the radial geodesic
preserves the length, even when it vanishes. -/
lemma IsConvexOpen.exists_isGeodesicOn_eq_length (hV : cov.IsConvexOpen V)
    (hcov : cov.IsPseudoLeviCivitaConnection) (hab : a < b)
    (hγ : (C).IsCausalCurveOn γ (Icc a b)) (hmap : MapsTo γ (Icc a b) V)
    (hmax : ENNReal.ofReal (lorentzianLength I γ a b) = o.timeSeparation (γ a) (γ b)) :
    ∃ δ : ℝ → M, cov.IsGeodesicOn δ J ∧ (C).IsCausalCurveOn δ J ∧
      MapsTo δ J V ∧ δ 0 = γ a ∧ δ 1 = γ b ∧
      lorentzianLength I δ 0 1 = lorentzianLength I γ a b := by
  obtain ⟨δ, hg, hc, hm, ha, hb, -, hl⟩ :=
    hV.exists_isGeodesicOn_maximizing hcov hγ hab hmap
  have h := o.lorentzianLength_le_timeSeparation zero_le_one hc
  rw [ha, hb, ← hmax, ENNReal.ofReal_le_ofReal_iff (lorentzianLength_nonneg _ hab.le)] at h
  exact ⟨δ, hg, hc, hm, ha, hb, h.antisymm hl⟩

/-- In a convex open set, every point of a maximizing causal curve lies on the
radial geodesic between the endpoints. -/
lemma IsConvexOpen.exists_smul_logAt_of_maximizing (hV : cov.IsConvexOpen V)
    (hcov : cov.IsPseudoLeviCivitaConnection) (hab : a < b)
    (hγ : (C).IsCausalCurveOn γ (Icc a b)) (hmap : MapsTo γ (Icc a b) V)
    (hmax : ENNReal.ofReal (lorentzianLength I γ a b) = o.timeSeparation (γ a) (γ b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ s ∈ J, cov.logAt (γ a) (cov.normalDomain (γ a) V) (γ t) =
      s • cov.logAt (γ a) (cov.normalDomain (γ a) V) (γ b) := by
  have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have h1 := right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have ha := hmap (left_mem_Icc.mpr hab.le)
  have hb := hmap (right_mem_Icc.mpr hab.le)
  have hU := hV.isNormalDomain_normalDomain ha
  rcases ht.1.eq_or_lt with rfl | hat
  · exact ⟨0, h0, hU.logAt_self.trans (zero_smul _ _).symm⟩
  rcases ht.2.eq_or_lt with rfl | htb
  · exact ⟨1, h1, (one_smul _ _).symm⟩
  have hl : Icc a t ⊆ Icc a b := Icc_subset_Icc_right htb.le
  have hr : Icc t b ⊆ Icc a b := Icc_subset_Icc_left hat.le
  obtain ⟨α, hg, hc, hm, hα, hα', hlen⟩ := hV.exists_isGeodesicOn_eq_length hcov hat
    (hγ.mono hl ordConnected_Icc) (hmap.mono_left hl)
    (o.lorentzianLength_eq_timeSeparation_of_subset hγ hmax le_rfl hat.le htb.le)
  obtain ⟨β, hg', hc', hm', hβ, hβ', hlen'⟩ := hV.exists_isGeodesicOn_eq_length hcov htb
    (hγ.mono hr ordConnected_Icc) (hmap.mono_left hr)
    (o.lorentzianLength_eq_timeSeparation_of_subset hγ hmax hat.le htb.le le_rfl)
  obtain ⟨δ, r, hr₀, hgδ, -, hleft, hright, -⟩ :=
    hcov.exists_isGeodesicOn_join hg hg' hc hc' (hα'.trans hβ.symm)
      (hV.isInteriorPoint (hm h1)) (by
        rw [hlen, hlen', hγ.isLocallyLipschitzCurveOn.lorentzianLength_add hat.le htb.le,
          hα, hβ', hmax])
  have hr' : 0 < 1 + r := by positivity
  have hδ : MapsTo δ J V := by
    intro x hx
    let y := x * (1 + r)
    have hy : 0 ≤ y := mul_nonneg hx.1 hr'.le
    have hy' : y ≤ 1 + r := mul_le_of_le_one_left hr'.le hx.2
    have he : y / (1 + r) = x := mul_div_cancel_right₀ _ hr'.ne'
    rcases le_total y 1 with h | h
    · rw [← he, hleft y ⟨hy, h⟩]
      exact hm ⟨hy, h⟩
    · have hq : (y - 1) / r ∈ J :=
        ⟨div_nonneg (sub_nonneg.mpr h) hr₀.le, (div_le_one hr₀).mpr (by linarith)⟩
      have heq := hright _ hq
      rw [mul_div_cancel₀ _ hr₀.ne', (by ring : 1 + (y - 1) = y), he] at heq
      rw [heq]
      exact hm' hq
  have hδ₀ : δ 0 = γ a := by simpa using (hleft 0 h0).trans hα
  have hδ₁ : δ 1 = γ b := by simpa [div_self hr'.ne'] using (hright 1 h1).trans hβ'
  have heq := (hU.velocityWithin_eq_and_eqOn hgδ hδ₀ hδ₁
    (by rw [hV.image_normalDomain ha]; exact hδ)).2
  have hs : 1 / (1 + r) ∈ J := ⟨by positivity, (div_le_one hr').mpr (by linarith)⟩
  have he := ((hleft 1 h1).trans hα').symm.trans (heq hs)
  refine ⟨_, hs, ?_⟩
  rw [he, hU.logAt_expAt (hU.smul_mem (logAt_mem (hV.mem_image_normalDomain ha hb))
    hs.1 hs.2)]

/-- Local rigidity of a maximizing causal curve. The radial coordinate is the
ratio of two norms in a single tangent space, independent of the causal type. -/
lemma IsConvexOpen.exists_strictMonoOn_of_maximizing (hV : cov.IsConvexOpen V)
    (hcov : cov.IsPseudoLeviCivitaConnection) (hab : a < b)
    (hγ : (C).IsCausalCurveOn γ (Icc a b)) (hmap : MapsTo γ (Icc a b) V)
    (hmax : ENNReal.ofReal (lorentzianLength I γ a b) = o.timeSeparation (γ a) (γ b)) :
    ∃ (δ : ℝ → M) (f : ℝ → ℝ), cov.IsGeodesicOn δ J ∧ (C).IsCausalCurveOn δ J ∧
      ContinuousOn f (Icc a b) ∧ StrictMonoOn f (Icc a b) ∧ f a = 0 ∧ f b = 1 ∧
      (∀ t ∈ Icc a b, γ t = δ (f t)) ∧
      lorentzianLength I δ 0 1 = lorentzianLength I γ a b := by
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := IsManifold.of_le (n := 3) (by norm_num)
  have : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) := ‹ContMDiffCovariantDerivative cov 1›
  obtain ⟨δ, hg, hc, hm, h₀, h₁, hlen⟩ := hV.exists_isGeodesicOn_eq_length hcov hab hγ hmap hmax
  have ha := hmap (left_mem_Icc.mpr hab.le)
  have hU := hV.isNormalDomain_normalDomain ha
  have heq := (hU.velocityWithin_eq_and_eqOn hg h₀ h₁
    (by rw [hV.image_normalDomain ha]; exact hm)).2
  let L : M → E := cov.logAt (γ a) (cov.normalDomain (γ a) V)
  let f := fun t ↦ ‖L (γ t)‖ / ‖L (γ b)‖
  have hv : (cov.displacement V (γ a, γ b)).2 ≠ 0 := by
    intro he
    have hc' := hV.displacement_mem_of_isCausalCurveOn hcov hγ hab hmap
    rw [he] at hc'
    exact (C).blunt _ hc'
  have hn : ‖L (γ b)‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hfa : f a = 0 := by
    have hz : L (γ a) = 0 := hU.logAt_self
    unfold f
    rw [hz, norm_zero, zero_div]
  have hfb : f b = 1 := div_self hn
  have hf : ContinuousOn f (Icc a b) := by
    have hL : ContinuousOn L V := by
      have h := (hU.contMDiffOn_logAt (n := 1) le_rfl).continuousOn
      rwa [hV.image_normalDomain ha] at h
    exact (hL.comp hγ.continuousOn hmap).norm.div_const _
  have he (t) (ht : t ∈ Icc a b) : γ t = δ (f t) := by
    obtain ⟨s, hs, hs'⟩ := hV.exists_smul_logAt_of_maximizing hcov hab hγ hmap hmax ht
    have h : L (γ t) = s • L (γ b) := hs'
    have hft : f t = s := by
      unfold f
      rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, mul_div_cancel_right₀ _ hn]
    rw [hft, heq hs]
    exact (expAt_logAt (hV.mem_image_normalDomain ha (hmap ht))).symm.trans
      (congrArg (cov.expAt (γ a)) hs')
  have hinj {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s < t) :
      γ s ≠ γ t := by
    have hsub := Icc_subset_Icc hs.1 ht.2
    have h := hV.displacement_mem_of_isCausalCurveOn hcov
      (hγ.mono hsub ordConnected_Icc) hst (hmap.mono_left hsub)
    intro he'
    rw [← he', hV.displacement_self (hmap hs)] at h
    exact (C).blunt _ h
  refine ⟨δ, f, hg, hc, hf, hf.strictMonoOn_of_injOn_Icc hab.le
    (by rw [hfa, hfb]; exact zero_le_one) ?_, hfa, hfb, he, hlen⟩
  intro s hs t ht hst
  have h : γ s = γ t := by rw [he s hs, he t ht, hst]
  exact le_antisymm (le_of_not_gt fun h' ↦ hinj ht hs h' h.symm)
    (le_of_not_gt fun h' ↦ hinj hs ht h' h)

/-- Continue two local affine parametrizations through a maximizing join.
The original parameter need only be related to each by an increasing homeomorphism. -/
lemma IsPseudoLeviCivitaConnection.exists_strictMonoOn_join
    (hcov : cov.IsPseudoLeviCivitaConnection) (hab : a < b) (hbc : b < c)
    (hγ : (C).IsCausalCurveOn γ (Icc a c)) (hint : I.IsInteriorPoint (γ b))
    (hmax : ENNReal.ofReal (lorentzianLength I γ a c) = o.timeSeparation (γ a) (γ c))
    {f g : ℝ → ℝ}
    (hα : cov.IsGeodesicOn α J) (hca : (C).IsCausalCurveOn α J)
    (hf : ContinuousOn f (Icc a b)) (hf' : StrictMonoOn f (Icc a b))
    (hfa : f a = 0) (hfb : f b = 1) (he : ∀ t ∈ Icc a b, γ t = α (f t))
    (hl : lorentzianLength I α 0 1 = lorentzianLength I γ a b)
    (hβ : cov.IsGeodesicOn β J) (hcb : (C).IsCausalCurveOn β J)
    (hg : ContinuousOn g (Icc b c)) (hg' : StrictMonoOn g (Icc b c))
    (hgb : g b = 0) (hgc : g c = 1) (he' : ∀ t ∈ Icc b c, γ t = β (g t))
    (hl' : lorentzianLength I β 0 1 = lorentzianLength I γ b c) :
    ∃ (δ : ℝ → M) (u : ℝ → ℝ), cov.IsGeodesicOn δ J ∧ (C).IsCausalCurveOn δ J ∧
      ContinuousOn u (Icc a c) ∧ StrictMonoOn u (Icc a c) ∧ u a = 0 ∧ u c = 1 ∧
      (∀ t ∈ Icc a c, γ t = δ (u t)) ∧
      lorentzianLength I δ 0 1 = lorentzianLength I γ a c := by
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have hb' := left_mem_Icc.mpr hbc.le
  have hc := right_mem_Icc.mpr hbc.le
  have h₀ : α 0 = γ a := by rw [he a ha, hfa]
  have h₁ : α 1 = γ b := by rw [he b hb, hfb]
  have h₂ : β 0 = γ b := by rw [he' b hb', hgb]
  have h₃ : β 1 = γ c := by rw [he' c hc, hgc]
  have hlen := hγ.isLocallyLipschitzCurveOn.lorentzianLength_add hab.le hbc.le
  obtain ⟨δ, r, hr, hδ, hcd, hleft, hright, hsum⟩ :=
    hcov.exists_isGeodesicOn_join hα hβ hca hcb (h₁.trans h₂.symm)
      (by rw [h₁]; exact hint) (by rw [hl, hl', hlen, h₀, h₃, hmax])
  have hr' : 0 < 1 + r := by positivity
  let F := fun t ↦ f t / (1 + r)
  let G := fun t ↦ (1 + r * g t) / (1 + r)
  let u := (Iic b).piecewise F G
  have hF : EqOn F u (Icc a b) := fun _ hx ↦ (piecewise_eq_of_mem _ _ _ hx.2).symm
  have hG : EqOn G u (Icc b c) :=
    (eqOn_piecewise_Iic (by simp [F, G, hfb, hgb] : F b = G b)).mono Icc_subset_Ici_self
  have hs : StrictMonoOn u (Icc a b) := by
    intro x hx y hy hxy
    rw [← hF hx, ← hF hy]
    exact div_lt_div_of_pos_right (hf' hx hy hxy) hr'
  have ht : StrictMonoOn u (Icc b c) := by
    intro x hx y hy hxy
    rw [← hG hx, ← hG hy]
    exact div_lt_div_of_pos_right
      (add_lt_add_right (mul_lt_mul_of_pos_left (hg' hx hy hxy) hr) _) hr'
  have hu : ContinuousOn u (Icc a b) := (hf.div_const _).congr hF.symm
  have hv : ContinuousOn u (Icc b c) :=
    (continuousOn_const.add (continuousOn_const.mul hg)).div_const _ |>.congr hG.symm
  refine ⟨δ, u, hδ, hcd, ?_, ?_, ?_, ?_, ?_, by rw [hsum, hl, hl', hlen]⟩
  · rw [← Icc_union_Icc_eq_Icc hab.le hbc.le]
    exact hu.union_of_isClosed hv isClosed_Icc isClosed_Icc
  · rw [← Icc_union_Icc_eq_Icc hab.le hbc.le]
    exact hs.union ht (isGreatest_Icc hab.le) (isLeast_Icc hbc.le)
  · rw [← hF ha]; simp [F, hfa]
  · rw [← hG hc]; simp [G, hgc, hr'.ne']
  · intro t h
    rcases le_total t b with h' | h'
    · have htb : t ∈ Icc a b := ⟨h.1, h'⟩
      have hft := hf'.monotoneOn.mapsTo_Icc htb
      rw [hfa, hfb] at hft
      rw [← hF htb, he t htb]
      exact (hleft _ hft).symm
    · have hbt : t ∈ Icc b c := ⟨h', h.2⟩
      have hgt := hg'.monotoneOn.mapsTo_Icc hbt
      rw [hgb, hgc] at hgt
      rw [← hG hbt, he' t hbt]
      exact (hright _ hgt).symm

/-- **Rigidity of maximizing causal curves** (Minguzzi, Theorem 2.20).
The order isomorphism tracks every event of the original curve, including
the endpoints and any repetitions. Only its image must avoid the boundary. -/
lemma IsPseudoLeviCivitaConnection.exists_isGeodesicOn_reparam
    (hcov : cov.IsPseudoLeviCivitaConnection) (hab : a < b)
    (hγ : (C).IsCausalCurveOn γ (Icc a b))
    (hint : ∀ t ∈ Icc a b, I.IsInteriorPoint (γ t))
    (hmax : ENNReal.ofReal (lorentzianLength I γ a b) = o.timeSeparation (γ a) (γ b)) :
    ∃ (δ : ℝ → M) (σ : Icc a b ≃o unitInterval),
      cov.IsGeodesicOn δ J ∧ (C).IsCausalCurveOn δ J ∧
      (∀ t : Icc a b, γ t = δ (σ t)) ∧
      ENNReal.ofReal (lorentzianLength I δ 0 1) = o.timeSeparation (γ a) (γ b) := by
  choose V _ hγV hV using fun t : Icc a b ↦
    cov.exists_isConvexOpen_subset (hint _ t.2) (univ_mem : univ ∈ 𝓝 (γ t))
  have hc : Continuous fun t : Icc a b ↦ γ t := continuousOn_iff_continuous_domRestrict.mp
    hγ.continuousOn
  obtain ⟨t, h0, hmono, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (c := fun i ↦ (fun u : Icc a b ↦ γ u) ⁻¹' V i) hab.le
    (fun i ↦ (hV i).isOpen.preimage hc) (fun u _ ↦ mem_iUnion.mpr ⟨u, hγV u⟩)
  have hstep (n : ℕ) (hn : a < (t n).val) :
      ∃ (δ : ℝ → M) (f : ℝ → ℝ), cov.IsGeodesicOn δ J ∧ (C).IsCausalCurveOn δ J ∧
        ContinuousOn f (Icc a (t n).val) ∧ StrictMonoOn f (Icc a (t n).val) ∧
        f a = 0 ∧ f (t n) = 1 ∧ (∀ s ∈ Icc a (t n).val, γ s = δ (f s)) ∧
        lorentzianLength I δ 0 1 = lorentzianLength I γ a (t n) := by
    induction n with
    | zero => exact (hn.ne h0.symm).elim
    | succ n ih =>
      have hle : (t n).val ≤ (t (n + 1)).val := hmono (Nat.le_succ n)
      rcases hle.eq_or_lt with he | hlt
      · rw [← he] at hn ⊢
        exact ih hn
      obtain ⟨i, hi⟩ := hsub n
      have hseg := ordConnected_Icc.out (t n).2 (t (n + 1)).2
      have hmap : MapsTo γ (Icc (t n).val (t (n + 1)).val) (V i) := fun x hx ↦
        hi (a := ⟨x, hseg hx⟩) hx
      have ht := (t (n + 1)).2.2
      have hlocal := (hV i).exists_strictMonoOn_of_maximizing hcov hlt
        (hγ.mono hseg ordConnected_Icc) hmap
        (o.lorentzianLength_eq_timeSeparation_of_subset hγ hmax (t n).2.1 hlt.le ht)
      rcases (t n).2.1.eq_or_lt with he | hlt'
      · rwa [← he] at hlocal
      obtain ⟨α, f, ha, hca, hf, hf', hfa, hfb, he, hl⟩ := ih hlt'
      obtain ⟨β, g, hb, hcb, hg, hg', hgb, hgc, he', hl'⟩ := hlocal
      exact hcov.exists_strictMonoOn_join hlt' hlt
        (hγ.mono (Icc_subset_Icc_right ht) ordConnected_Icc) (hint _ (t n).2)
        (o.lorentzianLength_eq_timeSeparation_of_subset hγ hmax le_rfl hn.le ht)
        ha hca hf hf' hfa hfb he hl hb hcb hg hg' hgb hgc he' hl'
  have htm : (t m).val = b := hm m le_rfl
  have h := hstep m (htm.symm ▸ hab)
  rw [htm] at h
  obtain ⟨δ, f, hg, hd, hf, hf', ha, hb, he, hl⟩ := h
  have h₀ := left_mem_Icc.mpr hab.le
  have h₁ := right_mem_Icc.mpr hab.le
  have hmap := hf'.monotoneOn.mapsTo_Icc
  have hsurj := hf.surjOn_Icc h₀ h₁
  rw [ha, hb] at hmap hsurj
  let F : Icc a b → unitInterval := fun x ↦ ⟨f x, hmap x.2⟩
  have hF : StrictMono F := fun x y hxy ↦ hf' x.2 y.2 hxy
  have hS : Function.Surjective F := by
    intro y
    obtain ⟨x, hx, hxy⟩ := hsurj y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact ⟨δ, StrictMono.orderIsoOfSurjective F hF hS, hg, hd, fun x ↦ he x x.2,
    (congrArg ENNReal.ofReal hl).trans hmax⟩

/-- **Avez–Seifert** (Minguzzi, Theorem 4.123). Every nontrivial causal relation
in a globally hyperbolic spacetime is realized by a maximizing causal geodesic. -/
lemma IsPseudoLeviCivitaConnection.exists_isGeodesicOn_timeSeparation
    [BoundarylessManifold I M] (hcov : cov.IsPseudoLeviCivitaConnection)
    (hG : (C).IsGloballyHyperbolic) {p q : M} (hpq : (C).CausalPrec p q) :
    ∃ δ : ℝ → M, cov.IsGeodesicOn δ J ∧ (C).IsCausalCurveOn δ J ∧
      δ 0 = p ∧ δ 1 = q ∧
      ENNReal.ofReal (lorentzianLength I δ 0 1) = o.timeSeparation p q := by
  have : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 1) zero_le
  obtain ⟨Γ, hΓ, h₀, h₁, hm⟩ := o.exists_isCausalPath_timeSeparation hG hpq
  let γ := IccExtend zero_le_one Γ
  have ha : γ 0 = p := (IccExtend_val _ Γ 0).trans h₀
  have hb : γ 1 = q := (IccExtend_val _ Γ 1).trans h₁
  have hγ : (C).IsCausalCurveOn γ J := hΓ
  obtain ⟨δ, σ, hg, hc, he, hl⟩ := hcov.exists_isGeodesicOn_reparam zero_lt_one hγ
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) (by rw [ha, hb]; exact hm)
  rw [ha, hb] at hl
  have h0 := he ⊥
  have h1 := he ⊤
  rw [σ.map_bot] at h0
  rw [σ.map_top] at h1
  exact ⟨δ, hg, hc, h0.symm.trans ha, h1.symm.trans hb, hl⟩

/-- Avez–Seifert for the reflexive causal order. The diagonal is realized on a
singleton interval, since the causal cone excludes the zero vector. -/
lemma IsPseudoLeviCivitaConnection.exists_isGeodesicOn_timeSeparation_of_causalLE
    [BoundarylessManifold I M] (hcov : cov.IsPseudoLeviCivitaConnection)
    (hG : (C).IsGloballyHyperbolic) {p q : M} (hpq : (C).CausalLE p q) :
    ∃ (δ : ℝ → M) (b : ℝ), 0 ≤ b ∧ cov.IsGeodesicOn δ (Icc 0 b) ∧
      (C).IsCausalCurveOn δ (Icc 0 b) ∧ δ 0 = p ∧ δ b = q ∧
      ENNReal.ofReal (lorentzianLength I δ 0 b) = o.timeSeparation p q := by
  rcases (C).causalLE_iff.mp hpq with rfl | h
  · refine ⟨fun _ ↦ p, 0, le_rfl, isGeodesicOn_const _, ⟨ordConnected_Icc, ?_, ?_⟩,
      rfl, rfl, ?_⟩
    · intro t _
      exact ⟨univ, univ_mem, 0, fun _ _ ↦ mem_extChartAt_source p,
        LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩
    · simp
    · simp [o.timeSeparation_eq_zero (hG.isCausal p)]
  obtain ⟨δ, hg, hc, ha, hb, hm⟩ := hcov.exists_isGeodesicOn_timeSeparation hG h
  exact ⟨δ, 1, zero_le_one, hg, hc, ha, hb, hm⟩

end CovariantDerivative
