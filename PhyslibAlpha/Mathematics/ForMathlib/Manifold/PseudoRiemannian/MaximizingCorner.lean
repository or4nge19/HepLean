/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CausalLength

/-!
# Rigidity at a maximizing corner

The squared radial distance from a point on the incoming segment has a smooth
upper support along the outgoing segment, given by the square of the broken
length.

## i. Overview

The one-sided derivative forces equality in reversed Cauchy–Schwarz.
This argument includes null and mixed corners without a push-up assumption.

## ii. Key results

* `IsGeodesicOn.velocityWithin_mem_cone` upgrades almost everywhere causality
  to pointwise causality at both ends of a geodesic.
* `IsPseudoLeviCivitaConnection.exists_pos_smul_of_maximizing` rules out a
  change of direction at an interior join.

## iii. Table of contents

- A. Rigidity at a maximizing corner

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CausalLength`
-/

/-!
## A. Rigidity at a maximizing corner
-/

public section

open Bundle Set Filter MeasureTheory Manifold
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Equality in reversed Cauchy–Schwarz forces a common ray, including when
either vector is null. Compare the vectors at equal pairing with a time axis. -/
lemma PseudoInnerProductSpace.IsFutureCausal.exists_pos_smul_of_inner_le
    {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [PseudoInnerProductSpace ℝ W] {t v w : W} (hW : coindex W = 1) (ht : IsTimelike t)
    (hv : IsFutureCausal t v) (hw : IsFutureCausal t w)
    (h : pseudoInner ℝ v w ≤ √(pseudoInner ℝ v v) * √(pseudoInner ℝ w w)) :
    ∃ r : ℝ, 0 < r ∧ w = r • v := by
  let r := pseudoInner ℝ w t / pseudoInner ℝ v t
  have hr : 0 < r := div_pos hw.2 hv.2
  refine ⟨r, hr, ?_⟩
  have hp : pseudoInner ℝ t (w - r • v) = 0 := by
    unfold r
    rw [real_pseudoInner_comm, pseudoInner_sub_left, real_pseudoInner_smul_left,
      div_mul_cancel₀ _ hv.2.ne', sub_self]
  by_contra hn
  have hneg := inner_self_neg_of_inner_eq_zero hW ht hp (sub_ne_zero.mpr hn)
  rw [pseudoInner_sub_left, pseudoInner_sub_right, real_pseudoInner_smul_left,
    pseudoInner_sub_right, pseudoInner_smul_right, pseudoInner_smul_right,
    real_pseudoInner_comm v w] at hneg
  have hs := sq_nonneg (√(pseudoInner ℝ w w) - r * √(pseudoInner ℝ v v))
  rw [sub_sq, mul_pow, Real.sq_sqrt hw.1.1, Real.sq_sqrt hv.1.1] at hs
  linarith [mul_le_mul_of_nonneg_left h hr.le]

namespace CovariantDerivative

section Geodesic

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] [IsLorentzian I M]
  {o : TimeOrientation I M} {γ : ℝ → M} {a b : ℝ}

local notation "C" => TimeOrientation.coneStructure o

omit [ContMDiffCovariantDerivative cov 1] in
/-- A causal geodesic has future causal velocity everywhere, including at the endpoints. -/
lemma IsGeodesicOn.velocityWithin_mem_cone [ContMDiffCovariantDerivative cov 0]
    (hg : cov.IsGeodesicOn γ (Icc a b)) (hm : cov.IsPseudoMetricCompatible)
    (hγ : (C).IsCausalCurveOn γ (Icc a b)) (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b) :
    (velocityWithin I γ (Icc a b) t).2 ∈ (C).cone (γ t) := by
  have hv := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hγ.ae_velocity_mem
  let : NeZero (volume.restrict (Ioo a b)) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'⟩
  obtain ⟨u, ⟨-, hu⟩, h⟩ := (hv.and (ae_restrict_mem measurableSet_Ioo)).exists
  refine hg.isParallelOn_velocityWithin.mem_cone hm ordConnected_Icc
    (hg.contMDiffOn_one (uniqueDiffOn_Icc hab)) (Ioo_subset_Icc_self h) ht ?_
  exact (congrArg (fun z : TangentBundle I M ↦ z.2 ∈ (C).cone z.proj)
    (velocityWithin_of_mem_nhds (Icc_mem_nhds h.1 h.2))).mpr hu

omit [T2Space M] [ContMDiffCovariantDerivative cov 1] [IsLorentzian I M] in
/-- The length of any subinterval is its affine duration times the speed at
any point of the original geodesic. -/
lemma IsGeodesicOn.lorentzianLength_eq_mul_of_mem (hg : cov.IsGeodesicOn γ (Icc a b))
    (hm : cov.IsPseudoMetricCompatible) {s t u : ℝ} (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) (hu : u ∈ Icc a b) :
    lorentzianLength I γ s t = (t - s) * √(pseudoInner ℝ
      (velocityWithin I γ (Icc a b) u).2 (velocityWithin I γ (Icc a b) u).2) := by
  rcases hst.eq_or_lt with rfl | h
  · simp [lorentzianLength]
  have hsub := Icc_subset_Icc hs ht
  have hmem := left_mem_Icc.mpr h.le
  have hv := velocityWithin_subset hsub (uniqueDiffOn_Icc h _ hmem)
    (hg.mdifferentiableWithinAt (hsub hmem))
  rw [(hg.mono hsub (uniqueDiffOn_Icc h)).lorentzianLength_eq hm h.le]
  refine congrArg (fun z : TangentBundle I M ↦ (t - s) * √(pseudoInner ℝ z.2 z.2)) hv |>.trans ?_
  exact congrArg (fun z : ℝ ↦ (t - s) * √z)
    (hg.pseudoInner_velocityWithin_eq hm hg.isParallelOn_velocityWithin
      ordConnected_Icc hu (hsub hmem))

omit [ContMDiffCovariantDerivative cov 1] in
/-- A causal geodesic of positive length has future timelike velocity everywhere,
including at both endpoints. -/
lemma IsGeodesicOn.velocityWithin_mem_timecone_of_lorentzianLength_pos
    [ContMDiffCovariantDerivative cov 0] (hg : cov.IsGeodesicOn γ (Icc a b))
    (hm : cov.IsPseudoMetricCompatible) (hγ : (C).IsCausalCurveOn γ (Icc a b))
    (hl : 0 < lorentzianLength I γ a b) {t : ℝ} (ht : t ∈ Icc a b) :
    (velocityWithin I γ (Icc a b) t).2 ∈ o.timecone (γ t) := by
  have hab : a < b := (ht.1.trans ht.2).lt_of_ne (by rintro rfl; simp [lorentzianLength] at hl)
  obtain ⟨τ, hτ, hv⟩ := o.mem_coneStructure_cone.mp (hg.velocityWithin_mem_cone hm hγ hab ht)
  rw [o.timecone_eq_of_mem hτ]
  rw [hg.lorentzianLength_eq_mul_of_mem hm le_rfl hab.le le_rfl ht] at hl
  exact ⟨Real.sqrt_pos.mp (pos_of_mul_pos_right hl (sub_nonneg.mpr hab.le)), hv.2⟩

end Geodesic

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] [IsLorentzian I M]
  {o : TimeOrientation I M} {γ α β : ℝ → M} {a b c : ℝ} {V : Set M}

local notation "C" => TimeOrientation.coneStructure o

/-- On a maximizing arc inside a convex neighbourhood the squared radial distance
is the square of the length. The endpoints need not be timelike related. -/
lemma IsConvexOpen.radialQuadric_eq_sq_lorentzianLength (hV : cov.IsConvexOpen V)
    (hcov : cov.IsPseudoLeviCivitaConnection) (hγ : (C).IsCausalCurveOn γ (Icc a b))
    (hab : a < b) (hmap : MapsTo γ (Icc a b) V)
    (hmax : ENNReal.ofReal (lorentzianLength I γ a b) = o.timeSeparation (γ a) (γ b)) :
    cov.radialQuadric (γ a) (cov.normalDomain (γ a) V) (γ b) =
      lorentzianLength I γ a b ^ 2 := by
  have hd := hV.displacement_mem_of_isCausalCurveOn hcov hγ hab hmap
  obtain ⟨_, -, hv⟩ := o.mem_coneStructure_cone.mp hd
  obtain ⟨δ, -, hc, -, ha, hb, he, hl⟩ := hV.exists_isGeodesicOn_maximizing hcov hγ hab hmap
  have h := o.lorentzianLength_le_timeSeparation zero_le_one hc
  rw [ha, hb, ← hmax, ENNReal.ofReal_le_ofReal_iff (lorentzianLength_nonneg _ hab.le)] at h
  rw [hl.antisymm h, he]
  exact (Real.sq_sqrt hv.1.1).symm

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] [IsLorentzian I M] in
/-- Terminal velocity of a geodesic in a convex open set, at arbitrary affine duration. -/
lemma IsConvexOpen.radialField_eq_smul_velocityWithin (hV : cov.IsConvexOpen V)
    (hg : cov.IsGeodesicOn γ (Icc a b)) (hab : a < b) (hmap : MapsTo γ (Icc a b) V) :
    cov.radialField (γ a) (cov.normalDomain (γ a) V) (γ b) =
      (b - a) • (velocityWithin I γ (Icc a b) b).2 := by
  have ha := hmap (left_mem_Icc.mpr hab.le)
  have hb := hmap (right_mem_Icc.mpr hab.le)
  have hU := hV.isNormalDomain_normalDomain ha
  have he : (fun t ↦ (b - a) * t + a) ⁻¹' Icc a b = Icc 0 1 := by
    rw [preimage_mul_add_Icc (sub_pos.mpr hab), sub_self, zero_div,
      div_self (sub_pos.mpr hab).ne']
  have hr := hg.comp_mul_add (b - a) a
  have hv := hg.velocityWithin_comp_mul_add (b - a) a (t := 1)
    (by rw [he]; exact right_mem_Icc.mpr zero_le_one)
  rw [he] at hr hv
  have heq := (hU.velocityWithin_eq_and_eqOn (q := γ b) hr (by simp) (by simp)
    (by rw [hV.image_normalDomain ha]; intro x hx; rw [← he] at hx; exact hmap hx)).2
  have h := hv.symm.trans ((velocityWithin_congr_of_mem (fun _ ht ↦ heq ht)
    (right_mem_Icc.mpr zero_le_one)).trans
      (hU.velocityWithin_one_radial (hV.mem_image_normalDomain ha hb)))
  have ht : (b - a) * 1 + a = b := by ring
  have hw := congrArg (fun t ↦ (⟨γ t, (b - a) • (velocityWithin I γ (Icc a b) t).2⟩ :
    TangentBundle I M)) ht
  exact TotalSpace.mk_inj.mp (h.symm.trans hw)

omit [IsLorentzian I M] in
/-- The derivative of the radial quadric along a curve within a parameter set. -/
lemma IsNormalDomain.hasDerivWithinAt_radialQuadric {p : M} {U : Set (TangentSpace I p)}
    (hU : cov.IsNormalDomain p U) (hcov : cov.IsPseudoLeviCivitaConnection)
    {s : Set ℝ} {t : ℝ} (ht : UniqueDiffWithinAt ℝ s t)
    (hd : MDifferentiableWithinAt 𝓘(ℝ) I γ s t) (hm : γ t ∈ cov.expAt p '' U) :
    HasDerivWithinAt (cov.radialQuadric p U ∘ γ)
      (2 * pseudoInner ℝ (cov.radialField p U (γ t)) (velocityWithin I γ s t).2) s t := by
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := IsManifold.of_le (n := 3) (by norm_num)
  have : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) := ‹ContMDiffCovariantDerivative cov 1›
  have hQ := ((hU.contMDiffOn_radialQuadric (n := 1) le_rfl).contMDiffAt
    (hU.isOpen_image.mem_nhds hm)).mdifferentiableAt one_ne_zero
  have hf := mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    (hQ.comp_mdifferentiableWithinAt t hd)
  have he := gradient_eq_iff.mp (hU.gradient_radialQuadric hcov hm) (velocityWithin I γ s t).2
  replace he := (real_pseudoInner_smul_left (2 : ℝ) (cov.radialField p U (γ t))
    (velocityWithin I γ s t).2).symm.trans he
  have hv := velocityWithin_comp_left hQ hd ht
  rw [velocityWithin_model_space] at hv
  rw [he]
  exact (congrArg (fun r : ℝ ↦ HasDerivWithinAt (cov.radialQuadric p U ∘ γ) r s t)
    hv).mp hf.hasDerivWithinAt

/-- The velocities at a maximizing corner within one convex neighbourhood
are positively proportional. The derivative comparison uses the squared
length, including when both lengths vanish. -/
lemma IsConvexOpen.exists_pos_smul_of_maximizing (hV : cov.IsConvexOpen V)
    (hcov : cov.IsPseudoLeviCivitaConnection) (hab : a < b) (hbc : b < c)
    (hγ : (C).IsCausalCurveOn γ (Icc a c)) (hmap : MapsTo γ (Icc a c) V)
    (hg : cov.IsGeodesicOn γ (Icc a b)) (hg' : cov.IsGeodesicOn γ (Icc b c))
    (hmax : ENNReal.ofReal (lorentzianLength I γ a c) = o.timeSeparation (γ a) (γ c)) :
    ∃ r : ℝ, 0 < r ∧ (velocityWithin I γ (Icc b c) b).2 =
      r • (velocityWithin I γ (Icc a b) b).2 := by
  have : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  have hm := hcov.isPseudoMetricCompatible
  have ha := hmap (left_mem_Icc.mpr (hab.trans hbc).le)
  have hb := hmap (mem_Icc.mpr ⟨hab.le, hbc.le⟩)
  have hl := right_mem_Icc.mpr hab.le
  have hr := left_mem_Icc.mpr hbc.le
  let v : TangentSpace I (γ b) := (velocityWithin I γ (Icc a b) b).2
  let w : TangentSpace I (γ b) := (velocityWithin I γ (Icc b c) b).2
  let A := √(pseudoInner ℝ v v)
  let B := √(pseudoInner ℝ w w)
  let Q := cov.radialQuadric (γ a) (cov.normalDomain (γ a) V)
  have hd := (hV.isNormalDomain_normalDomain ha).hasDerivWithinAt_radialQuadric hcov
    (uniqueDiffOn_Icc hbc b hr) (hg'.mdifferentiableWithinAt hr)
    (hV.mem_image_normalDomain ha hb)
  have hvw := congrArg (fun z : TangentSpace I (γ b) ↦ pseudoInner ℝ z w)
    (hV.radialField_eq_smul_velocityWithin hg hab (hmap.mono_left (Icc_subset_Icc_right hbc.le)))
  have hd' := hd.congr_deriv (congrArg (fun x : ℝ ↦ 2 * x)
    (hvw.trans (real_pseudoInner_smul_left (b - a) v w)))
  let f := fun t : ℝ ↦ ((b - a) * A + (t - b) * B) ^ 2
  have hf : HasDerivAt f (2 * ((b - a) * A) * B) b := by
    refine (((((hasDerivAt_id' b).sub_const b).mul_const B).const_add
      ((b - a) * A)).fun_pow 2).congr_deriv ?_
    simp
  have he (t : ℝ) (ht : t ∈ Icc b c) : Q (γ t) = f t := by
    have hsub : Icc a t ⊆ Icc a c := Icc_subset_Icc_right ht.2
    have hca := hγ.mono hsub ordConnected_Icc
    have h := o.lorentzianLength_eq_timeSeparation_of_subset hγ hmax le_rfl
      (hab.le.trans ht.1) ht.2
    unfold Q
    rw [hV.radialQuadric_eq_sq_lorentzianLength hcov hca (hab.trans_le ht.1)
      (hmap.mono_left hsub) h, ← hca.isLocallyLipschitzCurveOn.lorentzianLength_add hab.le ht.1,
      hg.lorentzianLength_eq_mul_of_mem hm le_rfl hab.le le_rfl hl,
      hg'.lorentzianLength_eq_mul_of_mem hm le_rfl ht.1 ht.2 hr]
    rfl
  have hder := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hbc _ hr) hd'
    (hf.hasDerivWithinAt.congr_of_mem he hr)
  have hv := hg.velocityWithin_mem_cone hm
    (hγ.mono (Icc_subset_Icc_right hbc.le) ordConnected_Icc) hab hl
  have hw := hg'.velocityWithin_mem_cone hm
    (hγ.mono (Icc_subset_Icc_left hab.le) ordConnected_Icc) hbc hr
  obtain ⟨τ, hτ⟩ := o.nonempty_timecone (γ b)
  refine ((o.mem_coneStructure_cone_iff hτ).mp hv).exists_pos_smul_of_inner_le
    (coindex_eq_one _) (o.isTimelike_of_mem_timecone hτ)
    ((o.mem_coneStructure_cone_iff hτ).mp hw) ?_
  apply le_of_mul_le_mul_left _ (mul_pos zero_lt_two (sub_pos.mpr hab))
  exact le_of_eq (calc
    2 * (b - a) * pseudoInner ℝ v w = 2 * ((b - a) * pseudoInner ℝ v w) := mul_assoc _ _ _
    _ = 2 * ((b - a) * A) * B := hder
    _ = 2 * (b - a) * (A * B) := by ring)

/-- At every interior join of a maximizing broken geodesic, the two nonzero
velocities determine the same oriented ray. The arc may leave any given chart. -/
lemma IsPseudoLeviCivitaConnection.exists_pos_smul_of_maximizing
    (hcov : cov.IsPseudoLeviCivitaConnection) (hab : a < b) (hbc : b < c)
    (hγ : (C).IsCausalCurveOn γ (Icc a c)) (hint : I.IsInteriorPoint (γ b))
    (hg : cov.IsGeodesicOn γ (Icc a b)) (hg' : cov.IsGeodesicOn γ (Icc b c))
    (hmax : ENNReal.ofReal (lorentzianLength I γ a c) = o.timeSeparation (γ a) (γ c)) :
    ∃ r : ℝ, 0 < r ∧ (velocityWithin I γ (Icc b c) b).2 =
      r • (velocityWithin I γ (Icc a b) b).2 := by
  obtain ⟨V, -, hb, hV⟩ := cov.exists_isConvexOpen_subset hint (univ_mem : univ ∈ 𝓝 (γ b))
  have hc := hγ.continuousOn.continuousAt (Icc_mem_nhds hab hbc)
  obtain ⟨u, v, ⟨hu, hv⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Icc_mem_nhds hab hbc) (hc.preimage_mem_nhds (hV.isOpen.mem_nhds hb)))
  obtain ⟨s, hus, hsb⟩ := exists_between hu
  obtain ⟨t, hbt, htv⟩ := exists_between hv
  have hst := hsb.trans hbt
  have hsub := Icc_subset_Ioo hus htv
  have has := (h (hsub (left_mem_Icc.mpr hst.le))).1.1
  have htc := (h (hsub (right_mem_Icc.mpr hst.le))).1.2
  have hl := Icc_subset_Icc_left (b := b) has
  have hr : Icc b t ⊆ Icc b c := Icc_subset_Icc_right htc
  have hl' := right_mem_Icc.mpr hsb.le
  have hr' := left_mem_Icc.mpr hbt.le
  obtain ⟨r, hr₀, he⟩ := hV.exists_pos_smul_of_maximizing hcov hsb hbt
    (hγ.mono (Icc_subset_Icc has htc) ordConnected_Icc) (fun _ hx ↦ (h (hsub hx)).2)
    (hg.mono hl (uniqueDiffOn_Icc hsb)) (hg'.mono hr (uniqueDiffOn_Icc hbt))
    (o.lorentzianLength_eq_timeSeparation_of_subset hγ hmax has hst.le htc)
  have h₁ := velocityWithin_subset hl (uniqueDiffOn_Icc hsb _ hl')
    (hg.mdifferentiableWithinAt (hl hl'))
  have h₂ := velocityWithin_subset hr (uniqueDiffOn_Icc hbt _ hr')
    (hg'.mdifferentiableWithinAt (hr hr'))
  have hL : (velocityWithin I γ (Icc s b) b).2 = (velocityWithin I γ (Icc a b) b).2 :=
    TotalSpace.mk_inj.mp h₁
  have hR : (velocityWithin I γ (Icc b t) b).2 = (velocityWithin I γ (Icc b c) b).2 :=
    TotalSpace.mk_inj.mp h₂
  exact ⟨r, hr₀, hR.symm.trans (he.trans (congrArg (r • ·) hL))⟩

end CovariantDerivative
