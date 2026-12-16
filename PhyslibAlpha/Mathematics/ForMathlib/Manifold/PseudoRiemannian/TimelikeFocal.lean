/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.JacobiUniqueness

/-!
# No interior focal point on a maximizing timelike normal

A normal Jacobi field which vanishes before the endpoint must
also have zero covariant derivative there.

## i. Overview

We test the index form on the
field continued by zero, adding a variable multiple of a C¹ transverse
field. The linear coefficient detects the jump of the covariant derivative.

## ii. Key results

* `indexForm_self_congr`
* `indexForm_eq_zero_of_maximizing_initial_segment`
* `covDerivWithin_eq_zero_of_normal_jacobi_of_maximizing`
* `eq_zero_of_normal_jacobi_of_maximizing`

## iii. Table of contents

- A. No interior focal point on a maximizing timelike normal

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry*, Chapter 10.
-/

/-!
## A. No interior focal point on a maximizing timelike normal
-/

public section

open Bundle Filter Set PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {a b c : ℝ}

namespace CovariantDerivative

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] {V W : ∀ t, TangentSpace I (γ t)}

/-- The index form depends only on the fields along the closed segment. -/
lemma indexForm_self_congr (hab : a ≤ b) (he : ∀ t ∈ Icc a b, V t = W t) :
    cov.indexForm γ a b V V = cov.indexForm γ a b W W := by
  unfold indexForm
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le hab]
  intro t ht
  simp only [indexFormIntegrand, cov.covDerivWithin_congr_of_mem he ht, he t ht]

local notation "A" => Icc a b
local notation "DV" => cov.covDerivWithin γ A V

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- Integration by parts for the index form against a Jacobi field. -/
lemma indexForm_eq_of_jacobi (hm : cov.IsPseudoMetricCompatible) (hab : a < b)
    (hV : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) A)
    (hD : MDifferentiableOn 𝓘(ℝ) I.tangent
      (fun t ↦ (⟨γ t, DV t⟩ : TangentBundle I M)) A)
    (hj : ∀ t ∈ Ioo a b, cov.covDerivWithin γ A DV t =
      -cov.tidalMap (γ t) (velocityWithin I γ A t).2 (V t))
    (hW : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, W t⟩ : TangentBundle I M)) A) :
    cov.indexForm γ a b V W =
      pseudoInner ℝ (DV b) (W b) - pseudoInner ℝ (DV a) (W a) := by
  have : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 1) zero_le
  have hu := uniqueDiffOn_Icc hab
  have h (t) (ht : t ∈ A) := mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    ((hD t ht).pseudoInner_bundle ((hW t ht).mdifferentiableWithinAt one_ne_zero))
  rw [indexForm, uIcc_of_le hab.le]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t ↦ pseudoInner ℝ (DV t) (W t)) hab.le
    (fun t ht ↦ (h t ht).continuousWithinAt) ?_
    ((cov.continuousOn_indexFormIntegrand hu hV hW).intervalIntegrable_of_Icc hab.le)
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  refine ((h t ht').hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_deriv ?_
  have hd := hm.derivWithin_inner_covDerivWithin (hu _ ht') (hD t ht')
    ((hW t ht').mdifferentiableWithinAt one_ne_zero)
  rw [hj t ht, pseudoInner_neg_left, add_comm, ← sub_eq_add_neg] at hd
  exact hd

variable [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

/-- A Jacobi field orthogonal to the velocity at both ends of a geodesic
is orthogonal throughout. Its pairing with the parallel velocity has zero
second derivative on the open interval, in any signature. -/
lemma IsGeodesicOn.inner_velocityWithin_eq_zero_of_jacobi
    (hg : cov.IsGeodesicOn γ A) (hm : cov.IsPseudoMetricCompatible) (hab : a < b)
    (hV : MDifferentiableOn 𝓘(ℝ) I.tangent (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) A)
    (hD : MDifferentiableOn 𝓘(ℝ) I.tangent (fun t ↦ (⟨γ t, DV t⟩ : TangentBundle I M)) A)
    (hj : ∀ t ∈ Ioo a b, cov.covDerivWithin γ A DV t =
      -cov.tidalMap (γ t) (velocityWithin I γ A t).2 (V t))
    (ha : pseudoInner ℝ (V a) (velocityWithin I γ A a).2 = 0)
    (hb : pseudoInner ℝ (V b) (velocityWithin I γ A b).2 = 0) :
    ∀ t ∈ A, pseudoInner ℝ (V t) (velocityWithin I γ A t).2 = 0 := by
  let Z : ∀ t, TangentSpace I (γ t) := fun t ↦ (velocityWithin I γ A t).2
  have hZ : cov.IsParallelOn γ A Z := hg.isParallelOn_velocityWithin
  let f := fun t ↦ pseudoInner ℝ (V t) (Z t)
  let g := fun t ↦ pseudoInner ℝ (DV t) (Z t)
  have hd {X : ∀ t, TangentSpace I (γ t)}
      (hX : MDifferentiableOn 𝓘(ℝ) I.tangent (fun t ↦ (⟨γ t, X t⟩ : TangentBundle I M)) A)
      (t : ℝ) (ht : t ∈ A) :
      HasDerivWithinAt (fun u ↦ pseudoInner ℝ (X u) (Z u))
        (pseudoInner ℝ (cov.covDerivWithin γ A X t) (Z t)) A t := by
    have h := mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      ((hX t ht).pseudoInner_bundle (hZ.1 t ht))
    refine h.hasDerivWithinAt.congr_deriv ?_
    rw [hm.derivWithin_inner_covDerivWithin (uniqueDiffOn_Icc hab t ht) (hX t ht) (hZ.1 t ht),
      hZ.2 t ht, pseudoInner_zero_right, add_zero]
  have hf : ContinuousOn f A := fun t ht ↦ (hd hV t ht).continuousWithinAt
  have hf' (t) (ht : t ∈ Ioo a b) : HasDerivAt f (g t) t :=
    (hd hV t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hg' (t) (ht : t ∈ Ioo a b) : HasDerivAt g 0 t := by
    refine ((hd hD t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).congr_deriv ?_
    have he := mem_orthogonal_span_singleton.mp (hm.tidalMap_mem_orthogonal (γ t) (Z t) (V t))
    rw [hj t ht, pseudoInner_neg_left, real_pseudoInner_comm]
    exact (congrArg Neg.neg he).trans neg_zero
  obtain ⟨r, hr, hz⟩ := exists_hasDerivAt_eq_zero hab hf (ha.trans hb.symm) hf'
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hat
  · exact ha
  have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo le_rfl ht.2
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f g hat (hf.mono (Icc_subset_Icc_right ht.2))
    (fun z hz ↦ hf' z (hsub hz))
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (f := g) isPreconnected_Ioo
    (fun z h ↦ (hg' z h).differentiableAt.differentiableWithinAt)
    (fun z h ↦ (hg' z h).deriv) (hsub hx) hr
  rw [hconst, hz, eq_div_iff (sub_ne_zero.mpr hat.ne'), zero_mul] at he
  exact (sub_eq_zero.mp he.symm).trans ha

end CovariantDerivative

namespace PseudoRiemannian

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [∀ x : N, PseudoInnerProductSpace ℝ (TangentSpace J x)]
  {ι : N → M} {o : TimeOrientation I M} {p : N} {k : TangentSpace I (ι p)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]
  (h : IsIsometricImmersion J I 2 ι) (hcov : cov.IsPseudoLeviCivitaConnection)

local notation "S" => Icc 0 b
local notation "A" => Icc 0 c
local notation "B" => Icc c b
local notation "T" => fun t ↦ TotalSpace.snd (velocityWithin I γ S t)

include hcov

/-- A null direction of the normal index form on a proper subinterval
annihilates every transverse test field vanishing at the two outer endpoints. -/
lemma indexForm_eq_zero_of_maximizing_initial_segment
    (hp : J.IsInteriorPoint p) (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S) (hk : k ∈ o.coneStructure.cone (ι p))
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (hq : ENNReal.ofReal (b * √(pseudoInner ℝ k k)) = o.timeSeparationFrom (range ι) (γ b))
    (hc : 0 < c) (hb : c < b)
    {V W : ∀ t, TangentSpace I (γ t)} {u : TangentSpace J p}
    (hV : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) A)
    (hv0 : (⟨γ 0, V 0⟩ : TangentBundle I M) = ⟨ι p, mfderiv J I ι p u⟩)
    (hvc : V c = 0)
    (hv : ∀ t ∈ A, pseudoInner ℝ (V t) (T t) = 0)
    (hn : cov.indexForm γ 0 c V V = h.secondFundamentalFormAt cov p k u u)
    (hW : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, W t⟩ : TangentBundle I M)) S)
    (hw0 : W 0 = 0) (hwb : W b = 0)
    (hw : ∀ t ∈ S, pseudoInner ℝ (W t) (T t) = 0) :
    cov.indexForm γ 0 c V W = 0 := by
  have : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 2) zero_le
  have ha : A ⊆ S := Icc_subset_Icc_right hb.le
  have hb' : B ⊆ S := Icc_subset_Icc_left hc.le
  let L := cov.indexForm γ 0 c V W
  let Q := cov.indexForm γ 0 c W W + cov.indexForm γ c b W W
  have hineq (r : ℝ) : 2 * r * L + r ^ 2 * Q ≤ 0 := by
    let X : ∀ t, TangentSpace I (γ t) := fun t ↦ if t ≤ c then (V + r • W) t else (r • W) t
    have hl (t) (ht : t ∈ A) : X t = (V + r • W) t := ite_eq_left ht.2
    have hr (t) (ht : t ∈ B) : X t = (r • W) t := by
      rcases ht.1.eq_or_lt with rfl | hlt
      · simp [X, hvc]
      exact ite_eq_right hlt.not_ge
    have hR : ContMDiffOn 𝓘(ℝ) I.tangent 1
        (fun t ↦ (⟨γ t, (r • W) t⟩ : TangentBundle I M)) S := fun t ht ↦
      (contMDiffWithinAt_const (c := r)).smul_section_along (hW t ht)
    have hL : ContMDiffOn 𝓘(ℝ) I.tangent 1
        (fun t ↦ (⟨γ t, (V + r • W) t⟩ : TangentBundle I M)) A := fun t ht ↦
      (hV t ht).add_section_along ((hR.mono ha) t ht)
    have hX : IsPiecewiseContMDiffOn I.tangent 1
        (fun t ↦ (⟨γ t, X t⟩ : TangentBundle I M)) 0 b :=
      (hL.congr (fun t ht ↦ TotalSpace.mk_inj.mpr (hl t ht))).isPiecewiseContMDiffOn.union
        ((hR.mono hb').congr (fun t ht ↦ TotalSpace.mk_inj.mpr (hr t ht))).isPiecewiseContMDiffOn
    have hI := submanifoldIndexForm_nonpos_of_eq_timeSeparationFrom h hcov hp hint hg hk h0 X u hX
      (by rw [hl _ (left_mem_Icc.mpr hc.le), Pi.add_apply, Pi.smul_apply, hw0, smul_zero,
        add_zero, hv0])
      (by rw [hr _ (right_mem_Icc.mpr hb.le), Pi.smul_apply, hwb, smul_zero])
      (by
        intro t ht
        let z : TangentSpace I (γ t) := T t
        have hwt : pseudoInner ℝ (W t) z = 0 := hw t ht
        suffices pseudoInner ℝ (X t) z = 0 from this
        rcases le_total t c with hl' | hr'
        · have hvt : pseudoInner ℝ (V t) z = 0 := hv t ⟨ht.1, hl'⟩
          rw [hl t ⟨ht.1, hl'⟩, Pi.add_apply, Pi.smul_apply, pseudoInner_add_left,
            real_pseudoInner_smul_left, hvt, hwt, mul_zero, add_zero]
        rw [hr t ⟨hr', ht.2⟩, Pi.smul_apply, real_pseudoInner_smul_left, hwt, mul_zero]) hq
    have hVa := hV
    have hWa := hW.mono ha
    have hRa := hR.mono ha
    have hWb := hW.mono hb'
    rw [← uIcc_of_le hc.le] at hVa hWa hRa hL
    rw [← uIcc_of_le hb.le] at hWb
    have ha' := hWa.mdifferentiableOn one_ne_zero
    have hb'' := hWb.mdifferentiableOn one_ne_zero
    rw [IsIsometricImmersion.submanifoldIndexForm, ← cov.indexForm_add_adjacent hc.le hb.le hX hX,
      indexForm_self_congr hc.le hl, indexForm_self_congr hb.le hr,
      cov.indexForm_add_left hVa hRa hL, cov.indexForm_add_right hVa hVa hRa,
      cov.indexForm_smul_left r ha', cov.indexForm_add_right hWa hVa hRa,
      cov.indexForm_smul_right r ha', cov.indexForm_smul_right r ha', hn,
      indexForm_comm (V := W) (W := V) hcov.isPseudoMetricCompatible hcov.torsion,
      cov.indexForm_smul_left r hb'', cov.indexForm_smul_right r hb''] at hI
    unfold L Q
    linarith only [hI]
  have hmax : IsLocalMax (fun r : ℝ ↦ 2 * r * L + r ^ 2 * Q) 0 :=
    Filter.Eventually.of_forall fun r ↦ by simpa using hineq r
  have hd := hmax.hasDerivAt_eq_zero
    (((((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const L).add
      (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).mul_const Q)))
  simp only [mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, zero_mul,
    add_zero] at hd
  exact (mul_eq_zero.mp hd).resolve_left two_ne_zero


variable {V : ∀ t, TangentSpace I (γ t)}
local notation "DV" => cov.covDerivWithin γ A V

/-- **No interior focal point.** A normal Jacobi field vanishing
at an interior time has zero terminal derivative. Of its normal initial
condition only the pairing against its own initial value is needed. -/
lemma covDerivWithin_eq_zero_of_normal_jacobi_of_maximizing
    (hp : J.IsInteriorPoint p) (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S) (hk : k ∈ o.timecone (ι p))
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (hq : ENNReal.ofReal (b * √(pseudoInner ℝ k k)) = o.timeSeparationFrom (range ι) (γ b))
    (hc : 0 < c) (hb : c < b) {u : TangentSpace J p}
    (hV : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) A)
    (hD : MDifferentiableOn 𝓘(ℝ) I.tangent
      (fun t ↦ (⟨γ t, DV t⟩ : TangentBundle I M)) A)
    (hj : ∀ t ∈ Ioo 0 c, cov.covDerivWithin γ A DV t =
      -cov.tidalMap (γ t) (velocityWithin I γ A t).2 (V t))
    (hv0 : (⟨γ 0, V 0⟩ : TangentBundle I M) = ⟨ι p, mfderiv J I ι p u⟩)
    (hinit : pseudoInner ℝ (DV 0) (V 0) = -h.secondFundamentalFormAt cov p k u u)
    (hvc : V c = 0) : DV c = 0 := by
  have : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  have hm := hcov.isPseudoMetricCompatible
  have hcb := hc.trans hb
  have hγ := hg.contMDiffOn_one (uniqueDiffOn_Icc hcb)
  have hc' : c ∈ S := ⟨hc.le, hb.le⟩
  have ha : c ∈ A := right_mem_Icc.mpr hc.le
  let Z : ∀ t, TangentSpace I (γ t) := T
  have hZ : cov.IsParallelOn γ S Z := hg.isParallelOn_velocityWithin
  have hZ' := hZ.mono (Icc_subset_Icc_right hb.le)
  have ht : IsTimelike (Z c) := o.isTimelike_of_mem_timecone
    (hZ.mem_timecone hm ordConnected_Icc (left_mem_Icc.mpr hcb.le) hc'
      ((congrArg (fun z : TangentBundle I M ↦ z.2 ∈ o.timecone z.proj) h0).mpr hk))
  have hv (t) (ht' : t ∈ A) : pseudoInner ℝ (V t) (Z t) = 0 := by
    have hsub : A ⊆ S := Icc_subset_Icc_right hb.le
    have he (r) (hr : r ∈ A) : (velocityWithin I γ A r).2 = Z r :=
      TotalSpace.mk_inj.mp (velocityWithin_subset hsub (uniqueDiffOn_Icc hc r hr)
        (hg.mdifferentiableWithinAt (hsub hr)))
    have hn := inner_mfderiv_eq_zero_of_eq_timeSeparationFrom hcov (h.contMDiff p) hp hint
      hg (o.timecone_subset_coneStructure_cone _ hk) h0 hq u
    rw [← he t ht']
    refine (hg.mono hsub (uniqueDiffOn_Icc hc)).inner_velocityWithin_eq_zero_of_jacobi hm hc
      (hV.mdifferentiableOn one_ne_zero) hD hj ?_ ?_ t ht'
    · rw [he 0 (left_mem_Icc.mpr hc.le), real_pseudoInner_comm]
      exact (pseudoInner_eq_of_tangentBundle_eq h0 hv0).trans hn
    · rw [hvc, he c ha, pseudoInner_zero_left]
  have hd : pseudoInner ℝ (DV c) (Z c) = 0 := by
    have hh := hm.derivWithin_inner_covDerivWithin (uniqueDiffOn_Icc hc _ ha)
      ((hV c ha).mdifferentiableWithinAt one_ne_zero) (hZ'.1 c ha)
    have he : derivWithin (fun t ↦ pseudoInner ℝ (V t) (Z t)) A c = 0 := by
      rw [derivWithin_congr (f := fun _ ↦ 0) (fun _ hx ↦ hv _ hx) (hv _ ha)]
      simp
    rw [he, hZ'.2 c ha, pseudoInner_zero_right, add_zero] at hh
    exact hh.symm
  obtain ⟨Y, hY, hy⟩ := cov.exists_isParallelOn ordConnected_Icc hγ hc' (DV c)
  let f := fun t ↦ t * (b - t)
  let W : ∀ t, TangentSpace I (γ t) := fun t ↦ f t • Y t
  have hW : ContMDiffOn 𝓘(ℝ) I.tangent 1
      (fun t ↦ (⟨γ t, W t⟩ : TangentBundle I M)) S := by
    have : IsManifold I (↑(0 : ℕ∞) + (1 : ℕ∞ω)) M := by simp; infer_instance
    have : ContMDiffVectorBundle (↑(0 : ℕ∞) + (1 : ℕ∞ω)) E (TangentSpace I : M → Type _) I := by
      simp only [WithTop.coe_zero, zero_add]
      infer_instance
    have hX := hY.contMDiffOn (r := 0) ordConnected_Icc (by simpa using hγ)
    simp at hX
    have hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f :=
      (contDiff_id.mul (contDiff_const.sub contDiff_id)).contMDiff
    exact fun t ht ↦ (hf.contMDiffOn t ht).smul_section_along (hX t ht)
  have hw (t) (ht' : t ∈ S) : pseudoInner ℝ (W t) (Z t) = 0 := by
    have he := hm.inner_eq_of_isParallelOn ordConnected_Icc hY hZ hc' ht'
    unfold W
    rw [real_pseudoInner_smul_left, he, hy, hd, mul_zero]
  have hw0 : W 0 = 0 := by simp [W, f]
  have hn := indexForm_eq_of_jacobi hm hc hV hD hj hV
  rw [hvc, pseudoInner_zero_right, hinit, sub_neg_eq_add, zero_add] at hn
  have hz := indexForm_eq_zero_of_maximizing_initial_segment h hcov hp hint hg
    (o.timecone_subset_coneStructure_cone _ hk) h0 hq hc hb hV hv0 hvc hv hn hW hw0
    (by simp [W, f]) hw
  rw [indexForm_eq_of_jacobi hm hc hV hD hj (hW.mono (Icc_subset_Icc_right hb.le)),
    hw0, pseudoInner_zero_right, sub_zero] at hz
  have he : W c = f c • DV c := congrArg (f c • ·) hy
  rw [he, pseudoInner_smul_right] at hz
  by_contra hne
  exact (mul_neg_of_pos_of_neg (mul_pos hc (sub_pos.mpr hb))
    (inner_self_neg_of_inner_eq_zero (coindex_eq_one _) ht
      ((real_pseudoInner_comm _ _).trans hd) hne)).ne hz

/-- **No focal point before the terminal event** of a timelike maximizer from a
submanifold. A normal Jacobi field vanishing at such a point is identically zero
on the initial segment. The normal boundary condition is tested on its initial value. -/
lemma eq_zero_of_normal_jacobi_of_maximizing
    (hp : J.IsInteriorPoint p) (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S) (hk : k ∈ o.timecone (ι p))
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (hq : ENNReal.ofReal (b * √(pseudoInner ℝ k k)) = o.timeSeparationFrom (range ι) (γ b))
    (hc : 0 < c) (hb : c < b) {u : TangentSpace J p}
    (hV : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) A)
    (hD : MDifferentiableOn 𝓘(ℝ) I.tangent
      (fun t ↦ (⟨γ t, DV t⟩ : TangentBundle I M)) A)
    (hj : ∀ t ∈ Ioc 0 c, cov.covDerivWithin γ A DV t =
      -cov.tidalMap (γ t) (velocityWithin I γ A t).2 (V t))
    (hv0 : (⟨γ 0, V 0⟩ : TangentBundle I M) = ⟨ι p, mfderiv J I ι p u⟩)
    (hinit : pseudoInner ℝ (DV 0) (V 0) = -h.secondFundamentalFormAt cov p k u u)
    (hvc : V c = 0) :
    ∀ t ∈ A, V t = 0 := by
  have hd := covDerivWithin_eq_zero_of_normal_jacobi_of_maximizing h hcov hp hint hg hk h0 hq
    hc hb hV hD (fun t ht ↦ hj t (Ioo_subset_Ioc_self ht)) hv0 hinit hvc
  exact eq_zero_of_jacobi hcov.isPseudoMetricCompatible hc
    (hg.mono (Icc_subset_Icc_right hb.le) (uniqueDiffOn_Icc hc))
    (hV.mdifferentiableOn one_ne_zero) hD hj hvc hd

end PseudoRiemannian
