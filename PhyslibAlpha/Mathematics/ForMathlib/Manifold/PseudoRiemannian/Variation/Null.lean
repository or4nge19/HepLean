/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.IndexForm.Piecewise
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullIndex

/-!
# Prescribing the longitudinal acceleration of a null variation

For an index density `L` and an initial acceleration pairing `B`, the desired constant second
variation density is `c = (∫ L - B) / b`.

## i. Overview

Integrating `c - L` produces an acceleration pairing
with values `B` and `0` at the endpoints. Parallel transport lifts it to a vector field with
the specified initial acceleration and vanishing final acceleration.

## ii. Key results

* `exists_curve_inner_acceleration_eq_secondFundamentalFormAt` supplies the immersed endpoint
  with the required normal acceleration.
* `IsGeodesicOn.exists_accelerationField_of_isPiecewiseContMDiffOn` lifts the longitudinal
  pairing to a field regular on every regular piece of the given field.
* `exists_hasDerivAt_sub_of_continuousOn` solves the scalar endpoint problem.
* `IsCompact.eventually_pos_of_second_deriv_pos` turns positivity of a second partial derivative
  along the central curve into strict positivity for all sufficiently small nonzero parameters.
  It requires no differentiation in the compact parameter.

## iii. Table of contents

- A. Prescribing the longitudinal acceleration of a null variation

## iv. References

* `Mathlib.Analysis.Calculus.Deriv.MeanValue`
-/

/-!
## A. Prescribing the longitudinal acceleration of a null variation
-/

public section

open Bundle Set Filter Module MeasureTheory
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {s : Set ℝ} {a b : ℝ}

/-- For a function stationary at zero, strict positivity of its second derivative throughout
an interval containing zero makes zero a strict minimum there. -/
lemma lt_of_second_deriv_pos_on_Ioo {f g h : ℝ → ℝ} {a b r : ℝ}
    (h0 : (0 : ℝ) ∈ Ioo a b) (hr : r ∈ Ioo a b) (hne : r ≠ 0)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (h t) t)
    (hg0 : g 0 = 0) (hh : ∀ t ∈ Ioo a b, 0 < h t) : f 0 < f r := by
  have hm : StrictMonoOn g (Ioo a b) :=
    strictMonoOn_of_deriv_pos (convex_Ioo a b)
      (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
        rw [(hg t (interior_subset ht)).deriv]
        exact hh t (interior_subset ht)
  rcases lt_or_gt_of_ne hne with hr' | hr'
  · have hs : Icc r 0 ⊆ Ioo a b := ordConnected_Ioo.out hr h0
    have ha : StrictAntiOn f (Icc r 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc r 0)
        (fun t ht ↦ (hf t (hs ht)).continuousAt.continuousWithinAt) fun t ht ↦ ?_
      have ht' := hs (interior_subset ht)
      rw [interior_Icc] at ht
      rw [(hf t ht').deriv, ← hg0]
      exact hm ht' h0 ht.2
    exact ha (left_mem_Icc.mpr hr'.le) (right_mem_Icc.mpr hr'.le) hr'
  · have hs : Icc 0 r ⊆ Ioo a b := ordConnected_Ioo.out h0 hr
    have ha : StrictMonoOn f (Icc 0 r) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 r)
        (fun t ht ↦ (hf t (hs ht)).continuousAt.continuousWithinAt) fun t ht ↦ ?_
      have ht' := hs (interior_subset ht)
      rw [interior_Icc] at ht
      rw [(hf t ht').deriv, ← hg0]
      exact hm h0 ht' ht.1
    exact ha (left_mem_Icc.mpr hr'.le) (right_mem_Icc.mpr hr'.le) hr'

/-- Uniform two-sided strict positivity from a positive second derivative in the variation
parameter. Continuity of that derivative is needed only at the central slice, relative to the
compact parameter set. -/
lemma IsCompact.eventually_pos_of_second_deriv_pos {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f g h : ℝ → X → ℝ}
    (hder : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ K,
      HasDerivAt (fun x ↦ f x t) (g r t) r ∧ HasDerivAt (fun x ↦ g x t) (h r t) r)
    (hzero : ∀ t ∈ K, f 0 t = 0 ∧ g 0 t = 0)
    (hcont : ∀ t ∈ K, ContinuousWithinAt (Function.uncurry h) (univ ×ˢ K) (0, t))
    (hpos : ∀ t ∈ K, 0 < h 0 t) :
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ t ∈ K, 0 < f r t := by
  have hp : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ K, 0 < h r t := by
    have he := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun r t ↦ t ∈ K → 0 < h r t) fun t ht ↦ by
        have hne := (hcont t ht).eventually (lt_mem_nhds (hpos t ht))
        filter_upwards [eventually_nhdsWithin_iff.mp hne] with z hz hzK
        exact hz ⟨mem_univ _, hzK⟩
    exact he.mono fun r hr t ht ↦ hr t ht ht
  obtain ⟨a, b, ⟨ha, hb⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hder.and hp)
  have hz : (0 : ℝ) ∈ Ioo a b := ⟨ha, hb⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha hb), self_mem_nhdsWithin]
    with r hr hne t ht
  rw [← (hzero t ht).1]
  exact lt_of_second_deriv_pos_on_Ioo (g := fun x ↦ g x t) (h := fun x ↦ h x t)
    hz hr hne (fun x hx ↦ ((hs hx).1 t ht).1) (fun x hx ↦ ((hs hx).1 t ht).2)
    (hzero t ht).2 (fun x hx ↦ (hs hx).2 t ht)

namespace PseudoRiemannian

/-- Solve the scalar endpoint problem for the second variation on a closed segment.
Extending the density by its two endpoint values gives a derivative even at the ends. -/
lemma exists_hasDerivAt_sub_of_continuousOn {L : ℝ → ℝ} (hb : 0 < b)
    (hL : ContinuousOn L (Icc 0 b)) (B : ℝ) :
    ∃ q : ℝ → ℝ, q 0 = B ∧ q b = 0 ∧ ∀ t ∈ Icc 0 b,
      HasDerivAt q (((∫ u in (0 : ℝ)..b, L u) - B) / b - L t) t := by
  let G (t : ℝ) := L (projIcc 0 b hb.le t)
  have hG : Continuous G := (continuousOn_iff_continuous_domRestrict.mp hL).comp continuous_projIcc
  have he (t : ℝ) (ht : t ∈ Icc 0 b) : G t = L t := by
    simp only [G, projIcc_of_mem hb.le ht]
  have hi : (∫ t in (0 : ℝ)..b, G t) = ∫ t in (0 : ℝ)..b, L t := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hb.le]
    exact fun t ht ↦ he t ht
  let c := ((∫ t in (0 : ℝ)..b, L t) - B) / b
  refine ⟨fun t ↦ B + c * t - ∫ u in (0 : ℝ)..t, G u, by simp, ?_, fun t ht ↦ ?_⟩
  · dsimp only
    rw [hi]
    unfold c
    rw [div_mul_cancel₀ _ hb.ne']
    ring
  · have hprim := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 t)
      (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt
    rw [he t ht] at hprim
    simpa only [mul_one, Pi.sub_def] using! (((hasDerivAt_id' t).const_mul c).const_add B).sub hprim

end PseudoRiemannian

/-- The sum of two sections along a curve has the common differentiability order. -/
lemma ContMDiffWithinAt.add_section_along [IsManifold I 1 M] {n : ℕ∞ω}
    {X Y : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (hX : ContMDiffWithinAt 𝓘(ℝ) I.tangent n
      (fun u ↦ (⟨γ u, X u⟩ : TangentBundle I M)) s t)
    (hY : ContMDiffWithinAt 𝓘(ℝ) I.tangent n
      (fun u ↦ (⟨γ u, Y u⟩ : TangentBundle I M)) s t) :
    ContMDiffWithinAt 𝓘(ℝ) I.tangent n
      (fun u ↦ (⟨γ u, X u + Y u⟩ : TangentBundle I M)) s t := by
  rw [contMDiffWithinAt_totalSpace_iff] at hX hY ⊢
  let e := trivializationAt E (TangentSpace I : M → Type _) (γ t)
  have he : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _
  refine ⟨hX.1, (hX.2.add hY.2).congr_of_eventuallyEq ?_ ((e.linear ℝ he).1 _ _)⟩
  have hc : ContinuousWithinAt γ s t := hX.1.continuousWithinAt
  filter_upwards [hc.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds he)] with u hu
  exact (e.linear ℝ hu).1 _ _

namespace CovariantDerivative

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 0]

local notation "T" => fun t ↦ TotalSpace.snd (velocityWithin I γ (Icc 0 b) t)

/-- A nonzero parallel field admits a parallel field with unit pairing. Null fields are
allowed and the signature is arbitrary. -/
lemma IsParallelOn.exists_inner_eq_one {X : ∀ t, TangentSpace I (γ t)}
    (hX : cov.IsParallelOn γ s X) (hm : cov.IsPseudoMetricCompatible) (hs : s.OrdConnected)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ s) (ha : a ∈ s) (hne : X a ≠ 0) :
    ∃ Z : ∀ t, TangentSpace I (γ t), cov.IsParallelOn γ s Z ∧
      ∀ t ∈ s, pseudoInner ℝ (Z t) (X t) = 1 := by
  obtain ⟨z, hz⟩ : ∃ z, pseudoInner ℝ z (X a) ≠ 0 := by
    by_contra! h
    exact hne (eq_zero_of_pseudoInner_right_eq_zero h)
  obtain ⟨Z, hZ, hZa⟩ := cov.exists_isParallelOn hs hγ ha ((pseudoInner ℝ z (X a))⁻¹ • z)
  refine ⟨Z, hZ, fun t ht ↦ ?_⟩
  rw [hm.inner_eq_of_isParallelOn hs hZ hX ha ht, hZa, real_pseudoInner_smul_left,
    inv_mul_cancel₀ hz]

/-- Lift an arbitrary longitudinal pairing to a field with prescribed initial vector and
vanishing terminal vector. The field is continuously differentiable on every subset where
the scalar pairing is continuously differentiable. -/
lemma IsGeodesicOn.exists_lift_pairing
    (hg : cov.IsGeodesicOn γ (Icc 0 b)) (hm : cov.IsPseudoMetricCompatible)
    (hb : 0 < b) (hne : T 0 ≠ 0) (A₀ : TangentSpace I (γ 0))
    {q : ℝ → ℝ} (hq0 : q 0 = pseudoInner ℝ A₀ (T 0)) (hqb : q b = 0) :
    ∃ A : ∀ t, TangentSpace I (γ t),
      (∀ s ⊆ Icc 0 b, ContDiffOn ℝ 1 q s →
        ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) s) ∧
      A 0 = A₀ ∧ A b = 0 ∧ EqOn (fun u ↦ pseudoInner ℝ (A u) (T u)) q (Icc 0 b) := by
  have h0 := left_mem_Icc.mpr hb.le
  have hγ := hg.contMDiffOn_one (uniqueDiffOn_Icc hb)
  let K : ∀ t, TangentSpace I (γ t) := T
  have hT : cov.IsParallelOn γ (Icc 0 b) K := hg.isParallelOn_velocityWithin
  obtain ⟨Z, hZ, hz⟩ := hT.exists_inner_eq_one hm ordConnected_Icc hγ h0 hne
  let B := pseudoInner ℝ A₀ (K 0)
  have hqB : q 0 = B := hq0
  obtain ⟨Y, hY, hy⟩ := cov.exists_isParallelOn ordConnected_Icc hγ h0 (A₀ - B • Z 0)
  have hyT (t : ℝ) (ht : t ∈ Icc 0 b) : pseudoInner ℝ (Y t) (K t) = 0 := by
    rw [hm.inner_eq_of_isParallelOn ordConnected_Icc hY hT h0 ht, hy, pseudoInner_sub_left,
      real_pseudoInner_smul_left, hz 0 h0, mul_one]
    exact sub_self B
  let A (t : ℝ) := q t • Z t + (1 - t / b) • Y t
  refine ⟨A, fun s hs hq' t ht ↦ ?_, ?_, ?_, fun u hu ↦ ?_⟩
  · have hd := contMDiffWithinAt_iff_contDiffWithinAt.mpr (hq' t ht)
    have hc : ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ) 1 (fun u ↦ 1 - u / b) s t :=
      contMDiffWithinAt_iff_contDiffWithinAt.mpr (by fun_prop)
    have hreg {W : ∀ t, TangentSpace I (γ t)} (hW : cov.IsParallelOn γ (Icc 0 b) W) :
        ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, W t⟩ : TangentBundle I M)) (Icc 0 b) := by
      have : IsManifold I (↑(0 : ℕ∞) + (1 : ℕ∞ω)) M := by simp; infer_instance
      have : ContMDiffVectorBundle (↑(0 : ℕ∞) + (1 : ℕ∞ω)) E (TangentSpace I : M → Type _) I := by
        simp only [WithTop.coe_zero, zero_add]
        infer_instance
      simpa using hW.contMDiffOn (r := 0) ordConnected_Icc (by simpa using hγ)
    exact (hd.smul_section_along ((hreg hZ).mono hs t ht)).add_section_along
      (hc.smul_section_along ((hreg hY).mono hs t ht))
  · simp only [A, hqB, hy, zero_div, sub_zero, one_smul, add_sub_cancel]
  · simp [A, hqb, hb.ne']
  · suffices pseudoInner ℝ (A u) (K u) = q u from this
    simp only [A, pseudoInner_add_left, real_pseudoInner_smul_left, hz u hu, hyT u hu,
      mul_one, mul_zero, add_zero]

/-- Lift the scalar endpoint problem to an acceleration field along a geodesic. The prescribed
initial vector may have arbitrary transverse component. The derivative of the longitudinal
pairing plus `L` is constant, equal to the integrated density less the boundary term, divided
by the affine duration. -/
lemma IsGeodesicOn.exists_accelerationField_of_continuousOn
    (hg : cov.IsGeodesicOn γ (Icc 0 b)) (hm : cov.IsPseudoMetricCompatible)
    (hb : 0 < b) (hne : T 0 ≠ 0) {L : ℝ → ℝ} (hL : ContinuousOn L (Icc 0 b))
    (A₀ : TangentSpace I (γ 0)) :
    ∃ A : ∀ t, TangentSpace I (γ t),
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) (Icc 0 b) ∧
      A 0 = A₀ ∧ A b = 0 ∧ ∀ t ∈ Icc 0 b,
        HasDerivWithinAt (fun u ↦ pseudoInner ℝ (A u) (T u))
          (((∫ u in (0 : ℝ)..b, L u) - pseudoInner ℝ A₀ (T 0)) / b - L t) (Icc 0 b) t := by
  obtain ⟨q, hq0, hqb, hq⟩ := exists_hasDerivAt_sub_of_continuousOn hb hL
    (pseudoInner ℝ A₀ (T 0))
  obtain ⟨A, hA, ha, hb', he⟩ := hg.exists_lift_pairing hm hb hne A₀ hq0 hqb
  refine ⟨A, hA _ Subset.rfl ?_, ha, hb', fun t ht ↦
    (hq t ht).hasDerivWithinAt.congr_of_mem (fun u hu ↦ he hu) ht⟩
  refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hb)).mpr
    ⟨fun x hx ↦ (hq x hx).differentiableAt.differentiableWithinAt, ?_⟩
  exact (continuousOn_const.sub hL).congr fun x hx ↦
    (hq x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hb x hx)

end CovariantDerivative

namespace PseudoRiemannian.IsIsometricImmersion

open FiberBundle NormedSpace

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [∀ p : N, PseudoInnerProductSpace ℝ (TangentSpace J p)] {ι : N → M}

/-- The ambient acceleration of the immersed integral curve of a source field, paired with a
normal, is the second fundamental form. The connection need not be torsion free or metric. -/
lemma inner_accelerationWithin_comp_of_isMIntegralCurveAt
    (h : IsIsometricImmersion J I 2 ι) {c : ℝ → N} {t : ℝ} {Y : ∀ p : N, TangentSpace J p}
    (hc : IsMIntegralCurveAt c Y t) (hY : MDiffAt (T% Y) (c t))
    {k : TangentSpace I (ι (c t))}
    (hk : ∀ v, pseudoInner ℝ k (mfderiv J I ι (c t) v) = 0) :
    pseudoInner ℝ (cov.accelerationWithin (ι ∘ c) univ t) k =
      h.secondFundamentalFormAt cov (c t) k (Y (c t)) (Y (c t)) := by
  let Z (y : N) : TangentSpace I (ι y) := mfderivAlong J I ι y (Y y)
  have hZ : MDifferentiableAt J I.tangent
      (fun y ↦ (⟨ι y, Z y⟩ : TangentBundle I M)) (c t) :=
    ((h.contMDiff (c t)).contMDiffAt_tangentMap (m := 1)
      (X := (⟨c t, Y (c t)⟩ : TangentBundle J N))
      (by norm_num)).mdifferentiableAt one_ne_zero |>.comp (c t) hY
  have he : ∀ᶠ u in 𝓝[univ] t, (velocityWithin I (ι ∘ c) univ u).2 = Z (c u) := by
    rw [nhdsWithin_univ]
    filter_upwards [hc.mdifferentiableAt, hc.mfderiv] with u hu hv
    rw [velocityWithin_univ,
      velocity_comp_left ((h.contMDiff (c u)).mdifferentiableAt two_ne_zero) hu]
    exact congrArg (mfderiv J I ι (c u)) hv
  have hcomp := cov.pullbackWithin_comp_right (f := ι) (σ := Z) (u := univ)
    (uniqueMDiffWithinAt_univ 𝓘(ℝ))
    hc.mdifferentiableAt.self_of_nhds.mdifferentiableWithinAt (mapsTo_univ _ _)
    hZ.mdifferentiableWithinAt
  have hpb : cov.pullbackWithin J ι univ Z (c t) = cov.pullback h.toContMDiffMap Z (c t) :=
    cov.pullbackWithin_univ h.toContMDiffMap Z
  have hc' : mfderivWithin 𝓘(ℝ) J c univ t ((fromTangentSpace (𝕜 := ℝ) t).symm 1) =
      Y (c t) := by
    rw [mfderivWithin_univ]
    exact hc.mfderiv.self_of_nhds
  refine Eq.trans ?_ (h.secondFundamentalFormAt_apply cov k _ _).symm
  rw [h.shapeTensor_apply cov hY, normalPart_apply',
    accelerationWithin_def,
    cov.covDerivWithin_congr_of_eventuallyEq_of_mem (γ := ι ∘ c) he (mem_univ t),
    covDerivWithin_def, hcomp, ContinuousLinearMap.comp_apply, hc', hpb]
  have hpair (w : TangentSpace I (ι (c t))) (v : TangentSpace J (c t)) :
      pseudoInner ℝ w k = pseudoInner ℝ (w - mfderiv J I ι (c t) v) k := by
    rw [pseudoInner_sub_left, real_pseudoInner_comm k (mfderiv J I ι (c t) v), hk, sub_zero]
  exact hpair _ _

end PseudoRiemannian.IsIsometricImmersion

namespace PseudoRiemannian.TimeOrientation

variable [IsManifold I 1 M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsLorentzian I M] [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  {o : TimeOrientation I M}

/-- Near any future causal vector, a vector of positive square is future timelike. This also
applies at a future null vector where membership of the timecone itself is not open about it. -/
lemma eventually_mem_timecone_of_mem_cone {v : TangentBundle I M}
    (hv : v.2 ∈ o.coneStructure.cone v.proj) :
    ∀ᶠ w : TangentBundle I M in 𝓝 v, 0 < pseudoInner ℝ w.2 w.2 → w.2 ∈ o.timecone w.proj := by
  obtain ⟨U, hU, T, hT, hTU⟩ := o.exists_local v.proj
  have hn : π E (TangentSpace I) ⁻¹' U ∈ 𝓝 v :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.preimage_mem_nhds hU
  have ht : T v.proj ∈ o.timecone v.proj := by
    rw [(hTU _ (mem_of_mem_nhds hU)).2]
    exact (hTU _ (mem_of_mem_nhds hU)).1.isFutureTimelike_self
  have hp := ((o.mem_coneStructure_cone_iff ht).mp hv).2
  have he := ((continuousOn_pseudoInner_tangentBundle hT).continuousAt hn).preimage_mem_nhds
    (Ioi_mem_nhds hp)
  filter_upwards [hn, he] with w hw hw' hwpos
  rw [(hTU _ hw).2]
  exact ⟨hwpos, hw'⟩

/-- Stationary squared speeds of common value `d` increase uniformly when their
second variations are positive. The resulting curves are future timelike. -/
lemma eventually_lt_sq_speed_of_second_deriv_pos {d : ℝ} (hd : 0 ≤ d)
    {X : ℝ → ℝ → M} {g h : ℝ → ℝ → ℝ}
    (hc : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ContMDiffOn 𝓘(ℝ) I 1 (X r) (Icc a b))
    (hv : ∀ t ∈ Icc a b, (velocityWithin I (X 0) (Icc a b) t).2 ∈
      o.coneStructure.cone (X 0 t))
    (ht : ∀ t ∈ Icc a b, ContinuousWithinAt
      (fun z : ℝ × ℝ ↦ velocityWithin I (X z.1) (Icc a b) z.2)
      (univ ×ˢ Icc a b) (0, t))
    (hder : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      HasDerivAt (fun x ↦ let v := velocityWithin I (X x) (Icc a b) t
                          pseudoInner ℝ v.2 v.2) (g r t) r ∧
        HasDerivAt (fun x ↦ g x t) (h r t) r)
    (hzero : ∀ t ∈ Icc a b,
      let v := velocityWithin I (X 0) (Icc a b) t
      pseudoInner ℝ v.2 v.2 = d ∧ g 0 t = 0)
    (hcont : ∀ t ∈ Icc a b, ContinuousWithinAt
      (Function.uncurry h) (univ ×ˢ Icc a b) (0, t))
    (hpos : ∀ t ∈ Icc a b, 0 < h 0 t) :
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), o.coneStructure.IsTimelikeCurveOn (X r) (Icc a b) ∧
      ∀ t ∈ Icc a b, let v := velocityWithin I (X r) (Icc a b) t
        d < pseudoInner ℝ v.2 v.2 := by
  let V (r t : ℝ) := velocityWithin I (X r) (Icc a b) t
  let f (r t : ℝ) := pseudoInner ℝ (V r t).2 (V r t).2
  have hp := isCompact_Icc.eventually_pos_of_second_deriv_pos (f := fun r t ↦ f r t - d)
    (g := g) (h := h)
    (hder.mono fun r hr t ht ↦ ⟨(hr t ht).1.sub_const d, (hr t ht).2⟩)
    (fun t ht ↦ ⟨sub_eq_zero.mpr (hzero t ht).1, (hzero t ht).2⟩) hcont hpos
  have he := (isCompact_Icc (a := a) (b := b)).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun r t ↦ t ∈ Icc a b → 0 < f r t → (V r t).2 ∈ o.timecone (X r t))
    fun t htm ↦ by
      have hnear := (ht t htm).eventually
        (eventually_mem_timecone_of_mem_cone (v := V 0 t) (hv t htm))
      filter_upwards [eventually_nhdsWithin_iff.mp hnear] with z hz hzK
      exact hz ⟨mem_univ _, hzK⟩
  filter_upwards [hc, hp, he.filter_mono nhdsWithin_le_nhds] with r hr hpr her
  refine ⟨?_, fun t ht ↦ sub_pos.mp (hpr t ht)⟩
  refine IsPiecewiseConeCurveOn.of_contMDiffOn ordConnected_Icc hr le_rfl fun _ _ _ hs t htm ↦ ?_
  exact o.timecone_subset_timelike _ (her t (hs htm) (hs htm) (hd.trans_lt
    (sub_pos.mp (hpr t (hs htm)))))

/-- On a compact parameter interval, a family of curves with future causal central velocity
is uniformly future timelike off the central slice if the squared speeds are stationary and
vanish there and their second parameter derivatives are positive there. Only the velocity and
the second parameter derivative need joint continuity at the central slice. -/
lemma eventually_isTimelikeCurveOn_of_second_deriv_pos
    {X : ℝ → ℝ → M} {g h : ℝ → ℝ → ℝ}
    (hc : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ContMDiffOn 𝓘(ℝ) I 1 (X r) (Icc a b))
    (hv : ∀ t ∈ Icc a b, (velocityWithin I (X 0) (Icc a b) t).2 ∈
      o.coneStructure.cone (X 0 t))
    (ht : ∀ t ∈ Icc a b, ContinuousWithinAt
      (fun z : ℝ × ℝ ↦ velocityWithin I (X z.1) (Icc a b) z.2)
      (univ ×ˢ Icc a b) (0, t))
    (hder : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      HasDerivAt (fun x ↦ let v := velocityWithin I (X x) (Icc a b) t
                          pseudoInner ℝ v.2 v.2) (g r t) r ∧
        HasDerivAt (fun x ↦ g x t) (h r t) r)
    (hzero : ∀ t ∈ Icc a b,
      let v := velocityWithin I (X 0) (Icc a b) t
      pseudoInner ℝ v.2 v.2 = 0 ∧ g 0 t = 0)
    (hcont : ∀ t ∈ Icc a b, ContinuousWithinAt
      (Function.uncurry h) (univ ×ˢ Icc a b) (0, t))
    (hpos : ∀ t ∈ Icc a b, 0 < h 0 t) :
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), o.coneStructure.IsTimelikeCurveOn (X r) (Icc a b) := by
  exact (eventually_lt_sq_speed_of_second_deriv_pos le_rfl hc hv ht hder hzero hcont hpos).mono
    fun _ h ↦ h.1

end PseudoRiemannian.TimeOrientation

namespace Manifold.ConeStructure

variable [IsManifold I 1 M] {C : ConeStructure I M} {P : Set M} {q : M} {X : ℝ → ℝ → M}

/-- A timelike variation with moving initial endpoint in a set and fixed terminal point puts
the terminal point in the chronological future of the set. -/
lemma mem_chronoFuture_of_timelike_variation (hab : a < b)
    (h : ∀ᶠ r in 𝓝[≠] (0 : ℝ), X r a ∈ P ∧ X r b = q ∧ C.IsTimelikeCurveOn (X r) (Icc a b)) :
    q ∈ C.chronoFuture P := by
  obtain ⟨r, hr, he, ht⟩ := h.exists
  exact ⟨X r a, hr, he ▸ chronoLT_of_isTimelikeCurveOn ht hab⟩

end Manifold.ConeStructure

open FiberBundle

/-- An integral curve of the field obtained by extending a single tangent vector has locally
constant velocity in the defining chart. In particular it has the regularity of that chart. -/
lemma IsMIntegralCurveAt.contMDiffAt_of_extend [IsManifold I 1 M] {t : ℝ}
    {v : TangentSpace I (γ t)} (hc : IsMIntegralCurveAt γ (extend E v) t) (n : ℕ∞ω) :
    ContMDiffAt 𝓘(ℝ) I n γ t := by
  let e := trivializationAt E (TangentSpace I : M → Type _) (γ t)
  let w := (e ⟨γ t, v⟩).2
  have hc' := hc.mdifferentiableAt.self_of_nhds.continuousAt
  have hd : ∀ᶠ u in 𝓝 t, HasDerivAt (extChartAt I (γ t) ∘ γ) w u := by
    filter_upwards [hc.mdifferentiableAt, hc.velocity_eventuallyEq,
      hc'.preimage_mem_nhds ((chartAt H (γ t)).open_source.mem_nhds (mem_chart_source H _))]
      with u hu hv hx
    have hx' : γ u ∈ (chartAt H (γ t)).source := hx
    have hu' := mdifferentiableAt_extChartAt (I := I) (x := γ t) (y := γ u) hx'
    have h := (mdifferentiableAt_iff_differentiableAt.mp (hu'.comp u hu)).hasDerivAt
    have hw : deriv (extChartAt I (γ t) ∘ γ) u = w := by
      have he : γ u ∈ e.baseSet := by simpa [e] using hx'
      have hvel := velocity_comp_left hu' hu
      rw [velocity_model_space] at hvel
      refine Eq.trans ?_ ((e.continuousLinearMapAt_apply_of_mem ℝ he (velocity I γ u).2).trans ?_)
      · rw [TangentBundle.continuousLinearMapAt_trivializationAt hx']
        exact hvel
      · rw [hv]
        have happ := congrArg Prod.snd (e.apply_mk_symm he w)
        exact happ
    rwa [hw] at h
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hd
  have hd' {u : ℝ} (hu : u ∈ Metric.ball t ε) : HasDerivAt (extChartAt I (γ t) ∘ γ) w u :=
    hsub hu
  have hcst : (extChartAt I (γ t) ∘ γ) =ᶠ[𝓝 t]
      fun u ↦ extChartAt I (γ t) (γ t) + (u - t) • w := by
    let f := extChartAt I (γ t) ∘ γ
    let g (u : ℝ) := f t + (u - t) • w
    have hg (u : ℝ) : HasDerivAt g w u := by
      unfold g
      simpa only [one_smul] using! (((hasDerivAt_id' u).sub_const t).smul_const w).const_add (f t)
    have he := Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball t ε).isPreconnected
      (f := f) (g := g) (fun u hu ↦ (hd' hu).differentiableAt.differentiableWithinAt)
      (fun u _ ↦ (hg u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd' hu).deriv.trans (hg u).deriv.symm)
      (Metric.mem_ball_self hε) (by simp [g])
    filter_upwards [Metric.ball_mem_nhds t hε] with u hu
    exact he hu
  exact contMDiffAt_iff_target.mpr ⟨hc', contMDiffAt_iff_contDiffAt.mpr
    (ContDiffAt.congr_of_eventuallyEq (by fun_prop) hcst)⟩

namespace PseudoRiemannian.IsIsometricImmersion

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [∀ p : N, PseudoInnerProductSpace ℝ (TangentSpace J p)] {ι : N → M}

/-- A moving endpoint of the prescribed tangent velocity, with the normal component of
its ambient acceleration given by the second fundamental form. Only the starting point
must be interior to the source manifold. -/
lemma exists_curve_inner_acceleration_eq_secondFundamentalFormAt
    (h : IsIsometricImmersion J I 2 ι) {p : N} (hp : J.IsInteriorPoint p)
    (u : TangentSpace J p) {k : TangentSpace I (ι p)}
    (hk : ∀ v, pseudoInner ℝ k (mfderiv J I ι p v) = 0) :
    ∃ (c : ℝ → N) (A : TangentSpace I (ι p)),
      ContMDiffAt 𝓘(ℝ) J 2 c 0 ∧ velocity J c 0 = ⟨p, u⟩ ∧
      velocity I (ι ∘ c) 0 = ⟨ι p, mfderiv J I ι p u⟩ ∧
      (⟨ι (c 0), cov.accelerationWithin (ι ∘ c) univ 0⟩ : TangentBundle I M) = ⟨ι p, A⟩ ∧
      pseudoInner ℝ A k = h.secondFundamentalFormAt cov p k u u := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨c, rfl, hc⟩ := exists_isMIntegralCurveAt_of_contMDiffAt 0
    (contMDiffAt_extend J F u) hp
  have hv : velocity J c 0 = ⟨c 0, u⟩ := by
    refine hc.velocity_eventuallyEq.self_of_nhds.trans ?_
    exact congrArg (TotalSpace.mk (F := F) (c 0)) (extend_apply_self F u)
  refine ⟨c, cov.accelerationWithin (ι ∘ c) univ 0, hc.contMDiffAt_of_extend 2, hv, ?_, rfl, ?_⟩
  · have he := velocity_comp_left ((h.contMDiff (c 0)).mdifferentiableAt two_ne_zero)
      hc.mdifferentiableAt.self_of_nhds
    have hu : (velocity J c 0).2 = u :=
      hc.mfderiv.self_of_nhds.trans (extend_apply_self F u)
    rw [hu] at he
    exact congrArg (TotalSpace.mk (F := E) (ι (c 0))) he
  · simpa only [extend_apply_self] using
      h.inner_accelerationWithin_comp_of_isMIntegralCurveAt cov hc
        (mdifferentiableAt_extend J F u) hk

end PseudoRiemannian.IsIsometricImmersion

namespace CovariantDerivative

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

local notation "T" => fun t ↦ TotalSpace.snd (velocityWithin I γ (Icc 0 b) t)

/-- The prescribed acceleration for a piecewise `C¹` field. On every regular subinterval the
one-sided derivative of its pairing with velocity plus the local index density is the global
index, corrected by the initial acceleration pairing, divided by the duration. -/
lemma IsGeodesicOn.exists_accelerationField_of_isPiecewiseContMDiffOn
    (hg : cov.IsGeodesicOn γ (Icc 0 b)) (hm : cov.IsPseudoMetricCompatible)
    (hb : 0 < b) (hne : T 0 ≠ 0) (A₀ : TangentSpace I (γ 0))
    {V : ∀ t, TangentSpace I (γ t)}
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) 0 b) :
    ∃ A : ∀ t, TangentSpace I (γ t),
      IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) 0 b ∧
      A 0 = A₀ ∧ A b = 0 ∧ ∀ c d, 0 ≤ c → c < d → d ≤ b →
        ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (Icc c d) →
        ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) (Icc c d) ∧
        ∀ t ∈ Icc c d, HasDerivWithinAt (fun u ↦ pseudoInner ℝ (A u) (T u))
          ((cov.indexForm γ 0 b V V - pseudoInner ℝ A₀ (T 0)) / b -
            cov.indexFormIntegrand γ (Icc c d) V V t) (Icc c d) t := by
  have : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  obtain ⟨q, hq0, hqb, hq⟩ := cov.exists_pairing_of_isPiecewiseContMDiffOn hb hV hV
    (pseudoInner ℝ A₀ (T 0))
  obtain ⟨A, hA, ha, hb', he⟩ := hg.exists_lift_pairing hm hb hne A₀ hq0 hqb
  refine ⟨A, ?_, ha, hb', fun c d hc hcd hd hv ↦ ?_⟩
  · obtain ⟨-, S, hS⟩ := hV
    refine S.induction_Icc_of_forall_notMem_Ioo hb.le
      (P := fun x y ↦ IsPiecewiseContMDiffOn I.tangent 1
        (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) x y)
      (fun _ _ _ _ _ _ _ hx hy ↦ hx.union hy) ?_
    intro x y hx xy hy hs
    rcases xy.eq_or_lt with rfl | hxy
    · rw [isPiecewiseContMDiffOn_iff]
      refine ⟨by simp, ∅, fun c d hc hd _ ↦ ?_⟩
      exact contMDiffOn_const.congr fun t ht ↦ by
        have htx : t = x := le_antisymm (ht.2.trans hd) (hc.trans ht.1)
        rw [htx]
    have hv := hS x y hx hy hs
    exact (hA _ (Icc_subset_Icc hx hy) (hq x y hx hxy hy hv hv).1).isPiecewiseContMDiffOn
  · obtain ⟨hqc, hqd⟩ := hq c d hc hcd hd hv hv
    have hs := Icc_subset_Icc hc hd
    refine ⟨hA _ hs hqc, fun t ht ↦ ?_⟩
    rw [sub_zero] at hqd
    exact (hqd t ht).congr_of_mem (fun u hu ↦ he (hs hu)) ht

end CovariantDerivative
