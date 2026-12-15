/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.ScreenCurvature
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.SubmanifoldExpansion
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve.ParallelTransport
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Regularity

/-!
# Signed energy and the index form along a curve

The parameter set for differentiation is the closed unoriented interval.

## i. Overview

The integrals are
oriented. The curvature convention is `Ric(T,T) = tr (V ↦ R(V,T)T)`.

* `PseudoRiemannian.pseudoEnergy` integrates half the signed square of velocity.
* `CovariantDerivative.indexForm` integrates the pairing of the covariant derivatives minus
  the tidal pairing.
* `PseudoRiemannian.IsIsometricImmersion.submanifoldIndexForm` subtracts the contraction of the
  second fundamental form at the moving initial endpoint.

## ii. Key results

* `pseudoEnergy`
* `indexForm_smul_left`
* `indexForm_add_right`
* `indexForm_smul_right`

## iii. Table of contents

- A. Signed energy and the index form along a curve

## iv. References

* `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`
-/

/-!
## A. Signed energy and the index form along a curve
-/

public section

open Bundle Set Filter Module MeasureTheory
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {s : Set ℝ} {a b : ℝ}

namespace PseudoRiemannian

/-- Signed energy, with the factor `1/2` and no absolute value on the square of velocity. -/
@[expose] noncomputable def pseudoEnergy (I : ModelWithCorners ℝ E H)
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, pseudoInner ℝ (velocityWithin I γ (uIcc a b) t).2
    (velocityWithin I γ (uIcc a b) t).2 / 2

end PseudoRiemannian

namespace CovariantDerivative

section Regularity

variable [IsManifold I 1 M] {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- A differentiable curve with continuous velocity within a set of unique differentiability
is continuously differentiable there, including at the endpoints of an interval. -/
lemma _root_.MDifferentiableOn.contMDiffOn_of_continuousOn_velocityWithin
    (hγ : MDifferentiableOn 𝓘(ℝ) I γ s) (hs : UniqueDiffOn ℝ s)
    (hv : ContinuousOn (velocityWithin I γ s) s) : ContMDiffOn 𝓘(ℝ) I 1 γ s := by
  intro t ht
  let p := γ t
  let e := trivializationAt E (TangentSpace I : M → Type _) p
  let φ := extChartAt I p
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hγ t ht).continuousWithinAt.preimage_mem_nhdsWithin
      ((chartAt H p).open_source.mem_nhds (mem_chart_source H p)))
  let U := s ∩ Metric.ball t ε
  have hu : UniqueDiffOn ℝ U := hs.inter Metric.isOpen_ball
  have hx {u : ℝ} (h : u ∈ U) : γ u ∈ (chartAt H p).source := hsub ⟨h.2, h.1⟩
  have hd : DifferentiableOn ℝ (φ ∘ γ) U := fun u h ↦
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      ((mdifferentiableAt_extChartAt (I := I) (hx h)).comp_mdifferentiableWithinAt u
        ((hγ u h.1).mono inter_subset_left))
  have he {u : ℝ} (h : u ∈ U) : γ u ∈ e.baseSet := by simpa [e] using hx h
  have hread : ContinuousOn (fun u ↦ (e (velocityWithin I γ s u)).2) U := fun u h ↦
    (e.continuousAt (e.mem_source.mpr (he h))).snd.comp_continuousWithinAt
      ((hv u h.1).mono inter_subset_left)
  refine contMDiffWithinAt_iff_target.mpr ⟨(hγ t ht).continuousWithinAt,
    contMDiffWithinAt_iff_contDiffWithinAt.mpr ?_⟩
  rw [← contDiffWithinAt_inter (Metric.ball_mem_nhds t hε)]
  suffices ContDiffOn ℝ 1 (φ ∘ γ) U from this t ⟨ht, Metric.mem_ball_self hε⟩
  refine (contDiffOn_one_iff_derivWithin hu).mpr ⟨hd, hread.congr fun u h ↦ ?_⟩
  refine Eq.trans ?_ (congrArg (fun z : TangentBundle I M ↦ (e z).2)
    (velocityWithin_subset inter_subset_left (hu u h) (hγ u h.1)))
  refine Eq.trans ?_ (e.continuousLinearMapAt_apply_of_mem ℝ (he h)
    (velocityWithin I γ U u).2)
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (hx h)]
  have heq := velocityWithin_comp_left (mdifferentiableAt_extChartAt (I := I) (hx h))
    ((hγ u h.1).mono inter_subset_left) (hu u h)
  rw [velocityWithin_model_space] at heq
  exact heq

/-- A geodesic is `C¹` within every parameter set of unique differentiability. -/
lemma IsGeodesicOn.contMDiffOn_one (hg : cov.IsGeodesicOn γ s) (hs : UniqueDiffOn ℝ s) :
    ContMDiffOn 𝓘(ℝ) I 1 γ s :=
  MDifferentiableOn.contMDiffOn_of_continuousOn_velocityWithin
    (fun _ ht ↦ hg.mdifferentiableWithinAt ht) hs
    hg.isParallelOn_velocityWithin.mdifferentiableOn.continuousOn

end Regularity

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

/-- The integrand of the index form, with velocity and covariant derivatives within `s`. -/
@[expose] noncomputable def indexFormIntegrand (γ : ℝ → M) (s : Set ℝ)
    (V W : ∀ t, TangentSpace I (γ t)) (t : ℝ) : ℝ :=
  let T : TangentSpace I (γ t) := (velocityWithin I γ s t).2
  pseudoInner ℝ (cov.covDerivWithin γ s V t) (cov.covDerivWithin γ s W t) -
    pseudoInner ℝ (cov.tidalMap (γ t) T (V t)) (W t)

/-- The index form along a curve. Its orientation is that of the parameter integral. -/
@[expose] noncomputable def indexForm (γ : ℝ → M) (a b : ℝ)
    (V W : ∀ t, TangentSpace I (γ t)) : ℝ :=
  ∫ t in a..b, cov.indexFormIntegrand γ (uIcc a b) V W t

variable {cov} {V W : ∀ t, TangentSpace I (γ t)}

/-- Symmetry of the index form of a torsion-free metric connection on arbitrary fields. -/
lemma indexForm_comm [IsManifold I 3 M]
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hm : cov.IsPseudoMetricCompatible) (ht : cov.torsion = 0) :
    cov.indexForm γ a b V W = cov.indexForm γ a b W V := by
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [indexFormIntegrand]
  refine congrArg₂ (· - ·) (real_pseudoInner_comm _ _) ?_
  exact (hm.inner_tidalMap_comm ht (γ t) (velocityWithin I γ (uIcc a b) t).2
    (V t) (W t)).trans (real_pseudoInner_comm _ _)

/-- Continuity of the tidal pairing along a curve. -/
lemma continuousOn_inner_curvatureTensor
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1]
    {X Y : ∀ t, TangentSpace I (γ t)}
    (hX : ContinuousOn (fun t ↦ (⟨γ t, X t⟩ : TangentBundle I M)) s)
    (hY : ContinuousOn (fun t ↦ (⟨γ t, Y t⟩ : TangentBundle I M)) s)
    (hV : ContinuousOn (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) s)
    (hW : ContinuousOn (fun t ↦ (⟨γ t, W t⟩ : TangentBundle I M)) s) :
    ContinuousOn (fun t ↦ pseudoInner ℝ (cov.curvatureTensor (γ t) (X t) (Y t) (V t))
      (W t)) s := by
  intro t ht
  have hR := cov.continuousWithinAt_curvatureTensor_apply_apply_apply
    ((contMDiffOn_zero_iff (I := 𝓘(ℝ)) (I' := I.tangent)).mpr hX t ht)
    (contMDiffOn_zero_iff.mpr hY t ht) (contMDiffOn_zero_iff.mpr hV t ht)
  exact (hR.pseudoInner_bundle (contMDiffOn_zero_iff.mpr hW t ht)).continuousWithinAt

end CovariantDerivative

namespace PseudoRiemannian.IsIsometricImmersion

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [∀ p : N, PseudoInnerProductSpace ℝ (TangentSpace J p)] {ι : N → M}

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- The index form with initial endpoint free on the immersion. The initial velocity `k` pairs
with the shape tensor at the initial endpoint, contributing with a minus sign. -/
@[expose] noncomputable def submanifoldIndexForm (h : IsIsometricImmersion J I 2 ι)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1] (p : N) (k : TangentSpace I (ι p))
    (γ : ℝ → M) (a b : ℝ) (u w : TangentSpace J p) (V W : ∀ t, TangentSpace I (γ t)) : ℝ :=
  cov.indexForm γ a b V W - h.secondFundamentalFormAt cov p k u w

end PseudoRiemannian.IsIsometricImmersion

namespace CovariantDerivative

section Regularity

open NormedSpace

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]

/-- Covariant differentiation of a `C¹` field along a curve within a set of unique
differentiability gives a continuous field, for a continuous connection. -/
lemma continuousOn_covDerivWithin (D : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative D 0] {X : ∀ t, V (γ t)} (hs : UniqueDiffOn ℝ s)
    (hX : ContMDiffOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F)) 1
      (fun t ↦ (⟨γ t, X t⟩ : TotalSpace F V)) s) :
    ContinuousOn (fun t ↦ (⟨γ t, D.covDerivWithin γ s X t⟩ : TotalSpace F V)) s := by
  intro t ht
  let e := trivializationAt F V (γ t)
  let z (u : ℝ) := e.continuousLinearMapAt ℝ (γ u) (X u)
  have he : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V _
  have hγ : ContMDiffWithinAt 𝓘(ℝ) I 1 γ s t := (contMDiffWithinAt_totalSpace_iff.mp
    (hX t ht)).1
  have hz : ContDiffWithinAt ℝ 1 z s t := by
    refine contMDiffWithinAt_iff_contDiffWithinAt.mp
      ((contMDiffWithinAt_totalSpace_iff.mp (hX t ht)).2.congr_of_eventuallyEq ?_
        (e.continuousLinearMapAt_apply_of_mem ℝ he (X t)))
    filter_upwards [hγ.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds he)] with u hu
    exact e.continuousLinearMapAt_apply_of_mem ℝ hu (X u)
  have hd : ContinuousWithinAt (derivWithin z s) s t :=
    (hz.fderivWithin_right_apply (k := fun _ ↦ (1 : ℝ)) (m := 0)
      contDiffWithinAt_const hs (by simp) ht).continuousWithinAt
  have hv := (hγ.velocityWithin (m := 0) (by simp) ht hs).continuousWithinAt
  have hp := mem_chart_source H (γ t)
  have hΓ := D.continuousWithinAt_connectionCoeff_apply
    (v := fun u ↦ (velocityWithin I γ s u).2) hp he hv
  rw [FiberBundle.continuousWithinAt_totalSpace]
  refine ⟨hγ.continuousWithinAt, (hd.add
    (hΓ.clm_apply hz.continuousWithinAt)).congr_of_eventuallyEq_of_mem ?_ ht⟩
  filter_upwards [self_mem_nhdsWithin, hγ.continuousWithinAt.preimage_mem_nhdsWithin
    (((chartAt H (γ t)).open_source.inter e.open_baseSet).mem_nhds ⟨hp, he⟩)]
    with u hu hmem
  have h := D.continuousLinearMapAt_pullbackWithin_eq_connectionCoeff hmem.1 hmem.2
    (hs u hu).uniqueMDiffWithinAt ((hX u hu).mdifferentiableWithinAt one_ne_zero)
    ((fromTangentSpace (𝕜 := ℝ) u).symm 1)
  rw [← covDerivWithin_def, e.continuousLinearMapAt_apply_of_mem ℝ hmem.2,
    mvfderivWithin_eq_fderivWithin, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

end Regularity

end CovariantDerivative

namespace CovariantDerivative

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1] {U V W : ∀ t, TangentSpace I (γ t)}

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- Restrict the regularity of a continuously differentiable tangent connection to zero. -/
lemma contMDiffCovariantDerivative_zero_of_one : ContMDiffCovariantDerivative cov 0 := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num
    infer_instance
  exact ContMDiffCovariantDerivative.of_le cov (n := 1) (by norm_num) (by norm_num)

section Continuous

variable [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]

/-- Continuity of the index density for two continuously differentiable lifts.
Each lift supplies the regularity of the underlying curve. -/
lemma continuousOn_indexFormIntegrand (hs : UniqueDiffOn ℝ s)
    (hV : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) s)
    (hW : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, W t⟩ : TangentBundle I M)) s) :
    ContinuousOn (cov.indexFormIntegrand γ s V W) s := by
  have : ContMDiffCovariantDerivative cov 0 :=
    cov.contMDiffCovariantDerivative_zero_of_one
  have hγ : ContMDiffOn 𝓘(ℝ) I 1 γ s := fun t ht ↦
    (contMDiffWithinAt_totalSpace_iff.mp (hV t ht)).1
  have hT : ContinuousOn (velocityWithin I γ s) s := fun t ht ↦
    ((hγ t ht).velocityWithin (m := 0) (by simp) ht hs).continuousWithinAt
  have hdV : ContMDiffOn 𝓘(ℝ) I.tangent 0
      (fun t ↦ (⟨γ t, cov.covDerivWithin γ s V t⟩ : TangentBundle I M)) s :=
    contMDiffOn_zero_iff.mpr (cov.continuousOn_covDerivWithin hs hV)
  have hdW : ContMDiffOn 𝓘(ℝ) I.tangent 0
      (fun t ↦ (⟨γ t, cov.covDerivWithin γ s W t⟩ : TangentBundle I M)) s :=
    contMDiffOn_zero_iff.mpr (cov.continuousOn_covDerivWithin hs hW)
  exact (hdV.pseudoInner_bundle hdW).continuousOn.sub
    (cov.continuousOn_inner_curvatureTensor hV.continuousOn hT hT hW.continuousOn)

/-- The density of the index form is integrable on the interval of two `C¹` lifts. -/
lemma intervalIntegrable_indexFormIntegrand
    (hV : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (uIcc a b))
    (hW : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, W t⟩ : TangentBundle I M)) (uIcc a b)) :
    IntervalIntegrable (cov.indexFormIntegrand γ (uIcc a b) V W) volume a b := by
  rcases eq_or_ne a b with rfl | hab
  · exact IntervalIntegrable.refl
  have hu : UniqueDiffOn ℝ (uIcc a b) := uniqueDiffOn_Icc (min_lt_max.mpr hab)
  exact (cov.continuousOn_indexFormIntegrand hu hV hW).intervalIntegrable

/-- Additivity in the first field for continuously differentiable lifts. -/
lemma indexForm_add_left
    (hU : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, U t⟩ : TangentBundle I M)) (uIcc a b))
    (hV : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (uIcc a b))
    (hW : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, W t⟩ : TangentBundle I M)) (uIcc a b)) :
    cov.indexForm γ a b (U + V) W = cov.indexForm γ a b U W + cov.indexForm γ a b V W := by
  rcases eq_or_ne a b with rfl | hab
  · simp [indexForm]
  have hu : UniqueDiffOn ℝ (uIcc a b) := uniqueDiffOn_Icc (min_lt_max.mpr hab)
  rw [indexForm, indexForm, indexForm, ← intervalIntegral.integral_add
    (cov.intervalIntegrable_indexFormIntegrand hU hW)
    (cov.intervalIntegrable_indexFormIntegrand hV hW)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  simp only [indexFormIntegrand, cov.covDerivWithin_add (hu t ht)
    ((hU t ht).mdifferentiableWithinAt one_ne_zero)
    ((hV t ht).mdifferentiableWithinAt one_ne_zero), Pi.add_apply, map_add,
    pseudoInner_add_left]
  ring

end Continuous

/-- Homogeneity in the first field, with no regularity needed on the second field. -/
lemma indexForm_smul_left (c : ℝ)
    (hV : MDifferentiableOn 𝓘(ℝ) I.tangent
      (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (uIcc a b)) :
    cov.indexForm γ a b (c • V) W = c * cov.indexForm γ a b V W := by
  rcases eq_or_ne a b with rfl | hab
  · simp [indexForm]
  have hu : UniqueDiffOn ℝ (uIcc a b) := uniqueDiffOn_Icc (min_lt_max.mpr hab)
  rw [indexForm, indexForm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hd : cov.covDerivWithin γ (uIcc a b) (c • V) t =
      c • cov.covDerivWithin γ (uIcc a b) V t :=
    cov.covDerivWithin_const_smul c (hu t ht) (hV t ht)
  simp only [indexFormIntegrand, Pi.smul_apply, hd, map_smul,
    real_pseudoInner_smul_left, mul_sub]

end CovariantDerivative

namespace CovariantDerivative

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1] {U V W : ∀ t, TangentSpace I (γ t)}

/-- Additivity in the second field for continuously differentiable lifts. This does not
require the connection to be torsion free. -/
lemma indexForm_add_right
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    (hU : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, U t⟩ : TangentBundle I M)) (uIcc a b))
    (hV : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (uIcc a b))
    (hW : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, W t⟩ : TangentBundle I M)) (uIcc a b)) :
    cov.indexForm γ a b U (V + W) = cov.indexForm γ a b U V + cov.indexForm γ a b U W := by
  rcases eq_or_ne a b with rfl | hab
  · simp [indexForm]
  have hu : UniqueDiffOn ℝ (uIcc a b) := uniqueDiffOn_Icc (min_lt_max.mpr hab)
  rw [indexForm, indexForm, indexForm, ← intervalIntegral.integral_add
    (cov.intervalIntegrable_indexFormIntegrand hU hV)
    (cov.intervalIntegrable_indexFormIntegrand hU hW)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  simp only [indexFormIntegrand, cov.covDerivWithin_add (hu t ht)
    ((hV t ht).mdifferentiableWithinAt one_ne_zero)
    ((hW t ht).mdifferentiableWithinAt one_ne_zero), Pi.add_apply, pseudoInner_add_right]
  ring

/-- Homogeneity in the second field, with no regularity needed on the first field. -/
lemma indexForm_smul_right (c : ℝ)
    (hW : MDifferentiableOn 𝓘(ℝ) I.tangent
      (fun t ↦ (⟨γ t, W t⟩ : TangentBundle I M)) (uIcc a b)) :
    cov.indexForm γ a b V (c • W) = c * cov.indexForm γ a b V W := by
  rcases eq_or_ne a b with rfl | hab
  · simp [indexForm]
  have hu : UniqueDiffOn ℝ (uIcc a b) := uniqueDiffOn_Icc (min_lt_max.mpr hab)
  rw [indexForm, indexForm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hd : cov.covDerivWithin γ (uIcc a b) (c • W) t =
      c • cov.covDerivWithin γ (uIcc a b) W t :=
    cov.covDerivWithin_const_smul c (hu t ht) (hW t ht)
  simp only [indexFormIntegrand, Pi.smul_apply, hd, pseudoInner_smul_right, mul_sub]

end CovariantDerivative
