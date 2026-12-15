/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NormalMaximizer
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EnergyCondition

/-!
# Hawking's cosmological singularity theorem

We use the unaveraged expansion of the immersed slice.

## i. Overview

For a future unit
normal it is the negative of the trace of the shape operator in O'Neill's
convention. Thus a trace of convergence at least `β` gives the proper time
bound `dim S / β`. The weighted version tests only realizing future timelike
normals. Nonnegative timelike Ricci curvature in the chronological future
of the slice suffices for the pointwise corollaries.

## ii. Key results

* `exists_normal_maximizer_of_isFutureCauchyHypersurface` realizes positive separation.
* `hawking_timeSeparationFrom_le_of_integral_ricci_ge` bounds all future separations.
* `hawking_lorentzianLength_le_of_integral_ricci_ge` extends O'Neill 14.55A to rough
  causal curves and a weighted integral condition on realizing normals.
* `hawking_lorentzianLength_le_of_isFutureCauchyHypersurface` gives the pointwise
  form of 14.55A using only the chronological future.
* `hawking_of_integral_ricci_ge` excludes future timelike geodesic completeness.
* `hawking_timeSeparationFrom_le`, `hawking_lorentzianLength_le` and `hawking` are the
  full-Cauchy specializations with pointwise timelike convergence.

## iii. Table of contents

- A. Hawking's cosmological singularity theorem

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry*, Theorems 14.44 and 14.55A.
* M. Kunzinger, R. Steinbauer, M. Stojković and J. Vickers,
  *Hawking's singularity theorem for C¹,¹-metrics*, Remark 1.2 and equation (17).
-/

/-!
## A. Hawking's cosmological singularity theorem
-/

public section

open Bundle Set Filter MeasureTheory Manifold
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

open Module

namespace PseudoRiemannian.TimeOrientation

section Completeness

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M}

local notation "Dg" => pseudoLeviCivitaConnection I M

variable (o) in
/-- Every future timelike initial velocity admits every nonnegative affine time. -/
@[expose] def IsFutureTimelikeComplete : Prop :=
  ∀ v : TangentBundle I M, v.2 ∈ o.timecone v.proj → Ici (0 : ℝ) ⊆ (Dg).geodesicDomain v

end Completeness

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M}

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "C" => TimeOrientation.coneStructure o

variable [BoundarylessManifold I M]

/-- A full Cauchy slice is future Cauchy. The connection supplies metrizability. -/
lemma isFutureCauchyHypersurface_of_isCauchyHypersurface {P : Set M}
    (hS : (C).IsCauchyHypersurface P) : (C).IsFutureCauchyHypersurface P := by
  have : ParacompactSpace M := (Dg).paracompactSpace
  have := Manifold.metrizableSpace_of_paracompactSpace I M
  have hc := o.isContinuous_coneStructure.toIsProper
  exact hS.isFutureCauchyHypersurface
    (fun x ↦ ⟨closure_nonempty_iff.mp ⟨x, hc.mem_closure_chronoPast x⟩,
      closure_nonempty_iff.mp ⟨x, hc.mem_closure_chronoFuture x⟩⟩)
    o.isCausallyPlain_coneStructure

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [BoundarylessManifold J N]
  {ι : N → M} {q : M} {β : ℝ}

local notation "S" => Set.range ι
local notation "d" => (finrank ℝ F : ℝ)
local notation "A" => Icc (0 : ℝ) 1

omit [FiniteDimensional ℝ F] in
/-- A positive separation from a future Cauchy source is attained normally. This also
works at self-intersections and requires no rank condition on its parametrization. -/
lemma exists_normal_maximizer_of_isFutureCauchyHypersurface
    (hi : ContMDiff J I 2 ι) (hS : (C).IsFutureCauchyHypersurface S)
    (hpos : 0 < o.timeSeparationFrom S q) :
    ∃ (p : N) (k : TangentSpace I (ι p)) (γ : ℝ → M),
      (Dg).IsGeodesicOn γ A ∧ γ 1 = q ∧ velocityWithin I γ A 0 = ⟨ι p, k⟩ ∧
      k ∈ o.timecone (ι p) ∧ (∀ u, pseudoInner ℝ k (mfderiv J I ι p u) = 0) ∧
      ENNReal.ofReal (√(pseudoInner ℝ k k)) = o.timeSeparationFrom S q := by
  have hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  obtain ⟨γ, hg, ⟨p, hp⟩, hq, hv, hl⟩ :=
    o.exists_isGeodesicOn_timeSeparationFrom_of_isFutureCauchyHypersurface hcov hS hpos
  obtain ⟨k, hk⟩ : ∃ k : TangentSpace I (ι p), velocityWithin I γ A 0 = ⟨ι p, k⟩ :=
    ⟨_, (TotalSpace.mk_cast hp.symm (velocityWithin I γ A 0).2).symm⟩
  have ht := (congrArg (fun z : TangentBundle I M ↦ z.2 ∈ o.timecone z.proj) hk).mp hv
  rw [hg.lorentzianLength_eq hcov.isPseudoMetricCompatible zero_le_one,
    sub_zero, one_mul, hk] at hl
  have hl' : ENNReal.ofReal (√(pseudoInner ℝ k k)) = o.timeSeparationFrom S q := hl
  refine ⟨p, k, γ, hg, hq, hk, ht, ?_, hl'⟩
  exact inner_mfderiv_eq_zero_of_eq_timeSeparationFrom hcov (hi p)
    BoundarylessManifold.isInteriorPoint (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    hg (o.timecone_subset_coneStructure_cone _ ht) hk (by rw [one_mul, hq, hl'])

omit [FiniteDimensional ℝ F] in
/-- A positive separation from a Cauchy source is attained normally. -/
lemma exists_normal_maximizer_of_isCauchyHypersurface
    (hi : ContMDiff J I 2 ι) (hS : (C).IsCauchyHypersurface S)
    (hpos : 0 < o.timeSeparationFrom S q) :
    ∃ (p : N) (k : TangentSpace I (ι p)) (γ : ℝ → M),
      (Dg).IsGeodesicOn γ A ∧ γ 1 = q ∧ velocityWithin I γ A 0 = ⟨ι p, k⟩ ∧
      k ∈ o.timecone (ι p) ∧ (∀ u, pseudoInner ℝ k (mfderiv J I ι p u) = 0) ∧
      ENNReal.ofReal (√(pseudoInner ℝ k k)) = o.timeSeparationFrom S q :=
  exists_normal_maximizer_of_isFutureCauchyHypersurface hi
    (isFutureCauchyHypersurface_of_isCauchyHypersurface hS) hpos

omit [BoundarylessManifold I M] in
/-- Pointwise timelike convergence in the chronological future gives nonnegative
weighted Ricci integral on every future timelike geodesic from the source.
The two endpoints do not enter the sign test. -/
lemma integral_ricci_nonneg_of_nonnegOnTimelikeCone {P : Set M}
    (hRic : ∀ x ∈ (C).chronoFuture P, NonnegOnTimelikeCone ((Dg).ricci x))
    {x : M} (hx : x ∈ P) {k : TangentSpace I x} {γ : ℝ → M}
    (hg : (Dg).IsGeodesicOn γ A) (h0 : velocityWithin I γ A 0 = ⟨x, k⟩)
    (hk : k ∈ o.timecone x) (f : ℝ → ℝ) :
    let T : ∀ t, TangentSpace I (γ t) := fun t ↦ (velocityWithin I γ A t).2
    0 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 * (Dg).ricci (γ t) (T t) (T t) := by
  have hm := (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection
    I (M := M)).isPseudoMetricCompatible
  have hv := (congrArg (fun z : TangentBundle I M ↦ z.2 ∈ o.timecone z.proj) h0).mpr hk
  have ha := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have : ContMDiffCovariantDerivative (Dg) 0 :=
    (Dg).contMDiffCovariantDerivative_zero_of_one
  have ht := hg.isTimelikeCurveOn (o := o) hm ordConnected_Icc ha hv
  let R := fun t ↦ (Dg).ricci (γ t) (velocityWithin I γ A t).2 (velocityWithin I γ A t).2
  have hR (t) (ht' : t ∈ Ioo (0 : ℝ) 1) : 0 ≤ R t := by
    have hc : γ t ∈ (C).chronoFuture P := by
      have he : γ 0 = x := congrArg TotalSpace.proj h0
      refine ⟨γ 0, he.symm ▸ hx, ?_⟩
      exact Manifold.ConeStructure.chronoLT_of_isTimelikeCurveOn
        (ht.mono (Icc_subset_Icc_right ht'.2.le) ordConnected_Icc) ht'.1
    exact hRic _ hc _ (o.isTimelike_of_mem_timecone
      (hg.isParallelOn_velocityWithin.mem_timecone hm ordConnected_Icc ha
        (Ioo_subset_Icc_self ht') hv))
  intro T
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun t ht ↦ mul_nonneg (sq_nonneg _) (hR t ht)

variable (hi : IsSpacelikeImmersion J I 2 ι)
  (hF : o.coneStructure.IsFutureCauchyHypersurface (range ι))
  (hS : o.coneStructure.IsCauchyHypersurface (range ι))
  (hdim : finrank ℝ E = finrank ℝ F + 1)
  (hβ : 0 < β)
  (hθ : letI := (hi.metric one_le_two).toPseudoInnerProductSpace
        ∀ p : N, ∀ k ∈ o.timecone (ι p), (∀ u, pseudoInner ℝ k (mfderiv J I ι p u) = 0) →
          (hi.isIsometricImmersion one_le_two).nullExpansion
            (pseudoLeviCivitaConnection I M) p k ≤ -β * √(pseudoInner ℝ k k))

include hi hdim hβ hθ

section Weighted

variable (hRic : ∀ (p : N) (k : TangentSpace I (ι p)) (γ : ℝ → M),
    (pseudoLeviCivitaConnection I M).IsGeodesicOn γ (Icc 0 1) →
    velocityWithin I γ (Icc 0 1) 0 = ⟨ι p, k⟩ → k ∈ o.timecone (ι p) →
    (∀ u, pseudoInner ℝ k (mfderiv J I ι p u) = 0) →
    ENNReal.ofReal (√(pseudoInner ℝ k k)) = o.timeSeparationFrom (range ι) (γ 1) →
    let T : ∀ t, TangentSpace I (γ t) := fun t ↦ (velocityWithin I γ (Icc 0 1) t).2
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * (pseudoLeviCivitaConnection I M).ricci
      (γ t) (T t) (T t))

include hF hRic

/-- **Hawking's separation bound** from a future Cauchy hypersurface. Only the
weighted Ricci integral on realizing future timelike normals is tested. -/
lemma hawking_timeSeparationFrom_le_of_integral_ricci_ge (q : M) :
    o.timeSeparationFrom S q ≤ ENNReal.ofReal (d / β) := by
  rcases eq_or_ne (o.timeSeparationFrom S q) 0 with hz | hz
  · rw [hz]; exact zero_le
  obtain ⟨p, k, γ, hg, hq, h0, hk, hn, hl⟩ :=
    exists_normal_maximizer_of_isFutureCauchyHypersurface hi.contMDiff hF (pos_of_ne_zero hz)
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  let h := hi.isIsometricImmersion one_le_two
  have hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  have hineq := integral_ricci_le_of_eq_timeSeparationFrom h hcov
    BoundarylessManifold.isInteriorPoint (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    hg hk h0 hdim (fun _ hu ↦ hi.pseudoInner_metric_neg one_le_two hu)
    (by rw [one_mul, hq, hl]) (f := fun t ↦ 1 - t / 1) (by fun_prop) (by norm_num)
  have hnonneg := hRic p k γ hg h0 hk hn (by rw [hq, hl])
  rw [integral_sq_derivWithin_one_sub_div zero_lt_one] at hineq
  simp only [div_one, sub_zero, one_pow, one_mul, mul_one] at hineq
  rw [← hl]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hβ).mpr ?_)
  linarith only [hnonneg.trans hineq, hθ p k hk hn]

/-- **Hawking's proper time bound** (O'Neill 14.55A). The bound holds also
for rough causal curves, including null arcs and degenerate intervals. -/
lemma hawking_lorentzianLength_le_of_integral_ricci_ge {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hγ : (C).IsCausalCurveOn γ (Icc a b)) (ha : γ a ∈ S) :
    lorentzianLength I γ a b ≤ d / β := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ d / β)).mp
  exact (o.lorentzianLength_le_timeSeparation hab hγ).trans
    ((o.timeSeparation_le_timeSeparationFrom ha).trans
      (hawking_timeSeparationFrom_le_of_integral_ricci_ge hi hF hdim hβ hθ hRic _))

/-- **Hawking's singularity theorem** with weighted Ricci convergence
for a nonempty spacelike future Cauchy hypersurface. -/
lemma hawking_of_integral_ricci_ge [Nonempty N] : ¬ o.IsFutureTimelikeComplete := by
  intro hfull
  obtain ⟨p⟩ := ‹Nonempty N›
  obtain ⟨v, hv⟩ := o.nonempty_timecone (ι p)
  let z : TangentBundle I M := ⟨ι p, v⟩
  let r := √(pseudoInner ℝ v v)
  have hr : 0 < r := Real.sqrt_pos.mpr (o.isTimelike_of_mem_timecone hv)
  let t := (d / β + 1) / r
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨hg, h0⟩ := (Dg).isGeodesicOn_maximalGeodesic_Icc ht (hfull z hv ht.le)
  have hm := (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection
    I (M := M)).isPseudoMetricCompatible
  have : ContMDiffCovariantDerivative (Dg) 0 :=
    (Dg).contMDiffCovariantDerivative_zero_of_one
  have hc := hg.isCausalCurveOn (o := o) hm ordConnected_Icc (left_mem_Icc.mpr ht.le)
    ((congrArg (fun w : TangentBundle I M ↦ w.2 ∈ (C).cone w.proj) h0).mpr
      (o.timecone_subset_coneStructure_cone _ hv))
  have hle := hawking_lorentzianLength_le_of_integral_ricci_ge hi hF hdim hβ hθ hRic
    ht.le hc
    ⟨p, (congrArg TotalSpace.proj h0).symm⟩
  rw [hg.lorentzianLength_eq hm ht.le, sub_zero, h0] at hle
  have he : t * r ≤ d / β := hle
  unfold t at he
  rw [div_mul_cancel₀ _ hr.ne'] at he
  exact (lt_add_one _).not_ge he

end Weighted

variable (hRic : ∀ x ∈ o.coneStructure.chronoFuture (range ι),
    NonnegOnTimelikeCone ((pseudoLeviCivitaConnection I M).ricci x))

include hRic

include hF in
/-- **Hawking's proper time bound** (O'Neill 14.55A) for a future Cauchy slice.
Convergence is required only in its chronological future. For the unaveraged
expansion used here the bound is the slice dimension divided by `β`. -/
lemma hawking_lorentzianLength_le_of_isFutureCauchyHypersurface
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : (C).IsCausalCurveOn γ (Icc a b)) (ha : γ a ∈ S) :
    lorentzianLength I γ a b ≤ d / β :=
  hawking_lorentzianLength_le_of_integral_ricci_ge hi hF hdim hβ hθ
    (fun p _ _ hg h0 hk _ _ ↦ integral_ricci_nonneg_of_nonnegOnTimelikeCone hRic
      (mem_range_self p) hg h0 hk (fun t ↦ 1 - t)) hab hγ ha

include hS

/-- Full-Cauchy separation bound under timelike convergence in the chronological future. -/
lemma hawking_timeSeparationFrom_le (q : M) :
    o.timeSeparationFrom S q ≤ ENNReal.ofReal (d / β) :=
  hawking_timeSeparationFrom_le_of_integral_ricci_ge hi
    (isFutureCauchyHypersurface_of_isCauchyHypersurface hS) hdim hβ hθ
    (fun p _ _ hg h0 hk _ _ ↦ integral_ricci_nonneg_of_nonnegOnTimelikeCone hRic
      (mem_range_self p) hg h0 hk (fun t ↦ 1 - t)) q

/-- Full-Cauchy specialization of O'Neill 14.55A for arbitrary causal curves. -/
lemma hawking_lorentzianLength_le {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : (C).IsCausalCurveOn γ (Icc a b)) (ha : γ a ∈ S) :
    lorentzianLength I γ a b ≤ d / β :=
  hawking_lorentzianLength_le_of_isFutureCauchyHypersurface hi
    (isFutureCauchyHypersurface_of_isCauchyHypersurface hS) hdim hβ hθ hRic hab hγ ha

/-- **Hawking's singularity theorem**, full-Cauchy specialization with
pointwise timelike convergence in the chronological future of the slice. -/
lemma hawking [Nonempty N] : ¬ o.IsFutureTimelikeComplete :=
  hawking_of_integral_ricci_ge hi (isFutureCauchyHypersurface_of_isCauchyHypersurface hS)
    hdim hβ hθ (fun p _ _ hg h0 hk _ _ ↦ integral_ricci_nonneg_of_nonnegOnTimelikeCone
      hRic (mem_range_self p) hg h0 hk (fun t ↦ 1 - t))

end PseudoRiemannian.TimeOrientation
