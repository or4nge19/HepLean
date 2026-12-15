/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CausalPlain
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.IndexForm
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NormalCoordinates
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Convex

/-!
# Causal displacement in a convex open set

A causal curve has future causal displacement between any two strictly ordered
parameters.

## i. Overview

Start with a centre slightly to the past of the first point. The
local quadric increases strictly along the curve as long as its logarithm is
future timelike. This prevents a first exit. Moving the centre back gives a
closed-cone conclusion. Strict increase for the fixed, displaced centre rules
out a return to the initial point.

The comparison uses the almost everywhere velocity of a locally Lipschitz
curve. No piecewise regular parametrization is required.

## ii. Key results

* `IsParallelOn.mem_cone`
* `IsNormalDomain.logAt_mem_timecone_of_isCausalCurveOn`
* `IsConvexOpen.displacement_swap`
* `IsConvexOpen.displacement_mem_of_isCausalCurveOn`

## iii. Table of contents

- A. Causal displacement in a convex open set

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CausalPlain`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.IndexForm`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NormalCoordinates`
-/

/-!
## A. Causal displacement in a convex open set
-/

public section

open Bundle Set Filter MeasureTheory Manifold
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace CovariantDerivative

section Transport
variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [IsLorentzian I M] {o : TimeOrientation I M} {γ : ℝ → M}
  {s : Set ℝ} {a b : ℝ} {X : ∀ t, TangentSpace I (γ t)}

local notation "C" => TimeOrientation.coneStructure o

/-- Metric parallel transport preserves the chosen half of the causal cone.
Invertibility of parallel transport rules out a zero even for null vectors. -/
lemma IsParallelOn.mem_cone [ContMDiffCovariantDerivative cov 0]
    (hX : cov.IsParallelOn γ s X) (hm : cov.IsPseudoMetricCompatible)
    (hs : s.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ s)
    (ha : a ∈ s) (hb : b ∈ s) (haX : X a ∈ (C).cone (γ a)) :
    X b ∈ (C).cone (γ b) := by
  obtain ⟨_, _, hc⟩ := o.mem_coneStructure_cone.mp haX
  refine (o.mem_cone_iff_of_isPreconnected
    (X := fun t ↦ ⟨γ t, X t⟩) (isPreconnected_iff_ordConnected.mpr hs)
    hX.1.continuousOn ?_ ha hb).mp haX
  intro t ht
  refine ⟨hc.1.1.trans_eq (hm.inner_eq_of_isParallelOn hs hX hX ht ha), ?_⟩
  intro he
  have hz : X t = 0 := he
  have ht' := cov.parallelTransportAlong_apply hs hγ ht ha hX
  rw [hz, map_zero] at ht'
  exact hc.ne_zero ht'.symm

omit [T2Space M] in
/-- A timelike parallel field stays in the same timecone along a connected curve. -/
lemma IsParallelOn.mem_timecone (hX : cov.IsParallelOn γ s X)
    (hm : cov.IsPseudoMetricCompatible) (hs : s.OrdConnected)
    (ha : a ∈ s) (hb : b ∈ s) (haX : X a ∈ o.timecone (γ a)) :
    X b ∈ o.timecone (γ b) := by
  have ht (t : ℝ) (ht : t ∈ s) : IsTimelike (X t) := by
    unfold IsTimelike
    rw [hm.inner_eq_of_isParallelOn hs hX hX ha ht]
    exact o.isTimelike_of_mem_timecone haX
  have hc : X b ∈ (C).cone (γ b) :=
    (o.mem_cone_iff_of_isPreconnected
      (X := fun t ↦ ⟨γ t, X t⟩) (isPreconnected_iff_ordConnected.mpr hs)
      hX.1.continuousOn (fun t h ↦ (ht t h).isCausal) ha hb).mp
      (o.timecone_subset_coneStructure_cone _ haX)
  obtain ⟨v, hv, h⟩ := o.mem_coneStructure_cone.mp hc
  rw [o.timecone_eq_of_mem hv]
  exact ⟨ht b hb, h.2⟩

/-- One future-directed velocity makes the entire geodesic future causal. -/
lemma IsGeodesicOn.isCausalCurveOn [ContMDiffCovariantDerivative cov 0]
    (hg : cov.IsGeodesicOn γ s) (hm : cov.IsPseudoMetricCompatible)
    (hs : s.OrdConnected) (ha : a ∈ s)
    (hv : (velocityWithin I γ s a).2 ∈ (C).cone (γ a)) : (C).IsCausalCurveOn γ s := by
  have hne : (velocityWithin I γ s a).2 ≠ 0 := fun he ↦ (C).blunt _ (he ▸ hv)
  have hu := hs.uniqueDiffOn
    (Set.Infinite.of_accPt (accPt_of_velocityWithin_ne_zero hne)).nontrivial
  have hγ := hg.contMDiffOn_one hu
  refine IsPiecewiseConeCurveOn.isCausalCurveOn
    (IsPiecewiseConeCurveOn.of_contMDiffOn hs hγ le_rfl ?_)
  exact fun _ _ _ hsub _ ht ↦ hg.isParallelOn_velocityWithin.mem_cone hm hs hγ ha (hsub ht) hv

omit [T2Space M] in
/-- One future timelike velocity makes the entire geodesic future timelike. -/
lemma IsGeodesicOn.isTimelikeCurveOn (hg : cov.IsGeodesicOn γ s)
    (hm : cov.IsPseudoMetricCompatible) (hs : s.OrdConnected) (ha : a ∈ s)
    (hv : (velocityWithin I γ s a).2 ∈ o.timecone (γ a)) : (C).IsTimelikeCurveOn γ s := by
  have hne := (o.isTimelike_of_mem_timecone hv).isCausal.2
  have hu := hs.uniqueDiffOn
    (Set.Infinite.of_accPt (accPt_of_velocityWithin_ne_zero hne)).nontrivial
  refine IsPiecewiseConeCurveOn.of_contMDiffOn hs (hg.contMDiffOn_one hu) le_rfl ?_
  exact fun _ _ _ hsub _ ht ↦ o.timecone_subset_timelike _
    (hg.isParallelOn_velocityWithin.mem_timecone hm hs ha (hsub ht) hv)

end Transport

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] [IsLorentzian I M]
  {p q : M} {U : Set (TangentSpace I p)} {V : Set M}
  {o : TimeOrientation I M} {γ : ℝ → M} {a b : ℝ}

local notation "C" => TimeOrientation.coneStructure o

/-- For a metric connection the maximal geodesic of a future causal vector is
future causal on its entire domain, even if a boundary reduces it to a point. -/
lemma IsPseudoMetricCompatible.isCausalCurveOn_maximalGeodesic
    (hm : cov.IsPseudoMetricCompatible) {v : TangentBundle I M}
    (hv : v.2 ∈ (C).cone v.proj) :
    (C).IsCausalCurveOn (cov.maximalGeodesic v) (cov.geodesicDomain v) := by
  have h0 := cov.zero_mem_geodesicDomain v
  rcases (cov.geodesicDomain v).subsingleton_or_nontrivial with hs | hs
  · rw [hs.eq_singleton_of_mem h0]
    refine ⟨ordConnected_singleton, ?_, by simp⟩
    rintro t (rfl : t = 0)
    refine ⟨{0}, self_mem_nhdsWithin, 0, ?_, ?_⟩
    · exact mapsTo_singleton.mpr (mem_extChartAt_source _)
    · rintro a (rfl : a = 0) b (rfl : b = 0)
      simp
  obtain ⟨hg, he⟩ := cov.isGeodesicOn_maximalGeodesic v hs
  have : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  exact hg.isCausalCurveOn hm (cov.ordConnected_geodesicDomain v) h0
    ((congrArg (fun w : TangentBundle I M ↦ w.2 ∈ (C).cone w.proj) he).mpr hv)

/-- Future timelike initial displacement implies future timelike position vector. -/
lemma IsNormalDomain.radialField_mem_timecone (hU : cov.IsNormalDomain p U)
    (hm : cov.IsPseudoMetricCompatible) (hq : q ∈ cov.expAt p '' U)
    (hf : cov.logAt p U q ∈ o.timecone p) : cov.radialField p U q ∈ o.timecone q := by
  obtain ⟨hg, -, -, -, h0, -⟩ := hU.isGeodesicOn_radial_and_unique hq
  let P := fun z : TangentBundle I M ↦ z.2 ∈ o.timecone z.proj
  exact (congrArg P (hU.velocityWithin_one_radial hq)).mp
    (hg.isParallelOn_velocityWithin.mem_timecone hm ordConnected_Icc
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ((congrArg P h0).mpr hf))

/-- The exponential map takes future timelike vectors in a normal domain
to the chronological future of the centre. -/
lemma IsNormalDomain.chronoLT_of_logAt_mem_timecone (hU : cov.IsNormalDomain p U)
    (hm : cov.IsPseudoMetricCompatible) (hq : q ∈ cov.expAt p '' U)
    (hf : cov.logAt p U q ∈ o.timecone p) : (C).ChronoLT p q := by
  obtain ⟨hg, he, he', -, h0, -⟩ := hU.isGeodesicOn_radial_and_unique hq
  refine ⟨_, hg.isTimelikeCurveOn hm ordConnected_Icc
    (left_mem_Icc.mpr zero_le_one) ?_, he, he'⟩
  exact (congrArg (fun z : TangentBundle I M ↦ z.2 ∈ o.timecone z.proj) h0).mpr hf

/-- The radial quadric increases strictly along every causal curve in the
radial timelike future, including curves with only almost everywhere velocities. -/
lemma IsNormalDomain.strictMonoOn_radialQuadric {s : Set ℝ}
    (hU : cov.IsNormalDomain p U) (hcov : cov.IsPseudoLeviCivitaConnection)
    (hγ : (C).IsCausalCurveOn γ s) (hγU : MapsTo γ s (cov.expAt p '' U))
    (hL : ∀ t ∈ s, cov.logAt p U (γ t) ∈ o.timecone p) :
    StrictMonoOn (cov.radialQuadric p U ∘ γ) s := by
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := IsManifold.of_le (n := 3) (by norm_num)
  have : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) := ‹ContMDiffCovariantDerivative cov 1›
  let Q := cov.radialQuadric p U
  have hQ : ContMDiffOn I 𝓘(ℝ) 1 Q (cov.expAt p '' U) :=
    hU.contMDiffOn_radialQuadric (n := 1) le_rfl
  refine hγ.strictMonoOn_comp_of_ae (f := Q) (fun t h ↦
    hQ.contMDiffAt (hU.isOpen_image.mem_nhds (hγU h))) (1 : StrongDual ℝ ℝ) ?_
  filter_upwards [hγ.ae_velocity_mem, ae_restrict_mem hγ.ordConnected.measurableSet] with t hv h
  have hr := hU.radialField_mem_timecone hcov.isPseudoMetricCompatible (hγU h) (hL t h)
  have hd := gradient_eq_iff.mp (hU.gradient_radialQuadric hcov (hγU h))
    (velocity I γ t).2
  have he := real_pseudoInner_smul_left (2 : ℝ) (cov.radialField p U (γ t))
    (velocity I γ t).2
  replace hd := he.symm.trans hd
  have hpos := ((o.mem_coneStructure_cone_iff hr).mp hv.2).2
  exact (mul_pos zero_lt_two (hpos.trans_eq
    (real_pseudoInner_comm (cov.radialField p U (γ t)) (velocity I γ t).2))).trans_eq hd

/-- A causal curve staying in a normal neighbourhood and starting in the radial
timelike future stays there. The quadric is strictly increasing. -/
lemma IsNormalDomain.logAt_mem_timecone_of_isCausalCurveOn
    (hU : cov.IsNormalDomain p U) (hcov : cov.IsPseudoLeviCivitaConnection)
    (hγ : (C).IsCausalCurveOn γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) (cov.expAt p '' U))
    (ha : cov.logAt p U (γ a) ∈ o.timecone p) :
    (∀ t ∈ Icc a b, cov.logAt p U (γ t) ∈ o.timecone p) ∧
      StrictMonoOn (cov.radialQuadric p U ∘ γ) (Icc a b) := by
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := IsManifold.of_le (n := 3) (by norm_num)
  have : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) := ‹ContMDiffCovariantDerivative cov 1›
  let Q := cov.radialQuadric p U
  let L : ℝ → TangentSpace I p := cov.logAt p U ∘ γ
  have hL : ContinuousOn L (Icc a b) := hU.continuousOn_logAt.comp hγ.continuousOn hγU
  have hQ : ContMDiffOn I 𝓘(ℝ) 1 Q (cov.expAt p '' U) :=
    hU.contMDiffOn_radialQuadric (n := 1) le_rfl
  have ht : 0 < Q (γ a) := o.isTimelike_of_mem_timecone ha
  let s := {t | L t ∈ insert 0 ((C).cone p : Set (TangentSpace I p)) ∧ Q (γ a) ≤ Q (γ t)}
  have hs : IsClosed (s ∩ Icc a b) := by
    have hc := hL.preimage_isClosed_of_isClosed isClosed_Icc
      (o.isClosedConeBundle_coneStructure.isClosed_insert_zero_cone p)
    have hd := (hQ.continuousOn.comp hγ.continuousOn hγU).preimage_isClosed_of_isClosed
      isClosed_Icc (isClosed_Ici (a := Q (γ a)))
    rw [inter_comm]
    have he := hc.inter hd
    rw [← inter_inter_distrib_left] at he
    exact he
  have htime {t : ℝ} (h : t ∈ s) : L t ∈ o.timecone p := by
    have hpos : IsTimelike (L t) := ht.trans_le h.2
    have hm := (mem_insert_iff.mp h.1).resolve_left hpos.isCausal.2
    obtain ⟨v, hv, hc⟩ := o.mem_coneStructure_cone.mp hm
    rw [o.timecone_eq_of_mem hv]
    exact ⟨hpos, hc.2⟩
  have hstay : Icc a b ⊆ s := by
    refine hs.Icc_subset_of_forall_mem_nhdsWithin
      ⟨Or.inr (o.timecone_subset_coneStructure_cone _ ha), le_rfl⟩ ?_
    rintro x ⟨hx, hax, hxb⟩
    have ho : IsOpen (o.timecone p) := by
      rw [← o.interior_coneStructure_cone]
      exact isOpen_interior
    have hn := (hL x ⟨hax, hxb.le⟩).preimage_mem_nhdsWithin (ho.mem_nhds (htime hx))
    have hn' : L ⁻¹' o.timecone p ∈ 𝓝[≥] x := by
      rw [← nhdsWithin_Icc_eq_nhdsGE hxb]
      exact nhdsWithin_mono _ (Icc_subset_Icc_left hax) hn
    obtain ⟨z, hxz, hz⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hn'
    filter_upwards [Ioo_mem_nhdsGT hxb, Ioo_mem_nhdsGT hxz] with y hy hyz
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hax hy.2.le
    have hxy : ∀ t ∈ Icc x y, L t ∈ o.timecone p :=
      fun t h ↦ hz ⟨h.1, h.2.trans_lt hyz.2⟩
    have hmono := hU.strictMonoOn_radialQuadric hcov (hγ.mono hsub ordConnected_Icc)
      (hγU.mono_left hsub) hxy
    exact ⟨Or.inr (o.timecone_subset_coneStructure_cone _ (hxy y (right_mem_Icc.mpr hy.1.le))),
      hx.2.trans (hmono (left_mem_Icc.mpr hy.1.le) (right_mem_Icc.mpr hy.1.le) hy.1).le⟩
  exact ⟨fun _ h ↦ htime (hstay h), hU.strictMonoOn_radialQuadric hcov hγ hγU
    fun _ h ↦ htime (hstay h)⟩

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] [IsLorentzian I M] in
/-- Reversing the geodesic in a convex open set identifies the displacement
back to the centre with the negative position vector. -/
lemma IsConvexOpen.displacement_swap (hV : cov.IsConvexOpen V) (hp : p ∈ V) (hq : q ∈ V) :
    cov.displacement V (q, p) = ⟨q, -cov.radialField p (cov.normalDomain p V) q⟩ := by
  have hU := hV.isNormalDomain_normalDomain hp
  have hq' := hV.mem_image_normalDomain hp hq
  obtain ⟨hg, -, h1, hm, -, -⟩ := hU.isGeodesicOn_radial_and_unique hq'
  have he : (fun t : ℝ ↦ -1 * t + 1) ⁻¹' Icc (0 : ℝ) 1 = Icc 0 1 := by
    ext t
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  have hr := hg.comp_mul_add (-1) 1
  have hv := hg.velocityWithin_comp_mul_add (-1) 1 (t := 0)
    (by rw [he]; exact left_mem_Icc.mpr zero_le_one)
  rw [he] at hr hv
  have hd := hV.velocityWithin_eq_displacement (pq := (q, p)) hr
    (by simpa using h1) (by simp) (by
      intro t ht
      have h : -1 * t + 1 ∈ Icc (0 : ℝ) 1 := by constructor <;> rcases ht with ⟨_, _⟩ <;> linarith
      exact cov.image_normalDomain_subset V (hm h))
  rw [← hd, hv]
  simp only [neg_one_smul]
  have hvel := congrArg (fun z : TangentBundle I M ↦ (⟨z.proj, -z.2⟩ : TangentBundle I M))
    (hU.velocityWithin_one_radial hq')
  let σ : ℝ → M := fun t ↦ cov.expAt p (t • cov.logAt p (cov.normalDomain p V) q)
  exact (congrArg (fun t : ℝ ↦ (⟨σ t, -(velocityWithin I σ (Icc 0 1) t).2⟩ : TangentBundle I M))
    (by norm_num : -1 * (0 : ℝ) + 1 = 1)).trans hvel

/-- In a convex open set the displacement of the endpoints of every future causal
curve in the set is future causal. Move the centre slightly to the past.
The quadric then starts strictly positive, and closedness gives the result at the
original centre without any differentiability at the initial time. -/
lemma IsConvexOpen.displacement_mem_of_isCausalCurveOn (hV : cov.IsConvexOpen V)
    (hcov : cov.IsPseudoLeviCivitaConnection) (hγ : (C).IsCausalCurveOn γ (Icc a b))
    (hab : a < b) (hγV : MapsTo γ (Icc a b) V) :
    (cov.displacement V (γ a, γ b)).2 ∈ (C).cone (γ a) := by
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := IsManifold.of_le (n := 3) (by norm_num)
  have : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) := ‹ContMDiffCovariantDerivative cov 1›
  have ha := hγV (left_mem_Icc.mpr hab.le)
  have hb := hγV (right_mem_Icc.mpr hab.le)
  have hU := hV.isNormalDomain_normalDomain ha
  obtain ⟨v, hv⟩ := (-o).nonempty_timecone (γ a)
  let z : E := v
  let c : ℝ → M := fun r ↦ cov.expAt (γ a) (r • z)
  have hz : Tendsto (fun r : ℝ ↦ r • z) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous fun r : ℝ ↦ r • z := by fun_prop
    exact (hh.tendsto' 0 0 (zero_smul ℝ z)).mono_left nhdsWithin_le_nhds
  have hc : Tendsto c (𝓝[>] 0) (𝓝 (γ a)) := by
    have h := (hU.mdifferentiableAt hU.zero_mem).continuousAt.tendsto.comp hz
    rw [expAt_eq_exp, exp_zero] at h
    exact h
  have hd := ((hV.contMDiffOn_displacement (n := 1) le_rfl).continuousOn.continuousAt
    ((hV.isOpen.prod hV.isOpen).mem_nhds (x := (γ a, γ b)) ⟨ha, hb⟩)).tendsto.comp
      (hc.prodMk_nhds (tendsto_const_nhds (x := γ b)))
  have hh : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (cov.displacement V (c r, γ b)).2 ∈ (C).cone (c r) ∧ γ a ≠ γ b := by
    filter_upwards [hz.eventually (hU.isOpen.mem_nhds hU.zero_mem), self_mem_nhdsWithin,
      hc.eventually (hV.isOpen.mem_nhds ha)] with r hr hr0 hrc
    have hp : cov.logAt (γ a) (cov.normalDomain (γ a) V) (c r) ∈ (-o).timecone (γ a) := by
      rw [hU.logAt_expAt hr, (-o).timecone_eq_of_mem hv]
      exact ((-o).isTimelike_of_mem_timecone hv).isFutureTimelike_self.smul hr0
    have hp' : cov.logAt (c r) (cov.normalDomain (c r) V) (γ a) ∈ o.timecone (c r) := by
      have ht := hU.radialField_mem_timecone hcov.isPseudoMetricCompatible
        (hV.mem_image_normalDomain ha hrc) hp
      exact (congrArg (fun w : TangentBundle I M ↦ w.2 ∈ o.timecone w.proj)
        (hV.displacement_swap ha hrc)).mpr ht
    have hm : MapsTo γ (Icc a b) (cov.expAt (c r) '' cov.normalDomain (c r) V) :=
      by rw [hV.image_normalDomain hrc]; exact hγV
    obtain ⟨hq, hmono⟩ := (hV.isNormalDomain_normalDomain hrc).logAt_mem_timecone_of_isCausalCurveOn
      hcov hγ hm hp'
    refine ⟨o.timecone_subset_coneStructure_cone _ (hq b (right_mem_Icc.mpr hab.le)), ?_⟩
    exact fun he ↦ (hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab).ne
      (congrArg (cov.radialQuadric (c r) (cov.normalDomain (c r) V)) he)
  have ht := o.isClosedConeBundle_coneStructure.mem_of_tendsto hd
    (hh.mono fun _ h ↦ Or.inl h.1)
  refine ht.resolve_right fun he ↦ ?_
  obtain ⟨_, -, hne⟩ := hh.exists
  have he' : (cov.displacement V (γ a, γ b)).2 = 0 := he
  have heq := expAt_logAt (hV.mem_image_normalDomain ha hb)
  have hz : cov.logAt (γ a) (cov.normalDomain (γ a) V) (γ b) = 0 := he'
  rw [hz, expAt_eq_exp, exp_zero] at heq
  exact hne heq
end CovariantDerivative
