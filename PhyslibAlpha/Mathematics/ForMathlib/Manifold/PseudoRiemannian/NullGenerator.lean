/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CausalDisplacement
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NormalGenerator

/-!
# Null generators of the horismos

Subdivide a causal curve into arcs contained in convex open sets.

## i. Overview

In the
absence of a chronological shortcut each displacement is null. At a join,
a timelike sum of the incident velocities would give such a shortcut.
Consequently the velocities are positively proportional, and uniqueness for
the geodesic spray joins the segments with an affine parameter.

* `IsPseudoLeviCivitaConnection.exists_expAt_of_isCausalCurveOn` also treats
  nontrivial loops in the interior of a manifold with boundary.
* `TimeOrientation.exists_null_expAt_of_horismos` gives a generator between
  distinct events at affine time one.
* `TimeOrientation.isFutureNullComplete_iff` tests future null completeness
  on the domain of the exponential map.

## ii. Key results

* `PseudoInnerProductSpace.IsFutureCausal.exists_pos_smul_of_not_isTimelike_add`
* `IsFutureNullComplete`
* `isFutureNullComplete_iff`
* `exists_null_expAt_of_horismos`

## iii. Table of contents

- A. Null generators of the horismos

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CausalDisplacement`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NormalGenerator`
-/

/-!
## A. Null generators of the horismos
-/

public section

open Bundle Set Filter MeasureTheory Manifold
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two future causal vectors whose sum is not timelike lie on the same null ray.
Scale them to the same pairing with a time axis. Their difference is then orthogonal
to that axis and has nonnegative square, so it vanishes. -/
lemma PseudoInnerProductSpace.IsFutureCausal.exists_pos_smul_of_not_isTimelike_add
    {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [PseudoInnerProductSpace ℝ W] {t v w : W} (hW : coindex W = 1) (ht : IsTimelike t)
    (hv : IsFutureCausal t v) (hw : IsFutureCausal t w) (h : ¬ IsTimelike (w + v)) :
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
  have he := real_pseudoInner_comm v w
  unfold IsTimelike at h
  simp only [pseudoInner_add_left, pseudoInner_add_right] at h
  have hle : pseudoInner ℝ w v ≤ 0 := by linarith [hv.1.1, hw.1.1]
  rw [pseudoInner_sub_left, pseudoInner_sub_right, real_pseudoInner_smul_left,
    pseudoInner_sub_right, pseudoInner_smul_right, pseudoInner_smul_right, ← he] at hneg
  exact hneg.not_ge (sub_nonneg.mpr (le_trans
    (mul_nonpos_of_nonneg_of_nonpos hr.le
      (sub_nonpos.mpr (hle.trans (mul_nonneg hr.le hv.1.1))))
    (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hr.le hle).trans hw.1.1))))

namespace PseudoRiemannian.TimeOrientation

section Corner
variable [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M} {p : M}
  {α β : ℝ → M} {a b : ℝ}

local notation "C" => TimeOrientation.coneStructure o

/-- At a corner of two causal curves whose outer endpoints are not chronologically
related, the two nonzero future one-sided velocities have the same direction.
Only the two derivatives at the join enter the comparison. -/
lemma exists_pos_smul_of_not_chronoLT
    (hplain : (C).IsCausallyPlain)
    (hα : (C).IsCausalCurveOn α (Icc 0 a)) (hβ : (C).IsCausalCurveOn β (Icc 0 b))
    {v w : TangentSpace I p} (hv : v ∈ (C).cone p) (hw : w ∈ (C).cone p)
    (he : velocityWithin I α (Icc 0 a) a = ⟨p, v⟩)
    (he' : velocityWithin I β (Icc 0 b) 0 = ⟨p, w⟩)
    (hn : ¬ (C).ChronoLT (α 0) (β b)) :
    ∃ r : ℝ, 0 < r ∧ w = r • v := by
  obtain ⟨τ, hτ⟩ := o.nonempty_timecone p
  have hv' := (o.mem_coneStructure_cone_iff hτ).mp hv
  have hw' := (o.mem_coneStructure_cone_iff hτ).mp hw
  refine hv'.exists_pos_smul_of_not_isTimelike_add (coindex_eq_one p)
    (o.isTimelike_of_mem_timecone hτ) hw' fun ht ↦ ?_
  have htim : w + v ∈ o.timecone p := by
    rw [o.timecone_eq_of_mem hτ]
    exact ⟨ht, by rw [pseudoInner_add_left]; exact add_pos hw'.2 hv'.2⟩
  have hd := mdifferentiableWithinAt_of_velocityWithin_eq he hv'.ne_zero
  have hd' := mdifferentiableWithinAt_of_velocityWithin_eq he' hw'.ne_zero
  have ha := lt_of_velocityWithin_Icc_eq he hv'.ne_zero
  have hb := lt_of_velocityWithin_Icc_eq he' hw'.ne_zero
  let s := Icc 0 (min a b)
  let f : ℝ → ℝ := fun r ↦ a - r
  have hm := lt_min ha hb
  have hu : UniqueDiffWithinAt ℝ s 0 := uniqueDiffOn_Icc hm 0 (left_mem_Icc.mpr hm.le)
  have hs : MapsTo f s (Icc 0 a) := fun r hr ↦
    ⟨sub_nonneg.mpr (hr.2.trans (min_le_left _ _)), sub_le_self _ hr.1⟩
  have hs' : s ⊆ Icc 0 b := Icc_subset_Icc_right (min_le_right _ _)
  have hf : HasDerivAt f (-1) 0 := (hasDerivAt_id' (0 : ℝ)).const_sub a
  have hf0 : f 0 = a := sub_zero _
  have hd0 : MDifferentiableWithinAt 𝓘(ℝ) I α (Icc 0 a) (f 0) := hf0.symm ▸ hd
  have hc := hd0.comp 0 hf.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hs
  have hvf : velocityWithin I (α ∘ f) s 0 = ⟨p, -v⟩ := by
    have H := velocityWithin_comp hd0 hf.differentiableAt.differentiableWithinAt hs hu
    rw [hf.hasDerivWithinAt.derivWithin hu, neg_one_smul] at H
    exact (TotalSpace.mk_inj.mpr H).trans
      (congrArg (fun z : TangentBundle I M ↦ (⟨z.proj, -z.2⟩ : TangentBundle I M))
        ((congrArg (velocityWithin I α (Icc 0 a)) hf0).trans he))
  have heβ := (velocityWithin_subset hs' hu hd').trans he'
  have heq : β 0 = (α ∘ f) 0 :=
    (congrArg TotalSpace.proj heβ).trans (congrArg TotalSpace.proj hvf).symm
  have hlt := (C).eventually_chronoLT_of_sub_velocityWithin_mem hc (hd'.mono hs') heq
  have hlt' : ∀ᶠ r in 𝓝[s ∩ Ioi 0] (0 : ℝ), (C).ChronoLT (α (f r)) (β r) := by
    apply hlt
    rw [hvf, heβ]
    have he0 : (α ∘ f) 0 = p := congrArg TotalSpace.proj hvf
    rw [he0]
    exact (congrArg (fun u ↦ u ∈ (C).timelike.cone p)
      (sub_neg_eq_add w v)).mpr (o.timecone_subset_timelike _ htim)
  have hn' : 𝓝[>] (0 : ℝ) ≤ 𝓝[s ∩ Ioi 0] (0 : ℝ) := by
    rw [nhdsWithin_inter]
    exact le_inf (nhdsWithin_mono _ Ioi_subset_Ici_self |>.trans_eq
      (nhdsWithin_Icc_eq_nhdsGE hm).symm) le_rfl
  obtain ⟨r, hr, hlt''⟩ := ((eventually_mem_nhdsWithin.and hlt').filter_mono hn').exists
  have hr' : r ∈ s := hr.1
  have hl := hα.causalLE_of_le (left_mem_Icc.mpr ha.le) (hs hr') (hs hr').1
  have hrb := hβ.causalLE_of_le (hs' hr') (right_mem_Icc.mpr hb.le) (hs' hr').2
  exact hn ((hl.trans_chronoLT hplain hlt'').trans_causalLE hplain hrb)

end Corner
end PseudoRiemannian.TimeOrientation

namespace CovariantDerivative
variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] [IsLorentzian I M]
  {p q : M} {U : Set (TangentSpace I p)} {V : Set M}
  {o : TimeOrientation I M} {γ : ℝ → M} {a b : ℝ}

local notation "C" => TimeOrientation.coneStructure o

/-- Two future causal geodesics with a common endpoint and no chronological
shortcut are parts of one maximal geodesic. The second segment continues the
first with a positive affine change of parameter. -/
lemma IsPseudoMetricCompatible.maximalGeodesic_add_of_not_chronoLT
    (hm : cov.IsPseudoMetricCompatible) (hplain : (C).IsCausallyPlain)
    {k : TangentSpace I p} {l : TangentSpace I q}
    (hk : k ∈ (C).cone p) (hl : l ∈ (C).cone q)
    (ha : 0 < a) (hb : 0 < b) (hda : a ∈ cov.geodesicDomain ⟨p, k⟩)
    (hdb : b ∈ cov.geodesicDomain ⟨q, l⟩) (he : cov.maximalGeodesic ⟨p, k⟩ a = q)
    (hn : ¬ (C).ChronoLT p (cov.maximalGeodesic ⟨q, l⟩ b)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc 0 b, a + r * t ∈ cov.geodesicDomain ⟨p, k⟩ ∧
      cov.maximalGeodesic ⟨p, k⟩ (a + r * t) = cov.maximalGeodesic ⟨q, l⟩ t := by
  subst q
  have : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  let v : TangentBundle I M := ⟨p, k⟩
  let u := maximalIntegralCurve cov.geodesicSpray v a
  obtain ⟨hα, hα0⟩ := cov.isGeodesicOn_maximalGeodesic_Icc ha hda
  obtain ⟨hβ, hβ0⟩ := cov.isGeodesicOn_maximalGeodesic_Icc hb hdb
  have h0 := left_mem_Icc.mpr ha.le
  have ha' := right_mem_Icc.mpr ha.le
  have hb' := left_mem_Icc.mpr hb.le
  have hαa : velocityWithin I (cov.maximalGeodesic v) (Icc 0 a) a = u :=
    ((eqOn_maximalIntegralCurve cov.contMDiff_geodesicSpray_one
      isPreconnected_Icc h0 hα0 hα).2 ha').symm
  let P := fun z : TangentBundle I M ↦ z.2 ∈ (C).cone z.proj
  have hf := (congrArg P hα0).mpr hk
  have hu : u.2 ∈ (C).cone u.proj := (congrArg P hαa).mp
    (hα.isParallelOn_velocityWithin.mem_cone hm ordConnected_Icc
      (hα.contMDiffOn_one (uniqueDiffOn_Icc ha)) h0 ha' hf)
  have hc := hα.isCausalCurveOn hm ordConnected_Icc h0 hf
  have hc' := hβ.isCausalCurveOn (o := o) hm ordConnected_Icc hb'
    ((congrArg P hβ0).mpr hl)
  obtain ⟨r, hr, he⟩ := TimeOrientation.exists_pos_smul_of_not_chronoLT hplain hc hc'
    hu hl hαa hβ0
    (by rw [cov.maximalGeodesic_zero]; exact hn)
  subst l
  refine ⟨r, hr, fun t ht ↦ ?_⟩
  have ht' : t ∈ cov.geodesicDomain ⟨u.proj, r • u.2⟩ :=
    (cov.ordConnected_geodesicDomain _).out (cov.zero_mem_geodesicDomain _) hdb ht
  have hrt := (cov.mem_geodesicDomain_smul (v := u)).mp ht'
  obtain ⟨hd, h⟩ := maximalIntegralCurve_add cov.contMDiff_geodesicSpray_one hda hrt
  exact ⟨hd, (congrArg TotalSpace.proj h.symm).trans
    (cov.maximalGeodesic_smul_apply (v := u) r t).symm⟩

/-- A nontrivial causal curve with no chronological shortcut has endpoints joined
by a future null geodesic. The curve need only be locally Lipschitz.
The parameter endpoints may represent the same event. -/
lemma IsPseudoLeviCivitaConnection.exists_expAt_of_isCausalCurveOn
    (hcov : cov.IsPseudoLeviCivitaConnection) (hplain : (C).IsCausallyPlain)
    (hγ : (C).IsCausalCurveOn γ (Icc a b)) (hab : a < b)
    (hint : ∀ t ∈ Icc a b, I.IsInteriorPoint (γ t))
    (hn : ¬ (C).ChronoLT (γ a) (γ b)) :
    ∃ k : TangentSpace I (γ a), k ∈ (C).cone (γ a) ∧ pseudoInner ℝ k k = 0 ∧
      k ∈ cov.expDomainAt (γ a) ∧ cov.expAt (γ a) k = γ b := by
  choose V _ hγV hV using fun t : Icc a b ↦
    cov.exists_isConvexOpen_subset (hint _ t.2) (univ_mem : univ ∈ 𝓝 (γ t))
  have hc : Continuous fun t : Icc a b ↦ γ t := continuousOn_iff_continuous_domRestrict.mp
    hγ.continuousOn
  obtain ⟨t, h0, hmono, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (c := fun i ↦ (fun u : Icc a b ↦ γ u) ⁻¹' V i) hab.le
    (fun i ↦ (hV i).isOpen.preimage hc) (fun u _ ↦ mem_iUnion.mpr ⟨u, hγV u⟩)
  have hend := right_mem_Icc.mpr hab.le
  have hstep (n : ℕ) (hn' : a < (t n).val) :
      ∃ k : TangentSpace I (γ a), k ∈ (C).cone (γ a) ∧ pseudoInner ℝ k k = 0 ∧
        k ∈ cov.expDomainAt (γ a) ∧ cov.expAt (γ a) k = γ (t n) := by
    induction n with
    | zero => exact (hn'.ne h0.symm).elim
    | succ n ih =>
      have hle : (t n).val ≤ (t (n + 1)).val := hmono (Nat.le_succ n)
      rcases hle.eq_or_lt with he | hlt
      · rw [← he] at hn' ⊢
        exact ih hn'
      obtain ⟨i, hi⟩ := hsub n
      have hseg := ordConnected_Icc.out (t n).2 (t (n + 1)).2
      have hmap : MapsTo γ (Icc (t n).val (t (n + 1)).val) (V i) := fun x hx ↦
        hi (a := ⟨x, hseg hx⟩) hx
      have hca := hγ.mono hseg ordConnected_Icc
      let l := (cov.displacement (V i) (γ (t n), γ (t (n + 1)))).2
      have hl : l ∈ (C).cone (γ (t n)) :=
        (hV i).displacement_mem_of_isCausalCurveOn hcov hca hlt hmap
      have hx := hmap (left_mem_Icc.mpr hlt.le)
      have hy := hmap (right_mem_Icc.mpr hlt.le)
      have hxy : (γ (t n), γ (t (n + 1))) ∈ V i ×ˢ V i := ⟨hx, hy⟩
      have hd : l ∈ cov.expDomainAt (γ (t n)) := (hV i).displacement_mem_expDomain hxy
      have he : cov.expAt (γ (t n)) l = γ (t (n + 1)) := (hV i).exp_displacement hxy
      have hnot : ¬ (C).ChronoLT (γ a) (γ (t (n + 1))) := fun h ↦ hn
        (h.trans_causalLE hplain (hγ.causalLE_of_le (t (n + 1)).2 hend (t (n + 1)).2.2))
      rcases (t n).2.1.eq_or_lt with heq | hlt'
      · have hnull : pseudoInner ℝ l l = 0 := by
          obtain ⟨v, hv, hl'⟩ := o.mem_coneStructure_cone.mp hl
          refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) hl'.1.1
          have ht : l ∈ o.timecone (γ (t n)) := by
            rw [o.timecone_eq_of_mem hv]
            exact ⟨hpos, hl'.2⟩
          apply hnot
          refine (congrArg (fun x ↦ (C).ChronoLT (γ x) (γ (t (n + 1)))) heq).mpr ?_
          exact ((hV i).isNormalDomain_normalDomain hx).chronoLT_of_logAt_mem_timecone
            hcov.isPseudoMetricCompatible ((hV i).mem_image_normalDomain hx hy) ht
        let R (x : M) := ∃ k : TangentSpace I x, k ∈ (C).cone x ∧ pseudoInner ℝ k k = 0 ∧
          k ∈ cov.expDomainAt x ∧ cov.expAt x k = γ (t (n + 1))
        exact (congrArg (R ∘ γ) heq).mpr ⟨l, hl, hnull, hd, he⟩
      obtain ⟨k, hk, hnull, hdk, hek⟩ := ih hlt'
      obtain ⟨r, hr, hjoin⟩ :=
        hcov.isPseudoMetricCompatible.maximalGeodesic_add_of_not_chronoLT
          hplain hk hl zero_lt_one zero_lt_one hdk hd hek (fun h ↦ hnot (he ▸ h))
      obtain ⟨hdom, heq⟩ := hjoin 1 (right_mem_Icc.mpr zero_le_one)
      obtain ⟨hdk', he'⟩ := cov.maximalGeodesic_eq_expAt hdom
      refine ⟨(1 + r * 1) • k, ((C).cone _).smul_mem (by positivity) hk, ?_,
        hdk', he'.symm.trans (heq.trans he)⟩
      rw [real_pseudoInner_smul_left, pseudoInner_smul_right, hnull, mul_zero, mul_zero]
  have htm : (t m).val = b := hm m le_rfl
  have h := hstep m (htm.symm ▸ hab)
  rwa [htm] at h

end CovariantDerivative

namespace PseudoRiemannian.TimeOrientation

section Completeness

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)

local notation "Dg" => pseudoLeviCivitaConnection I M

/-- Every future null geodesic has every nonnegative affine time in its maximal domain. -/
@[expose] def IsFutureNullComplete : Prop :=
  ∀ v : TangentBundle I M, v.2 ∈ o.coneStructure.cone v.proj → IsNull v.2 →
    Ici (0 : ℝ) ⊆ (Dg).geodesicDomain v

/-- Completeness can be tested at affine time one by scaling initial velocities. -/
lemma isFutureNullComplete_iff :
    o.IsFutureNullComplete ↔ ∀ v : TangentBundle I M,
      v.2 ∈ o.coneStructure.cone v.proj → IsNull v.2 → v ∈ (Dg).expDomain := by
  refine ⟨fun h v hv hn ↦ h v hv hn zero_le_one, ?_⟩
  intro h v hv hn t ht
  rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht
  · exact (Dg).zero_mem_geodesicDomain v
  have hd : (1 : ℝ) ∈ (Dg).geodesicDomain ⟨v.proj, t • v.2⟩ :=
    h _ ((o.coneStructure.cone _).smul_mem ht hv) ((isNull_smul_iff ht.ne').mpr hn)
  rwa [(Dg).mem_geodesicDomain_smul (v := v), mul_one] at hd

end Completeness

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] [BoundarylessManifold I M]
  {o : TimeOrientation I M} {p q : M}

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "C" => TimeOrientation.coneStructure o

/-- A pair of distinct events on the horismos is joined by a future null geodesic.
The parameter is normalized to one, inside the actual domain of the exponential. -/
lemma exists_null_expAt_of_horismos (h : (C).Horismos p q) (hne : p ≠ q) :
    ∃ k : TangentSpace I p, k ∈ (C).cone p ∧ pseudoInner ℝ k k = 0 ∧
      k ∈ (Dg).expDomainAt p ∧ (Dg).expAt p k = q := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := ((C).causalLE_iff.mp h.1).resolve_left hne
  exact (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I).exists_expAt_of_isCausalCurveOn
    o.isCausallyPlain_coneStructure hγ zero_lt_one
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) h.2

end PseudoRiemannian.TimeOrientation
