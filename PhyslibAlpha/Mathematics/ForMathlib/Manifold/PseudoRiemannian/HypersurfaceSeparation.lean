/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.AvezSeifert
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CausalPlain
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.CausalCompactness

/-!
# Time separation from a set

In a globally hyperbolic spacetime, positive separation from a set is attained
if a compact subset of the source contains all causally related starting points.

## i. Overview

A Cauchy hypersurface supplies both global hyperbolicity and a compact causal
shadow, even when the hypersurface itself is noncompact.

For a future Cauchy hypersurface the ambient spacetime need not be globally
hyperbolic. Past crossing excludes past inextendible limits of a maximizing
sequence in the closure of the causal future. This suffices for attainment.

## ii. Key results

* `IsFutureCauchyHypersurface`
* `exists_isGeodesicOn_timeSeparationFrom`
* `exists_isGeodesicOn_timeSeparationFrom_of_isFutureCauchyHypersurface`
* `exists_isGeodesicOn_timeSeparationFrom_of_isCauchyHypersurface`

## iii. Table of contents

- A. Time separation from a set

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry*, Definition 14.35, Theorem 14.44 and Exercise 14.9.
-/

/-!
## A. Time separation from a set
-/

public section

open Bundle Set Filter MeasureTheory Manifold
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Manifold.ConeStructure

variable [IsManifold I 1 M] {C : ConeStructure I M} {S : Set M}

/-- A closed achronal set whose causal future is contained in its future Cauchy
development (O'Neill, Definition 14.35 and Exercise 14.9). Only the part of the
past inextendible causal curve up to the specified event is tested. -/
@[expose] def IsFutureCauchyHypersurface (C : ConeStructure I M) (S : Set M) : Prop :=
  IsClosed S ∧ C.IsAchronal S ∧
    ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      ∀ u ∈ s, γ u ∈ C.causalFuture S → ∃ t ∈ s ∩ Iic u, γ t ∈ S

variable [TopologicalSpace.MetrizableSpace M]

/-- Full Cauchyness implies the future Cauchy property by past crossing and push-up. -/
lemma IsCauchyHypersurface.isFutureCauchyHypersurface (hS : C.IsCauchyHypersurface S)
    (hT : ∀ x : M, (C.chronoPast {x}).Nonempty ∧ (C.chronoFuture {x}).Nonempty)
    (hp : C.IsCausallyPlain) : C.IsFutureCauchyHypersurface S := by
  have he := C.exists_isTimelikeCurveOn_univ hT
  have ha := hS.isAchronal he
  refine ⟨hS.isClosed he, ha, fun γ s hγ hi u hu hq ↦ ?_⟩
  have h := hγ.mono (inter_subset_left (t := Iic u)) (hγ.ordConnected.inter ordConnected_Iic)
  have hu' : u ∈ s ∩ Iic u := ⟨hu, le_rfl⟩
  have : Nonempty ↥(s ∩ Iic u) := ⟨⟨u, hu'⟩⟩
  obtain ⟨v, hv⟩ := (hS.eventually_mem_chronoPast (fun x ↦ (hT x).2) hp h
    ((isPastInextendibleIn_inter_Iic hu).mpr hi)).exists
  by_contra! hno
  have hcover : γ '' (s ∩ Iic u) ⊆ C.chronoPast S ∪ C.chronoFuture S := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hS.compl_eq he).subset (hno t ht)
  have hf : γ u ∈ C.chronoFuture S := by
    refine (hcover (mem_image_of_mem γ hu')).resolve_left ?_
    rintro ⟨y, hy, hxy⟩
    obtain ⟨x, hx, hxu⟩ := hq
    exact ha x hx y hy (hxu.trans_chronoLT hp hxy)
  obtain ⟨_, -, h₁, h₂⟩ := (h.ordConnected.isPreconnected.image γ h.continuousOn) _ _
    (C.isOpen_chronoPast S) (C.isOpen_chronoFuture S) hcover ⟨γ v, mem_image_of_mem γ v.2, hv⟩
    ⟨γ u, mem_image_of_mem γ hu', hf⟩
  exact disjoint_left.1 ha.disjoint_chronoPast_chronoFuture h₁ h₂

/-- No past inextendible causal curve stays in the closure of the causal future
of a future Cauchy hypersurface. Apply crossing to the complement of the open future. -/
lemma IsFutureCauchyHypersurface.not_mapsTo_closure_causalFuture
    (hS : C.IsFutureCauchyHypersurface S)
    (hf : ∀ x : M, (C.chronoFuture {x}).Nonempty) (hp : C.IsCausallyPlain)
    {γ : ℝ → M} {s : Set ℝ} (hγ : C.IsCausalCurveOn γ s) (hi : IsPastInextendibleOn γ s) :
    ¬ MapsTo γ s (closure (C.causalFuture S)) := by
  have hmeet : ∀ δ : ℝ → M, ∀ a : Set ℝ, C.IsTimelikeCurveOn δ a → IsPastInextendibleOn δ a →
      IsFutureInextendibleOn δ a → ∃ t ∈ a, δ t ∈ (C.chronoFuture S)ᶜ := by
    intro δ a hd hdi _
    obtain ⟨u, hu⟩ := IsPastInextendibleIn.nonempty hdi ⟨δ 0, trivial⟩
    by_cases h : δ u ∈ C.chronoFuture S
    · obtain ⟨t, ht, hs⟩ := hS.2.2 δ a hd.isCausalCurveOn hdi u hu
        (C.chronoFuture_subset_causalFuture S h)
      exact ⟨t, ht.1, fun ⟨x, hx, hxt⟩ ↦ hS.2.1 x hx _ hs hxt⟩
    exact ⟨u, hu, h⟩
  obtain ⟨u, hu⟩ := IsPastInextendibleIn.nonempty hi ⟨γ 0, trivial⟩
  have : Nonempty s := ⟨⟨u, hu⟩⟩
  obtain ⟨t, x, hx, htx⟩ := (eventually_mem_chronoPast_of_forall_exists hmeet hp hγ hi
    ⟨u, hu, C.exists_isTimelikeCurveOn_Ici hf (γ u)⟩).exists
  intro hstay
  obtain ⟨y, hy, z, hz, hzy⟩ := mem_closure_iff_nhds.mp (hstay t.2) _
    ((C.isOpen_chronoPast {x}).mem_nhds (C.mem_chronoPast_singleton.mpr htx))
  exact hx ⟨z, hz, hzy.trans_chronoLT hp (C.mem_chronoPast_singleton.mp hy)⟩

end Manifold.ConeStructure

namespace Manifold.ConeStructure

variable [IsManifold I 1 M] [FiniteDimensional ℝ E] [TopologicalSpace.MetrizableSpace M]
  {C : ConeStructure I M} {S : Set M} {p q : M}

/-- A sequence of causal paths in a closed set with distinct limiting endpoints
has a convergent subsequence up to reparametrization if that set contains no
past inextendible causal ray. Only the terminal half of the limit alternative is needed. -/
lemma exists_tendsto_isCausalPath_of_no_past_ray (hc : C.IsClosedConeBundle)
    (hs : IsClosed S) (h : ∀ γ : ℝ → M, C.IsCausalCurveOn γ (Iic 0) →
      IsPastInextendibleOn γ (Iic 0) → ¬ MapsTo γ (Iic 0) S)
    {c : ℕ → C(unitInterval, M)} (hcc : ∀ n, C.IsCausalPath (c n))
    (hcs : ∀ n, range (c n) ⊆ S)
    (hp : Tendsto (fun n ↦ c n 0) atTop (𝓝 p)) (hq : Tendsto (fun n ↦ c n 1) atTop (𝓝 q))
    (hpq : p ≠ q) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → C(unitInterval, unitInterval)) (Γ : C(unitInterval, M)),
      StrictMono φ ∧ (∀ n, StrictMono (σ n) ∧ σ n 0 = 0 ∧ σ n 1 = 1) ∧
      C.IsCausalPath Γ ∧ Γ 0 = p ∧ Γ 1 = q ∧
      Tendsto (fun n ↦ (c (φ n)).comp (σ n)) atTop (𝓝 Γ) := by
  let _ := TopologicalSpace.metrizableSpaceMetric M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨A, hA, hcl, hσ⟩ := hp.isCompact_insert_range.exists_isClopen_isSigmaCompact
  let U : TopologicalSpace.Opens M := ⟨A, hcl.isOpen⟩
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.1 hσ
  have hmem (n : ℕ) (t : unitInterval) : c n t ∈ A :=
    (isPreconnected_range (c n).continuous).subset_isClopen hcl
      ⟨_, mem_range_self 0, hA (mem_insert_of_mem _ (mem_range_self n))⟩ (mem_range_self t)
  let d (n : ℕ) : C(unitInterval, U) :=
    ⟨fun t ↦ ⟨c n t, hmem n t⟩, (c n).continuous.subtype_mk _⟩
  let x : U := ⟨p, hA (mem_insert _ _)⟩
  let y : U := ⟨q, hcl.isClosed.mem_of_tendsto hq (Eventually.of_forall fun n ↦ hmem n 1)⟩
  have hd (n : ℕ) : (C.restrict U).IsCausalPath (d n) :=
    IsCausalCurveOn.of_subtypeVal (hcc n)
  let j : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  rcases (C.restrict U).exists_tendsto_isCausalPath_or (hc.restrict U) hd
      (p := x) (q := y) (tendsto_subtype_rng.2 hp) (tendsto_subtype_rng.2 hq)
      (fun he ↦ hpq (congrArg j he)) with
    ⟨φ, σ, Γ, hφ, hσ', hΓ, hΓ0, hΓ1, hlim⟩ |
    ⟨φ, -, σ, -, Γ, -, -, -, -, -, hΓ, hi, -, -, hlim, -⟩
  · exact ⟨φ, σ, j.comp Γ, hφ, hσ', IsCausalCurveOn.subtypeVal hΓ, congrArg j hΓ0,
      congrArg j hΓ1, (j.continuous_postcomp.tendsto Γ).comp hlim⟩
  · have hb : IsPastInextendibleOn (j ∘ IicExtend Γ) (Iic 0) := by
      intro z _ hz
      have hz' : z ∈ A := hcl.isClosed.mem_of_tendsto hz
        (Eventually.of_forall fun t ↦ (IicExtend Γ t).2)
      exact hi ⟨z, hz'⟩ trivial (tendsto_subtype_rng.2 hz)
    exfalso
    apply h (j ∘ IicExtend Γ) hΓ.subtypeVal hb
    intro t ht
    rw [Function.comp_apply, IicExtend_of_mem _ ht]
    exact hs.mem_of_tendsto ((j.continuous.tendsto _).comp
      ((continuous_eval_const (⟨t, ht⟩ : Iic (0 : ℝ))).tendsto Γ |>.comp hlim))
      (Eventually.of_forall fun n ↦ hcs _ (mem_range_self _))

end Manifold.ConeStructure

namespace PseudoRiemannian.TimeOrientation

section Separation

variable [IsManifold I 1 M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsLorentzian I M] (o : TimeOrientation I M) {S K : Set M} {p q : M}

local notation "C" => TimeOrientation.coneStructure o

/-- Lorentzian time separation from an arbitrary source, zero off its future. -/
@[expose] noncomputable def timeSeparationFrom (S : Set M) (q : M) : ℝ≥0∞ :=
  ⨆ p ∈ S, o.timeSeparation p q

/-- A point of the source gives a lower bound for separation from the source. -/
lemma timeSeparation_le_timeSeparationFrom (hp : p ∈ S) :
    o.timeSeparation p q ≤ o.timeSeparationFrom S q :=
  le_iSup₂_of_le p hp le_rfl

/-- Positivity of separation from a set is equivalent to chronological reachability. -/
lemma timeSeparationFrom_pos_iff
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    (hp : (C).IsCausallyPlain) :
    0 < o.timeSeparationFrom S q ↔ q ∈ (C).chronoFuture S := by
  simp only [timeSeparationFrom, lt_iSup_iff, o.timeSeparation_pos_iff hp, (C).mem_chronoFuture,
    exists_prop]

variable [T2Space M] in
/-- Attainment of positive separation in a globally hyperbolic spacetime on a
compact subset containing all causally related starting points.
No differentiability or achronality of the source is required. -/
lemma exists_timeSeparation_eq_timeSeparationFrom
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    (hG : (C).IsGloballyHyperbolic) (hk : IsCompact K) (hks : K ⊆ S)
    (hsk : ∀ p ∈ S, (C).CausalPrec p q → p ∈ K) (hpos : 0 < o.timeSeparationFrom S q) :
    ∃ p ∈ K, o.timeSeparation p q = o.timeSeparationFrom S q := by
  have hc : UpperSemicontinuousOn (fun x ↦ o.timeSeparation x q) K := by
    intro x _ a ha
    exact ((continuous_id.prodMk (continuous_const (y := q))).continuousWithinAt).eventually
      (o.upperSemicontinuous_timeSeparation hG (x, q) a ha)
  have he {p} (hp : p ∈ S) (h : 0 < o.timeSeparation p q) : p ∈ K :=
    hsk p hp (Classical.byContradiction fun hn ↦ h.ne' (o.timeSeparation_eq_zero hn))
  have hne : K.Nonempty := by
    obtain ⟨p, hp⟩ := lt_iSup_iff.mp hpos
    obtain ⟨hs, h⟩ := lt_iSup_iff.mp hp
    exact ⟨p, he hs h⟩
  obtain ⟨p, hp, hm⟩ := hc.exists_isMaxOn hne hk
  refine ⟨p, hp, le_antisymm (o.timeSeparation_le_timeSeparationFrom (hks hp))
    (iSup₂_le fun x hx ↦ ?_)⟩
  rcases eq_or_ne (o.timeSeparation x q) 0 with hz | hz
  · rw [hz]; exact zero_le
  exact hm (he hx (pos_of_ne_zero hz))

/-- Positive separation from a future Cauchy hypersurface is attained by a
causal path. The limit argument only uses compactness towards the past from
the target, up to the source. -/
lemma exists_isCausalPath_timeSeparationFrom_of_isFutureCauchyHypersurface
    [TopologicalSpace.MetrizableSpace M]
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    [BoundarylessManifold I M] (hp : (C).IsCausallyPlain)
    (hS : (C).IsFutureCauchyHypersurface S) (hpos : 0 < o.timeSeparationFrom S q) :
    ∃ c : C(unitInterval, M), (C).IsCausalPath c ∧ c 0 ∈ S ∧ c 1 = q ∧
      ENNReal.ofReal (lorentzianLength I (IccExtend zero_le_one c) 0 1) =
        o.timeSeparationFrom S q := by
  have := finiteDimensional_of_isLorentzian (I := I) q
  have hc := o.isContinuous_coneStructure.toIsProper
  let _ := TopologicalSpace.metrizableSpaceMetric M
  have hno {γ : ℝ → M} {s : Set ℝ} (hγ : (C).IsCausalCurveOn γ s) :=
    hS.not_mapsTo_closure_causalFuture
      (fun x ↦ closure_nonempty_iff.mp ⟨x, hc.mem_closure_chronoFuture x⟩) hp hγ
  obtain ⟨L, hL, hbound⟩ := hc.isClosedConeBundle.reverse.exists_isCompact_of_no_future_ray
    (isCompact_singleton (x := q)) (isClosed_closure (s := (C).causalFuture S)) (by
      intro γ _ hγ hi hstay
      have h := hγ.comp_neg
      rw [Manifold.ConeStructure.reverse_reverse] at h
      exact hno h (isPastInextendibleIn_comp_neg_iff.mpr hi) (fun _ ht ↦ hstay ht))
  have hstart {x : M} (hx : x ∈ S) (h : (C).CausalPrec x q) : x ∈ L := by
    obtain ⟨c, hca, h₀, h₁⟩ := ((C).reverse.causalPrec_iff_exists_isCausalPath).mp
      ((C).reverse_causalPrec_iff.mpr h)
    refine hbound c hca h₀ ?_ ⟨1, h₁⟩
    rintro _ ⟨t, rfl⟩
    have hh := ((C).reverse.isCausalPath_iff.mp hca).causalLE_of_le t.2
      (right_mem_Icc.mpr zero_le_one) t.2.2
    have he : IccExtend zero_le_one c 1 = c 1 := IccExtend_val _ _ 1
    rw [IccExtend_val, he, h₁, (C).reverse_causalLE_iff] at hh
    exact subset_closure ⟨x, hx, hh⟩
  let A := {l | ∃ c : C(unitInterval, M), (C).IsCausalPath c ∧ c 0 ∈ S ∧ c 1 = q ∧
    ENNReal.ofReal (lorentzianLength I (IccExtend zero_le_one c) 0 1) = l}
  have hsup : sSup A = o.timeSeparationFrom S q := by
    refine le_antisymm (sSup_le ?_) (iSup₂_le fun x hx ↦ sSup_le ?_)
    · rintro _ ⟨c, hca, h₀, h₁, rfl⟩
      exact le_iSup₂_of_le _ h₀ (le_sSup ⟨_, hca, IccExtend_val _ c 0,
        (IccExtend_val _ c 1).trans h₁, rfl⟩)
    · rintro _ ⟨γ, hg, ha, hb, rfl⟩
      let c : C(unitInterval, M) :=
        ⟨(Icc 0 1).domRestrict γ, continuousOn_iff_continuous_domRestrict.mp hg.continuousOn⟩
      have he : EqOn γ (IccExtend zero_le_one c) (Icc 0 1) :=
        fun _ ht ↦ (IccExtend_of_mem _ c ht).symm
      have hx' : γ 0 ∈ S := ha.symm ▸ hx
      exact le_sSup ⟨c, hg.congr he, hx', hb,
        congrArg ENNReal.ofReal (lorentzianLength_congr zero_le_one he).symm⟩
  have hne : A.Nonempty := by
    by_contra! h
    rw [h, sSup_empty] at hsup
    exact hpos.ne hsup
  obtain ⟨u, -, hu, hm⟩ := exists_seq_tendsto_sSup hne (OrderTop.bddAbove A)
  choose c hca h₀ h₁ he using hm
  obtain ⟨p, -, ψ, hψ, hlim⟩ := hL.tendsto_subseq
    (fun n ↦ hstart (h₀ n) (by rw [← h₁ n]; exact (hca n).causalPrec))
  have hps : p ∈ S := hS.1.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ h₀ (ψ n))
  have hne' : p ≠ q := by
    obtain ⟨x, hx, h⟩ := (o.timeSeparationFrom_pos_iff hp).mp hpos
    exact fun e ↦ hS.2.1 x hx q (e ▸ hps) h
  have hmem (n : ℕ) : range (c (ψ n)) ⊆ closure ((C).causalFuture S) := by
    rintro _ ⟨t, rfl⟩
    have h := (hca (ψ n)).causalLE_of_le (left_mem_Icc.mpr zero_le_one) t.2 t.2.1
    have e : IccExtend zero_le_one (c (ψ n)) 0 = c (ψ n) 0 := IccExtend_val _ _ 0
    rw [e, IccExtend_val] at h
    exact subset_closure ⟨_, h₀ _, h⟩
  obtain ⟨φ, σ, Γ, hφ, hσ, hΓ, ha, hb, ht⟩ :=
    Manifold.ConeStructure.exists_tendsto_isCausalPath_of_no_past_ray hc.isClosedConeBundle
      isClosed_closure (fun _ ↦ hno) (fun n ↦ hca (ψ n)) hmem hlim
      (tendsto_const_nhds.congr fun n ↦ (h₁ (ψ n)).symm) hne'
  have hΓs : Γ 0 ∈ S := ha.symm ▸ hps
  refine ⟨Γ, hΓ, hΓs, hb, le_antisymm ?_ ?_⟩
  · rw [← hsup]
    exact le_sSup ⟨Γ, hΓ, hΓs, hb, rfl⟩
  let d := lorentzianLength I (IccExtend zero_le_one Γ) 0 1
  refine ge_of_tendsto (ENNReal.continuous_ofReal.continuousWithinAt
    (s := Ioi d) (x := d)) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb'
  rw [← hsup]
  refine le_of_tendsto (hu.comp (hψ.comp hφ).tendsto_atTop) ?_
  have hlt := o.eventually_lorentzianLength_lt_of_tendsto (fun i ↦ hca (ψ (φ i)))
    (fun i ↦ ⟨(hσ i).1.monotone, (hσ i).2⟩) hΓ ht (r := b) hb'
  exact hlt.mono fun i hi ↦ (he _).symm.le.trans (ENNReal.ofReal_le_ofReal hi.le)

end Separation

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsLorentzian I M] (o : TimeOrientation I M) {S K : Set M} {q : M}
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [BoundarylessManifold I M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

local notation "C" => TimeOrientation.coneStructure o

/-- In a globally hyperbolic spacetime positive separation from a source with
compact causal shadow is realized by a timelike geodesic in its chronological future. -/
lemma exists_isGeodesicOn_timeSeparationFrom
    (hcov : cov.IsPseudoLeviCivitaConnection) (hG : (C).IsGloballyHyperbolic)
    (hk : IsCompact K) (hks : K ⊆ S) (hsk : ∀ p ∈ S, (C).CausalPrec p q → p ∈ K)
    (hpos : 0 < o.timeSeparationFrom S q) :
    ∃ γ : ℝ → M, cov.IsGeodesicOn γ (Icc 0 1) ∧ γ 0 ∈ S ∧ γ 1 = q ∧
      (velocityWithin I γ (Icc 0 1) 0).2 ∈ o.timecone (γ 0) ∧
      ENNReal.ofReal (lorentzianLength I γ 0 1) = o.timeSeparationFrom S q := by
  have : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 1) zero_le
  have : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  obtain ⟨p, hp, he⟩ := o.exists_timeSeparation_eq_timeSeparationFrom hG hk hks hsk hpos
  have hpq : (C).CausalPrec p q := by
    by_contra hn
    exact hpos.ne (he.symm.trans (o.timeSeparation_eq_zero hn)).symm
  obtain ⟨γ, hg, hc, h₀, h₁, hl⟩ := hcov.exists_isGeodesicOn_timeSeparation hG hpq
  refine ⟨γ, hg, h₀.symm ▸ hks hp, h₁, ?_, hl.trans he⟩
  exact hg.velocityWithin_mem_timecone_of_lorentzianLength_pos hcov.isPseudoMetricCompatible
    hc (ENNReal.ofReal_pos.mp (hpos.trans_eq (hl.trans he).symm)) (left_mem_Icc.mpr zero_le_one)

/-- Avez–Seifert from a future Cauchy hypersurface. Only the future domain of
dependence of the source is used. -/
lemma exists_isGeodesicOn_timeSeparationFrom_of_isFutureCauchyHypersurface
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hS : (C).IsFutureCauchyHypersurface S) (hpos : 0 < o.timeSeparationFrom S q) :
    ∃ γ : ℝ → M, cov.IsGeodesicOn γ (Icc 0 1) ∧ γ 0 ∈ S ∧ γ 1 = q ∧
      (velocityWithin I γ (Icc 0 1) 0).2 ∈ o.timecone (γ 0) ∧
      ENNReal.ofReal (lorentzianLength I γ 0 1) = o.timeSeparationFrom S q := by
  have : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 1) zero_le
  have : ParacompactSpace M := cov.paracompactSpace
  have := Manifold.metrizableSpace_of_paracompactSpace I M
  obtain ⟨c, hc, ha, hb, he⟩ :=
    o.exists_isCausalPath_timeSeparationFrom_of_isFutureCauchyHypersurface
      o.isCausallyPlain_coneStructure hS hpos
  let γ := IccExtend zero_le_one c
  have h₀ : γ 0 ∈ S := by
    have heq : γ 0 = c 0 := IccExtend_val _ _ 0
    rwa [heq]
  have h₁ : γ 1 = q := (IccExtend_val _ c 1).trans hb
  have hm : ENNReal.ofReal (lorentzianLength I γ 0 1) = o.timeSeparation (γ 0) (γ 1) := by
    refine le_antisymm (o.lorentzianLength_le_timeSeparation zero_le_one hc) ?_
    rw [h₁, he]
    exact o.timeSeparation_le_timeSeparationFrom h₀
  obtain ⟨δ, σ, hg, hd, hδ, hl⟩ := hcov.exists_isGeodesicOn_reparam zero_lt_one hc
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hm
  have ha' := hδ ⊥
  rw [σ.map_bot] at ha'
  have ha₀ : γ 0 = δ 0 := ha'
  have hb' := hδ ⊤
  rw [σ.map_top] at hb'
  have hlen := hl.trans (hm.symm.trans he)
  refine ⟨δ, hg, ha₀ ▸ h₀, hb'.symm.trans h₁, ?_, hlen⟩
  have : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  exact hg.velocityWithin_mem_timecone_of_lorentzianLength_pos hcov.isPseudoMetricCompatible
    hd (ENNReal.ofReal_pos.mp (hpos.trans_eq hlen.symm)) (left_mem_Icc.mpr zero_le_one)

/-- Avez–Seifert from an arbitrary Cauchy surface. Its Cauchy property gives
both global hyperbolicity and compactness of the relevant part of the source. -/
lemma exists_isGeodesicOn_timeSeparationFrom_of_isCauchyHypersurface
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hS : (C).IsCauchyHypersurface S) (hpos : 0 < o.timeSeparationFrom S q) :
    ∃ γ : ℝ → M, cov.IsGeodesicOn γ (Icc 0 1) ∧ γ 0 ∈ S ∧ γ 1 = q ∧
      (velocityWithin I γ (Icc 0 1) 0).2 ∈ o.timecone (γ 0) ∧
      ENNReal.ofReal (lorentzianLength I γ 0 1) = o.timeSeparationFrom S q := by
  have : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 1) zero_le
  have : ParacompactSpace M := cov.paracompactSpace
  have hc := o.isContinuous_coneStructure.toIsProper
  have hp := o.isCausallyPlain_coneStructure
  have hk := hS.isCompact_inter_causalFuture_union_causalPast hc.isClosedConeBundle
    (fun x ↦ ⟨closure_nonempty_iff.mp ⟨x, hc.mem_closure_chronoPast x⟩,
      closure_nonempty_iff.mp ⟨x, hc.mem_closure_chronoFuture x⟩⟩)
    hp (isCompact_singleton (x := q))
  exact o.exists_isGeodesicOn_timeSeparationFrom hcov (hS.isGloballyHyperbolic hc hp)
    hk inter_subset_left (fun x hx h ↦ ⟨hx, Or.inr ⟨q, rfl, (C).causalLE_iff.mpr (Or.inr h)⟩⟩)
    hpos

end PseudoRiemannian.TimeOrientation
