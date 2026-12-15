/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.CausalCut
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Cauchy
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Ladder
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Order.CompactSlice

/-!
# Maximal causal chains of round Robertson–Walker spacetimes

Let `g` be the warped product `J ×_f Sⁿ` of a time axis `(J, -dt²)`, `J` open and convex, and the
round sphere `Sⁿ`, `n ≥ 1`.

## i. Overview

In the spacetime `-g`, time-oriented by `∂_t`, an event `q` is in the
causal future of `p` iff their angular distance is at most the conformal time `η q - η p`
(`η' = 1 / f`). A maximal chain of the causal relation, a set of events totally ordered by it and
maximal for inclusion, meets every slice `{t} × Sⁿ` exactly once; the maximal chains are exactly the
graphs over `J` of continuous curves of `Sⁿ` whose angular speed in conformal time is at most one.
Existence uses only compactness of the sphere and interpolation between two events, with no
regularity of the chain.

The results on causal curves and Cauchy hypersurfaces use only the forward angular bound.
They hold also for the zero-dimensional sphere and every subcone of the future causal cones.
For `lt_of_causalLE_of_ne`, the curve estimates and `isCauchyHypersurface_slice`, replace
the former arguments `hr hC` by `fun p v hv ↦ (hC p v).1 hv`. The two-sided relation and
the maximal chain results still take both arguments.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`. The
causal relation is that of `-g` (`PseudoRiemannian.negMetric`), `g` being O'Neill's
Robertson–Walker metric.

**Implementation notes**

Maximal chains of the causal relation (`IsMaxChain`) stand in for inextendible causal curves; they
include nonsmooth causal histories. O'Neill's Cauchy hypersurfaces are defined by inextendible
timelike curves instead.

## ii. Key results

* `PseudoRiemannian.RobertsonWalker.causalLE_iff_angle_le`: `q` is in the causal future of `p`
  iff the angle between their points of `Sⁿ` is at most `η q - η p`.
* `PseudoRiemannian.RobertsonWalker.angle_le_of_causalLE` gives the forward bound for subcones.
* `PseudoRiemannian.RobertsonWalker.lt_of_causalLE_of_ne`: distinct causally related events are
  strictly ordered in time.
* `PseudoRiemannian.RobertsonWalker.existsUnique_mem_slice_of_isMaxChain`: a maximal causal chain
  meets every slice exactly once.
* `PseudoRiemannian.RobertsonWalker.isMaxChain_iff_exists_causal_graph`: the maximal causal chains
  are the graphs of continuous curves with angular speed at most one in conformal time.
* `PseudoRiemannian.RobertsonWalker.forall_maxChain_meets_slice_iff`: every maximal causal chain
  through an event meets a subset of an earlier slice iff the causal past of the event in that
  slice lies in it.
* `PseudoRiemannian.RobertsonWalker.forall_existsUnique_slice`,
  `PseudoRiemannian.RobertsonWalker.isCauchyHypersurface_slice`: every inextendible causal curve
  meets every slice at exactly one parameter; the slices are Cauchy hypersurfaces (O'Neill,
  Definition 14.28, and the example after Corollary 14.39).

## iii. Table of contents

- A. Maximal causal chains of round Robertson–Walker spacetimes

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Definition 12.7 (Robertson–Walker spacetimes) and Definition 14.28 (Cauchy
  hypersurfaces).
-/

/-!
## A. Maximal causal chains of round Robertson–Walker spacetimes
-/

public section

open Set Real TopologicalSpace InnerProductGeometry
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian.RobertsonWalker

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (Module.finrank ℝ V = n+1)] {J : Opens ℝ}
local notation "S" => Metric.sphere (0 : V) 1
local notation "Iₜ" => 𝓘(ℝ, ℝ)
local notation "Iₛ" => 𝓡 n
local notation "Iₘ" => (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 n))
variable {f : J → ℝ} [∀ p : J × Metric.sphere (0 : V) 1,
    PseudoInnerProductSpace ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) p)]
  (hW : letI := (base J).toPseudoInnerProductSpace
    IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 n) (Metric.sphere (0 : V) 1) f)
  {η : ℝ → ℝ} (hη : ∀ b : J, HasDerivAt η (f b)⁻¹ b)
  (hηC : ContMDiff Iₜ 𝓘(ℝ) 1 (η ∘ (Subtype.val : J → ℝ)))

  (hJ : Convex ℝ (J : Set ℝ)) (hr : 1 < Module.rank ℝ V)
  {C : Manifold.ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 n)) (J × Metric.sphere (0 : V) 1)}
  (hC : ∀ (p : J × Metric.sphere (0 : V) 1) (w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) p),
    w ∈ C.cone p ↔ (letI := negMetric (𝓘(ℝ, ℝ).prod (𝓡 n)) (J × Metric.sphere (0 : V) 1);
      PseudoInnerProductSpace.IsFutureCausal (liftB 𝓘(ℝ, ℝ) (𝓡 n) (unitTime J) p) w))

  (hsub : ∀ (p : J × Metric.sphere (0 : V) 1) (w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) p),
    w ∈ C.cone p → (letI := negMetric (𝓘(ℝ, ℝ).prod (𝓡 n)) (J × Metric.sphere (0 : V) 1);
      PseudoInnerProductSpace.IsFutureCausal (liftB 𝓘(ℝ, ℝ) (𝓡 n) (unitTime J) p) w))

include hW hη hηC hJ
include hr hC in
/-- An event `q` is in the causal future of `p` iff their angular distance is at most the
conformal time `η q - η p`. -/
lemma causalLE_iff_angle_le (p q : J × S) :
    C.CausalLE p q ↔ angle (p.2 : V) q.2 ≤ η q.1 - η p.1 := by
  simpa only [angle, norm_eq_of_mem_sphere, one_mul, div_one, real_inner_comm (p.2 : V)] using
    causalLE_iff_arccos_inner_le hW hη hηC hJ hr hC (u := p.1) (v := q.1) (x := p.2) (y := q.2)

omit hJ in
include hsub in
/-- The angular bound for any subcone of the future causal cones, in every dimension. -/
lemma angle_le_of_causalLE {p q : J × S} (hc : C.CausalLE p q) :
    angle (p.2 : V) q.2 ≤ η q.1 - η p.1 := by
  simpa only [angle, norm_eq_of_mem_sphere, one_mul, div_one, real_inner_comm (p.2 : V)] using
    arccos_inner_le_of_causalLE hW hη hηC hsub (u := p.1) (v := q.1) (x := p.2) (y := q.2) hc

include hsub in
/-- Distinct causally related events are strictly ordered in cosmic time. -/
lemma lt_of_causalLE_of_ne {p q : J × S} (hc : C.CausalLE p q)
    (hne : p ≠ q) :
    p.1 < q.1 := by
  have hm := strictMonoOn_conformalParameter
    (by let _ := (base J).toPseudoInnerProductSpace; exact hW.pos) hη hJ
  have ha := angle_le_of_causalLE hW hη hηC hsub hc
  have ht : (p.1 : ℝ) ≤ q.1 := (hm.le_iff_le p.1.2 q.1.2).mp
      (sub_nonneg.mp ((angle_nonneg ..).trans ha))
  have hpq : p.1 ≤ q.1 := ht
  apply lt_of_le_of_ne hpq
  intro h
  apply hne
  rw [h, sub_self] at ha
  exact Prod.ext h (Subtype.ext (eq_of_angle_eq_zero_of_norm_eq
    (ha.antisymm (angle_nonneg ..)) (by simp)))

section Chains

include hr hC

/-- A maximal chain of the causal relation meets every slice `{t} × Sⁿ` exactly once. -/
lemma existsUnique_mem_slice_of_isMaxChain {c : Set (J × S)}
    (hc : IsMaxChain C.CausalLE c) (t : J) :
    ∃! x : S, (t,x) ∈ c := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by
      rw [Fact.out (p := Module.finrank ℝ V = n+1)]; omega)
  have := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hr)
  have : Nonempty S := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  have hm := strictMonoOn_conformalParameter
    (by let _ := (base J).toPseudoInnerProductSpace; exact hW.pos) hη hJ
  have hcont (p : S) : Continuous (fun x : S ↦ angle (p : V) x) := by
    simp only [angle, norm_eq_of_mem_sphere, one_mul, div_one]
    fun_prop
  obtain ⟨x,hx⟩ := hc.exists_mem_compact_slice (r := C.CausalLE)
    (fun p ↦ C.causalLE_refl p) (fun {_ _ _} h k ↦ h.trans k) (fun p : J × S ↦ p.1)
    (fun {_ _} h ↦ lt_of_causalLE_of_ne hW hη hηC hJ (fun p v hv ↦ (hC p v).1 hv) h) t
    (fun x : S ↦ (t,x)) (fun p ↦ by
      simp_rw [causalLE_iff_angle_le hW hη hηC hJ hr hC]
      exact (isClosed_le (hcont p.2) continuous_const).union (isClosed_le
        (by simpa only [angle_comm (p.2 : V)] using hcont p.2) continuous_const))
    (fun p hp ↦ ⟨p.2, (causalLE_iff_angle_le hW hη hηC hJ hr hC _ _).mpr (by
        simpa [angle_self (ne_zero_of_mem_sphere one_ne_zero p.2)] using sub_nonneg.mpr
            (hm.monotoneOn p.1.2 t.2 hp))⟩)
    (fun q hq ↦ ⟨q.2, (causalLE_iff_angle_le hW hη hηC hJ hr hC _ _).mpr (by
        simpa [angle_self (ne_zero_of_mem_sphere one_ne_zero q.2)] using sub_nonneg.mpr
            (hm.monotoneOn t.2 q.1.2 hq))⟩)
    (fun {p q} hpq hp hq ↦ by
      obtain ⟨z,hpz,hqz⟩ := (exists_angle_le_and_angle_le_iff hr p.2 q.2 (η t-η p.1)
          (η q.1-η t)).mpr
        ⟨sub_nonneg.mpr (hm.monotoneOn p.1.2 t.2 hp), sub_nonneg.mpr (hm.monotoneOn t.2 q.1.2 hq),
        by linarith [(causalLE_iff_angle_le hW hη hηC hJ hr hC _ _).mp hpq]⟩
      exact ⟨z,(causalLE_iff_angle_le hW hη hηC hJ hr hC _ _).mpr hpz,(causalLE_iff_angle_le hW hη
          hηC hJ hr hC _ _).mpr
        (by rwa [angle_comm (z : V)])⟩)
  refine ⟨x,hx,fun y hy ↦ by
    by_contra hn
    have hne : (t,y) ≠ (t,x) := fun he ↦ hn (congrArg Prod.snd he)
    exact (hc.1 hy hx hne).elim
      (fun h ↦ lt_irrefl t (lt_of_causalLE_of_ne hW hη hηC hJ (fun p v hv ↦ (hC p v).1 hv) h hne))
      (fun h ↦ lt_irrefl t (lt_of_causalLE_of_ne hW hη hηC hJ
        (fun p v hv ↦ (hC p v).1 hv) h (Ne.symm hne)))⟩

/-- The maximal chains of the causal relation are exactly the graphs over cosmic time of
continuous curves with angular speed at most one in conformal time. The estimate is global and
includes nonsmooth curves. -/
lemma isMaxChain_iff_exists_causal_graph (c : Set (J × S)) :
    IsMaxChain C.CausalLE c ↔
      ∃ γ : J → S, Continuous γ ∧ c = range (fun t ↦ (t,γ t)) ∧
      ∀ u v, angle (γ u : V) (γ v) ≤ |η v - η u| := by
  classical
  constructor
  · intro hc
    choose γ hγ huniq using fun t : J ↦ existsUnique_mem_slice_of_isMaxChain hW hη hηC hJ hr hC hc t
    have hangle (u v : J) : angle (γ u : V) (γ v) ≤ |η v - η u| := by
      rcases eq_or_ne u v with rfl | hne
      · simp [angle_self (ne_zero_of_mem_sphere one_ne_zero (γ u))]
      have hp : (u,γ u) ≠ (v,γ v) := fun h ↦ hne (congrArg Prod.fst h)
      rcases hc.1 (hγ u) (hγ v) hp with h | h
      · exact ((causalLE_iff_angle_le hW hη hηC hJ hr hC _ _).mp h).trans (le_abs_self _)
      · rw [angle_comm, abs_sub_comm]
        exact ((causalLE_iff_angle_le hW hη hηC hJ hr hC _ _).mp h).trans (le_abs_self _)
    refine ⟨γ,continuous_iff_continuousAt.mpr (fun u ↦ ?_), ?_, hangle⟩
    · apply tendsto_iff_dist_tendsto_zero.mpr
      have ht := ((hηC.continuous.continuousAt (x := u)).const_sub (η u)).abs
      apply squeeze_zero (fun v ↦ dist_nonneg)
          (fun v ↦ (dist_le_angle_sphere (γ v) (γ u)).trans (hangle v u))
      simpa only [Function.comp_apply, sub_self, abs_zero] using ht
    · ext ⟨t,x⟩
      exact ⟨fun h ↦ ⟨t,Prod.ext rfl (huniq t x h).symm⟩, fun ⟨u,hu⟩ ↦ hu ▸ hγ u⟩
  · rintro ⟨γ,_,rfl,hγ⟩
    have hm := strictMonoOn_conformalParameter
      (by let _ := (base J).toPseudoInnerProductSpace; exact hW.pos) hη hJ
    have ordered (u v : J) (huv : u ≤ v) : C.CausalLE (u,γ u) (v,γ v) :=
      (causalLE_iff_angle_le hW hη hηC hJ hr hC _ _).mpr (by
        simpa only [abs_of_nonneg (sub_nonneg.mpr (hm.monotoneOn u.2 v.2 huv))] using hγ u v)
    constructor
    · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ _
      exact (le_total u v).imp (ordered u v) (ordered v u)
    · intro b hb hsub
      apply Subset.antisymm hsub
      rintro ⟨u,y⟩ hy
      refine ⟨u,?_⟩
      by_contra hn
      have hmem := hsub (mem_range_self u)
      exact (hb hmem hy hn).elim
        (fun h ↦ lt_irrefl u (lt_of_causalLE_of_ne hW hη hηC hJ (fun p v hv ↦ (hC p v).1 hv) h hn))
        (fun h ↦ lt_irrefl u (lt_of_causalLE_of_ne hW hη hηC hJ
          (fun p v hv ↦ (hC p v).1 hv) h (Ne.symm hn)))

/-- Every maximal causal chain through an event meets a subset `B` of an earlier slice iff
every point of that slice causally before the event lies in `B`. -/
lemma forall_maxChain_meets_slice_iff {u v : J} (huv : u ≤ v) (x : S) (B : Set S) :
    (∀ c : Set (J × S), IsMaxChain C.CausalLE c → (v,x) ∈ c → ∃ y ∈ B, (u,y) ∈ c) ↔
      ∀ y : S, C.CausalLE (u,y) (v,x) → y ∈ B := by
  constructor
  · intro h y hy
    obtain ⟨c,hc,hsub⟩ := (IsChain.pair hy).exists_maxChain
    obtain ⟨z,hz,hzc⟩ := h c hc (hsub (by simp))
    obtain ⟨w,_,hw⟩ := existsUnique_mem_slice_of_isMaxChain hW hη hηC hJ hr hC hc u
    exact ((hw y (hsub (by simp))).trans (hw z hzc).symm) ▸ hz
  · intro h c hc hv
    obtain ⟨y,hy,_⟩ := existsUnique_mem_slice_of_isMaxChain hW hη hηC hJ hr hC hc u
    refine ⟨y,h y ?_,hy⟩
    by_cases he : (u,y) = (v,x)
    · rw [he]
    · exact (hc.1 hy hv he).resolve_right fun h' ↦
        (lt_of_causalLE_of_ne hW hη hηC hJ (fun p v hv ↦ (hC p v).1 hv) h' (Ne.symm he)).not_ge huv

end Chains

section Cauchy

include hsub

open Filter

/-- The cone structure is causal: distinct causally related events are strictly ordered in
cosmic time. -/
lemma isCausal : C.IsCausal :=
  C.isCausal_iff_antisymm.2 fun p q hpq hqp ↦ by
    by_contra hne
    exact lt_asymm (lt_of_causalLE_of_ne hW hη hηC hJ hsub hpq hne)
      (lt_of_causalLE_of_ne hW hη hηC hJ hsub hqp (Ne.symm hne))

/-- Cosmic time strictly increases along a causal curve. -/
lemma lt_of_isCausalCurveOn {γ : ℝ → J × S} {s : Set ℝ} (hγ : C.IsCausalCurveOn γ s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) : (γ a).1 < (γ b).1 := by
  have h := hγ.causalPrec_of_lt ha hb hab
  refine lt_of_causalLE_of_ne hW hη hηC hJ hsub h.causalLE fun he ↦ ?_
  rw [he] at h
  exact isCausal hW hη hηC hJ hsub _ h

/-- Along a future inextendible causal curve, cosmic time leaves every slice behind: a curve
whose time stays below `t` has increasing time with a limit in `J`, and its angular part is Cauchy
since its angular speed is at most one in conformal time; so it has a future endpoint. -/
lemma exists_le_of_isFutureInextendibleOn {γ : ℝ → J × S} {s : Set ℝ}
    (hγ : C.IsCausalCurveOn γ s) (hf : IsFutureInextendibleOn γ s) (t : J) :
    ∃ u ∈ s, t ≤ (γ u).1 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by
      rw [Fact.out (p := Module.finrank ℝ V = n+1)]; omega)
  by_contra hno
  push Not at hno
  obtain ⟨u₀, hu₀⟩ := IsFutureInextendibleIn.nonempty hf ⟨γ 0, trivial⟩
  have : Nonempty s := ⟨⟨u₀, hu₀⟩⟩
  have hτm : Monotone fun u : s ↦ ((γ u).1 : ℝ) := fun u v huv ↦
    (Subtype.coe_le_coe.2 huv).eq_or_lt.elim
      (fun h ↦ (congrArg (fun x : ℝ ↦ ((γ x).1 : ℝ)) h).le)
      fun h ↦ (lt_of_isCausalCurveOn hW hη hηC hJ hsub hγ u.2 v.2 h).le
  have hbdd : BddAbove (range fun u : s ↦ ((γ u).1 : ℝ)) :=
    ⟨t, by rintro _ ⟨u, rfl⟩; exact (hno u u.2).le⟩
  have hτ := tendsto_atTop_ciSup hτm hbdd
  set T := ⨆ u : s, ((γ u).1 : ℝ)
  have hT : T ∈ (J : Set ℝ) := (convex_iff_ordConnected.1 hJ).out (γ u₀).1.2 t.2
    ⟨le_ciSup hbdd ⟨u₀, hu₀⟩, ciSup_le fun u ↦ (hno u u.2).le⟩
  have hηT : Tendsto (fun u : s ↦ η (γ u).1) atTop (𝓝 (η T)) :=
    (hη ⟨T, hT⟩).continuousAt.tendsto.comp hτ
  have hangle : ∀ u v : s, u ≤ v → dist (γ u).2 (γ v).2 ≤ η (γ v).1 - η (γ u).1 := fun u v huv ↦
    (dist_le_angle_sphere _ _).trans (angle_le_of_causalLE hW hη hηC hsub
      (hγ.causalLE_of_le u.2 v.2 huv))
  have hcauchy : CauchySeq fun u : s ↦ (γ u).2 := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    have hc := hηT.cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hc ε hε
    refine ⟨N, fun u hu ↦ ?_⟩
    have h := hN u hu
    rw [Real.dist_eq] at h
    rw [dist_comm]
    exact (hangle N u hu).trans_lt ((le_abs_self _).trans_lt h)
  have : CompleteSpace S := (Metric.isClosed_sphere).completeSpace_coe
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact hf (⟨T, hT⟩, x) trivial ((tendsto_subtype_rng.2 hτ).prodMk_nhds hx)

/-- Along a past inextendible causal curve, cosmic time comes from before every slice. -/
lemma exists_le_of_isPastInextendibleOn {γ : ℝ → J × S} {s : Set ℝ}
    (hγ : C.IsCausalCurveOn γ s) (hp : IsPastInextendibleOn γ s) (t : J) :
    ∃ u ∈ s, (γ u).1 ≤ t := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by
      rw [Fact.out (p := Module.finrank ℝ V = n+1)]; omega)
  by_contra hno
  push Not at hno
  obtain ⟨u₀, hu₀⟩ := IsPastInextendibleIn.nonempty hp ⟨γ 0, trivial⟩
  have : Nonempty s := ⟨⟨u₀, hu₀⟩⟩
  have hτm : Monotone fun u : s ↦ ((γ u).1 : ℝ) := fun u v huv ↦
    (Subtype.coe_le_coe.2 huv).eq_or_lt.elim
      (fun h ↦ (congrArg (fun x : ℝ ↦ ((γ x).1 : ℝ)) h).le)
      fun h ↦ (lt_of_isCausalCurveOn hW hη hηC hJ hsub hγ u.2 v.2 h).le
  have hbdd : BddBelow (range fun u : s ↦ ((γ u).1 : ℝ)) :=
    ⟨t, by rintro _ ⟨u, rfl⟩; exact (hno u u.2).le⟩
  have hτ := tendsto_atBot_ciInf hτm hbdd
  set T := ⨅ u : s, ((γ u).1 : ℝ)
  have hT : T ∈ (J : Set ℝ) := (convex_iff_ordConnected.1 hJ).out t.2 (γ u₀).1.2
    ⟨le_ciInf fun u ↦ (hno u u.2).le, ciInf_le hbdd ⟨u₀, hu₀⟩⟩
  have hηT : Tendsto (fun u : s ↦ η (γ u).1) atBot (𝓝 (η T)) :=
    (hη ⟨T, hT⟩).continuousAt.tendsto.comp hτ
  have hangle : ∀ u v : s, u ≤ v → dist (γ u).2 (γ v).2 ≤ η (γ v).1 - η (γ u).1 := fun u v huv ↦
    (dist_le_angle_sphere _ _).trans (angle_le_of_causalLE hW hη hηC hsub
      (hγ.causalLE_of_le u.2 v.2 huv))
  have hcauchy : Cauchy (map (fun u : s ↦ (γ u).2) atBot) := by
    refine Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.1 hηT) (ε / 2) (half_pos hε) |> eventually_atBot.1
    refine ⟨(fun u : s ↦ (γ u).2) '' Iic N, image_mem_map (Iic_mem_atBot N), ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hu' := hN u hu
    have hv' := hN v hv
    rw [Real.dist_eq] at hu' hv'
    rcases le_total u v with huv | hvu
    · exact (hangle u v huv).trans_lt (by rw [abs_lt] at hu' hv'; linarith)
    · rw [dist_comm]
      exact (hangle v u hvu).trans_lt (by rw [abs_lt] at hu' hv'; linarith)
  have : CompleteSpace S := (Metric.isClosed_sphere).completeSpace_coe
  obtain ⟨x, hx⟩ := CompleteSpace.complete hcauchy
  exact hp (⟨T, hT⟩, x) trivial ((tendsto_subtype_rng.2 hτ).prodMk_nhds hx)

/-- The slices `{t} × Sⁿ` are acausal. -/
lemma isAcausal_slice (t : J) : C.IsAcausal {p : J × S | p.1 = t} := fun p hp q hq h ↦ by
  rcases eq_or_ne p q with rfl | hne
  · exact isCausal hW hη hηC hJ hsub p h
  · exact (lt_of_causalLE_of_ne hW hη hηC hJ hsub h.causalLE hne).ne
      ((mem_ofPred_eq ▸ hp).trans (mem_ofPred_eq ▸ hq).symm)

/-- **Every inextendible causal curve meets every slice `{t} × Sⁿ` at exactly one parameter** (the
strict causal criterion). -/
lemma forall_existsUnique_slice (t : J) :
    ∀ γ : ℝ → J × S, ∀ s : Set ℝ, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃! u, u ∈ s ∧ γ u ∈ {p : J × S | p.1 = t} := by
  intro γ s hγ hp hf
  refine (isAcausal_slice hW hη hηC hJ hsub t).existsUnique hγ ?_
  obtain ⟨a, ha, hat⟩ := exists_le_of_isPastInextendibleOn hW hη hηC hJ hsub hγ hp t
  obtain ⟨b, hb, htb⟩ := exists_le_of_isFutureInextendibleOn hW hη hηC hJ hsub hγ hf t
  have hcont : ContinuousOn (fun u ↦ ((γ u).1 : ℝ)) (uIcc a b) :=
    (continuous_subtype_val.comp continuous_fst).comp_continuousOn
      (hγ.continuousOn.mono (hγ.ordConnected.uIcc_subset ha hb))
  obtain ⟨m, hm, hmt⟩ := intermediate_value_uIcc hcont
    (mem_uIcc.2 (Or.inl ⟨Subtype.coe_le_coe.2 hat, Subtype.coe_le_coe.2 htb⟩))
  exact ⟨m, hγ.ordConnected.uIcc_subset ha hb hm, Subtype.ext hmt⟩

/-- **The slices `{t} × Sⁿ` are Cauchy hypersurfaces** (O'Neill, Definition 14.28): every
inextendible timelike curve meets each of them at exactly one parameter. -/
lemma isCauchyHypersurface_slice (t : J) : C.IsCauchyHypersurface {p : J × S | p.1 = t} :=
  Manifold.ConeStructure.isCauchyHypersurface_of_forall_existsUnique
    (forall_existsUnique_slice hW hη hηC hJ hsub t)

end Cauchy

end PseudoRiemannian.RobertsonWalker
