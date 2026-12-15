/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhyslibAlpha.Mathematics.ForMathlib.Algebra.Order.Interval.Set.OrdConnected
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.ConeStructure

/-!
# Causal and timelike curves

The regularity of a curve determines how to test its tangent directions against the cones.

## i. Overview

Causal curves (locally Lipschitz, velocity in the cone almost everywhere) and timelike curves
(piecewise `C¹`, every one-sided velocity timelike) on parameter intervals. Both classes are
local, glue along a common endpoint, and are stable under affine changes of parameter: increasing
ones keep the cone, decreasing ones pass to the reversed cone structure. A timelike curve is a
causal curve. One class of causal curves serves every interval, closed, open, half-open or
unbounded, where O'Neill uses piecewise smooth segments and separate inextendible curves.

## ii. Key results

* `not_isFutureInextendibleIn_of_isGreatest`, `not_isFutureInextendibleIn_empty`: a curve with a
  last parameter, or on the empty set, is not future inextendible.
* `isLocallyLipschitzCurveOn_iff_locallyLipschitzOn`: in a normed space, Mathlib's
  `LocallyLipschitzOn`.
* `IsPiecewiseContMDiffOn.isLocallyLipschitzCurveOn`: a piecewise `C¹` curve is locally Lipschitz.
* `ConeStructure.isCausalCurveOn_iff`: the velocity within the interval may be replaced by the
  velocity, almost everywhere.
* `ConeStructure.IsCausalCurveOn.union_Icc`, `IsPiecewiseConeCurveOn.union_Icc`: gluing on
  `[a, b] ∪ [b, c]`.
* `ConeStructure.IsCausalCurveOn.comp_mul_add`, `IsPiecewiseConeCurveOn.comp_mul_add`,
  `IsPiecewiseConeCurveOn.comp_neg`: affine changes of parameter.
* `ConeStructure.isCausalCurveOn_of_forall_Icc`: causality is checked on compact subintervals.
* `IsPiecewiseConeCurveOn.isCausalCurveOn`: piecewise `C¹` curves with one-sided velocities in
  the cones are causal, on any interval.
* `ConeStructure.IsTimelikeCurveOn.isCausalCurveOn`: timelike curves are causal, on any interval,
  even for the timelike cone structure (`IsTimelikeCurveOn.isCausalCurveOn_timelike`).
* `IsLocallyLipschitzCurveOn.continuousOn`, `ConeStructure.IsCausalCurveOn.continuousOn`: causal
  and timelike curves are continuous.
* `ConeStructure.IsCausalCurveOn.exists_ne`: causal curves do not pause.
* `IsFutureInextendibleIn.mono`, `IsFutureInextendibleIn.congr`: inextendibility in `D` passes to
  subsets of `D` and only sees the curve on its parameter set.

## iii. Table of contents

- A. Intervals of the real line
- B. Inextendibility
- C. Locally Lipschitz curves
- D. Piecewise `C^n` curves
- E. Piecewise cone curves
- F. Causal and timelike curves

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 5, p. 146, and Chapter 14, p. 402.
* P. T. Chruściel, J. D. E. Grant, *On Lorentzian causality with continuous metrics*, Classical
  Quantum Gravity 29 (2012).
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal

/-!
## A. Intervals of the real line
-/

namespace Set.OrdConnected

variable {s : Set ℝ}

/-- Almost every point of an interval lies in its interior. -/
lemma ae_restrict_mem_interior (hs : s.OrdConnected) :
    ∀ᵐ t ∂(volume.restrict s), t ∈ interior s := by
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
    ((hs.convex (𝕜 := ℝ)).addHaar_frontier volume)), ae_restrict_mem hs.measurableSet]
    with t ht hts
  by_contra hti
  exact ht ⟨subset_closure hts, hti⟩

/-- Every point of an interval has a compact interval neighbourhood within it. -/
lemma exists_Icc_mem_nhdsWithin (hs : s.OrdConnected) {t : ℝ} (ht : t ∈ s) :
    ∃ a b, Icc a b ⊆ s ∧ Icc a b ∈ 𝓝[s] t := by
  by_cases hl : ∃ a ∈ s, a < t <;> by_cases hr : ∃ b ∈ s, t < b
  · obtain ⟨a, ha, hat⟩ := hl
    obtain ⟨b, hb, htb⟩ := hr
    exact ⟨a, b, hs.out ha hb, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hat htb)⟩
  · obtain ⟨a, ha, hat⟩ := hl
    push Not at hr
    exact ⟨a, t, hs.out ha ht, mem_of_superset (inter_mem_nhdsWithin s (Ioi_mem_nhds hat))
      fun x hx ↦ ⟨hx.2.le, hr x hx.1⟩⟩
  · obtain ⟨b, hb, htb⟩ := hr
    push Not at hl
    exact ⟨t, b, hs.out ht hb, mem_of_superset (inter_mem_nhdsWithin s (Iio_mem_nhds htb))
      fun x hx ↦ ⟨hl x hx.1, hx.2.le⟩⟩
  · push Not at hl hr
    refine ⟨t, t, by rw [Icc_self]; exact singleton_subset_iff.2 ht, ?_⟩
    exact mem_of_superset self_mem_nhdsWithin fun x hx ↦ ⟨hl x hx, hr x hx⟩

/-- A property that holds almost everywhere on every compact subinterval of an interval holds
almost everywhere on the interval. -/
lemma ae_restrict_of_forall_Icc (hs : s.OrdConnected) {P : ℝ → Prop}
    (h : ∀ a b, Icc a b ⊆ s → ∀ᵐ t ∂(volume.restrict (Icc a b)), P t) :
    ∀ᵐ t ∂(volume.restrict s), P t := by
  have hQ : ∀ᵐ t ∂volume, ∀ q : ℚ × ℚ, Icc (q.1 : ℝ) q.2 ⊆ s → t ∈ Icc (q.1 : ℝ) q.2 → P t := by
    rw [ae_all_iff]
    intro q
    by_cases hq : Icc (q.1 : ℝ) q.2 ⊆ s
    · filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 (h _ _ hq)] with t ht _ htq
      exact ht htq
    · exact Eventually.of_forall fun t h' ↦ absurd h' hq
  filter_upwards [hs.ae_restrict_mem_interior, ae_restrict_of_ae hQ] with t ht htQ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior t ht
  obtain ⟨a, hta, hat⟩ := exists_rat_btwn (sub_lt_self t hε)
  obtain ⟨b, htb, hbt⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
  refine htQ (a, b) (fun x hx ↦ interior_subset (hball ?_)) ⟨hat.le, htb.le⟩
  rw [Real.ball_eq_Ioo]
  exact ⟨hta.trans_le hx.1, hx.2.trans_lt hbt⟩

end Set.OrdConnected

/-- Almost-everywhere statements on a measurable set of parameters pull back along an affine change
of parameter. -/
lemma ae_restrict_preimage_mul_add {s : Set ℝ} {P : ℝ → Prop} {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (hs : MeasurableSet s) (h : ∀ᵐ t ∂(volume.restrict s), P t) :
    ∀ᵐ t ∂(volume.restrict ((fun t ↦ a * t + b) ⁻¹' s)), P (a * t + b) := by
  have hφ : QuasiMeasurePreserving (fun t : ℝ ↦ a * t + b) volume volume :=
    (measurePreserving_add_right volume b).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume ha)
  have hm : Measurable fun t : ℝ ↦ a * t + b := (measurable_const_mul a).add_const b
  rw [ae_restrict_iff' hs] at h
  rw [ae_restrict_iff' (hm hs)]
  exact hφ.ae h

/-- Two Lipschitz pieces of a function on the line, on either side of a common point, glue to a
Lipschitz function on the union. -/
lemma LipschitzOnWith.union_of_subset_Iic_Ici {β : Type*} [PseudoMetricSpace β] {f : ℝ → β}
    {A B : Set ℝ} {b : ℝ} {K₁ K₂ : ℝ≥0} (hA : LipschitzOnWith K₁ f A) (hB : LipschitzOnWith K₂ f B)
    (hAb : A ⊆ Iic b) (hBb : B ⊆ Ici b) (hbA : b ∈ A) (hbB : b ∈ B) :
    LipschitzOnWith (max K₁ K₂) f (A ∪ B) := by
  have h₁ : (K₁ : ℝ) ≤ (max K₁ K₂ : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_left _ _)
  have h₂ : (K₂ : ℝ) ≤ (max K₁ K₂ : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_right _ _)
  have key : ∀ x ∈ A, ∀ y ∈ B, dist (f x) (f y) ≤ (max K₁ K₂ : ℝ≥0) * dist x y := by
    intro x hx y hy
    have hxb : x ≤ b := hAb hx
    have hby : b ≤ y := hBb hy
    have hd : dist x y = dist x b + dist b y := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    calc dist (f x) (f y) ≤ dist (f x) (f b) + dist (f b) (f y) := dist_triangle _ _ _
      _ ≤ K₁ * dist x b + K₂ * dist b y :=
        add_le_add (hA.dist_le_mul x hx b hbA) (hB.dist_le_mul b hbB y hy)
      _ ≤ (max K₁ K₂ : ℝ≥0) * dist x b + (max K₁ K₂ : ℝ≥0) * dist b y := by gcongr
      _ = (max K₁ K₂ : ℝ≥0) * dist x y := by rw [hd, mul_add]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hA.dist_le_mul x hx y hy).trans (by gcongr)
  · exact key x hx y hy
  · rw [dist_comm, dist_comm x]
    exact key y hy x hx
  · exact (hB.dist_le_mul x hx y hy).trans (by gcongr)

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ γ' : ℝ → M} {s s' t : Set ℝ} {a b c c' : ℝ}

/-!
## B. Inextendibility
-/

/-- A curve whose parameter set has a greatest element `b` with `γ b ∈ D` is not future
inextendible in `D`. -/
lemma not_isFutureInextendibleIn_of_isGreatest {D : Set M} {b : ℝ} (hb : IsGreatest s b)
    (hD : γ b ∈ D) : ¬ IsFutureInextendibleIn D γ s := fun h ↦ h _ hD <| by
  rw [atTop_eq_pure_of_isTop (x := (⟨b, hb.1⟩ : s)) fun y ↦ hb.2 y.2]
  exact tendsto_pure_nhds _ _

/-- A curve whose parameter set has a least element `a` with `γ a ∈ D` is not past inextendible in
`D`. -/
lemma not_isPastInextendibleIn_of_isLeast {D : Set M} {a : ℝ} (ha : IsLeast s a)
    (hD : γ a ∈ D) : ¬ IsPastInextendibleIn D γ s := fun h ↦ h _ hD <| by
  rw [atBot_eq_pure_of_isBot (x := (⟨a, ha.1⟩ : s)) fun y ↦ ha.2 y.2]
  exact tendsto_pure_nhds _ _

/-- A curve on the empty parameter set is not future inextendible in a nonempty set. -/
lemma not_isFutureInextendibleIn_empty {D : Set M} (hD : D.Nonempty) :
    ¬ IsFutureInextendibleIn D γ ∅ :=
  fun h ↦ hD.elim fun p hp ↦ h p hp tendsto_of_isEmpty

/-- A curve on the empty parameter set is not past inextendible in a nonempty set. -/
lemma not_isPastInextendibleIn_empty {D : Set M} (hD : D.Nonempty) :
    ¬ IsPastInextendibleIn D γ ∅ :=
  fun h ↦ hD.elim fun p hp ↦ h p hp tendsto_of_isEmpty

lemma isFutureInextendibleIn_iff {D : Set M} :
    IsFutureInextendibleIn D γ s ↔ ∀ p ∈ D, ¬ Tendsto (fun t : s ↦ γ t) atTop (𝓝 p) :=
  Iff.rfl

lemma isPastInextendibleIn_iff {D : Set M} :
    IsPastInextendibleIn D γ s ↔ ∀ p ∈ D, ¬ Tendsto (fun t : s ↦ γ t) atBot (𝓝 p) :=
  Iff.rfl

/-- Future inextendibility in `D` passes to subsets of `D`. -/
lemma IsFutureInextendibleIn.mono {D D' : Set M} (h : IsFutureInextendibleIn D γ s)
    (hD : D' ⊆ D) : IsFutureInextendibleIn D' γ s :=
  fun p hp ↦ h p (hD hp)

/-- Past inextendibility in `D` passes to subsets of `D`. -/
lemma IsPastInextendibleIn.mono {D D' : Set M} (h : IsPastInextendibleIn D γ s)
    (hD : D' ⊆ D) : IsPastInextendibleIn D' γ s :=
  fun p hp ↦ h p (hD hp)

/-- Future inextendibility only depends on the curve on its parameter set. -/
lemma IsFutureInextendibleIn.congr {D : Set M} (h : IsFutureInextendibleIn D γ s)
    (hγ : EqOn γ γ' s) : IsFutureInextendibleIn D γ' s :=
  fun p hp ht ↦ h p hp (ht.congr fun t ↦ (hγ t.2).symm)

/-- Past inextendibility only depends on the curve on its parameter set. -/
lemma IsPastInextendibleIn.congr {D : Set M} (h : IsPastInextendibleIn D γ s)
    (hγ : EqOn γ γ' s) : IsPastInextendibleIn D γ' s :=
  fun p hp ht ↦ h p hp (ht.congr fun t ↦ (hγ t.2).symm)

/-- Every curve is future inextendible in the empty set. -/
lemma isFutureInextendibleIn_empty_left : IsFutureInextendibleIn (∅ : Set M) γ s :=
  fun _ hp ↦ hp.elim

/-- Every curve is past inextendible in the empty set. -/
lemma isPastInextendibleIn_empty_left : IsPastInextendibleIn (∅ : Set M) γ s :=
  fun _ hp ↦ hp.elim

/-- A future inextendible curve is future inextendible in every set. -/
lemma IsFutureInextendibleOn.isFutureInextendibleIn (h : IsFutureInextendibleOn γ s)
    (D : Set M) : IsFutureInextendibleIn D γ s :=
  IsFutureInextendibleIn.mono h (subset_univ D)

/-- A past inextendible curve is past inextendible in every set. -/
lemma IsPastInextendibleOn.isPastInextendibleIn (h : IsPastInextendibleOn γ s)
    (D : Set M) : IsPastInextendibleIn D γ s :=
  IsPastInextendibleIn.mono h (subset_univ D)

section Inextendible

variable {D : Set M}

/-- Future inextendibility only sees a final segment of the parameter set. -/
lemma isFutureInextendibleIn_inter_Ici (ha : a ∈ s) :
    IsFutureInextendibleIn D γ (s ∩ Ici a) ↔ IsFutureInextendibleIn D γ s := by
  have hmax : ∀ u ∈ s, max u a ∈ s ∩ Ici a := fun u hu ↦
    ⟨by rcases max_choice u a with h | h <;> rw [h] <;> assumption, le_max_right u a⟩
  have hι : Tendsto (fun u : ↥(s ∩ Ici a) ↦ (⟨u, u.2.1⟩ : s)) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ h) fun u ↦
      ⟨⟨max u a, hmax u u.2⟩, le_max_left (u : ℝ) a⟩
  have hρ : Tendsto (fun u : s ↦ (⟨max u a, hmax u u.2⟩ : ↥(s ∩ Ici a))) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ max_le_max h le_rfl) fun u ↦
      ⟨⟨u, u.2.1⟩, le_max_left (u : ℝ) a⟩
  refine ⟨fun h p hp hγ ↦ h p hp (hγ.comp hι), fun h p hp hγ ↦ h p hp ((hγ.comp hρ).congr' ?_)⟩
  filter_upwards [eventually_ge_atTop (⟨a, ha⟩ : s)] with u hu
  simp [max_eq_left (Subtype.coe_le_coe.2 hu)]

/-- Past inextendibility only sees an initial segment of the parameter set. -/
lemma isPastInextendibleIn_inter_Iic (ha : a ∈ s) :
    IsPastInextendibleIn D γ (s ∩ Iic a) ↔ IsPastInextendibleIn D γ s := by
  have hmin : ∀ u ∈ s, min u a ∈ s ∩ Iic a := fun u hu ↦
    ⟨by rcases min_choice u a with h | h <;> rw [h] <;> assumption, min_le_right u a⟩
  have hι : Tendsto (fun u : ↥(s ∩ Iic a) ↦ (⟨u, u.2.1⟩ : s)) atBot atBot :=
    tendsto_atBot_atBot_of_monotone (fun _ _ h ↦ h) fun u ↦
      ⟨⟨min u a, hmin u u.2⟩, min_le_left (u : ℝ) a⟩
  have hρ : Tendsto (fun u : s ↦ (⟨min u a, hmin u u.2⟩ : ↥(s ∩ Iic a))) atBot atBot :=
    tendsto_atBot_atBot_of_monotone (fun _ _ h ↦ min_le_min h le_rfl) fun u ↦
      ⟨⟨u, u.2.1⟩, min_le_left (u : ℝ) a⟩
  refine ⟨fun h p hp hγ ↦ h p hp (hγ.comp hι), fun h p hp hγ ↦ h p hp ((hγ.comp hρ).congr' ?_)⟩
  filter_upwards [eventually_le_atBot (⟨a, ha⟩ : s)] with u hu
  simp [min_eq_left (Subtype.coe_le_coe.2 hu)]

/-- A curve glued after a point `b` is future inextendible exactly when its last piece is. -/
lemma isFutureInextendibleIn_union_iff (hs : s ⊆ Iic b) (hbt : b ∈ t) :
    IsFutureInextendibleIn D γ (s ∪ t) ↔ IsFutureInextendibleIn D γ t := by
  have h : (s ∪ t) ∩ Ici b = t ∩ Ici b := by
    ext u
    refine ⟨fun ⟨hu, hbu⟩ ↦ ⟨hu.elim (fun hus ↦ ?_) id, hbu⟩, fun ⟨hu, hbu⟩ ↦ ⟨Or.inr hu, hbu⟩⟩
    rw [le_antisymm (hs hus) hbu]
    exact hbt
  rw [← isFutureInextendibleIn_inter_Ici (Or.inr hbt), h, isFutureInextendibleIn_inter_Ici hbt]

/-- A curve glued before a point `b` is past inextendible exactly when its first piece is. -/
lemma isPastInextendibleIn_union_iff (ht : t ⊆ Ici b) (hbs : b ∈ s) :
    IsPastInextendibleIn D γ (s ∪ t) ↔ IsPastInextendibleIn D γ s := by
  have h : (s ∪ t) ∩ Iic b = s ∩ Iic b := by
    ext u
    refine ⟨fun ⟨hu, hub⟩ ↦ ⟨hu.elim id fun hut ↦ ?_, hub⟩, fun ⟨hu, hub⟩ ↦ ⟨Or.inl hu, hub⟩⟩
    rw [le_antisymm hub (ht hut)]
    exact hbs
  rw [← isPastInextendibleIn_inter_Iic (Or.inl hbs), h, isPastInextendibleIn_inter_Iic hbs]

/-- A curve without a limit in `D` along some map tending to the top of its parameter set is
future inextendible in `D`. -/
lemma isFutureInextendibleIn_of_tendsto {α : Type*} {l : Filter α} {u : α → s}
    (hu : Tendsto u l atTop) (h : ∀ p ∈ D, ¬ Tendsto (fun a ↦ γ (u a)) l (𝓝 p)) :
    IsFutureInextendibleIn D γ s :=
  fun p hp hγ ↦ h p hp (hγ.comp hu)

/-- A curve without a limit in `D` along some map tending to the bottom of its parameter set is
past inextendible in `D`. -/
lemma isPastInextendibleIn_of_tendsto {α : Type*} {l : Filter α} {u : α → s}
    (hu : Tendsto u l atBot) (h : ∀ p ∈ D, ¬ Tendsto (fun a ↦ γ (u a)) l (𝓝 p)) :
    IsPastInextendibleIn D γ s :=
  fun p hp hγ ↦ h p hp (hγ.comp hu)

/-- A curve sampled along parameters tending to `+∞` without a limit in `D` is future inextendible
in `D`. -/
lemma isFutureInextendibleIn_of_seq {u : ℕ → ℝ} (hus : ∀ n, u n ∈ s)
    (hu : Tendsto u atTop atTop) (h : ∀ p ∈ D, ¬ Tendsto (fun n ↦ γ (u n)) atTop (𝓝 p)) :
    IsFutureInextendibleIn D γ s := fun p hp hγ ↦
  h p hp (hγ.comp (tendsto_atTop.2 fun b ↦ (tendsto_atTop.1 hu b).mono fun _ hn ↦ hn :
    Tendsto (fun n ↦ (⟨u n, hus n⟩ : s)) atTop atTop))

/-- A curve sampled along parameters tending to `-∞` without a limit in `D` is past inextendible
in `D`. -/
lemma isPastInextendibleIn_of_seq {u : ℕ → ℝ} (hus : ∀ n, u n ∈ s)
    (hu : Tendsto u atTop atBot) (h : ∀ p ∈ D, ¬ Tendsto (fun n ↦ γ (u n)) atTop (𝓝 p)) :
    IsPastInextendibleIn D γ s := fun p hp hγ ↦
  h p hp (hγ.comp (tendsto_atBot.2 fun b ↦ (tendsto_atBot.1 hu b).mono fun _ hn ↦ hn :
    Tendsto (fun n ↦ (⟨u n, hus n⟩ : s)) atTop atBot))

/-- An increasing affine change of parameter keeps future inextendibility. -/
lemma isFutureInextendibleIn_comp_mul_add_iff (ha : 0 < a) :
    IsFutureInextendibleIn D (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) ↔
      IsFutureInextendibleIn D γ s := by
  have hinv : ∀ v : ℝ, a * ((v - b) / a) + b = v := fun v ↦ by field_simp; ring
  have hφ : Tendsto (fun u : ↥((fun t ↦ a * t + b) ⁻¹' s) ↦ (⟨a * u + b, u.2⟩ : s)) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun u v h ↦ by
      simpa using mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 h) ha.le) fun v ↦
      ⟨⟨(v - b) / a, by simp [hinv]⟩, by simp [hinv]⟩
  have hψ : Tendsto (fun v : s ↦
      (⟨(v - b) / a, by simp [hinv]⟩ : ↥((fun t ↦ a * t + b) ⁻¹' s))) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun u v h ↦ by
      simpa using div_le_div_of_nonneg_right (sub_le_sub_right (Subtype.coe_le_coe.2 h) b)
        ha.le) fun u ↦ ⟨⟨a * u + b, u.2⟩, by simp [mul_comm a, ha.ne']⟩
  refine ⟨fun h p hp hγ ↦ h p hp (hγ.comp hφ), fun h p hp hγ ↦ h p hp ?_⟩
  exact (hγ.comp hψ).congr fun v ↦ by simp only [Function.comp_apply, hinv]

/-- An increasing affine change of parameter keeps past inextendibility. -/
lemma isPastInextendibleIn_comp_mul_add_iff (ha : 0 < a) :
    IsPastInextendibleIn D (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) ↔
      IsPastInextendibleIn D γ s := by
  have hinv : ∀ v : ℝ, a * ((v - b) / a) + b = v := fun v ↦ by field_simp; ring
  have hφ : Tendsto (fun u : ↥((fun t ↦ a * t + b) ⁻¹' s) ↦ (⟨a * u + b, u.2⟩ : s)) atBot atBot :=
    tendsto_atBot_atBot_of_monotone (fun u v h ↦ by
      simpa using mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 h) ha.le) fun v ↦
      ⟨⟨(v - b) / a, by simp [hinv]⟩, by simp [hinv]⟩
  have hψ : Tendsto (fun v : s ↦
      (⟨(v - b) / a, by simp [hinv]⟩ : ↥((fun t ↦ a * t + b) ⁻¹' s))) atBot atBot :=
    tendsto_atBot_atBot_of_monotone (fun u v h ↦ by
      simpa using div_le_div_of_nonneg_right (sub_le_sub_right (Subtype.coe_le_coe.2 h) b)
        ha.le) fun u ↦ ⟨⟨a * u + b, u.2⟩, by simp [mul_comm a, ha.ne']⟩
  refine ⟨fun h p hp hγ ↦ h p hp (hγ.comp hφ), fun h p hp hγ ↦ h p hp ?_⟩
  exact (hγ.comp hψ).congr fun v ↦ by simp only [Function.comp_apply, hinv]

/-- Reversing the parameter exchanges future and past inextendibility. -/
lemma isPastInextendibleIn_comp_neg_iff :
    IsPastInextendibleIn D (fun t ↦ γ (-t)) (Neg.neg ⁻¹' s) ↔ IsFutureInextendibleIn D γ s := by
  have hφ : Tendsto (fun u : ↥(Neg.neg ⁻¹' s) ↦ (⟨-u, u.2⟩ : s)) atBot atTop :=
    tendsto_atTop.2 fun v ↦ (eventually_le_atBot (⟨-v, by simp⟩ : ↥(Neg.neg ⁻¹' s))).mono
      fun u hu ↦ le_neg.1 (Subtype.coe_le_coe.2 hu)
  have hψ : Tendsto (fun v : s ↦ (⟨-v, by simp⟩ : ↥(Neg.neg ⁻¹' s))) atTop atBot :=
    tendsto_atBot.2 fun u ↦ (eventually_ge_atTop (⟨-u, u.2⟩ : s)).mono
      fun v hv ↦ neg_le.1 (Subtype.coe_le_coe.2 hv)
  refine ⟨fun h p hp hγ ↦ h p hp (hγ.comp hφ), fun h p hp hγ ↦ h p hp ?_⟩
  exact (hγ.comp hψ).congr fun v ↦ by simp

/-- Reversing the parameter exchanges past and future inextendibility. -/
lemma isFutureInextendibleIn_comp_neg_iff :
    IsFutureInextendibleIn D (fun t ↦ γ (-t)) (Neg.neg ⁻¹' s) ↔ IsPastInextendibleIn D γ s := by
  have hφ : Tendsto (fun u : ↥(Neg.neg ⁻¹' s) ↦ (⟨-u, u.2⟩ : s)) atTop atBot :=
    tendsto_atBot.2 fun v ↦ (eventually_ge_atTop (⟨-v, by simp⟩ : ↥(Neg.neg ⁻¹' s))).mono
      fun u hu ↦ neg_le.1 (Subtype.coe_le_coe.2 hu)
  have hψ : Tendsto (fun v : s ↦ (⟨-v, by simp⟩ : ↥(Neg.neg ⁻¹' s))) atBot atTop :=
    tendsto_atTop.2 fun u ↦ (eventually_le_atBot (⟨-u, u.2⟩ : s)).mono
      fun v hv ↦ le_neg.1 (Subtype.coe_le_coe.2 hv)
  refine ⟨fun h p hp hγ ↦ h p hp (hγ.comp hφ), fun h p hp hγ ↦ h p hp ?_⟩
  exact (hγ.comp hψ).congr fun v ↦ by simp

/-- A future inextendible curve in a nonempty set has a nonempty parameter set. -/
lemma IsFutureInextendibleIn.nonempty (h : IsFutureInextendibleIn D γ s) (hD : D.Nonempty) :
    s.Nonempty :=
  nonempty_iff_ne_empty.2 fun hs ↦ not_isFutureInextendibleIn_empty hD (hs ▸ h)

/-- A past inextendible curve in a nonempty set has a nonempty parameter set. -/
lemma IsPastInextendibleIn.nonempty (h : IsPastInextendibleIn D γ s) (hD : D.Nonempty) :
    s.Nonempty :=
  nonempty_iff_ne_empty.2 fun hs ↦ not_isPastInextendibleIn_empty hD (hs ▸ h)

/-- Past a parameter whose value lies in `D`, a curve future inextendible in `D` has a later
parameter. -/
lemma IsFutureInextendibleIn.exists_gt (h : IsFutureInextendibleIn D γ s) (ha : a ∈ s)
    (hD : γ a ∈ D) : ∃ b ∈ s, a < b := by
  by_contra hc
  push Not at hc
  exact not_isFutureInextendibleIn_of_isGreatest ⟨ha, hc⟩ hD h

/-- Before a parameter whose value lies in `D`, a curve past inextendible in `D` has an earlier
parameter. -/
lemma IsPastInextendibleIn.exists_lt (h : IsPastInextendibleIn D γ s) (ha : a ∈ s)
    (hD : γ a ∈ D) : ∃ b ∈ s, b < a := by
  by_contra hc
  push Not at hc
  exact not_isPastInextendibleIn_of_isLeast ⟨ha, hc⟩ hD h

/-- A function glued after `b` agrees with its second piece after `b` when the pieces agree at
`b`. -/
lemma Set.eqOn_piecewise_Iic {β : Type*} {f g : ℝ → β} (hb : f b = g b) :
    EqOn g ((Iic b).piecewise f g) (Ici b) := fun u hu ↦ by
  rcases (mem_Ici.1 hu).eq_or_lt with rfl | hbu
  · rw [piecewise_eq_of_mem _ _ _ (mem_Iic.2 le_rfl), hb]
  · rw [piecewise_eq_of_notMem _ _ _ (notMem_Iic.2 hbu)]

end Inextendible

/-!
## C. Locally Lipschitz curves
-/

/-- In a normed space, locally Lipschitz curves are Mathlib's locally Lipschitz maps. -/
lemma isLocallyLipschitzCurveOn_iff_locallyLipschitzOn {γ : ℝ → E} :
    IsLocallyLipschitzCurveOn 𝓘(ℝ, E) γ s ↔ LocallyLipschitzOn s γ := by
  simp only [IsLocallyLipschitzCurveOn, LocallyLipschitzOn, extChartAt_model_space_eq_id,
    PartialEquiv.refl_source, mapsTo_univ, true_and, PartialEquiv.refl_coe, Function.id_comp]
  exact ⟨fun h t ht ↦ (h t ht).elim fun U ⟨hU, K, hK⟩ ↦ ⟨K, U, hU, hK⟩,
    fun h t ht ↦ (h ht).elim fun K ⟨U, hU, hK⟩ ↦ ⟨U, hU, K, hK⟩⟩

/-- A curve that is `C¹` within a convex parameter set at `t` is Lipschitz near `t` within it, in
the chart at its value. -/
lemma ContMDiffWithinAt.exists_lipschitzOnWith_extChartAt {n : ℕ∞ω} {t : ℝ}
    (h : ContMDiffWithinAt 𝓘(ℝ) I n γ s t) (hn : 1 ≤ n) (hs : Convex ℝ s) :
    ∃ U ∈ 𝓝[s] t, ∃ K : ℝ≥0, MapsTo γ U (extChartAt I (γ t)).source ∧
      LipschitzOnWith K (extChartAt I (γ t) ∘ γ) U := by
  obtain ⟨hcont, hdiff⟩ := contMDiffWithinAt_iff_target.1 (h.of_le hn)
  obtain ⟨K, U, hU, hlip⟩ :=
    (contMDiffWithinAt_iff_contDiffWithinAt.1 hdiff).exists_lipschitzOnWith hs
  exact ⟨U ∩ γ ⁻¹' (extChartAt I (γ t)).source,
    inter_mem hU (hcont.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (γ t))), K,
    fun x hx ↦ hx.2, hlip.mono inter_subset_left⟩

/-- Lipschitz germs in the chart at `γ t`, on either side of `t`, glue. -/
lemma exists_lipschitzOnWith_extChartAt_union {s₁ s₂ : Set ℝ} {t : ℝ} (hs₁ : s₁ ⊆ Iic t)
    (hs₂ : s₂ ⊆ Ici t) (ht₁ : t ∈ s₁) (ht₂ : t ∈ s₂)
    (h₁ : ∃ U ∈ 𝓝[s₁] t, ∃ K : ℝ≥0, MapsTo γ U (extChartAt I (γ t)).source ∧
      LipschitzOnWith K (extChartAt I (γ t) ∘ γ) U)
    (h₂ : ∃ U ∈ 𝓝[s₂] t, ∃ K : ℝ≥0, MapsTo γ U (extChartAt I (γ t)).source ∧
      LipschitzOnWith K (extChartAt I (γ t) ∘ γ) U) :
    ∃ U ∈ 𝓝[s₁ ∪ s₂] t, ∃ K : ℝ≥0, MapsTo γ U (extChartAt I (γ t)).source ∧
      LipschitzOnWith K (extChartAt I (γ t) ∘ γ) U := by
  obtain ⟨U₁, hU₁, K₁, hm₁, hl₁⟩ := h₁
  obtain ⟨U₂, hU₂, K₂, hm₂, hl₂⟩ := h₂
  refine ⟨(U₁ ∩ s₁) ∪ (U₂ ∩ s₂), ?_, max K₁ K₂,
    (hm₁.mono_left inter_subset_left).union (hm₂.mono_left inter_subset_left), ?_⟩
  · rw [nhdsWithin_union]
    exact union_mem_sup (inter_mem hU₁ self_mem_nhdsWithin) (inter_mem hU₂ self_mem_nhdsWithin)
  · exact (hl₁.mono inter_subset_left).union_of_subset_Iic_Ici (hl₂.mono inter_subset_left)
      (inter_subset_right.trans hs₁) (inter_subset_right.trans hs₂)
      ⟨mem_of_mem_nhdsWithin ht₁ hU₁, ht₁⟩ ⟨mem_of_mem_nhdsWithin ht₂ hU₂, ht₂⟩

namespace IsLocallyLipschitzCurveOn

lemma mono (h : IsLocallyLipschitzCurveOn I γ s) (hs : s' ⊆ s) :
    IsLocallyLipschitzCurveOn I γ s' :=
  fun t ht ↦ (h t (hs ht)).imp fun _ hU ↦ ⟨nhdsWithin_mono t hs hU.1, hU.2⟩

lemma congr (h : IsLocallyLipschitzCurveOn I γ s) (hγ : EqOn γ γ' s) :
    IsLocallyLipschitzCurveOn I γ' s := by
  intro t ht
  obtain ⟨U, hU, K, hmaps, hlip⟩ := h t ht
  refine ⟨U ∩ s, inter_mem hU self_mem_nhdsWithin, K, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [← hγ ht, ← hγ hx.2]
    exact hmaps hx.1
  · simp only [Function.comp_apply]
    rw [← hγ ht, ← hγ hx.2, ← hγ hy.2]
    exact hlip hx.1 hy.1

/-- Local Lipschitz continuity on an interval is checked on its compact subintervals. -/
lemma of_forall_Icc (hs : s.OrdConnected)
    (h : ∀ a b, Icc a b ⊆ s → IsLocallyLipschitzCurveOn I γ (Icc a b)) :
    IsLocallyLipschitzCurveOn I γ s := by
  intro t ht
  obtain ⟨a, b, hab, hmem⟩ := hs.exists_Icc_mem_nhdsWithin ht
  obtain ⟨U, hU, hrest⟩ := h a b hab t (mem_of_mem_nhdsWithin ht hmem)
  exact ⟨U, nhdsWithin_le_of_mem hmem hU, hrest⟩

/-- Gluing on `[a, b] ∪ [b, c]`. -/
lemma union_Icc (hab : IsLocallyLipschitzCurveOn I γ (Icc a b))
    (hbc : IsLocallyLipschitzCurveOn I γ (Icc b c)) : IsLocallyLipschitzCurveOn I γ (Icc a c) := by
  rcases lt_or_ge b a with hba | h₁
  · exact hbc.mono (Icc_subset_Icc_left hba.le)
  rcases lt_or_ge c b with hcb | h₂
  · exact hab.mono (Icc_subset_Icc_right hcb.le)
  intro t ht
  rcases lt_trichotomy t b with htb | htb | hbt
  · have hmem : Icc a b ∈ 𝓝[Icc a c] t :=
      mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htb)) fun x hx ↦ ⟨hx.1.1, hx.2.le⟩
    obtain ⟨U, hU, hrest⟩ := hab t ⟨ht.1, htb.le⟩
    exact ⟨U, nhdsWithin_le_of_mem hmem hU, hrest⟩
  · obtain rfl := htb.symm
    rw [← Icc_union_Icc_eq_Icc h₁ h₂]
    exact exists_lipschitzOnWith_extChartAt_union (s₁ := Icc a b) (s₂ := Icc b c)
      (fun x hx ↦ hx.2) (fun x hx ↦ hx.1) ⟨h₁, le_rfl⟩ ⟨le_rfl, h₂⟩ (hab b ⟨h₁, le_rfl⟩)
      (hbc b ⟨le_rfl, h₂⟩)
  · have hmem : Icc b c ∈ 𝓝[Icc a c] t :=
      mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hbt)) fun x hx ↦ ⟨hx.2.le, hx.1.2⟩
    obtain ⟨U, hU, hrest⟩ := hbc t ⟨hbt.le, ht.2⟩
    exact ⟨U, nhdsWithin_le_of_mem hmem hU, hrest⟩

/-- An affine change of parameter keeps a curve locally Lipschitz. -/
lemma comp_mul_add (h : IsLocallyLipschitzCurveOn I γ s) (a b : ℝ) :
    IsLocallyLipschitzCurveOn I (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) := by
  intro t ht
  obtain ⟨U, hU, K, hmaps, hlip⟩ := h _ ht
  have hφ : LipschitzWith ‖a‖₊ fun t : ℝ ↦ a * t + b := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, coe_nnNorm,
      Real.norm_eq_abs]
  have hcont : Continuous fun t : ℝ ↦ a * t + b := hφ.continuous
  exact ⟨(fun t ↦ a * t + b) ⁻¹' U,
    hcont.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage _ s) hU, K * ‖a‖₊,
    fun x hx ↦ hmaps hx, hlip.comp hφ.lipschitzOnWith (mapsTo_preimage _ U)⟩

/-- A locally Lipschitz curve is continuous. -/
lemma continuousOn (h : IsLocallyLipschitzCurveOn I γ s) : ContinuousOn γ s := by
  intro t ht
  obtain ⟨U, hU, K, hmaps, hlip⟩ := h t ht
  have htU : t ∈ U := mem_of_mem_nhdsWithin ht hU
  have hc : ContinuousWithinAt ((extChartAt I (γ t)).symm ∘ (extChartAt I (γ t) ∘ γ)) U t :=
    ContinuousAt.comp_continuousWithinAt (g := (extChartAt I (γ t)).symm)
      (f := extChartAt I (γ t) ∘ γ)
      (continuousAt_extChartAt_symm'' ((extChartAt I (γ t)).map_source (hmaps htU)))
      (hlip.continuousOn t htU)
  exact (hc.congr (fun u hu ↦ ((extChartAt I (γ t)).left_inv (hmaps hu)).symm)
    ((extChartAt I (γ t)).left_inv (hmaps htU)).symm).mono_of_mem_nhdsWithin hU

end IsLocallyLipschitzCurveOn

/-!
## D. Piecewise `C^n` curves
-/

namespace IsPiecewiseContMDiffOn

variable {n : ℕ∞ω}

/-- A piecewise `C¹` curve is locally Lipschitz. -/
lemma isLocallyLipschitzCurveOn (h : IsPiecewiseContMDiffOn I n γ a b) (hn : 1 ≤ n) :
    IsLocallyLipschitzCurveOn I γ (Icc a b) := by
  obtain ⟨-, S, hS⟩ := h
  intro t ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (S.erase t).finite_toSet.isClosed.isOpen_compl t
    (by simp)
  rw [Real.ball_eq_Ioo] at hball
  obtain ⟨c, hc⟩ : ∃ c, c = max a (t - ε / 2) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = min b (t + ε / 2) := ⟨_, rfl⟩
  have hac : a ≤ c := hc ▸ le_max_left _ _
  have hc' : t - ε / 2 ≤ c := hc ▸ le_max_right _ _
  have hdb : d ≤ b := hd ▸ min_le_left _ _
  have hd' : d ≤ t + ε / 2 := hd ▸ min_le_right _ _
  have hfree : ∀ u ∈ Ioo c d, u ≠ t → u ∉ S := fun u hu hut huS ↦
    hball ⟨by linarith [hu.1], by linarith [hu.2]⟩ (Finset.mem_erase.2 ⟨hut, huS⟩)
  have hct : c ≤ t := hc ▸ max_le ht.1 (by linarith)
  have htd : t ≤ d := hd ▸ le_min ht.2 (by linarith)
  have hl : ContMDiffOn 𝓘(ℝ) I n γ (Icc c t) := hS c t hac ht.2 fun u huS hu ↦
    hfree u ⟨hu.1, hu.2.trans_le htd⟩ hu.2.ne huS
  have hr : ContMDiffOn 𝓘(ℝ) I n γ (Icc t d) := hS t d ht.1 hdb fun u huS hu ↦
    hfree u ⟨hct.trans_lt hu.1, hu.2⟩ hu.1.ne' huS
  have hglue := exists_lipschitzOnWith_extChartAt_union (s₁ := Icc c t) (s₂ := Icc t d)
    (fun x hx ↦ hx.2) (fun x hx ↦ hx.1) ⟨hct, le_rfl⟩ ⟨le_rfl, htd⟩
    ((hl t ⟨hct, le_rfl⟩).exists_lipschitzOnWith_extChartAt hn (convex_Icc c t))
    ((hr t ⟨le_rfl, htd⟩).exists_lipschitzOnWith_extChartAt hn (convex_Icc t d))
  rw [Icc_union_Icc_eq_Icc hct htd] at hglue
  have hmem : Icc c d ∈ 𝓝[Icc a b] t := by
    refine mem_of_superset (inter_mem_nhdsWithin _ (Ioo_mem_nhds (a := t - ε / 2)
      (b := t + ε / 2) (by linarith) (by linarith))) fun x hx ↦ ⟨?_, ?_⟩
    · exact hc ▸ max_le hx.1.1 hx.2.1.le
    · exact hd ▸ le_min hx.1.2 hx.2.2.le
  obtain ⟨U, hU, hrest⟩ := hglue
  exact ⟨U, nhdsWithin_le_of_mem hmem hU, hrest⟩

end IsPiecewiseContMDiffOn

/-- The inverse of an increasing affine map sends the image interval back. -/
lemma mapsTo_inv_mul_add_Icc (ha : 0 < a) :
    MapsTo (fun u ↦ a⁻¹ * u + -(a⁻¹ * b)) (Icc (a * c + b) (a * c' + b)) (Icc c c') := by
  intro u hu
  have h : a⁻¹ * u + -(a⁻¹ * b) = (u - b) / a := by
    rw [div_eq_inv_mul, mul_sub, sub_eq_add_neg]
  simp only [mem_Icc, h, le_div_iff₀ ha, div_le_iff₀ ha]
  constructor <;> nlinarith [hu.1, hu.2]

/-!
## E. Piecewise cone curves
-/

namespace IsPiecewiseConeCurveOn

variable {n : ℕ∞ω} {S S' : ∀ x : M, Set (TangentSpace I x)}

lemma mono (h : IsPiecewiseConeCurveOn I n S γ s) (hs : s' ⊆ s) (hs' : s'.OrdConnected) :
    IsPiecewiseConeCurveOn I n S γ s' :=
  ⟨hs', fun a b hab ↦ h.isPiecewiseContMDiffOn a b (hab.trans hs),
    fun c d hcd hsub ↦ h.velocityWithin_mem c d hcd (hsub.trans hs)⟩

lemma congr (h : IsPiecewiseConeCurveOn I n S γ s) (hγ : EqOn γ γ' s) :
    IsPiecewiseConeCurveOn I n S γ' s := by
  refine ⟨h.ordConnected, fun a b hab ↦ (h.isPiecewiseContMDiffOn a b hab).congr (hγ.mono hab),
    fun c d hcd hsub hγ' t ht ↦ ?_⟩
  have hv := h.velocityWithin_mem c d hcd hsub
    (hγ'.congr fun u hu ↦ hγ (hsub hu)) t ht
  exact (congrArg (fun v : TangentBundle I M ↦ v.2 ∈ S v.1)
    (velocityWithin_congr_of_mem (fun u hu ↦ (hγ (hsub hu)).symm) ht)).mpr hv

/-- Gluing on `[a, b] ∪ [b, c]`. -/
lemma union_Icc (hab : IsPiecewiseConeCurveOn I n S γ (Icc a b))
    (hbc : IsPiecewiseConeCurveOn I n S γ (Icc b c)) (hn : 1 ≤ n) :
    IsPiecewiseConeCurveOn I n S γ (Icc a c) := by
  rcases lt_or_ge b a with hba | h₁
  · exact hbc.mono (Icc_subset_Icc_left hba.le) ordConnected_Icc
  rcases lt_or_ge c b with hcb | h₂
  · exact hab.mono (Icc_subset_Icc_right hcb.le) ordConnected_Icc
  have hpw : IsPiecewiseContMDiffOn I n γ a c :=
    (hab.isPiecewiseContMDiffOn a b subset_rfl).union (hbc.isPiecewiseContMDiffOn b c subset_rfl)
  refine ⟨ordConnected_Icc, fun a' b' hsub ↦ ?_, fun c' d' hcd hsub hγ t ht ↦ ?_⟩
  · rcases lt_or_ge b' a' with hba' | hab'
    · exact IsPiecewiseContMDiffOn.of_lt hba'
    obtain ⟨ha', hb'⟩ := (Icc_subset_Icc_iff hab').1 hsub
    exact hpw.mono ha' hb'
  obtain ⟨hac', hdc'⟩ := (Icc_subset_Icc_iff hcd.le).1 hsub
  rcases le_or_gt d' b with hdb | hbd
  · exact hab.velocityWithin_mem c' d' hcd (Icc_subset_Icc hac' hdb) hγ t ht
  rcases le_or_gt b c' with hbc' | hcb'
  · exact hbc.velocityWithin_mem c' d' hcd (Icc_subset_Icc hbc' hdc') hγ t ht
  have hdiff : MDifferentiableWithinAt 𝓘(ℝ) I γ (Icc c' d') t :=
    ((hγ t ht).of_le hn).mdifferentiableWithinAt one_ne_zero
  rcases le_total t b with htb | hbt
  · rw [← velocityWithin_subset (Icc_subset_Icc_right hbd.le)
      (uniqueDiffOn_Icc hcb' t ⟨ht.1, htb⟩) hdiff]
    exact hab.velocityWithin_mem c' b hcb' (Icc_subset_Icc hac' le_rfl)
      (hγ.mono (Icc_subset_Icc_right hbd.le)) t ⟨ht.1, htb⟩
  · rw [← velocityWithin_subset (Icc_subset_Icc_left hcb'.le)
      (uniqueDiffOn_Icc hbd t ⟨hbt, ht.2⟩) hdiff]
    exact hbc.velocityWithin_mem b d' hbd (Icc_subset_Icc le_rfl hdc')
      (hγ.mono (Icc_subset_Icc_left hcb'.le)) t ⟨hbt, ht.2⟩

/-- An increasing affine change of parameter multiplies the one-sided velocities by `a`. -/
lemma comp_mul_add (h : IsPiecewiseConeCurveOn I n S γ s) (ha : 0 < a) (b : ℝ) (hn : 1 ≤ n)
    (hS : ∀ x, ∀ v ∈ S x, a • v ∈ S' x) :
    IsPiecewiseConeCurveOn I n S' (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) := by
  have hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n fun t : ℝ ↦ a * t + b :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  have hψ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n fun u : ℝ ↦ a⁻¹ * u + -(a⁻¹ * b) :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  have himage : ∀ c d, Icc c d ⊆ (fun t ↦ a * t + b) ⁻¹' s → Icc (a * c + b) (a * d + b) ⊆ s := by
    intro c d hcd u hu
    have hu' : a * (a⁻¹ * u + -(a⁻¹ * b)) + b = u := by field_simp; ring
    rw [← hu']
    exact hcd ⟨by rw [← sub_nonneg]; nlinarith [hu.1, inv_pos.2 ha, mul_inv_cancel₀ ha.ne'],
      by rw [← sub_nonneg]; nlinarith [hu.2, inv_pos.2 ha, mul_inv_cancel₀ ha.ne']⟩
  refine ⟨h.ordConnected.preimage_mul_add a b, fun c d hcd ↦ ?_, fun c d hcd hsub hγ t ht ↦ ?_⟩
  · rcases lt_or_ge d c with hdc | hcd'
    · exact IsPiecewiseContMDiffOn.of_lt hdc
    exact (h.isPiecewiseContMDiffOn _ _ (himage c d hcd)).comp_mul_add ha
  have hφcd : a * c + b < a * d + b := by nlinarith
  have hmaps : MapsTo (fun t ↦ a * t + b) (Icc c d) (Icc (a * c + b) (a * d + b)) :=
    fun x hx ↦ ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hγ' : ContMDiffOn 𝓘(ℝ) I n γ (Icc (a * c + b) (a * d + b)) := by
    refine (hγ.comp hψ.contMDiffOn (mapsTo_inv_mul_add_Icc ha)).congr fun u _ ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    field_simp
    ring
  have hv := h.velocityWithin_mem _ _ hφcd (himage c d hsub) hγ' _ (hmaps ht)
  have hd : HasDerivWithinAt (fun t ↦ a * t + b) a (Icc c d) t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b |>.hasDerivWithinAt
  have hchain := velocityWithin_comp (I := I) (γ := γ) (φ := fun t ↦ a * t + b) (t := t)
    (((hγ' _ (hmaps ht)).of_le hn).mdifferentiableWithinAt one_ne_zero)
    hd.differentiableWithinAt hmaps (uniqueDiffOn_Icc hcd t ht)
  rw [hd.derivWithin (uniqueDiffOn_Icc hcd t ht)] at hchain
  exact (congrArg (· ∈ S' (γ (a * t + b))) hchain).mpr (hS _ _ hv)

/-- Reversing the parameter negates the one-sided velocities. -/
lemma comp_neg (h : IsPiecewiseConeCurveOn I n S γ s) (hn : 1 ≤ n)
    (hS : ∀ x, ∀ v ∈ S x, -v ∈ S' x) :
    IsPiecewiseConeCurveOn I n S' (fun t ↦ γ (-t)) (Neg.neg ⁻¹' s) := by
  have hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n fun t : ℝ ↦ -t := contDiff_neg.contMDiff
  have himage : ∀ c d, Icc c d ⊆ Neg.neg ⁻¹' s → Icc (-d) (-c) ⊆ s := fun c d hcd u hu ↦ by
    rw [← neg_neg u]
    exact hcd ⟨le_neg.1 hu.2, neg_le.1 hu.1⟩
  have hord : (Neg.neg ⁻¹' s).OrdConnected := by
    simpa [neg_mul, one_mul, add_zero] using h.ordConnected.preimage_mul_add (-1) 0
  refine ⟨hord, fun c d hcd ↦ ?_, fun c d hcd hsub hγ t ht ↦ ?_⟩
  · rcases lt_or_ge d c with hdc | -
    · exact IsPiecewiseContMDiffOn.of_lt hdc
    exact (h.isPiecewiseContMDiffOn _ _ (himage c d hcd)).comp_neg
  have hmaps : MapsTo (fun t : ℝ ↦ -t) (Icc c d) (Icc (-d) (-c)) :=
    fun x hx ↦ ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  have hmaps' : MapsTo (fun t : ℝ ↦ -t) (Icc (-d) (-c)) (Icc c d) :=
    fun u hu ↦ ⟨le_neg.1 hu.2, neg_le.1 hu.1⟩
  have hγ' : ContMDiffOn 𝓘(ℝ) I n γ (Icc (-d) (-c)) :=
    (hγ.comp hφ.contMDiffOn hmaps').congr fun u _ ↦ by
      simp only [Function.comp_apply, neg_neg]
  have hv := h.velocityWithin_mem _ _ (neg_lt_neg hcd) (himage c d hsub) hγ' _ (hmaps ht)
  have hchain := velocityWithin_comp (I := I) (γ := γ) (φ := fun t : ℝ ↦ -t) (t := t)
    (((hγ' _ (hmaps ht)).of_le hn).mdifferentiableWithinAt one_ne_zero)
    (hasDerivAt_neg t).hasDerivWithinAt.differentiableWithinAt hmaps (uniqueDiffOn_Icc hcd t ht)
  rw [(hasDerivAt_neg t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hcd t ht),
    neg_one_smul] at hchain
  exact (congrArg (· ∈ S' (γ (-t))) hchain).mpr (hS _ _ hv)

/-- A piecewise cone curve stays one for larger sets of admissible velocities. -/
lemma mono_set (h : IsPiecewiseConeCurveOn I n S γ s) (hS : ∀ x, S x ⊆ S' x) :
    IsPiecewiseConeCurveOn I n S' γ s :=
  ⟨h.ordConnected, h.isPiecewiseContMDiffOn,
    fun c d hcd hsub hγ t ht ↦ hS _ (h.velocityWithin_mem c d hcd hsub hγ t ht)⟩

/-- A curve that is `C^n` on an interval with nonempty interior, with velocity within it in `S`,
is a piecewise cone curve with no breaks. -/
lemma of_contMDiffOn (hs : s.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ) I n γ s) (hn : 1 ≤ n)
    (hv : ∀ c d, c < d → Icc c d ⊆ s → ∀ t ∈ Icc c d, (velocityWithin I γ s t).2 ∈ S (γ t)) :
    IsPiecewiseConeCurveOn I n S γ s := by
  refine ⟨hs, fun a b hab ↦ ?_, fun c d hcd hsub _ t ht ↦ ?_⟩
  · rcases lt_or_ge b a with hba | hab'
    · exact IsPiecewiseContMDiffOn.of_lt hba
    exact (hγ.mono hab).isPiecewiseContMDiffOn
  rw [velocityWithin_subset hsub (uniqueDiffOn_Icc hcd t ht)
    (((hγ t (hsub ht)).of_le hn).mdifferentiableWithinAt one_ne_zero)]
  exact hv c d hcd hsub t ht

/-- Piecewise cone curves are checked on compact subintervals. -/
lemma of_forall_Icc (hs : s.OrdConnected)
    (h : ∀ a b, Icc a b ⊆ s → IsPiecewiseConeCurveOn I n S γ (Icc a b)) :
    IsPiecewiseConeCurveOn I n S γ s :=
  ⟨hs, fun a b hab ↦ (h a b hab).isPiecewiseContMDiffOn a b subset_rfl,
    fun c d hcd hsub ↦ (h c d hsub).velocityWithin_mem c d hcd subset_rfl⟩

/-- Gluing at a common endpoint `b` of an interval `s` before it and an interval `t` after it. -/
lemma union (h₁ : IsPiecewiseConeCurveOn I n S γ s) (h₂ : IsPiecewiseConeCurveOn I n S γ t)
    (hs : s ⊆ Iic b) (ht : t ⊆ Ici b) (hbs : b ∈ s) (hbt : b ∈ t) (hn : 1 ≤ n) :
    IsPiecewiseConeCurveOn I n S γ (s ∪ t) := by
  refine of_forall_Icc (h₁.ordConnected.union h₂.ordConnected ⟨b, hbs, hbt⟩) fun c d hcd ↦ ?_
  have hs' : ∀ d', d' ≤ b → Icc c d' ⊆ s ∪ t → Icc c d' ⊆ s := fun d' hd' h x hx ↦
    (h hx).elim id fun hxt ↦ by rw [le_antisymm (hx.2.trans hd') (ht hxt)]; exact hbs
  have ht' : ∀ c', b ≤ c' → Icc c' d ⊆ s ∪ t → Icc c' d ⊆ t := fun c' hc' h x hx ↦
    (h hx).elim (fun hxs ↦ by rw [le_antisymm (hs hxs) (hc'.trans hx.1)]; exact hbt) id
  rcases le_total d b with hdb | hbd
  · exact h₁.mono (hs' d hdb hcd) ordConnected_Icc
  rcases le_total b c with hbc | hcb
  · exact h₂.mono (ht' c hbc hcd) ordConnected_Icc
  exact (h₁.mono (hs' b le_rfl ((Icc_subset_Icc_right hbd).trans hcd)) ordConnected_Icc).union_Icc
    (h₂.mono (ht' b le_rfl ((Icc_subset_Icc_left hcb).trans hcd)) ordConnected_Icc) hn

/-- A curve that is a piecewise cone curve on every `[k, k + 1]`, `k : ℕ`, is one on `[0, ∞)`. -/
lemma of_forall_nat (h : ∀ k : ℕ, IsPiecewiseConeCurveOn I n S γ (Icc (k : ℝ) (k + 1)))
    (hn : 1 ≤ n) : IsPiecewiseConeCurveOn I n S γ (Ici 0) := by
  have hN : ∀ N : ℕ, IsPiecewiseConeCurveOn I n S γ (Icc 0 (N : ℝ)) := by
    intro N
    induction N with
    | zero => exact (h 0).mono (Icc_subset_Icc (by simp) (by simp)) ordConnected_Icc
    | succ N ih => simpa using ih.union_Icc (h N) hn
  refine of_forall_Icc ordConnected_Ici fun a b hab ↦ ?_
  obtain ⟨N, hN'⟩ := exists_nat_ge b
  rcases lt_or_ge b a with hba | hab'
  · exact (hN 0).mono (fun x hx ↦ absurd (hx.1.trans hx.2) (not_le.2 hba)) ordConnected_Icc
  exact (hN N).mono (Icc_subset_Icc (hab ⟨le_rfl, hab'⟩) hN') ordConnected_Icc

end IsPiecewiseConeCurveOn

/-!
## F. Causal and timelike curves
-/

namespace Manifold.ConeStructure

variable (C : ConeStructure I M)

/-- Causal curves through the velocity: almost every parameter is interior, where the velocity
within the interval is the velocity. -/
lemma isCausalCurveOn_iff :
    C.IsCausalCurveOn γ s ↔ s.OrdConnected ∧ IsLocallyLipschitzCurveOn I γ s ∧
      ∀ᵐ t ∂(volume.restrict s), MDifferentiableAt 𝓘(ℝ) I γ t ∧
        (velocity I γ t).2 ∈ C.cone (γ t) := by
  refine ⟨fun h ↦ ⟨h.ordConnected, h.isLocallyLipschitzCurveOn, ?_⟩, fun ⟨hs, hL, hv⟩ ↦
    ⟨hs, hL, ?_⟩⟩
  · filter_upwards [h.ae_mem_cone, h.ordConnected.ae_restrict_mem_interior] with t ht hti
    have hs : s ∈ 𝓝 t := mem_interior_iff_mem_nhds.1 hti
    exact ⟨ht.1.mdifferentiableAt hs,
      (congrArg (· ∈ C.totalSet) (velocityWithin_of_mem_nhds hs)).mp ht.2⟩
  · filter_upwards [hv, hs.ae_restrict_mem_interior] with t ht hti
    have hs' : s ∈ 𝓝 t := mem_interior_iff_mem_nhds.1 hti
    exact ⟨ht.1.mdifferentiableWithinAt,
      (congrArg (· ∈ C.totalSet) (velocityWithin_of_mem_nhds hs')).mpr ht.2⟩

variable {C}

lemma IsCausalCurveOn.ae_velocity_mem (h : C.IsCausalCurveOn γ s) :
    ∀ᵐ t ∂(volume.restrict s), MDifferentiableAt 𝓘(ℝ) I γ t ∧
      (velocity I γ t).2 ∈ C.cone (γ t) :=
  ((C.isCausalCurveOn_iff).1 h).2.2

lemma IsCausalCurveOn.mono (h : C.IsCausalCurveOn γ s) (hs : s' ⊆ s) (hs' : s'.OrdConnected) :
    C.IsCausalCurveOn γ s' :=
  (C.isCausalCurveOn_iff).2 ⟨hs', h.isLocallyLipschitzCurveOn.mono hs,
    ae_restrict_of_ae_restrict_of_subset hs h.ae_velocity_mem⟩

lemma IsCausalCurveOn.congr (h : C.IsCausalCurveOn γ s) (hγ : EqOn γ γ' s) :
    C.IsCausalCurveOn γ' s := by
  refine ⟨h.ordConnected, h.isLocallyLipschitzCurveOn.congr hγ, ?_⟩
  filter_upwards [h.ae_mem_cone, ae_restrict_mem h.ordConnected.measurableSet] with t ht hts
  exact ⟨ht.1.congr (fun x hx ↦ (hγ hx).symm) (hγ hts).symm,
    (congrArg (· ∈ C.totalSet) (velocityWithin_congr_of_mem (fun x hx ↦ (hγ hx).symm) hts)).mpr
      ht.2⟩

/-- A causal curve stays causal for wider cones. -/
lemma IsCausalCurveOn.mono_cone {C' : ConeStructure I M} (h : C.IsCausalCurveOn γ s)
    (hC : C ≤ C') : C'.IsCausalCurveOn γ s :=
  ⟨h.ordConnected, h.isLocallyLipschitzCurveOn, h.ae_mem_cone.mono fun _ ht ↦ ⟨ht.1, hC _ ht.2⟩⟩

/-- A causal curve is continuous. -/
lemma IsCausalCurveOn.continuousOn (h : C.IsCausalCurveOn γ s) : ContinuousOn γ s :=
  h.isLocallyLipschitzCurveOn.continuousOn

/-- A causal curve on `[a, b]`, `a < b`, is not constant: causal curves do not pause, since the
cones are blunt. -/
lemma IsCausalCurveOn.exists_ne {a b : ℝ} (hγ : C.IsCausalCurveOn γ (Icc a b))
    (hab : a < b) : ∃ t ∈ Icc a b, γ t ≠ γ a := by
  by_contra hc
  push Not at hc
  have hconst : C.IsCausalCurveOn (fun _ ↦ γ a) (Icc a b) := hγ.congr fun t ht ↦ hc t ht
  have hne : (ae (volume.restrict (Icc a b))).NeBot := by
    rw [ae_neBot, ne_eq, Measure.restrict_eq_zero, Real.volume_Icc]
    simpa using hab
  obtain ⟨t, -, ht⟩ := ((C.isCausalCurveOn_iff).1 hconst).2.2.exists
  have h0 : (velocity I (fun _ : ℝ ↦ γ a) t).2 = 0 := by
    simp [velocity, mfderiv_const]
    rfl
  rw [h0] at ht
  exact C.blunt _ ht

variable (C) in
/-- A constant path is not causal. -/
lemma not_isCausalPath_const (x : M) : ¬ C.IsCausalPath (ContinuousMap.const unitInterval x) :=
  fun h ↦ (IsCausalCurveOn.exists_ne h zero_lt_one).elim fun _ ⟨ht, hne⟩ ↦
    hne ((IccExtend_of_mem (zero_le_one' ℝ) (ContinuousMap.const unitInterval x) ht).trans
      (IccExtend_of_mem (zero_le_one' ℝ) (ContinuousMap.const unitInterval x)
        ⟨le_rfl, zero_le_one⟩).symm)

/-- Gluing on `[a, b] ∪ [b, c]`. -/
lemma IsCausalCurveOn.union_Icc (hab : C.IsCausalCurveOn γ (Icc a b))
    (hbc : C.IsCausalCurveOn γ (Icc b c)) : C.IsCausalCurveOn γ (Icc a c) := by
  rcases lt_or_ge b a with hba | h₁
  · exact hbc.mono (Icc_subset_Icc_left hba.le) ordConnected_Icc
  rcases lt_or_ge c b with hcb | h₂
  · exact hab.mono (Icc_subset_Icc_right hcb.le) ordConnected_Icc
  refine (C.isCausalCurveOn_iff).2 ⟨ordConnected_Icc,
    hab.isLocallyLipschitzCurveOn.union_Icc hbc.isLocallyLipschitzCurveOn, ?_⟩
  rw [← Icc_union_Icc_eq_Icc h₁ h₂, ae_restrict_union_iff]
  exact ⟨hab.ae_velocity_mem, hbc.ae_velocity_mem⟩

/-- An affine change of parameter `t ↦ a * t + b`, `a ≠ 0`, carries a causal curve of `C` to one of
any cone structure containing the cones of `C` multiplied by `a`. -/
lemma IsCausalCurveOn.comp_mul_add {C' : ConeStructure I M} (h : C.IsCausalCurveOn γ s)
    (ha : a ≠ 0) (b : ℝ) (hC : ∀ x, ∀ v ∈ C.cone x, a • v ∈ C'.cone x) :
    C'.IsCausalCurveOn (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) := by
  refine (C'.isCausalCurveOn_iff).2 ⟨h.ordConnected.preimage_mul_add a b,
    h.isLocallyLipschitzCurveOn.comp_mul_add a b, ?_⟩
  filter_upwards [ae_restrict_preimage_mul_add ha b h.ordConnected.measurableSet
    h.ae_velocity_mem] with t ht
  have hd : HasDerivAt (fun t ↦ a * t + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have hvel := velocity_comp (φ := fun t ↦ a * t + b) (t := t) ht.1 hd.differentiableAt
  rw [hd.deriv] at hvel
  exact ⟨MDifferentiableAt.comp (f := fun t : ℝ ↦ a * t + b) t ht.1
      hd.differentiableAt.mdifferentiableAt,
    (congrArg (· ∈ C'.cone (γ (a * t + b))) hvel).mpr (hC _ _ ht.2)⟩

/-- An increasing affine change of parameter keeps a curve causal. -/
lemma IsCausalCurveOn.comp_mul_add_of_pos (h : C.IsCausalCurveOn γ s) (ha : 0 < a) (b : ℝ) :
    C.IsCausalCurveOn (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) :=
  h.comp_mul_add ha.ne' b fun x _ hv ↦ (C.cone x).smul_mem ha hv

/-- A decreasing affine change of parameter makes a causal curve causal for the reversed cones. -/
lemma IsCausalCurveOn.comp_mul_add_of_neg (h : C.IsCausalCurveOn γ s) (ha : a < 0) (b : ℝ) :
    C.reverse.IsCausalCurveOn (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) :=
  h.comp_mul_add ha.ne b fun x v hv ↦ by
    rw [mem_reverse_cone, ← neg_smul]
    exact (C.cone x).smul_mem (neg_pos.2 ha) hv

/-- Causality on an interval is checked on its compact subintervals. -/
lemma isCausalCurveOn_of_forall_Icc (hs : s.OrdConnected)
    (h : ∀ a b, Icc a b ⊆ s → C.IsCausalCurveOn γ (Icc a b)) : C.IsCausalCurveOn γ s :=
  (C.isCausalCurveOn_iff).2 ⟨hs,
    IsLocallyLipschitzCurveOn.of_forall_Icc hs fun a b hab ↦ (h a b hab).isLocallyLipschitzCurveOn,
    hs.ae_restrict_of_forall_Icc fun a b hab ↦ (h a b hab).ae_velocity_mem⟩

/-- Reversing the parameter makes a causal curve causal for the reversed cones. -/
lemma IsCausalCurveOn.comp_neg (h : C.IsCausalCurveOn γ s) :
    C.reverse.IsCausalCurveOn (fun t ↦ γ (-t)) (Neg.neg ⁻¹' s) := by
  have h' := h.comp_mul_add_of_neg (a := -1) neg_one_lt_zero 0
  simp only [neg_one_mul, add_zero] at h'
  exact h'

/-- Gluing at a common endpoint `b` of an interval `s` before it and an interval `t` after it. -/
lemma IsCausalCurveOn.union (h₁ : C.IsCausalCurveOn γ s) (h₂ : C.IsCausalCurveOn γ t)
    (hs : s ⊆ Iic b) (ht : t ⊆ Ici b) (hbs : b ∈ s) (hbt : b ∈ t) :
    C.IsCausalCurveOn γ (s ∪ t) := by
  refine isCausalCurveOn_of_forall_Icc (h₁.ordConnected.union h₂.ordConnected ⟨b, hbs, hbt⟩)
    fun c d hcd ↦ ?_
  have hs' : ∀ d', d' ≤ b → Icc c d' ⊆ s ∪ t → Icc c d' ⊆ s := fun d' hd' h x hx ↦
    (h hx).elim id fun hxt ↦ by rw [le_antisymm (hx.2.trans hd') (ht hxt)]; exact hbs
  have ht' : ∀ c', b ≤ c' → Icc c' d ⊆ s ∪ t → Icc c' d ⊆ t := fun c' hc' h x hx ↦
    (h hx).elim (fun hxs ↦ by rw [le_antisymm (hs hxs) (hc'.trans hx.1)]; exact hbt) id
  rcases le_total d b with hdb | hbd
  · exact h₁.mono (hs' d hdb hcd) ordConnected_Icc
  rcases le_total b c with hbc | hcb
  · exact h₂.mono (ht' c hbc hcd) ordConnected_Icc
  exact (h₁.mono (hs' b le_rfl ((Icc_subset_Icc_right hbd).trans hcd)) ordConnected_Icc).union_Icc
    (h₂.mono (ht' b le_rfl ((Icc_subset_Icc_left hcb).trans hcd)) ordConnected_Icc)

/-- Two causal curves agreeing at a common endpoint `b` glue to a causal curve. -/
lemma IsCausalCurveOn.piecewise (h₁ : C.IsCausalCurveOn γ s) (h₂ : C.IsCausalCurveOn γ' t)
    (hs : s ⊆ Iic b) (ht : t ⊆ Ici b) (hbs : b ∈ s) (hbt : b ∈ t) (hb : γ b = γ' b) :
    C.IsCausalCurveOn ((Iic b).piecewise γ γ') (s ∪ t) :=
  (h₁.congr fun _ hu ↦ (piecewise_eq_of_mem _ _ _ (hs hu)).symm).union
    (h₂.congr ((eqOn_piecewise_Iic hb).mono ht)) hs ht hbs hbt

/-- A piecewise `C¹` curve with one-sided velocities in the cones is causal, on a compact
interval. -/
lemma _root_.IsPiecewiseConeCurveOn.isCausalCurveOn_Icc
    (h : IsPiecewiseConeCurveOn I 1 (fun x ↦ (C.cone x : Set (TangentSpace I x))) γ (Icc a b)) :
    C.IsCausalCurveOn γ (Icc a b) := by
  have hp := h.isPiecewiseContMDiffOn a b subset_rfl
  refine (C.isCausalCurveOn_iff).2 ⟨ordConnected_Icc, hp.isLocallyLipschitzCurveOn le_rfl, ?_⟩
  obtain ⟨S, hS⟩ := hp.exists_contMDiffOn_Icc
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
    (S.finite_toSet.measure_zero volume)), ordConnected_Icc.ae_restrict_mem_interior]
    with t htS ht
  rw [interior_Icc] at ht
  obtain ⟨c, d, hac, hct, htd, hdb, hcd⟩ := hS t ht htS
  have hn : Icc c d ∈ 𝓝 t := Icc_mem_nhds hct htd
  have hv := h.velocityWithin_mem c d (hct.trans htd) (Icc_subset_Icc hac hdb) hcd t
    ⟨hct.le, htd.le⟩
  exact ⟨((hcd.contMDiffAt hn).mdifferentiableAt one_ne_zero),
    (congrArg (· ∈ C.totalSet) (velocityWithin_of_mem_nhds hn)).mp hv⟩

/-- A piecewise `C¹` curve with one-sided velocities in the cones is causal, on any interval. -/
lemma _root_.IsPiecewiseConeCurveOn.isCausalCurveOn
    (h : IsPiecewiseConeCurveOn I 1 (fun x ↦ (C.cone x : Set (TangentSpace I x))) γ s) :
    C.IsCausalCurveOn γ s :=
  isCausalCurveOn_of_forall_Icc h.ordConnected fun _ _ hab ↦
    (IsPiecewiseConeCurveOn.mono h hab ordConnected_Icc).isCausalCurveOn_Icc

section Timelike

variable [IsManifold I 1 M]

variable (C) in
/-- Timelike curves are the piecewise `C¹` curves with one-sided velocities in the timelike
cones. -/
lemma isTimelikeCurveOn_iff : C.IsTimelikeCurveOn γ s ↔
    IsPiecewiseConeCurveOn I 1 (fun x ↦ (C.timelike.cone x : Set (TangentSpace I x))) γ s :=
  Iff.rfl

/-- A timelike curve is causal for the timelike cone structure. -/
lemma IsTimelikeCurveOn.isCausalCurveOn_timelike (h : C.IsTimelikeCurveOn γ s) :
    C.timelike.IsCausalCurveOn γ s :=
  IsPiecewiseConeCurveOn.isCausalCurveOn h

/-- A timelike curve is causal, on any interval. -/
lemma IsTimelikeCurveOn.isCausalCurveOn (h : C.IsTimelikeCurveOn γ s) : C.IsCausalCurveOn γ s :=
  h.isCausalCurveOn_timelike.mono_cone C.timelike_le

/-- A timelike curve is continuous. -/
lemma IsTimelikeCurveOn.continuousOn (h : C.IsTimelikeCurveOn γ s) : ContinuousOn γ s :=
  h.isCausalCurveOn.continuousOn

lemma IsTimelikeCurveOn.mono (h : C.IsTimelikeCurveOn γ s) (hs : s' ⊆ s)
    (hs' : s'.OrdConnected) : C.IsTimelikeCurveOn γ s' :=
  IsPiecewiseConeCurveOn.mono h hs hs'

lemma IsTimelikeCurveOn.congr (h : C.IsTimelikeCurveOn γ s) (hγ : EqOn γ γ' s) :
    C.IsTimelikeCurveOn γ' s :=
  IsPiecewiseConeCurveOn.congr h hγ

/-- A timelike curve stays timelike for wider cones. -/
lemma IsTimelikeCurveOn.mono_cone {C' : ConeStructure I M} (h : C.IsTimelikeCurveOn γ s)
    (hC : C ≤ C') : C'.IsTimelikeCurveOn γ s :=
  IsPiecewiseConeCurveOn.mono_set h fun x ↦ SetLike.coe_subset_coe.2 (timelike_mono C hC x)

/-- Gluing on `[a, b] ∪ [b, c]`. -/
lemma IsTimelikeCurveOn.union_Icc (hab : C.IsTimelikeCurveOn γ (Icc a b))
    (hbc : C.IsTimelikeCurveOn γ (Icc b c)) : C.IsTimelikeCurveOn γ (Icc a c) :=
  IsPiecewiseConeCurveOn.union_Icc hab hbc le_rfl

/-- An increasing affine change of parameter keeps a curve timelike. -/
lemma IsTimelikeCurveOn.comp_mul_add_of_pos (h : C.IsTimelikeCurveOn γ s) (ha : 0 < a) (b : ℝ) :
    C.IsTimelikeCurveOn (fun t ↦ γ (a * t + b)) ((fun t ↦ a * t + b) ⁻¹' s) :=
  IsPiecewiseConeCurveOn.comp_mul_add h ha b le_rfl fun _ _ hv ↦ (C.timelike.cone _).smul_mem ha hv

/-- Reversing the parameter makes a timelike curve timelike for the reversed cones. -/
lemma IsTimelikeCurveOn.comp_neg (h : C.IsTimelikeCurveOn γ s) :
    C.reverse.IsTimelikeCurveOn (fun t ↦ γ (-t)) (Neg.neg ⁻¹' s) :=
  IsPiecewiseConeCurveOn.comp_neg h le_rfl fun _ _ hv ↦ by
    rwa [SetLike.mem_coe, reverse_timelike, mem_reverse_cone, neg_neg]

/-- Gluing at a common endpoint `b` of an interval `s` before it and an interval `t` after it. -/
lemma IsTimelikeCurveOn.union (h₁ : C.IsTimelikeCurveOn γ s) (h₂ : C.IsTimelikeCurveOn γ t)
    (hs : s ⊆ Iic b) (ht : t ⊆ Ici b) (hbs : b ∈ s) (hbt : b ∈ t) :
    C.IsTimelikeCurveOn γ (s ∪ t) :=
  IsPiecewiseConeCurveOn.union h₁ h₂ hs ht hbs hbt le_rfl

/-- Two timelike curves agreeing at a common endpoint `b` glue to a timelike curve. -/
lemma IsTimelikeCurveOn.piecewise (h₁ : C.IsTimelikeCurveOn γ s)
    (h₂ : C.IsTimelikeCurveOn γ' t) (hs : s ⊆ Iic b) (ht : t ⊆ Ici b) (hbs : b ∈ s)
    (hbt : b ∈ t) (hb : γ b = γ' b) :
    C.IsTimelikeCurveOn ((Iic b).piecewise γ γ') (s ∪ t) :=
  (h₁.congr fun _ hu ↦ (piecewise_eq_of_mem _ _ _ (hs hu)).symm).union
    (h₂.congr ((eqOn_piecewise_Iic hb).mono ht)) hs ht hbs hbt

/-- A curve that is timelike on every `[k, k + 1]`, `k : ℕ`, is timelike on `[0, ∞)`. -/
lemma IsTimelikeCurveOn.of_forall_nat (h : ∀ k : ℕ, C.IsTimelikeCurveOn γ (Icc (k : ℝ) (k + 1))) :
    C.IsTimelikeCurveOn γ (Ici 0) :=
  IsPiecewiseConeCurveOn.of_forall_nat h le_rfl

end Timelike

variable (C) in
lemma isCausalPath_iff {c : C(unitInterval, M)} :
    C.IsCausalPath c ↔ C.IsCausalCurveOn (IccExtend (zero_le_one' ℝ) c) (Icc 0 1) :=
  Iff.rfl

/-- A causal path stays causal for wider cones. -/
lemma IsCausalPath.mono_cone {C' : ConeStructure I M} {c : C(unitInterval, M)}
    (h : C.IsCausalPath c) (hC : C ≤ C') : C'.IsCausalPath c :=
  IsCausalCurveOn.mono_cone h hC

end Manifold.ConeStructure

end Curves
