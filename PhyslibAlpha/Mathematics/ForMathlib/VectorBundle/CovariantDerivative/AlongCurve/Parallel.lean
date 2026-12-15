/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurveWithin
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve.Transport
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackWithin.Curvature
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Exponential
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.ParameterDependence

/-!
# Parallel sections along a curve on an interval

Over a nontrivially normed field `𝕜`, a section `X` of `V` along `γ : 𝕜 → M` is *parallel within*
a parameter set `s` when it is differentiable there and its covariant derivative vanishes there
(O'Neill, Proposition 3.19, before the statement).

## i. Overview

Let `s` be a real interval and `γ` a `C¹`
curve on `s` and the connection `C⁰`, on a finite-rank `C¹` bundle over a manifold with corners.
Then every vector of `V (γ a)`, `a ∈ s`, is the value at `a` of a section parallel within `s`,
unique on `s` (O'Neill, Proposition 3.19).

In the frame at a point `p`, a section along `γ` with vanishing covariant derivative solves the
linear equation `z' = -Γ(γ') z`, whose coefficient is continuous for a `C¹` curve and a `C⁰`
connection; conversely, a section whose coordinates solve it is parallel. On the part of `s` near
a point where the frame applies, the linear solution operator `ODE.linearSolution` solves it with
any initial value and uniquely. Two parallel sections that agree at one point therefore agree on
`s`, `s` being connected. Existence on all of `s` glues these local solutions: the relation "from
`x`, every initial value is transported to `y`" holds for `x` and `y` close together, is
transitive (the pieces glue at a common end, `CovariantDerivative.IsParallelOn.piecewise`), and so
holds on all of `s`. A parallel section on `s` is then read off the compact intervals of `s`
containing the initial parameter.

* `CovariantDerivative.IsParallelOn`: a section along `γ` is parallel within `s`.
* `CovariantDerivative.parallelValues`: the subspace of values attained by parallel sections.

**Implementation notes**

O'Neill's Proposition 3.19 takes smooth curves on open intervals and the Levi-Civita connection of
the tangent bundle; here the intervals are of every kind, closed ends included, the curves `C¹`,
the connections `C⁰` on any finite-rank `C¹` bundle, and the manifold may have corners. The
interval hypothesis of uniqueness is forced: on the disconnected parameter set `{0, 1}` the
components carry independent constants
(`Counterexample.ParallelDisconnected.exists_isParallelOn_ne`). For uniqueness, a locally integrable
bound on the coefficient suffices for arbitrary sections along the curve. For existence this
bound alone fails even on the trivial line bundle
(`Counterexample.ParallelPoint.not_exists_isParallelOn`).

## ii. Key results

* `CovariantDerivative.IsParallelOn.comp_right`: reparametrization over any nontrivially normed
  field.
* `CovariantDerivative.hasDerivWithinAt_readout_of_covDerivWithin_eq_zero`,
  `CovariantDerivative.covDerivWithin_eq_zero_of_hasDerivWithinAt_readout`: parallelism in a
  frame is the linear equation `z' = -Γ(γ') z`.
* `CovariantDerivative.IsParallelOn.eqOn_of_integrableAtFilter`,
  `CovariantDerivative.IsParallelOn.eqOn_of_integrableAtFilter_norm_mul`: uniqueness under an
  integrable bound, in particular the product of the connection and velocity norms.
* `CovariantDerivative.IsParallelOn.eqOn`: uniqueness for continuous transport coefficients.
* `CovariantDerivative.exists_isParallelOn`: existence of parallel sections on an interval, with
  any initial value (O'Neill, Proposition 3.19).
* `CovariantDerivative.IsParallelOn.piecewise`: gluing at a common end.
* `CovariantDerivative.IsParallelOn.contMDiffOn_of_uniqueDiffOn`,
  `CovariantDerivative.IsParallelOn.contMDiffOn`: a section parallel for a `C^r` connection along
  a `C^(r+1)` curve is `C^(r+1)` on sets of unique differentiability and on all intervals, for
  every `r ≤ ∞`. At isolated parameters use `contMDiffWithinAt_of_not_accPt`.
* `CovariantDerivative.exists_isParallelOn_family`: parallel extensions of any family.
* `CovariantDerivative.isGeodesicOn_iff_isParallelOn_velocityWithin`: geodesics are the curves
  with parallel velocity.

## iii. Table of contents

- A. Intervals of real numbers
- B. Parallel sections
- C. Parallelism in a frame
- D. Existence and uniqueness on an interval
- E. Geodesics

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 3.19.
-/

public section

open Bundle FiberBundle Filter Set NormedSpace
open scoped Manifold ContDiff Topology

/-!
## A. Intervals of real numbers
-/

/-- Near a point `o` of an order-connected set `s ⊆ ℝ`, the interval from `o` to `y` lies in `s`
and in the preimage of a neighbourhood of `f o`, for `f` continuous within `s` at `o`. -/
lemma Set.OrdConnected.eventually_uIcc_subset_preimage {X : Type*} [TopologicalSpace X]
    {s : Set ℝ} (hs : s.OrdConnected) {o : ℝ} (ho : o ∈ s) {f : ℝ → X}
    (hf : ContinuousWithinAt f s o) {U : Set X} (hU : U ∈ 𝓝 (f o)) :
    ∀ᶠ y in 𝓝[s] o, uIcc o y ⊆ s ∩ f ⁻¹' U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (hf.preimage_mem_nhdsWithin hU)
  filter_upwards [inter_mem_nhdsWithin s (Metric.ball_mem_nhds o hε)] with y hy t ht
  have hts : t ∈ s := hs.uIcc_subset ho hy.1 ht
  have hball : uIcc o y ⊆ Metric.ball o ε := by
    rw [Real.ball_eq_Ioo]
    exact ordConnected_Ioo.uIcc_subset (by simp [hε]) (by rw [← Real.ball_eq_Ioo]; exact hy.2)
  exact ⟨hts, hsub ⟨hball ht, hts⟩⟩

/-- From a point `t` of `s ⊆ ℝ`, some `r ∈ s` above `t` makes `[t, r]` a neighbourhood of `t`
within the part of `s` above `t`. -/
lemma exists_Icc_mem_nhdsWithin_inter_Ici {s : Set ℝ} {t : ℝ} (ht : t ∈ s) :
    ∃ r ∈ s, t ≤ r ∧ Icc t r ∈ 𝓝[s ∩ Ici t] t := by
  by_cases h : ∃ r ∈ s, t < r
  · obtain ⟨r, hr, htr⟩ := h
    refine ⟨r, hr, htr.le, mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htr)) ?_⟩
    rintro u ⟨⟨-, hu⟩, hu'⟩
    exact ⟨hu, hu'.le⟩
  · push Not at h
    refine ⟨t, ht, le_rfl, mem_of_superset self_mem_nhdsWithin ?_⟩
    rintro u ⟨hus, hu⟩
    exact ⟨hu, h u hus⟩

/-- From a point `t` of `s ⊆ ℝ`, some `l ∈ s` below `t` makes `[l, t]` a neighbourhood of `t`
within the part of `s` below `t`. -/
lemma exists_Icc_mem_nhdsWithin_inter_Iic {s : Set ℝ} {t : ℝ} (ht : t ∈ s) :
    ∃ l ∈ s, l ≤ t ∧ Icc l t ∈ 𝓝[s ∩ Iic t] t := by
  by_cases h : ∃ l ∈ s, l < t
  · obtain ⟨l, hl, hlt⟩ := h
    refine ⟨l, hl, hlt.le, mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hlt)) ?_⟩
    rintro u ⟨⟨-, hu⟩, hu'⟩
    exact ⟨hu'.le, hu⟩
  · push Not at h
    refine ⟨t, ht, le_rfl, mem_of_superset self_mem_nhdsWithin ?_⟩
    rintro u ⟨hus, hu⟩
    exact ⟨h u hus, hu⟩

/-- At a parameter isolated in `s`, every curve is `C^n` within `s`. -/
lemma contMDiffWithinAt_of_not_accPt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] {f : 𝕜 → M'} {s : Set 𝕜} {t : 𝕜} {n : ℕ∞ω}
    (h : ¬AccPt t (𝓟 s)) : ContMDiffWithinAt 𝓘(𝕜) I' n f s t := by
  rw [accPt_iff_nhds] at h
  push Not at h
  obtain ⟨u, hu, hsu⟩ := h
  rw [← contMDiffWithinAt_inter hu]
  refine ContMDiffWithinAt.mono (s := {t}) ?_ fun y hy ↦ hsu y ⟨hy.2, hy.1⟩
  rw [contMDiffWithinAt_iff]
  refine ⟨continuousWithinAt_singleton, ?_⟩
  simp only [mfld_simps]
  exact contDiffWithinAt_singleton

namespace CovariantDerivative

section Algebra

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  (D : CovariantDerivative I F V) {γ : 𝕜 → M} {s L : Set 𝕜} {t : 𝕜}
  {X Y : Π t, V (γ t)}

/-!
## B. Parallel sections
-/

/-- A section `X` of `V` along `γ` is *parallel within `s`*: it is differentiable within `s`, and
its covariant derivative within `s` vanishes at every point of `s`. -/
@[expose] def IsParallelOn (γ : 𝕜 → M) (s : Set 𝕜) (X : Π t, V (γ t)) : Prop :=
  MDifferentiableOn 𝓘(𝕜) (I.prod 𝓘(𝕜, F)) (fun t ↦ (⟨γ t, X t⟩ : TotalSpace F V)) s ∧
    ∀ t ∈ s, D.covDerivWithin γ s X t = 0

/-- Parallelism consists of differentiability and vanishing covariant derivative. -/
lemma isParallelOn_iff : D.IsParallelOn γ s X ↔
    MDifferentiableOn 𝓘(𝕜) (I.prod 𝓘(𝕜, F)) (fun t ↦ (⟨γ t, X t⟩ : TotalSpace F V)) s ∧
      ∀ t ∈ s, D.covDerivWithin γ s X t = 0 :=
  Iff.rfl

variable {D}

/-- Parallel sections are differentiable along the curve. -/
lemma IsParallelOn.mdifferentiableOn (h : D.IsParallelOn γ s X) :
    MDifferentiableOn 𝓘(𝕜) (I.prod 𝓘(𝕜, F)) (fun t ↦ (⟨γ t, X t⟩ : TotalSpace F V)) s :=
  h.1

/-- A parallel section has zero covariant derivative at each parameter in the set. -/
lemma IsParallelOn.covDerivWithin_eq_zero (h : D.IsParallelOn γ s X) (ht : t ∈ s) :
    D.covDerivWithin γ s X t = 0 :=
  h.2 t ht

/-- A parallel section along `γ` is parallel within every subset of its parameter set. -/
lemma IsParallelOn.mono (h : D.IsParallelOn γ s X) (hLs : L ⊆ s) : D.IsParallelOn γ L X := by
  refine ⟨h.1.mono hLs, fun t ht ↦ ?_⟩
  by_cases hacc : AccPt t (𝓟 L)
  · rw [D.covDerivWithin_subset hLs hacc.uniqueDiffWithinAt (h.1 t (hLs ht))]
    exact h.2 t (hLs ht)
  · exact D.covDerivWithin_zero_of_not_accPt hacc

/-- Parallelism within `s` depends only on the section on `s`. -/
lemma IsParallelOn.congr (h : D.IsParallelOn γ s X) (hXY : ∀ t ∈ s, Y t = X t) :
    D.IsParallelOn γ s Y :=
  ⟨h.1.congr fun t ht ↦ by rw [hXY t ht], fun t ht ↦ by
    rw [D.covDerivWithin_congr_of_mem hXY ht]
    exact h.2 t ht⟩

/-- Sections equal on the parameter set are parallel there simultaneously. -/
lemma isParallelOn_congr (hXY : ∀ t ∈ s, Y t = X t) :
    D.IsParallelOn γ s Y ↔ D.IsParallelOn γ s X :=
  ⟨fun h ↦ h.congr fun t ht ↦ (hXY t ht).symm, fun h ↦ h.congr hXY⟩

/-- Every section is parallel on the empty set. -/
@[simp]
lemma isParallelOn_empty : D.IsParallelOn γ ∅ X :=
  ⟨fun _ ht ↦ ht.elim, fun _ ht ↦ ht.elim⟩

/-- Every section is parallel within a single parameter. -/
@[simp]
lemma isParallelOn_singleton : D.IsParallelOn γ {t} X := by
  have h : ¬AccPt t (𝓟 {t}) := by
    rw [accPt_iff_nhds]
    push Not
    exact ⟨univ, univ_mem, fun y hy ↦ hy.2⟩
  exact ⟨by rintro u rfl; exact mdifferentiableWithinAt_of_not_accPt h,
    by rintro u rfl; exact D.covDerivWithin_zero_of_not_accPt h⟩

variable (D) in
/-- The zero section along a curve differentiable within `s` is parallel within `s`. -/
lemma isParallelOn_zero (hγ : MDifferentiableOn 𝓘(𝕜) I γ s) : D.IsParallelOn γ s 0 := by
  refine ⟨fun t ht ↦ ?_, fun t _ ↦ D.covDerivWithin_zero⟩
  rw [Bundle.Trivialization.mdifferentiableWithinAt_totalSpace_iff_trivializationAt]
  exact ⟨hγ t ht, by simpa only [Pi.zero_apply, map_zero] using
    mdifferentiableWithinAt_const (c := (0 : F))⟩

/-- Sums of parallel sections are parallel. -/
lemma IsParallelOn.add (hX : D.IsParallelOn γ s X) (hY : D.IsParallelOn γ s Y) :
    D.IsParallelOn γ s (X + Y) := by
  refine ⟨fun t ht ↦ (hX.1 t ht).add_section_along (hY.1 t ht), fun t ht ↦ ?_⟩
  by_cases hacc : AccPt t (𝓟 s)
  · rw [D.covDerivWithin_add hacc.uniqueDiffWithinAt (hX.1 t ht) (hY.1 t ht), hX.2 t ht,
      hY.2 t ht, add_zero]
  · exact D.covDerivWithin_zero_of_not_accPt hacc

/-- Negatives of parallel sections are parallel. -/
lemma IsParallelOn.neg (hX : D.IsParallelOn γ s X) : D.IsParallelOn γ s (-X) := by
  refine ⟨fun t ht ↦ (hX.1 t ht).neg_section_along, fun t ht ↦ ?_⟩
  by_cases hacc : AccPt t (𝓟 s)
  · rw [D.covDerivWithin_neg hacc.uniqueDiffWithinAt, hX.2 t ht, neg_zero]
  · exact D.covDerivWithin_zero_of_not_accPt hacc

/-- Differences of parallel sections are parallel. -/
lemma IsParallelOn.sub (hX : D.IsParallelOn γ s X) (hY : D.IsParallelOn γ s Y) :
    D.IsParallelOn γ s (X - Y) := by
  refine ⟨fun t ht ↦ (hX.1 t ht).sub_section_along (hY.1 t ht), fun t ht ↦ ?_⟩
  by_cases hacc : AccPt t (𝓟 s)
  · rw [D.covDerivWithin_sub hacc.uniqueDiffWithinAt (hX.1 t ht) (hY.1 t ht), hX.2 t ht,
      hY.2 t ht, sub_zero]
  · exact D.covDerivWithin_zero_of_not_accPt hacc

/-- Constant multiples of parallel sections are parallel. -/
lemma IsParallelOn.const_smul (hX : D.IsParallelOn γ s X) (r : 𝕜) :
    D.IsParallelOn γ s (r • X) := by
  refine ⟨fun t ht ↦ (mdifferentiableWithinAt_const (c := r)).smul_section_along (hX.1 t ht),
    fun t ht ↦ ?_⟩
  by_cases hacc : AccPt t (𝓟 s)
  · exact (D.covDerivWithin_const_smul r hacc.uniqueDiffWithinAt (hX.1 t ht)).trans
      (by rw [hX.2 t ht, smul_zero])
  · exact D.covDerivWithin_zero_of_not_accPt hacc

variable (D) in
/-- The subspace of the fibre at `γ t` consisting of values of sections parallel within `s`. -/
@[expose] def parallelValues (hγ : MDifferentiableOn 𝓘(𝕜) I γ s) (t : 𝕜) :
    Submodule 𝕜 (V (γ t)) where
  carrier := {v | ∃ X : Π u, V (γ u), D.IsParallelOn γ s X ∧ X t = v}
  zero_mem' := ⟨0, D.isParallelOn_zero hγ, rfl⟩
  add_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨_, hX.add hY, rfl⟩
  smul_mem' := by
    rintro r _ ⟨X, hX, rfl⟩
    exact ⟨_, hX.const_smul r, rfl⟩

/-- **Reparametrization of parallel sections**: along `γ ∘ φ`, for `φ` differentiable within
`s'` and mapping `s'` into `s`, the section `X ∘ φ` is parallel within `s'` when `X` is parallel
within `s`. No monotonicity or regularity of `φ` beyond differentiability is asked. -/
lemma IsParallelOn.comp_right {φ : 𝕜 → 𝕜} {s' : Set 𝕜} (hX : D.IsParallelOn γ s X)
    (hφ : DifferentiableOn 𝕜 φ s') (hφs : MapsTo φ s' s) :
    D.IsParallelOn (γ ∘ φ) s' (fun u ↦ X (φ u)) := by
  refine ⟨fun t ht ↦ (hX.1 (φ t) (hφs ht)).comp t
    (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr (hφ t ht)) hφs.subset_preimage,
    fun t ht ↦ ?_⟩
  by_cases hacc : AccPt t (𝓟 s')
  · rw [D.covDerivWithin_comp_right hacc.uniqueDiffWithinAt (hφ t ht) hφs (hX.1 (φ t) (hφs ht)),
      hX.2 (φ t) (hφs ht), smul_zero]
  · exact D.covDerivWithin_zero_of_not_accPt hacc

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {D : CovariantDerivative I F V} {γ : ℝ → M} {s L : Set ℝ} {t a b c : ℝ}
  {X Y : Π t, V (γ t)}

/-!
## C. Parallelism in a frame
-/

section Frame

variable [FiniteDimensional ℝ F] [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] {p : M}

variable (D) in
/-- **Parallelism in a frame.** In the chart and frame at `p`, a section along `γ` with vanishing
covariant derivative within `L` solves the transport equation `z' = -Γ(γ') z` within `L`, the
velocity read within any `s ⊇ L` along which `γ` is differentiable. -/
lemma hasDerivWithinAt_readout_of_covDerivWithin_eq_zero (hLs : L ⊆ s)
    (hp : γ t ∈ (chartAt H p).source) (hpV : γ t ∈ (trivializationAt F V p).baseSet)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ s t)
    (hX : MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun u ↦ (⟨γ u, X u⟩ : TotalSpace F V)) L t)
    (h0 : D.covDerivWithin γ L X t = 0) :
    HasDerivWithinAt (fun u ↦ (trivializationAt F V p).continuousLinearMapAt ℝ (γ u) (X u))
      (-D.connectionCoeff p (extChartAt I p (γ t))
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ t)
          (mfderivWithin 𝓘(ℝ) I γ s t (1 : ℝ)))
        ((trivializationAt F V p).continuousLinearMapAt ℝ (γ t) (X t))) L t := by
  by_cases hacc : AccPt t (𝓟 L)
  · have hu := hacc.uniqueDiffWithinAt
    have hv : mfderivWithin 𝓘(ℝ) I γ L t ((fromTangentSpace (𝕜 := ℝ) t).symm 1) =
        mfderivWithin 𝓘(ℝ) I γ s t (1 : ℝ) := by
      rw [mfderivWithin_subset hLs hu.uniqueMDiffWithinAt hγ]
      rfl
    have hR := D.continuousLinearMapAt_pullbackWithin_eq_connectionCoeff hp hpV
      hu.uniqueMDiffWithinAt hX ((fromTangentSpace (𝕜 := ℝ) t).symm 1)
    rw [← covDerivWithin_def, h0, map_zero, hv, mvfderivWithin_eq_fderivWithin,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hR
    exact (mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      (Bundle.Trivialization.mdifferentiableWithinAt_continuousLinearMapAt _ hpV
        hX)).hasDerivWithinAt.congr_deriv (eq_neg_of_add_eq_zero_left hR.symm)
  · exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (.of_not_accPt hacc)

variable (D) in
/-- **Parallelism in a frame, converse.** In the chart and frame at `p`, a section along `γ`
whose coordinates solve the transport equation `z' = -Γ(γ') z` within `L` is differentiable
within `L`, with vanishing covariant derivative within `L`. -/
lemma covDerivWithin_eq_zero_of_hasDerivWithinAt_readout (hLs : L ⊆ s)
    (hp : γ t ∈ (chartAt H p).source) (hpV : γ t ∈ (trivializationAt F V p).baseSet)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ s t)
    (h : HasDerivWithinAt (fun u ↦ (trivializationAt F V p).continuousLinearMapAt ℝ (γ u) (X u))
      (-D.connectionCoeff p (extChartAt I p (γ t))
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ t)
          (mfderivWithin 𝓘(ℝ) I γ s t (1 : ℝ)))
        ((trivializationAt F V p).continuousLinearMapAt ℝ (γ t) (X t))) L t) :
    MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun u ↦ (⟨γ u, X u⟩ : TotalSpace F V)) L t ∧ D.covDerivWithin γ L X t = 0 := by
  by_cases hacc : AccPt t (𝓟 L)
  · have hu := hacc.uniqueDiffWithinAt
    have hγL := hγ.mono hLs
    set e := trivializationAt F V p
    have hX : MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
        (fun u ↦ (⟨γ u, X u⟩ : TotalSpace F V)) L t := by
      rw [Bundle.Trivialization.mdifferentiableWithinAt_totalSpace_iff I e _ (e.mem_source.mpr hpV)]
      refine ⟨hγL, (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr
        h.differentiableWithinAt).congr_of_eventuallyEq ?_
          (e.continuousLinearMapAt_apply_of_mem ℝ hpV (X t)).symm⟩
      filter_upwards [hγL.continuousWithinAt.preimage_mem_nhdsWithin
        (e.open_baseSet.mem_nhds hpV)] with u hu'
      exact (e.continuousLinearMapAt_apply_of_mem ℝ hu' (X u)).symm
    have hv : mfderivWithin 𝓘(ℝ) I γ L t ((fromTangentSpace (𝕜 := ℝ) t).symm 1) =
        mfderivWithin 𝓘(ℝ) I γ s t (1 : ℝ) := by
      rw [mfderivWithin_subset hLs hu.uniqueMDiffWithinAt hγ]
      rfl
    have hR := D.continuousLinearMapAt_pullbackWithin_eq_connectionCoeff hp hpV
      hu.uniqueMDiffWithinAt hX ((fromTangentSpace (𝕜 := ℝ) t).symm 1)
    rw [← covDerivWithin_def, hv, mvfderivWithin_eq_fderivWithin,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,
      h.hasFDerivWithinAt.fderivWithin hu, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      neg_add_cancel] at hR
    refine ⟨hX, ?_⟩
    rw [← e.symmL_continuousLinearMapAt (R := ℝ) hpV (D.covDerivWithin γ L X t), hR, map_zero]
  · exact ⟨mdifferentiableWithinAt_of_not_accPt hacc, D.covDerivWithin_zero_of_not_accPt hacc⟩

/-- **Parallelism is decided on two sides.** If `X` agrees with a section parallel within `L₁`
on `L₁` and with one parallel within `L₂` on `L₂`, where `L₁ ∪ L₂` is a neighbourhood of
`t ∈ L₁ ∩ L₂` within `S`, then `X` is differentiable within `S` at `t`, with vanishing covariant
derivative within `S` there. -/
lemma covDerivWithin_eq_zero_of_isParallelOn_union {S L₁ L₂ : Set ℝ} {Y₁ Y₂ : Π t, V (γ t)}
    (hL₁ : L₁ ⊆ S) (hL₂ : L₂ ⊆ S) (ht₁ : t ∈ L₁) (ht₂ : t ∈ L₂) (hL : L₁ ∪ L₂ ∈ 𝓝[S] t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ S t)
    (hY₁ : D.IsParallelOn γ L₁ Y₁) (hY₂ : D.IsParallelOn γ L₂ Y₂)
    (h₁ : ∀ u ∈ L₁, X u = Y₁ u) (h₂ : ∀ u ∈ L₂, X u = Y₂ u) :
    MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun u ↦ (⟨γ u, X u⟩ : TotalSpace F V)) S t ∧ D.covDerivWithin γ S X t = 0 := by
  have hp := mem_chart_source H (γ t)
  have hpV := mem_baseSet_trivializationAt F V (γ t)
  have hd {L : Set ℝ} {Y : Π t, V (γ t)} (hLS : L ⊆ S) (htL : t ∈ L)
      (hY : D.IsParallelOn γ L Y) (hXY : ∀ u ∈ L, X u = Y u) :
      HasDerivWithinAt
        (fun u ↦ (trivializationAt F V (γ t)).continuousLinearMapAt ℝ (γ u) (X u))
        (-D.connectionCoeff (γ t) (extChartAt I (γ t) (γ t))
          ((trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt ℝ (γ t)
            (mfderivWithin 𝓘(ℝ) I γ S t (1 : ℝ)))
          ((trivializationAt F V (γ t)).continuousLinearMapAt ℝ (γ t) (X t))) L t := by
    have h := D.hasDerivWithinAt_readout_of_covDerivWithin_eq_zero hLS hp hpV hγ (hY.1 t htL)
      (hY.2 t htL)
    rw [← hXY t htL] at h
    exact h.congr (fun u hu ↦ by rw [hXY u hu]) (by rw [hXY t htL])
  exact D.covDerivWithin_eq_zero_of_hasDerivWithinAt_readout subset_rfl hp hpV hγ
    (((hd hL₁ ht₁ hY₁ h₁).union (hd hL₂ ht₂ hY₂ h₂)).mono_of_mem_nhdsWithin hL)

/-- **Gluing parallel sections** at a common end: sections parallel within `[a, b]` and within
`[b, c]` that agree at `b` give a section parallel within `[a, c]`. -/
lemma IsParallelOn.piecewise (hX : D.IsParallelOn γ (Icc a b) X)
    (hY : D.IsParallelOn γ (Icc b c) Y) (hb : X b = Y b) (hab : a ≤ b) (hbc : b ≤ c)
    (hγ : MDifferentiableOn 𝓘(ℝ) I γ (Icc a c)) :
    D.IsParallelOn γ (Icc a c) (fun t ↦ if t ≤ b then X t else Y t) := by
  have hX' : ∀ u ∈ Icc a b, (if u ≤ b then X u else Y u) = X u := fun u hu ↦ ite_eq_left hu.2
  have hY' : ∀ u ∈ Icc b c, (if u ≤ b then X u else Y u) = Y u := fun u hu ↦ by
    by_cases h : u ≤ b
    · rw [ite_eq_left h, le_antisymm h hu.1]
      exact hb
    · exact ite_eq_right h
  have hac : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc
  have hbc' : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab
  have key (t : ℝ) (ht : t ∈ Icc a c) : MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun u ↦ (⟨γ u, if u ≤ b then X u else Y u⟩ : TotalSpace F V)) (Icc a c) t ∧
        D.covDerivWithin γ (Icc a c) (fun u ↦ if u ≤ b then X u else Y u) t = 0 := by
    rcases lt_trichotomy t b with htb | rfl | htb
    · exact covDerivWithin_eq_zero_of_isParallelOn_union hac hac ⟨ht.1, htb.le⟩ ⟨ht.1, htb.le⟩
        (mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htb))
          fun u hu ↦ Or.inl ⟨hu.1.1, hu.2.le⟩) (hγ t ht) hX hX hX' hX'
    · exact covDerivWithin_eq_zero_of_isParallelOn_union hac hbc' ⟨ht.1, le_rfl⟩ ⟨le_rfl, ht.2⟩
        (mem_of_superset self_mem_nhdsWithin fun u hu ↦ (le_total u t).imp
          (fun h ↦ ⟨hu.1, h⟩) fun h ↦ ⟨h, hu.2⟩) (hγ t ht) hX hY hX' hY'
    · exact covDerivWithin_eq_zero_of_isParallelOn_union hbc' hbc' ⟨htb.le, ht.2⟩ ⟨htb.le, ht.2⟩
        (mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds htb))
          fun u hu ↦ Or.inl ⟨hu.2.le, hu.1.2⟩) (hγ t ht) hY hY hY' hY'
  exact ⟨fun t ht ↦ (key t ht).1, fun t ht ↦ (key t ht).2⟩

end Frame

/-!
## D. Existence and uniqueness on an interval
-/

section Uniqueness

open MeasureTheory

variable [FiniteDimensional ℝ F] [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]

/-- Parallel sections agreeing at one parameter agree on the whole interval if the coefficient
of the transport equation admits a locally integrable majorant. The bound is needed only almost
everywhere in the interior, but its integral must be finite near included endpoints too.
Differentiability of the curve follows from differentiability of the lifted sections. -/
lemma IsParallelOn.eqOn_of_integrableAtFilter (hX : D.IsParallelOn γ s X)
    (hY : D.IsParallelOn γ s Y) (hs : s.OrdConnected)
    (hcoeff : ∀ o ∈ s, ∃ k : ℝ → ℝ, IntegrableAtFilter k (𝓝[s] o) volume ∧
      ∀ᶠ t in 𝓝[interior s] o ⊓ ae volume, ‖D.connectionCoeff (γ o) (extChartAt I (γ o) (γ t))
        ((trivializationAt E (TangentSpace I) (γ o)).continuousLinearMapAt ℝ (γ t)
          (mfderivWithin 𝓘(ℝ) I γ s t (1 : ℝ)))‖ ≤ k t)
    (ha : a ∈ s) (h : X a = Y a) : ∀ t ∈ s, X t = Y t := by
  have hγ : MDifferentiableOn 𝓘(ℝ) I γ s := fun t ht ↦
    ((mdifferentiableWithinAt_totalSpace ..).mp (hX.1 t ht)).1
  have hZ := hX.sub hY
  intro b hb
  refine (hs.isPreconnected.induction₂ (fun x y ↦ X x = Y x ↔ X y = Y y) ?_
    (fun _ _ _ _ _ _ ↦ Iff.trans) (fun _ _ _ _ ↦ Iff.symm) ha hb).mp h
  intro o ho
  let e := trivializationAt F V (γ o)
  let eT := trivializationAt E (TangentSpace I) (γ o)
  let A (t : ℝ) := D.connectionCoeff (γ o) (extChartAt I (γ o) (γ t))
    (eT.continuousLinearMapAt ℝ (γ t) (mfderivWithin 𝓘(ℝ) I γ s t (1 : ℝ)))
  let z (t : ℝ) := e.continuousLinearMapAt ℝ (γ t) ((X - Y) t)
  obtain ⟨k, ⟨j, hj, hjk⟩, hk⟩ := hcoeff o ho
  obtain ⟨n, hn, m, hm, hnm⟩ := mem_inf_iff_superset.mp hk
  obtain ⟨w, hw, hkw⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  obtain ⟨u, hu, hju⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hj
  filter_upwards [hs.eventually_uIcc_subset_preimage ho (hγ o ho).continuousWithinAt
    (((chartAt H (γ o)).open_source.inter e.open_baseSet).mem_nhds
      ⟨mem_chart_source H (γ o), mem_baseSet_trivializationAt F V (γ o)⟩),
    hs.eventually_uIcc_subset_preimage ho continuousWithinAt_id (inter_mem hu hw)]
    with y hy hy'
  have hder (t : ℝ) (ht : t ∈ uIcc o y) : HasDerivWithinAt z (-(A t (z t))) (uIcc o y) t :=
    (D.hasDerivWithinAt_readout_of_covDerivWithin_eq_zero subset_rfl (hy ht).2.1 (hy ht).2.2
      (hγ t (hy ht).1) (hZ.1 t (hy ht).1) (hZ.2 t (hy ht).1)).mono fun _ ht ↦ (hy ht).1
  have hi : Ioo (min o y) (max o y) ⊆ interior s :=
    interior_maximal (Ioo_subset_Icc_self.trans fun _ ht ↦ (hy ht).1) isOpen_Ioo
  have hki : IntervalIntegrable k volume (min o y) (max o y) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le min_le_max).mpr
      (hjk.mono_set fun _ ht ↦ hju ⟨(hy' ht).2.1, (hy ht).1⟩)
  have hgrowth : ∀ᵐ t, t ∈ Ioo (min o y) (max o y) → ‖deriv z t‖ ≤ k t * ‖z t‖ := by
    filter_upwards [hm] with t htm ht
    have ht' := Ioo_subset_Icc_self ht
    have hnorm : ‖A t‖ ≤ k t := hnm ⟨hkw ⟨(hy' ht').2.2, hi ht⟩, htm⟩
    rw [((hder t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv, norm_neg]
    exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  have hequiv (t : ℝ) (ht : t ∈ uIcc o y) : z t = 0 ↔ X t = Y t := by
    have hinj := Function.LeftInverse.injective (g := e.symmL ℝ (γ t))
      fun v ↦ e.symmL_continuousLinearMapAt (hy ht).2.2 v
    simp only [z, Pi.sub_apply, map_sub, sub_eq_zero, hinj.eq_iff]
  have hends := eq_zero_iff_of_norm_deriv_le_mul_of_intervalIntegrable min_le_max
    (fun t ht ↦ (hder t ht).continuousWithinAt)
    (fun t ht ↦ (hder t (Ioo_subset_Icc_self ht)).differentiableWithinAt.mono Ioo_subset_Icc_self)
    hki hgrowth
  rw [← hequiv o left_mem_uIcc, ← hequiv y right_mem_uIcc]
  rcases le_total o y with h | h
  · simpa [min_eq_left h, max_eq_right h] using hends
  · simpa [min_eq_right h, max_eq_left h] using hends.symm

/-- Local integrability of the product of the connection and velocity norms suffices for
uniqueness of parallel sections. Both norms are taken in the frame centred at `γ o`. -/
lemma IsParallelOn.eqOn_of_integrableAtFilter_norm_mul (hX : D.IsParallelOn γ s X)
    (hY : D.IsParallelOn γ s Y) (hs : s.OrdConnected)
    (hcoeff : ∀ o ∈ s, IntegrableAtFilter (fun t ↦
      ‖D.connectionCoeff (γ o) (extChartAt I (γ o) (γ t))‖ *
        ‖(trivializationAt E (TangentSpace I) (γ o)).continuousLinearMapAt ℝ (γ t)
          (mfderivWithin 𝓘(ℝ) I γ s t (1 : ℝ))‖) (𝓝[s] o) volume)
    (ha : a ∈ s) (h : X a = Y a) : ∀ t ∈ s, X t = Y t :=
  hX.eqOn_of_integrableAtFilter hY hs (fun o ho ↦ ⟨_, hcoeff o ho,
    .of_forall fun _ ↦ ContinuousLinearMap.le_opNorm _ _⟩) ha h

end Uniqueness

section Interval

variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 F V I] [ContMDiffCovariantDerivative D 0]

/-- Near every point `o` of an interval `s` along which `γ` is `C¹`, the coefficient `-Γ(γ')` of
the transport equation in the frame at `γ o` is continuous on the interval from `o` to `y`, and
the frame applies there. -/
lemma eventually_continuousOn_transportCoeff (hs : s.OrdConnected)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ s) {o : ℝ} (ho : o ∈ s) :
    ∀ᶠ y in 𝓝[s] o, uIcc o y ⊆ s ∩ γ ⁻¹' ((chartAt H (γ o)).source ∩
        (trivializationAt F V (γ o)).baseSet) ∧
      ContinuousOn (fun t ↦ -D.connectionCoeff (γ o) (extChartAt I (γ o) (γ t))
        ((trivializationAt E (TangentSpace I) (γ o)).continuousLinearMapAt ℝ (γ t)
          (mfderivWithin 𝓘(ℝ) I γ s t (1 : ℝ)))) (uIcc o y) := by
  filter_upwards [hs.eventually_uIcc_subset_preimage ho (hγ o ho).continuousWithinAt
    (((chartAt H (γ o)).open_source.inter (trivializationAt F V (γ o)).open_baseSet).mem_nhds
      ⟨mem_chart_source H (γ o), mem_baseSet_trivializationAt F V (γ o)⟩)] with y hy
  refine ⟨hy, ?_⟩
  rcases s.subsingleton_or_nontrivial with hss | hsn
  · exact (hss.anti fun t ht ↦ (hy ht).1).continuousOn _
  · have hu := hs.uniqueDiffOn hsn
    intro t ht
    have hv := ((hγ t (hy ht).1).velocityWithin (m := 0) (by norm_num) (hy ht).1
      hu).continuousWithinAt
    exact ((D.continuousWithinAt_connectionCoeff_apply
      (v := fun t ↦ mfderivWithin 𝓘(ℝ) I γ s t (1 : ℝ)) (hy ht).2.1 (hy ht).2.2 hv).mono
      fun u hu' ↦ (hy hu').1).neg

/-- **Uniqueness of parallel sections** on an interval (O'Neill, Proposition 3.19): two sections
parallel within an interval `s`, along a curve `C¹` on `s`, for a `C⁰` connection, that agree at
one point of `s` agree on `s`. -/
lemma IsParallelOn.eqOn (hX : D.IsParallelOn γ s X) (hY : D.IsParallelOn γ s Y)
    (hs : s.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ s) (ha : a ∈ s) (h : X a = Y a) :
    ∀ t ∈ s, X t = Y t := by
  rcases s.subsingleton_or_nontrivial with hss | hsn
  · intro t ht
    rwa [hss ht ha]
  refine hX.eqOn_of_integrableAtFilter hY hs ?_ ha h
  intro o ho
  have hv := ((hγ o ho).velocityWithin (m := 0) (by norm_num) ho
    (hs.uniqueDiffOn hsn)).continuousWithinAt
  have hc := D.continuousWithinAt_connectionCoeff_apply (mem_chart_source H (γ o))
    (mem_baseSet_trivializationAt F V (γ o)) hv
  obtain ⟨K, hK⟩ := hc.norm.tendsto.isBoundedUnder_le
  exact ⟨fun _ ↦ K, MeasureTheory.locallyIntegrableOn_const K o ho,
    hK.filter_mono (inf_le_left.trans (nhdsWithin_mono o interior_subset))⟩

/-- Near every point `o` of an interval `s` along which `γ` is `C¹`, every vector at any point
`c` of the interval from `o` to `y` is the value at `c` of a section parallel within that
interval. -/
lemma eventually_exists_isParallelOn_uIcc (hs : s.OrdConnected)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ s) {o : ℝ} (ho : o ∈ s) :
    ∀ᶠ y in 𝓝[s] o, ∀ c ∈ uIcc o y, ∀ w : V (γ c),
      ∃ X : Π t, V (γ t), D.IsParallelOn γ (uIcc o y) X ∧ X c = w := by
  filter_upwards [D.eventually_continuousOn_transportCoeff hs hγ ho] with y ⟨hy, hA⟩ c hc w
  set e := trivializationAt F V (γ o)
  obtain ⟨z, hzc, hz⟩ := ODE.exists_hasDerivWithinAt_Icc hA hc
    (e.continuousLinearMapAt ℝ (γ c) w)
  have hread : ∀ u ∈ uIcc o y, e.continuousLinearMapAt ℝ (γ u) (e.symmL ℝ (γ u) (z u)) = z u :=
    fun u hu ↦ e.continuousLinearMapAt_symmL (hy hu).2.2 (z u)
  refine ⟨fun t ↦ e.symmL ℝ (γ t) (z t), ?_,
    (congrArg (e.symmL ℝ (γ c)) hzc).trans (e.symmL_continuousLinearMapAt (hy hc).2.2 w)⟩
  have key (t : ℝ) (ht : t ∈ uIcc o y) := D.covDerivWithin_eq_zero_of_hasDerivWithinAt_readout
    (X := fun t ↦ e.symmL ℝ (γ t) (z t)) (fun u hu ↦ (hy hu).1) (hy ht).2.1 (hy ht).2.2
    ((hγ t (hy ht).1).mdifferentiableWithinAt one_ne_zero)
    (((hz t ht).congr hread (hread t ht)).congr_deriv (by rw [hread t ht]; rfl))
  exact ⟨fun t ht ↦ (key t ht).1, fun t ht ↦ (key t ht).2⟩

/-- Along a curve `C¹` on an interval `s`, for a `C⁰` connection, every vector at any `x ∈ s` is
the value at `x` of a section parallel within the interval from `x` to any `y ∈ s`. -/
lemma exists_isParallelOn_uIcc (hs : s.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ s)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (w : V (γ x)) :
    ∃ X : Π t, V (γ t), D.IsParallelOn γ (uIcc x y) X ∧ X x = w := by
  have hγd {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : MDifferentiableOn 𝓘(ℝ) I γ (uIcc x y) :=
    (hγ.mono (hs.uIcc_subset hx hy)).mdifferentiableOn one_ne_zero
  refine hs.isPreconnected.induction₂'
    (fun x y ↦ ∀ w : V (γ x), ∃ X : Π t, V (γ t), D.IsParallelOn γ (uIcc x y) X ∧ X x = w)
    (fun o ho ↦ ?_) (fun x y z hx hy hz hxy hyz w ↦ ?_) hx hy w
  · filter_upwards [D.eventually_exists_isParallelOn_uIcc hs hγ ho] with y hy
    exact ⟨hy o left_mem_uIcc, fun w ↦ uIcc_comm o y ▸ hy y right_mem_uIcc w⟩
  obtain ⟨X, hX, hXw⟩ := hxy w
  obtain ⟨Y, hY, hYX⟩ := hyz (X y)
  have hbet : y ∈ uIcc x z ∨ z ∈ uIcc x y ∨ x ∈ uIcc y z := by
    simp only [mem_uIcc]
    rcases le_total x y with h₁ | h₁ <;> rcases le_total y z with h₂ | h₂ <;>
      rcases le_total x z with h₃ | h₃ <;> tauto
  rcases hbet with hm | hm | hm
  · rcases le_total x z with hxz | hzx
    · have hm' : y ∈ Icc x z := uIcc_of_le hxz ▸ hm
      have hxy' : x ≤ y := hm'.1
      have hyz' : y ≤ z := hm'.2
      rw [uIcc_of_le hxy'] at hX
      rw [uIcc_of_le hyz'] at hY
      refine ⟨_, (uIcc_of_le hxz).symm ▸ hX.piecewise hY hYX.symm hxy' hyz'
        ((uIcc_of_le hxz) ▸ hγd hx hz), ?_⟩
      simp only [ite_eq_left hxy', hXw]
    · have hm' : y ∈ Icc z x := uIcc_of_ge hzx ▸ hm
      have hyx' : y ≤ x := hm'.2
      have hzy' : z ≤ y := hm'.1
      rw [uIcc_of_ge hyx'] at hX
      rw [uIcc_of_ge hzy'] at hY
      refine ⟨_, (uIcc_of_ge hzx).symm ▸ hY.piecewise hX hYX hzy' hyx'
        ((uIcc_of_ge hzx) ▸ hγd hx hz), ?_⟩
      by_cases h : x ≤ y
      · obtain rfl := le_antisymm h hyx'
        simp only [le_refl, ite_eq_left, hYX, hXw]
      · simp only [ite_eq_right h, hXw]
  · exact ⟨X, hX.mono (uIcc_subset_uIcc_left hm), hXw⟩
  · refine ⟨Y, hY.mono (uIcc_subset_uIcc_right hm), ?_⟩
    have hsub : uIcc x y ⊆ uIcc y z := uIcc_comm x y ▸ uIcc_subset_uIcc_left hm
    rw [← hXw]
    exact ((hY.mono hsub).eqOn hX ordConnected_uIcc
      (hγ.mono ((hs.uIcc_subset hx hy))) right_mem_uIcc hYX x left_mem_uIcc)

/-- Along a curve `C¹` on an interval `s`, for a `C⁰` connection, every vector at a point `c` of
a compact interval `[l, r] ⊆ s` is the value at `c` of a section parallel within `[l, r]`. -/
lemma exists_isParallelOn_Icc (hs : s.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ s)
    {l r : ℝ} (hl : l ∈ s) (hr : r ∈ s) (hc : c ∈ Icc l r) (w : V (γ c)) :
    ∃ X : Π t, V (γ t), D.IsParallelOn γ (Icc l r) X ∧ X c = w := by
  have hcs : c ∈ s := hs.out hl hr hc
  obtain ⟨X₁, hX₁, hX₁w⟩ := D.exists_isParallelOn_uIcc hs hγ hcs hl w
  obtain ⟨X₂, hX₂, hX₂w⟩ := D.exists_isParallelOn_uIcc hs hγ hcs hr w
  rw [uIcc_of_ge hc.1] at hX₁
  rw [uIcc_of_le hc.2] at hX₂
  exact ⟨_, hX₁.piecewise hX₂ (hX₁w.trans hX₂w.symm) hc.1 hc.2
    ((hγ.mono (hs.out hl hr)).mdifferentiableOn one_ne_zero), by simp only [le_refl, ite_eq_left,
      hX₁w]⟩

/-- **Existence of parallel sections** on an interval (O'Neill, Proposition 3.19): along a curve
`C¹` on an interval `s`, for a `C⁰` connection on a finite-rank `C¹` bundle, every vector at
`a ∈ s` is the value at `a` of a section parallel within `s`. -/
lemma exists_isParallelOn (hs : s.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ s) (ha : a ∈ s)
    (v : V (γ a)) : ∃ X : Π t, V (γ t), D.IsParallelOn γ s X ∧ X a = v := by
  choose Z hZ hZa using fun (t : s) ↦ D.exists_isParallelOn_uIcc hs hγ ha t.2 v
  classical
  let X : Π t, V (γ t) := fun t ↦ if ht : t ∈ s then Z ⟨t, ht⟩ t else 0
  have hXa : X a = v := by
    simp only [X, dite_eq_left ha]
    exact hZa ⟨a, ha⟩
  -- `X` agrees with every section parallel within an interval of `s` through `a` with value `v`
  have hagree {l r : ℝ} {Y : Π t, V (γ t)} (hl : l ∈ s) (hr : r ∈ s)
      (hY : D.IsParallelOn γ (Icc l r) Y) (hal : a ∈ Icc l r) (hYa : Y a = v) :
      ∀ t ∈ Icc l r, X t = Y t := by
    intro t ht
    have hts : t ∈ s := hs.out hl hr ht
    have hsub : uIcc a t ⊆ Icc l r := ordConnected_Icc.uIcc_subset hal ht
    simp only [X, dite_eq_left hts]
    exact (hZ ⟨t, hts⟩).eqOn (hY.mono hsub) ordConnected_uIcc
      (hγ.mono (hsub.trans (hs.out hl hr))) left_mem_uIcc ((hZa ⟨t, hts⟩).trans hYa.symm) t
      right_mem_uIcc
  refine ⟨X, ?_, hXa⟩
  have key (t : ℝ) (ht : t ∈ s) : MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun u ↦ (⟨γ u, X u⟩ : TotalSpace F V)) s t ∧ D.covDerivWithin γ s X t = 0 := by
    obtain ⟨r, hr, htr, hrn⟩ := exists_Icc_mem_nhdsWithin_inter_Ici ht
    obtain ⟨l, hl, hlt, hln⟩ := exists_Icc_mem_nhdsWithin_inter_Iic ht
    have hl' : min a l ∈ s := by rcases min_choice a l with h | h <;> rw [h] <;> assumption
    have hr' : max a r ∈ s := by rcases max_choice a r with h | h <;> rw [h] <;> assumption
    obtain ⟨Y, hY, hYa⟩ := D.exists_isParallelOn_Icc hs hγ hl' hr'
      ⟨min_le_left a l, le_max_left a r⟩ v
    have hsub : Icc l r ⊆ Icc (min a l) (max a r) :=
      Icc_subset_Icc (min_le_right a l) (le_max_right a r)
    have hXY := hagree hl' hr' hY ⟨min_le_left a l, le_max_left a r⟩ hYa
    have hS : Icc l t ∪ Icc t r ∈ 𝓝[s] t := by
      have hs' : s = s ∩ Iic t ∪ s ∩ Ici t := by
        rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ]
      rw [hs', nhdsWithin_union]
      exact ⟨mem_of_superset hln subset_union_left, mem_of_superset hrn subset_union_right⟩
    exact covDerivWithin_eq_zero_of_isParallelOn_union (hs.out hl ht) (hs.out ht hr)
      ⟨hlt, le_rfl⟩ ⟨le_rfl, htr⟩ hS ((hγ t ht).mdifferentiableWithinAt one_ne_zero)
      (hY.mono ((Icc_subset_Icc_right htr).trans hsub))
      (hY.mono ((Icc_subset_Icc_left hlt).trans hsub))
      (fun u hu ↦ hXY u (hsub ⟨hu.1, hu.2.trans htr⟩))
      (fun u hu ↦ hXY u (hsub ⟨hlt.trans hu.1, hu.2⟩))
  exact ⟨fun t ht ↦ (key t ht).1, fun t ht ↦ (key t ht).2⟩

/-- **Parallel extensions of a family**: along a curve `C¹` on an interval, for a `C⁰`
connection, every family of vectors at `a ∈ s` extends to a family of sections parallel within
`s` (O'Neill, Corollary 3.46, for any indexed family). -/
lemma exists_isParallelOn_family (hs : s.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ s)
    (ha : a ∈ s) {ι : Type*} (v : ι → V (γ a)) :
    ∃ X : ι → Π t, V (γ t), (∀ i, D.IsParallelOn γ s (X i)) ∧ ∀ i, X i a = v i :=
  ⟨fun i ↦ (D.exists_isParallelOn hs hγ ha (v i)).choose,
    fun i ↦ (D.exists_isParallelOn hs hγ ha (v i)).choose_spec.1,
    fun i ↦ (D.exists_isParallelOn hs hγ ha (v i)).choose_spec.2⟩

end Interval

section Regularity

variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]

/-- **Regularity on sets of unique differentiability.** Along a `C^(r+1)` curve, parallel
sections for a `C^r` connection are `C^(r+1)` on any parameter set of unique differentiability.
The set may be disconnected and need not contain any interval. -/
lemma IsParallelOn.contMDiffOn_of_uniqueDiffOn {r : ℕ∞}
    [IsManifold I 1 M] [IsManifold I (r + 1) M]
    [ContMDiffVectorBundle (r + 1) F V I] [ContMDiffCovariantDerivative D r]
    (hX : D.IsParallelOn γ s X) (hu : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ) I (r + 1) γ s) :
    ContMDiffOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F)) (r + 1) (fun t ↦ (⟨γ t, X t⟩ : TotalSpace F V)) s := by
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := (r : ℕ∞ω) + 1) le_add_self
  have : IsManifold I r M := .of_le (n := (r : ℕ∞ω) + 1) le_self_add
  have : ContMDiffVectorBundle r E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro t₀ ht₀
  set p := γ t₀
  set e := trivializationAt F V p
  set eT := trivializationAt E (TangentSpace I) p
  have hp : p ∈ (chartAt H p).source ∩ e.baseSet :=
    ⟨mem_chart_source H p, mem_baseSet_trivializationAt F V p⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ((hγ t₀ ht₀).continuousWithinAt
    |>.preimage_mem_nhdsWithin (((chartAt H p).open_source.inter e.open_baseSet).mem_nhds hp))
  set W := s ∩ Metric.ball t₀ ε
  have hW : UniqueDiffOn ℝ W := hu.inter Metric.isOpen_ball
  have hWs : W ⊆ s := inter_subset_left
  have hWU (t : ℝ) (ht : t ∈ W) : γ t ∈ (chartAt H p).source ∩ e.baseSet := hsub ⟨ht.2, ht.1⟩
  rw [← contMDiffWithinAt_inter (Metric.ball_mem_nhds t₀ hε)]
  -- the coefficient of the transport equation in the frame at `p` is `C^r` on `W`
  have hA : ContDiffOn ℝ r (fun t ↦ -D.connectionCoeff p (extChartAt I p (γ t))
      (eT.continuousLinearMapAt ℝ (γ t) (mfderivWithin 𝓘(ℝ) I γ s t (1 : ℝ)))) W := by
    intro t ht
    have hts := hWs ht
    have hx : γ t ∈ (extChartAt I p).source := by rw [extChartAt_source]; exact (hWU t ht).1
    have hφγ : ContDiffWithinAt ℝ r (fun u ↦ extChartAt I p (γ u)) W t :=
      contMDiffWithinAt_iff_contDiffWithinAt.mp ((((contMDiffOn_extChartAt (n := r)).contMDiffAt
        ((chartAt H p).open_source.mem_nhds (hWU t ht).1)).comp_contMDiffWithinAt t
          (((hγ t hts).of_le le_self_add).mono hWs)))
    have hmaps : MapsTo (fun u ↦ extChartAt I p (γ u)) W ((extChartAt I p).target ∩
        (extChartAt I p).symm ⁻¹' e.baseSet) := fun u hu' ↦ by
      have hx' : γ u ∈ (extChartAt I p).source := by
        rw [extChartAt_source]; exact (hWU u hu').1
      exact ⟨(extChartAt I p).map_source hx', by
        rw [mem_preimage, (extChartAt I p).left_inv hx']; exact (hWU u hu').2⟩
    have hΓ := ((D.contDiffOn_connectionCoeff (n := r) (by exact_mod_cast le_top) p)
      (extChartAt I p (γ t)) (hmaps ht)).comp t hφγ hmaps
    have hv := ((hγ t hts).velocityWithin le_rfl hts hu)
    have hT : ContDiffWithinAt ℝ r
        (fun u ↦ eT.continuousLinearMapAt ℝ (γ u) (mfderivWithin 𝓘(ℝ) I γ s u (1 : ℝ))) W t := by
      have hT' := ((eT.contMDiffWithinAt_iff (eT.mem_source.mpr (by simpa [eT] using
        (hWU t ht).1))).mp hv).2.mono hWs
      refine contMDiffWithinAt_iff_contDiffWithinAt.mp (hT'.congr_of_eventuallyEq ?_ ?_)
      · filter_upwards [((hγ t hts).continuousWithinAt.mono hWs).preimage_mem_nhdsWithin
          (eT.open_baseSet.mem_nhds (by simpa [eT] using (hWU t ht).1))] with u hu'
        exact eT.continuousLinearMapAt_apply_of_mem ℝ hu' _
      · exact eT.continuousLinearMapAt_apply_of_mem ℝ (by simpa [eT] using (hWU t ht).1) _
    exact (hΓ.clm_apply hT).neg
  -- so the coordinates of `X` in the frame at `p` are `C^(r+1)` on `W`
  have hz := ODE.contDiffOn_add_one_of_hasDerivWithinAt hW hA fun t ht ↦
    (D.hasDerivWithinAt_readout_of_covDerivWithin_eq_zero subset_rfl (hWU t ht).1 (hWU t ht).2
      (((hγ t (hWs ht)).mdifferentiableWithinAt (by simp))) (hX.1 t (hWs ht))
      (hX.2 t (hWs ht))).mono hWs
  refine (e.contMDiffWithinAt_iff (e.mem_source.mpr hp.2)).mpr ⟨(hγ t₀ ht₀).mono hWs, ?_⟩
  have hzt := (hz t₀ ⟨ht₀, Metric.mem_ball_self hε⟩).of_le (n := (r : ℕ∞ω) + 1) le_rfl
  refine (contMDiffWithinAt_iff_contDiffWithinAt.mpr hzt).congr_of_eventuallyEq ?_
    (e.continuousLinearMapAt_apply_of_mem ℝ hp.2 _).symm
  filter_upwards [self_mem_nhdsWithin] with u hu'
  exact (e.continuousLinearMapAt_apply_of_mem ℝ (hWU u hu').2 _).symm

/-- **Regularity of parallel sections**: along a curve `C^(r+1)` on an interval `s`, a section
parallel within `s` for a `C^r` connection, on a `C^(r+1)` bundle over a `C^(r+1)` manifold with
corners, is `C^(r+1)` on `s`, for every `r ≤ ∞`. The binder `IsManifold I 1 M`, implied by the
`C^(r+1)` one, is the class argument of `ContMDiffCovariantDerivative`. -/
lemma IsParallelOn.contMDiffOn {r : ℕ∞} [IsManifold I 1 M] [IsManifold I (r + 1) M]
    [ContMDiffVectorBundle (r + 1) F V I] [ContMDiffCovariantDerivative D r]
    (hX : D.IsParallelOn γ s X) (hs : s.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ) I (r + 1) γ s) :
    ContMDiffOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F)) (r + 1) (fun t ↦ (⟨γ t, X t⟩ : TotalSpace F V)) s := by
  rcases s.subsingleton_or_nontrivial with hss | hsn
  · intro t ht
    apply contMDiffWithinAt_of_not_accPt
    rw [accPt_iff_nhds]
    push Not
    exact ⟨univ, univ_mem, fun y hy ↦ hss hy.2 ht⟩
  · exact hX.contMDiffOn_of_uniqueDiffOn (hs.uniqueDiffOn hsn) hγ

end Regularity

/-!
## E. Geodesics
-/

section Geodesic

variable [IsManifold I 1 M] {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- **Geodesics are the curves with parallel velocity** within `s` (O'Neill, Chapter 3,
"Geodesics"). -/
lemma isGeodesicOn_iff_isParallelOn_velocityWithin :
    cov.IsGeodesicOn γ s ↔ cov.IsParallelOn γ s (fun t ↦ (velocityWithin I γ s t).2) :=
  isGeodesicOn_iff_accelerationWithin_eq_zero

/-- The velocity within `s` of a geodesic within `s` is parallel within `s`. -/
lemma IsGeodesicOn.isParallelOn_velocityWithin (h : cov.IsGeodesicOn γ s) :
    cov.IsParallelOn γ s (fun t ↦ (velocityWithin I γ s t).2) :=
  isGeodesicOn_iff_isParallelOn_velocityWithin.mp h

end Geodesic

end CovariantDerivative
