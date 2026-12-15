/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.FutureCone
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Steep
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Gradient
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TimeOrientation
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Wick
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Riemannian

/-!
# Temporal functions on time-oriented manifolds

With positive timelike square the gradient itself is future timelike.

## i. Overview

This is a pointwise
duality statement, independent of the regularity of the metric. Unit steepness is a
Lorentzian normalization and does not involve an auxiliary Riemannian metric.

## ii. Key results

* `TimeOrientation.isTemporalFunction_iff` identifies cone positivity with the gradient test.
* `TimeOrientation.isUnitSteep_iff` characterizes the unit bound by proper-time speed.
* `TimeOrientation.isSteep_iff_of_wickForm` gives the sharp multiplier in every dimension.
* `TimeOrientation.isUnitSteep_iff_isSteep` identifies the normalized auxiliary metric.
* `TimeOrientation.exists_isSteep` constructs an auxiliary metric for any temporal function.
* `TimeOrientation.exists_wickMetric` gives the rotated metric with the regularity of the
  differential and the original metric.

## iii. Table of contents

- A. Temporal functions on time-oriented manifolds

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.FutureCone`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Steep`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Gradient`
-/

/-!
## A. Temporal functions on time-oriented manifolds
-/

@[expose] public section

open Set Manifold PseudoInnerProductSpace Bundle
open scoped Manifold ContDiff

namespace PseudoRiemannian.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] [IsLorentzian I M]
  (o : TimeOrientation I M) {T : M → ℝ}

/-- The strict dual of the future causal cone is the future timecone. -/
lemma mem_timecone_iff_forall_pos {x : M} {w : TangentSpace I x} :
    w ∈ o.timecone x ↔ ∀ v ∈ o.coneStructure.cone x, 0 < pseudoInner ℝ v w := by
  obtain ⟨t, ht⟩ := o.nonempty_timecone x
  have ht' := o.isTimelike_of_mem_timecone ht
  rw [o.timecone_eq_of_mem ht, mem_ofPred_eq,
    isFutureTimelike_iff_forall_inner_pos (coindex_eq_one x) ht']
  constructor
  · intro h v hv
    have hf := (o.mem_coneStructure_cone_iff ht).mp hv
    exact h v hf.1.1 hf.2.le hf.ne_zero
  · intro h v hv hv' hne
    exact h v ((o.mem_coneStructure_cone_iff ht).mpr
      ((eq_zero_or_isFutureCausal (coindex_eq_one x) ht' hv hv').resolve_left hne))

variable [FiniteDimensional ℝ E]

/-- Metric characterization of temporality in the positive-time convention. -/
lemma isTemporalFunction_iff :
    o.coneStructure.IsTemporalFunction T ↔
      ContMDiff I 𝓘(ℝ) 1 T ∧ ∀ x, gradient I T x ∈ o.timecone x := by
  simp only [ConeStructure.IsTemporalFunction, o.mem_timecone_iff_forall_pos,
    inner_gradient_right]

/-- Unit steepness normalizes the positive Lorentzian square of a temporal gradient. -/
def IsUnitSteep (T : M → ℝ) : Prop :=
  o.coneStructure.IsTemporalFunction T ∧
    ∀ x, 1 ≤ pseudoInner ℝ (gradient I T x) (gradient I T x)

/-- A temporal function is unit steep exactly when its differential dominates the
proper-time speed of every future causal vector. Test the converse on the gradient. -/
lemma isUnitSteep_iff (h : o.coneStructure.IsTemporalFunction T) :
    o.IsUnitSteep T ↔ ∀ x, ∀ v ∈ o.coneStructure.cone x,
      √(pseudoInner ℝ v v) ≤ mvfderiv I T x v := by
  have hg := (o.isTemporalFunction_iff.mp h).2
  constructor
  · intro hu x v hv
    have ht := o.isTimelike_of_mem_timecone (hg x)
    have hf := (o.mem_coneStructure_cone_iff (hg x)).mp hv
    have hcs := ht.isFutureTimelike_self.isFutureCausal.sqrt_mul_sqrt_le_inner
      (coindex_eq_one x) ht hf
    rw [inner_gradient_left T x v] at hcs
    exact (le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr (hu.2 x))).trans hcs
  · intro hu
    refine ⟨h, fun x ↦ ?_⟩
    have ht := o.isTimelike_of_mem_timecone (hg x)
    have hle := hu x _ (o.timecone_subset_coneStructure_cone x (hg x))
    rw [← inner_gradient_left, Real.sqrt_le_self_iff] at hle
    exact hle.resolve_left ht.ne'

/-- For a C¹ function it suffices to test the speed inequality on future timelike
vectors. If the differential were nonpositive on a future causal vector, adding
large multiples of it to a timelike vector would give unbounded proper-time speed
with bounded differential. -/
lemma isUnitSteep_iff_timecone (hT : ContMDiff I 𝓘(ℝ) 1 T) :
    o.IsUnitSteep T ↔ ∀ x, ∀ v ∈ o.timecone x,
      √(pseudoInner ℝ v v) ≤ mvfderiv I T x v := by
  refine ⟨fun h x v hv ↦ (o.isUnitSteep_iff h.1).mp h x v
    (o.timecone_subset_coneStructure_cone x hv), fun hb ↦ ?_⟩
  have ht : o.coneStructure.IsTemporalFunction T := by
    refine ⟨hT, fun x v hv ↦ ?_⟩
    obtain ⟨u, hu⟩ := o.nonempty_timecone x
    have hu' := o.isTimelike_of_mem_timecone hu
    have hf := (o.mem_coneStructure_cone_iff hu).mp hv
    let L := mvfderiv I T x
    let a := ((L u) ^ 2 + 1) / pseudoInner ℝ v u
    have ha : 0 < a := div_pos (by positivity) hf.2
    have he : a * pseudoInner ℝ v u = (L u) ^ 2 + 1 := div_mul_cancel₀ _ hf.2.ne'
    have hsq : (L u) ^ 2 < pseudoInner ℝ (u + a • v) (u + a • v) := by
      simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right]
      rw [real_pseudoInner_comm v u]
      have hpos : 0 < pseudoInner ℝ u u := hu'
      linarith [sq_nonneg (L u), mul_nonneg ha.le (mul_nonneg ha.le hf.1.1)]
    have hw : u + a • v ∈ o.timecone x := by
      rw [o.timecone_eq_of_mem hu]
      refine ⟨(sq_nonneg _).trans_lt hsq, ?_⟩
      rw [pseudoInner_add_left, real_pseudoInner_smul_left]
      exact add_pos hu' (mul_pos ha hf.2)
    have hlt : L u < L (u + a • v) :=
      (Real.lt_sqrt_of_sq_lt hsq).trans_le (hb x _ hw)
    rw [map_add, map_smul, smul_eq_mul, lt_add_iff_pos_right] at hlt
    exact pos_of_mul_pos_right hlt ha.le
  refine ⟨ht, fun x ↦ ?_⟩
  have hg := (o.isTemporalFunction_iff.mp ht).2 x
  have h := hb x _ hg
  rw [← inner_gradient_left, Real.sqrt_le_self_iff] at h
  exact h.resolve_left (o.isTimelike_of_mem_timecone hg).ne'

/-- The Wick length of a future causal vector is at most `√2` times its time increment. -/
lemma sqrt_wickForm_le_mvfderiv (h : o.coneStructure.IsTemporalFunction T)
    {x : M} {v : TangentSpace I x} (hv : v ∈ o.coneStructure.cone x) :
    √(wickForm (mvfderiv I T x) v v) ≤ √2 * mvfderiv I T x v := by
  have hg := (o.isTemporalFunction_iff.mp h).2 x
  have hf := (o.mem_coneStructure_cone_iff hg).mp hv
  have ht : IsTimelike (sharpL _ (mvfderiv I T x)) := o.isTimelike_of_mem_timecone hg
  simpa only [abs_of_pos (h.2 x v hv)] using sqrt_wickForm_le ht hf.1.1

section Comparison

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Exact steepness threshold for any pointwise multiple of the Wick form.
The factor may vary arbitrarily with the base point. -/
lemma isSteep_iff_of_wickForm (h : o.coneStructure.IsTemporalFunction T) {c : M → ℝ}
    (hc : ∀ x (v : TangentSpace I x), inner ℝ v v = c x * wickForm (mvfderiv I T x) v v) :
    o.coneStructure.IsSteep T ↔ ∀ x, c x ≤ if 2 ≤ Module.finrank ℝ E then 1 / 2 else 1 := by
  rw [h.isSteep_iff]
  refine forall_congr' fun x ↦ ?_
  have hg := (o.isTemporalFunction_iff.mp h).2 x
  simp only [hc, o.mem_coneStructure_cone_iff hg]
  exact mul_wickForm_le_sq_iff (coindex_eq_one x) (o.isTimelike_of_mem_timecone hg)

/-- The reflected metric divided by two has square
`dT(v)² / g(∇T,∇T) - g(v,v) / 2`. For this auxiliary metric the two steepness
conditions coincide in dimension at least two. The converse uses a null direction. -/
lemma isUnitSteep_iff_isSteep
    (hd : 2 ≤ Module.finrank ℝ E)
    (hc : ∀ x (v : TangentSpace I x), inner ℝ v v =
      (2 * pseudoInner ℝ (gradient I T x) (gradient I T x))⁻¹ * wickForm (mvfderiv I T x) v v) :
    o.IsUnitSteep T ↔ o.coneStructure.IsSteep T := by
  by_cases h : o.coneStructure.IsTemporalFunction T
  · rw [o.isSteep_iff_of_wickForm h (c := fun x ↦
      (2 * pseudoInner ℝ (gradient I T x) (gradient I T x))⁻¹) hc, ite_eq_left hd,
      IsUnitSteep, and_iff_right h]
    refine forall_congr' fun x ↦ ?_
    have hp := o.isTimelike_of_mem_timecone ((o.isTemporalFunction_iff.mp h).2 x)
    rw [inv_le_iff_one_le_mul₀ (mul_pos two_pos hp)]
    ring_nf
  · exact iff_of_false (fun hu ↦ h hu.1) (fun hs ↦ h hs.isTemporalFunction)

end Comparison

variable {n : ℕ∞ω}
  [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)]

/-- The inverse gradient square is as regular as the gradient and metric. -/
lemma contMDiff_inv_gradient_sq (h : o.coneStructure.IsTemporalFunction T)
    (hT : ContMDiff I 𝓘(ℝ) (n + 1) T) :
    ContMDiff I 𝓘(ℝ) n (fun x ↦ (pseudoInner ℝ (gradient I T x) (gradient I T x))⁻¹) :=
  (hT.gradient.pseudoInner_bundle hT.gradient).inv₀ fun x ↦
    (o.isTimelike_of_mem_timecone ((o.isTemporalFunction_iff.mp h).2 x)).ne'

/-- The Wick metric of a temporal function as a Riemannian metric on the tangent bundle.
Order zero gives the continuous metric of any temporal function for a continuous metric. -/
lemma exists_wickMetric (h : o.coneStructure.IsTemporalFunction T)
    (hT : ContMDiff I 𝓘(ℝ) (n + 1) T) :
    ∃ g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _),
      ∀ x, g.inner x = wickForm (mvfderiv I T x) := by
  have hd : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ)
        x (mvfderiv I T x)) :=
    fun x ↦ CovariantDerivative.contMDiffAt_trivial (hT x)
  exact ⟨Bundle.wickMetric hd (fun x ↦ coindex_eq_one x)
    (fun x ↦ o.isTimelike_of_mem_timecone ((o.isTemporalFunction_iff.mp h).2 x)), fun _ ↦ rfl⟩

/-- Every temporal function is steep for a Riemannian metric of the common regularity
of its differential and the Lorentzian metric. Completeness is a separate condition. -/
lemma exists_isSteep (h : o.coneStructure.IsTemporalFunction T)
    (hT : ContMDiff I 𝓘(ℝ) (n + 1) T) :
    ∃ g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _),
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      o.coneStructure.IsSteep T := by
  obtain ⟨g₀, hg⟩ := o.exists_wickMetric h hT
  let g := g₀.rescale (c := fun _ ↦ 1 / 2) contMDiff_const (fun _ ↦ by norm_num)
  refine ⟨g, ?_⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply (o.isSteep_iff_of_wickForm h (c := fun _ ↦ 1 / 2) ?_).mpr
  · intro x
    split <;> norm_num
  · intro x v
    exact congrArg (fun B ↦ 1 / 2 * B v v) (hg x)

end PseudoRiemannian.TimeOrientation
