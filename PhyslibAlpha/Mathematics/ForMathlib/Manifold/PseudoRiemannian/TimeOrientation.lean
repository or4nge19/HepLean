/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Causal
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.LocalTime
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Map
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.PushUp
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.TimelikeField
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Minkowski
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Isometry

/-!
# Time orientations and their cone structures

A *time orientation* of a pseudo-Riemannian manifold (O'Neill, Chapter 5, before Lemma 5.32) assigns
to every point `x` a timecone of `T_xM`, given near every point by the timecones of a continuous
timelike vector field: near `x₀` there is a continuous timelike `T` with
`timecone x = {v | v timelike, ⟪v, T x⟫ > 0}`. Two time orientations are equal when their timecones
are (`TimeOrientation.ext`): the cones are the data, not a representing field and not a quotient.
A continuous timelike vector field defines one (`TimeOrientation.ofField`), and reversing the
timecones gives the opposite one (`-o`).

## i. Overview

On a Lorentzian manifold the future causal vectors `{v | ∃ t ∈ timecone x, v causal, ⟪v, t⟫ > 0}`
form a blunt convex cone at every point (O'Neill, Lemma 5.29), so a time orientation is a cone
structure (`TimeOrientation.coneStructure`), and all of the causality theory of the cone structure
engine applies to it. For a continuous metric this cone structure is continuous
(`TimeOrientation.isContinuous_coneStructure`): its cone bundle with the zero section is closed,
and its timelike vectors, the interior of the cone bundle in `TM`, are exactly the timecones
(`TimeOrientation.timelike_coneStructure`), the interiors of the causal cones. Two time orientations
of a preconnected Lorentzian manifold with a continuous metric agree or are opposite
(`TimeOrientation.eq_or_eq_neg`), so a connected time-orientable Lorentzian manifold has exactly two
(`TimeOrientation.card_eq_two`). The timecones are the timelike cones of the cone structure, so
on a paracompact Hausdorff `C^{n+1}` manifold bump functions glue local fields
(`ConeStructure.exists_contMDiffSection_mem_timelike`): every time orientation of a continuous
metric is that of a `C^n` timelike vector field (`TimeOrientation.exists_eq_ofField`, O'Neill,
Lemma 5.32).

* `PseudoRiemannian.TimeOrientation I M`: timecones locally represented by continuous timelike
  fields.
* `PseudoRiemannian.IsTimeOrientable I M`: a time orientation exists.
* `PseudoRiemannian.TimeOrientation.ofField`: the time orientation of a continuous timelike field.
* `PseudoRiemannian.TimeOrientation.coneStructure`: the future causal cones, a cone structure.

**Conventions**

The signature is `(+, -, …, -)`: timelike vectors have `0 < ⟪v, v⟫`. O'Neill uses `(-, +, …, +)`;
his statements transfer to these by `g ↦ -g`.

## ii. Key results

* `TimeOrientation.timecone_eq_of_mem`: a timecone is the timecone of each of its vectors.
* `TimeOrientation.mem_coneStructure_cone_iff`: the cone at `x` is the future causal cone of any
  vector of the timecone.
* `TimeOrientation.coneStructure_neg`: the opposite orientation has the reversed cone structure.
* `TimeOrientation.isClosedConeBundle_coneStructure`, `TimeOrientation.isContinuous_coneStructure`:
  the cone structure of a time orientation of a `C⁰` metric is closed and continuous, hence proper.
* `TimeOrientation.timelike_coneStructure`, `TimeOrientation.interior_coneStructure_cone`: its
  timelike vectors are the timecones, which are the interiors of the causal cones.
* `TimeOrientation.eq_or_eq_neg`, `TimeOrientation.card_eq_two`: on a connected manifold there are
  exactly two time orientations, if any.
* `TimeOrientation.exists_eq_ofField`, `PseudoRiemannian.isTimeOrientable_iff`: a time orientation
  of a `C^{n+1}` manifold is that of a `C^n` timelike vector field; time-orientable iff such a field
  exists (O'Neill, Lemma 5.32).
* `ConeStructure.CausalLE.eq_or_isFutureCausal_sub`, `ConeStructure.ChronoLT.isFutureTimelike_sub`:
  under a map into a Lorentz vector space that is future causal (timelike) on the cones, `J`
  (`I`) lies in the ambient future cone (timecone).

Beats O'Neill (smooth metrics, smooth fields) by allowing a continuous metric and continuous
representing fields, while still producing a `C^n` timelike field on a `C^{n+1}` manifold
(Lemma 5.32 for a `C⁰` metric), and TauCeti's time orientations (a quotient of fields, with no
cone structure) by equality of cones and a cone structure carrying the whole causal engine.

## iii. Table of contents

- A. Time orientations and their cone structures
- B. Reversal
- C. The cone structure
- D. Regularity of the cone structure
- E. Causal relations in a Lorentz vector space
- F. Lorentz vector spaces

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 5 (timecones, Lemma 5.29, time orientations before Lemma 5.32) and Chapter 14, p. 402.
-/

/-!
## A. Time orientations and their cone structures
-/

@[expose] public section

open Set Filter Bundle PseudoInnerProductSpace Manifold
open scoped Topology Manifold ContDiff

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

variable (I M) in
/-- A *time orientation* (O'Neill, Ch. 5, before Lemma 5.32): a timecone at every point, given near
every point by the timecones of a continuous timelike vector field. The notion is Lorentzian: in
other signatures the structure may be inhabited, but its cones are not those of the metric (on the
Euclidean plane the constant fields `e₁` and `e₂` give two different half-planes), so every theorem
about time orientations as cones assumes `[IsLorentzian I M]`. -/
@[ext]
structure TimeOrientation where
  /-- The future timecone at `x`. -/
  timecone : ∀ x : M, Set (TangentSpace I x)
  /-- Near every point the timecones are those of a continuous timelike vector field. -/
  exists_local : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ T : Π x : M, TangentSpace I x,
    ContinuousOn (fun x ↦ (⟨x, T x⟩ : TangentBundle I M)) U ∧
      ∀ x ∈ U, IsTimelike (T x) ∧ timecone x = {v | IsFutureTimelike (T x) v}

variable (I M) in
/-- A manifold is *time-orientable* if it has a time orientation (O'Neill, Lemma 5.32). -/
def IsTimeOrientable : Prop := Nonempty (TimeOrientation I M)

namespace TimeOrientation

variable (o o' : TimeOrientation I M) {x : M} {t v : TangentSpace I x}

/-- The time orientation of a continuous timelike vector field. -/
def ofField (T : Π x : M, TangentSpace I x)
    (hT : Continuous fun x ↦ (⟨x, T x⟩ : TangentBundle I M)) (hTt : ∀ x, IsTimelike (T x)) :
    TimeOrientation I M where
  timecone x := {v | IsFutureTimelike (T x) v}
  exists_local _ := ⟨univ, univ_mem, T, hT.continuousOn, fun x _ ↦ ⟨hTt x, rfl⟩⟩

@[simp]
lemma mem_ofField_timecone {T : Π x : M, TangentSpace I x}
    {hT : Continuous fun x ↦ (⟨x, T x⟩ : TangentBundle I M)} {hTt : ∀ x, IsTimelike (T x)} :
    v ∈ (ofField T hT hTt).timecone x ↔ IsFutureTimelike (T x) v :=
  Iff.rfl

/-- Every vector of a timecone is timelike. -/
lemma isTimelike_of_mem_timecone (h : v ∈ o.timecone x) : IsTimelike v := by
  obtain ⟨U, hU, T, -, hT⟩ := o.exists_local x
  rw [(hT x (mem_of_mem_nhds hU)).2] at h
  exact h.1

/-- The timecones are nonempty. -/
lemma nonempty_timecone (x : M) : (o.timecone x).Nonempty := by
  obtain ⟨U, hU, T, -, hT⟩ := o.exists_local x
  rw [(hT x (mem_of_mem_nhds hU)).2]
  exact ⟨T x, (hT x (mem_of_mem_nhds hU)).1.isFutureTimelike_self⟩

/-- On a Lorentzian manifold a timecone is the timecone of each of its vectors. -/
lemma timecone_eq_of_mem [IsLorentzian I M] (ht : t ∈ o.timecone x) :
    o.timecone x = {v | IsFutureTimelike t v} := by
  obtain ⟨U, hU, T, -, hT⟩ := o.exists_local x
  obtain ⟨hTx, hcone⟩ := hT x (mem_of_mem_nhds hU)
  rw [hcone] at ht ⊢
  ext v
  exact isFutureTimelike_congr (coindex_eq_one x) hTx.isCausal ht

/-!
## B. Reversal
-/

/-- The opposite time orientation: the negated timecones. -/
instance : Neg (TimeOrientation I M) where
  neg o :=
    { timecone x := {v | -v ∈ o.timecone x}
      exists_local x₀ := by
        obtain ⟨U, hU, T, hT, hTU⟩ := o.exists_local x₀
        refine ⟨U, hU, fun x ↦ -T x, TangentBundle.continuous_fiberNeg.comp_continuousOn hT,
          fun x hx ↦ ⟨isTimelike_neg_iff.2 (hTU x hx).1, ?_⟩⟩
        rw [(hTU x hx).2]
        ext v
        simp [IsFutureTimelike, IsTimelike, pseudoInner_neg_left, pseudoInner_neg_right] }

@[simp]
lemma mem_neg_timecone : v ∈ (-o).timecone x ↔ -v ∈ o.timecone x :=
  Iff.rfl

/-- Reversal is an involution. -/
instance : InvolutiveNeg (TimeOrientation I M) where
  neg_neg o := by
    ext x v
    simp

/-- On a nonempty manifold a time orientation is not its opposite. -/
lemma neg_ne [Nonempty M] : -o ≠ o := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨t, ht⟩ := o.nonempty_timecone x
  have ht' : t ∈ (-o).timecone x := by rwa [h]
  rw [mem_neg_timecone] at ht'
  obtain ⟨U, hU, T, -, hT⟩ := o.exists_local x
  rw [(hT x (mem_of_mem_nhds hU)).2] at ht ht'
  have h₁ := ht.2
  have h₂ := ht'.2
  rw [pseudoInner_neg_left] at h₂
  linarith

@[simp]
lemma neg_ofField {T : Π x : M, TangentSpace I x}
    {hT : Continuous fun x ↦ (⟨x, T x⟩ : TangentBundle I M)} {hTt : ∀ x, IsTimelike (T x)} :
    -ofField T hT hTt = ofField (fun x ↦ -T x)
      (TangentBundle.continuous_fiberNeg.comp hT) fun x ↦ isTimelike_neg_iff.2 (hTt x) := by
  ext x v
  simp [IsFutureTimelike, IsTimelike, pseudoInner_neg_left, pseudoInner_neg_right]

/-!
## C. The cone structure
-/

section Cone

variable [IsLorentzian I M]

/-- The future causal cones of a time orientation of a Lorentzian manifold, a cone structure: at
`x`, the causal vectors pairing positively with a vector of the timecone (O'Neill, Lemma 5.29). -/
def coneStructure : ConeStructure I M where
  cone x :=
    { carrier := {v | ∃ t ∈ o.timecone x, IsFutureCausal t v}
      smul_mem' := fun _ hc _ ⟨t, ht, hv⟩ ↦ ⟨t, ht, hv.smul hc⟩
      add_mem' := fun _ ⟨t, ht, hv⟩ _ ⟨_, ht', hw⟩ ↦ ⟨t, ht,
        hv.add (coindex_eq_one x) (o.isTimelike_of_mem_timecone ht)
          ((isFutureCausal_congr (coindex_eq_one x) (o.isTimelike_of_mem_timecone ht)
            ((o.timecone_eq_of_mem ht ▸ ht' :))).2 hw)⟩ }
  blunt _ := fun ⟨_, _, h⟩ ↦ h.ne_zero rfl

lemma mem_coneStructure_cone : v ∈ o.coneStructure.cone x ↔ ∃ t ∈ o.timecone x,
    IsFutureCausal t v :=
  Iff.rfl

/-- The cone at `x` is the future causal cone of any vector of the timecone. -/
lemma mem_coneStructure_cone_iff (ht : t ∈ o.timecone x) :
    v ∈ o.coneStructure.cone x ↔ IsFutureCausal t v := by
  refine ⟨fun ⟨t', ht', hv⟩ ↦ ?_, fun hv ↦ ⟨t, ht, hv⟩⟩
  have htt' : IsFutureTimelike t t' := by
    rw [o.timecone_eq_of_mem ht] at ht'
    exact ht'
  exact (isFutureCausal_congr (coindex_eq_one x) (o.isTimelike_of_mem_timecone ht) htt').2 hv

@[simp]
lemma mem_coneStructure_ofField_cone {T : Π x : M, TangentSpace I x}
    {hT : Continuous fun x ↦ (⟨x, T x⟩ : TangentBundle I M)} {hTt : ∀ x, IsTimelike (T x)} :
    v ∈ (ofField T hT hTt).coneStructure.cone x ↔ IsFutureCausal (T x) v :=
  (ofField T hT hTt).mem_coneStructure_cone_iff (hTt x).isFutureTimelike_self

/-- The timecone lies in the causal cone. -/
lemma timecone_subset_coneStructure_cone (x : M) :
    o.timecone x ⊆ (o.coneStructure.cone x : Set (TangentSpace I x)) := fun _ hv ↦
  (o.mem_coneStructure_cone_iff hv).2
    (o.isTimelike_of_mem_timecone hv).isFutureTimelike_self.isFutureCausal

/-- The opposite orientation has the reversed cone structure. -/
@[simp]
lemma coneStructure_neg : (-o).coneStructure = o.coneStructure.reverse := by
  ext x v
  rw [ConeStructure.mem_reverse_cone, mem_coneStructure_cone, mem_coneStructure_cone]
  refine ⟨fun ⟨t, ht, hv⟩ ↦ ⟨-t, ht, ?_⟩, fun ⟨t, ht, hv⟩ ↦ ⟨-t, by simpa using ht, ?_⟩⟩ <;>
    simpa [IsFutureCausal, IsCausal, pseudoInner_neg_left, pseudoInner_neg_right] using hv

/-- The interior of a causal cone lies in the timecone: a future null vector `v` is the limit of
`v - ε t` for `t` in the timecone, which is spacelike for small `ε > 0`. -/
lemma interior_coneStructure_cone_subset (x : M) :
    interior (o.coneStructure.cone x : Set (TangentSpace I x)) ⊆ o.timecone x := by
  intro v hv
  obtain ⟨t, ht⟩ := o.nonempty_timecone x
  have htt := o.isTimelike_of_mem_timecone ht
  have hvc : IsFutureCausal t v := (o.mem_coneStructure_cone_iff ht).1 (interior_subset hv)
  rw [o.timecone_eq_of_mem ht]
  refine ⟨?_, hvc.2⟩
  by_contra hnull
  have h0 : pseudoInner ℝ v v = 0 := le_antisymm (not_lt.1 hnull) hvc.1.1
  have hlim : Tendsto (fun ε : ℝ ↦ v - ε • t) (𝓝[>] 0) (𝓝 v) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (Continuous.tendsto' (by fun_prop) 0 v (by simp))
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * pseudoInner ℝ t t < 2 * pseudoInner ℝ v t := by
    have hc : Tendsto (fun ε : ℝ ↦ ε * pseudoInner ℝ t t) (𝓝[>] 0) (𝓝 0) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (Continuous.tendsto' (by fun_prop) 0 0 (by simp))
    exact hc.eventually (gt_mem_nhds (by linarith [hvc.2]))
  obtain ⟨ε, ⟨hεv, hεs⟩, hε⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.1 hv)).and hsmall
    |>.and self_mem_nhdsWithin).exists
  have hε' : (0 : ℝ) < ε := hε
  have hc := ((o.mem_coneStructure_cone_iff ht).1 hεv).1.1
  have e : pseudoInner ℝ (v - ε • t) (v - ε • t) =
      ε * (ε * pseudoInner ℝ t t - 2 * pseudoInner ℝ v t) := by
    simp only [pseudoInner_sub_left, pseudoInner_sub_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, h0, real_pseudoInner_comm t v]
    ring
  rw [e] at hc
  nlinarith

/-- The two timecones at a point are equal exactly when vectors of them pair positively. -/
lemma timecone_eq_iff_pos (ht : t ∈ o.timecone x) {t' : TangentSpace I x}
    (ht' : t' ∈ o'.timecone x) : o'.timecone x = o.timecone x ↔ 0 < pseudoInner ℝ t' t := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, o.timecone_eq_of_mem ht] at ht'
    exact ht'.2
  · have htt' : IsFutureTimelike t t' := ⟨o'.isTimelike_of_mem_timecone ht', h⟩
    rw [o.timecone_eq_of_mem ht, o'.timecone_eq_of_mem ht']
    ext v
    exact (isFutureTimelike_congr (coindex_eq_one x) (o.isTimelike_of_mem_timecone ht).isCausal
      htt').symm

/-- The timecone of `o'` at a point is the opposite of that of `o` exactly when vectors of them
pair negatively. -/
lemma timecone_eq_neg_iff_neg (ht : t ∈ o.timecone x) {t' : TangentSpace I x}
    (ht' : t' ∈ o'.timecone x) : o'.timecone x = (-o).timecone x ↔ pseudoInner ℝ t' t < 0 := by
  rw [(-o).timecone_eq_iff_pos o' (t := -t) (by simpa using ht) ht', pseudoInner_neg_right,
    neg_pos]

/-- At every point two time orientations select the same or opposite timecones. -/
lemma timecone_eq_or_eq_neg (x : M) :
    o'.timecone x = o.timecone x ∨ o'.timecone x = (-o).timecone x := by
  obtain ⟨t, ht⟩ := o.nonempty_timecone x
  obtain ⟨t', ht'⟩ := o'.nonempty_timecone x
  rw [o.timecone_eq_iff_pos o' ht ht', o.timecone_eq_neg_iff_neg o' ht ht']
  exact (((o'.isTimelike_of_mem_timecone ht').inner_ne_zero (coindex_eq_one x)
    (o.isTimelike_of_mem_timecone ht).isCausal).lt_or_gt).symm

/-- **Isometries preserving one timecone preserve the causal cones and the timecones**: if the
differential at `x` is isometric and maps one future timelike vector to a future timelike vector,
it maps the causal cone and the timecone at `x` exactly onto those at the image. -/
lemma mfderiv_mem_coneStructure_cone_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    [∀ y : M', PseudoInnerProductSpace ℝ (TangentSpace I' y)] [IsLorentzian I' M']
    (o' : TimeOrientation I' M') {φ : M → M'}
    (hφ : IsIsometricAt I I' φ x) (ht : t ∈ o.timecone x)
    (ht' : mfderiv I I' φ x t ∈ o'.timecone (φ x)) :
    (mfderiv I I' φ x v ∈ o'.coneStructure.cone (φ x) ↔ v ∈ o.coneStructure.cone x) ∧
      (mfderiv I I' φ x v ∈ o'.timecone (φ x) ↔ v ∈ o.timecone x) := by
  rw [o'.mem_coneStructure_cone_iff ht', o.mem_coneStructure_cone_iff ht,
    o'.timecone_eq_of_mem ht', o.timecone_eq_of_mem ht]
  simp only [mem_ofPred_eq, IsFutureCausal, IsFutureTimelike, IsCausal, IsTimelike,
    isIsometricAt_iff.1 hφ]
  refine ⟨⟨fun ⟨⟨h₁, _⟩, h₂⟩ ↦ ⟨⟨h₁, fun h0 ↦ ?_⟩, h₂⟩, fun ⟨⟨h₁, _⟩, h₂⟩ ↦
    ⟨⟨h₁, fun h0 ↦ ?_⟩, h₂⟩⟩, trivial⟩
  · rw [h0, pseudoInner_zero_left] at h₂
    exact lt_irrefl _ h₂
  · have h := hφ v t
    rw [h0, pseudoInner_zero_left] at h
    linarith

/-- On a Lorentzian manifold the timecones are convex. -/
lemma convex_timecone (x : M) : Convex ℝ (o.timecone x) := by
  obtain ⟨t, ht⟩ := o.nonempty_timecone x
  rw [o.timecone_eq_of_mem ht]
  intro v hv w hw a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    subst hab
    simpa using hw
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero] at hab
    subst hab
    simpa using hv
  exact IsFutureTimelike.add (coindex_eq_one x) (o.isTimelike_of_mem_timecone ht)
    (IsFutureTimelike.smul hv ha) (IsFutureTimelike.smul hw hb)

end Cone

/-!
## D. Regularity of the cone structure
-/

section Regularity

variable [IsLorentzian I M] [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]

omit [IsLorentzian I M] in
/-- For a continuous metric, `⟪v, v⟫` is continuous on the tangent bundle. -/
lemma _root_.PseudoRiemannian.continuous_pseudoInner_self_tangentBundle :
    Continuous fun p : TangentBundle I M ↦ pseudoInner ℝ p.2 p.2 :=
  (ContMDiff.pseudoInner_bundle (IB := I) (n := 0) (b := fun p : TangentBundle I M ↦ p.1)
    (v := fun p ↦ p.2) (w := fun p ↦ p.2) contMDiff_id contMDiff_id).continuous

omit [IsLorentzian I M] in
/-- For a continuous metric and a field `T` continuous on `U`, `⟪v, T⟫` is continuous over `U`. -/
lemma _root_.PseudoRiemannian.continuousOn_pseudoInner_tangentBundle
    {T : Π x : M, TangentSpace I x} {U : Set M}
    (hT : ContinuousOn (fun x ↦ (⟨x, T x⟩ : TangentBundle I M)) U) :
    ContinuousOn (fun p : TangentBundle I M ↦ pseudoInner ℝ p.2 (T p.1))
      (π E (TangentSpace I) ⁻¹' U) :=
  (ContMDiffOn.pseudoInner_bundle (IB := I) (n := 0) (b := fun p : TangentBundle I M ↦ p.1)
    (v := fun p ↦ p.2) (w := fun p ↦ T p.1) contMDiffOn_id (contMDiffOn_zero_iff.2
      (hT.comp (FiberBundle.continuous_proj E (TangentSpace I)).continuousOn
        (mapsTo_preimage _ _)))).continuousOn

/-- A continuous family of nonzero causal tangent vectors on a preconnected set
cannot reverse time orientation. The base point of the vectors may vary. -/
lemma mem_cone_iff_of_isPreconnected {α : Type*} [TopologicalSpace α]
    {s : Set α} {X : α → TangentBundle I M} (hs : IsPreconnected s)
    (hX : ContinuousOn X s) (hv : ∀ t ∈ s, IsCausal (X t).2)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) :
    (X a).2 ∈ o.coneStructure.cone (X a).proj ↔ (X b).2 ∈ o.coneStructure.cone (X b).proj := by
  let P (t : α) := (X t).2 ∈ o.coneStructure.cone (X t).proj
  refine hs.induction₂ (fun t u ↦ P t ↔ P u) ?_
    (fun _ _ _ _ _ _ h h' ↦ h.trans h') (fun _ _ _ _ h ↦ h.symm) ha hb
  intro t ht
  obtain ⟨U, hU, T, hT, hTU⟩ := o.exists_local (X t).proj
  let F := fun z : TangentBundle I M ↦ pseudoInner ℝ z.2 (T z.proj)
  have hn := (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.preimage_mem_nhds hU
  have hc : ContinuousAt F (X t) := (continuousOn_pseudoInner_tangentBundle hT).continuousAt hn
  have hne : F (X t) ≠ 0 := by
    unfold F
    rw [real_pseudoInner_comm]
    exact (hTU _ (mem_of_mem_nhds hU)).1.inner_ne_zero (coindex_eq_one _) (hv t ht)
  have he (u : α) (hu : u ∈ s) (hu' : (X u).proj ∈ U) : P u ↔ 0 < F (X u) := by
    have h : T (X u).proj ∈ o.timecone (X u).proj := by
      rw [(hTU _ hu').2]
      exact (hTU _ hu').1.isFutureTimelike_self
    exact (o.mem_coneStructure_cone_iff h).trans (and_iff_right (hv u hu))
  have hs' : ∀ᶠ z in 𝓝 (X t), 0 < F (X t) ↔ 0 < F z := by
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with z hz
      exact iff_of_false h.not_gt (not_lt.mpr (le_of_lt hz))
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with z hz
      exact iff_of_true h hz
  filter_upwards [(hX t ht).eventually hs', (hX t ht).preimage_mem_nhdsWithin hn,
    self_mem_nhdsWithin] with u hu hu' hus
  exact (he t ht (mem_of_mem_nhds hU)).trans (hu.trans (he u hus hu').symm)

omit [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)] in
/-- Over the domain `U` of a representing field `T`, the cone bundle with the zero section is cut
out by `⟪v, v⟫ ≥ 0` and `⟪v, T⟫ ≥ 0`. -/
lemma mem_totalSet_union_iff {U : Set M} {T : Π x : M, TangentSpace I x}
    (hTU : ∀ x ∈ U, IsTimelike (T x) ∧ o.timecone x = {v | IsFutureTimelike (T x) v})
    {p : TangentBundle I M} (hp : p.1 ∈ U) :
    p ∈ o.coneStructure.totalSet ∪ {v | v.2 = 0} ↔
      0 ≤ pseudoInner ℝ p.2 p.2 ∧ 0 ≤ pseudoInner ℝ p.2 (T p.1) := by
  have hT : T p.1 ∈ o.timecone p.1 := by
    rw [(hTU _ hp).2]
    exact (hTU _ hp).1.isFutureTimelike_self
  rw [mem_union, ConeStructure.mem_totalSet, o.mem_coneStructure_cone_iff hT, mem_ofPred_eq]
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rintro (h | h)
    · exact ⟨h.1.1, h.2.le⟩
    · simp [h]
  · by_cases h0 : p.2 = 0
    · exact .inr h0
    · refine .inl ⟨⟨h₁, h0⟩, h₂.lt_of_ne ?_⟩
      rw [real_pseudoInner_comm]
      exact ((hTU _ hp).1.inner_ne_zero (coindex_eq_one p.1) ⟨h₁, h0⟩).symm

/-- **The cone structure of a time orientation of a `C⁰` metric is closed**: its cone bundle with
the zero section is closed in `TM` (Minguzzi's upper semicontinuity). -/
lemma isClosedConeBundle_coneStructure : o.coneStructure.IsClosedConeBundle := by
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  obtain ⟨U, hU, T, hT, hTU⟩ := o.exists_local p.1
  have hN : π E (TangentSpace I) ⁻¹' U ∈ 𝓝 p :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.preimage_mem_nhds hU
  have key : ∀ f : TangentBundle I M → ℝ, ContinuousAt f p →
      (∀ q ∈ o.coneStructure.totalSet ∪ {v | v.2 = 0}, q.1 ∈ U → 0 ≤ f q) → 0 ≤ f p := by
    intro f hf hfS
    by_contra hneg
    obtain ⟨q, ⟨hq, hqU⟩, hqS⟩ := mem_closure_iff_nhds.1 hp _
      (inter_mem (hf.preimage_mem_nhds (Iio_mem_nhds (not_le.1 hneg))) hN)
    exact (not_le.2 hq) (hfS q hqS hqU)
  refine (o.mem_totalSet_union_iff hTU (mem_of_mem_nhds hU)).2 ⟨key _
    continuous_pseudoInner_self_tangentBundle.continuousAt fun q hq hqU ↦
      ((o.mem_totalSet_union_iff hTU hqU).1 hq).1, key _
    ((continuousOn_pseudoInner_tangentBundle hT).continuousAt hN) fun q hq hqU ↦
      ((o.mem_totalSet_union_iff hTU hqU).1 hq).2⟩

/-- For a `C⁰` metric the timecones are timelike for the cone structure: future timelike vectors
near a future timelike vector are future causal. -/
lemma timecone_subset_timelike (x : M) :
    o.timecone x ⊆ (o.coneStructure.timelike.cone x : Set (TangentSpace I x)) := by
  intro v hv
  obtain ⟨U, hU, T, hT, hTU⟩ := o.exists_local x
  have hN : π E (TangentSpace I) ⁻¹' U ∈ 𝓝 (⟨x, v⟩ : TangentBundle I M) :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.preimage_mem_nhds hU
  have hvT : IsFutureTimelike (T x) v := by
    rw [(hTU x (mem_of_mem_nhds hU)).2] at hv
    exact hv
  have h₁ : (fun p : TangentBundle I M ↦ pseudoInner ℝ p.2 p.2) ⁻¹' Ioi 0 ∈
      𝓝 (⟨x, v⟩ : TangentBundle I M) :=
    continuous_pseudoInner_self_tangentBundle.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (hvT.1 : 0 < pseudoInner ℝ v v))
  have h₂ := ((continuousOn_pseudoInner_tangentBundle hT).continuousAt hN).preimage_mem_nhds
    (Ioi_mem_nhds hvT.2)
  refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (inter_mem hN (inter_mem h₁ h₂)) ?_)
  rintro q ⟨hqU, hq₁, hq₂⟩
  have hTq : T q.1 ∈ o.timecone q.1 := by
    rw [(hTU _ hqU).2]
    exact (hTU _ hqU).1.isFutureTimelike_self
  exact (o.mem_coneStructure_cone_iff hTq).2 ⟨IsTimelike.isCausal hq₁, hq₂⟩

/-- **The timelike vectors of the cone structure of a time orientation are its timecones**, for a
`C⁰` metric. -/
lemma timelike_coneStructure (x : M) :
    (o.coneStructure.timelike.cone x : Set (TangentSpace I x)) = o.timecone x :=
  ((o.coneStructure.timelike_cone_subset_interior x).trans
    (o.interior_coneStructure_cone_subset x)).antisymm (o.timecone_subset_timelike x)

/-- The timecones are the interiors of the causal cones, for a `C⁰` metric. -/
lemma interior_coneStructure_cone (x : M) :
    interior (o.coneStructure.cone x : Set (TangentSpace I x)) = o.timecone x :=
  (o.interior_coneStructure_cone_subset x).antisymm
    ((o.timecone_subset_timelike x).trans (o.coneStructure.timelike_cone_subset_interior x))

/-- **The cone structure of a time orientation of a `C⁰` metric is continuous** (hence proper):
closed, with nonempty open cones forming an open subset of `TM`. -/
lemma isContinuous_coneStructure : o.coneStructure.IsContinuous where
  isClosedConeBundle := o.isClosedConeBundle_coneStructure
  nonempty_timelike x := by
    rw [o.timelike_coneStructure]
    exact o.nonempty_timecone x
  isOpen_interiorTotalSet := by
    have h : o.coneStructure.interiorTotalSet = interior o.coneStructure.totalSet := by
      ext p
      rw [ConeStructure.mem_interiorTotalSet, o.interior_coneStructure_cone,
        ← o.timelike_coneStructure]
      exact Iff.rfl
    rw [h]
    exact isOpen_interior

omit [IsLorentzian I M] in
/-- For a continuous metric, the pairing of two fields continuous on `U` is continuous on `U`. -/
lemma _root_.PseudoRiemannian.continuousOn_pseudoInner_field {T T' : Π x : M, TangentSpace I x}
    {U : Set M}
    (hT : ContinuousOn (fun x ↦ (⟨x, T x⟩ : TangentBundle I M)) U)
    (hT' : ContinuousOn (fun x ↦ (⟨x, T' x⟩ : TangentBundle I M)) U) :
    ContinuousOn (fun x ↦ pseudoInner ℝ (T' x) (T x)) U :=
  (ContMDiffOn.pseudoInner_bundle (IB := I) (IM := I) (n := 0) (b := fun x : M ↦ x) (v := T')
    (w := T)
    (contMDiffOn_zero_iff.2 hT') (contMDiffOn_zero_iff.2 hT)).continuousOn

/-- **Two time orientations of a preconnected Lorentzian manifold with a continuous metric agree or
are opposite**: the set where their timecones agree is open and closed, by the sign of
`⟪T', T⟫` for continuous representing fields. -/
lemma eq_or_eq_neg [PreconnectedSpace M] : o' = o ∨ o' = -o := by
  have hloc : ∀ x₀ : M, ∃ V ∈ 𝓝 x₀, ∃ g : M → ℝ, ContinuousAt g x₀ ∧ ∀ x ∈ V,
      (o'.timecone x = o.timecone x ↔ 0 < g x) ∧ (o'.timecone x = (-o).timecone x ↔ g x < 0) := by
    intro x₀
    obtain ⟨U, hU, T, hT, hTU⟩ := o.exists_local x₀
    obtain ⟨U', hU', T', hT', hTU'⟩ := o'.exists_local x₀
    refine ⟨U ∩ U', inter_mem hU hU', fun x ↦ pseudoInner ℝ (T' x) (T x),
      (continuousOn_pseudoInner_field (hT.mono inter_subset_left) (hT'.mono inter_subset_right)
        ).continuousAt (inter_mem hU hU'), fun x hx ↦ ?_⟩
    have hTx : T x ∈ o.timecone x := by
      rw [(hTU x hx.1).2]
      exact (hTU x hx.1).1.isFutureTimelike_self
    have hT'x : T' x ∈ o'.timecone x := by
      rw [(hTU' x hx.2).2]
      exact (hTU' x hx.2).1.isFutureTimelike_self
    exact ⟨o.timecone_eq_iff_pos o' hTx hT'x, o.timecone_eq_neg_iff_neg o' hTx hT'x⟩
  have hA : IsOpen {x | o'.timecone x = o.timecone x} := by
    refine isOpen_iff_mem_nhds.2 fun x₀ hx₀ ↦ ?_
    obtain ⟨V, hV, g, hg, hgV⟩ := hloc x₀
    filter_upwards [hV, hg.eventually (lt_mem_nhds ((hgV x₀ (mem_of_mem_nhds hV)).1.1 hx₀))]
      with x hxV hx
    exact (hgV x hxV).1.2 hx
  have hB : IsOpen {x | o'.timecone x = o.timecone x}ᶜ := by
    refine isOpen_iff_mem_nhds.2 fun x₀ hx₀ ↦ ?_
    obtain ⟨V, hV, g, hg, hgV⟩ := hloc x₀
    have hneg : g x₀ < 0 := (hgV x₀ (mem_of_mem_nhds hV)).2.1
      ((o.timecone_eq_or_eq_neg o' x₀).resolve_left hx₀)
    filter_upwards [hV, hg.eventually (gt_mem_nhds hneg)] with x hxV hx
    exact fun h ↦ (lt_asymm hx) ((hgV x hxV).1.1 h)
  rcases isClopen_iff.1 ⟨isOpen_compl_iff.1 hB, hA⟩ with h | h
  · refine .inr (TimeOrientation.ext (funext fun x ↦ ?_))
    exact (o.timecone_eq_or_eq_neg o' x).resolve_left fun hx ↦
      (h ▸ (mem_ofPred_eq ▸ hx : x ∈ {x | o'.timecone x = o.timecone x}) : x ∈ (∅ : Set M))
  · refine .inl (TimeOrientation.ext (funext fun x ↦ ?_))
    exact (h ▸ mem_univ x : x ∈ {x | o'.timecone x = o.timecone x})

/-- **A connected time-orientable Lorentzian manifold with a continuous metric has exactly two time
orientations** (O'Neill, Ch. 5, after Lemma 5.32). Connectedness is forced: each component can be
oriented independently, and the two half-lines of `ℝ \ {0}` carry four distinct time orientations
(`Counterexample.TimeOrientationComponents.not_card_eq_two`). -/
lemma card_eq_two [ConnectedSpace M] (h : IsTimeOrientable I M) :
    Nat.card (TimeOrientation I M) = 2 := by
  obtain ⟨o⟩ := h
  refine Nat.card_eq_two_iff.2 ⟨o, -o, (o.neg_ne).symm, ?_⟩
  ext o'
  simp only [mem_insert_iff, mem_singleton_iff, mem_univ, iff_true]
  exact o.eq_or_eq_neg o'

omit [IsLorentzian I M] in
/-- Near every point a time orientation of a `C⁰` metric on a `C^{n+1}` manifold contains a `C^n`
vector field: a vector of the timecone, constant in a trivialization of `TM`, stays in the
timecones nearby. -/
lemma exists_contMDiffOn_mem_timecone (n : ℕ∞) [IsManifold I (n + 1) M] (x₀ : M) :
    ∃ U ∈ 𝓝 x₀, ∃ s : Π x : M, TangentSpace I x,
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) n (fun x ↦ (⟨x, s x⟩ : TangentBundle I M)) U ∧
        ∀ x ∈ U, s x ∈ o.timecone x := by
  have := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  obtain ⟨U, hU, T, hT, hTU⟩ := o.exists_local x₀
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let s : Π x : M, TangentSpace I x := fun x ↦ e.symm x (e ⟨x₀, T x₀⟩).2
  have hs : ContMDiffOn I (I.prod 𝓘(ℝ, E)) n (fun x ↦ (⟨x, s x⟩ : TangentBundle I M))
      e.baseSet :=
    e.contMDiffOn_section_baseSet_iff.2 (contMDiffOn_const.congr fun y hy ↦ by
      simp only [s]
      rw [e.apply_mk_symm hy])
  have hsc := hs.continuousOn.mono (inter_subset_right (s := U))
  have hN : U ∩ e.baseSet ∈ 𝓝 x₀ := inter_mem hU (e.open_baseSet.mem_nhds hx₀)
  have hs₀ : s x₀ = T x₀ := e.symm_apply_apply_mk hx₀ (T x₀)
  have hT₀ : IsTimelike (T x₀) := (hTU x₀ (mem_of_mem_nhds hU)).1
  have h₁ : 0 < pseudoInner ℝ (s x₀) (s x₀) := by
    rw [hs₀]
    exact hT₀
  have h₂ : 0 < pseudoInner ℝ (s x₀) (T x₀) := by
    rw [hs₀]
    exact hT₀
  refine ⟨_, inter_mem (inter_mem hN
    (((continuousOn_pseudoInner_field hsc hsc).continuousAt hN).eventually (lt_mem_nhds h₁)))
    (((continuousOn_pseudoInner_field (hT.mono inter_subset_left) hsc).continuousAt hN).eventually
      (lt_mem_nhds h₂)), s, hs.mono fun x hx ↦ hx.1.1.2, fun x hx ↦ ?_⟩
  rw [(hTU x hx.1.1.1).2]
  exact ⟨hx.1.2, hx.2⟩

/-- **A time orientation of a `C⁰` metric contains a `C^n` vector field** (O'Neill, Lemma 5.32),
on a paracompact Hausdorff `C^{n+1}` manifold: the timecones are the timelike cones of the cone
structure, so `ConeStructure.exists_contMDiffSection_mem_timelike` glues local fields by bump
functions. The model is finite-dimensional because the metric is Lorentzian, when `M` is
nonempty. -/
lemma exists_contMDiffSection_mem_timecone [T2Space M] [ParacompactSpace M] (n : ℕ∞)
    [IsManifold I (n + 1) M] : ∃ T : Cₛ^n⟮I; E, TangentSpace I⟯, ∀ x, T x ∈ o.timecone x := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · exact ⟨0, fun x ↦ (IsEmpty.false x).elim⟩
  have := finiteDimensional_of_isLorentzian (I := I) x
  obtain ⟨T, hT⟩ := ConeStructure.exists_contMDiffSection_mem_timelike
    (C := o.coneStructure) (n := n)
    ((Manifold.paracompactSpace_iff_isSigmaCompact_connectedComponent I M).1 inferInstance)
    fun x ↦ by
      rw [o.timelike_coneStructure x]
      exact o.nonempty_timecone x
  exact ⟨T, fun x ↦ by rw [← o.timelike_coneStructure x]; exact hT x⟩

/-- A time orientation of a `C⁰` metric on a `C^{n+1}` manifold is that of a `C^n` timelike vector
field (O'Neill, Lemma 5.32). -/
lemma exists_eq_ofField [T2Space M] [ParacompactSpace M] (n : ℕ∞) [IsManifold I (n + 1) M] :
    ∃ (T : Cₛ^n⟮I; E, TangentSpace I⟯) (hT : ∀ x, IsTimelike (T x)),
      o = ofField T T.contMDiff.continuous hT := by
  obtain ⟨T, hT⟩ := o.exists_contMDiffSection_mem_timecone n
  exact ⟨T, fun x ↦ o.isTimelike_of_mem_timecone (hT x),
    TimeOrientation.ext (funext fun x ↦ o.timecone_eq_of_mem (hT x))⟩

/-- **O'Neill, Lemma 5.32**: a paracompact Hausdorff `C^{n+1}` Lorentzian manifold with a `C⁰`
metric is time-orientable iff it has a `C^n` timelike vector field. -/
lemma _root_.PseudoRiemannian.isTimeOrientable_iff [T2Space M] [ParacompactSpace M] (n : ℕ∞)
    [IsManifold I (n + 1) M] :
    IsTimeOrientable I M ↔
      ∃ T : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯, ∀ x, IsTimelike (T x) := by
  refine ⟨fun ⟨o⟩ ↦ ?_, fun ⟨T, hT⟩ ↦ ⟨ofField T T.contMDiff.continuous hT⟩⟩
  obtain ⟨T, hT⟩ := o.exists_contMDiffSection_mem_timecone n
  exact ⟨T, fun x ↦ o.isTimelike_of_mem_timecone (hT x)⟩

end Regularity

end TimeOrientation

end PseudoRiemannian

/-!
## E. Causal relations in a Lorentz vector space
-/

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {C : ConeStructure I M} {ι : M → W} {τ : W} {p q : M}

/-- **`<` lies in the ambient future cone.** For a `C¹` map `ι` into a Lorentz vector space whose
differential maps the cones into the future causal cone of `τ`, `p < q` makes `ι q - ι p` future
causal: it pairs non-negatively with every future causal vector, and positively with `τ`. -/
lemma CausalPrec.isFutureCausal_sub (hW : coindex W = 1) (hτ : IsTimelike τ)
    (hι : ContMDiff I 𝓘(ℝ, W) 1 ι)
    (hιC : ∀ x, ∀ v ∈ C.cone x, IsFutureCausal τ (mvfderiv I ι x v)) (h : C.CausalPrec p q) :
    IsFutureCausal τ (ι q - ι p) := by
  have hle : ∀ w, IsFutureCausal τ w → 0 ≤ pseudoInner ℝ (ι q - ι p) w := fun w hw ↦ by
    have h' := h.causalLE.le_of_mvfderiv_nonneg hι (PseudoInnerProductSpace.pseudoInnerSL w)
      fun x v hv ↦ (hw.inner_nonneg hW hτ (hιC x v hv))
    simp only [PseudoInnerProductSpace.pseudoInnerSL_apply] at h'
    rw [real_pseudoInner_comm, pseudoInner_sub_right]
    linarith
  have hlt := h.lt_of_mvfderiv_pos hι (PseudoInnerProductSpace.pseudoInnerSL τ) fun x v hv ↦ by
    rw [PseudoInnerProductSpace.pseudoInnerSL_apply, real_pseudoInner_comm]
    exact (hιC x v hv).2
  simp only [PseudoInnerProductSpace.pseudoInnerSL_apply] at hlt
  have hpos : 0 < pseudoInner ℝ (ι q - ι p) τ := by
    rw [real_pseudoInner_comm, pseudoInner_sub_right]
    linarith
  refine ⟨⟨inner_self_nonneg_of_forall_inner_nonneg hτ hle, fun h0 ↦ ?_⟩, hpos⟩
  rw [h0, pseudoInner_zero_left] at hpos
  exact lt_irrefl _ hpos

/-- **`J` lies in the ambient future cone** (O'Neill, p. 402, for a Lorentz vector space): for a
`C¹` map `ι` into a Lorentz vector space whose differential maps the cones into the future causal
cone of `τ`, `p ≤ q` implies that `ι q - ι p` is zero or future causal. -/
lemma CausalLE.eq_or_isFutureCausal_sub (hW : coindex W = 1) (hτ : IsTimelike τ)
    (hι : ContMDiff I 𝓘(ℝ, W) 1 ι)
    (hιC : ∀ x, ∀ v ∈ C.cone x, IsFutureCausal τ (mvfderiv I ι x v)) (h : C.CausalLE p q) :
    ι q = ι p ∨ IsFutureCausal τ (ι q - ι p) := by
  rcases C.causalLE_iff.1 h with rfl | h
  · exact .inl rfl
  · exact .inr (h.isFutureCausal_sub hW hτ hι hιC)

/-- **`I` lies in the ambient timecone**: if moreover the differential of `ι` maps timelike vectors
to timelike vectors, `p ≪ q` makes `ι q - ι p` future timelike: along a timelike curve the pairing
with the future causal `Δ = ι q - ι p` increases strictly, so `⟪Δ, Δ⟫ > 0`. -/
lemma ChronoLT.isFutureTimelike_sub (hW : coindex W = 1) (hτ : IsTimelike τ)
    (hι : ContMDiff I 𝓘(ℝ, W) 1 ι)
    (hιC : ∀ x, ∀ v ∈ C.cone x, IsFutureCausal τ (mvfderiv I ι x v))
    (hιT : ∀ x, ∀ v ∈ C.timelike.cone x, IsTimelike (mvfderiv I ι x v)) (h : C.ChronoLT p q) :
    IsFutureTimelike τ (ι q - ι p) := by
  have hΔ := h.causalPrec.isFutureCausal_sub hW hτ hι hιC
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  have hT : C.timelike.CausalPrec (γ 0) (γ 1) := ⟨γ, hγ.isCausalCurveOn_timelike, rfl, rfl⟩
  have hlt := hT.lt_of_mvfderiv_pos hι (PseudoInnerProductSpace.pseudoInnerSL (ι (γ 1) - ι (γ 0)))
    fun x v hv ↦ by
      rw [PseudoInnerProductSpace.pseudoInnerSL_apply, real_pseudoInner_comm]
      exact (hιC x v (C.timelike_le x hv)).inner_pos_of_isTimelike hW hτ (hιT x v hv) hΔ
  simp only [PseudoInnerProductSpace.pseudoInnerSL_apply] at hlt
  refine ⟨?_, hΔ.2⟩
  rw [IsTimelike, pseudoInner_sub_right]
  linarith

end Manifold.ConeStructure

/-!
## F. Lorentz vector spaces
-/

namespace PseudoRiemannian.TimeOrientation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {τ : W}

omit [PseudoInnerProductSpace ℝ W] in
/-- A constant vector field of a vector space is continuous. -/
lemma continuous_mk_const (τ : W) :
    Continuous fun x : W ↦ (⟨x, τ⟩ : TangentBundle 𝓘(ℝ, W) W) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, W)).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

attribute [local instance] tangentPseudoInnerProductSpace

/-- **The causal future of a point of a Lorentz vector space** (O'Neill, p. 402): for the time
orientation of a timelike `τ`, `p ≤ q` exactly when `q = p` or `q - p` is future causal. -/
lemma causalLE_ofField_const_iff (hW : PseudoInnerProductSpace.coindex W = 1) (hτ : IsTimelike τ)
    {p q : W} :
    (letI := isLorentzian_vectorSpace W hW;
      (ofField (I := 𝓘(ℝ, W)) (fun _ ↦ τ) (continuous_mk_const τ)
        fun _ ↦ hτ).coneStructure.CausalLE p q) ↔ q = p ∨ IsFutureCausal τ (q - p) := by
  let _ := isLorentzian_vectorSpace W hW
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.eq_or_isFutureCausal_sub (ι := id) hW hτ contMDiff_id fun x v hv ↦ by
      rw [mvfderiv_eq_fderiv, fderiv_id]
      exact mem_coneStructure_ofField_cone.1 hv
    simpa using h'
  · rcases h with rfl | h
    · exact ConeStructure.causalLE_refl _ _
    · have hγ := ConeStructure.causalPrec_of_contMDiff
        (C := (ofField (I := 𝓘(ℝ, W)) (fun _ ↦ τ) (continuous_mk_const τ)
          fun _ ↦ hτ).coneStructure) zero_lt_one
        (γ := fun s : ℝ ↦ p + s • (q - p))
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff fun t _ ↦ by
          rw [velocity_model_space, (hasDerivAt_add_smul_sub p q t).deriv]
          exact mem_coneStructure_ofField_cone.2 h
      simpa using hγ.causalLE

/-- **The chronological future of a point of a Lorentz vector space** (O'Neill, p. 402): for the
time orientation of a timelike `τ`, `p ≪ q` exactly when `q - p` is future timelike. -/
lemma chronoLT_ofField_const_iff (hW : PseudoInnerProductSpace.coindex W = 1) (hτ : IsTimelike τ)
    {p q : W} :
    (letI := isLorentzian_vectorSpace W hW;
      (ofField (I := 𝓘(ℝ, W)) (fun _ ↦ τ) (continuous_mk_const τ)
        fun _ ↦ hτ).coneStructure.ChronoLT p q) ↔ IsFutureTimelike τ (q - p) := by
  let _ := isLorentzian_vectorSpace W hW
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.isFutureTimelike_sub (ι := id) hW hτ contMDiff_id (fun x v hv ↦ by
      rw [mvfderiv_eq_fderiv, fderiv_id]
      exact mem_coneStructure_ofField_cone.1 hv) fun x v hv ↦ by
      rw [mvfderiv_eq_fderiv, fderiv_id]
      rw [← SetLike.mem_coe, timelike_coneStructure] at hv
      exact hv.1
    simpa using h'
  · have hγ := ConeStructure.chronoLT_of_contMDiff
      (C := (ofField (I := 𝓘(ℝ, W)) (fun _ ↦ τ) (continuous_mk_const τ)
        fun _ ↦ hτ).coneStructure) zero_lt_one
      (γ := fun s : ℝ ↦ p + s • (q - p))
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff fun t _ ↦ by
        rw [velocity_model_space, (hasDerivAt_add_smul_sub p q t).deriv, ← SetLike.mem_coe,
          timelike_coneStructure]
        exact h
    simpa using hγ

end PseudoRiemannian.TimeOrientation
