/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Relativity.Causality.CausallyFollows
public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibAlpha.Mathematics.Order.CausalRelation
public import Mathlib.Topology.MetricSpace.Thickening

/-!

# Light cones in time and space

## i. Overview

The light cone on a product compares spatial distance with the time available for travel.
Its time coordinate is affine, so the order needs neither a clock origin nor a preferred
unit of speed. On Minkowski spacetime this is precisely Physlib's Lorentzian order.

## ii. Key results

- `TimeSpace.hasCompactCausalDiamonds_iff` characterizes compact diamonds by spatial properness.
- `Minkowski.precedes_iff_toTimeAndSpace` identifies both orders at every speed of light.
- `Minkowski.hasCompactCausalDiamonds` supplies compactness for causal Green operators.

## iii. Table of contents

- A. Propagation on a product
- B. Minkowski causal geometry

## iv. References

None.

## A. Propagation on a product

`TimeSpace.lightCone` uses the triangle inequality for transitivity. Truncating at an
observation time bounds propagation from a compact set. Reversing the time coordinate
gives the past bound. The unit-speed sets `TimeSpace.causalFuture` and `TimeSpace.causalPast`
are used in the Fourier representation.

## B. Minkowski causal geometry

`Minkowski.causalRelation` uses `causallyFollows` directly. The physical splitting transports
the product bounds to `SpaceTime`. Translation of the origin cone gives separate set formulas
for Minkowski futures and pasts.

-/

@[expose] public section

noncomputable section

open scoped Pointwise
open CausalRelation Lorentz.Vector Topology TopologicalSpace

namespace TimeSpace

section
variable (c : SpeedOfLight) (T E : Type*) [AddTorsor ℝ T] [PseudoMetricSpace E]

/-- Propagation at speed at most `c`. Only elapsed time and spatial distance enter the order. -/
def lightCone : CausalRelation (T × E) where
  Precedes x y := dist y.2 x.2 ≤ (c : ℝ) * (y.1 -ᵥ x.1 : ℝ)
  refl x := by simp
  trans {x y z} hxy hyz := by
    refine (dist_triangle z.2 y.2 x.2).trans ((add_le_add hyz hxy).trans ?_)
    rw [← mul_add, vsub_add_vsub_cancel]
end

section
variable {T E : Type*} [TopologicalSpace T] [AddTorsor ℝ T] [IsTopologicalAddTorsor T]
    [PseudoMetricSpace E] (c : SpeedOfLight) {K : Set (T × E)}

/-- The causal graph is closed even when closed balls are noncompact. -/
lemma isClosed_lightCone :
    IsClosed {w : (T × E) × (T × E) | (lightCone c T E).Precedes w.1 w.2} := by
  apply isClosed_le <;> fun_prop

/-- In coordinates relative to the observation time, a truncated cone lies in a fixed
closed thickening of its source. -/
private lemma isCompact_future_inter_zero [ProperSpace E] {S : Set (ℝ × E)} (hS : IsCompact S) :
    IsCompact ((lightCone c ℝ E).causalFuture S ∩ {y | y.1 ≤ 0}) := by
  obtain ⟨a, ha⟩ := (hS.image continuous_fst).bddBelow
  have hc := (lightCone c ℝ E).isClosed_causalFuture_of_isClosed (isClosed_lightCone c) hS
  refine (hS.cthickening (r := max (-a) ((c : ℝ) * -a))).of_isClosed_subset
    (hc.inter (isClosed_le continuous_fst continuous_const)) ?_
  rintro y ⟨⟨x, hx, hxy⟩, hy⟩
  have hs : dist y.2 x.2 ≤ (c : ℝ) * (y.1 - x.1) := hxy
  have ht := nonneg_of_mul_nonneg_right (dist_nonneg.trans hs) c.val_pos
  have hb : y.1 - x.1 ≤ -a := by
    simpa only [zero_sub] using sub_le_sub (show y.1 ≤ 0 from hy) (ha ⟨x, hx, rfl⟩)
  apply Metric.mem_cthickening_of_dist_le y x _ S hx
  rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg ht]
  exact max_le_max hb (hs.trans (mul_le_mul_of_nonneg_left hb c.val_pos.le))

/-- The future of a compact source is compact up to each observation time. -/
lemma isCompact_future_inter [ProperSpace E] (hK : IsCompact K) (b : T) :
    IsCompact ((lightCone c T E).causalFuture K ∩ {y | 0 ≤ (b -ᵥ y.1 : ℝ)}) := by
  let e := (Homeomorph.vaddConst b).symm.prodCongr (Homeomorph.refl E)
  have he (x y : T × E) :
      (lightCone c T E).Precedes x y ↔ (lightCone c ℝ E).Precedes (e x) (e y) := by
    simp [lightCone, e, vsub_sub_vsub_cancel_right]
  have h := e.isCompact_preimage.mpr (isCompact_future_inter_zero c (hK.image e.continuous))
  rw [Set.preimage_inter, (lightCone c T E).preimage_causalFuture_image _ e he] at h
  have ht : {y : T × E | 0 ≤ (b -ᵥ y.1 : ℝ)} = e ⁻¹' {y | y.1 ≤ 0} := by
    ext y
    rw [Set.mem_ofPred_eq, ← neg_vsub_eq_vsub_rev, neg_nonneg]
    rfl
  rwa [ht]

/-- Reversing the time coordinate gives compactness of the past from any initial time. -/
lemma isCompact_past_inter [ProperSpace E] (hK : IsCompact K) (b : T) :
    IsCompact ((lightCone c T E).causalPast K ∩ {y | 0 ≤ (y.1 -ᵥ b : ℝ)}) := by
  let e := (Homeomorph.constVSub b).prodCongr (Homeomorph.refl E)
  have he (x y : T × E) :
      (lightCone c T E).reverse.Precedes x y ↔ (lightCone c ℝ E).Precedes (e x) (e y) := by
    simp [CausalRelation.reverse, lightCone, e, vsub_sub_vsub_cancel_left, dist_comm]
  have h := e.isCompact_preimage.mpr (isCompact_future_inter_zero c (hK.image e.continuous))
  rw [Set.preimage_inter, (lightCone c T E).reverse.preimage_causalFuture_image _ e he] at h
  have ht : {y : T × E | 0 ≤ (y.1 -ᵥ b : ℝ)} = e ⁻¹' {y | y.1 ≤ 0} := by
    ext y
    rw [Set.mem_ofPred_eq, ← neg_vsub_eq_vsub_rev, neg_nonneg]
    rfl
  rw [ht]
  exact h

/-- Compact diamonds are equivalent to properness of the spatial metric. Every spatial
closed ball occurs on the middle slice of a diamond with two point endpoints. -/
lemma hasCompactCausalDiamonds_iff :
    (lightCone c T E).HasCompactCausalDiamonds ↔ ProperSpace E := by
  obtain ⟨b⟩ := (inferInstance : Nonempty T)
  constructor
  · intro h
    refine ⟨fun x r ↦ ?_⟩
    let a := r / (c : ℝ)
    have ha : (c : ℝ) * a = r := mul_div_cancel₀ _ c.val_pos.ne'
    have hc := h {((-a) +ᵥ b, x)} {(a +ᵥ b, x)} isCompact_singleton isCompact_singleton
    refine (hc.image continuous_snd).of_isClosed_subset Metric.isClosed_closedBall ?_
    intro y hy
    refine ⟨(b, y), ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩, rfl⟩
    · simpa [lightCone, vsub_vadd_eq_vsub_sub, ha] using (Metric.mem_closedBall.mp hy)
    · simpa [lightCone, ha, dist_comm] using (Metric.mem_closedBall.mp hy)
  · intro h K L hK hL
    obtain ⟨r, hr⟩ := (hL.image (show Continuous (fun x : T × E ↦ (x.1 -ᵥ b : ℝ)) by
      fun_prop)).bddAbove
    have hc := (lightCone c T E).reverse.isClosed_causalFuture_of_isClosed
      ((isClosed_lightCone c).preimage continuous_swap) hL
    refine (isCompact_future_inter c hK (r +ᵥ b)).of_isClosed_subset
      (((lightCone c T E).isClosed_causalFuture_of_isClosed (isClosed_lightCone c) hK).inter hc) ?_
    rintro y ⟨hy, z, hz, hyz⟩
    have hs : dist z.2 y.2 ≤ (c : ℝ) * (z.1 -ᵥ y.1 : ℝ) := hyz
    have ht := nonneg_of_mul_nonneg_right (dist_nonneg.trans hs) c.val_pos
    refine ⟨hy, ?_⟩
    rw [Set.mem_ofPred_eq, ← vsub_add_vsub_cancel (r +ᵥ b) z.1 y.1]
    refine add_nonneg ?_ ht
    rw [vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (hr ⟨z, hz, rfl⟩)
end

section
variable {E : Type*} [PseudoMetricSpace E]

/-- The unit-speed causal future in real time. -/
abbrev causalFuture (K : Set (ℝ × E)) := (lightCone 1 ℝ E).causalFuture K

/-- The unit-speed causal past in real time. -/
abbrev causalPast (K : Set (ℝ × E)) := (lightCone 1 ℝ E).causalPast K

lemma precedes_iff {p q : ℝ × E} :
    (lightCone 1 ℝ E).Precedes p q ↔ dist q.2 p.2 ≤ q.1 - p.1 := by
  simp [lightCone]

/-- The causal future of a compact source region is closed. -/
lemma isClosed_causalFuture {K : Set (ℝ × E)} (hK : IsCompact K) :
    IsClosed (causalFuture K) :=
  (lightCone 1 ℝ E).isClosed_causalFuture_of_isClosed (isClosed_lightCone 1) hK
end

end TimeSpace

namespace Minkowski

section
variable {d : ℕ}

/-- Causal precedence depends only on the displacement between events. -/
lemma causallyFollows_iff_displacement (p q : SpaceTime d) :
    causallyFollows p q ↔ causallyFollows 0 (q - p) := by
  simp only [causallyFollows, interiorFutureLightCone, futureLightConeBoundary,
    Set.mem_ofPred_eq, sub_zero]

/-- The existing Lorentzian causal order is equivalently the spatial norm bounded by elapsed
Lorentz time. Nonnegative elapsed time follows from this inequality. -/
lemma causallyFollows_iff_norm (p q : SpaceTime d) :
    causallyFollows p q ↔ ‖(q - p).spatialPart‖ ≤ (q - p).timeComponent := by
  rw [causallyFollows_iff_displacement]
  constructor
  · exact norm_spatialPart_le_timeComponent_of_causallyFollows
  · intro h
    apply causallyFollows_zero_iff.mpr
    have ht : 0 ≤ (q - p).timeComponent := (norm_nonneg _).trans h
    refine ⟨?_, ht⟩
    rw [minkowskiProduct_self_eq_sq_sub]
    nlinarith [norm_nonneg (q - p).spatialPart]

/-- Minkowski causal geometry reuses the existing Lorentzian future relation. -/
def causalRelation (d : ℕ) : CausalRelation (SpaceTime d) where
  Precedes := causallyFollows
  refl p := by
    apply (causallyFollows_iff_norm p p).mpr
    rw [sub_self]
    change ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≤ (0 : ℝ)
    simp
  trans := by
    intro p q r hpq hqr
    apply (causallyFollows_iff_displacement p r).mpr
    have h := causallyFollows_zero_add_of_causallyFollows
      (causallyFollows_zero_sub hpq) (causallyFollows_zero_sub hqr)
    have heq : q - p + (r - q) = r - p := by abel
    rwa [heq] at h

/-- Physlib's physical-space norm agrees with the Euclidean norm of the Lorentz spatial part. -/
lemma norm_space_eq_spatialPart (p : SpaceTime d) : ‖p.space‖ = ‖p.spatialPart‖ := by
  rw [Space.norm_eq, EuclideanSpace.norm_eq]
  simp only [SpaceTime.space, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    Real.norm_eq_abs, sq_abs]

/-- The physical splitting preserves and reflects causal precedence in every system of units. -/
lemma precedes_iff_toTimeAndSpace (c : SpeedOfLight) (p q : SpaceTime d) :
    (causalRelation d).Precedes p q ↔
      (TimeSpace.lightCone c Time (Space d)).Precedes
        (SpaceTime.toTimeAndSpace c p) (SpaceTime.toTimeAndSpace c q) := by
  have ht : (c : ℝ) * ((q.time c).val - (p.time c).val) = (q - p).timeComponent := by
    rw [SpaceTime.time_val_toCoord_symm, SpaceTime.time_val_toCoord_symm,
      timeComponent, Lorentz.Vector.apply_sub]
    field_simp
  suffices causallyFollows p q ↔ dist q.space p.space ≤
      (c : ℝ) * ((q.time c).val - (p.time c).val) from this
  rw [causallyFollows_iff_norm, dist_eq_norm, ← map_sub, norm_space_eq_spatialPart, ht]

/-- The spatial bound already forces the order of the physical times. -/
lemma precedes_iff_time_space (c : SpeedOfLight) (p q : SpaceTime d) :
    (causalRelation d).Precedes p q ↔
      (p.time c).val ≤ (q.time c).val ∧
        ‖q.space - p.space‖ ≤ (c : ℝ) * ((q.time c).val - (p.time c).val) := by
  rw [precedes_iff_toTimeAndSpace c, ← dist_eq_norm]
  exact ⟨fun h ↦ ⟨sub_nonneg.mp
    (nonneg_of_mul_nonneg_right (dist_nonneg.trans h) c.val_pos), h⟩, And.right⟩

/-- The future causal cone at the origin is closed. -/
lemma isClosed_causalFuture_zero : IsClosed ((causalRelation d).causalFuture {0}) := by
  have heq : (causalRelation d).causalFuture {0} =
      {q : SpaceTime d | ‖spatialCLM d q‖ ≤ temporalCLM d q} := by
    ext q
    simp only [causalFuture, causalRelation, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, exists_eq_left, causallyFollows_iff_norm, sub_zero]
    rfl
  rw [heq]
  exact isClosed_le (spatialCLM d).continuous.norm (temporalCLM d).continuous

/-- Futures are translations of the existing future cone, combined over the source set. -/
lemma causalFuture_eq_add (K : Set (SpaceTime d)) :
    (causalRelation d).causalFuture K = K + (causalRelation d).causalFuture {0} := by
  ext q
  constructor
  · rintro ⟨p, hp, hpq⟩
    refine ⟨p, hp, q - p, ⟨0, rfl, causallyFollows_zero_sub hpq⟩, ?_⟩
    abel_nf
  · rintro ⟨p, hp, v, ⟨z, hz, hzv⟩, rfl⟩
    have hz0 : z = 0 := hz
    subst z
    change causallyFollows 0 v at hzv
    refine ⟨p, hp, ?_⟩
    apply (causallyFollows_iff_displacement _ _).mpr
    simpa only [add_sub_cancel_left] using hzv

/-- Causal futures of compact source sets are closed. -/
lemma isClosed_causalFuture {K : Set (SpaceTime d)} (hK : IsCompact K) :
    IsClosed ((causalRelation d).causalFuture K) := by
  rw [causalFuture_eq_add]
  exact isClosed_causalFuture_zero.add_left_of_isCompact hK

/-- Causal pasts are translations of the negated future cone. -/
lemma causalPast_eq_add_neg (K : Set (SpaceTime d)) :
    (causalRelation d).causalPast K = K + -((causalRelation d).causalFuture {0}) := by
  ext q
  constructor
  · rintro ⟨p, hp, hqp⟩
    refine ⟨p, hp, q - p, ?_, ?_⟩
    · change -(q - p) ∈ (causalRelation d).causalFuture {0}
      refine ⟨0, rfl, ?_⟩
      have heq : -(q - p) = p - q := neg_sub _ _
      rw [heq]
      exact causallyFollows_zero_sub hqp
    · abel_nf
  · rintro ⟨p, hp, v, hv, rfl⟩
    change -v ∈ (causalRelation d).causalFuture {0} at hv
    obtain ⟨z, hz, hzv⟩ := hv
    have hz0 : z = 0 := hz
    subst z
    change causallyFollows 0 (-v) at hzv
    refine ⟨p, hp, ?_⟩
    apply (causallyFollows_iff_displacement _ _).mpr
    simpa only [sub_add_cancel_left] using hzv

/-- Causal pasts of compact source sets are closed. -/
lemma isClosed_causalPast {K : Set (SpaceTime d)} (hK : IsCompact K) :
    IsClosed ((causalRelation d).causalPast K) := by
  rw [causalPast_eq_add_neg]
  exact isClosed_causalFuture_zero.neg.add_left_of_isCompact hK

/-- Every component in a causal diamond is bounded by the bounds on its endpoint sets. -/
lemma component_bound_of_causalDiamond {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {k x l : SpaceTime d} (hk : ‖k‖ ≤ A) (hl : ‖l‖ ≤ B)
    (hkx : (causalRelation d).Precedes k x) (hxl : (causalRelation d).Precedes x l)
    (i : Fin 1 ⊕ Fin d) : |x i| ≤ 2 * A + B := by
  have hleft := (causallyFollows_iff_norm k x).mp hkx
  have hright := (causallyFollows_iff_norm x l).mp hxl
  have hk0 := (abs_component_le_norm k (Sum.inl 0)).trans hk
  have hl0 := (abs_component_le_norm l (Sum.inl 0)).trans hl
  have htlo : k (Sum.inl 0) ≤ x (Sum.inl 0) := by
    change ‖(x - k).spatialPart‖ ≤ x (Sum.inl 0) - k (Sum.inl 0) at hleft
    linarith [norm_nonneg (x - k).spatialPart]
  have hthi : x (Sum.inl 0) ≤ l (Sum.inl 0) := by
    change ‖(l - x).spatialPart‖ ≤ l (Sum.inl 0) - x (Sum.inl 0) at hright
    linarith [norm_nonneg (l - x).spatialPart]
  cases i with
  | inl i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      apply abs_le.mpr
      constructor <;> linarith [(abs_le.mp hk0).1, (abs_le.mp hl0).2]
  | inr i =>
      have hd : |x (Sum.inr i) - k (Sum.inr i)| ≤ ‖(x - k).spatialPart‖ := by
        simpa only [Real.norm_eq_abs, Lorentz.Vector.apply_sub] using PiLp.norm_apply_le (x -
          k).spatialPart i
      have hki := (abs_component_le_norm k (Sum.inr i)).trans hk
      change ‖(x - k).spatialPart‖ ≤ x (Sum.inl 0) - k (Sum.inl 0) at hleft
      calc
        |x (Sum.inr i)| = |(x (Sum.inr i) - k (Sum.inr i)) + k (Sum.inr i)| := by
          rw [sub_add_cancel]
        _ ≤ |x (Sum.inr i) - k (Sum.inr i)| + |k (Sum.inr i)| := abs_add_le _ _
        _ ≤ 2 * A + B := by linarith [(abs_le.mp hk0).1, (abs_le.mp hl0).2]

/-- A physical observation time cuts the future of a compact source down to a compact set. -/
lemma isCompact_future_inter_time (c : SpeedOfLight) {K : Set (SpaceTime d)}
    (hK : IsCompact K) (b : Time) :
    IsCompact ((causalRelation d).causalFuture K ∩ {y | (y.time c).val ≤ b.val}) := by
  let e := (SpaceTime.toTimeAndSpace (d := d) c).toHomeomorph
  rw [← (causalRelation d).preimage_causalFuture_image _ e (precedes_iff_toTimeAndSpace c)]
  have he : {y : SpaceTime d | (y.time c).val ≤ b.val} =
      e ⁻¹' {y | 0 ≤ (b -ᵥ y.1 : ℝ)} := by
    ext y
    exact sub_nonneg.symm
  rw [he, ← Set.preimage_inter]
  exact e.isCompact_preimage.mpr (TimeSpace.isCompact_future_inter c (hK.image e.continuous) b)

/-- A physical initial time cuts the past of a compact target down to a compact set. -/
lemma isCompact_past_inter_time (c : SpeedOfLight) {K : Set (SpaceTime d)}
    (hK : IsCompact K) (b : Time) :
    IsCompact ((causalRelation d).causalPast K ∩ {y | b.val ≤ (y.time c).val}) := by
  let e := (SpaceTime.toTimeAndSpace (d := d) c).toHomeomorph
  rw [← (causalRelation d).preimage_causalPast_image _ e (precedes_iff_toTimeAndSpace c)]
  have he : {y : SpaceTime d | b.val ≤ (y.time c).val} =
      e ⁻¹' {y | 0 ≤ (y.1 -ᵥ b : ℝ)} := by
    ext y
    exact sub_nonneg.symm
  rw [he, ← Set.preimage_inter]
  exact e.isCompact_preimage.mpr (TimeSpace.isCompact_past_inter c (hK.image e.continuous) b)

/-- Physical space is proper, hence Minkowski diamonds are compact in every dimension. -/
lemma hasCompactCausalDiamonds (d : ℕ) : (causalRelation d).HasCompactCausalDiamonds :=
  CausalRelation.HasCompactCausalDiamonds.of_isProperMap (causalRelation d)
    ((TimeSpace.hasCompactCausalDiamonds_iff (T := Time) (E := Space d) 1).mpr inferInstance)
    (SpaceTime.toTimeAndSpace 1).toHomeomorph.isProperMap (precedes_iff_toTimeAndSpace 1)

/-- Each event has a compact future observation bound whose causal past is a neighborhood. -/
lemma local_causalPast_bound (p : SpaceTime d) :
    ∃ K : Set (SpaceTime d), IsCompact K ∧ (causalRelation d).causalPast K ∈ 𝓝 p := by
  obtain ⟨K, hK, hp⟩ := exists_compact_mem_nhds p
  exact ⟨K, hK, Filter.mem_of_superset hp (causalRelation d).subset_causalPast⟩

/-- Each event has a compact past observation bound whose causal future is a neighborhood. -/
lemma local_causalFuture_bound (p : SpaceTime d) :
    ∃ K : Set (SpaceTime d), IsCompact K ∧ (causalRelation d).causalFuture K ∈ 𝓝 p := by
  obtain ⟨K, hK, hp⟩ := exists_compact_mem_nhds p
  exact ⟨K, hK, Filter.mem_of_superset hp (causalRelation d).subset_causalFuture⟩
end

end Minkowski
