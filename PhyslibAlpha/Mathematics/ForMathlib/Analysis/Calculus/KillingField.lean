/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flat Killing rigidity and potentials

`Convex.apply_sub_of_fderiv_skew` integrates the equation along chords.

## i. Overview

`eventually_eq_affine_of_fderiv_skew` varies an endpoint, giving automatic
  differentiability of the derivative.

## ii. Key results

* `fderiv_fderiv_eq_zero_of_skew` differentiates the skew equation and cycles its
  three arguments. Only the differential of the symmetric part needs to vanish.
* `IsOpen.exists_affine_of_fderiv_skew` gives a single affine expression on each
  connected open domain. The pairing may identify the target with any subspace of
  the dual, including via a constant indefinite metric.
* `IsOpen.exists_locally_hasFDerivAt_of_symmetric` and
  `Convex.exists_contDiffOn_two_of_fderiv_symmetric` distinguish local primitives
  from a single primitive on an open convex domain.
* `IsOpen.exists_hasFDerivAt_iff_polygonal_periods` characterizes exactness of
  a continuous one-form on an arbitrary open domain by its polygonal periods.

## iii. Table of contents

- A. Flat Killing rigidity and potentials

## iv. References

* `Mathlib.Analysis.Convex.Join`
* `Mathlib.Analysis.Calculus.Deriv.AffineMap`
* `Mathlib.Analysis.Calculus.FDeriv.Symmetric`
-/

/-!
## A. Flat Killing rigidity and potentials
-/

public section

open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {X : E → F}
  {B : F →L[ℝ] E →L[ℝ] ℝ}

/-- The diagonal equation only needs to hold along the selected chord, in its
own direction. The pairing may take values in any real normed space. -/
lemma apply_sub_of_fderiv_skew_on_segment
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {B : F →L[ℝ] E →L[ℝ] G}
    {x y : E} (hX : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ X z)
    (hk : ∀ z ∈ segment ℝ x y, B (fderiv ℝ X z (y - x)) (y - x) = 0) :
    B (X y - X x) (y - x) = 0 := by
  let L := B.flip (y - x)
  let c := (AffineMap.lineMap x y : ℝ → E)
  have hc' : Set.MapsTo c (Icc 0 1 : Set ℝ) (segment ℝ x y) :=
    fun _ ht ↦ lineMap_mem_segment ℝ x y ht
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (L ∘ X ∘ c) 0 (Icc 0 1) t := by
    have h := (L.hasFDerivAt.comp (c t)
      (hX _ (hc' ht)).hasFDerivAt).comp_hasDerivAt t
        (AffineMap.hasDerivAt_lineMap (a := x) (b := y))
    have hz : L (fderiv ℝ X (c t) (y - x)) = 0 := hk _ (hc' ht)
    rw [ContinuousLinearMap.comp_apply, hz] at h
    exact h.hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := fun _ ↦ 0)
    (C := 0) hd (fun _ _ ↦ (norm_zero : ‖(0 : G)‖ = 0).le)
  rw [map_sub B, sub_apply]
  simpa [L, c] using norm_le_zero_iff.mp h

/-- The diagonal skew equation propagates from tangent vectors to chords.
Only first derivatives are used, with no regularity of the derivative. -/
lemma Convex.apply_sub_of_fderiv_skew {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : F →L[ℝ] E →L[ℝ] G} (hc : Convex ℝ s)
    (hX : ∀ x ∈ s, DifferentiableAt ℝ X x)
    (hk : ∀ x ∈ s, ∀ v, B (fderiv ℝ X x v) v = 0)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : B (X y - X x) (y - x) = 0 :=
  apply_sub_of_fderiv_skew_on_segment
    (fun z hz ↦ hX z (hc.segment_subset hx hy hz))
    (fun z hz ↦ hk z (hc.segment_subset hx hy hz) _)

/-- A differentiable field with skew derivative equals its first-order Taylor
polynomial locally. Vary one end of the chord while keeping the other fixed. -/
lemma eventually_eq_affine_of_fderiv_skew (hB : Function.Injective B) {x : E}
    (hX : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ X y)
    (hk : ∀ᶠ y in 𝓝 x, ∀ v w, B (fderiv ℝ X y v) w + B (fderiv ℝ X y w) v = 0) :
    X =ᶠ[𝓝 x] fun y ↦ X x + fderiv ℝ X x (y - x) := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hX.and hk)
  have h₀ (y) (hy : y ∈ Metric.ball x r) (v) : B (fderiv ℝ X y v) v = 0 := by
    linarith [(h hy).2 v v]
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have he : (fun z ↦ B (X y - X z) (y - z)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [Metric.ball_mem_nhds x hr] with z hz
    exact (convex_ball x r).apply_sub_of_fderiv_skew (fun a ha ↦ (h ha).1) h₀ hz hy
  have h₁ := (B.hasFDerivAt.comp x
    (hX.self_of_nhds.hasFDerivAt.const_sub (X y))).clm_apply
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_sub y)
  have h₂ := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq he
  apply hB
  ext v
  have hv := DFunLike.congr_fun (h₁.unique h₂) v
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    id_eq, add_apply, zero_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg] at hv
  rw [map_sub B, sub_apply] at hv
  rw [map_add, add_apply]
  linarith [hk.self_of_nhds v (y - x)]

/-- A differentiable field with skew derivative is twice differentiable. -/
lemma differentiableAt_fderiv_of_skew (hB : Function.Injective B) {x : E}
    (hX : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ X y)
    (hk : ∀ᶠ y in 𝓝 x, ∀ v w, B (fderiv ℝ X y v) w + B (fderiv ℝ X y w) v = 0) :
    DifferentiableAt ℝ (fderiv ℝ X) x := by
  refine (differentiableAt_const (fderiv ℝ X x)).congr_of_eventuallyEq ?_
  have he := eventually_eq_affine_of_fderiv_skew hB hX hk
  filter_upwards [he.eventuallyEq_nhds] with z hz
  rw [hz.fderiv_eq]
  simpa using (((fderiv ℝ X x).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x)).const_add (X x)).fderiv

/-- **Flat Killing rigidity at a point**. Symmetry of the first two arguments of
the lowered second derivative and antisymmetry of the last two imply vanishing. -/
lemma fderiv_fderiv_eq_zero_of_skew (hB : Function.Injective B) {x : E}
    (hX : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ X y)
    (hk : ∀ v w, HasFDerivAt (𝕜 := ℝ)
      (fun y ↦ B (fderiv ℝ X y v) w + B (fderiv ℝ X y w) v) 0 x) :
    fderiv ℝ (fderiv ℝ X) x = 0 := by
  by_cases hd : DifferentiableAt ℝ (fderiv ℝ X) x
  case neg => exact fderiv_zero_of_not_differentiableAt hd
  let D := fderiv ℝ (fderiv ℝ X) x
  have hs : ∀ u v, D u v = D v u :=
    second_derivative_symmetric_of_eventually (hX.mono fun _ hy ↦ hy.hasFDerivAt)
      hd.hasFDerivAt
  have h (u v w : E) : B (D u v) w + B (D u w) v = 0 := by
    let L (a b : E) := (B.flip b).comp (ContinuousLinearMap.apply ℝ F a)
    have h₁ := ((L v w + L w v).hasFDerivAt.comp x hd.hasFDerivAt)
    exact DFunLike.congr_fun (h₁.unique (hk v w)) u
  ext u v
  apply hB
  ext w
  have h₁ := h u v w
  have h₂ := h v w u
  have h₃ := h w u v
  rw [hs v u] at h₂
  rw [hs w u, hs w v] at h₃
  simp only [zero_apply, map_zero]
  dsimp only [D] at h₁ h₂ h₃
  linarith

/-- **Affine rigidity** for a flat Killing field. The derivative is constant and
skew on a connected open domain, without convexity or any regularity beyond differentiability. -/
lemma IsOpen.exists_affine_of_fderiv_skew (hs : IsOpen s) (hc : IsPreconnected s)
    (hB : Function.Injective B) (hX : DifferentiableOn ℝ X s)
    (hk : ∀ x ∈ s, ∀ v w, B (fderiv ℝ X x v) w + B (fderiv ℝ X x w) v = 0) :
    ∃ (A : E →L[ℝ] F) (b : F), (∀ v w, B (A v) w + B (A w) v = 0) ∧
      ∀ x ∈ s, fderiv ℝ X x = A ∧ X x = A x + b := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨0, 0, by simp⟩
  have hd : DifferentiableOn ℝ (fderiv ℝ X) s := by
    intro x hx
    have hs' : ∀ᶠ y in 𝓝 x, y ∈ s := hs.mem_nhds hx
    exact (differentiableAt_fderiv_of_skew hB
      (hs'.mono fun y hy ↦ hX.differentiableAt (hs.mem_nhds hy))
      (hs'.mono fun y hy ↦ hk y hy)).differentiableWithinAt
  have hz : EqOn (fderiv ℝ (fderiv ℝ X)) 0 s := by
    intro x hx
    refine fderiv_fderiv_eq_zero_of_skew hB ?_ ?_
    · filter_upwards [hs.mem_nhds hx] with y hy using hX.differentiableAt (hs.mem_nhds hy)
    · intro v w
      refine (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [hs.mem_nhds hx] with y hy using hk y hy v w
  let A := fderiv ℝ X p
  have hA (x) (hx : x ∈ s) : fderiv ℝ X x = A :=
    hs.is_const_of_fderiv_eq_zero hc hd hz hx hp
  obtain ⟨b, hb⟩ := hs.exists_eq_add_of_fderiv_eq hc hX A.differentiable.differentiableOn
    (fun x hx ↦ (hA x hx).trans A.fderiv.symm)
  exact ⟨A, b, hk p hp, fun x hx ↦ ⟨hA x hx, hb hx⟩⟩

/-- Reconstruction from the first jet at any point in a preconnected open set.
Openness converts derivatives within the set to ambient derivatives. -/
lemma IsOpen.affine_of_fderiv_skew (hs : IsOpen s) (hc : IsPreconnected s)
    (hB : Function.Injective B) (hX : DifferentiableOn ℝ X s)
    (hk : ∀ x ∈ s, ∀ v w, B (fderiv ℝ X x v) w + B (fderiv ℝ X x w) v = 0)
    {p x : E} (hp : p ∈ s) (hx : x ∈ s) :
    fderiv ℝ X x = fderiv ℝ X p ∧ X x = X p + fderiv ℝ X p (x - p) := by
  obtain ⟨A, b, -, h⟩ := hs.exists_affine_of_fderiv_skew hc hB hX hk
  rw [(h x hx).1, (h p hp).1, (h x hx).2, (h p hp).2, map_sub]
  exact ⟨rfl, by abel⟩

variable {ω : E → E →L[ℝ] F} [CompleteSpace F]

/-- A differentiable closed one-form on an open set has a primitive near each point. -/
lemma IsOpen.exists_locally_hasFDerivAt_of_symmetric (hs : IsOpen s)
    (hω : DifferentiableOn ℝ ω s)
    (hd : ∀ a ∈ s, ∀ u v, fderiv ℝ ω a u v = fderiv ℝ ω a v u) (x : E) (hx : x ∈ s) :
    ∃ f : E → F, ∀ᶠ y in 𝓝 x, HasFDerivAt f (ω y) y := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  obtain ⟨f, hf⟩ := (convex_ball x r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball (hω.mono h) (fun a ha ↦ hd a (h ha))
  exact ⟨f, Filter.mem_of_superset (Metric.ball_mem_nhds x hr) hf⟩

/-- A closed C¹ one-form on an open convex set has a global C² potential there. -/
lemma Convex.exists_contDiffOn_two_of_fderiv_symmetric (hc : Convex ℝ s) (hs : IsOpen s)
    (hω : ContDiffOn ℝ 1 ω s)
    (hd : ∀ a ∈ s, ∀ u v, fderiv ℝ ω a u v = fderiv ℝ ω a v u) :
    ∃ f : E → F, ContDiffOn ℝ 2 f s ∧ ∀ x ∈ s, HasFDerivAt f (ω x) x := by
  obtain ⟨f, hf⟩ := hc.exists_forall_hasFDerivAt_of_fderiv_symmetric hs
    (hω.differentiableOn one_ne_zero) hd
  refine ⟨f, ?_, hf⟩
  rw [← one_add_one_eq_two, contDiffOn_succ_iff_fderiv_of_isOpen hs]
  exact ⟨fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt, by simp,
    hω.congr fun x hx ↦ (hf x hx).fderiv⟩

/-- Integrating along the radius from the star centre gives a primitive. For each
endpoint, the convex hull of the centre and a small ball suffices for the
convex Poincaré lemma. The derivative of the form need not be continuous. -/
lemma StarConvex.hasFDerivAt_curveIntegral_segment_of_fderiv_symmetric
    {a : E} (hc : StarConvex ℝ a s) (hs : IsOpen s) (hω : DifferentiableOn ℝ ω s)
    (hd : ∀ x ∈ s, ∀ u v, fderiv ℝ ω x u v = fderiv ℝ ω x v u) {x : E} (hx : x ∈ s) :
    HasFDerivAt (fun y ↦ curveIntegral ω (Path.segment a y)) (ω x) x := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  let t := convexHull ℝ (insert a (Metric.ball x r))
  have ht : t ⊆ s := by
    unfold t
    rw [convexHull_insert ⟨x, Metric.mem_ball_self hr⟩,
      convexHull_eq_self.mpr (convex_ball x r), convexJoin_singleton_left]
    exact iUnion₂_subset fun y hy ↦ hc.segment_subset (h hy)
  have hn : t ∈ 𝓝 x := mem_of_superset (Metric.ball_mem_nhds x hr)
    ((subset_insert _ _).trans (subset_convexHull _ _))
  exact (Convex.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (convex_convexHull _ _)
    (dω := fderiv ℝ ω) (fun y hy ↦
      (hω.differentiableAt (hs.mem_nhds (ht hy))).hasFDerivAt.hasFDerivWithinAt)
    (fun y hy u _ v _ ↦ hd y (ht hy) u v) (subset_convexHull _ _ (mem_insert a _))
    (mem_of_mem_nhds hn)).hasFDerivAt hn

omit [CompleteSpace F] in
/-- On a preconnected open set, primitives with a common normalization coincide. -/
lemma IsOpen.eqOn_of_hasFDerivAt_of_eq (hs : IsOpen s) (hc : IsPreconnected s)
    {f g : E → F} (hf : ∀ x ∈ s, HasFDerivAt f (ω x) x)
    (hg : ∀ x ∈ s, HasFDerivAt g (ω x) x) {a : E} (ha : a ∈ s) (he : f a = g a) :
    EqOn f g s := by
  obtain ⟨c, h⟩ := hs.exists_eq_add_of_fderiv_eq hc
    (fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hf x hx).fderiv.trans (hg x hx).fderiv.symm)
  have hz : c = 0 := add_left_cancel ((h ha).symm.trans (he.trans (add_zero _).symm))
  exact fun x hx ↦ by simpa only [hz, add_zero] using h hx

/-- A closed C¹ form on an open star-shaped domain has a global C² potential,
normalized to vanish at the star centre. -/
lemma StarConvex.exists_contDiffOn_two_of_fderiv_symmetric {a : E}
    (hc : StarConvex ℝ a s) (hs : IsOpen s) (hω : ContDiffOn ℝ 1 ω s)
    (hd : ∀ x ∈ s, ∀ u v, fderiv ℝ ω x u v = fderiv ℝ ω x v u) :
    ∃ f : E → F, f a = 0 ∧ ContDiffOn ℝ 2 f s ∧ ∀ x ∈ s, HasFDerivAt f (ω x) x := by
  let g := fun y ↦ curveIntegral ω (Path.segment a y)
  have hg (x) (hx : x ∈ s) : HasFDerivAt (fun y ↦ g y - g a) (ω x) x :=
    (hc.hasFDerivAt_curveIntegral_segment_of_fderiv_symmetric hs
      (hω.differentiableOn one_ne_zero) hd hx).sub_const _
  refine ⟨_, sub_self _, ?_, hg⟩
  rw [← one_add_one_eq_two, contDiffOn_succ_iff_fderiv_of_isOpen hs]
  exact ⟨fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt, by simp,
    hω.congr fun x hx ↦ (hg x hx).fderiv⟩

/-- The fundamental theorem for a primitive on one segment. -/
lemma curveIntegral_segment_eq_sub_of_hasFDerivAt {a b : E} {f : E → F}
    (hω : ContinuousOn ω (segment ℝ a b))
    (hf : ∀ x ∈ segment ℝ a b, HasFDerivAt f (ω x) x) :
    curveIntegral ω (Path.segment a b) = f b - f a := by
  let c := (AffineMap.lineMap a b : ℝ → E)
  have hc : MapsTo c (uIcc 0 1) (segment ℝ a b) := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ ht ↦ lineMap_mem_segment ℝ a b ht
  have hd (t) (ht : t ∈ uIcc 0 1) : HasDerivAt (f ∘ c) (ω (c t) (b - a)) t :=
    (hf _ (hc ht)).comp_hasDerivAt t (AffineMap.hasDerivAt_lineMap (a := a) (b := b))
  have h : ContinuousOn c (uIcc 0 1) :=
    fun t _ ↦ (AffineMap.hasDerivAt_lineMap (a := a) (b := b) (x := t)).continuousAt
      |>.continuousWithinAt
  rw [curveIntegral_segment]
  simpa [c] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((hω.comp h hc).clm_apply continuousOn_const).intervalIntegrable)

/-- **Polygonal period criterion.** An edge from `(x,u)` to `(y,v)` records
the integral along the segment as `v - u`. The equivalence closure concatenates
and reverses finitely many edges. A closed polygon has zero period exactly
when its lift returns to the same fibre value. No connectedness, local
closedness equation or differentiability of the one-form is required. -/
lemma IsOpen.exists_hasFDerivAt_iff_polygonal_periods (hs : IsOpen s)
    (hω : ContinuousOn ω s) :
    (∃ f : E → F, ∀ x ∈ s, HasFDerivAt f (ω x) x) ↔
      ∀ (x : E) (u v : F), Relation.EqvGen (fun p q : E × F ↦
        segment ℝ p.1 q.1 ⊆ s ∧ q.2 = p.2 + curveIntegral ω (Path.segment p.1 q.1))
        (x, u) (x, v) → u = v := by
  let R := fun x y ↦ segment ℝ x y ⊆ s
  let S := fun p q : E × F ↦ R p.1 q.1 ∧ q.2 = p.2 + curveIntegral ω (Path.segment p.1 q.1)
  constructor
  · rintro ⟨f, hf⟩ x u v h
    have hi {p q} (h : Relation.EqvGen S p q) : p.2 - f p.1 = q.2 - f q.1 := by
      induction h with
      | rel p q h =>
        rw [h.2, curveIntegral_segment_eq_sub_of_hasFDerivAt (hω.mono h.1)
          (fun y hy ↦ hf y (h.1 hy))]
        abel
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    exact sub_left_inj.mp (hi h)
  intro h
  have hl {a b} (hab : Relation.EqvGen R a b) :
      ∃ d : F, ∀ u, Relation.EqvGen S (a, u) (b, u + d) := by
    induction hab with
    | rel a b h =>
      exact ⟨curveIntegral ω (Path.segment a b), fun _ ↦ .rel _ _ ⟨h, rfl⟩⟩
    | refl => exact ⟨0, fun u ↦ by rw [add_zero]; exact .refl _⟩
    | symm a b _ ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨-d, fun u ↦ ?_⟩
      have hh := hd (u + -d)
      rw [neg_add_cancel_right] at hh
      exact .symm _ _ hh
    | trans a b c _ _ ih ij =>
      obtain ⟨d, hd⟩ := ih
      obtain ⟨e, he⟩ := ij
      exact ⟨d + e, fun u ↦ by rw [← add_assoc]; exact .trans _ _ _ (hd u) (he _)⟩
  let a := fun x ↦ (Quot.mk R x).out
  have hr (x : E) : Relation.EqvGen R (a x) x := Quot.eqvGen_exact (Quot.out_eq _)
  choose f hf using fun x ↦ hl (hr x)
  refine ⟨f, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  have hd := HasFDerivAt.curveIntegral_segment_source'
    ((hs.eventually_mem hx).mono fun y hy ↦ hω.continuousAt (hs.mem_nhds hy))
  apply (hd.const_add (f x)).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hxy : R x y :=
    ((convex_ball x r).segment_subset (Metric.mem_ball_self hr) hy).trans hsub
  have ha : a x = a y := congrArg Quot.out (Quot.sound hxy)
  have hx' := hf x 0
  have hy' := hf y 0
  rw [zero_add, ha] at hx'
  rw [zero_add] at hy'
  exact h y _ _ (.trans _ _ _ (.symm _ _ hy') (.trans _ _ _ hx' (.rel _ _ ⟨hxy, rfl⟩)))
