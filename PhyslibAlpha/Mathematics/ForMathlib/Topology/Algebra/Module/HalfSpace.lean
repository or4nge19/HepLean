/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Dual.Lemmas
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Orientation

/-!
# Closed half-spaces of continuous linear forms

For a continuous linear form `ℓ ≠ 0` on a real normed space, this file studies the closed
half-space `{ℓ ≤ c}`, its hyperplane `{ℓ = c}`, and the _polyhedral sets_, finite unions of finite
intersections of closed half-spaces (Bourbaki, *Variétés* 11.3.1).

## i. Overview

A half-space is determined by
its germ at a boundary point, a hyperplane of a `(k + 1)`-dimensional space is parametrized by any
`k`-dimensional space, and near a point lying on at most one of its hyperplanes a polyhedral set
lies in its interior, misses its interior, or is a half-space.

## ii. Key results

* `ContinuousLinearMap.exists_hyperplane_param`: on a space of dimension `k + 1` the hyperplane
  `{ℓ = c}` is `p + L E₁` for an injective `L` from any `k`-dimensional `E₁`, with a unit normal
  `n`, `ℓ n = 1`; `ContinuousLinearMap.exists_hyperplane_data` adds a continuous left inverse of
  `L` and the orientation of `E₁` induced by an orientation of `E` and the normal.
* `ContinuousLinearMap.apply_leftInverse_eq`: on `ker ℓ` that left inverse is a right inverse.
* `ContinuousLinearMap.setOf_le_eq_of_eventuallyEq`: a half-space is determined by its germ at a
  boundary point; `ContinuousLinearMap.interior_setOf_le`: its interior is the open half-space.
* `ContinuousLinearMap.eq_mul_of_setOf_eq_eq`: equal hyperplanes have proportional forms;
  `ContinuousLinearMap.linearIndependent_of_setOf_eq_ne`: two distinct hyperplanes through a common
  point have independent forms; `ContinuousLinearMap.apply_eq_mul_of_comp_eq_zero`: a form
  vanishing on the kernel of `ℓ₀` is a multiple of it.
* `mem_and_notMem_interior_of_eventuallyEq_setOf_le`: where a set `P` agrees near `x` with
  `{ℓ ≤ c}` and `ℓ x = c`, the point lies in `P`, not in its interior, and in the closure of its
  interior; `ContinuousLinearMap.pos_of_eventually_notMem_of_eventuallyEq`: every direction whose
  nearby rays leave `P` has `ℓ > 0`.
* `exists_isOpen_polyhedron_trichotomy`: a point lying on at most one hyperplane of
  `⋃ i, ⋂ j, {ℓ i j ≤ c i j}` has an open neighbourhood contained in the interior of the
  polyhedral set, or disjoint from that interior, or on which the set agrees with one of its
  constraint half-spaces (with either orientation).
* `isOpen_setOf_eventuallyEq_nhds`, `eventuallyEq_of_inter_eq`: the points near which `P` agrees
  with `S` form an open set, and sets agreeing on an open set agree near its points.

## iii. Table of contents

- A. Closed half-spaces of continuous linear forms

## iv. References

* `Mathlib.Analysis.Normed.Module.FiniteDimension`
* `Mathlib.Topology.Algebra.Module.FiniteDimension`
-/

/-!
## A. Closed half-spaces of continuous linear forms
-/

@[expose] public section

open Set Filter Module Function
open scoped Topology

section Germs

variable {X : Type*} [TopologicalSpace X]

/-- The points near which `P` agrees with a fixed set form an open set. -/
lemma isOpen_setOf_eventuallyEq_nhds (P S : Set X) : IsOpen {x | P =ᶠ[𝓝 x] S} :=
  isOpen_iff_mem_nhds.2 fun _ hx ↦ Eventually.eventually_nhds hx

/-- On an open set where two sets agree, they agree near each point. -/
lemma eventuallyEq_of_inter_eq {P S U : Set X} (hU : IsOpen U) (h : P ∩ U = S ∩ U) {x : X}
    (hx : x ∈ U) : P =ᶠ[𝓝 x] S :=
  eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ ⟨fun hzP ↦ (h ▸ ⟨hzP, hz⟩ : z ∈ S ∩ U).1,
    fun hzS ↦ (h.symm ▸ ⟨hzS, hz⟩ : z ∈ P ∩ U).1⟩

end Germs

section HalfSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {k : ℕ}

/-- A nonzero form has a vector on which it is `1`. -/
lemma ContinuousLinearMap.exists_apply_eq_one {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    ∃ n, ℓ n = 1 := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hℓ
  refine ⟨(ℓ v)⁻¹ • v, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (by simpa using hv)]

/-- A form vanishing on the kernel of `ℓ` is a multiple of `ℓ`: `ℓ' = (ℓ' n) • ℓ` for any `n`
with `ℓ n = 1`. -/
lemma ContinuousLinearMap.apply_eq_mul_of_forall_eq_zero {ℓ ℓ' : E →L[ℝ] ℝ} {n : E}
    (hn : ℓ n = 1) (h : ∀ v, ℓ v = 0 → ℓ' v = 0) (y : E) : ℓ' y = ℓ' n * ℓ y := by
  have h0 := h (y - ℓ y • n) (by simp [hn])
  rw [map_sub, map_smul, smul_eq_mul] at h0
  linarith

/-- A line through `x` meets two sets agreeing near `x` alike for small times. -/
lemma Filter.EventuallyEqSet.eventually_add_smul_mem_iff {A B : Set E} {x : E}
    (h : A =ᶠ[𝓝 x] B) (v : E) : ∀ᶠ t in 𝓝 (0 : ℝ), (x + t • v ∈ A ↔ x + t • v ∈ B) :=
  ((by fun_prop : Continuous fun t : ℝ ↦ x + t • v).tendsto' 0 x (by simp)).eventually h.mem_iff

/-- A half-space is determined by its germ at a boundary point: if `{ℓ ≤ c}` and
`{ℓ' ≤ c'}` agree near a point of `{ℓ = c}`, `ℓ ≠ 0`, they are equal. -/
lemma ContinuousLinearMap.setOf_le_eq_of_eventuallyEq {ℓ ℓ' : E →L[ℝ] ℝ} {c c' : ℝ} {x : E}
    (hℓ : ℓ ≠ 0) (hx : ℓ x = c) (h : {y | ℓ y ≤ c} =ᶠ[𝓝 x] {y | ℓ' y ≤ c'}) :
    {y | ℓ y ≤ c} = {y | ℓ' y ≤ c'} := by
  obtain ⟨n, hn⟩ := ContinuousLinearMap.exists_apply_eq_one hℓ
  have hline : ∀ v : E, ∀ᶠ t in 𝓝 (0 : ℝ), (t * ℓ v ≤ 0 ↔ ℓ' x + t * ℓ' v ≤ c') := fun v ↦
    (h.eventually_add_smul_mem_iff v).mono fun t ht ↦ by simpa [hx] using ht
  have hcont : ∀ v : E, Tendsto (fun t : ℝ ↦ ℓ' x + t * ℓ' v) (𝓝 0) (𝓝 (ℓ' x)) := fun v ↦
    (by fun_prop : Continuous fun t : ℝ ↦ ℓ' x + t * ℓ' v).tendsto' 0 _ (by simp)
  have hcx : ℓ' x = c' := by
    rcases lt_trichotomy (ℓ' x) c' with hlt | heq | hgt
    · obtain ⟨t, ⟨h1, h2⟩, ht⟩ := (((hline n).and ((hcont n).eventually
        (gt_mem_nhds hlt))).filter_mono nhdsWithin_le_nhds |>.and
          (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      rw [hn, mul_one] at h1
      exact absurd (h1.2 h2.le) (by linarith [(ht : 0 < t)])
    · exact heq
    · obtain ⟨t, ⟨h1, h2⟩, ht⟩ := (((hline n).and ((hcont n).eventually
        (lt_mem_nhds hgt))).filter_mono nhdsWithin_le_nhds |>.and
          (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
      rw [hn, mul_one] at h1
      exact absurd (h1.1 (ht : t < 0).le) (not_le.2 h2)
  have hcone : ∀ v, ℓ v ≤ 0 ↔ ℓ' v ≤ 0 := fun v ↦ by
    obtain ⟨t, h1, ht⟩ := ((hline v).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    rw [hcx] at h1
    exact ⟨fun hv ↦ by nlinarith [h1.1 (mul_nonpos_of_nonneg_of_nonpos (ht : 0 < t).le hv),
      (ht : 0 < t)], fun hv ↦ by nlinarith [h1.2 (by nlinarith [(ht : 0 < t)]), (ht : 0 < t)]⟩
  have hprop := ContinuousLinearMap.apply_eq_mul_of_forall_eq_zero hn fun v hv ↦
    le_antisymm ((hcone v).1 hv.le) (by simpa using (hcone (-v)).1 (by simp [hv]))
  have hpos : 0 < ℓ' n := lt_of_not_ge fun hle ↦ by linarith [(hcone n).2 hle]
  ext y
  simp only [mem_ofPred_eq]
  rw [hprop y, ← hcx, hprop x, hx]
  exact (mul_le_mul_iff_of_pos_left hpos).symm

/-- The interior of a closed half-space is the open one. -/
lemma ContinuousLinearMap.interior_setOf_le {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (c : ℝ) :
    interior {x | ℓ x ≤ c} = {x | ℓ x < c} := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (interior_maximal (fun x (hx : ℓ x < c) ↦ hx.le) (isOpen_lt ℓ.continuous continuous_const))
  obtain ⟨n, hn⟩ := ContinuousLinearMap.exists_apply_eq_one hℓ
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • n ∈ {x | ℓ x ≤ c} :=
    ((by fun_prop : Continuous fun t : ℝ ↦ x + t • n).tendsto' 0 x (by simp)).eventually
      (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact lt_of_lt_of_le (by linarith [(ht0 : 0 < t)])
    (by simpa [hn] using (ht : ℓ (x + t • n) ≤ c) : ℓ x + t ≤ c)

/-- Equal hyperplanes have proportional forms: if `{ℓ' = c'} = {ℓ = c}` and `y` lies on it,
then `ℓ' = (ℓ' n) • ℓ` and `c' = ℓ' n * c` for any `n` with `ℓ n = 1`. -/
lemma ContinuousLinearMap.eq_mul_of_setOf_eq_eq {ℓ ℓ' : E →L[ℝ] ℝ} {c c' : ℝ} {y n : E}
    (hy : ℓ y = c) (hn : ℓ n = 1) (h : {z | ℓ' z = c'} = {z | ℓ z = c}) :
    (∀ z, ℓ' z = ℓ' n * ℓ z) ∧ c' = ℓ' n * c := by
  have hy' : ℓ' y = c' := (h ▸ hy : y ∈ {z | ℓ' z = c'})
  have hz := ContinuousLinearMap.apply_eq_mul_of_forall_eq_zero hn fun v hv ↦ by
    simpa [hy'] using (h ▸ (by simp [hv, hy] : y + v ∈ {z | ℓ z = c}) : y + v ∈ {z | ℓ' z = c'})
  exact ⟨hz, by rw [← hy', hz y, hy]⟩

/-- Two distinct hyperplanes through a common point have independent forms. -/
lemma ContinuousLinearMap.linearIndependent_of_setOf_eq_ne {ℓ ℓ' : E →L[ℝ] ℝ} {c c' : ℝ}
    {x₀ : E} (h₀ : ℓ x₀ = c) (h₀' : ℓ' x₀ = c') (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0)
    (hne : {y | ℓ y = c} ≠ {y | ℓ' y = c'}) :
    LinearIndependent ℝ ![(ℓ : E →ₗ[ℝ] ℝ), (ℓ' : E →ₗ[ℝ] ℝ)] := by
  refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
  have hst' : ∀ y, s * ℓ y + t * ℓ' y = 0 := fun y ↦ by
    simpa using LinearMap.congr_fun hst y
  by_cases ht : t = 0
  · exact ⟨by_contra fun hs ↦ hℓ (ContinuousLinearMap.ext fun y ↦ by simpa [ht, hs] using hst' y),
      ht⟩
  · have hs : s ≠ 0 := fun hs ↦ hℓ' (ContinuousLinearMap.ext fun y ↦ by
      simpa [hs, ht] using hst' y)
    refine absurd (Set.ext fun y ↦ ?_) hne
    simp only [mem_ofPred_eq]
    exact ⟨fun hy ↦ mul_left_cancel₀ ht (by
      linear_combination (hst' y) - (hst' x₀) - s * hy + s * h₀ + t * h₀'),
      fun hy ↦ mul_left_cancel₀ hs (by
        linear_combination (hst' y) - (hst' x₀) - t * hy + s * h₀ + t * h₀')⟩

/-- A flat point (`P` agrees near `x` with `{ℓ ≤ c}`, `ℓ x = c`) lies in `P`, not in its
interior, and in the closure of its interior. -/
lemma mem_and_notMem_interior_of_eventuallyEq_setOf_le {P : Set E} {ℓ : E →L[ℝ] ℝ} {c : ℝ}
    {x : E} (hℓ : ℓ ≠ 0) (hx : ℓ x = c) (h : P =ᶠ[𝓝 x] {y | ℓ y ≤ c}) :
    x ∈ P ∧ x ∉ interior P ∧ ∀ U ∈ 𝓝 x, (U ∩ interior P).Nonempty := by
  have hPx : x ∈ P := (h.mem_iff.self_of_nhds).2 hx.le
  obtain ⟨n, hn⟩ := ContinuousLinearMap.exists_apply_eq_one hℓ
  have hline : Tendsto (fun t : ℝ ↦ x + t • n) (𝓝 0) (𝓝 x) :=
    (by fun_prop : Continuous fun t : ℝ ↦ x + t • n).tendsto' 0 x (by simp)
  have hℓt : ∀ t : ℝ, ℓ (x + t • n) = c + t := fun t ↦ by
    rw [map_add, map_smul, hn, smul_eq_mul, mul_one, hx]
  refine ⟨hPx, fun hint ↦ ?_, fun U hU ↦ ?_⟩
  · obtain ⟨t, ⟨h1, h2⟩, ht⟩ := (((hline.eventually (mem_interior_iff_mem_nhds.1 hint)).and
      (hline.eventually h.mem_iff)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    linarith [(ht : 0 < t), (by simpa [hℓt] using h2.1 h1 : c + t ≤ c)]
  · obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem hU h.mem_iff)
    obtain ⟨t, ht, ht0⟩ := ((hline.eventually (hVo.mem_nhds hxV)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    refine ⟨x + t • n, (hV ht).1, ?_⟩
    refine interior_maximal (t := V ∩ {y | ℓ y < c}) (fun z hz ↦ ((hV hz.1).2).2
      (le_of_lt (α := ℝ) hz.2))
      (hVo.inter (isOpen_lt ℓ.continuous continuous_const)) ⟨ht, ?_⟩
    rw [mem_ofPred_eq, hℓt]
    linarith [(ht0 : t < 0)]

/-- Outward at a flat point: if `P` agrees near `x` with `{ℓ ≤ c}`, `ℓ x = c`, every `u` whose
nearby rays from `x` leave `P` has `ℓ u > 0`. -/
lemma ContinuousLinearMap.pos_of_eventually_notMem_of_eventuallyEq {P : Set E}
    {ℓ : E →L[ℝ] ℝ} {c : ℝ} {x u : E}
    (hx : ℓ x = c) (h : P =ᶠ[𝓝 x] {y | ℓ y ≤ c})
    (hu : ∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∉ P) : 0 < ℓ u := by
  by_contra hle
  have hline : Tendsto (fun t : ℝ ↦ x + t • u) (𝓝[>] 0) (𝓝 x) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ x + t • u).tendsto' 0 x (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := ((hu.self_of_nhds.and (hline.eventually h.mem_iff)).and
    self_mem_nhdsWithin).exists
  refine h1 (h2.2 ?_)
  simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul, hx]
  nlinarith [(ht : 0 < t)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- For `μ < 0`, `μ * (a - b) ≤ 0` exactly when `b ≤ a`. -/
lemma mul_sub_nonpos_iff_of_neg {μ a b : ℝ} (hμ : μ < 0) : μ * (a - b) ≤ 0 ↔ ¬ a < b :=
  ⟨fun h hlt ↦ by nlinarith, fun h ↦ by nlinarith [not_lt.1 h]⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- For `0 < μ`, `μ * (a - b) ≤ 0` exactly when `a ≤ b`. -/
lemma mul_sub_nonpos_iff_of_pos {μ a b : ℝ} (hμ : 0 < μ) : μ * (a - b) ≤ 0 ↔ ¬ b < a :=
  ⟨fun h hlt ↦ by nlinarith, fun h ↦ by nlinarith [not_lt.1 h]⟩

/-- A polyhedron off its skeleton (Bourbaki, *Variétés* 11.3.1): near a point `y` lying on
at most one of the hyperplanes of `⋃ i, ⋂ j, {ℓ i j ≤ c i j}`, the polyhedron fills an open
neighbourhood, misses its interior, or is the closed half-space of one of its constraints, with
either orientation. -/
lemma exists_isOpen_polyhedron_trichotomy {a b : ℕ} {ℓ : Fin a → Fin b → E →L[ℝ] ℝ}
    {c : Fin a → Fin b → ℝ} {y : E}
    (hy : ∀ i j i' j', ℓ i j ≠ 0 → ℓ i' j' ≠ 0 → ℓ i j y = c i j → ℓ i' j' y = c i' j' →
      {z | ℓ i j z = c i j} = {z | ℓ i' j' z = c i' j'}) :
    ∃ U, IsOpen U ∧ y ∈ U ∧
      (U ⊆ interior (⋃ i, ⋂ j, {z | ℓ i j z ≤ c i j}) ∨
        U ∩ interior (⋃ i, ⋂ j, {z | ℓ i j z ≤ c i j}) = ∅ ∨
        ∃ i j, ℓ i j ≠ 0 ∧ ℓ i j y = c i j ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          (⋃ i, ⋂ j, {z | ℓ i j z ≤ c i j}) ∩ U = {z | (s • ℓ i j) z ≤ s * c i j} ∩ U) := by
  set Q := ⋃ i, ⋂ j, {z | ℓ i j z ≤ c i j} with hQ
  have hQc : IsClosed Q := isClosed_iUnion_of_finite fun i ↦ isClosed_iInter fun j ↦
    isClosed_le (ℓ i j).continuous continuous_const
  set U := ⋂ i, ⋂ j, {z | (ℓ i j y < c i j → ℓ i j z < c i j) ∧
    (c i j < ℓ i j y → c i j < ℓ i j z)} with hU
  have hUo : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ by
    by_cases h1 : ℓ i j y < c i j
    · simpa [h1, not_lt.2 h1.le] using isOpen_lt (ℓ i j).continuous continuous_const
    · by_cases h2 : c i j < ℓ i j y
      · simpa [h1, h2] using isOpen_lt continuous_const (ℓ i j).continuous
      · simp [h1, h2]
  have hyU : y ∈ U := by simp [hU]
  -- off the active constraints, membership is constant on `U`
  have hconst : ∀ i j, ¬ (ℓ i j ≠ 0 ∧ ℓ i j y = c i j) → ∀ z ∈ U,
      (ℓ i j z ≤ c i j ↔ ℓ i j y ≤ c i j) := fun i j hij z hz ↦ by
    rcases lt_trichotomy (ℓ i j y) (c i j) with h | h | h
    · exact ⟨fun _ ↦ h.le, fun _ ↦ ((mem_iInter.1 (mem_iInter.1 hz i) j).1 h).le⟩
    · rcases eq_or_ne (ℓ i j) 0 with h0 | h0
      · rw [h0] at h ⊢
        simp
      · exact absurd ⟨h0, h⟩ hij
    · exact ⟨fun h' ↦ absurd ((mem_iInter.1 (mem_iInter.1 hz i) j).2 h) (not_lt.2 h'),
        fun h' ↦ absurd h (not_lt.2 h')⟩
  by_cases hact : ∃ i j, ℓ i j ≠ 0 ∧ ℓ i j y = c i j
  swap
  · simp only [not_exists, not_and] at hact
    have hmem : ∀ z ∈ U, (z ∈ Q ↔ y ∈ Q) := fun z hz ↦ by
      simp only [hQ, mem_iUnion, mem_iInter, mem_ofPred_eq]
      exact exists_congr fun i ↦ forall_congr' fun j ↦
        hconst i j (fun h ↦ hact i j h.1 h.2) z hz
    by_cases hyQ : y ∈ Q
    · exact ⟨U, hUo, hyU, Or.inl (interior_maximal (fun z hz ↦ (hmem z hz).2 hyQ) hUo)⟩
    · exact ⟨U, hUo, hyU, Or.inr (Or.inl (eq_empty_of_forall_notMem fun z hz ↦
        hyQ ((hmem z hz.1).1 (interior_subset hz.2))))⟩
  obtain ⟨i₀, j₀, hℓ₀, hy₀⟩ := hact
  obtain ⟨n, hn⟩ := ContinuousLinearMap.exists_apply_eq_one hℓ₀
  set h := ℓ i₀ j₀
  set c₀ := c i₀ j₀
  -- active constraints are multiples of `h - c₀`
  have hprop : ∀ i j, ℓ i j ≠ 0 → ℓ i j y = c i j → ∀ z,
      (ℓ i j z ≤ c i j ↔ ℓ i j n * (h z - c₀) ≤ 0) := fun i j hij hyij z ↦ by
    obtain ⟨h1, h2⟩ := ContinuousLinearMap.eq_mul_of_setOf_eq_eq hy₀ hn
      (hy i j i₀ j₀ hij hℓ₀ hyij hy₀)
    rw [h1 z, h2, mul_sub, sub_nonpos]
  -- membership on `U` depends only on the sign of `h - c₀`
  have hsat : ∀ z ∈ U, ∀ z' ∈ U, (h z < c₀ ↔ h z' < c₀) → (c₀ < h z ↔ c₀ < h z') →
      (z ∈ Q ↔ z' ∈ Q) := fun z hz z' hz' hlt hgt ↦ by
    simp only [hQ, mem_iUnion, mem_iInter, mem_ofPred_eq]
    refine exists_congr fun i ↦ forall_congr' fun j ↦ ?_
    by_cases hij : ℓ i j ≠ 0 ∧ ℓ i j y = c i j
    · rw [hprop i j hij.1 hij.2 z, hprop i j hij.1 hij.2 z']
      rcases lt_trichotomy (ℓ i j n) 0 with hμ | hμ | hμ
      · rw [mul_sub_nonpos_iff_of_neg hμ, mul_sub_nonpos_iff_of_neg hμ, hlt]
      · simp [hμ]
      · rw [mul_sub_nonpos_iff_of_pos hμ, mul_sub_nonpos_iff_of_pos hμ, hgt]
    · rw [hconst i j hij z hz, hconst i j hij z' hz']
  have hhn : ∀ z (t : ℝ), h (z + t • n) = h z + t := fun z t ↦ by
    rw [map_add, map_smul, hn, smul_eq_mul, mul_one]
  have hline : ∀ z ∈ U, ∀ᶠ t in 𝓝 (0 : ℝ), z + t • n ∈ U := fun z hz ↦
    ((by fun_prop : Continuous fun t : ℝ ↦ z + t • n).tendsto' 0 z (by simp)).eventually
      (hUo.mem_nhds hz)
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  obtain ⟨t, ⟨htp, htm⟩, ht⟩ := (((hline y hyU).and (hneg.eventually (hline y hyU))).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set zp := y + t • n
  set zm := y + (-t) • n
  have hzp : c₀ < h zp := by rw [hhn, hy₀]; linarith [(ht : 0 < t)]
  have hzm : h zm < c₀ := by rw [hhn, hy₀]; linarith [(ht : 0 < t)]
  -- points of `U` off the hyperplane read `Q` at `zp` or `zm`
  have hpos : ∀ z ∈ U, c₀ < h z → (z ∈ Q ↔ zp ∈ Q) := fun z hz hlt ↦
    hsat z hz zp htp ⟨fun h1 ↦ absurd h1 (not_lt.2 hlt.le), fun h1 ↦ absurd h1 (not_lt.2 hzp.le)⟩
      ⟨fun _ ↦ hzp, fun _ ↦ hlt⟩
  have hneg' : ∀ z ∈ U, h z < c₀ → (z ∈ Q ↔ zm ∈ Q) := fun z hz hlt ↦
    hsat z hz zm htm ⟨fun _ ↦ hzm, fun _ ↦ hlt⟩
      ⟨fun h1 ↦ absurd h1 (not_lt.2 hlt.le), fun h1 ↦ absurd h1 (not_lt.2 hzm.le)⟩
  -- points of the hyperplane are limits from either side; `Q` is closed
  have hcl : ∀ z ∈ U, ∀ d : ℝ, d ≠ 0 →
      (∀ᶠ s in 𝓝[>] (0 : ℝ), z + (s * d) • n ∈ Q) → z ∈ Q := fun z hz d hd hev ↦
    hQc.closure_subset (mem_closure_of_tendsto (by
      simpa using ((by fun_prop : Continuous fun s : ℝ ↦ z + (s * d) • n).tendsto' 0 z
        (by simp)).mono_left nhdsWithin_le_nhds) hev)
  have hside : ∀ z ∈ U, h z = c₀ → ∀ d : ℝ, d ≠ 0 →
      (∀ s, 0 < s → z + (s * d) • n ∈ U → z + (s * d) • n ∈ Q) → z ∈ Q :=
    fun z hz hz0 d hd hall ↦ hcl z hz d hd (by
      filter_upwards [(((by fun_prop : Continuous fun s : ℝ ↦ z + (s * d) • n).tendsto' 0 z
        (by simp)).eventually (hUo.mem_nhds hz)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs hs0
      exact hall s hs0 hs)
  by_cases hp : zp ∈ Q <;> by_cases hm : zm ∈ Q
  · refine ⟨U, hUo, hyU, Or.inl (interior_maximal (fun z hz ↦ ?_) hUo)⟩
    rcases lt_trichotomy (h z) c₀ with hlt | heq | hgt
    · exact (hneg' z hz hlt).2 hm
    · exact hside z hz heq 1 one_ne_zero fun s hs hsU ↦ (hpos _ hsU (by
        rw [hhn, heq]; linarith)).2 hp
    · exact (hpos z hz hgt).2 hp
  · refine ⟨U, hUo, hyU, Or.inr (Or.inr ⟨i₀, j₀, hℓ₀, hy₀, -1, Or.inr rfl, ?_⟩)⟩
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, smul_apply, smul_eq_mul]
    refine ⟨fun hz ↦ ⟨?_, hz.2⟩, fun hz ↦ ⟨?_, hz.2⟩⟩
    · by_contra hlt
      exact hm ((hneg' z hz.2 (by linarith)).1 hz.1)
    · have hle : c₀ ≤ h z := by linarith
      rcases hle.lt_or_eq with hgt | heq
      · exact (hpos z hz.2 hgt).2 hp
      · exact hside z hz.2 heq.symm 1 one_ne_zero fun s hs hsU ↦ (hpos _ hsU (by
          rw [hhn, ← heq]; linarith)).2 hp
  · refine ⟨U, hUo, hyU, Or.inr (Or.inr ⟨i₀, j₀, hℓ₀, hy₀, 1, Or.inl rfl, ?_⟩)⟩
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, one_smul, one_mul]
    refine ⟨fun hz ↦ ⟨?_, hz.2⟩, fun hz ↦ ⟨?_, hz.2⟩⟩
    · by_contra hgt
      exact hp ((hpos z hz.2 (not_le.1 hgt)).1 hz.1)
    · rcases hz.1.lt_or_eq with hlt | heq
      · exact (hneg' z hz.2 hlt).2 hm
      · exact hside z hz.2 heq (-1) (by norm_num) fun s hs hsU ↦ (hneg' _ hsU (by
          rw [hhn, heq]; linarith)).2 hm
  · refine ⟨U, hUo, hyU, Or.inr (Or.inl (eq_empty_of_forall_notMem fun z hz ↦ ?_))⟩
    have hzQ : z ∈ Q := interior_subset hz.2
    have heq : h z = c₀ := by
      rcases lt_trichotomy (h z) c₀ with hlt | heq | hgt
      · exact absurd ((hneg' z hz.1 hlt).1 hzQ) hm
      · exact heq
      · exact absurd ((hpos z hz.1 hgt).1 hzQ) hp
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), z + s • n ∈ U ∩ interior Q :=
      ((by fun_prop : Continuous fun s : ℝ ↦ z + s • n).tendsto' 0 z (by simp)).eventually
        ((hUo.inter isOpen_interior).mem_nhds hz)
    obtain ⟨s, hs, hs0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact hp ((hpos _ hs.1 (by rw [hhn, heq]; linarith [(hs0 : 0 < s)])).1
      (interior_subset hs.2))

end HalfSpace

section Hyperplane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {k : ℕ}

/-- A parametrized hyperplane: a nonzero form on a `(k + 1)`-dimensional space has a unit
normal `n`, and its level set `{ℓ = c}` is `p + L E₁` for an injective `L` from any
`k`-dimensional space. -/
lemma ContinuousLinearMap.exists_hyperplane_param [FiniteDimensional ℝ E₁]
    (hk : finrank ℝ E = k + 1) (hk₁ : finrank ℝ E₁ = k) {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (c : ℝ) :
    ∃ (n : E) (L : E₁ →L[ℝ] E) (p : E), ℓ n = 1 ∧ Injective L ∧ (∀ w, ℓ (L w) = 0) ∧
      ℓ p = c := by
  obtain ⟨n, hn⟩ := ContinuousLinearMap.exists_apply_eq_one hℓ
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero
    (fun h ↦ hℓ (ContinuousLinearMap.coe_injective h) : (ℓ : E →ₗ[ℝ] ℝ) ≠ 0)
  let e : E₁ ≃ₗ[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) :=
    LinearEquiv.ofFinrankEq E₁ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) (by omega)
  refine ⟨n, ((LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtype ∘ₗ e.toLinearMap).toContinuousLinearMap,
    c • n, hn,
    fun w w' h ↦ e.injective (Subtype.ext h), fun w ↦ (e w).2, by simp [hn]⟩

/-- A form vanishing on the kernel of `ℓ₀` (`ℓ₀ n = 1`, the kernel `L E₁`) is `(ℓ n) • ℓ₀`. -/
lemma ContinuousLinearMap.apply_eq_mul_of_comp_eq_zero (hk : finrank ℝ E = k + 1)
    (hk₁ : finrank ℝ E₁ = k) {ℓ₀ : E →L[ℝ] ℝ} {n : E} (hn : ℓ₀ n = 1) {L : E₁ →L[ℝ] E}
    (hL : Injective L) (hℓL : ∀ w, ℓ₀ (L w) = 0) {ℓ : E →L[ℝ] ℝ} (h : ∀ w, ℓ (L w) = 0)
    (y : E) : ℓ y = ℓ₀ y * ℓ n := by
  obtain ⟨w, hw⟩ := LinearMap.exists_apply_eq_of_injective hk hk₁ (ℓ := (ℓ₀ : E →ₗ[ℝ] ℝ))
    (fun h ↦ zero_ne_one (by rw [← hn, ← ContinuousLinearMap.coe_coe, h, LinearMap.zero_apply] :
      (0 : ℝ) = 1)) (L := (L : E₁ →ₗ[ℝ] E)) hL hℓL (v := y - ℓ₀ y • n) (by simp [hn])
  rw [ContinuousLinearMap.coe_coe] at hw
  have h1 := congrArg ℓ hw
  rw [h w, map_sub, map_smul, smul_eq_mul] at h1
  linarith

/-- On the kernel of `ℓ`, a left inverse of `L : E₁ → ker ℓ` is a right inverse. -/
lemma ContinuousLinearMap.apply_leftInverse_eq
    (hk : finrank ℝ E = finrank ℝ E₁ + 1) {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {L : E₁ →L[ℝ] E}
    (hL : Injective L) (hℓL : ∀ w, ℓ (L w) = 0) {Linv : E →L[ℝ] E₁}
    (hLinv : ∀ w, Linv (L w) = w) {v : E} (hv : ℓ v = 0) : L (Linv v) = v := by
  obtain ⟨w, rfl⟩ := LinearMap.exists_apply_eq_of_injective hk rfl (ℓ := (ℓ : E →ₗ[ℝ] ℝ))
    (fun h0 ↦ hℓ (ContinuousLinearMap.coe_injective h0)) (L := (L : E₁ →ₗ[ℝ] E)) hL hℓL hv
  rw [ContinuousLinearMap.coe_coe, hLinv]

/-- Data of a parametrized hyperplane `{ℓ = c}`: a unit normal `n`, an injective `L` from
`E₁` onto `ker ℓ` with a continuous left inverse, a base point `p`, and the orientation `ξ` of
`E₁` induced by `ζ₀` and the normal. -/
lemma ContinuousLinearMap.exists_hyperplane_data [FiniteDimensional ℝ E₁]
    (hk : finrank ℝ E = k + 1) (hk₁ : finrank ℝ E₁ = k) {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (c : ℝ)
    (ζ₀ : Orientation ℝ E (Fin (k + 1))) :
    ∃ (n : E) (L : E₁ →L[ℝ] E) (p : E) (Linv : E →L[ℝ] E₁) (ξ : Orientation ℝ E₁ (Fin k)),
      ℓ n = 1 ∧ Injective L ∧ (∀ w, ℓ (L w) = 0) ∧ ℓ p = c ∧ (∀ w, Linv (L w) = w) ∧
        ∀ w, ξ.frameSign w = ζ₀.frameSign (Fin.cons n (⇑L ∘ w)) := by
  obtain ⟨n, L, p, hn, hL, hℓL, hp⟩ := ContinuousLinearMap.exists_hyperplane_param hk hk₁ hℓ c
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective (L : E₁ →ₗ[ℝ] E)
    (LinearMap.ker_eq_bot.2 hL)
  obtain ⟨ξ, hξ⟩ := Orientation.exists_frameSign_eq_frameSign_cons hk hk₁ ζ₀
    (ℓ := (ℓ : E →ₗ[ℝ] ℝ)) hn (L := (L : E₁ →ₗ[ℝ] E)) hL hℓL
  exact ⟨n, L, p, LinearMap.toContinuousLinearMap G, ξ, hn, hL, hℓL, hp,
    fun w ↦ LinearMap.congr_fun hG w, hξ⟩

end Hyperplane
