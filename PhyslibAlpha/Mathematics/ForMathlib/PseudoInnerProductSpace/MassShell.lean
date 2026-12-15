/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Ray
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.FutureCone
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoAdjoint
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Reflection

/-!
# Mass shells and the proper orthochronous group of a Lorentz vector space

The linear isometries of a pseudo-inner product space form a subgroup `isometryGroup E` of the
linear automorphisms, the group of Mathlib's orthogonal maps (`LinearMap.IsOrthogonal`) of the
form.

## i. Overview

In a Lorentz vector space time-oriented by `t`, the **proper orthochronous group**
`properOrthochronousGroup t` consists of the isometries of determinant `1` which map the open future
cone onto itself; for an isometry the last condition is `0 < ⟪f t, t⟫`, and it holds as soon as
`f` maps one future causal vector to a future causal vector.

The **mass shell** `H_m = {p | ⟪p, p⟫ = m², 0 < ⟪p, t⟫}` is preserved by the proper orthochronous
group, and for `m ≠ 0` the group acts transitively on it: the product of the reflections in `p^⊥`
and in `(p + q)^⊥` is a proper orthochronous isometry mapping `p` to `q`. For `m = 0`, `H_0` is
the future light cone without its vertex, and the group acts transitively on it in dimension at
least `3`. When `⟪p, q⟫ ≠ 0`, reflection in `(p - q)^⊥` maps `p` to `q`. Choose a spacelike
normal `s ≠ 0` in the null hyperplane `q^⊥`. Reflection in `s^⊥` fixes `q` and restores the
determinant. A boost connects vectors on the same ray. In dimension `2` the future light cone
has two orbits, the two null rays. In dimension `1` it is empty.

The reflection in the hyperplane `u^⊥` of a non-null `u` is Mathlib's `Module.reflection` of `u`
and `2 ⟪u, ·⟫ / ⟪u, u⟫`, with no new definition; it is an isometry of determinant `-1`
(`Module.linearEquiv_det_reflection`).

* `PseudoInnerProductSpace.isometryGroup E`: the linear isometries of `E`.
* `PseudoInnerProductSpace.properOrthochronousGroup t`: isometries of determinant `1` preserving the
  open future cone of `t`.
* `PseudoInnerProductSpace.massShell t m`: the mass shell `H_m`.

**Invariant measure**

`MassShellMeasure` constructs the frame-independent measure `d^d p / (2 ω_p)` and proves
Lorentz invariance at every mass. `MassShellUnique` uses the transitivity above for uniqueness.

## ii. Key results

* `PseudoInnerProductSpace.mem_isometryGroup_iff_isOrthogonal`: the bridge to Mathlib's orthogonal
  maps of a bilinear form.
* `PseudoInnerProductSpace.isometryGroupEquiv` identifies the subgroup with the self-isometries
  of the metric in Mathlib's `LinearMap.BilinForm.IsometryEquiv`.
* `PseudoInnerProductSpace.mem_properOrthochronousGroup_iff`: isometry, determinant `1`,
  `0 < ⟪f t, t⟫`.
* `PseudoInnerProductSpace.reflection_pseudoInnerSL_apply`,
  `PseudoInnerProductSpace.reflection_pseudoInnerSL_mem_isometryGroup`: reflections.
* `PseudoInnerProductSpace.mapsTo_massShell`: the proper orthochronous group preserves `H_m`.
* `PseudoInnerProductSpace.exists_mem_properOrthochronousGroup_apply_eq`: **transitivity on the
  mass shells** `H_m`, `m ≠ 0`.
* `PseudoInnerProductSpace.exists_mem_properOrthochronousGroup_apply_eq_smul` gives the boost
  diagonal in any null pair, acting trivially on the common orthogonal space.
* `PseudoInnerProductSpace.exists_mem_properOrthochronousGroup_apply_eq_iff_sameRay` and
  `PseudoInnerProductSpace.exists_two_null_rays` classify the two orbits in a Lorentz plane.
* `PseudoInnerProductSpace.exists_mem_properOrthochronousGroup_apply_eq_of_massShell_zero`:
  **transitivity on the future light cone** in dimension at least `3`.
* `PseudoInnerProductSpace.exists_mem_properOrthochronousGroup_apply_eq_of_ne`: transitivity on
  `H_m` whenever `m ≠ 0` or `finrank E ≠ 2`, the exact range.

Beats lgt's `ProperOrthochronousPoincare d` (Physlib's matrix group `SO⁺(1, d)` acting on
`ℝ^{1+d}`, with no transitivity theorem) by holding in every Lorentz vector space, with a
coordinate-free group and an explicit transitive action.

## iii. Table of contents

- A. The isometry group
- B. Time orientation
- C. The proper orthochronous group
- D. Reflections
- E. Mass shells
- F. The future light cone

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 2, p. 51 and Lemma 27 (linear isometries); Chapter 5, Lemmas 26–29 (timecones);
  Chapter 6, Definition 11 (time-orientation-preserving isometries).
* R. F. Streater, A. S. Wightman, *PCT, Spin and Statistics, and All That*, Benjamin (1964) (the
  mass hyperboloids and the restricted Lorentz group).
-/

@[expose] public section

open Module Set Pointwise

namespace PseudoInnerProductSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E] {t p q u v w : E} {m : ℝ} {f g : E ≃ₗ[ℝ] E}

/-!
## A. The isometry group
-/

variable (E) in
/-- The linear isometries of a pseudo-inner product space: the automorphisms `f` with
`⟪f v, f w⟫ = ⟪v, w⟫` (O'Neill, Chapter 2, p. 51). -/
def isometryGroup : Subgroup (E ≃ₗ[ℝ] E) where
  carrier := {f | ∀ v w, pseudoInner ℝ (f v) (f w) = pseudoInner ℝ v w}
  mul_mem' {f g} hf hg v w := (hf (g v) (g w)).trans (hg v w)
  one_mem' _ _ := rfl
  inv_mem' {f} hf v w := (hf (f.symm v) (f.symm w)).symm.trans
    (by rw [f.apply_symm_apply, f.apply_symm_apply])

@[simp]
lemma mem_isometryGroup :
    f ∈ isometryGroup E ↔ ∀ v w, pseudoInner ℝ (f v) (f w) = pseudoInner ℝ v w :=
  Iff.rfl

/-- An isometry preserves the form. -/
lemma pseudoInner_map_map (hf : f ∈ isometryGroup E) (v w : E) :
    pseudoInner ℝ (f v) (f w) = pseudoInner ℝ v w :=
  hf v w

/-- The isometry group is the group of Mathlib's orthogonal maps of the bilinear form. -/
lemma mem_isometryGroup_iff_isOrthogonal :
    f ∈ isometryGroup E ↔ (pseudoInnerSL (𝕜 := ℝ) (E := E)).toBilinForm.IsOrthogonal f :=
  isOrthogonal_toBilinForm_iff.symm

variable (E) in
/-- The isometry subgroup and Mathlib's bundled self-isometries of the metric have the same
underlying linear equivalences, in every signature and dimension. -/
def isometryGroupEquiv :
    isometryGroup E ≃ (metricForm (V := E)).IsometryEquiv (metricForm (V := E)) where
  toFun f := ⟨f.val, f.property⟩
  invFun f := ⟨f.toLinearEquiv, f.map_app'⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Passing to the bundled isometry preserves the underlying linear equivalence. -/
@[simp]
lemma isometryGroupEquiv_toLinearEquiv (f : isometryGroup E) :
    (isometryGroupEquiv E f).toLinearEquiv = f.val :=
  rfl

/-- Forgetting the bundled isometry gives its original linear equivalence. -/
@[simp]
lemma isometryGroupEquiv_symm_val
    (f : (metricForm (V := E)).IsometryEquiv (metricForm (V := E))) :
    ((isometryGroupEquiv E).symm f).val = f.toLinearEquiv :=
  rfl

/-- The point reflection `v ↦ -v` is an isometry. -/
lemma neg_mem_isometryGroup : LinearEquiv.neg ℝ ∈ isometryGroup E := fun v w ↦ by
  simp

/-!
## B. Time orientation
-/

section Orientation

variable (hE : coindex E = 1) (ht : IsTimelike t)
include hE ht

/-- An isometry mapping one future causal vector to a future causal vector preserves the time
orientation: `0 < ⟪f t, t⟫`. Otherwise `f t` is past timelike, while
`⟪f p, f t⟫ = ⟪p, t⟫ > 0` with `f p` future causal. -/
lemma pseudoInner_apply_self_pos (hf : f ∈ isometryGroup E) (hp : IsFutureCausal t p)
    (hfp : IsFutureCausal t (f p)) : 0 < pseudoInner ℝ (f t) t := by
  have hft : IsTimelike (f t) := by rw [IsTimelike, pseudoInner_map_map hf]; exact ht
  rcases hft.isCausal.isFutureCausal_or_neg hE ht with h | h
  · exact h.2
  · have h1 := h.inner_pos_of_isTimelike hE ht (isTimelike_neg_iff.2 hft) hfp
    rw [pseudoInner_neg_left, pseudoInner_map_map hf, real_pseudoInner_comm] at h1
    linarith [hp.2]

/-- An isometry preserving the time orientation maps the open future cone into itself. -/
lemma IsFutureTimelike.apply_of_mem_isometryGroup (hf : f ∈ isometryGroup E)
    (hft : 0 < pseudoInner ℝ (f t) t) (hv : IsFutureTimelike t v) : IsFutureTimelike t (f v) := by
  have hft' : IsFutureTimelike t (f t) :=
    ⟨by rw [IsTimelike, pseudoInner_map_map hf]; exact ht, hft⟩
  refine (isFutureTimelike_congr hE ht.isCausal hft').2 ⟨?_, ?_⟩
  · rw [IsTimelike, pseudoInner_map_map hf]
    exact hv.1
  · rw [pseudoInner_map_map hf]
    exact hv.2

/-- For an isometry, mapping the open future cone onto itself is `0 < ⟪f t, t⟫`. -/
lemma smul_futureTimelike_eq_iff (hf : f ∈ isometryGroup E) :
    f • {v | IsFutureTimelike t v} = {v | IsFutureTimelike t v} ↔
      0 < pseudoInner ℝ (f t) t := by
  refine ⟨fun h ↦ ?_, fun hft ↦ ?_⟩
  · have := h.subset (smul_mem_smul_set (a := f) ht.isFutureTimelike_self)
    exact this.2
  refine Subset.antisymm ?_ fun v hv ↦ ⟨f.symm v, ?_, f.apply_symm_apply v⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hv.apply_of_mem_isometryGroup hE ht hf hft
  have hsymm : f.symm ∈ isometryGroup E := (isometryGroup E).inv_mem hf
  have hu : IsTimelike (f.symm v) := by rw [IsTimelike, pseudoInner_map_map hsymm]; exact hv.1
  rcases hu.isCausal.isFutureCausal_or_neg hE ht with h | h
  · exact ⟨hu, h.2⟩
  · exfalso
    have hneg : IsFutureTimelike t (f (-f.symm v)) :=
      IsFutureTimelike.apply_of_mem_isometryGroup hE ht hf hft
        ⟨isTimelike_neg_iff.2 hu, h.2⟩
    rw [map_neg, f.apply_symm_apply] at hneg
    have := hneg.2
    rw [pseudoInner_neg_left] at this
    linarith [hv.2]

end Orientation

/-!
## C. The proper orthochronous group
-/

/-- The proper orthochronous group of the time orientation of `t`: the linear isometries of
determinant `1` mapping the open future cone of `t` onto itself. -/
noncomputable def properOrthochronousGroup (t : E) : Subgroup (E ≃ₗ[ℝ] E) :=
  isometryGroup E ⊓ LinearEquiv.det.ker ⊓
    MulAction.stabilizer (E ≃ₗ[ℝ] E) {v | IsFutureTimelike t v}

/-- Membership in the proper orthochronous group: an isometry of determinant `1` with
`0 < ⟪f t, t⟫`. -/
lemma mem_properOrthochronousGroup_iff (hE : coindex E = 1) (ht : IsTimelike t) :
    f ∈ properOrthochronousGroup t ↔
      f ∈ isometryGroup E ∧ LinearEquiv.det f = 1 ∧ 0 < pseudoInner ℝ (f t) t := by
  simp only [properOrthochronousGroup, Subgroup.mem_inf, MonoidHom.mem_ker,
    MulAction.mem_stabilizer_iff]
  exact ⟨fun ⟨⟨hf, hd⟩, hs⟩ ↦ ⟨hf, hd, (smul_futureTimelike_eq_iff hE ht hf).1 hs⟩,
    fun ⟨hf, hd, hs⟩ ↦ ⟨⟨hf, hd⟩, (smul_futureTimelike_eq_iff hE ht hf).2 hs⟩⟩

lemma properOrthochronousGroup_le_isometryGroup (t : E) :
    properOrthochronousGroup t ≤ isometryGroup E :=
  inf_le_left.trans inf_le_left

/-- A proper orthochronous isometry maps future timelike vectors to future timelike vectors. -/
lemma IsFutureTimelike.apply_of_mem_properOrthochronousGroup (hE : coindex E = 1)
    (ht : IsTimelike t) (hf : f ∈ properOrthochronousGroup t) (hv : IsFutureTimelike t v) :
    IsFutureTimelike t (f v) :=
  let h := (mem_properOrthochronousGroup_iff hE ht).1 hf
  hv.apply_of_mem_isometryGroup hE ht h.1 h.2.2

/-- The proper orthochronous groups of two timelike vectors in the same time orientation agree. -/
lemma properOrthochronousGroup_congr (hE : coindex E = 1) (ht : IsTimelike t) {t' : E}
    (ht' : IsFutureTimelike t t') : properOrthochronousGroup t = properOrthochronousGroup t' := by
  ext f
  simp only [properOrthochronousGroup, Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
  rw [← coe_futureTimelikeCone hE ht, ← coe_futureTimelikeCone hE ht'.1,
    futureTimelikeCone_congr hE ht ht']

/-!
## D. Reflections
-/

/-- The functional `2 ⟪u, ·⟫ / ⟪u, u⟫` takes the value `2` at a non-null `u`, so Mathlib's
`Module.reflection` of `u` and this functional is the reflection in the hyperplane `u^⊥`,
`v ↦ v - (2 ⟪u, v⟫ / ⟪u, u⟫) u` (`reflection_pseudoInnerSL_apply`). -/
lemma two_div_smul_pseudoInnerSL_apply_self (hu : pseudoInner ℝ u u ≠ 0) :
    ((2 / pseudoInner ℝ u u) • (pseudoInnerSL (𝕜 := ℝ) u : E →L[ℝ] ℝ).toLinearMap) u = 2 := by
  simp [div_mul_cancel₀ _ hu]

/-- The reflection in `u^⊥`: `v ↦ v - (2 ⟪u, v⟫ / ⟪u, u⟫) u`. -/
lemma reflection_pseudoInnerSL_apply (hu : pseudoInner ℝ u u ≠ 0) (v : E) :
    Module.reflection (two_div_smul_pseudoInnerSL_apply_self hu) v =
      v - (2 * pseudoInner ℝ u v / pseudoInner ℝ u u) • u := by
  rw [Module.reflection_apply]
  congr 2
  simp [div_mul_eq_mul_div]

/-- The reflection in `u^⊥` fixes `u^⊥`. -/
lemma reflection_pseudoInnerSL_of_pseudoInner_eq_zero (hu : pseudoInner ℝ u u ≠ 0)
    (hv : pseudoInner ℝ u v = 0) :
    Module.reflection (two_div_smul_pseudoInnerSL_apply_self hu) v = v := by
  rw [reflection_pseudoInnerSL_apply hu, hv, mul_zero, zero_div, zero_smul, sub_zero]

/-- The reflection in `u^⊥` is an isometry. Its determinant is `-1`
(`Module.linearEquiv_det_reflection`). -/
lemma reflection_pseudoInnerSL_mem_isometryGroup (hu : pseudoInner ℝ u u ≠ 0) :
    Module.reflection (two_div_smul_pseudoInnerSL_apply_self hu) ∈ isometryGroup E := fun v w ↦ by
  simp only [reflection_pseudoInnerSL_apply hu, pseudoInner_sub_left, pseudoInner_sub_right,
    real_pseudoInner_smul_left, pseudoInner_smul_right, real_pseudoInner_comm u v]
  field_simp
  ring

/-!
## E. Mass shells
-/

/-- The mass shell `H_m = {p | ⟪p, p⟫ = m², 0 < ⟪p, t⟫}` of the time orientation of `t`. For
`m ≠ 0` it is a hyperboloid sheet in the open future cone; `H_0` is the future light cone without
its vertex. -/
def massShell (t : E) (m : ℝ) : Set E :=
  {p | pseudoInner ℝ p p = m ^ 2 ∧ 0 < pseudoInner ℝ p t}

@[simp]
lemma mem_massShell : p ∈ massShell t m ↔ pseudoInner ℝ p p = m ^ 2 ∧ 0 < pseudoInner ℝ p t :=
  Iff.rfl

@[simp]
lemma massShell_neg (t : E) (m : ℝ) : massShell t (-m) = massShell t m := by
  simp [massShell]

/-- A vector of the mass shell is future causal. -/
lemma IsFutureCausal.of_mem_massShell (hp : p ∈ massShell t m) : IsFutureCausal t p :=
  ⟨⟨hp.1 ▸ sq_nonneg m, fun h ↦ by simp [h] at hp⟩, hp.2⟩

/-- For `m ≠ 0` the mass shell lies in the open future cone. -/
lemma IsFutureTimelike.of_mem_massShell (hm : m ≠ 0) (hp : p ∈ massShell t m) :
    IsFutureTimelike t p :=
  ⟨by rw [IsTimelike, hp.1]; positivity, hp.2⟩

/-- `H_0` is the set of future null vectors. -/
lemma massShell_zero (t : E) :
    massShell t 0 = {p | IsFutureCausal t p ∧ pseudoInner ℝ p p = 0} := by
  ext p
  refine ⟨fun hp ↦ ⟨IsFutureCausal.of_mem_massShell hp, by simpa using hp.1⟩,
    fun hp ↦ ⟨by simpa using hp.2, hp.1.2⟩⟩

/-- The mass shells of two timelike vectors in the same time orientation agree. -/
lemma massShell_congr (hE : coindex E = 1) (ht : IsTimelike t) {t' : E}
    (ht' : IsFutureTimelike t t') (m : ℝ) : massShell t m = massShell t' m := by
  ext p
  refine and_congr_right fun hpp ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ((isFutureCausal_congr hE ht ht').1
      (IsFutureCausal.of_mem_massShell (t := t) ⟨hpp, h⟩)).2
  · exact ((isFutureCausal_congr hE ht ht').2
      (IsFutureCausal.of_mem_massShell (t := t') ⟨hpp, h⟩)).2

/-- The proper orthochronous group preserves the mass shells. -/
lemma mapsTo_massShell (hE : coindex E = 1) (ht : IsTimelike t)
    (hf : f ∈ properOrthochronousGroup t) (m : ℝ) : MapsTo f (massShell t m) (massShell t m) := by
  obtain ⟨hf, -, hft⟩ := (mem_properOrthochronousGroup_iff hE ht).1 hf
  intro p hp
  have hpc := IsFutureCausal.of_mem_massShell hp
  refine ⟨by rw [pseudoInner_map_map hf]; exact hp.1, ?_⟩
  have hft' : IsFutureTimelike t (f t) :=
    ⟨by rw [IsTimelike, pseudoInner_map_map hf]; exact ht, hft⟩
  have hfp : IsFutureCausal (f t) (f p) :=
    ⟨⟨by rw [pseudoInner_map_map hf]; exact hpc.1.1, f.map_ne_zero_iff.2 hpc.ne_zero⟩,
      by rw [pseudoInner_map_map hf]; exact hp.2⟩
  exact ((isFutureCausal_congr hE ht hft').2 hfp).2

/-- **Transitivity on the mass shells.** For `m ≠ 0` the proper orthochronous group acts
transitively on `H_m`: the reflections in `p^⊥` and in `(p + q)^⊥` map `p` to `-p` and then to
`q`, since `⟪p + q, p + q⟫ = 2 ⟪p + q, p⟫`; their product is an isometry of determinant `1`
mapping the future vector `p` to the future vector `q`. -/
lemma exists_mem_properOrthochronousGroup_apply_eq (hE : coindex E = 1) (ht : IsTimelike t)
    (hm : m ≠ 0) (hp : p ∈ massShell t m) (hq : q ∈ massShell t m) :
    ∃ f ∈ properOrthochronousGroup t, f p = q := by
  have := finiteDimensional_of_coindex_eq_one hE
  have hpT := IsFutureTimelike.of_mem_massShell hm hp
  have hqT := IsFutureTimelike.of_mem_massShell hm hq
  have hpq := hpT.add hE ht hqT
  have hpp : pseudoInner ℝ p p ≠ 0 := hpT.1.ne'
  have hpq' : pseudoInner ℝ (p + q) (p + q) ≠ 0 := hpq.1.ne'
  have hfp : (Module.reflection (two_div_smul_pseudoInnerSL_apply_self hpq') *
      Module.reflection (two_div_smul_pseudoInnerSL_apply_self hpp)) p = q := by
    rw [mul_apply_eq_comp, Module.reflection_apply_self, reflection_pseudoInnerSL_apply hpq']
    have hc : 2 * pseudoInner ℝ (p + q) (-p) / pseudoInner ℝ (p + q) (p + q) = -1 := by
      rw [div_eq_iff hpq', pseudoInner_neg_right]
      simp only [pseudoInner_add_left, pseudoInner_add_right, hp.1, hq.1,
        real_pseudoInner_comm p q]
      ring
    rw [hc, neg_one_smul, sub_neg_eq_add, neg_add_cancel_left]
  have hiso : Module.reflection (two_div_smul_pseudoInnerSL_apply_self hpq') *
      Module.reflection (two_div_smul_pseudoInnerSL_apply_self hpp) ∈ isometryGroup E :=
    mul_mem (reflection_pseudoInnerSL_mem_isometryGroup hpq')
      (reflection_pseudoInnerSL_mem_isometryGroup hpp)
  refine ⟨_, (mem_properOrthochronousGroup_iff hE ht).2 ⟨hiso, ?_, ?_⟩, hfp⟩
  · rw [map_mul, Module.linearEquiv_det_reflection, Module.linearEquiv_det_reflection,
      neg_one_mul, neg_neg]
  · exact pseudoInner_apply_self_pos hE ht hiso hpT.isFutureCausal
      (by rw [hfp]; exact hqT.isFutureCausal)

/-!
## F. The future light cone
-/

/-- In dimension at least `3` two vectors have a nonzero common orthogonal vector, by rank-nullity
for `s ↦ (⟪t, s⟫, ⟪k, s⟫)`. -/
lemma exists_ne_zero_pseudoInner_eq_zero [FiniteDimensional ℝ E] (hdim : 3 ≤ finrank ℝ E)
    (t k : E) : ∃ s, s ≠ 0 ∧ pseudoInner ℝ t s = 0 ∧ pseudoInner ℝ k s = 0 := by
  let L : E →ₗ[ℝ] ℝ × ℝ := (pseudoInnerSL (𝕜 := ℝ) t : E →L[ℝ] ℝ).toLinearMap.prod
    (pseudoInnerSL (𝕜 := ℝ) k : E →L[ℝ] ℝ).toLinearMap
  have h := LinearMap.finrank_range_add_finrank_ker L
  have h2 : finrank ℝ (LinearMap.range L) ≤ 2 :=
    (Submodule.finrank_le _).trans (by simp)
  have hker : LinearMap.ker L ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at h
    omega
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨s, hs0, congrArg Prod.fst (LinearMap.mem_ker.1 hs),
    congrArg Prod.snd (LinearMap.mem_ker.1 hs)⟩

/-- Reflection in `(p - q)ᗮ` exchanges nonorthogonal isotropic vectors and fixes their common
orthogonal space pointwise. -/
lemma exists_mem_isometryGroup_swap_of_isotropic_pair [FiniteDimensional ℝ E]
    (hp0 : pseudoInner ℝ p p = 0) (hq0 : pseudoInner ℝ q q = 0) (hpq : pseudoInner ℝ p q ≠ 0) :
    ∃ f ∈ isometryGroup E, LinearEquiv.det f = -1 ∧ f p = q ∧ f q = p ∧
      ∀ v, pseudoInner ℝ p v = 0 → pseudoInner ℝ q v = 0 → f v = v := by
  have hu : pseudoInner ℝ (p - q) (p - q) ≠ 0 := by
    rw [pseudoInner_sub_left, pseudoInner_sub_right, pseudoInner_sub_right, hp0, hq0,
      real_pseudoInner_comm p q]
    intro h
    exact hpq (by linarith)
  have hfp : Module.reflection (two_div_smul_pseudoInnerSL_apply_self hu) p = q := by
    have hc : 2 * pseudoInner ℝ (p - q) p / pseudoInner ℝ (p - q) (p - q) = 1 := by
      rw [div_eq_one_iff_eq hu]
      simp only [pseudoInner_sub_left, pseudoInner_sub_right, hp0, hq0, real_pseudoInner_comm p q]
      ring
    rw [reflection_pseudoInnerSL_apply hu, hc, one_smul, sub_sub_cancel]
  refine ⟨_, reflection_pseudoInnerSL_mem_isometryGroup hu, Module.linearEquiv_det_reflection _,
    hfp, ?_, fun v hpv hqv ↦ reflection_pseudoInnerSL_of_pseudoInner_eq_zero hu ?_⟩
  · exact (congrArg (Module.reflection (two_div_smul_pseudoInnerSL_apply_self hu)) hfp).symm.trans
      (Module.involutive_reflection _ p)
  · rw [pseudoInner_sub_left, hpv, hqv, sub_self]

/-- **Null-coordinate boost**. On the null pair `p, q` the matrix is `diag(a, a⁻¹)`, for
`a > 0`. The two reflections exchange `p` with `q` and then `q` with `a • p`. -/
lemma exists_mem_properOrthochronousGroup_apply_eq_smul (hE : coindex E = 1)
    (ht : IsTimelike t) (hp : p ∈ massShell t 0) (hq : pseudoInner ℝ q q = 0)
    (hpq : pseudoInner ℝ p q ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ f ∈ properOrthochronousGroup t, f p = a • p ∧ f q = a⁻¹ • q ∧
      ∀ v, pseudoInner ℝ p v = 0 → pseudoInner ℝ q v = 0 → f v = v := by
  have := finiteDimensional_of_coindex_eq_one hE
  have hp0 : pseudoInner ℝ p p = 0 := by simpa using hp.1
  obtain ⟨f, hf, df, fp, fq, fv⟩ := exists_mem_isometryGroup_swap_of_isotropic_pair hp0 hq hpq
  have hap : pseudoInner ℝ (a • p) (a • p) = 0 := by rw [pseudoInner_smul_self, hp0, mul_zero]
  have haq : pseudoInner ℝ (a • p) q ≠ 0 := by
    rw [real_pseudoInner_smul_left]
    exact mul_ne_zero ha.ne' hpq
  obtain ⟨g, hg, dg, gp, gq, gv⟩ := exists_mem_isometryGroup_swap_of_isotropic_pair hap hq haq
  have hfp : (g * f) p = a • p := by rw [mul_apply_eq_comp, fp, gq]
  have hiso : g * f ∈ isometryGroup E := mul_mem hg hf
  have hpc := IsFutureCausal.of_mem_massShell hp
  refine ⟨_, (mem_properOrthochronousGroup_iff hE ht).2 ⟨hiso, ?_, ?_⟩, hfp, ?_, ?_⟩
  · rw [map_mul, dg, df, neg_one_mul, neg_neg]
  · exact pseudoInner_apply_self_pos hE ht hiso hpc (by rw [hfp]; exact hpc.smul ha)
  · rw [mul_apply_eq_comp, fq, ← gp, map_smul, inv_smul_smul₀ ha.ne']
  · intro v hpv hqv
    rw [mul_apply_eq_comp, fv v hpv hqv, gv v _ hqv]
    rw [real_pseudoInner_smul_left, hpv, mul_zero]

/-- The opposite spatial direction at the same energy gives a transverse future null vector. -/
lemma exists_mem_massShell_zero_pseudoInner_ne_zero (ht : IsTimelike t)
    (hp : p ∈ massShell t 0) : ∃ q ∈ massShell t 0, pseudoInner ℝ p q ≠ 0 := by
  have hc : 0 < pseudoInner ℝ t t := ht
  have hp0 : pseudoInner ℝ p p = 0 := by simpa using hp.1
  have hpt : 0 < pseudoInner ℝ p t := hp.2
  have htp : pseudoInner ℝ t p = pseudoInner ℝ p t := real_pseudoInner_comm p t
  have hk : 0 < 2 * pseudoInner ℝ p t / pseudoInner ℝ t t := div_pos (mul_pos two_pos hpt) hc
  obtain ⟨r, hr⟩ : ∃ r, r = (2 * pseudoInner ℝ p t / pseudoInner ℝ t t) • t - p := ⟨_, rfl⟩
  have hrt : pseudoInner ℝ r t = pseudoInner ℝ p t := by
    rw [hr, pseudoInner_sub_left, real_pseudoInner_smul_left, div_mul_cancel₀ _ hc.ne']
    ring
  have hrr : pseudoInner ℝ r r = 0 := by
    rw [hr]
    simp only [pseudoInner_sub_left, pseudoInner_sub_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, hp0, htp]
    field_simp
    ring
  have hrm : r ∈ massShell t 0 := ⟨by rw [hrr]; ring, by rw [hrt]; exact hpt⟩
  have hpr : pseudoInner ℝ p r ≠ 0 := by
    rw [hr, pseudoInner_sub_right, pseudoInner_smul_right, hp0, sub_zero]
    exact (mul_pos hk hpt).ne'
  exact ⟨r, hrm, hpr⟩

/-- Two future null vectors are orthogonal exactly when they lie on the same ray. -/
lemma sameRay_iff_pseudoInner_eq_zero_of_mem_massShell_zero (hE : coindex E = 1)
    (ht : IsTimelike t) (hp : p ∈ massShell t 0) (hq : q ∈ massShell t 0) :
    SameRay ℝ p q ↔ pseudoInner ℝ p q = 0 := by
  have hp0 : pseudoInner ℝ p p = 0 := by simpa using hp.1
  have hq0 : pseudoInner ℝ q q = 0 := by simpa using hq.1
  constructor
  · intro h
    obtain ⟨a, -, rfl⟩ := h.exists_pos_left (IsFutureCausal.of_mem_massShell hp).ne_zero
      (IsFutureCausal.of_mem_massShell hq).ne_zero
    rw [pseudoInner_smul_right, hp0, mul_zero]
  intro hpq
  set a := pseudoInner ℝ q t / pseudoInner ℝ p t with ha
  have horth : pseudoInner ℝ t (q - a • p) = 0 := by
    rw [real_pseudoInner_comm, pseudoInner_sub_left, real_pseudoInner_smul_left,
      ha, div_mul_cancel₀ _ hp.2.ne', sub_self]
  have heq : q = a • p := by
    by_contra h
    have hneg := inner_self_neg_of_inner_eq_zero hE ht horth (sub_ne_zero.mpr h)
    simp only [pseudoInner_sub_left, pseudoInner_sub_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, real_pseudoInner_comm p q, hpq, hp0, hq0, mul_zero, sub_zero,
      lt_self_iff_false] at hneg
  rw [heq]
  exact SameRay.sameRay_pos_smul_right p (div_pos hq.2 hp.2)

/-- The proper orthochronous group acts transitively along each future null ray in every
dimension. -/
lemma exists_mem_properOrthochronousGroup_apply_eq_of_sameRay (hE : coindex E = 1)
    (ht : IsTimelike t) (hp : p ∈ massShell t 0) (hq : q ∈ massShell t 0) (h : SameRay ℝ p q) :
    ∃ f ∈ properOrthochronousGroup t, f p = q := by
  obtain ⟨a, ha, rfl⟩ := h.exists_pos_left (IsFutureCausal.of_mem_massShell hp).ne_zero
    (IsFutureCausal.of_mem_massShell hq).ne_zero
  obtain ⟨r, hr, hpr⟩ := exists_mem_massShell_zero_pseudoInner_ne_zero ht hp
  obtain ⟨f, hf, hfp, -⟩ := exists_mem_properOrthochronousGroup_apply_eq_smul hE ht hp
    (by simpa using hr.1) hpr ha
  exact ⟨f, hf, hfp⟩

/-- Two future null vectors with `⟪p, q⟫ ≠ 0` lie in one orbit of the proper orthochronous group
in dimension at least `3`: the reflection in `(p - q)^⊥` maps `p` to `q`, and the reflection in
`s^⊥`, `s ≠ 0` orthogonal to `t` and `q`, fixes `q` and restores the determinant. -/
lemma exists_mem_properOrthochronousGroup_apply_eq_of_pseudoInner_ne_zero (hE : coindex E = 1)
    (ht : IsTimelike t) (hdim : 3 ≤ finrank ℝ E) (hp : p ∈ massShell t 0) (hq : q ∈ massShell t 0)
    (hpq : pseudoInner ℝ p q ≠ 0) : ∃ f ∈ properOrthochronousGroup t, f p = q := by
  have := finiteDimensional_of_coindex_eq_one hE
  have hp0 : pseudoInner ℝ p p = 0 := by simpa using hp.1
  have hq0 : pseudoInner ℝ q q = 0 := by simpa using hq.1
  obtain ⟨f, hf, df, hfp, -⟩ := exists_mem_isometryGroup_swap_of_isotropic_pair hp0 hq0 hpq
  obtain ⟨s, hs0, hts, hqs⟩ := exists_ne_zero_pseudoInner_eq_zero hdim t q
  have hs : pseudoInner ℝ s s ≠ 0 := (inner_self_neg_of_inner_eq_zero hE ht hts hs0).ne
  have hgf : (Module.reflection (two_div_smul_pseudoInnerSL_apply_self hs) * f) p = q := by
    rw [mul_apply_eq_comp, hfp, reflection_pseudoInnerSL_of_pseudoInner_eq_zero hs]
    rwa [real_pseudoInner_comm]
  have hiso : Module.reflection (two_div_smul_pseudoInnerSL_apply_self hs) * f ∈ isometryGroup E :=
    mul_mem (reflection_pseudoInnerSL_mem_isometryGroup hs) hf
  refine ⟨_, (mem_properOrthochronousGroup_iff hE ht).2 ⟨hiso, ?_, ?_⟩, hgf⟩
  · rw [map_mul, Module.linearEquiv_det_reflection, df, neg_one_mul, neg_neg]
  · exact pseudoInner_apply_self_pos hE ht hiso (IsFutureCausal.of_mem_massShell hp)
      (by rw [hgf]; exact IsFutureCausal.of_mem_massShell hq)

/-- **Transitivity on the future light cone** in dimension at least three. Boosts act along
each ray, and two reflections connect distinct rays. -/
lemma exists_mem_properOrthochronousGroup_apply_eq_of_massShell_zero (hE : coindex E = 1)
    (ht : IsTimelike t) (hdim : 3 ≤ finrank ℝ E) (hp : p ∈ massShell t 0)
    (hq : q ∈ massShell t 0) : ∃ f ∈ properOrthochronousGroup t, f p = q := by
  by_cases hpq : pseudoInner ℝ p q = 0
  · exact exists_mem_properOrthochronousGroup_apply_eq_of_sameRay hE ht hp hq
      ((sameRay_iff_pseudoInner_eq_zero_of_mem_massShell_zero hE ht hp hq).2 hpq)
  · exact exists_mem_properOrthochronousGroup_apply_eq_of_pseudoInner_ne_zero hE ht hdim hp hq hpq

/-- **The orbits in a Lorentz plane are exactly the future null rays.** In a null basis
`(p, q)`, an isometry taking `p` to `q` has first column `(0, 1)`. Preservation of the pairing
forces the first entry of the second column to be `1`, hence the determinant is `-1`. -/
lemma exists_mem_properOrthochronousGroup_apply_eq_iff_sameRay (hE : coindex E = 1)
    (ht : IsTimelike t) (hdim : finrank ℝ E = 2) (hp : p ∈ massShell t 0)
    (hq : q ∈ massShell t 0) :
    (∃ f ∈ properOrthochronousGroup t, f p = q) ↔ SameRay ℝ p q := by
  refine ⟨?_, exists_mem_properOrthochronousGroup_apply_eq_of_sameRay hE ht hp hq⟩
  rintro ⟨f, hf, hfp⟩
  rw [sameRay_iff_pseudoInner_eq_zero_of_mem_massShell_zero hE ht hp hq]
  by_contra hpq
  have hp0 : pseudoInner ℝ p p = 0 := by simpa using hp.1
  have hq0 : pseudoInner ℝ q q = 0 := by simpa using hq.1
  obtain ⟨b, hb⟩ := exists_basis_of_isotropic_pair hdim hp0 hq0 hpq
  obtain ⟨hiso, hd, -⟩ := (mem_properOrthochronousGroup_iff hE ht).1 hf
  have hb₀ : b 0 = p := by simp [hb]
  have hb₁ : b 1 = q := by simp [hb]
  have hcol : b.repr (f q) 0 = 1 := by
    have h := pseudoInner_map_map hiso p q
    rw [hfp, ← b.sum_repr (f q), Fin.sum_univ_two, hb₀, hb₁, pseudoInner_add_right,
      pseudoInner_smul_right, pseudoInner_smul_right, hq0, mul_zero, add_zero,
      real_pseudoInner_comm p q] at h
    exact mul_right_cancel₀ hpq (h.trans (one_mul _).symm)
  have hdet := congrArg Units.val hd
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two, Units.val_one] at hdet
  have hqrepr : b.repr q = Finsupp.single 1 1 := hb₁ ▸ b.repr_self 1
  norm_num [LinearMap.toMatrix_apply, hb₀, hb₁, hfp, hcol, hqrepr, Finsupp.single_apply] at hdet

/-- Any two noncollinear future null vectors in a Lorentz plane represent all orbits. -/
lemma sameRay_or_sameRay_of_mem_massShell_zero (hE : coindex E = 1) (ht : IsTimelike t)
    (hdim : finrank ℝ E = 2) (hp : p ∈ massShell t 0) (hq : q ∈ massShell t 0)
    (h : ¬ SameRay ℝ p q) {z : E} (hz : z ∈ massShell t 0) :
    SameRay ℝ p z ∨ SameRay ℝ q z := by
  have hpq := mt (sameRay_iff_pseudoInner_eq_zero_of_mem_massShell_zero hE ht hp hq).2 h
  have hp0 : pseudoInner ℝ p p = 0 := by simpa using hp.1
  have hq0 : pseudoInner ℝ q q = 0 := by simpa using hq.1
  obtain ⟨b, hb⟩ := exists_basis_of_isotropic_pair hdim hp0 hq0 hpq
  rw [sameRay_iff_pseudoInner_eq_zero_of_mem_massShell_zero hE ht hp hz,
    sameRay_iff_pseudoInner_eq_zero_of_mem_massShell_zero hE ht hq hz]
  have he : b.repr z 0 • p + b.repr z 1 • q = z := by
    simpa only [Fin.sum_univ_two, hb, Matrix.cons_val_zero, Matrix.cons_val_one] using b.sum_repr z
  have hz0 : pseudoInner ℝ z z = 0 := by simpa using hz.1
  rw [← he] at hz0 ⊢
  simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
    pseudoInner_smul_right, hp0, hq0, real_pseudoInner_comm p q, mul_zero, add_zero, zero_add]
    at hz0 ⊢
  have h : b.repr z 0 * b.repr z 1 * pseudoInner ℝ p q = 0 := by linarith
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hpq) with h | h <;> simp [h]

/-- In a Lorentz plane two distinct future null rays exhaust the massless shell. -/
lemma exists_two_null_rays (hE : coindex E = 1) (ht : IsTimelike t)
    (hdim : finrank ℝ E = 2) :
    ∃ p ∈ massShell t 0, ∃ q ∈ massShell t 0, ¬ SameRay ℝ p q ∧
      ∀ z ∈ massShell t 0, SameRay ℝ p z ∨ SameRay ℝ q z := by
  obtain ⟨p, hp, hp0, -⟩ := exists_isNull_inner_nonpos hE ht hdim.ge
    (not_isFutureTimelike_zero (t := t))
  have hpm : p ∈ massShell t 0 := ⟨by simpa using hp0, hp.2⟩
  obtain ⟨q, hq, hpq⟩ := exists_mem_massShell_zero_pseudoInner_ne_zero ht hpm
  have h := mt (sameRay_iff_pseudoInner_eq_zero_of_mem_massShell_zero hE ht hpm hq).1 hpq
  exact ⟨p, hpm, q, hq, h, fun _ ↦ sameRay_or_sameRay_of_mem_massShell_zero hE ht hdim hpm hq h⟩

/-- **Transitivity on every mass shell.** The proper orthochronous group acts transitively on
`H_m` whenever `m ≠ 0` or `finrank E ≠ 2`. In `ℝ^{1, 1}` the two future
null rays are distinct orbits (`Counterexample.MassShell.not_exists_apply_eq`). In dimension `1`
the light cone `H_0` is empty. -/
lemma exists_mem_properOrthochronousGroup_apply_eq_of_ne (hE : coindex E = 1)
    (ht : IsTimelike t) (h : m ≠ 0 ∨ finrank ℝ E ≠ 2) (hp : p ∈ massShell t m)
    (hq : q ∈ massShell t m) : ∃ f ∈ properOrthochronousGroup t, f p = q := by
  rcases eq_or_ne m 0 with rfl | hm
  · have := finiteDimensional_of_coindex_eq_one hE
    have h1 := coindex_le_finrank E
    have h2 : finrank ℝ E ≠ 2 := h.resolve_left fun h0 ↦ h0 rfl
    rcases (by omega : finrank ℝ E = 1 ∨ 3 ≤ finrank ℝ E) with h1 | h3
    · exfalso
      obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' t ht.ne_zero).1 h1 p
      have hpp := hp.1
      rw [pseudoInner_smul_self] at hpp
      have hc0 : c = 0 := by
        by_contra hc0
        have : 0 < c * c * pseudoInner ℝ t t := mul_pos (mul_self_pos.2 hc0) ht
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hpp
        linarith
      exact (IsFutureCausal.of_mem_massShell hp).ne_zero (by rw [hc0, zero_smul])
    · exact exists_mem_properOrthochronousGroup_apply_eq_of_massShell_zero hE ht h3 hp hq
  · exact exists_mem_properOrthochronousGroup_apply_eq hE ht hm hp hq

end PseudoInnerProductSpace
