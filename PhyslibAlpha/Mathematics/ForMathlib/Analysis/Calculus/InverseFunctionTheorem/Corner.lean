/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.Extension
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Straightening a transversal corner

Finitely many functions `F k` with derivatives `ℓ k` at `a` are carried to the coordinate forms by
`y ↦ y - a + R (fun k ↦ F k y - ℓ k (y - a))`, `R` any continuous linear map into `E` from the
coordinates: when `R` is a right inverse of `(ℓ k)_k` (independent `ℓ`,
`LinearIndependent.exists_continuousLinearMap_apply_eq`), `ℓ k` of the map is `F k`, and its
derivative at `a` is the identity whatever `R` is.

## i. Overview

A map `C^n` within a curved corner is then
extended by straightening the corner with the inverse function theorem, extending across the
polyhedral cone (`ContDiffOn.exists_contDiffOn_extension`) and pulling back.

## ii. Key results

* `hasStrictFDerivAt_sub_add_pi_sub`, `contDiffAt_sub_add_pi_sub`: the derivative of the
  straightening is the identity, and it is as smooth as the `F k`.
* `ContDiffOn.exists_contDiffOn_extension_of_linearIndependent_fderiv`: a map `C^n` (`n : ℕ`,
  `1 ≤ n`) within a curved corner `{∀ j, h j ≤ 0}` near `a`, the `h j` continuous at `a` and the
  active ones `C^n` there with independent derivatives, is near `a` the restriction of a map
  `C^n` on a neighbourhood.
* `ContDiffOn.exists_contDiffOn_extension_of_linearIndependent_fderiv_of_eq_zero`: the same at
  the vertex, where every `h j` vanishes.

## iii. Table of contents

- A. Straightening a transversal corner

## iv. References

* `Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff`
-/

/-!
## A. Straightening a transversal corner
-/

@[expose] public section

open Set Filter Function
open scoped Topology

/-- The straightening `y ↦ y - a + R (F y - ℓ (y - a))` has derivative the identity at `a`. -/
lemma hasStrictFDerivAt_sub_add_pi_sub {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] {F : ι → E → 𝕜} {ℓ : ι → E →L[𝕜] 𝕜}
    {a : E} (hF : ∀ k, HasStrictFDerivAt (F k) (ℓ k) a) (R : (ι → 𝕜) →L[𝕜] E) :
    HasStrictFDerivAt (fun y ↦ y - a + R fun k ↦ F k y - ℓ k (y - a))
      (ContinuousLinearMap.id 𝕜 E) a := by
  refine (((hasStrictFDerivAt_id a).sub_const a).add (R.hasStrictFDerivAt.comp a
    (hasStrictFDerivAt_pi.2 fun k ↦ (hF k).sub ((ℓ k).hasStrictFDerivAt.comp a
      ((hasStrictFDerivAt_id a).sub_const a))))).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_id, sub_self, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_pi', zero_apply, add_eq_left]
  exact map_zero R

/-- The straightening `y ↦ y - a + R (F y - ℓ (y - a))` is as smooth at `a` as the `F k`. -/
lemma contDiffAt_sub_add_pi_sub {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] {F : ι → E → 𝕜} (ℓ : ι → E →L[𝕜] 𝕜)
    {a : E} {n : WithTop ℕ∞} (hF : ∀ k, ContDiffAt 𝕜 n (F k) a) (R : (ι → 𝕜) →L[𝕜] E) :
    ContDiffAt 𝕜 n (fun y ↦ y - a + R fun k ↦ F k y - ℓ k (y - a)) a :=
  (contDiffAt_id.sub contDiffAt_const).add (R.contDiff.contDiffAt.comp a
    (contDiffAt_pi.2 fun k ↦ (hF k).sub ((ℓ k).contDiff.contDiffAt.comp a
      (contDiffAt_id.sub contDiffAt_const))))

/-- Extension across a transversal corner at its vertex: a map `C^n` (`n : ℕ`, `1 ≤ n`)
within `{y | ∀ j, h j y ≤ 0} ∩ U`, `U` open, at a point `a ∈ U` where every `h j` vanishes, is
`C^n` and has independent derivatives, is near `a` the restriction of a map `C^n` on a
neighbourhood. -/
lemma ContDiffOn.exists_contDiffOn_extension_of_linearIndependent_fderiv_of_eq_zero
    {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Fintype ι] {h : ι → E → ℝ} {a : E} {n : ℕ} (hn : 1 ≤ n)
    (hh : ∀ j, ContDiffAt ℝ n (h j) a) (ha : ∀ j, h j a = 0)
    (hℓ : LinearIndependent ℝ fun j ↦ fderiv ℝ (h j) a) {U : Set E} (hU : IsOpen U)
    (haU : a ∈ U) {f : E → F} (hf : ContDiffOn ℝ n f ({y | ∀ j, h j y ≤ 0} ∩ U)) :
    ∃ V ∈ 𝓝 a, ∃ G : E → F, ContDiffOn ℝ n G V ∧ EqOn G f ({y | ∀ j, h j y ≤ 0} ∩ V) := by
  obtain ⟨R, hR⟩ := hℓ.exists_continuousLinearMap_apply_eq
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.1 hn
  set Ψ : E → E := fun y ↦ y - a + R fun j ↦ h j y - fderiv ℝ (h j) a (y - a)
  have hΨd : HasFDerivAt Ψ (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) a :=
    (hasStrictFDerivAt_sub_add_pi_sub (fun j ↦ (hh j).hasStrictFDerivAt_fderiv hn0) R).hasFDerivAt
  have hΨc : ContDiffAt ℝ n Ψ a := contDiffAt_sub_add_pi_sub _ hh R
  have hℓΨ : ∀ y j, fderiv ℝ (h j) a (Ψ y) = h j y := fun y j ↦ by
    simp only [Ψ, map_add]
    rw [hR]
    exact add_sub_cancel _ _
  set e := hΨc.toOpenPartialHomeomorph Ψ hΨd hn0
  have hs : a ∈ e.source := hΨc.mem_toOpenPartialHomeomorph_source hΨd hn0
  obtain ⟨W, hWs, hWo, hW0⟩ := mem_nhds_iff.1 (Filter.Eventually.and (e.open_target.mem_nhds
    (hΨc.image_mem_toOpenPartialHomeomorph_target hΨd hn0))
      (((hΨc.to_localInverse hΨd hn0).eventually (by simp)).and
        ((e.tendsto_symm hs).eventually (hU.mem_nhds haU))))
  have hmaps : MapsTo e.symm ({z | ∀ j, fderiv ℝ (h j) a z ≤ 0} ∩ W)
      ({y | ∀ j, h j y ≤ 0} ∩ U) := fun z hz ↦ ⟨fun j ↦ (hℓΨ (e.symm z) j).symm.trans_le
    (le_of_eq_of_le (congrArg (fderiv ℝ (h j) a) (e.right_inv (hWs hz.2).1)) (hz.1 j)),
    (hWs hz.2).2.2⟩
  have hcone : {z | ∀ m, 0 ≤ (fun m ↦ -fderiv ℝ (h ((Fintype.equivFin ι).symm m)) a) m z} =
      {z | ∀ j, fderiv ℝ (h j) a z ≤ 0} := by
    ext z
    simp only [mem_ofPred_eq, neg_apply, neg_nonneg]
    exact ((Fintype.equivFin ι).forall_congr_left (p := fun j ↦ fderiv ℝ (h j) a z ≤ 0)).symm
  obtain ⟨V, hV, G, hG, hGf⟩ := ContDiffOn.exists_contDiffOn_extension
    (ℓ := fun m ↦ -fderiv ℝ (h ((Fintype.equivFin ι).symm m)) a) hWo (f := f ∘ e.symm)
    (hcone ▸ fun z hz ↦ (hf (e.symm z) (hmaps hz)).comp z (hWs hz.2).2.1.contDiffWithinAt hmaps)
    (x₀ := Ψ a) ⟨fun m ↦ neg_nonneg.2 ((hℓΨ a _).trans_le (ha _).le), hW0⟩
  refine ⟨Ψ ⁻¹' V ∩ e.source ∩ {y | ContDiffAt ℝ n Ψ y},
    inter_mem (inter_mem (hΨc.continuousAt.preimage_mem_nhds hV) (e.open_source.mem_nhds hs))
      (hΨc.eventually (by simp)), G ∘ Ψ,
    fun y hy ↦ (hG (Ψ y) hy.1.1).comp y (ContDiffAt.contDiffWithinAt (f := Ψ) hy.2)
      fun z hz ↦ hz.1.1, fun y hy ↦ ?_⟩
  rw [comp_apply, hGf ⟨hcone ▸ fun j ↦ (hℓΨ y j).trans_le (hy.1 j), hy.2.1.1⟩, comp_apply]
  exact congrArg f (e.left_inv hy.2.1.2)

/-- Extension across a transversal corner (Hestenes, through the inverse function theorem): a
map `C^n` (`n : ℕ`, `1 ≤ n`) within `{y | ∀ j, h j y ≤ 0}` on a neighbourhood of `a`, every `h j`
continuous at `a`, the active ones (`h j a = 0`) `C^n` at `a` with independent derivatives, is
near `a` the restriction of a map `C^n` on a neighbourhood. Inactive constraints are strictly
signed near `a`; a positive one leaves nothing to extend. -/
lemma ContDiffOn.exists_contDiffOn_extension_of_linearIndependent_fderiv {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Finite ι] {h : ι → E → ℝ} {a : E} {n : ℕ} (hn : 1 ≤ n)
    (hc : ∀ j, ContinuousAt (h j) a) (hh : ∀ j, h j a = 0 → ContDiffAt ℝ n (h j) a)
    (hℓ : LinearIndependent ℝ fun j : {j // h j a = 0} ↦ fderiv ℝ (h j) a) {U : Set E}
    (hU : U ∈ 𝓝 a) {f : E → F} (hf : ContDiffOn ℝ n f ({y | ∀ j, h j y ≤ 0} ∩ U)) :
    ∃ V ∈ 𝓝 a, ∃ G : E → F, ContDiffOn ℝ n G V ∧ EqOn G f ({y | ∀ j, h j y ≤ 0} ∩ V) := by
  classical
  have := Fintype.ofFinite ι
  by_cases hpos : ∃ j, 0 < h j a
  · obtain ⟨j, hj⟩ := hpos
    exact ⟨_, (hc j).eventually (lt_mem_nhds hj), 0, contDiffOn_const,
      fun y hy ↦ ((hy.1 j).not_gt hy.2).elim⟩
  obtain ⟨W, hWs, hWo, haW⟩ := mem_nhds_iff.1 (inter_mem hU (eventually_all.2 fun j ↦
    if h0 : h j a = 0 then Eventually.of_forall fun _ h' ↦ (h' h0).elim else
      ((hc j).eventually (gt_mem_nhds (lt_of_le_of_ne (not_lt.1 (not_exists.1 hpos j)) h0))).mono
        fun _ hy _ ↦ hy : ∀ᶠ y in 𝓝 a, ∀ j, h j a ≠ 0 → h j y < 0))
  obtain ⟨V, hV, G, hG, hGf⟩ :=
    ContDiffOn.exists_contDiffOn_extension_of_linearIndependent_fderiv_of_eq_zero
      (h := fun j : {j // h j a = 0} ↦ h j) hn (fun j ↦ hh j j.2) (fun j ↦ j.2) hℓ hWo haW
      (hf.mono fun y hy ↦ ⟨fun j ↦ if h0 : h j a = 0 then hy.1 ⟨j, h0⟩ else
        ((hWs hy.2).2 j h0).le, (hWs hy.2).1⟩)
  exact ⟨V, hV, G, hG, fun y hy ↦ hGf ⟨fun j ↦ hy.1 j, hy.2⟩⟩
