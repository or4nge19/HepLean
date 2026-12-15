/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.ParameterDependence
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Parallel sections on convex sets

For a field of endomorphism-valued one-forms `A`, solve `Dz(v) = -A(v) z` on a convex set
with a prescribed initial value.

## i. Overview

Flatness is the identity `dA + A ∧ A = 0` within the set.

## ii. Key results

* `ODE.fderivWithin_transport` linearizes transport along a line with variable velocity.
* `ODE.exists_contDiffOn_of_flat` differentiates the transport in the endpoint. Flatness
  identifies the solution of the variational equation in direction `v` along the segment
  `γ` with `-A(γ(t))(t v) z(t)`. The first order system then gives the second derivative.

## iii. Table of contents

- A. Parallel sections on convex sets

## iv. References

* `Mathlib.Analysis.Calculus.Deriv.Prod`
* `Mathlib.Analysis.Calculus.ContDiff.Operations`
-/

/-!
## A. Parallel sections on convex sets
-/

public section

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff Topology

namespace ODE

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {A : E → E →L[ℝ] F →L[ℝ] F}

local notation "P" => E × E × F

/-- Linearization of the autonomous system for transport along straight segments. -/
lemma fderivWithin_transport (hs : UniqueDiffOn ℝ s) {p : P} (hp : p.1 ∈ s)
    (hA : DifferentiableWithinAt ℝ A s p.1) (v : P) :
    fderivWithin ℝ (fun z : P ↦ (z.2.1, (0 : E), -(A z.1 z.2.1 z.2.2)))
        (s ×ˢ univ) p v =
      (v.2.1, 0, -(A p.1 p.2.1 v.2.2 + A p.1 v.2.1 p.2.2 +
        fderivWithin ℝ A s p.1 v.1 p.2.1 p.2.2)) := by
  let K : Set P := s ×ˢ univ
  have hK : UniqueDiffOn ℝ K := hs.prod uniqueDiffOn_univ
  let x := ContinuousLinearMap.fst ℝ E (E × F)
  let u := (ContinuousLinearMap.fst ℝ E F).comp (ContinuousLinearMap.snd ℝ E (E × F))
  let w := (ContinuousLinearMap.snd ℝ E F).comp (ContinuousLinearMap.snd ℝ E (E × F))
  have hg := hA.hasFDerivWithinAt.comp p x.hasFDerivAt.hasFDerivWithinAt
    (by exact fun _ h ↦ h.1 : MapsTo x K s)
  have he := ((hg.clm_apply u.hasFDerivAt.hasFDerivWithinAt).clm_apply
    w.hasFDerivAt.hasFDerivWithinAt).neg
  have hd := u.hasFDerivAt.hasFDerivWithinAt.prodMk
    ((hasFDerivWithinAt_const (0 : E) p K).prodMk he)
  refine (congrArg (fun T : P →L[ℝ] P ↦ T v)
    (hd.fderivWithin (hK p ⟨hp, mem_univ _⟩))).trans ?_
  simp [u, x, w, add_assoc]

variable [CompleteSpace E] [CompleteSpace F]

/-- On a convex set, parallel transport from one point solves the full system of first
order equations if the curvature vanishes. -/
lemma exists_contDiffOn_of_flat (hs : UniqueDiffOn ℝ s) (hcv : Convex ℝ s)
    (hA : ContDiffOn ℝ 1 A s)
    (hflat : ∀ x ∈ s, ∀ u v w, fderivWithin ℝ A s x u v w -
      fderivWithin ℝ A s x v u w + A x u (A x v w) - A x v (A x u w) = 0)
    {x : E} (hx : x ∈ s) (b : F) :
    ∃ z : E → F, z x = b ∧ ContDiffOn ℝ 2 z s ∧
      ∀ y ∈ s, ∀ v, fderivWithin ℝ z s y v = -A y v (z y) := by
  let L (y : E) (t : ℝ) := x + t • (y - x)
  let J := Icc (0 : ℝ) 1
  have h0 : (0 : ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
  have hL (y) (hy : y ∈ s) : MapsTo (L y) J s := by
    intro t ht
    have he : L y t = (1 - t) • x + t • y := by unfold L; module
    rw [he]
    exact hcv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hd (y : E) (t : ℝ) : HasDerivWithinAt (L y) (y - x) J t := by
    simpa [L] using (((hasDerivAt_id' t).smul_const (y - x)).const_add x).hasDerivWithinAt
      (s := J)
  have hz (y : E) (hy : y ∈ s) : ∃ z : ℝ → F, z 0 = b ∧
      ∀ t ∈ J, HasDerivWithinAt z (-A (L y t) (y - x) (z t)) J t := by
    have hc : ContinuousOn (fun t ↦ -A (L y t) (y - x)) J :=
      ((hA.continuousOn.comp (fun t _ ↦ (hd y t).continuousWithinAt)
        (hL y hy)).clm_apply continuousOn_const).neg
    exact exists_hasDerivWithinAt_Icc hc h0 b
  choose! z hz₀ hz using hz
  let f := fun p : P ↦ (p.2.1, (0 : E), -A p.1 p.2.1 p.2.2)
  let K : Set P := s ×ˢ univ
  have hK : UniqueDiffOn ℝ K := hs.prod uniqueDiffOn_univ
  have hf : ContDiffOn ℝ 1 f K :=
    (contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _)).prodMk
      (contDiffOn_const.prodMk
        (((hA.comp contDiffOn_fst (by exact fun _ h ↦ h.1 : MapsTo Prod.fst K s)).clm_apply
          (contDiff_snd.fst.contDiffOn)).clm_apply contDiff_snd.snd.contDiffOn).neg)
  let w (y : E) (t : ℝ) := (L y t, y - x, z y t)
  let q := fun y : E ↦ (x, y - x, b)
  have hw : ∀ y ∈ s, w y 0 = q y ∧
      ∀ t ∈ J, w y t ∈ K ∩ univ ∧ HasDerivWithinAt (w y) (f (w y t)) J t := by
    intro y hy
    refine ⟨by simp [w, L, q, hz₀ y hy], fun t ht ↦ ⟨⟨⟨hL y hy ht, trivial⟩, trivial⟩, ?_⟩⟩
    exact (hd y t).prodMk ((hasDerivWithinAt_const t J (y - x)).prodMk (hz y hy t ht))
  let σ := fun y ↦ z y 1
  have hσ (y) (hy : y ∈ s) :
      HasFDerivWithinAt σ (-(A y).flip (σ y)) s y := by
    have hq := (hasFDerivWithinAt_const (𝕜 := ℝ) x y s).prodMk
      (((hasFDerivAt_id y).sub_const x).hasFDerivWithinAt.prodMk
        (hasFDerivWithinAt_const b y s))
    obtain ⟨Z, hZ, hZ₀, hZ'⟩ :=
      exists_hasFDerivWithinAt_apply_of_hasDerivWithinAt h0
        (hcv.prod convex_univ) hK isOpen_univ (by rw [inter_univ]; exact hf) hw hq hy
    let T := fun t ↦ fderivWithin ℝ f K (w y t)
    have hT : ContinuousOn T J :=
      (hf.continuousOn_fderivWithin hK le_rfl).comp
        (fun t ht ↦ ((hw y hy).2 t ht).2.continuousWithinAt)
        fun t ht ↦ ((hw y hy).2 t ht).1.1
    let Q := ContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ E F)
      (ContinuousLinearMap.snd ℝ E (E × F))
    have he : Q.comp (Z 1) = -(A y).flip (σ y) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      let Y (t : ℝ) := (t • v, v, -A (L y t) (t • v) (z y t))
      have hY (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt Y (T t (Y t)) J t := by
        have hγ := hA.differentiableOn one_ne_zero (L y t) (hL y hy ht)
        have hα := hγ.hasFDerivWithinAt.comp_hasDerivWithinAt t (hd y t) (hL y hy)
        have hv : HasDerivWithinAt (fun t : ℝ ↦ t • v) v J t := by
          simpa using ((hasDerivAt_id' t).smul_const v).hasDerivWithinAt (s := J)
        have hβ := ((hα.clm_apply hv).clm_apply (hz y hy t ht)).neg
        refine (hv.prodMk (((hasDerivAt_const t v).hasDerivWithinAt).prodMk hβ)).congr_deriv ?_
        have hR := hflat (L y t) (hL y hy ht) (y - x) (t • v) (z y t)
        have hTt := fderivWithin_transport (p := w y t) hs (hL y hy ht) hγ (Y t)
        refine Eq.trans ?_ hTt.symm
        simp only [w, Y, Function.comp_apply, add_apply, map_neg]
        refine Prod.ext rfl (Prod.ext rfl (congrArg Neg.neg ?_))
        exact sub_eq_zero.mp (Eq.trans (by abel) hR)
      have hZ0 : Z 0 v = Y 0 := by rw [hZ₀]; simp [Y]
      have h1' := eqOn_Icc_of_hasDerivWithinAt hT (hZ' v) hY h0 hZ0 h1
      simpa [Q, σ, L, Y] using congrArg Q h1'
    rw [← he]
    exact Q.hasFDerivAt.comp_hasFDerivWithinAt y (hZ 1 h1)
  have he (y) (hy : y ∈ s) : fderivWithin ℝ σ s y = -(A y).flip (σ y) :=
    (hσ y hy).fderivWithin (hs y hy)
  refine ⟨σ, ?_, ?_, fun y hy v ↦ by rw [he y hy]; rfl⟩
  · have hc : ContinuousOn (fun t ↦ -A (L x t) (x - x)) J :=
      ((hA.continuousOn.comp (fun t _ ↦ (hd x t).continuousWithinAt)
        (hL x hx)).clm_apply continuousOn_const).neg
    exact eqOn_Icc_of_hasDerivWithinAt hc (hz x hx) (w := fun _ ↦ b)
      (fun t _ ↦ by simpa using (hasDerivAt_const t b).hasDerivWithinAt (s := J))
      h0 (hz₀ x hx) h1
  · have hdσ : DifferentiableOn ℝ σ s := fun y hy ↦ (hσ y hy).differentiableWithinAt
    have hsucc {n : ℕ∞ω} (hn : n ≤ 1) (h : ContDiffOn ℝ n σ s) :
        ContDiffOn ℝ (n + 1) σ s := by
      rw [contDiffOn_succ_iff_fderivWithin hs]
      refine ⟨hdσ, fun hω ↦ ?_, ?_⟩
      · subst n
        simp at hn
      · let B : (E →L[ℝ] F →L[ℝ] F) →L[ℝ] F →L[ℝ] E →L[ℝ] F :=
          (flipₗᵢ ℝ E F F).toContinuousLinearEquiv.toContinuousLinearMap
        have hflip : ContDiffOn ℝ n (B ∘ A) s :=
          (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] F →L[ℝ] F)
            (F := F →L[ℝ] E →L[ℝ] F) B).comp_contDiffOn (hA.of_le hn)
        refine ((hflip.clm_apply h).neg).congr fun y hy ↦ ?_
        rw [he y hy]
        simp [B]
    rw [← one_add_one_eq_two]
    have h₀ : ContDiffOn ℝ 0 σ s := contDiffOn_zero.mpr hdσ.continuousOn
    exact hsucc le_rfl (by simpa using hsucc (by simp) h₀)

end ODE
