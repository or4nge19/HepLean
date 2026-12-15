/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.Within
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Inverse function theorem within a convex set

A map `C^r` (`1 ≤ r`, `r = ω` included) within a convex set `s` of a Banach space near `x`, with
invertible derivative within `s` at `x`, is injective on `s` near `x`, with a left inverse `C^r`
within the image; corners are included.

## i. Overview

The mean value inequality makes `f` approximate its
derivative at `x` on `s ∩ ball x ε`, whence injectivity and a continuous inverse
(`ApproximatesLinearOn.toPartialEquiv`). Regularity of a continuous right inverse needs no
convexity: at finite order it bootstraps through `ContinuousLinearMap.inverse`, at `ω` it goes
through an analytic extension and its analytic local inverse.

**Implementation notes**

Convexity cannot be weakened to unique derivatives: on the complement of the cusp
`{0 < a, |b| < a²}` in `ℝ²`, `(a, b) ↦ (a, b - sign b · max a 0 ^ 2)` is `C¹` with derivative `1`
at `0` but identifies `(a, a²)` and `(a, -a²)`.

## ii. Key results

* `ContDiffOn.exists_contDiffOn_localInverse_of_convex`: the inverse function theorem within a
  convex set with interior, over `ℝ`.
* `ContDiffOn.exists_contDiffOn_localInverse_of_convex_of_uniqueDiffOn`: the same over any
  `IsRCLikeNormedField`, for a convex set with unique derivatives.
* `ContDiffOn.contDiffOn_of_rightInvOn`: regularity of a continuous right inverse, at every order.
* `AnalyticWithinAt.of_local_left_inverse`: an analytic inverse within sets.

## iii. Table of contents

- A. Inverse function theorem within a convex set

## iv. References

* `Mathlib.Analysis.Analytic.Within`
* `Mathlib.Analysis.Calculus.ContDiff.Operations`
* `Mathlib.Analysis.Calculus.FDeriv.Analytic`
-/

/-!
## A. Inverse function theorem within a convex set
-/

@[expose] public section

open Set Filter Topology Metric
open scoped ContDiff NNReal

section RightInverse

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace E]

/-- Analytic inverse within sets: if `f (g y) = y` near `a` within `t`, `g` tends to `g a`
within `s`, and `f` is analytic within `s` at `g a` with invertible derivative there, then `g` is
analytic within `t` at `a`. -/
lemma AnalyticWithinAt.of_local_left_inverse {f : E → F} {g : F → E} {s : Set E} {t : Set F}
    {a : F} (hf : AnalyticWithinAt 𝕜 f s (g a)) (hs : UniqueDiffWithinAt 𝕜 s (g a))
    (hd : (fderivWithin 𝕜 f s (g a)).IsInvertible) (hg : Tendsto g (𝓝[t] a) (𝓝[s] (g a)))
    (ha : a ∈ t) (hfg : ∀ᶠ y in 𝓝[t] a, f (g y) = y) : AnalyticWithinAt 𝕜 g t a := by
  obtain ⟨e, he⟩ := hd
  have : CompleteSpace F :=
    (completeSpace_congr (e := e.toLinearEquiv.toEquiv) e.isUniformEmbedding).1 ‹_›
  obtain ⟨φ, hφa, hφ, hφan⟩ := hf.exists_analyticAt
  have hφd : fderiv 𝕜 φ (g a) = e := (hφan.differentiableAt.fderivWithin hs).symm.trans
    ((fderivWithin_congr (hφ.symm.mono (subset_insert _ _)) hφa.symm).trans he.symm)
  have hst : HasStrictFDerivAt φ (e : E →L[𝕜] F) (g a) := hφd ▸ hφan.hasStrictFDerivAt
  have hEv : g =ᶠ[𝓝[t] a] hst.localInverse φ e (g a) := by
    filter_upwards [hfg, hg.eventually
      ((hst.eventually_left_inverse.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)]
      with y hy hy'
    exact hy'.1.symm.trans (congrArg _ ((hφ (mem_insert_of_mem _ hy'.2)).symm.trans hy))
  have hinv := (hst.toOpenPartialHomeomorph φ).analyticAt_symm'
    hst.mem_toOpenPartialHomeomorph_source hφan hφd
  simp only [HasStrictFDerivAt.toOpenPartialHomeomorph_coe, ← hφa,
    hfg.self_of_nhdsWithin ha] at hinv
  exact hinv.analyticWithinAt.congr_of_eventuallyEq hEv (hEv.eq_of_nhdsWithin ha)

/-- Regularity of a continuous right inverse: if `f` is `C^n` within `s` with unique
derivatives, and `g` is continuous on `t`, maps `t` into `s`, and satisfies `f ∘ g = id` on `t`
with the derivative of `f` invertible along `g '' t`, then `g` is `C^n` within `t`. -/
lemma ContDiffOn.contDiffOn_of_rightInvOn {f : E → F} {s : Set E} {n : WithTop ℕ∞}
    (hf : ContDiffOn 𝕜 n f s) (hs : UniqueDiffOn 𝕜 s) {g : F → E} {t : Set F}
    (hg : ContinuousOn g t) (hgt : MapsTo g t s) (hfg : RightInvOn g f t)
    (hd : ∀ w ∈ t, (fderivWithin 𝕜 f s (g w)).IsInvertible) : ContDiffOn 𝕜 n g t := by
  induction n using WithTop.recTopCoe with
  | top =>
    exact fun w hw ↦ contDiffWithinAt_omega_iff_analyticWithinAt.2
      ((hf (g w) (hgt hw)).analyticWithinAt.of_local_left_inverse (hs _ (hgt hw)) (hd w hw)
        ((hg w hw).tendsto_nhdsWithin hgt) hw (eventually_nhdsWithin_of_forall hfg))
  | coe n =>
    refine contDiffOn_iff_forall_nat_le.2 fun m hm ↦ ?_
    induction m with
    | zero => exact contDiffOn_zero.2 hg
    | succ m ih =>
      have hmn : (m : WithTop ℕ∞) + 1 ≤ n := by exact_mod_cast hm
      rw [Nat.cast_succ]
      refine (contDiffOn_succ_iff_hasFDerivWithinAt (by simp)).2 fun w hw ↦
        ⟨t, mem_nhdsWithin_insert.2 ⟨hw, self_mem_nhdsWithin⟩, fun h ↦ absurd h (by simp),
          fun w ↦ ContinuousLinearMap.inverse (fderivWithin 𝕜 f s (g w)), fun w' hw' ↦ ?_,
          fun w' hw' ↦ ?_⟩
      · obtain ⟨e, he⟩ := hd w' hw'
        beta_reduce
        rw [← he, ContinuousLinearMap.inverse_equiv]
        exact HasFDerivWithinAt.of_local_left_inverse ((hg w' hw').tendsto_nhdsWithin hgt)
          (he ▸ (hf.differentiableOn (zero_lt_one.trans_le (le_add_self.trans hmn)).ne' _
            (hgt hw')).hasFDerivWithinAt) hw'
          (eventually_nhdsWithin_of_forall hfg)
      · obtain ⟨e, he⟩ := hd w' hw'
        exact ContDiffAt.comp_contDiffWithinAt w' (by simpa [← he] using contDiffAt_map_inverse e)
          ((hf.fderivWithin hs hmn).comp (ih (le_trans (by simp) hm)) hgt w' hw')

end RightInverse

section Convex

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Inverse function theorem within a convex set with unique derivatives**: a map `C^r`,
`1 ≤ r`, within `s ∩ U` with invertible derivative within `s` at `x` is injective on `s` near `x`
with a left inverse `C^r` within the image. -/
lemma ContDiffOn.exists_contDiffOn_localInverse_of_convex_of_uniqueDiffOn {s U : Set E}
    (hs : Convex ℝ s) (hs' : UniqueDiffOn 𝕜 s) (hU : IsOpen U) {f : E → F} {r : WithTop ℕ∞}
    (hr : 1 ≤ r) (hf : ContDiffOn 𝕜 r f (s ∩ U)) {x : E} (hx : x ∈ s ∩ U)
    (hd : (fderivWithin 𝕜 f s x).IsInvertible) :
    ∃ V ∈ 𝓝 x, InjOn f (s ∩ V) ∧ ∃ g : F → E, (∀ y ∈ s ∩ V, g (f y) = y) ∧
      ContDiffOn 𝕜 r g (f '' (s ∩ V)) := by
  obtain ⟨A, hA⟩ := hd
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ≥0, 0 < c ∧
      (Subsingleton E ∨ c < ‖(A.symm : F →L[𝕜] E)‖₊⁻¹) :=
    ⟨_, by positivity, A.subsingleton_or_nnNorm_symm_pos.imp id fun h ↦
      inv_strictAnti₀ h (lt_add_one _)⟩
  have hW : fderivWithin 𝕜 f (s ∩ U) ⁻¹' (ball (A : E →L[𝕜] F) c ∩
      range ((↑) : (E ≃L[𝕜] F) → E →L[𝕜] F)) ∈ 𝓝[s] x := by
    rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx.2))]
    refine ((hf.continuousOn_fderivWithin (hs'.inter hU) hr) x hx).preimage_mem_nhdsWithin ?_
    rw [fderivWithin_inter (hU.mem_nhds hx.2), ← hA]
    exact inter_mem (ball_mem_nhds _ (NNReal.coe_pos.2 hc0)) (ContinuousLinearEquiv.nhds A)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem hW (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx.2)))
  have hts : s ∩ ball x ε ⊆ s ∩ U := fun y hy ↦ ⟨hy.1, (hsub ⟨hy.2, hy.1⟩).2⟩
  have happ : ApproximatesLinearOn f (A : E →L[𝕜] F) (s ∩ ball x ε) c := fun a ha b hb ↦
    (hs.inter (convex_ball x ε)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun y hy ↦ ((hf.differentiableOn (zero_lt_one.trans_le hr).ne' y
        (hts hy)).hasFDerivWithinAt.mono hts))
      (fun y hy ↦ (mem_ball_iff_norm.1 (hsub ⟨hy.2, hy.1⟩).1.1).le) hb ha
  refine ⟨ball x ε, ball_mem_nhds x hε, happ.injOn hc, (happ.toPartialEquiv hc).symm,
    fun y hy ↦ (happ.toPartialEquiv hc).left_inv hy,
    (hf.mono hts).contDiffOn_of_rightInvOn (hs'.inter isOpen_ball) (happ.inverse_continuousOn hc)
      (happ.toPartialEquiv hc).mapsTo_symm (happ.toPartialEquiv hc).rightInvOn fun w hw ↦ ?_⟩
  obtain hy := (happ.toPartialEquiv hc).mapsTo_symm hw
  rw [fderivWithin_inter (isOpen_ball.mem_nhds hy.2),
    ← fderivWithin_inter (hU.mem_nhds (hts hy).2)]
  exact (hsub ⟨hy.2, hy.1⟩).1.2

end Convex

/-- **Inverse function theorem within a convex set**: a map `C^r` within a convex set
with interior, with invertible derivative within it at `x`, is injective on it near `x` with an
inverse `C^r` within the image, corners and `r = ω` included. -/
lemma ContDiffOn.exists_contDiffOn_localInverse_of_convex {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s U : Set E}
    (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (hU : IsOpen U) {f : E → F}
    {r : WithTop ℕ∞} (hr : 1 ≤ r) (hf : ContDiffOn ℝ r f (s ∩ U)) {x : E} (hx : x ∈ s ∩ U)
    (hd : (fderivWithin ℝ f s x).IsInvertible) :
    ∃ V ∈ 𝓝 x, InjOn f (s ∩ V) ∧ ∃ g : F → E, (∀ y ∈ s ∩ V, g (f y) = y) ∧
      ContDiffOn ℝ r g (f '' (s ∩ V)) :=
  ContDiffOn.exists_contDiffOn_localInverse_of_convex_of_uniqueDiffOn hs
    (uniqueDiffOn_convex hs hs') hU hr hf hx hd
