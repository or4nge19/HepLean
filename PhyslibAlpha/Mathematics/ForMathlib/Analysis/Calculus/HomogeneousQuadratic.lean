/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The second derivative of a degree-two homogeneous map

A quadratic scaling identity along an affine line determines the diagonal entry of the Hessian at
its base point; only the germ in the scalar parameter at zero is required.

## i. Overview

For a family `q (a, v)`
that is quadratic in `v`, the Hessian at the zero section bounds differences uniformly on compact
parameter sets, in normed spaces of any dimension.

**Implementation notes**

Compactness of the parameter set is needed: `q (a, v) = a v²` on `K = ℝ` has no common constant.

## ii. Key results

* `ContDiffAt.sndFDeriv_apply_of_quadratic_line`: the diagonal entry of the Hessian from a
  quadratic line.
* `IsCompact.exists_norm_sub_le_of_quadratic_lines`: the uniform estimate at a fixed parameter,
  from `C²` at the zero section.
* `IsCompact.exists_norm_sub_le_add_of_quadratic_lines`: the estimate with the parameter varying
  too, from `C³` at the zero section.

## iii. Table of contents

- A. The second derivative of a degree-two homogeneous map

## iv. References

* `Mathlib.Analysis.Calculus.ContDiff.Deriv`
* `Mathlib.Analysis.Calculus.ContDiff.RCLike`
* `Mathlib.Analysis.Calculus.Deriv.Add`
-/

/-!
## A. The second derivative of a degree-two homogeneous map
-/

public section

open Filter
open scoped Topology ContDiff

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Scaling the argument and the value by the same scalar scales the derivative by its square. -/
lemma fderiv_smul_comp_smul (f : E → F) (c : 𝕜) (x : E) :
    fderiv 𝕜 (fun y ↦ c • f (c • y)) x = c ^ 2 • fderiv 𝕜 f (c • x) := by
  change fderiv 𝕜 (c • (fun y : E ↦ f (c • y))) x = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul, sq]

/-- If a `C²` map restricts along the affine line through `x` in direction `v` to `t ↦ t² • a`
near the parameter zero, its second derivative at `x` evaluated twice on `v` is `2 • a`. -/
lemma ContDiffAt.sndFDeriv_apply_of_quadratic_line {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 2 f x) (v : E) {a : F}
    (h : (fun t : 𝕜 ↦ f (x + t • v)) =ᶠ[𝓝 0] fun t ↦ t ^ 2 • a) :
    fderiv 𝕜 (fderiv 𝕜 f) x v v = (2 : 𝕜) • a := by
  let l := fun t : 𝕜 ↦ x + t • v
  have hl (t : 𝕜) : HasDerivAt l v t := by
    simpa [l] using ((hasDerivAt_id t).smul_const v).const_add x
  have ht : Tendsto l (𝓝 0) (𝓝 x) := by simpa [l] using (hl 0).continuousAt.tendsto
  have hd : (fun t ↦ fderiv 𝕜 f (l t) v) =ᶠ[𝓝 0] fun t ↦ (2 * t) • a := by
    filter_upwards [ht.eventually (hf.eventually (by simp)), h.deriv] with t hf' he
    have h₁ := (hf'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hl t)
    have h₂ := ((hasDerivAt_id t).fun_pow 2).smul_const a
    calc fderiv 𝕜 f (l t) v = deriv (fun s : 𝕜 ↦ f (x + s • v)) t := h₁.deriv.symm
         _ = _ := he.trans (by simpa using h₂.deriv)
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hz : HasFDerivAt (fderiv 𝕜 f) (fderiv 𝕜 (fderiv 𝕜 f) x) (l 0) := by
    simpa [l] using hdf.hasFDerivAt
  have h₁ := (hz.comp_hasDerivAt 0 (hl 0)).clm_apply (hasDerivAt_const 0 v)
  have h₂ := ((hasDerivAt_id (0 : 𝕜)).const_mul 2).smul_const a
  calc fderiv 𝕜 (fderiv 𝕜 f) x v v = deriv (fun t ↦ fderiv 𝕜 f (l t) v) 0 := by
         simpa using h₁.deriv.symm
       _ = _ := hd.deriv_eq.trans (by simpa using h₂.deriv)

open Set

variable {A V W : Type*} [NeZero (2 : 𝕜)] [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- A jointly `C²` family at the zero section whose restrictions to scalar lines are quadratic
admits a uniform bilinear difference estimate on compact parameter sets: the Hessian coefficient
is continuous, hence bounded on `K`. -/
lemma IsCompact.exists_norm_sub_le_of_quadratic_lines {K : Set A} (hK : IsCompact K)
    {q : A × V → W} (hc : ∀ a ∈ K, ContDiffAt 𝕜 2 q (a, 0))
    (hq : ∀ a ∈ K, ∀ v : V, (fun t : 𝕜 ↦ q (a, t • v)) =ᶠ[𝓝 0] fun t ↦ t ^ 2 • q (a, v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ K, ∀ p r : V,
      ‖q (a, p) - q (a, r)‖ ≤ C * (‖p‖ + ‖r‖) * ‖p - r‖ := by
  let B := fun a : A ↦ fderiv 𝕜 (fderiv 𝕜 q) (a, (0 : V))
  have hcont : ContinuousOn (fun a ↦ ‖B a‖) K := by
    intro a ha
    have hD := (hc a ha).fderiv_right (m := 1) (by norm_num)
    have hDD := hD.fderiv_right (m := 0) (by norm_num)
    have hι : ContinuousAt (fun s : A ↦ (s, (0 : V))) a :=
      continuousAt_id.prodMk continuousAt_const
    exact (hDD.continuousAt.comp (f := fun s : A ↦ (s, (0 : V))) hι).norm.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
  have ht : 0 < ‖(2 : 𝕜)‖ := norm_pos_iff.mpr (NeZero.ne _)
  refine ⟨max M 0 / ‖(2 : 𝕜)‖, by positivity, ?_⟩
  intro a ha p r
  have hbound : ‖B a‖ ≤ max M 0 := (hM (mem_image_of_mem _ ha)).trans (le_max_left _ _)
  let j : V →L[𝕜] A × V := ContinuousLinearMap.inr 𝕜 A V
  have hdiag (v : V) : B a (j v) (j v) = (2 : 𝕜) • q (a, v) := by
    apply (hc a ha).sndFDeriv_apply_of_quadratic_line
    simpa [j, Prod.smul_mk, Prod.mk_add_mk] using hq a ha v
  have hdiff : (2 : 𝕜) • (q (a, p) - q (a, r)) =
      B a (j p - j r) (j p) + B a (j r) (j p - j r) := by
    rw [smul_sub, ← hdiag, ← hdiag, map_sub, sub_apply, map_sub]
    abel
  have hb : ‖(2 : 𝕜)‖ * ‖q (a, p) - q (a, r)‖ ≤ ‖B a‖ * (‖p‖ + ‖r‖) * ‖p - r‖ := by
    calc ‖(2 : 𝕜)‖ * ‖q (a, p) - q (a, r)‖ = ‖(2 : 𝕜) • (q (a, p) - q (a, r))‖ :=
           (norm_smul _ _).symm
         _ = _ := congrArg norm hdiff
         _ ≤ _ := norm_add_le _ _
         _ ≤ _ := add_le_add ((B a).le_opNorm₂ (j p - j r) (j p))
           ((B a).le_opNorm₂ (j r) (j p - j r))
         _ = _ := by simp [j, Prod.norm_def]; ring
  have h := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbound (by positivity)) (norm_nonneg _))
  calc ‖q (a, p) - q (a, r)‖ ≤ max M 0 * (‖p‖ + ‖r‖) * ‖p - r‖ / ‖(2 : 𝕜)‖ :=
         (le_div_iff₀ ht).mpr (by rwa [mul_comm])
       _ = _ := by ring

section RCLike

variable {𝕂 : Type*} [RCLike 𝕂] [NormedSpace 𝕂 A] [NormedSpace 𝕂 V] [NormedSpace 𝕂 W]

/-- A jointly `C³` family at the zero section whose restrictions to scalar lines are quadratic
admits a uniform difference estimate on a compact parameter set `K` in which the parameter varies
too: the Hessian coefficient is `C¹`, hence Lipschitz on `K`, which may be disconnected. -/
lemma IsCompact.exists_norm_sub_le_add_of_quadratic_lines {K : Set A} (hK : IsCompact K)
    {q : A × V → W} (hc : ∀ a ∈ K, ContDiffAt 𝕂 3 q (a, 0))
    (hq : ∀ a ∈ K, ∀ v : V, (fun t : 𝕂 ↦ q (a, t • v)) =ᶠ[𝓝 0] fun t ↦ t ^ 2 • q (a, v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ K, ∀ b ∈ K, ∀ p r : V,
      ‖q (a, p) - q (b, r)‖ ≤ C * ((‖p‖ + ‖r‖) * ‖p - r‖ + ‖a - b‖ * ‖r‖ ^ 2) := by
  obtain ⟨M, hM, hfirst⟩ :=
    hK.exists_norm_sub_le_of_quadratic_lines (fun a ha ↦ (hc a ha).of_le (by norm_num)) hq
  let B := fun a : A ↦ fderiv 𝕂 (fderiv 𝕂 q) (a, (0 : V))
  have hB (a : A) (ha : a ∈ K) : ContDiffAt 𝕂 1 B a := by
    have h₁ := (hc a ha).fderiv_right (m := 2) (by norm_num)
    have h₂ := h₁.fderiv_right (m := 1) (by norm_num)
    have hι : ContDiffAt 𝕂 1 (fun s : A ↦ (s, (0 : V))) a := contDiffAt_id.prodMk contDiffAt_const
    exact h₂.comp a hι
  have hloc : LocallyLipschitzOn K B := fun a ha ↦ by
    obtain ⟨k, t, ht, hk⟩ := (hB a ha).exists_lipschitzOnWith
    exact ⟨k, t, mem_nhdsWithin_of_mem_nhds ht, hk⟩
  obtain ⟨k, hk⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  let j : V →L[𝕂] A × V := ContinuousLinearMap.inr 𝕂 A V
  have hdiag (a : A) (ha : a ∈ K) (v : V) : B a (j v) (j v) = (2 : 𝕂) • q (a, v) := by
    apply ((hc a ha).of_le (by norm_num)).sndFDeriv_apply_of_quadratic_line
    simpa [j, Prod.smul_mk, Prod.mk_add_mk] using hq a ha v
  refine ⟨max M ((k : ℝ) / 2), hM.trans (le_max_left _ _), ?_⟩
  intro a ha b hb p r
  have hmetric : ‖q (a, r) - q (b, r)‖ ≤ (k : ℝ) / 2 * (‖a - b‖ * ‖r‖ ^ 2) := by
    have h2 : (2 : 𝕂) • (q (a, r) - q (b, r)) = (B a - B b) (j r) (j r) := by
      rw [smul_sub, ← hdiag a ha, ← hdiag b hb]
      rfl
    have hL : ‖B a - B b‖ ≤ (k : ℝ) * ‖a - b‖ := by
      simpa only [dist_eq_norm] using hk.dist_le_mul a ha b hb
    have hj : ‖j r‖ = ‖r‖ := by simp [j, Prod.norm_def]
    have hle : 2 * ‖q (a, r) - q (b, r)‖ ≤ ‖B a - B b‖ * ‖j r‖ * ‖j r‖ := by
      calc 2 * ‖q (a, r) - q (b, r)‖ = ‖(2 : 𝕂) • (q (a, r) - q (b, r))‖ := by
            rw [norm_smul, RCLike.norm_two]
         _ = _ := by rw [h2]
         _ ≤ _ := (B a - B b).le_opNorm₂ _ _
    rw [hj] at hle
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg ‖r‖), sq_nonneg ‖r‖]
  calc ‖q (a, p) - q (b, r)‖ ≤ ‖q (a, p) - q (a, r)‖ + ‖q (a, r) - q (b, r)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
     _ ≤ M * (‖p‖ + ‖r‖) * ‖p - r‖ + (k : ℝ) / 2 * (‖a - b‖ * ‖r‖ ^ 2) :=
        add_le_add (hfirst a ha p r) hmetric
     _ ≤ _ := by
        rw [mul_assoc, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end RCLike
