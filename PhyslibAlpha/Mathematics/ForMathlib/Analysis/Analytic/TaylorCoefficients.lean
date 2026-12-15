/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.RCLike.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Multilinear.Symmetrize

/-!
# Taylor coefficients of analytic functions

Factorial normalization relates iterated derivatives to convergent power series.

## i. Overview

Polarization recovers symmetric coefficients from their diagonal values.

## ii. Key results

* `invFactorialSMulₗ`
* `eq_zero_of_eventually_apply_const_eq_zero`
* `eq_zero_of_apply_const_eq_zero`
* `eq_of_apply_const_eq`

## iii. Table of contents

- A. Taylor coefficients of analytic functions
- B. Polarization

## iv. References

* `Mathlib.Analysis.Analytic.IteratedFDeriv`
* `Mathlib.Analysis.Calculus.ContDiff.Basic`
* `Mathlib.Analysis.RCLike.Basic`
-/

/-!
## A. Taylor coefficients of analytic functions
-/

@[expose] public section

open scoped Topology Nat ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace FormalMultilinearSeries

variable (𝕜 E F) in
/-- Division of the `n`-th term by `n !`, the normalization between iterated derivatives and power
series coefficients in `HasFPowerSeriesOnBall.factorial_smul`. -/
def invFactorialSMulₗ : FormalMultilinearSeries 𝕜 E F →ₗ[𝕜] FormalMultilinearSeries 𝕜 E F where
  toFun p n := (n ! : 𝕜)⁻¹ • p n
  map_add' p q := funext fun n ↦ smul_add _ (p n) (q n)
  map_smul' c p := funext fun n ↦ smul_comm _ c (p n)

/-- The coefficient of degree n is divided by n factorial. -/
@[simp] lemma invFactorialSMulₗ_apply (p : FormalMultilinearSeries 𝕜 E F) (n : ℕ) :
    invFactorialSMulₗ 𝕜 E F p n = (n ! : 𝕜)⁻¹ • p n := rfl

variable (𝕜 E F) in
/-- The formal series with positive radius of convergence. -/
def posRadiusSubmodule : Submodule 𝕜 (FormalMultilinearSeries 𝕜 E F) where
  carrier := {p | 0 < p.radius}
  zero_mem' := by simp
  add_mem' hp hq := (lt_min hp hq).trans_le (min_radius_le_radius_add _ _)
  smul_mem' _ _ hp := hp.trans_le radius_le_smul

/-- Membership is positivity of the radius of convergence. -/
@[simp] lemma mem_posRadiusSubmodule {p : FormalMultilinearSeries 𝕜 E F} :
    p ∈ posRadiusSubmodule 𝕜 E F ↔ 0 < p.radius := Iff.rfl

end FormalMultilinearSeries

/-- The `n`-th derivative of a `C^ω` function is the sum of the `n !` permuted copies of the
`n`-th term of any power series of it. Unlike `HasFPowerSeriesOnBall.iteratedFDeriv_eq_sum`, the
function need only be `C^ω` at `x`, and the target need not be complete. -/
lemma HasFPowerSeriesAt.iteratedFDeriv_eq_sum {f : E → F} {p : FormalMultilinearSeries 𝕜 E F}
    {x : E} (h : HasFPowerSeriesAt f p x) (hf : ContDiffAt 𝕜 ω f x) {n : ℕ} (v : Fin n → E) :
    iteratedFDeriv 𝕜 n f x v = ∑ σ : Equiv.Perm (Fin n), p n (fun i ↦ v (σ i)) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨u, hu, huo, hxu⟩ := eventually_nhds_iff.1
    ((hf.eventually (by simp)).mono fun _ h ↦ h.analyticAt)
  have hs : IsOpen (u ∩ Metric.eball x r) := huo.inter Metric.isOpen_eball
  have hx : x ∈ u ∩ Metric.eball x r := ⟨hxu, Metric.mem_eball_self hr.r_pos⟩
  rw [← iteratedFDerivWithin_of_isOpen n hs hx]
  exact (hr.hasFPowerSeriesWithinOnBall.mono (Set.subset_univ (u ∩ Metric.eball x r)))
    |>.iteratedFDerivWithin_eq_sum
    (fun z hz ↦ (hu z hz.1).analyticWithinAt) hs.uniqueDiffOn hx v

/-- On the diagonal, the iterated derivatives of a `C^ω` function are `n !` times the terms of any
power series of it. Unlike `HasFPowerSeriesOnBall.factorial_smul`, the target need not be
complete: `C^ω` at `x` supplies the analyticity near `x` that completeness would. -/
lemma HasFPowerSeriesAt.factorial_smul {f : E → F} {p : FormalMultilinearSeries 𝕜 E F}
    {x : E} (h : HasFPowerSeriesAt f p x) (hf : ContDiffAt 𝕜 ω f x) (y : E) (n : ℕ) :
    n ! • p n (fun _ ↦ y) = iteratedFDeriv 𝕜 n f x (fun _ ↦ y) := by
  simp [h.iteratedFDeriv_eq_sum hf, Fintype.card_perm]

open FormalMultilinearSeries in
/-- The Taylor series of a `C^ω` function at a point, rescaled by `invFactorialSMulₗ`, has positive
radius. -/
lemma ContDiffAt.radius_invFactorialSMulₗ_ftaylorSeries_pos [IsRCLikeNormedField 𝕜] {f : E → F}
    {x : E} (hf : ContDiffAt 𝕜 ω f x) :
    0 < (invFactorialSMulₗ 𝕜 E F (ftaylorSeries 𝕜 f x)).radius := by
  let := IsRCLikeNormedField.rclike 𝕜
  let e : F →ₗᵢ[𝕜] UniformSpace.Completion F := UniformSpace.Completion.toComplₗᵢ
  obtain ⟨p, r, hp⟩ := (e.toContinuousLinearMap.analyticAt _).comp hf.analyticAt
  refine hp.radius_pos.trans_le (radius_le_of_le fun n ↦ ?_)
  have h : e.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv 𝕜 n f x) =
      ∑ σ : Equiv.Perm (Fin n), (p n).domDomCongr σ := by
    rw [← e.toContinuousLinearMap.iteratedFDeriv_comp_left hf le_top]
    ext v
    rw [hp.iteratedFDeriv_eq_sum_of_completeSpace v]
    simp
  rw [invFactorialSMulₗ_apply, norm_smul, norm_inv, RCLike.norm_natCast,
    inv_mul_le_iff₀ (by positivity), ftaylorSeries, ← e.norm_compContinuousMultilinearMap, h]
  refine (norm_sum_le _ _).trans ?_
  simp [ContinuousMultilinearMap.norm_domDomCongr, Fintype.card_perm]

/-- A `C^ω` function whose iterated derivatives all vanish at a point is zero near it. -/
lemma ContDiffAt.eventuallyEq_zero_of_iteratedFDeriv_eq_zero [CharZero 𝕜] {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 ω f x) (h : ∀ n : ℕ, iteratedFDeriv 𝕜 n f x = 0) : f =ᶠ[𝓝 x] 0 := by
  let e : F →L[𝕜] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  obtain ⟨p, r, hp⟩ := (e.analyticAt _).comp hf.analyticAt
  rw [Filter.EventuallyEq, ← map_add_left_nhds_zero x, Filter.eventually_map]
  filter_upwards [Metric.eball_mem_nhds (0 : E) hp.r_pos] with y hy
  rw [Pi.zero_apply, ← UniformSpace.Completion.coe_eq_zero_iff]
  exact (hp.hasSum_iteratedFDeriv hy).unique (by simp [e.iteratedFDeriv_comp_left hf le_top, h])

/-- A symmetric formal series whose `invFactorialSMulₗ` rescaling has positive radius is the
Taylor series at `x` of a function `C^ω` at `x`. -/
lemma FormalMultilinearSeries.exists_contDiffAt_omega_ftaylorSeries_eq [CharZero 𝕜]
    [CompleteSpace F] (p : FormalMultilinearSeries 𝕜 E F) (hp : ∀ n, (p n).IsSymmetric)
    (hr : 0 < (invFactorialSMulₗ 𝕜 E F p).radius) (x : E) :
    ∃ f : E → F, ContDiffAt 𝕜 ω f x ∧ ftaylorSeries 𝕜 f x = p := by
  have hq := ((invFactorialSMulₗ 𝕜 E F p).hasFPowerSeriesOnBall hr).comp_sub x
  rw [zero_add] at hq
  refine ⟨_, hq.analyticAt.contDiffAt, funext fun n ↦ ?_⟩
  ext v
  rw [ftaylorSeries, hq.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [(hp n).apply_comp, ← Nat.cast_smul_eq_nsmul 𝕜, Fintype.card_perm, Nat.factorial_ne_zero]

/-!
## B. Polarization
-/

namespace ContinuousMultilinearMap.IsSymmetric

variable {n : ℕ} {f g : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) F}

/-- The permutation sum of a symmetric map is `n !` times the map. -/
lemma sum_perm_apply_eq_factorial_smul (hf : IsSymmetric f) (v : Fin n → E) :
    (∑ σ : Equiv.Perm (Fin n), f (fun i ↦ v (σ i))) = (n ! : 𝕜) • f v := by
  rw [Finset.sum_congr rfl fun σ _ ↦ hf.apply_comp σ v, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- A symmetric map whose diagonal vanishes near some point is zero, once `n !` is invertible; the
point need not be the origin. -/
lemma eq_zero_of_eventually_apply_const_eq_zero (hf : IsSymmetric f) (hn : (n ! : 𝕜) ≠ 0)
    {x : E} (h : ∀ᶠ v in 𝓝 x, f (fun _ ↦ v) = 0) : f = 0 := by
  ext v
  rw [zero_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [Subsingleton.elim v (fun _ : Fin 0 ↦ x)]
    exact h.self_of_nhds
  have hD : (∑ σ : Equiv.Perm (Fin n), f (fun i ↦ v (σ i))) = 0 := by
    rw [← f.iteratedFDeriv_comp_diagonal x v,
      (Filter.EventuallyEq.iteratedFDeriv 𝕜 h n).self_of_nhds,
      iteratedFDeriv_const_of_ne (Nat.ne_of_gt hpos), Pi.zero_apply, zero_apply]
  rw [hf.sum_perm_apply_eq_factorial_smul v] at hD
  exact (smul_eq_zero.1 hD).resolve_left hn

/-- A symmetric map with vanishing diagonal is zero, once `n !` is invertible. -/
lemma eq_zero_of_apply_const_eq_zero (hf : IsSymmetric f) (hn : (n ! : 𝕜) ≠ 0)
    (h : ∀ v : E, f (fun _ ↦ v) = 0) : f = 0 :=
  hf.eq_zero_of_eventually_apply_const_eq_zero hn (x := 0) (Filter.Eventually.of_forall h)

/-- Polarization: a symmetric map is determined by its diagonal, once `n !` is invertible. -/
lemma eq_of_apply_const_eq (hf : IsSymmetric f) (hg : IsSymmetric g) (hn : (n ! : 𝕜) ≠ 0)
    (h : ∀ v : E, f (fun _ ↦ v) = g (fun _ ↦ v)) : f = g :=
  sub_eq_zero.1 <| (hf.sub hg).eq_zero_of_apply_const_eq_zero hn fun v => by
    rw [sub_apply, h v, sub_self]

end ContinuousMultilinearMap.IsSymmetric
