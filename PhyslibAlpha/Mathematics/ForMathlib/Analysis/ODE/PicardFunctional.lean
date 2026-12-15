/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Nemytskii
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.VolterraOperator
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Smooth dependence of ODE solutions on initial conditions (Robbin's route)

Following Robbin (1968), smooth dependence of solutions of `γ' = f (γ)` on the initial condition
is obtained from the implicit function theorem in Banach spaces, applied to the *Picard
functional*

## i. Overview

`Φ (x, γ) = γ - const x - V (f ∘ γ)`,

on `E × C(Icc a b, E)`, where `V = ODE.volterraCLM ℝ t₀` is the Volterra primitive operator and
`f ∘ γ` is the Nemytskii image `ContinuousMap.nemytskii f γ`.  Zeros of `Φ` are exactly the
solution curves of the initial value problem `γ (t₀) = x`, `γ' = f (γ)` (in integrated form), the
functional is `C^n` when `f` is, and its partial derivative in the curve slot at `(x₀, γ₀)` is
`id - V ∘ (fderiv f ∘ γ₀ ·)`, which is invertible by a Neumann series whenever the interval is
short enough.  The implicit function `x ↦ γ_x` is then a `C^n` local solution map.

* `ODE.picardFunctional`: the Robbin functional `Φ` above.
* `ODE.localFlow`: the implicit function `x ↦ γ_x`, a local solution map of the initial value
  problem.

**Implementation notes**

`ODE.localFlow` is a solution map around a single base curve, not a flow: no group law is
proved.

## ii. Key results

* `ODE.contDiffAt_picardFunctional`: `Φ` is `C^n` at `(x₀, γ₀)` when `f` is `C^n` on an open set
  containing the range of `γ₀` (any `n ≠ ω`).
* `ODE.fderiv_picardFunctional_comp_inr`: the partial derivative of `Φ` in the curve slot is
  `id - volterraCLM ℝ t₀ ∘L clmApplyL (nemytskii (fderiv ℝ f) γ₀)`.
* `ODE.isInvertible_fderiv_picardFunctional_comp_inr`: this partial derivative is invertible when
  `‖volterraCLM ℝ t₀ ∘L clmApplyL (nemytskii (fderiv ℝ f) γ₀)‖ < 1`; the norm-product sufficient
  condition `max (b - t₀) (t₀ - a) * ‖nemytskii (fderiv ℝ f) γ₀‖ < 1` is provided by
  `ODE.norm_volterraCLM_comp_clmApplyL_le`.
* `ODE.picardFunctional_eq_zero_iff`: zeros of `Φ (x, ·)` are exactly the curves with `γ t₀ = x`
  solving `γ' = f (γ)` on `Icc a b`.
* `ODE.contDiffAt_localFlow`: the solution curve depends `C^n` on the initial condition at `x₀`.
* `ODE.localFlow_apply_self`: `γ_{x₀} = γ₀`.
* `ODE.eventually_localFlow_solves`: if `γ₀` solves the initial value problem at `x₀`, then for
  all `x` near `x₀`, `γ_x` solves it at `x`.
* `ODE.contDiffAt_localFlow_apply`: the value `x ↦ γ_x t` at a fixed time is `C^n` at `x₀`.
* `ODE.eventually_picardFunctional_eq_zero_iff_localFlow`: local uniqueness.

## iii. Table of contents

- A. The Picard functional
- B. The partial derivative in the curve slot
- C. Invertibility of the partial derivative
- D. Invertibility on the whole interval
- E. The zero set of the Picard functional
- F. The local solution map

## iv. References

* J. W. Robbin, *On the existence theorem for differential equations*,
  Proc. Amer. Math. Soc. 19 (1968), 1005–1006.
-/

@[expose] public section

open Function Set Filter Topology ContinuousMap
open scoped ContDiff Nat Interval

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

/-!
## A. The Picard functional
-/

/-- The Robbin–Picard functional on `E × C(Icc a b, E)`:
`Φ (x, γ) = γ - const x - volterraCLM ℝ t₀ (nemytskii f γ)`.  Its zeros in the curve slot are the
solutions of the initial value problem `γ (t₀) = x`, `γ' = f (γ)` (see
`ODE.picardFunctional_eq_zero_iff`), and smooth dependence of solutions on `x` is obtained by
applying the implicit function theorem to it (see `ODE.localFlow`). -/
noncomputable def picardFunctional (t₀ : Icc a b) (f : E → E) (p : E × C(Icc a b, E)) :
    C(Icc a b, E) :=
  p.2 - ContinuousLinearMap.const ℝ (Icc a b) p.1 - volterraCLM ℝ t₀ (nemytskii f p.2)

@[simp]
lemma picardFunctional_apply (t₀ : Icc a b) (f : E → E) (x : E) (γ : C(Icc a b, E)) :
    picardFunctional t₀ f (x, γ) =
      γ - ContinuousLinearMap.const ℝ (Icc a b) x - volterraCLM ℝ t₀ (nemytskii f γ) :=
  rfl

variable {f : E → E} {U : Set E} {γ₀ : C(Icc a b, E)} {n : ℕ∞ω}

/-- The Picard functional of a `C^n` vector field (`n ≠ ω`) is `C^n` at every point `(x₀, γ₀)`
whose curve has range inside the regularity domain. -/
lemma contDiffAt_picardFunctional (t₀ : Icc a b) (hn : n ≠ ω) (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E) :
    ContDiffAt ℝ n (picardFunctional t₀ f) (x₀, γ₀) := by
  have h2 : ContDiffAt ℝ n
      (fun p : E × C(Icc a b, E) => ContinuousLinearMap.const ℝ (Icc a b) p.1) (x₀, γ₀) :=
    ((ContinuousLinearMap.const ℝ (Icc a b)).comp
      (ContinuousLinearMap.fst ℝ E C(Icc a b, E))).contDiff.contDiffAt
  have h3 : ContDiffAt ℝ n
      (fun p : E × C(Icc a b, E) => volterraCLM ℝ t₀ (nemytskii f p.2)) (x₀, γ₀) :=
    (volterraCLM ℝ t₀).contDiff.contDiffAt.comp (x₀, γ₀)
      ((contDiffAt_nemytskii hn hU hf hγ₀).comp (x₀, γ₀) contDiffAt_snd)
  exact (contDiffAt_snd.sub h2).sub h3

/-!
## B. The partial derivative in the curve slot
-/

/-- The Picard functional of a vector field `C¹` within `s ∩ U`, `s` convex with unique
derivatives and `U` open, is differentiable within the pairs whose curve has range in `s ∩ U`,
with derivative `(x, γ) ↦ γ - const x - V ((fderivWithin ℝ f s ∘ γ₀) · γ)`.  Corners are allowed:
`s` may be the range of a model with corners. -/
lemma hasFDerivWithinAt_picardFunctional {s : Set E} (t₀ : Icc a b) (hs : Convex ℝ s)
    (hs' : UniqueDiffOn ℝ s) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f (s ∩ U))
    (hγ₀ : range ⇑γ₀ ⊆ s ∩ U) (x₀ : E) :
    HasFDerivWithinAt (picardFunctional t₀ f)
      (ContinuousLinearMap.snd ℝ E C(Icc a b, E) -
        (ContinuousLinearMap.const ℝ (Icc a b)).comp (ContinuousLinearMap.fst ℝ E C(Icc a b, E)) -
        (volterraCLM ℝ t₀).comp ((clmApplyL (nemytskii (fderivWithin ℝ f s) γ₀)).comp
          (ContinuousLinearMap.snd ℝ E C(Icc a b, E))))
      (univ ×ˢ {γ : C(Icc a b, E) | range γ ⊆ s ∩ U}) (x₀, γ₀) := by
  have hN : HasFDerivWithinAt (fun p : E × C(Icc a b, E) => nemytskii f p.2)
      ((clmApplyL (nemytskii (fderivWithin ℝ f s) γ₀)).comp
        (ContinuousLinearMap.snd ℝ E C(Icc a b, E)))
      (univ ×ˢ {γ : C(Icc a b, E) | range γ ⊆ s ∩ U}) (x₀, γ₀) :=
    HasFDerivWithinAt.comp (g := nemytskii f) (x₀, γ₀)
      (hasFDerivWithinAt_nemytskii hs hs' hU hf hγ₀) hasFDerivWithinAt_snd fun _ hp => hp.2
  have hV : HasFDerivWithinAt (fun p : E × C(Icc a b, E) => volterraCLM ℝ t₀ (nemytskii f p.2))
      ((volterraCLM ℝ t₀).comp ((clmApplyL (nemytskii (fderivWithin ℝ f s) γ₀)).comp
        (ContinuousLinearMap.snd ℝ E C(Icc a b, E))))
      (univ ×ˢ {γ : C(Icc a b, E) | range γ ⊆ s ∩ U}) (x₀, γ₀) :=
    (volterraCLM ℝ t₀ : C(Icc a b, E) →L[ℝ] C(Icc a b, E)).hasFDerivAt.comp_hasFDerivWithinAt
      (x₀, γ₀) hN
  exact (hasFDerivWithinAt_snd.sub ((ContinuousLinearMap.const ℝ (Icc a b)).comp
    (ContinuousLinearMap.fst ℝ E C(Icc a b, E))).hasFDerivWithinAt).sub hV

/-- The Picard functional of a `C¹` vector field is differentiable, with derivative
`(x, γ) ↦ γ - const x - V ((fderiv ℝ f ∘ γ₀) · γ)`. -/
lemma hasFDerivAt_picardFunctional (t₀ : Icc a b) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E) :
    HasFDerivAt (picardFunctional t₀ f)
      (ContinuousLinearMap.snd ℝ E C(Icc a b, E) -
        (ContinuousLinearMap.const ℝ (Icc a b)).comp (ContinuousLinearMap.fst ℝ E C(Icc a b, E)) -
        (volterraCLM ℝ t₀).comp ((clmApplyL (nemytskii (fderiv ℝ f) γ₀)).comp
          (ContinuousLinearMap.snd ℝ E C(Icc a b, E)))) (x₀, γ₀) := by
  have h := hasFDerivWithinAt_picardFunctional t₀ convex_univ uniqueDiffOn_univ hU
    (by rwa [univ_inter]) (by rwa [univ_inter]) x₀
  rw [univ_inter, fderivWithin_univ] at h
  exact h.hasFDerivAt (prod_mem_nhds univ_mem ((isOpen_setOfPred_range_subset hU).mem_nhds hγ₀))

/-- The partial derivative of the Picard functional in the curve slot at `(x₀, γ₀)` is
`id - volterraCLM ℝ t₀ ∘L clmApplyL (nemytskii (fderiv ℝ f) γ₀)`. -/
lemma fderiv_picardFunctional_comp_inr (t₀ : Icc a b) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E) :
    (fderiv ℝ (picardFunctional t₀ f) (x₀, γ₀)).comp
        (ContinuousLinearMap.inr ℝ E C(Icc a b, E)) =
      ContinuousLinearMap.id ℝ C(Icc a b, E) -
        (volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderiv ℝ f) γ₀)) := by
  rw [(hasFDerivAt_picardFunctional t₀ hU hf hγ₀ x₀).fderiv]
  ext g t
  simp

/-!
## C. Invertibility of the partial derivative
-/

/-- Norm bound for the field-dependent part of the curve-slot derivative of the Picard
functional: composing the Volterra primitive with pointwise application of a continuous family of
operators contracts by the interval length times the sup-norm of the family. -/
lemma norm_volterraCLM_comp_clmApplyL_le (t₀ : Icc a b) (g : C(Icc a b, E →L[ℝ] E)) :
    ‖(volterraCLM ℝ t₀).comp (clmApplyL g)‖ ≤ max (b - t₀) (t₀ - a) * ‖g‖ := by
  have h2 : ‖(clmApplyL g : C(Icc a b, E) →L[ℝ] C(Icc a b, E))‖ ≤ ‖g‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun h ↦ ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg g) (norm_nonneg h))).2 fun t ↦ ?_
    rw [clmApplyL_apply]
    exact ((g t).le_opNorm (h t)).trans (mul_le_mul (g.norm_coe_le_norm t)
      (h.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))
  calc ‖(volterraCLM ℝ t₀).comp (clmApplyL g)‖
      ≤ ‖(volterraCLM ℝ t₀ : C(Icc a b, E) →L[ℝ] C(Icc a b, E))‖ * ‖clmApplyL g‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ max (b - t₀) (t₀ - a) * ‖g‖ :=
        mul_le_mul (norm_volterraCLM_le ℝ t₀) h2 (ContinuousLinearMap.opNorm_nonneg _)
          (le_max_of_le_left (sub_nonneg.2 t₀.2.2))

/-- Sufficient smallness condition for the Neumann-series hypothesis of `ODE.localFlow`: if the
operator family `g` is pointwise bounded by `K₀` and the interval length times `K₀` is less than
one, the composed operator is a contraction. -/
lemma norm_volterraCLM_comp_clmApplyL_lt_one (t₀ : Icc a b) {g : C(Icc a b, E →L[ℝ] E)} {K₀ : ℝ}
    (hK₀ : 0 ≤ K₀) (hg : ∀ t, ‖g t‖ ≤ K₀) (hT : max (b - t₀) (t₀ - a) * K₀ < 1) :
    ‖(volterraCLM ℝ t₀).comp (clmApplyL g)‖ < 1 :=
  calc ‖(volterraCLM ℝ t₀).comp (clmApplyL g)‖
      ≤ max (b - t₀) (t₀ - a) * ‖g‖ := norm_volterraCLM_comp_clmApplyL_le t₀ g
    _ ≤ max (b - t₀) (t₀ - a) * K₀ := by
        refine mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ hK₀).2 hg) ?_
        exact le_max_of_le_left (sub_nonneg.2 t₀.2.2)
    _ < 1 := hT

/-- Invertibility of the curve-slot derivative of the Picard functional: if the composed
operator `volterraCLM ℝ t₀ ∘L clmApplyL (nemytskii (fderiv ℝ f) γ₀)` has norm `< 1`, the partial
derivative `id - ⋯` is invertible via the Neumann series. -/
lemma isInvertible_fderiv_picardFunctional_comp_inr [CompleteSpace E] (t₀ : Icc a b)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E)
    (hlt : ‖(volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderiv ℝ f) γ₀))‖ < 1) :
    ((fderiv ℝ (picardFunctional t₀ f) (x₀, γ₀)).comp
      (ContinuousLinearMap.inr ℝ E C(Icc a b, E))).IsInvertible := by
  rw [fderiv_picardFunctional_comp_inr t₀ hU hf hγ₀ x₀]
  set A := (volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderiv ℝ f) γ₀)) with hA
  have hu : ((C(Icc a b, E) →L[ℝ] C(Icc a b, E)))ˣ := Units.oneSub A hlt
  refine ⟨ContinuousLinearEquiv.ofUnit ⟨1 - A, (Units.oneSub A hlt).inv, ?_, ?_⟩, ?_⟩
  · exact (Units.oneSub A hlt).val_inv
  · exact (Units.oneSub A hlt).inv_val
  · rw [← ContinuousLinearMap.one_def]
    rfl

/-- Variant of `ODE.isInvertible_fderiv_picardFunctional_comp_inr` with the norm-product
sufficient condition: interval length times the sup-norm of `fderiv ℝ f` along `γ₀` less
than one. -/
lemma isInvertible_fderiv_picardFunctional_comp_inr_of_norm_lt [CompleteSpace E]
    (t₀ : Icc a b) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E)
    (hlt : max (b - t₀) (t₀ - a) * ‖nemytskii (fderiv ℝ f) γ₀‖ < 1) :
    ((fderiv ℝ (picardFunctional t₀ f) (x₀, γ₀)).comp
      (ContinuousLinearMap.inr ℝ E C(Icc a b, E))).IsInvertible :=
  isInvertible_fderiv_picardFunctional_comp_inr t₀ hU hf hγ₀ x₀
    ((norm_volterraCLM_comp_clmApplyL_le t₀ _).trans_lt hlt)

/-!
## D. Invertibility on the whole interval
-/

/-- Pointwise bound on the powers of the Volterra operator composed with pointwise application of
a family of operators: the `n`-th power gains the factor `(‖g‖ * |t - t₀|) ^ n / n !`. -/
lemma norm_volterraCLM_comp_clmApplyL_pow_apply_le (t₀ : Icc a b) (g : C(Icc a b, E →L[ℝ] E))
    (n : ℕ) (h : C(Icc a b, E)) (t : Icc a b) :
    ‖(((volterraCLM ℝ t₀).comp (clmApplyL g)) ^ n) h t‖ ≤
      (‖g‖ * |(t : ℝ) - t₀|) ^ n / n ! * ‖h‖ := by
  induction n generalizing t with
  | zero => simpa using h.norm_coe_le_norm t
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, volterraCLM_apply, intervalIntegral.norm_intervalIntegral_eq]
    calc ‖∫ s in Ι (t₀ : ℝ) t, clmApplyL g ((((volterraCLM ℝ t₀).comp (clmApplyL g)) ^ n) h)
          (projIcc a b (le_trans t₀.2.1 t₀.2.2) s)‖
        ≤ ∫ s in Ι (t₀ : ℝ) t, ‖g‖ ^ (n + 1) / n ! * ‖h‖ * |s - (t₀ : ℝ)| ^ n := by
          refine MeasureTheory.norm_integral_le_of_norm_le
            (Continuous.integrableOn_uIoc (by fun_prop)) ?_
          refine (MeasureTheory.ae_restrict_mem measurableSet_uIoc).mono fun s hs => ?_
          have hs' : s ∈ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc t₀.2 t.2) hs
          rw [projIcc_of_mem _ hs', clmApplyL_apply]
          calc ‖g ⟨s, hs'⟩ ((((volterraCLM ℝ t₀).comp (clmApplyL g)) ^ n) h ⟨s, hs'⟩)‖
              ≤ ‖g‖ * ‖(((volterraCLM ℝ t₀).comp (clmApplyL g)) ^ n) h ⟨s, hs'⟩‖ :=
                ((g _).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (norm_nonneg _))
            _ ≤ ‖g‖ * ((‖g‖ * |s - (t₀ : ℝ)|) ^ n / n ! * ‖h‖) := by gcongr; exact ih _
            _ = ‖g‖ ^ (n + 1) / n ! * ‖h‖ * |s - (t₀ : ℝ)| ^ n := by ring
      _ = (‖g‖ * |(t : ℝ) - t₀|) ^ (n + 1) / (n + 1) ! * ‖h‖ := by
          rw [MeasureTheory.integral_const_mul, integral_pow_abs_sub_uIoc, Nat.factorial_succ]
          push_cast
          field_simp
          ring

/-- Operator-norm bound on the powers of the Volterra operator composed with pointwise
application: `‖(V ∘ g) ^ n‖ ≤ (‖g‖ * (b - a)) ^ n / n !`. -/
lemma norm_volterraCLM_comp_clmApplyL_pow_le (t₀ : Icc a b) (g : C(Icc a b, E →L[ℝ] E))
    (n : ℕ) :
    ‖((volterraCLM ℝ t₀).comp (clmApplyL g)) ^ n‖ ≤ (‖g‖ * (b - a)) ^ n / n ! := by
  have hab : 0 ≤ b - a := sub_nonneg.2 (t₀.2.1.trans t₀.2.2)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  refine (norm_volterraCLM_comp_clmApplyL_pow_apply_le t₀ g n h t).trans ?_
  have ht : |(t : ℝ) - t₀| ≤ b - a := by
    rw [← Real.dist_eq]
    exact Real.dist_le_of_mem_Icc t.2 t₀.2
  gcongr

/-- **Quasinilpotence of the Volterra operator**: the curve-slot derivative
`id - V ∘ (g ·)` of the Picard functional is invertible on every compact interval, whatever the
length of the interval and the size of `g`.  Some power of `V ∘ (g ·)` has norm `< 1`, by the
factorial bound `ODE.norm_volterraCLM_comp_clmApplyL_pow_le`, and a geometric sum inverts
`1 - V ∘ (g ·)` from the inverse of `1 - (V ∘ (g ·)) ^ N`. -/
lemma isInvertible_one_sub_volterraCLM_comp_clmApplyL [CompleteSpace E] (t₀ : Icc a b)
    (g : C(Icc a b, E →L[ℝ] E)) :
    (1 - (volterraCLM ℝ t₀).comp (clmApplyL g)).IsInvertible := by
  set B := (volterraCLM ℝ t₀).comp (clmApplyL g)
  obtain ⟨N, hN⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop (‖g‖ * (b - a))).eventually
    (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one (R := C(Icc a b, E) →L[ℝ] C(Icc a b, E))
    ((norm_volterraCLM_comp_clmApplyL_pow_le t₀ g N).trans_lt hN)
  obtain ⟨w, hw⟩ := isUnit_iff_exists_and_exists.2
    ⟨⟨(∑ i ∈ Finset.range N, B ^ i) * ↑u⁻¹, by
      rw [← mul_assoc, mul_neg_geom_sum, ← hu, Units.mul_inv]⟩,
     ⟨↑u⁻¹ * ∑ i ∈ Finset.range N, B ^ i, by
      rw [mul_assoc, geom_sum_mul_neg, ← hu, Units.inv_mul]⟩⟩
  exact ⟨ContinuousLinearEquiv.ofUnit w, hw ▸ rfl⟩

/-!
## E. The zero set of the Picard functional
-/

/-- Algebraic rearrangement: `Φ (x, γ) = 0` iff `γ` satisfies the fixed-point (integral)
equation `γ = const x + volterraCLM ℝ t₀ (nemytskii f γ)`. -/
lemma picardFunctional_eq_zero_iff_eq_add (t₀ : Icc a b) (f : E → E) (x : E)
    (γ : C(Icc a b, E)) :
    picardFunctional t₀ f (x, γ) = 0 ↔
      γ = ContinuousLinearMap.const ℝ (Icc a b) x + volterraCLM ℝ t₀ (nemytskii f γ) := by
  rw [picardFunctional_apply, sub_sub, sub_eq_zero]

/-- Zeros of the Picard functional are exactly the IVP solutions: for a continuous vector
field `f` and a curve `γ` with range inside the continuity domain, `Φ (x, γ) = 0` iff
`γ t₀ = x` and (the `projIcc`-extension of) `γ` has derivative `f (γ t)` within `Icc a b` at
every `t ∈ Icc a b`. -/
lemma picardFunctional_eq_zero_iff [CompleteSpace E] (t₀ : Icc a b)
    (hf : ContinuousOn f U) {γ : C(Icc a b, E)} (hγ : range ⇑γ ⊆ U) (x : E) :
    picardFunctional t₀ f (x, γ) = 0 ↔
      γ t₀ = x ∧ ∀ t : Icc a b,
        HasDerivWithinAt (fun s : ℝ => γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) s)) (f (γ t))
          (Icc a b) (t : ℝ) := by
  have hNγ : ∀ t : Icc a b, nemytskii f γ t = f (γ t) :=
    nemytskii_apply_of_range_subset hf hγ
  constructor
  · intro h
    rw [picardFunctional_eq_zero_iff_eq_add] at h
    refine ⟨by rw [h]; simp, fun t => ?_⟩
    have hV : HasDerivWithinAt
        (fun u : ℝ =>
          x + volterraCLM ℝ t₀ (nemytskii f γ) (projIcc a b (le_trans t₀.2.1 t₀.2.2) u))
        (f (γ t)) (Icc a b) (t : ℝ) := by
      have h' := (hasDerivWithinAt_volterraCLM_apply ℝ t₀ (nemytskii f γ) t.2).const_add x
      rwa [Subtype.coe_eta, hNγ t] at h'
    refine hV.congr (fun y _ => ?_) ?_
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  · rintro ⟨ht₀x, hd⟩
    rw [picardFunctional_eq_zero_iff_eq_add]
    have hc : Continuous fun s : Icc a b => f (γ s) :=
      hf.comp_continuous γ.continuous fun s => hγ (mem_range_self s)
    have hNeq : (⟨fun s : Icc a b => f (γ s), hc⟩ : C(Icc a b, E)) = nemytskii f γ :=
      ContinuousMap.ext fun s => (hNγ s).symm
    have hαeq : ∀ u : ℝ, ∀ hu : u ∈ Icc a b,
        γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) u) = γ ⟨u, hu⟩ := fun u hu =>
      congrArg γ (projIcc_of_mem _ hu)
    ext t
    have hsol : picard (fun _ y => f y) t₀
          (γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) (t₀ : ℝ)))
          (fun s => γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) s)) t
        = γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) (t : ℝ)) := by
      refine picard_eq_of_hasDerivAt (f := fun _ y => f y) (t₀ := (t₀ : ℝ))
        (α := fun s => γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) s)) (u := U) (t := (t : ℝ))
        ?_ ?_ ?_
      · exact hf.comp continuous_snd.continuousOn fun p hp => hp.2
      · intro t' ht'
        have ht'' : t' ∈ Icc a b := uIcc_subset_Icc t₀.2 t.2 ht'
        have hd' := (hd ⟨t', ht''⟩).mono (uIcc_subset_Icc t₀.2 t.2)
        show HasDerivWithinAt _ (f (γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) t'))) _ _
        rwa [hαeq t' ht'']
      · exact fun t' _ => hγ (mem_range_self _)
    have e₀ : γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) (t₀ : ℝ)) = x := by
      rw [hαeq (t₀ : ℝ) t₀.2, Subtype.coe_eta]; exact ht₀x
    have eₜ : γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) (t : ℝ)) = γ t := by
      rw [hαeq (t : ℝ) t.2, Subtype.coe_eta]
    rw [e₀, eₜ] at hsol
    have hkey : picard (fun _ y => f y) t₀ x
        (fun s => γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) s)) t =
        x + volterraCLM ℝ t₀ (nemytskii f γ) t := by
      rw [← hNeq]
      exact picard_eq_add_volterraCLM ℝ (fun _ y => f y) t₀ x γ hc t
    calc γ t = picard (fun _ y => f y) t₀ x
          (fun s => γ (projIcc a b (le_trans t₀.2.1 t₀.2.2) s)) t := hsol.symm
      _ = x + volterraCLM ℝ t₀ (nemytskii f γ) t := hkey
      _ = (ContinuousLinearMap.const ℝ (Icc a b) x + volterraCLM ℝ t₀ (nemytskii f γ)) t := by
          simp

/-!
## F. The local solution map
-/

section LocalFlow

variable [CompleteSpace E]

/-- The local solution map of the initial value problem (Robbin): given a `C^n` vector field
`f` (with `n ≠ 0`, `n ≠ ω`) on an open set `U`, a base curve `γ₀` with range inside `U`, and an
interval short enough that the curve-slot derivative of the Picard functional is invertible, the
implicit function theorem produces a map `E → C(Icc a b, E)` sending an initial condition `x`
near `x₀` to a zero of `Φ (x, ·)`, hence to a solution curve of `γ (t₀) = x`, `γ' = f (γ)` when
`γ₀` is one (`ODE.eventually_localFlow_solves`). Outside a neighbourhood of `x₀` its value is
junk. It is a solution map, not a flow: no group law is proved. -/
noncomputable def localFlow (t₀ : Icc a b) (hn : n ≠ 0) (hnω : n ≠ ω) (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E)
    (hlt : ‖(volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderiv ℝ f) γ₀))‖ < 1) :
    E → C(Icc a b, E) :=
  (contDiffAt_picardFunctional t₀ hnω hU hf hγ₀ x₀).implicitFunction hn
    (isInvertible_fderiv_picardFunctional_comp_inr t₀ hU
      (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)) hγ₀ x₀ hlt)

variable (t₀ : Icc a b) (hn : n ≠ 0) (hnω : n ≠ ω) (hU : IsOpen U)
  (hf : ContDiffOn ℝ n f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E)
  (hlt : ‖(volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderiv ℝ f) γ₀))‖ < 1)

/-- Smooth dependence on initial conditions: the local solution map is `C^n` at the base
initial condition. -/
lemma contDiffAt_localFlow :
    ContDiffAt ℝ n (localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt) x₀ :=
  (contDiffAt_picardFunctional t₀ hnω hU hf hγ₀ x₀).contDiffAt_implicitFunction hn
    (isInvertible_fderiv_picardFunctional_comp_inr t₀ hU
      (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)) hγ₀ x₀ hlt)

/-- At the base initial condition, the local solution map returns the base curve. -/
lemma localFlow_apply_self :
    localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x₀ = γ₀ :=
  (contDiffAt_picardFunctional t₀ hnω hU hf hγ₀ x₀).implicitFunction_apply_self hn
    (isInvertible_fderiv_picardFunctional_comp_inr t₀ hU
      (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)) hγ₀ x₀ hlt)

/-- The local solution map produces zeros of the Picard functional near a base zero. -/
lemma eventually_picardFunctional_localFlow_eq_zero
    (hzero : picardFunctional t₀ f (x₀, γ₀) = 0) :
    ∀ᶠ x in 𝓝 x₀, picardFunctional t₀ f (x, localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x) = 0 := by
  have h := (contDiffAt_picardFunctional t₀ hnω hU hf hγ₀ x₀).eventually_apply_implicitFunction hn
    (isInvertible_fderiv_picardFunctional_comp_inr t₀ hU
      (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)) hγ₀ x₀ hlt)
  rw [hzero] at h
  exact h

/-- Local uniqueness: near `(x₀, γ₀)`, the zeros of the Picard functional are exactly the
graph of the local solution map. -/
lemma eventually_picardFunctional_eq_zero_iff_localFlow
    (hzero : picardFunctional t₀ f (x₀, γ₀) = 0) :
    ∀ᶠ p in 𝓝 (x₀, γ₀), picardFunctional t₀ f p = 0 ↔
      localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt p.1 = p.2 := by
  have h := (contDiffAt_picardFunctional t₀ hnω hU hf hγ₀
      x₀).eventually_apply_eq_iff_implicitFunction hn
    (isInvertible_fderiv_picardFunctional_comp_inr t₀ hU
      (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)) hγ₀ x₀ hlt)
  rw [hzero] at h
  exact h

/-- Smooth dependence of the time-`t` value on initial conditions: for every fixed time
`t`, the map `x ↦ (localFlow ⋯ x) t` is `C^n` at the base initial condition. -/
lemma contDiffAt_localFlow_apply (t : Icc a b) :
    ContDiffAt ℝ n (fun x => localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x t) x₀ := by
  have h1 : ContDiffAt ℝ n (localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt) x₀ :=
    contDiffAt_localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt
  have h2 : ContDiffAt ℝ n
      (⇑(ContinuousMap.evalCLM ℝ t : C(Icc a b, E) →L[ℝ] E) ∘
        localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt) x₀ :=
    ((ContinuousMap.evalCLM ℝ t : C(Icc a b, E) →L[ℝ] E).contDiff.contDiffAt).comp x₀ h1
  exact h2

/-- The local solution map solves the initial value problem: if the base curve is a solution
(equivalently `Φ (x₀, γ₀) = 0`), then for every initial condition `x` near `x₀` the curve
`localFlow ⋯ x` starts at `x` at time `t₀` and has derivative `f` along itself within
`Icc a b`. -/
lemma eventually_localFlow_solves (hzero : picardFunctional t₀ f (x₀, γ₀) = 0) :
    ∀ᶠ x in 𝓝 x₀, localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x t₀ = x ∧
      ∀ t : Icc a b, HasDerivWithinAt
        (fun s : ℝ =>
          localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x (projIcc a b (le_trans t₀.2.1 t₀.2.2) s))
        (f (localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x t)) (Icc a b) (t : ℝ) := by
  have hev : ∀ᶠ x in 𝓝 x₀, range ⇑(localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x) ⊆ U := by
    have hmem : localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt x₀ ∈
        {γ : C(Icc a b, E) | range ⇑γ ⊆ U} := by
      rw [localFlow_apply_self]; exact hγ₀
    exact (contDiffAt_localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt).continuousAt.eventually_mem
      ((isOpen_setOfPred_range_subset hU).mem_nhds hmem)
  filter_upwards [eventually_picardFunctional_localFlow_eq_zero t₀ hn hnω hU hf hγ₀ x₀ hlt hzero,
    hev] with x h1 h2
  exact (picardFunctional_eq_zero_iff t₀ hf.continuousOn h2 x).1 h1

end LocalFlow

end ODE
