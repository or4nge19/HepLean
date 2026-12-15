/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.IntegratingFactor
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Divergence

/-!
# Transport of a density along integral curves

Let `U` be a vector field on `M`, `D` a connection on `TM` and `ρ : M → ℝ`.

## i. Overview

Along an integral
curve `γ` of `U`, the derivative of `ρ ∘ γ` is `div (ρ U) - ρ div U`, with the divergence of `D`.
If `ρ U` is divergence-free along `γ`, then `ρ (γ b)` is `ρ (γ a)` times the exponential of minus
the integral of `div U` along `γ` from `a` to `b`, assuming only that `div U ∘ γ` is integrable;
if `ρ (γ a) > 0`, then `ρ ∘ γ` tends to `+∞` exactly when that integral tends to `-∞`. In
relativity this is the continuity equation for the density of a conserved current.

**Implementation notes**

Integrability of `div U ∘ γ` cannot be dropped, because a non-integrable interval integral is
`0`: on `ℝ²` with the flat connection, `U = (1, -2y/x)`, `γ t = (t, 0)` and `ρ` equal to `x²` for
`x ≤ 0` and to `2x²` for `x > 0` give `ρ (γ 1) = 2 ≠ 1 = ρ (γ (-1))`.

## ii. Key results

* `IsMIntegralCurveAt.hasDerivAt_comp_divergence_smul`: the derivative of `ρ` along `γ`.
* `IsMIntegralCurveOn.eq_exp_neg_integral_divergence_mul`: the solution formula on `[a, b]`.
* `IsMIntegralCurveOn.tendsto_density_atTop_iff`: the density blows up exactly when the
  integrated divergence tends to `-∞`.

## iii. Table of contents

- A. Transport of a density along integral curves

## iv. References

* Y. Choquet-Bruhat, H. Friedrich, *Motion of isolated bodies*, arXiv:gr-qc/0605096.
-/

/-!
## A. Transport of a density along integral curves
-/

public section

open Bundle Filter MeasureTheory NormedSpace Set
open scoped Manifold Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {U : Π x : M, TangentSpace I x} {γ : ℝ → M} {ρ : M → ℝ} {a b : ℝ}

/-- Along an integral curve of `U`, the derivative of `ρ ∘ γ` is `div (ρ U) - ρ div U`. -/
lemma IsMIntegralCurveAt.hasDerivAt_comp_divergence_smul {t : ℝ}
    (hγ : IsMIntegralCurveAt γ U t) (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hρ : MDiffAt ρ (γ t)) (hU : MDiffAt (T% U) (γ t)) :
    HasDerivAt (ρ ∘ γ) (D.divergence (ρ • U) (γ t) - ρ (γ t) * D.divergence U (γ t)) t := by
  have hd := hγ.hasMFDerivAt.mdifferentiableAt
  have he := mvfderiv_comp_apply t hρ hd ((fromTangentSpace (𝕜 := ℝ) t).symm 1)
  rw [mvfderiv_eq_fderiv] at he
  change deriv (ρ ∘ γ) t = mvfderiv I ρ (γ t) _ at he
  have hv : mfderiv 𝓘(ℝ) I γ t ((fromTangentSpace (𝕜 := ℝ) t).symm 1) = U (γ t) :=
    hγ.mfderiv.self_of_nhds
  rw [hv] at he
  rw [D.divergence_smul hU hρ, add_sub_cancel_left, ← he]
  exact (mdifferentiableAt_iff_differentiableAt.mp (hρ.comp t hd)).hasDerivAt

/-- If `ρ U` is divergence-free along an integral curve `γ` of `U` on `[a, b]`, then
`ρ (γ b)` is `ρ (γ a)` times the exponential of minus the integral of `div U` along `γ`.
The divergence need only be integrable, and `ρ` may have either sign. -/
lemma IsMIntegralCurveOn.eq_exp_neg_integral_divergence_mul
    (hγ : IsMIntegralCurveOn γ U (uIcc a b))
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : ContinuousOn (ρ ∘ γ) (uIcc a b))
    (hρ : ∀ t ∈ uIoo a b, MDiffAt ρ (γ t))
    (hU : ∀ᵐ t, t ∈ uIoo a b → MDiffAt (T% U) (γ t))
    (hm : ∀ᵐ t, t ∈ uIoo a b → D.divergence (ρ • U) (γ t) = 0)
    (hθ : IntervalIntegrable (D.divergence U ∘ γ) volume a b) :
    ρ (γ b) = Real.exp (-(∫ t in a..b, D.divergence U (γ t))) * ρ (γ a) := by
  have hg (t : ℝ) (ht : t ∈ uIoo a b) :=
    hγ.isMIntegralCurveAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) uIoo_subset_uIcc_self)
  refine eq_exp_neg_integral_smul_of_differentiableOn_of_ae (f := ρ ∘ γ) hc ?_ hθ ?_
  · intro t ht
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((hρ t ht).comp t (hg t ht).hasMFDerivAt.mdifferentiableAt)).differentiableWithinAt
  · filter_upwards [hm, hU, volume.ae_ne (min a b), volume.ae_ne (max a b)] with t htM htU h₁ h₂ ht
    have ht' : t ∈ uIoo a b := ⟨lt_of_le_of_ne ht.1 h₁.symm, lt_of_le_of_ne ht.2 h₂⟩
    simpa only [htM ht', zero_sub, Function.comp_apply, smul_eq_mul, neg_mul, mul_neg, mul_comm]
      using (hg t ht').hasDerivAt_comp_divergence_smul D (hρ t ht') (htU ht')

/-- If `ρ (γ a) > 0`, then `ρ ∘ γ` tends to `+∞` along `l` exactly when the integral of `div U`
along `γ` tends to `-∞`; `l` may approach a finite endpoint of `s` or an infinite end. -/
lemma IsMIntegralCurveOn.tendsto_density_atTop_iff
    {s : Set ℝ} {l : Filter ℝ} (hγ : IsMIntegralCurveOn γ U s) (hs : IsPreconnected s)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _)) (ha : a ∈ s)
    (hpos : 0 < ρ (γ a)) (hl : s ∈ l) (hc : ContinuousOn (ρ ∘ γ) s)
    (hρ : ∀ t ∈ interior s, MDiffAt ρ (γ t))
    (hU : ∀ᵐ t, t ∈ interior s → MDiffAt (T% U) (γ t))
    (hm : ∀ᵐ t, t ∈ interior s → D.divergence (ρ • U) (γ t) = 0)
    (hθ : LocallyIntegrableOn (D.divergence U ∘ γ) s volume) :
    Tendsto (ρ ∘ γ) l atTop ↔ Tendsto (fun t ↦ ∫ u in a..t, D.divergence U (γ u)) l atBot := by
  have he : (ρ ∘ γ) =ᶠ[l] fun t ↦ Real.exp (-(∫ u in a..t, D.divergence U (γ u))) * ρ (γ a) := by
    filter_upwards [hl] with t ht
    have hJ := hs.ordConnected.uIcc_subset ha ht
    have ho : uIoo a t ⊆ interior s := interior_maximal (uIoo_subset_uIcc_self.trans hJ) isOpen_Ioo
    exact (hγ.mono hJ).eq_exp_neg_integral_divergence_mul D (hc.mono hJ)
      (fun x hx ↦ hρ x (ho hx)) (hU.mono fun x h hx ↦ h (ho hx))
      (hm.mono fun x h hx ↦ h (ho hx))
      ((intervalIntegrable_iff' (by finiteness)).mpr
        (hθ.integrableOn_compact_subset hJ isCompact_uIcc))
  rw [tendsto_congr' he, tendsto_mul_const_atTop_of_pos hpos, Real.tendsto_exp_comp_atTop,
    tendsto_neg_atTop_iff]
