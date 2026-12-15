/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Submanifold
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Lorentzian length

The Lorentzian length, or proper time, of a curve `γ` between parameters `a` and `b` is
`L(γ; a, b) = ∫_a^b √⟪γ'(t), γ'(t)⟫ dt`.

## i. Overview

On a causal curve, `0 ≤ ⟪γ', γ'⟫`, this is O'Neill's
arc length `∫ |γ'|` with `|v| = |⟪v, v⟫|^{1/2}` (Definition 5.11;
`lorentzianLength_eq_integral_sqrt_abs`). Causality is a hypothesis of the theorems that need it,
not part of the definition: on spacelike stretches the integrand is the junk value
`√(negative) = 0`, and `L(γ; b, a) = -L(γ; a, b)` as for every interval integral. No signature
is assumed, so the definition serves every pseudo-Riemannian manifold; it is the proper time when
the metric is Lorentzian.

For a `C¹` curve and a continuous metric the integrand is continuous, so `s ↦ L(γ; a, s)` has
derivative `√⟪γ'(s), γ'(s)⟫`, and a primitive of the integrand computes the length: this is how
the proper time of an explicit curve is evaluated. Monotone reparametrizations preserve the length
(O'Neill, Lemma 5.12), and so do isometric immersions, which computes the length of a curve on a
hypersurface in the ambient space; in a vector space with a constant metric the velocity is the
ordinary derivative.

* `PseudoRiemannian.lorentzianLength I γ a b`: `∫_a^b √⟪γ'(t), γ'(t)⟫ dt`.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`.

**Implementation notes**

Mathlib's `Manifold.pathELength` integrates an extended norm of the velocity over `Icc a b`, with
values in `ℝ≥0∞`, and is invariant under monotone reparametrization
(`Manifold.pathELength_comp_of_monotoneOn`). A pseudo-inner product induces no norm, so
`lorentzianLength` is instead an oriented interval integral with values in `ℝ`.

## ii. Key results

* `lorentzianLength_self`, `lorentzianLength_symm`, `lorentzianLength_nonneg`: basic API.
* `lorentzianLength_eq_integral_sqrt_abs`: on a causal curve, O'Neill's arc length.
* `continuous_sqrt_inner_velocity`, `lorentzianLength_add`, `hasDerivAt_lorentzianLength`,
  `lorentzianLength_eq_sub_of_hasDerivAt`: additivity and the fundamental theorem of calculus for
  `C¹` curves.
* `lorentzianLength_comp_of_nonneg`, `lorentzianLength_comp_of_nonpos`: invariance under
  monotone reparametrization (O'Neill, Lemma 5.12(1)).
* `IsIsometricImmersion.lorentzianLength_comp`: isometric immersions preserve the length.
* `lorentzianLength_vectorSpace`: in a vector space with a constant metric,
  `L(c; a, b) = ∫_a^b √⟪c'(t), c'(t)⟫ dt` with the ordinary derivative.
* `lorentzianLength_vectorSpace_congr`: there the length only depends on the curve on `[a, b]`.

## iii. Table of contents

- A. Lorentzian length
- B. Isometric immersions and vector spaces

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 5 (arc length, Definition 5.11 and Lemma 5.12) and chapter 14.
-/

/-!
## A. Lorentzian length
-/

open Set MeasureTheory intervalIntegral NormedSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

@[expose] public section

/-- The _Lorentzian length_ (proper time) `∫_a^b √⟪γ'(t), γ'(t)⟫ dt` of a curve `γ`, with
`γ'(t) = (velocity I γ t).2 = dγ_t 1`. On a causal curve it is O'Neill's arc length; spacelike
stretches contribute the junk value `√(negative) = 0`. -/
noncomputable def lorentzianLength (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, √(pseudoInner ℝ (velocity I γ t).2 (velocity I γ t).2)

end

variable {I} {γ : ℝ → M} {a b c : ℝ}

public section

@[simp]
lemma lorentzianLength_self (γ : ℝ → M) (a : ℝ) : lorentzianLength I γ a a = 0 :=
  integral_same

/-- Reversing the interval reverses the sign of the length, as for every interval integral. -/
lemma lorentzianLength_symm (γ : ℝ → M) (a b : ℝ) :
    lorentzianLength I γ b a = -lorentzianLength I γ a b :=
  integral_symm a b

lemma lorentzianLength_nonneg (γ : ℝ → M) (hab : a ≤ b) : 0 ≤ lorentzianLength I γ a b :=
  integral_nonneg hab fun _ _ ↦ Real.sqrt_nonneg _

/-- The Lorentzian length of a causal curve is O'Neill's arc length `∫ |γ'|`, with
`|v| = |⟪v, v⟫|^{1/2}` (O'Neill, Definition 5.11). -/
lemma lorentzianLength_eq_integral_sqrt_abs
    (hγ : ∀ t ∈ uIcc a b, 0 ≤ pseudoInner ℝ (velocity I γ t).2 (velocity I γ t).2) :
    lorentzianLength I γ a b =
      ∫ t in a..b, √|pseudoInner ℝ (velocity I γ t).2 (velocity I γ t).2| :=
  integral_congr fun t ht ↦ by simp only [abs_of_nonneg (hγ t ht)]

/-- The speed scales by the absolute value: `√⟪s v, s v⟫ = |s| √⟪v, v⟫`, in every
signature. -/
lemma sqrt_inner_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [PseudoInnerProductSpace ℝ V] (s : ℝ) (v : V) :
    √(pseudoInner ℝ (s • v) (s • v)) = |s| * √(pseudoInner ℝ v v) := by
  rw [real_pseudoInner_smul_left, pseudoInner_smul_right,
    ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self_eq_abs]

/-- The speed of a reparametrized curve: `|(γ ∘ φ)'| = |φ'| |γ' ∘ φ|`, by the chain rule
`velocity_comp`. -/
lemma sqrt_inner_velocity_comp {φ : ℝ → ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ (φ t)) (hφ : DifferentiableAt ℝ φ t) :
    √(pseudoInner ℝ (velocity I (γ ∘ φ) t).2 (velocity I (γ ∘ φ) t).2) =
      |deriv φ t| * √(pseudoInner ℝ (velocity I γ (φ t)).2 (velocity I γ (φ t)).2) := by
  rw [velocity_comp hγ hφ]
  exact sqrt_inner_smul (V := TangentSpace I (γ (φ t))) _ _

section Continuous

variable [IsManifold I 1 M] [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]

/-- For a `C¹` curve and a continuous metric, the integrand of the Lorentzian length is
continuous: the velocity is a continuous section along the curve. -/
lemma continuous_sqrt_inner_velocity (hγ : ContMDiff 𝓘(ℝ) I 1 γ) :
    Continuous fun t ↦ √(pseudoInner ℝ (velocity I γ t).2 (velocity I γ t).2) := by
  have hv := hγ.velocity (m := 0) (by norm_num)
  have h := (ContMDiff.pseudoInner_bundle (b := γ) (v := fun t ↦ (velocity I γ t).2)
    (w := fun t ↦ (velocity I γ t).2) hv hv).continuous
  exact h.sqrt

/-- The Lorentzian length is additive along a `C¹` curve. -/
lemma lorentzianLength_add (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (a b c : ℝ) :
    lorentzianLength I γ a b + lorentzianLength I γ b c = lorentzianLength I γ a c :=
  integral_add_adjacent_intervals ((continuous_sqrt_inner_velocity hγ).intervalIntegrable _ _)
    ((continuous_sqrt_inner_velocity hγ).intervalIntegrable _ _)

/-- Proper time is a primitive of the speed: along a `C¹` curve,
`d/ds L(γ; a, s) = √⟪γ'(s), γ'(s)⟫`. -/
lemma hasDerivAt_lorentzianLength (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (a b : ℝ) :
    HasDerivAt (lorentzianLength I γ a)
      (√(pseudoInner ℝ (velocity I γ b).2 (velocity I γ b).2)) b :=
  ((continuous_sqrt_inner_velocity hγ).integral_hasStrictDerivAt a b).hasDerivAt

/-- A primitive of the speed computes the Lorentzian length of a `C¹` curve: if
`τ' = √⟪γ', γ'⟫` on `[a, b]` then `L(γ; a, b) = τ b - τ a`. -/
lemma lorentzianLength_eq_sub_of_hasDerivAt (hγ : ContMDiff 𝓘(ℝ) I 1 γ) {τ : ℝ → ℝ}
    (hτ : ∀ t ∈ uIcc a b,
      HasDerivAt τ (√(pseudoInner ℝ (velocity I γ t).2 (velocity I γ t).2)) t) :
    lorentzianLength I γ a b = τ b - τ a :=
  integral_eq_sub_of_hasDerivAt hτ ((continuous_sqrt_inner_velocity hγ).intervalIntegrable _ _)

/-- Lorentzian length is invariant under increasing reparametrization (O'Neill,
Lemma 5.12(1)): if `φ' ≥ 0` is continuous on `[a, b]`, then `L(γ ∘ φ; a, b) = L(γ; φ a, φ b)`.
-/
lemma lorentzianLength_comp_of_nonneg (hγ : ContMDiff 𝓘(ℝ) I 1 γ) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ uIcc a b, HasDerivAt φ (φ' t) t) (hφ' : ContinuousOn φ' (uIcc a b))
    (hpos : ∀ t ∈ uIcc a b, 0 ≤ φ' t) :
    lorentzianLength I (γ ∘ φ) a b = lorentzianLength I γ (φ a) (φ b) := by
  rw [lorentzianLength, lorentzianLength,
    ← integral_comp_mul_deriv hφ hφ' (continuous_sqrt_inner_velocity hγ)]
  refine integral_congr fun t ht ↦ ?_
  simp only [Function.comp_apply]
  rw [sqrt_inner_velocity_comp ((hγ _).mdifferentiableAt one_ne_zero)
    (hφ t ht).differentiableAt, (hφ t ht).deriv, abs_of_nonneg (hpos t ht), mul_comm]

/-- Lorentzian length is invariant under decreasing reparametrization (O'Neill,
Lemma 5.12(1)): if `φ' ≤ 0` is continuous on `[a, b]`, then `L(γ ∘ φ; a, b) = L(γ; φ b, φ a)`.
-/
lemma lorentzianLength_comp_of_nonpos (hγ : ContMDiff 𝓘(ℝ) I 1 γ) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ uIcc a b, HasDerivAt φ (φ' t) t) (hφ' : ContinuousOn φ' (uIcc a b))
    (hneg : ∀ t ∈ uIcc a b, φ' t ≤ 0) :
    lorentzianLength I (γ ∘ φ) a b = lorentzianLength I γ (φ b) (φ a) := by
  rw [lorentzianLength_symm γ (φ a) (φ b), lorentzianLength, lorentzianLength,
    ← integral_comp_mul_deriv hφ hφ' (continuous_sqrt_inner_velocity hγ),
    ← intervalIntegral.integral_neg]
  refine integral_congr fun t ht ↦ ?_
  simp only [Function.comp_apply]
  rw [sqrt_inner_velocity_comp ((hγ _).mdifferentiableAt one_ne_zero)
    (hφ t ht).differentiableAt, (hφ t ht).deriv, abs_of_nonpos (hneg t ht)]
  ring

end Continuous

end

/-!
## B. Isometric immersions and vector spaces
-/

section Immersion

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]

public section

/-- Isometric immersions preserve Lorentzian length: `L(ι ∘ γ; a, b) = L(γ; a, b)` for a
curve differentiable on `[a, b]`, since `(ι ∘ γ)' = dι γ'` and `dι` is isometric. The length of a
curve on a quadric is thus computed in the ambient space. -/
lemma IsIsometricImmersion.lorentzianLength_comp {ι : C^1⟮I, M; J, N⟯}
    (hι : IsIsometricImmersion I J ∞ ι)
    (hγ : ∀ t ∈ uIcc a b, MDifferentiableAt 𝓘(ℝ) I γ t) :
    lorentzianLength J (ι ∘ γ) a b = lorentzianLength I γ a b := by
  refine integral_congr fun t ht ↦ ?_
  have hd : (velocity J (ι ∘ γ) t).2 = mfderiv I J ι (γ t) (velocity I γ t).2 := by
    change mfderiv 𝓘(ℝ) J (ι ∘ γ) t _ = mfderiv I J ι (γ t) (mfderiv 𝓘(ℝ) I γ t _)
    rw [mfderiv_comp t ((hι.contMDiffAt (γ t) (n := 1) (by simp)).mdifferentiableAt
      one_ne_zero) (hγ t ht)]
    rfl
  rw [hd]
  exact congrArg (fun r : ℝ ↦ √r) (hι.inner_mfderiv (γ t) _ _)

end

end Immersion

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]

attribute [local instance] tangentPseudoInnerProductSpace

public section

/-- Lorentzian length in a vector space with a constant metric:
`L(c; a, b) = ∫_a^b √⟪c'(t), c'(t)⟫ dt` with the ordinary derivative `c' = deriv c`. -/
lemma lorentzianLength_vectorSpace (γ : ℝ → V) (a b : ℝ) :
    lorentzianLength 𝓘(ℝ, V) γ a b = ∫ t in a..b, √(pseudoInner ℝ (deriv γ t) (deriv γ t)) := by
  refine integral_congr fun t _ ↦ ?_
  have hv : (velocity 𝓘(ℝ, V) γ t).2 = deriv γ t := by
    rw [velocity_model_space]
    rfl
  exact (congrArg (fun v : V ↦ √(PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) v v)) hv).trans
    (congrArg (fun r : ℝ ↦ √r) (PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) _ _))

/-- The Lorentzian length only depends on the curve on `[a, b]`: in a vector space with a
constant metric, curves agreeing on `uIcc a b` have the same length. Their derivatives agree on
the interior, and the endpoints are a null set. -/
lemma lorentzianLength_vectorSpace_congr {γ δ : ℝ → V} {a b : ℝ} (h : EqOn γ δ (uIcc a b)) :
    lorentzianLength 𝓘(ℝ, V) γ a b = lorentzianLength 𝓘(ℝ, V) δ a b := by
  rw [lorentzianLength_vectorSpace, lorentzianLength_vectorSpace]
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Real.volume_singleton (a := max a b))]
    with t ht hmem
  have hIoo : t ∈ Ioo (min a b) (max a b) :=
    ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h ↦ ht (by simp [h])⟩
  have hev : γ =ᶠ[𝓝 t] δ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hIoo)
    fun s hs ↦ h (Ioo_subset_Icc_self hs)
  rw [hev.deriv_eq]

end

end VectorSpace

end PseudoRiemannian
