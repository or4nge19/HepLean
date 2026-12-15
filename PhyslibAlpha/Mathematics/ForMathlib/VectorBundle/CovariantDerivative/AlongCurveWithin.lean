/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackWithin

/-!
# Covariant differentiation along a curve within a parameter set

The covariant derivative of a section `σ` of `V` along a curve `γ : 𝕜 → M`, within a parameter
set `s`, is the pullback connection within `s` evaluated on the unit tangent vector of the
parameter line.

## i. Overview

On a connection of the tangent bundle, the acceleration within `s` of `γ` is the
covariant derivative within `s` of its velocity within `s`. The set `s` may be a closed or
half-open interval, so the derivatives at its ends are one-sided.

It is additive, satisfies the Leibniz rule with the derivative within `s` of the coefficient, and
differentiates a section of `V` restricted to `γ` in the direction of the velocity within `s`
(O'Neill, Proposition 3.18 (1)–(3)), at every point where `s` is a set of unique
differentiability. On a neighbourhood of `t` it is covariant differentiation within `univ`, which
is `CovariantDerivative.covDerivAlong` by definition, and the same holds for the acceleration.

* `CovariantDerivative.covDerivWithin`: covariant differentiation along `γ` within `s`.
* `CovariantDerivative.accelerationWithin`: the acceleration of `γ` within `s`.

**Implementation notes**

These operators beat O'Neill's induced covariant derivative and acceleration (smooth curves on
open intervals of a semi-Riemannian manifold) by acting within any parameter set of unique
differentiability, over any nontrivially normed field, on any vector bundle with any
connection.

## ii. Key results

* `CovariantDerivative.covDerivWithin_congr_of_eventuallyEq`,
  `CovariantDerivative.covDerivWithin_congr`: locality.
* `CovariantDerivative.covDerivWithin_add`, `CovariantDerivative.covDerivWithin_smul`,
  `CovariantDerivative.covDerivWithin_comp`: O'Neill's Proposition 3.18 (1)–(3) within `s`.
* `CovariantDerivative.covDerivWithin_comp_right`,
  `CovariantDerivative.accelerationWithin_comp_right`: reparametrization within parameter sets
  (O'Neill, Exercise 3.3 (a) and (b)).
* `CovariantDerivative.covDerivWithin_of_mem_nhds`,
  `CovariantDerivative.accelerationWithin_of_mem_nhds`: within a neighbourhood of `t`, the
  operators within `univ`, with no hypothesis on the curve.
* `CovariantDerivative.covDerivWithin_zero_of_not_accPt`: at a parameter isolated in `s` the
  covariant derivative within `s` is zero.

## iii. Table of contents

- A. Covariant differentiation along a curve within a parameter set

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 3.18.
-/

/-!
## A. Covariant differentiation along a curve within a parameter set
-/

public section

open Bundle Set Filter NormedSpace
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- The covariant derivative of a section `σ` along a curve `γ` within the parameter set `s`. -/
@[expose] noncomputable def covDerivWithin (cov : CovariantDerivative I F V) (γ : 𝕜 → M)
    (s : Set 𝕜) (σ : Π t : 𝕜, V (γ t)) (t : 𝕜) : V (γ t) :=
  cov.pullbackWithin 𝓘(𝕜) γ s σ t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)

variable (cov : CovariantDerivative I F V) {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
  {σ τ : Π t : 𝕜, V (γ t)}

lemma covDerivWithin_congr_of_eventuallyEq (hL : ∀ᶠ u in 𝓝[s] t, σ u = τ u) (ht : σ t = τ t) :
    cov.covDerivWithin γ s σ t = cov.covDerivWithin γ s τ t := by
  unfold covDerivWithin
  rw [cov.pullbackWithin_congr_of_eventuallyEq hL ht]

lemma covDerivWithin_congr_of_eventuallyEq_of_mem (hL : ∀ᶠ u in 𝓝[s] t, σ u = τ u)
    (ht : t ∈ s) : cov.covDerivWithin γ s σ t = cov.covDerivWithin γ s τ t :=
  cov.covDerivWithin_congr_of_eventuallyEq hL (mem_of_mem_nhdsWithin ht hL :)

/-- Covariant differentiation within `s` depends only on the section on `s` and its value at the
point. -/
lemma covDerivWithin_congr (hL : ∀ u ∈ s, σ u = τ u) (ht : σ t = τ t) :
    cov.covDerivWithin γ s σ t = cov.covDerivWithin γ s τ t :=
  cov.covDerivWithin_congr_of_eventuallyEq (eventually_mem_nhdsWithin.mono hL) ht

lemma covDerivWithin_congr_of_mem (hL : ∀ u ∈ s, σ u = τ u) (ht : t ∈ s) :
    cov.covDerivWithin γ s σ t = cov.covDerivWithin γ s τ t :=
  cov.covDerivWithin_congr hL (hL t ht)

@[simp] lemma covDerivWithin_zero : cov.covDerivWithin γ s 0 t = 0 := by
  simp [covDerivWithin]

/-- At a parameter isolated in `s`, the derivative within `s` of a vector-valued map is zero. -/
lemma _root_.mvfderivWithin_zero_of_not_accPt {g : 𝕜 → F} (h : ¬AccPt t (𝓟 s)) :
    mvfderivWithin 𝓘(𝕜) g s t = 0 := by
  simp only [mvfderivWithin, mfderivWithin_zero_of_not_accPt h, ContinuousLinearMap.comp_zero]

/-- At a parameter isolated in `s`, the covariant derivative within `s` is zero. -/
lemma covDerivWithin_zero_of_not_accPt (h : ¬AccPt t (𝓟 s)) : cov.covDerivWithin γ s σ t = 0 := by
  simp only [covDerivWithin, pullbackWithin, mvfderivWithin_zero_of_not_accPt h,
    mfderivWithin_zero_of_not_accPt h, ContinuousLinearMap.comp_zero, add_zero,
    zero_apply]

/-- Covariant differentiation within `s` is additive on sections differentiable within `s`. -/
lemma covDerivWithin_add (hs : UniqueDiffWithinAt 𝕜 s t)
    (hσ : MDifferentiableWithinAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
      (fun u ↦ (⟨γ u, σ u⟩ : TotalSpace F V)) s t)
    (hτ : MDifferentiableWithinAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
      (fun u ↦ (⟨γ u, τ u⟩ : TotalSpace F V)) s t) :
    cov.covDerivWithin γ s (σ + τ) t = cov.covDerivWithin γ s σ t + cov.covDerivWithin γ s τ t := by
  unfold covDerivWithin
  rw [cov.pullbackWithin_add (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs) hσ hτ]
  rfl

/-- **The Leibniz rule within `s`**: a scalar coefficient contributes its derivative within `s`. -/
lemma covDerivWithin_smul {a : 𝕜 → 𝕜} (hs : UniqueDiffWithinAt 𝕜 s t)
    (hσ : MDifferentiableWithinAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
      (fun u ↦ (⟨γ u, σ u⟩ : TotalSpace F V)) s t)
    (ha : DifferentiableWithinAt 𝕜 a s t) :
    cov.covDerivWithin γ s (fun u ↦ a u • σ u) t =
      a t • cov.covDerivWithin γ s σ t + derivWithin a s t • σ t := by
  unfold covDerivWithin
  rw [cov.pullbackWithin_smul (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs) hσ
    (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr ha), add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, mvfderivWithin_eq_fderivWithin]
  rfl

/-- Constant scalars commute with covariant differentiation within `s`. -/
lemma covDerivWithin_const_smul (c : 𝕜) (hs : UniqueDiffWithinAt 𝕜 s t)
    (hσ : MDifferentiableWithinAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
      (fun u ↦ (⟨γ u, σ u⟩ : TotalSpace F V)) s t) :
    cov.covDerivWithin γ s (fun u ↦ c • σ u) t = c • cov.covDerivWithin γ s σ t := by
  unfold covDerivWithin
  rw [cov.pullbackWithin_const_smul c (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs) hσ]
  rfl

/-- Shrinking `s` to a set of unique differentiability at `t` does not change the covariant
derivative of a section differentiable within the larger set. -/
lemma covDerivWithin_subset {s' : Set 𝕜} (hss' : s ⊆ s') (hs : UniqueDiffWithinAt 𝕜 s t)
    (hσ : MDifferentiableWithinAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
      (fun u ↦ (⟨γ u, σ u⟩ : TotalSpace F V)) s' t) :
    cov.covDerivWithin γ s σ t = cov.covDerivWithin γ s' σ t := by
  unfold covDerivWithin
  rw [cov.pullbackWithin_subset hss' (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs) hσ]

/-- Covariant differentiation within `s` is the pullback connection within `s` on the unit
tangent vector of the parameter line. -/
lemma covDerivWithin_def :
    cov.covDerivWithin γ s σ t = cov.pullbackWithin 𝓘(𝕜) γ s σ t
      ((fromTangentSpace (𝕜 := 𝕜) t).symm 1) :=
  rfl

/-- Covariant differentiation within `s` commutes with negation. -/
lemma covDerivWithin_neg (hs : UniqueDiffWithinAt 𝕜 s t) :
    cov.covDerivWithin γ s (-σ) t = -cov.covDerivWithin γ s σ t := by
  unfold covDerivWithin
  rw [cov.pullbackWithin_neg σ (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs)]
  rfl

/-- Covariant differentiation within `s` is subtractive on sections differentiable within `s`. -/
lemma covDerivWithin_sub (hs : UniqueDiffWithinAt 𝕜 s t)
    (hσ : MDifferentiableWithinAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
      (fun u ↦ (⟨γ u, σ u⟩ : TotalSpace F V)) s t)
    (hτ : MDifferentiableWithinAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
      (fun u ↦ (⟨γ u, τ u⟩ : TotalSpace F V)) s t) :
    cov.covDerivWithin γ s (σ - τ) t = cov.covDerivWithin γ s σ t - cov.covDerivWithin γ s τ t := by
  unfold covDerivWithin
  rw [cov.pullbackWithin_sub (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs) hσ hτ]
  rfl

/-- Adding the point to `s` does not change covariant differentiation within `s` at the point. -/
lemma covDerivWithin_insert :
    cov.covDerivWithin γ (insert t s) σ t = cov.covDerivWithin γ s σ t := by
  unfold covDerivWithin
  rw [cov.pullbackWithin_insert σ]

/-- Within a neighbourhood of `t`, covariant differentiation within the set is covariant
differentiation within `univ`. -/
lemma covDerivWithin_of_mem_nhds (hs : s ∈ 𝓝 t) :
    cov.covDerivWithin γ s σ t = cov.covDerivWithin γ univ σ t := by
  unfold covDerivWithin
  rw [cov.pullbackWithin_of_mem_nhds σ hs]

/-- Intersecting the parameter set with a neighbourhood of `t` does not change covariant
differentiation within it. -/
lemma covDerivWithin_inter {u : Set 𝕜} (hu : u ∈ 𝓝 t) :
    cov.covDerivWithin γ (s ∩ u) σ t = cov.covDerivWithin γ s σ t := by
  unfold covDerivWithin
  rw [cov.pullbackWithin_inter σ hu]

/-- Parameter sets that agree near `t` give the same covariant derivative at `t`. -/
lemma covDerivWithin_congr_set {s' : Set 𝕜} (h : s =ᶠ[𝓝 t] s') :
    cov.covDerivWithin γ s σ t = cov.covDerivWithin γ s' σ t := by
  unfold covDerivWithin
  rw [cov.pullbackWithin_congr_set σ h]

/-- **Reparametrization**: for `φ` mapping `s'` into `s`, covariant differentiation within `s'`
along `γ ∘ φ` of `σ ∘ φ` is the derivative within `s'` of `φ` times covariant differentiation
within `s` along `γ` (O'Neill, Exercise 3.3 (a), within parameter sets). -/
lemma covDerivWithin_comp_right {φ : 𝕜 → 𝕜} {s' : Set 𝕜} (hs' : UniqueDiffWithinAt 𝕜 s' t)
    (hφ : DifferentiableWithinAt 𝕜 φ s' t) (hφs : MapsTo φ s' s)
    (hσ : MDifferentiableWithinAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
      (fun u ↦ (⟨γ u, σ u⟩ : TotalSpace F V)) s (φ t)) :
    cov.covDerivWithin (γ ∘ φ) s' (fun u ↦ σ (φ u)) t =
      derivWithin φ s' t • cov.covDerivWithin γ s σ (φ t) := by
  have hφ' : mfderivWithin 𝓘(𝕜) 𝓘(𝕜) φ s' t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1) =
      derivWithin φ s' t • (fromTangentSpace (𝕜 := 𝕜) (φ t)).symm 1 := by
    rw [mfderivWithin_eq_fderivWithin]
    exact (mul_one (derivWithin φ s' t)).symm
  unfold covDerivWithin
  rw [cov.pullbackWithin_comp_right (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs')
    (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hφ) hφs hσ,
    ContinuousLinearMap.comp_apply, hφ']
  exact map_smul _ _ _

section FiniteRank

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I]

/-- A section of `V` restricted to `γ` is differentiated within `s` in the direction of the
velocity within `s` (O'Neill, Proposition 3.18 (3)). -/
lemma covDerivWithin_comp {τ : Π x : M, V x} (hs : UniqueDiffWithinAt 𝕜 s t)
    (hγ : MDifferentiableWithinAt 𝓘(𝕜) I γ s t) (hτ : MDiffAt (T% τ) (γ t)) :
    cov.covDerivWithin γ s (fun u ↦ τ (γ u)) t = cov τ (γ t) (velocityWithin I γ s t).2 := by
  unfold covDerivWithin
  rw [cov.pullbackWithin_comp (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs) hγ hτ]
  rfl

end FiniteRank

section Acceleration

variable [IsManifold I 1 M]

/-- The *acceleration within `s`* of a curve: the covariant derivative within `s` of its velocity
within `s`. -/
@[expose] noncomputable def accelerationWithin
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (γ : 𝕜 → M) (s : Set 𝕜)
    (t : 𝕜) : TangentSpace I (γ t) :=
  cov.covDerivWithin γ s (fun u ↦ (velocityWithin I γ s u).2) t

lemma accelerationWithin_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    cov.accelerationWithin γ s t = cov.covDerivWithin γ s (fun u ↦ (velocityWithin I γ s u).2) t :=
  rfl

/-- Within a neighbourhood of `t`, the acceleration within the set is the acceleration within
`univ`; the curve needs no regularity. -/
lemma accelerationWithin_of_mem_nhds (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : 𝕜 → M) (hs : s ∈ 𝓝 t) :
    cov.accelerationWithin γ s t = cov.accelerationWithin γ univ t := by
  have hev : ∀ᶠ u in 𝓝[univ] t,
      mfderivWithin 𝓘(𝕜) I γ s u ((fromTangentSpace (𝕜 := 𝕜) u).symm 1) =
        mfderivWithin 𝓘(𝕜) I γ univ u ((fromTangentSpace (𝕜 := 𝕜) u).symm 1) :=
    nhdsWithin_le_nhds ((eventually_mem_nhds_iff.2 hs).mono fun u hu ↦ by
      rw [mfderivWithin_of_mem_nhds hu, mfderivWithin_univ])
  have ht : mfderivWithin 𝓘(𝕜) I γ s t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1) =
      mfderivWithin 𝓘(𝕜) I γ univ t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1) := by
    rw [mfderivWithin_of_mem_nhds hs, mfderivWithin_univ]
  unfold accelerationWithin
  exact (cov.covDerivWithin_of_mem_nhds (γ := γ) (σ := fun u ↦ (velocityWithin I γ s u).2)
    hs).trans (cov.covDerivWithin_congr_of_eventuallyEq (γ := γ)
      (σ := fun u ↦ (velocityWithin I γ s u).2) (τ := fun u ↦ (velocityWithin I γ univ u).2) hev ht)

/-- At a parameter isolated in `s`, the acceleration within `s` is zero. -/
lemma accelerationWithin_zero_of_not_accPt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (h : ¬AccPt t (𝓟 s)) :
    cov.accelerationWithin γ s t = 0 :=
  cov.covDerivWithin_zero_of_not_accPt h

/-- **Reparametrization of the acceleration** within parameter sets (O'Neill, Exercise 3.3 (b)):
for `φ` mapping `s'` into `s`, `(γ ∘ φ)'' = (φ')² γ''(φ) + φ'' γ'(φ)`, every derivative taken
within its parameter set; `γ'(φ)` is the velocity `mfderivWithin γ s (φ t) 1` within `s`. The
velocity of `γ` within `s` is differentiable within `s` at `φ t`
(`ContMDiffWithinAt.velocityWithin` for a `C²` curve). -/
lemma accelerationWithin_comp_right
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {γ : 𝕜 → M} {φ : 𝕜 → 𝕜}
    {s' : Set 𝕜} (hs' : UniqueDiffOn 𝕜 s') (ht : t ∈ s') (hφs : MapsTo φ s' s)
    (hφ : DifferentiableOn 𝕜 φ s') (hφ' : DifferentiableWithinAt 𝕜 (derivWithin φ s') s' t)
    (hγ : MDifferentiableOn 𝓘(𝕜) I γ s)
    (hv : MDifferentiableWithinAt 𝓘(𝕜) I.tangent (velocityWithin I γ s) s (φ t)) :
    cov.accelerationWithin (γ ∘ φ) s' t =
      derivWithin φ s' t ^ 2 • cov.accelerationWithin γ s (φ t) +
        derivWithin (derivWithin φ s') s' t • mfderivWithin 𝓘(𝕜) I γ s (φ t) (1 : 𝕜) := by
  have hvel (u : 𝕜) (hu : u ∈ s') : (velocityWithin I (γ ∘ φ) s' u).2 =
      derivWithin φ s' u • (velocityWithin I γ s (φ u)).2 :=
    velocityWithin_comp (hγ (φ u) (hφs hu)) (hφ u hu) hφs (hs' u hu)
  have hσ : MDifferentiableWithinAt 𝓘(𝕜) (I.prod 𝓘(𝕜, E))
      (fun u ↦ (⟨(γ ∘ φ) u, (velocityWithin I γ s (φ u)).2⟩ : TangentBundle I M)) s' t :=
    hv.comp t (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr (hφ t ht))
      hφs.subset_preimage
  rw [accelerationWithin_def cov (γ ∘ φ) s' t, cov.covDerivWithin_congr_of_mem (γ := γ ∘ φ) hvel ht]
  refine (cov.covDerivWithin_smul (γ := γ ∘ φ) (σ := fun u ↦ (velocityWithin I γ s (φ u)).2)
    (hs' t ht) hσ hφ').trans ?_
  rw [cov.covDerivWithin_comp_right (γ := γ) (σ := fun u ↦ (velocityWithin I γ s u).2) (hs' t ht)
      (hφ t ht) hφs hv, ← accelerationWithin_def, smul_smul, sq]
  rfl

end Acceleration

end CovariantDerivative
