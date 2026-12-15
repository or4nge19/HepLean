/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.Einstein
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.OpenSubset
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-!
# Closed Robertson–Walker spacetimes

The closed Robertson–Walker spacetime `-dt² + a(t)² g_{S³}` on `J × S³`, for an open time set
`J ⊆ ℝ` and a positive `C^n` scale factor `a` on `J`, is the warped product of the time axis
`(J, -dt²)` (`base`) and the round unit sphere `S³` of a four-dimensional inner product space,
whose metric `PseudoRiemannian.sphere.metric` is a global instance (O'Neill, Definition 12.7,
`k = 1`).

## i. Overview

It is a `C^n` metric, time-oriented by the unit field `∂_t` (`unitTime`), of square `-1`,
timelike in O'Neill's signature `(-, +, +, +)` and for the spacetime metric `-g`. On
the time axis `da(∂_t)` and the Hessian `H^a(∂_t, ∂_t)` are the ordinary derivatives `a'` and
`a''`. In general relativity, Einstein's equation of this metric for a perfect fluid comoving with
`∂_t` is the pair of Friedmann equations `3 (a'² + 1) / a² - Λ = κ ρ` and
`-2 a'' / a - (a'² + 1) / a² + Λ = κ p`.

* `PseudoRiemannian.RobertsonWalker.timeForm`: the form `-dt²` on the line.
* `PseudoRiemannian.RobertsonWalker.base J`: the time axis `(J, -dt²)`.
* `PseudoRiemannian.RobertsonWalker.unitTime J`: the unit field `∂_t`, of square `-1`.
* `PseudoRiemannian.RobertsonWalker.metric J ha ha0`: the metric `-dt² + a(t)² g_{S³}`.

**Implementation notes**

The metric is built by `warpedMetric` and enters statements through `letI`. The Friedmann
equations are the case `d = 3`, `λ = 2` of
`IsWarpedProduct.einsteinTensor_add_smul_eq_smul_perfectFluid_iff_of_finrank_eq_three`.

## ii. Key results

* `PseudoRiemannian.RobertsonWalker.contMDiff_unitTime`: `∂_t` is smooth.
* `PseudoRiemannian.RobertsonWalker.mvfderiv_unitTime`,
  `PseudoRiemannian.RobertsonWalker.hessian_unitTime`: `da(∂_t) = a'` and `H^a(∂_t, ∂_t) = a''`.
* `PseudoRiemannian.RobertsonWalker.isWarpedProduct_metric`: the metric is the warped product
  `J ×_a S³`.
* `PseudoRiemannian.RobertsonWalker.satisfiesEinstein_perfectFluid_iff`: the Friedmann equations.

## iii. Table of contents

- A. The time axis
- B. The sphere and the warped product
- C. Friedmann's equations

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Definition 12.7 and Theorem 12.11.
-/

public section

open NormedSpace ContinuousLinearMap CovariantDerivative PseudoRiemannian TopologicalSpace Module
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian.RobertsonWalker

/-!
## A. The time axis
-/

/-- The metric `-dt²` on the line. -/
@[expose] noncomputable def timeForm (_ : ℝ) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  -ContinuousLinearMap.mul ℝ ℝ

lemma timeForm_apply (t u v : ℝ) : timeForm t u v = -(u * v) := by
  simp [timeForm]

variable (J : Opens ℝ)

/-- The time axis `(J, -dt²)`. -/
@[expose] noncomputable def base : PseudoRiemannianMetric 𝓘(ℝ, ℝ) ∞ J :=
  J.metricOfContDiffOn timeForm (fun _ u v ↦ by rw [timeForm_apply, timeForm_apply, mul_comm])
    (fun _ u hu ↦ by simpa [timeForm_apply] using hu 1) contDiffOn_const

/-- The unit field `∂_t`, of square `-1`. -/
@[expose] noncomputable def unitTime (b : J) : TangentSpace 𝓘(ℝ, ℝ) b :=
  (tangentSpaceCastModel 𝓘(ℝ, ℝ) b).symm 1

/-- `∂_t` is a smooth vector field of the time axis: it is the frame section
`FiberBundle.extend` of its value at any point. -/
lemma contMDiff_unitTime :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun b : J ↦ (⟨b, unitTime J b⟩ : TangentBundle 𝓘(ℝ, ℝ) J)) := by
  intro b
  have he : (fun y : J ↦ unitTime J y) = FiberBundle.extend ℝ (unitTime J b) := by
    funext y
    simp only [FiberBundle.extend]
    rw [Opens.trivializationAt_snd, Opens.trivializationAt_symm J b y]
    simp only [unitTime]
    rfl
  have := FiberBundle.contMDiffAt_extend (I := 𝓘(ℝ, ℝ)) (F := ℝ) (k := ∞) (unitTime J b)
  rw [← he] at this
  exact this

lemma inner_base (b : J) (u v : TangentSpace 𝓘(ℝ, ℝ) b) :
    letI := (base J).toPseudoInnerProductSpace
    pseudoInner ℝ u v =
      timeForm b (tangentSpaceCastModel 𝓘(ℝ, ℝ) b u) (tangentSpaceCastModel 𝓘(ℝ, ℝ) b v) :=
  Opens.inner_metricOfContDiffOn _ _ _ _ _ b u v

section

variable {J} [∀ b : J, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ) b)]
  (hg : ∀ (b : J) (u v : TangentSpace 𝓘(ℝ, ℝ) b), pseudoInner ℝ u v =
    timeForm b (tangentSpaceCastModel 𝓘(ℝ, ℝ) b u) (tangentSpaceCastModel 𝓘(ℝ, ℝ) b v))
include hg

/-- The pairing with `∂_t` reads the time component with a minus sign, for every metric `-dt²`
of the time axis (`hg`); `inner_base` is the instance `hg` of `base J`. -/
lemma inner_unitTime_left (b : J) (w : TangentSpace 𝓘(ℝ, ℝ) b) :
    pseudoInner ℝ (unitTime J b) w = -tangentSpaceCastModel 𝓘(ℝ, ℝ) b w := by
  rw [hg, unitTime, ContinuousLinearEquiv.apply_symm_apply, timeForm_apply, one_mul]

/-- `∂_t` has square `-1`. -/
lemma inner_unitTime_self (b : J) : pseudoInner ℝ (unitTime J b) (unitTime J b) = -1 := by
  rw [inner_unitTime_left hg, unitTime, ContinuousLinearEquiv.apply_symm_apply]

end

lemma christoffel_timeForm (t : ℝ) : christoffel timeForm t = 0 := by
  have h : fderiv ℝ timeForm t = 0 := fderiv_const_apply _
  simp [christoffel, h]

/-- `ȧ = da(∂_t)` is the ordinary derivative. -/
lemma mvfderiv_unitTime (a : ℝ → ℝ) (b : J) :
    mvfderiv 𝓘(ℝ, ℝ) (a ∘ Subtype.val) b (unitTime J b) = deriv a b := by
  rw [unitTime, Opens.mvfderiv_comp_val, ContinuousLinearEquiv.apply_symm_apply,
    fderiv_apply_one_eq_deriv]

/-- `ä = H^a(∂_t, ∂_t)` is the ordinary second derivative: the time axis is flat. -/
lemma hessian_unitTime [∀ b : J, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ) b)]
    (hg : ∀ (b : J) (u v : TangentSpace 𝓘(ℝ, ℝ) b), pseudoInner ℝ u v =
      timeForm b (tangentSpaceCastModel 𝓘(ℝ, ℝ) b u) (tangentSpaceCastModel 𝓘(ℝ, ℝ) b v))
    [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _)]
    {cov : CovariantDerivative 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) {a : ℝ → ℝ} (b : J) (hb : ContDiffAt ℝ 2 a b) :
    (cov.hessian (trivial 𝓘(ℝ, ℝ) J ℝ) (a ∘ Subtype.val) b (unitTime J b)
      (unitTime J b) : ℝ) = deriv (deriv a) b := by
  have hda : DifferentiableAt ℝ (fderiv ℝ a) b :=
    (hb.fderiv_right (m := 1) (by rw [one_add_one_eq_two])).differentiableAt one_ne_zero
  rw [unitTime, hcov.hessian_coord_opens hg hb 1 1, christoffel_timeForm,
    zero_apply, zero_apply, map_zero, sub_zero, fderiv_apply_one_eq_deriv]
  have h := deriv_clm_apply hda (differentiableAt_const (1 : ℝ))
  simp only [deriv_const, map_zero, add_zero] at h
  exact h.symm

/-!
## B. The sphere and the warped product
-/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 3 + 1)]

variable {J} {n : ℕ∞ω} [ENat.LEInfty n] {a : ℝ → ℝ} (ha : ∀ t ∈ J, ContDiffAt ℝ n a t)
  (ha0 : ∀ t ∈ J, 0 < a t)
include ha

omit [ENat.LEInfty n] in
lemma contMDiff_scale : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) n (a ∘ (Subtype.val : J → ℝ)) := fun b ↦
  contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr (ha b b.2))

include ha0

variable (J) in
/-- The _closed Robertson–Walker spacetime_ `-dt² + a(t)² g_{S³}` on `J × S³`, of class `C^n` for
a `C^n` scale factor. -/
@[expose] noncomputable def metric :
    PseudoRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 3)) n (J × Metric.sphere (0 : V) 1) :=
  letI := (base J).toPseudoInnerProductSpace
  letI : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) n ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _) :=
    ⟨(base J).pseudoInner, (base J).contMDiff.of_le ENat.LEInfty.out, fun _ _ _ ↦ rfl⟩
  warpedMetric 𝓘(ℝ, ℝ) (𝓡 3) (Metric.sphere (0 : V) 1) (a ∘ Subtype.val) (contMDiff_scale ha)
    fun b ↦ ha0 b b.2

/-- The Robertson–Walker spacetime is the warped product `J ×_a S³`. -/
lemma isWarpedProduct_metric :
    letI := (base J).toPseudoInnerProductSpace
    letI := (metric J ha ha0 (V := V)).toPseudoInnerProductSpace
    IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 3) (Metric.sphere (0 : V) 1) (a ∘ (Subtype.val : J → ℝ)) :=
  letI := (base J).toPseudoInnerProductSpace
  letI : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) n ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _) :=
    ⟨(base J).pseudoInner, (base J).contMDiff.of_le ENat.LEInfty.out, fun _ _ _ ↦ rfl⟩
  isWarpedProduct_warpedMetric 𝓘(ℝ, ℝ) (𝓡 3) (Metric.sphere (0 : V) 1) (a ∘ Subtype.val)
    (contMDiff_scale ha) fun b ↦ ha0 b b.2

/-!
## C. Friedmann's equations
-/

/-- **Friedmann's equations** for `k = 1`: on the closed Robertson–Walker spacetime, for a `C^n`
scale factor with `n ≥ 2`, Einstein's equation `G + Λ g = κ T` of the metric
(`PseudoRiemannian.SatisfiesEinstein`) for a perfect fluid comoving with `∂_t` holds iff
`3 (a'² + 1) / a² - Λ = κ ρ` and
`-2 a'' / a - (a'² + 1) / a² + Λ = κ p` everywhere. -/
lemma satisfiesEinstein_perfectFluid_iff (hn : 2 ≤ n) (Λ κ : ℝ)
    (ρ p : J × Metric.sphere (0 : V) 1 → ℝ) :
    letI := (base J).toPseudoInnerProductSpace
    letI := (metric J ha ha0 (V := V)).toPseudoInnerProductSpace
    letI : IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) (1 + 1)
        (ℝ × EuclideanSpace ℝ (Fin 3))
        (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) : J × Metric.sphere (0 : V) 1 → Type _) :=
      ⟨(metric J ha ha0).pseudoInner,
        (metric J ha ha0).contMDiff.of_le (by rw [one_add_one_eq_two]; exact hn),
        fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) 1
        (ℝ × EuclideanSpace ℝ (Fin 3))
        (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) : J × Metric.sphere (0 : V) 1 → Type _) :=
      ⟨(metric J ha ha0).pseudoInner, (metric J ha ha0).contMDiff.of_le (one_le_two.trans hn),
        fun _ _ _ ↦ rfl⟩
    letI := contMDiffCovariantDerivative_pseudoLeviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3))
      (J × Metric.sphere (0 : V) 1) (n := 1)
    SatisfiesEinstein (𝓘(ℝ, ℝ).prod (𝓡 3)) (J × Metric.sphere (0 : V) 1)
        Λ κ (perfectFluid ρ p (liftB 𝓘(ℝ, ℝ) (𝓡 3) (F := Metric.sphere (0 : V) 1) (unitTime J))) ↔
      ∀ x : J × Metric.sphere (0 : V) 1,
        3 * (deriv a x.1 ^ 2 + 1) / a x.1 ^ 2 - Λ = κ * ρ x ∧
          -2 * deriv (deriv a) x.1 / a x.1 - (deriv a x.1 ^ 2 + 1) / a x.1 ^ 2 + Λ = κ * p x := by
  let _ := (base J).toPseudoInnerProductSpace
  let _ := (metric J ha ha0 (V := V)).toPseudoInnerProductSpace
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) (1 + 1) ℝ
      (TangentSpace 𝓘(ℝ, ℝ) : J → Type _) :=
    ⟨(base J).pseudoInner, (base J).contMDiff.of_le (by simp), fun _ _ _ ↦ rfl⟩
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _) :=
    .of_le (n := 1 + 1) (by norm_num)
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection 𝓘(ℝ, ℝ) J (n := 1)
  have : IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) (1 + 1)
      (ℝ × EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) : J × Metric.sphere (0 : V) 1 → Type _) :=
    ⟨(metric J ha ha0).pseudoInner,
      (metric J ha ha0).contMDiff.of_le (by rw [one_add_one_eq_two]; exact hn), fun _ _ _ ↦ rfl⟩
  have : IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) 1
      (ℝ × EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) : J × Metric.sphere (0 : V) 1 → Type _) :=
    ⟨(metric J ha ha0).pseudoInner, (metric J ha ha0).contMDiff.of_le (one_le_two.trans hn),
      fun _ _ _ ↦ rfl⟩
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3))
    (J × Metric.sphere (0 : V) 1) (n := 1)
  have hW : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 3) (Metric.sphere (0 : V) 1) (a ∘ Subtype.val) :=
    isWarpedProduct_metric ha ha0
  have hcovB := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, ℝ) (M := J)
  have hRicF (q : Metric.sphere (0 : V) 1) :
      (pseudoLeviCivitaConnection (𝓡 3) (Metric.sphere (0 : V) 1)).ricci q =
        (2 * 1 : ℝ) • PseudoInnerProductSpace.pseudoInnerSL := by
    rw [isQuadricImmersion_coe_sphere.ricci_eq isIsometricImmersion_coe_sphere
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) q,
      finrank_euclideanSpace_fin]
    norm_num
  refine forall_congr' fun x ↦
    (hW.einsteinTensor_add_smul_eq_smul_perfectFluid_iff_of_finrank_eq_three
      (cov := pseudoLeviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (J × Metric.sphere (0 : V) 1))
      (covF := pseudoLeviCivitaConnection (𝓡 3) (Metric.sphere (0 : V) 1))
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) hcovB
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) (finrank_self ℝ)
        finrank_euclideanSpace_fin
      (hRicF x.2) (inner_unitTime_self (inner_base J) x.1) ((contMDiff_scale ha).of_le hn x.1) Λ κ
      ρ p).trans ?_
  rw [mvfderiv_unitTime, hessian_unitTime J (inner_base J) hcovB x.1 ((ha x.1 x.1.2).of_le hn)]
  rfl

end PseudoRiemannian.RobertsonWalker
