/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Cosmology.FLRW.Spacetime
public import PhyslibAlpha.Cosmology.FLRW.InitialData
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hypersurface.Constraints
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.LeviCivita

/-!
# The initial slice of the FLRW spacetime

The slice `t = t₀` of the closed Λ–dust FLRW spacetime `-dt² + s(t)² h_{S³}`
(`FLRW/Spacetime.lean`) is a spacelike hypersurface `ι : x ↦ (t₀, x)` (`initialSlice`) with:
* future unit normal `∂_t`, `⟪∂_t, ∂_t⟫ = -1` (`IsFriedmannScale.isUnitNormal_sliceNormal`);
* induced metric the round metric `γ̄ = a² h_{S³}`, since `s(t₀) = a`
  (`IsFriedmannScale.isIsometricImmersion_initialSlice`);
* second fundamental form `-H₀ γ̄`, with O'Neill's sign, since `D̄_u ∂_t = (ṡ / s) u` on vertical
  vectors (O'Neill, Proposition 7.35) and `ṡ(t₀) = a H₀`
  (`IsFriedmannScale.secondFundamentalForm_initialSlice`);
* normal energy density `ρ₀` and no momentum density of its comoving dust
  (`IsFriedmannScale.perfectFluid_sliceNormal`).

## i. Overview

So the closed-FLRW initial data (`closedFLRW_initialData_iff`) are exactly the data the FLRW
spacetime induces on its initial slice, and the Gauss–Codazzi equations
(`PseudoRiemannian.IsUnitNormal.satisfiesConstraints`) turn Einstein's equation of the spacetime
into their constraint equations (`IsFriedmannScale.satisfiesConstraints_initialSlice`): the
FLRW data of the deformation (`FLRW/DeformedData.lean`) and of the causal statement
(`FLRW/Spacetime.lean`) are those of the FLRW spacetime.

* `PseudoRiemannian.FLRW.initialSlice h`: the slice `x ↦ (t₀, x)`.
* `PseudoRiemannian.FLRW.sliceNormal h`: the future unit normal `∂_t` along it.

## ii. Key results

* `PseudoRiemannian.FLRW.IsFriedmannScale.isUnitNormal_sliceNormal`,
  `isIsometricImmersion_initialSlice`, `secondFundamentalForm_initialSlice`,
  `perfectFluid_sliceNormal`: the induced data.
* `PseudoRiemannian.FLRW.IsFriedmannScale.satisfiesConstraints_initialSlice`: the closed-FLRW
  constraint data are induced by the spacetime.

## iii. Table of contents

- A. The initial slice of the FLRW spacetime

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 7.35.
-/

/-!
## A. The initial slice of the FLRW spacetime
-/

public section

open Set Filter Function Real TopologicalSpace PseudoRiemannian Bundle
open scoped Manifold ContDiff Topology EuclideanSpace

namespace PseudoRiemannian.FLRW

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {Λ G ρ₀ a t₀ t₁ : ℝ} {s : ℝ → ℝ}

@[expose] public section

/-- The _initial slice_ `x ↦ (t₀, x)` of the FLRW spacetime. -/
noncomputable def initialSlice (h : IsFriedmannScale Λ G ρ₀ a t₀ t₁ s) :
    C^1⟮𝓡 3, S³; 𝓘(ℝ, ℝ).prod (𝓡 3), timeAxis t₁ × S³⟯ :=
  ⟨fun x ↦ ((⟨t₀, h.lt⟩ : timeAxis t₁), x), contMDiff_const.prodMk contMDiff_id⟩

/-- The future unit normal `∂_t` along the initial slice. -/
noncomputable def sliceNormal (h : IsFriedmannScale Λ G ρ₀ a t₀ t₁ s) :
    Π x : S³, (((initialSlice h : S³ → timeAxis t₁ × S³)) *ᵖ
      (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)))) x :=
  fun x ↦ liftB 𝓘(ℝ, ℝ) (𝓡 3) (RobertsonWalker.unitTime (timeAxis t₁)) (initialSlice h x)

end

namespace IsFriedmannScale

variable (h : IsFriedmannScale Λ G ρ₀ a t₀ t₁ s)
include h

/-- The initial slice is smooth. -/
lemma contMDiff_initialSlice : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (initialSlice h) :=
  contMDiff_const.prodMk contMDiff_id

/-- Vectors tangent to the slice are vertical: `dι u = (0, u)`. -/
lemma mfderiv_initialSlice (x : S³) (u : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (initialSlice h) x u =
      inrT 𝓘(ℝ, ℝ) (𝓡 3) (initialSlice h x) u := by
  have := mfderiv_prodMk_right_eq_inrT (IB := 𝓘(ℝ, ℝ)) (IF := 𝓡 3) (initialSlice h x)
  exact congrArg (fun L ↦ L u) this

end IsFriedmannScale

/-- The round metric `γ̄ = a² h_{S³}` on vectors. -/
lemma roundMetric_apply {a : ℝ} (ha : a ≠ 0) (x : S³) (u v : TangentSpace (𝓡 3) x) :
    (roundMetric ha).pseudoInner x u v = a ^ 2 * inner ℝ (mvfderiv (𝓡 3) ((↑) : S³ → ℝ⁴) x u)
      (mvfderiv (𝓡 3) ((↑) : S³ → ℝ⁴) x v) := by
  have h1 := (isQuadricImmersion_smul_coe_sphere (V := ℝ⁴) (n := 3) ha).inner_metric x u v
  change (roundMetric ha).pseudoInner x u v = _ at h1
  have hd (w : TangentSpace (𝓡 3) x) : mvfderiv (𝓡 3) (fun p : S³ ↦ a • (p : ℝ⁴)) x w =
      a • mvfderiv (𝓡 3) ((↑) : S³ → ℝ⁴) x w := by
    have hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ⁴) ((↑) : S³ → ℝ⁴) x :=
      (contMDiff_coe_sphere (n := 3) (m := ∞) x).mdifferentiableAt (by simp)
    have hL : MDiffAt (a • ContinuousLinearMap.id ℝ ℝ⁴) ((x : ℝ⁴)) :=
      (a • ContinuousLinearMap.id ℝ ℝ⁴).contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)
    have := mvfderiv_comp_apply (g := a • ContinuousLinearMap.id ℝ ℝ⁴)
      (f := ((↑) : S³ → ℝ⁴)) x hL hc w
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at this
    exact this
  rw [h1, hd u, hd v]
  simp only [pseudoInner_eq_inner, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The unit round metric `h_{S³}` on vectors. -/
lemma inner_sphere (x : S³) (u v : TangentSpace (𝓡 3) x) :
    pseudoInner ℝ u v = inner ℝ (mvfderiv (𝓡 3) ((↑) : S³ → ℝ⁴) x u)
      (mvfderiv (𝓡 3) ((↑) : S³ → ℝ⁴) x v) :=
  (isQuadricImmersion_coe_sphere (V := ℝ⁴) (n := 3)).inner_metric x u v

namespace IsFriedmannScale

variable (h : IsFriedmannScale Λ G ρ₀ a t₀ t₁ s)
include h

/-- `∂_t` is a unit normal of the initial slice, timelike: `⟪∂_t, ∂_t⟫ = -1`. -/
lemma isUnitNormal_sliceNormal :
    letI := (flrwMetric h).toPseudoInnerProductSpace
    IsUnitNormal (initialSlice h) (sliceNormal h) (-1) := by
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  have hW := RobertsonWalker.isWarpedProduct_metric (V := ℝ⁴) h.contDiffAt h.pos
  refine ⟨fun x u ↦ ?_, fun x ↦ ?_, Or.inr rfl, ?_, ?_⟩
  · change pseudoInner ℝ (liftB 𝓘(ℝ, ℝ) (𝓡 3) (RobertsonWalker.unitTime (timeAxis t₁))
      (initialSlice h x)) (mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (initialSlice h) x u) = 0
    rw [h.mfderiv_initialSlice x u, liftB_apply]
    exact hW.inner_inlT_inrT _ _ _
  · change pseudoInner ℝ (liftB 𝓘(ℝ, ℝ) (𝓡 3) (RobertsonWalker.unitTime (timeAxis t₁))
      (initialSlice h x)) (liftB 𝓘(ℝ, ℝ) (𝓡 3) (RobertsonWalker.unitTime (timeAxis t₁))
      (initialSlice h x)) = -1
    rw [liftB_apply]
    exact (hW.inner_inlT_inlT _ _ _).trans
      (RobertsonWalker.inner_unitTime_self (RobertsonWalker.inner_base _) _)
  · simp [Module.finrank_prod]
  · intro x
    have hσ := contMDiffAt_liftB (IB := 𝓘(ℝ, ℝ)) (IF := 𝓡 3) (F := S³)
      (X := RobertsonWalker.unitTime (timeAxis t₁)) (x := initialSlice h x)
      (RobertsonWalker.contMDiff_unitTime (timeAxis t₁) _)
    exact hσ.pullback_section (h.contMDiff_initialSlice x)

/-- The spacetime pairing of two vectors tangent to the initial slice is `s(t₀)² h = a² h`. -/
lemma inner_mfderiv_initialSlice (x : S³) (u v : TangentSpace (𝓡 3) x) :
    letI := (flrwMetric h).toPseudoInnerProductSpace
    pseudoInner ℝ (mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (initialSlice h) x u)
        (mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (initialSlice h) x v) =
      a ^ 2 * inner ℝ (mvfderiv (𝓡 3) ((↑) : S³ → ℝ⁴) x u)
        (mvfderiv (𝓡 3) ((↑) : S³ → ℝ⁴) x v) := by
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  have hW := RobertsonWalker.isWarpedProduct_metric (V := ℝ⁴) h.contDiffAt h.pos
  rw [h.mfderiv_initialSlice x u, h.mfderiv_initialSlice x v]
  have h1 := hW.inner_inrT_inrT (initialSlice h x) u v
  have h2 : (s ∘ (Subtype.val : timeAxis t₁ → ℝ)) (initialSlice h x).1 = a := h.init
  rw [h2] at h1
  exact h1.trans (congrArg (a ^ 2 * ·) (inner_sphere x u v))

/-- The induced metric of the initial slice is the round metric `γ̄ = a² h_{S³}`. -/
lemma isIsometricImmersion_initialSlice (ha : 0 < a) :
    letI := (flrwMetric h).toPseudoInnerProductSpace
    letI := (roundMetric ha.ne').toPseudoInnerProductSpace
    IsIsometricImmersion (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (initialSlice h) := by
  have key := h.inner_mfderiv_initialSlice
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  let _ := (roundMetric ha.ne').toPseudoInnerProductSpace
  refine ⟨h.contMDiff_initialSlice, fun x ↦ isIsometricAt_iff.2 fun u v ↦ ?_⟩
  rw [key x u v]
  exact (roundMetric_apply ha.ne' x u v).symm

/-- The second fundamental form of the initial slice is `-H₀ γ̄`: for the future normal
`∂_t`, `D̄_u ∂_t = (ṡ / s) u` on vectors tangent to the slice (O'Neill, Proposition 7.35), and
`ṡ(t₀) / s(t₀) = H₀`. -/
lemma secondFundamentalForm_initialSlice (ha : 0 < a) {H₀ : ℝ} (hH₀ : 0 < H₀)
    (hH : H₀ ^ 2 = Λ / 3 - (a ^ 2)⁻¹ + 8 * π * G * ρ₀ / 3) (x : S³)
    (u v : TangentSpace (𝓡 3) x) :
    letI := (flrwMetric h).toPseudoInnerProductSpace
    (CovariantDerivative.pseudoLeviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3))
        (timeAxis t₁ × S³)).secondFundamentalForm (initialSlice h) (sliceNormal h) x u v =
      -H₀ * (roundMetric ha.ne').pseudoInner x u v := by
  have hin := h.inner_mfderiv_initialSlice x u v
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  have hW := RobertsonWalker.isWarpedProduct_metric (V := ℝ⁴) h.contDiffAt h.pos
  set ι := initialSlice h
  have hX : MDiffAt (T% (RobertsonWalker.unitTime (timeAxis t₁))) (ι x).1 :=
    (RobertsonWalker.contMDiff_unitTime (timeAxis t₁) (ι x).1).mdifferentiableAt (by simp)
  have hσ := mdifferentiableAt_liftB (IB := 𝓘(ℝ, ℝ)) (IF := 𝓡 3) (F := S³) (x := ι x) hX
  have hf : MDiffAt (s ∘ (Subtype.val : timeAxis t₁ → ℝ)) (ι x).1 :=
    (RobertsonWalker.contMDiff_scale h.contDiffAt (ι x).1).mdifferentiableAt (by simp)
  have hp := (CovariantDerivative.pseudoLeviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3))
    (timeAxis t₁ × S³)).pullback_apply_section ι hσ
  have hcov := CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection
    (𝓘(ℝ, ℝ).prod (𝓡 3)) (M := timeAxis t₁ × S³)
  have hcovB := CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, ℝ)
    (M := timeAxis t₁)
  have hcovF := CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection
    (𝓡 3) (M := S³)
  have hc := hW.cov_liftB_inrT hcov hcovB hcovF hf hX u
  rw [CovariantDerivative.secondFundamentalForm_apply]
  change -pseudoInner ℝ ((CovariantDerivative.pseudoLeviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3))
    (timeAxis t₁ × S³)).pullback ι (fun y ↦ liftB 𝓘(ℝ, ℝ) (𝓡 3)
      (RobertsonWalker.unitTime (timeAxis t₁)) (ι y)) x u)
    (mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ι x v) = _
  rw [hp]
  change -pseudoInner ℝ ((CovariantDerivative.pseudoLeviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3))
    (timeAxis t₁ × S³)) (liftB 𝓘(ℝ, ℝ) (𝓡 3) (RobertsonWalker.unitTime (timeAxis t₁))) (ι x)
      (mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ι x u))
    (mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ι x v) = _
  rw [h.mfderiv_initialSlice x u, hc,
    real_pseudoInner_smul_left, ← h.mfderiv_initialSlice x u, hin,
    RobertsonWalker.mvfderiv_unitTime, roundMetric_apply ha.ne']
  have hι1 : ((ι x).1 : ℝ) = t₀ := rfl
  simp only [Function.comp_apply, hι1, h.init, h.deriv_init ha hH₀ hH]
  field_simp

/-- The dust seen by the normal observers of the initial slice: energy density
`T(∂_t, ∂_t) = ρ₀` and momentum density `-T(∂_t, dι ·) = 0`. -/
lemma perfectFluid_sliceNormal (x : S³) (u : TangentSpace (𝓡 3) x) :
    letI := (flrwMetric h).toPseudoInnerProductSpace
    perfectFluid (fun y ↦ ρ₀ * (a / s y.1) ^ 3) 0
        (liftB 𝓘(ℝ, ℝ) (𝓡 3) (F := S³) (RobertsonWalker.unitTime (timeAxis t₁)))
        (initialSlice h x) (sliceNormal h x) (sliceNormal h x) = ρ₀ ∧
      perfectFluid (fun y ↦ ρ₀ * (a / s y.1) ^ 3) 0
        (liftB 𝓘(ℝ, ℝ) (𝓡 3) (F := S³) (RobertsonWalker.unitTime (timeAxis t₁)))
        (initialSlice h x) (sliceNormal h x)
        (mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (initialSlice h) x u) = 0 := by
  have hν := h.isUnitNormal_sliceNormal
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  have hnn : pseudoInner ℝ (sliceNormal h x) (sliceNormal h x) = -1 := hν.inner_self x
  have hnu : pseudoInner ℝ (sliceNormal h x)
      (mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (initialSlice h) x u) = 0 :=
    hν.inner_mfderivAlong x u
  have ha : a / s (initialSlice h x).1 = 1 := by
    have hs : s ((initialSlice h x).1 : ℝ) = a := h.init
    rw [hs, div_self (h.init ▸ (h.pos t₀ h.lt)).ne']
  refine ⟨?_, ?_⟩
  · refine (perfectFluid_apply _ _).trans ?_
    change (ρ₀ * (a / s (initialSlice h x).1) ^ 3 + 0) *
      (pseudoInner ℝ (sliceNormal h x) (sliceNormal h x) *
        pseudoInner ℝ (sliceNormal h x) (sliceNormal h x)) +
      0 * pseudoInner ℝ (sliceNormal h x) (sliceNormal h x) = ρ₀
    rw [hnn, ha]
    ring
  · refine (perfectFluid_apply _ _).trans ?_
    change (ρ₀ * (a / s (initialSlice h x).1) ^ 3 + 0) *
      (pseudoInner ℝ (sliceNormal h x) (sliceNormal h x) * pseudoInner ℝ (sliceNormal h x)
        (mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (initialSlice h) x u)) +
      0 * pseudoInner ℝ (sliceNormal h x) (mfderiv (𝓡 3) (𝓘(ℝ,
        ℝ).prod (𝓡 3)) (initialSlice h) x u) = 0
    rw [hnu]
    ring

/-- The closed-FLRW initial data are the data of the FLRW spacetime: the
slice `t = t₀` of the closed Λ–dust FLRW spacetime, with induced metric `γ̄ = a² h_{S³}`, future
unit normal `∂_t` and second fundamental form `-H₀ γ̄`, carries normal energy density `ρ₀` and no
momentum density; by the Gauss–Codazzi equations (`IsUnitNormal.satisfiesConstraints`) Einstein's
equation of the spacetime gives the constraint equations of `closedFLRW_initialData_iff` for
`γ̄`. -/
lemma satisfiesConstraints_initialSlice (ha : 0 < a) {H₀ : ℝ} (hH₀ : 0 < H₀)
    (hH : H₀ ^ 2 = Λ / 3 - (a ^ 2)⁻¹ + 8 * π * G * ρ₀ / 3) :
    letI := (roundMetric ha.ne').toPseudoInnerProductSpace
    SatisfiesConstraints (𝓡 3) S³
        (fun x ↦ ((-H₀) • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ))
        Λ (8 * π * G) (fun _ ↦ ρ₀) 0 := by
  have hν := h.isUnitNormal_sliceNormal
  have hiso := h.isIsometricImmersion_initialSlice ha
  have hE := h.satisfiesEinstein_flrwMetric
  have hB := h.secondFundamentalForm_initialSlice ha hH₀ hH
  have hT := h.perfectFluid_sliceNormal
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  let _ := (roundMetric ha.ne').toPseudoInnerProductSpace
  have hc := hν.satisfiesConstraints hiso
    (CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) hE
  have hBf : (CovariantDerivative.pseudoLeviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3))
      (timeAxis t₁ × S³)).secondFundamentalForm (initialSlice h) (sliceNormal h) =
      fun x ↦ ((-H₀) • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) := by
    funext x
    ext u v
    rw [hB x u v]
    simp only [smul_apply, smul_eq_mul, neg_mul]
    rfl
  have hρ : (fun x ↦ perfectFluid (fun y ↦ ρ₀ * (a / s y.1) ^ 3) 0
      (liftB 𝓘(ℝ, ℝ) (𝓡 3) (F := S³) (RobertsonWalker.unitTime (timeAxis t₁)))
      (initialSlice h x) (sliceNormal h x) (sliceNormal h x)) = fun _ ↦ ρ₀ :=
    funext fun x ↦ (hT x 0).1
  have hj : (fun x ↦ -((perfectFluid (fun y ↦ ρ₀ * (a / s y.1) ^ 3) 0
      (liftB 𝓘(ℝ, ℝ) (𝓡 3) (F := S³) (RobertsonWalker.unitTime (timeAxis t₁)))
      (initialSlice h x) (sliceNormal h x)).comp
        (mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (initialSlice h) x))) = 0 := by
    funext x
    ext u
    simp only [neg_apply, ContinuousLinearMap.comp_apply, (hT x u).2,
      neg_zero, Pi.zero_apply, zero_apply]
  rw [hBf, hρ, hj] at hc
  exact hc

end IsFriedmannScale

end PseudoRiemannian.FLRW
