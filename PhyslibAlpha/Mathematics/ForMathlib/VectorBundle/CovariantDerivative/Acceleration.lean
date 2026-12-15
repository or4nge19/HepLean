/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve.Reparametrization
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve.Smooth

/-!
# Acceleration of a curve

Given a covariant derivative on the tangent bundle of `M`, the acceleration of a curve
`γ : 𝕜 → M` is its acceleration within `univ`, the covariant derivative of its velocity along `γ`;
`acceleration γ` is the simp normal form of `accelerationWithin γ univ`.

## i. Overview

Under a change of parameter
`φ` it scales by `(φ')²` and gains `φ''` times the velocity, also where `φ'` vanishes. In a local
trivialization of `TM` it is the derivative of the velocity's coordinates plus the local
connection form applied twice to the velocity: the second-order geodesic equation.

* `CovariantDerivative.acceleration`: the covariant derivative of the velocity along a curve.

**Implementation notes**

Reparametrization uses the product and chain rules for `covDerivWithin` near the
parameter value. Only the local connection formula requires a bundled `C¹` curve.

## ii. Key results

* `CovariantDerivative.accelerationWithin_univ`: the acceleration within `univ` is the
  acceleration, so `CovariantDerivative.accelerationWithin_of_mem_nhds` reads it on
  neighbourhoods.
* `CovariantDerivative.acceleration_eq_covDerivAlong`: the covariant derivative of the velocity.
* `CovariantDerivative.acceleration_comp_of_eventually_differentiableAt` proves the
  reparametrization law for germs.
* `CovariantDerivative.acceleration_comp` specializes it to bundled `C¹` maps.
* `CovariantDerivative.acceleration_const` gives zero acceleration for a constant curve.
* `CovariantDerivative.acceleration_eq_localConnectionForm`: the acceleration in a local
  trivialization.
* `CovariantDerivative.contMDiff_acceleration`: over `ℝ`, a `C^{n+2}` curve has a `C^n`
  acceleration when the connection is `C^n`, `n + 1 ≤ ∞`.

## iii. Table of contents

- A. Acceleration of a curve

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Basic`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve.Smooth`
-/

/-!
## A. Acceleration of a curve
-/

public noncomputable section

open Bundle Set Filter NormedSpace
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

section Def

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The *acceleration* of a curve: its acceleration within `univ`, the covariant derivative of its
velocity along the curve. -/
@[expose] def acceleration (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : 𝕜 → M) (t : 𝕜) : TangentSpace I (γ t) :=
  cov.accelerationWithin γ univ t

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (γ : 𝕜 → M) {t : 𝕜}

/-- The acceleration within `univ` is the acceleration. -/
@[simp] lemma accelerationWithin_univ : cov.accelerationWithin γ univ = cov.acceleration γ :=
  rfl

/-- The acceleration is the covariant derivative of the velocity along the curve. -/
lemma acceleration_eq_covDerivAlong :
    cov.acceleration γ t = cov.covDerivAlong γ (fun u ↦ (velocity I γ u).2) t := by
  rw [acceleration, accelerationWithin, velocityWithin_univ, covDerivWithin_univ]

/-- A constant curve has zero acceleration. -/
lemma acceleration_const (p : M) (t : 𝕜) :
    cov.acceleration (fun _ ↦ p) t = 0 := by
  rw [acceleration, accelerationWithin_def]
  refine (cov.covDerivWithin_congr_of_mem (γ := fun _ ↦ p) (τ := 0)
    (fun u _ ↦ ?_) (mem_univ t)).trans cov.covDerivWithin_zero
  exact TotalSpace.mk_inj.mp (velocityWithin_const (I := I) p univ u)

end Def

end CovariantDerivative

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

namespace CovariantDerivative

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] in
/-- Reparametrization for germs. Only differentiability of the parameter near the
point and differentiability of its derivative at the point are needed. -/
lemma acceleration_comp_of_eventually_differentiableAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {L : 𝕜 → M} {φ : 𝕜 → 𝕜} {t : 𝕜}
    (hL : ContMDiffAt 𝓘(𝕜) I 2 L (φ t))
    (hφ : ∀ᶠ u in 𝓝 t, DifferentiableAt 𝕜 φ u) (hd' : DifferentiableAt 𝕜 (deriv φ) t) :
    let v : TangentSpace I (L (φ t)) := (velocity I L (φ t)).2
    cov.acceleration (L ∘ φ) t =
      deriv φ t ^ 2 • cov.acceleration L (φ t) + deriv (deriv φ) t • v := by
  intro v
  let V : ∀ u, TangentSpace I ((L ∘ φ) u) := fun u ↦ (velocity I L (φ u)).2
  have hd := hφ.self_of_nhds
  have hvel := (hL.velocity (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
  have hV : MDifferentiableAt 𝓘(𝕜) I.tangent
      (fun u ↦ (⟨(L ∘ φ) u, V u⟩ : TangentBundle I M)) t :=
    hvel.comp t
      (mdifferentiableAt_iff_differentiableAt.mpr hd)
  have he : ∀ᶠ u in 𝓝[univ] t, (velocityWithin I (L ∘ φ) univ u).2 =
      deriv φ u • V u := by
    rw [nhdsWithin_univ]
    filter_upwards [hd.continuousAt.eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hL),
      hφ] with u h₁ h₂
    rw [velocityWithin_univ]
    exact velocity_comp (h₁.mdifferentiableAt two_ne_zero) h₂
  have hc : cov.covDerivWithin (L ∘ φ) univ V t = deriv φ t • cov.acceleration L (φ t) := by
    have hu := cov.covDerivWithin_comp_right (γ := L) (σ := fun u ↦ (velocity I L u).2)
      (uniqueDiffWithinAt_univ (x := t)) hd.differentiableWithinAt (mapsTo_univ φ univ)
      hvel.mdifferentiableWithinAt
    rw [derivWithin_univ] at hu
    rw [acceleration, accelerationWithin_def, velocityWithin_univ]
    exact hu
  rw [acceleration, accelerationWithin_def, cov.covDerivWithin_congr_of_eventuallyEq_of_mem
    (γ := L ∘ φ) he (mem_univ t),
    cov.covDerivWithin_smul (σ := V) uniqueDiffWithinAt_univ
      hV.mdifferentiableWithinAt hd'.differentiableWithinAt, hc, smul_smul, pow_two,
    derivWithin_univ]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] in
/-- Reparametrization law: under `γ ∘ φ` the acceleration scales by `(φ')²`, and the second
derivative of `φ` contributes in the velocity direction. -/
lemma acceleration_comp (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : C^1⟮𝓘(𝕜), 𝕜; I, M⟯) (φ : C^1⟮𝓘(𝕜), 𝕜; 𝓘(𝕜), 𝕜⟯) {t : 𝕜}
    (hγ : ContMDiffAt 𝓘(𝕜) I 2 γ (φ t)) (hφ : DifferentiableAt 𝕜 (deriv φ) t) :
    cov.acceleration (γ.comp φ) t =
      (deriv φ t) ^ 2 • cov.acceleration γ (φ t) +
        deriv (deriv φ) t •
          (show TangentSpace I (γ (φ t)) from (velocity I γ (φ t)).2) := by
  exact cov.acceleration_comp_of_eventually_differentiableAt (L := γ) (φ := φ) hγ
    (Eventually.of_forall fun u ↦ mdifferentiableAt_iff_differentiableAt.mp
      ((φ.contMDiff u).mdifferentiableAt one_ne_zero)) hφ

/-- The acceleration in a local trivialization `e` of the tangent bundle, for a curve whose
velocity is differentiable at `t`. -/
lemma acceleration_eq_localConnectionForm_of_mdifferentiableAt_velocity
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : C^1⟮𝓘(𝕜), 𝕜; I, M⟯)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    {t : 𝕜} (ht : γ t ∈ e.baseSet) (hγ : MDifferentiableAt 𝓘(𝕜) I.tangent (velocity I γ) t) :
    cov.acceleration γ t = e.symmL 𝕜 (γ t)
        (deriv (fun u ↦ e.continuousLinearMapAt 𝕜 (γ u) (velocity I γ u).2) t) +
      localConnectionForm I e cov.isCovariantDerivativeOn (γ t)
        (velocity I γ t).2 (velocity I γ t).2 := by
  have hv := (mdifferentiableAt_section_pullback_iff
    ((γ.contMDiff t).mdifferentiableAt one_ne_zero)).mpr hγ
  have h := congrArg
    (fun A : TangentSpace 𝓘(𝕜) t →L[𝕜] ((γ : 𝕜 → M) *ᵖ (TangentSpace I : M → Type _)) t ↦
      A ((fromTangentSpace (𝕜 := 𝕜) t).symm 1))
    (cov.pullback_eq_flat_add_localConnectionForm γ e ht hv)
  rw [acceleration_eq_covDerivAlong]
  simp only [covDerivAlong_eq_pullback]
  refine h.trans ?_
  change (show TangentSpace I (γ t) from
    (e.pullback γ).flatCovariantDerivative 𝓘(𝕜) (fun u ↦ (velocity I γ u).2) t
      ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)) +
    localConnectionForm I e cov.isCovariantDerivativeOn (γ t)
      (velocity I γ t).2 (velocity I γ t).2 = _
  congr 1
  change (e.pullback γ).symmL 𝕜 t
    (mvfderiv 𝓘(𝕜) (fun u ↦ (e.pullback γ).continuousLinearMapAt 𝕜 u
      (velocity I γ u).2) t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)) = _
  rw [Trivialization.pullback_symmL, mvfderiv_eq_fderiv]
  rfl

/-- The acceleration in a local trivialization `e` of the tangent bundle, for a curve that is
`C²` at `t`. -/
lemma acceleration_eq_localConnectionForm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : C^1⟮𝓘(𝕜), 𝕜; I, M⟯)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    {t : 𝕜} (ht : γ t ∈ e.baseSet) (hγ : ContMDiffAt 𝓘(𝕜) I 2 γ t) :
    cov.acceleration γ t = e.symmL 𝕜 (γ t)
        (deriv (fun u ↦ e.continuousLinearMapAt 𝕜 (γ u) (velocity I γ u).2) t) +
      localConnectionForm I e cov.isCovariantDerivativeOn (γ t)
        (velocity I γ t).2 (velocity I γ t).2 :=
  cov.acceleration_eq_localConnectionForm_of_mdifferentiableAt_velocity γ e ht
    ((hγ.velocity (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero)

end CovariantDerivative

end General

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 2 M] {n : ℕ∞ω} [IsManifold I (n + 2) M]

namespace CovariantDerivative

/-- A `C^{n+2}` curve has a `C^n` acceleration for a `C^n` connection, `n + 1 ≤ ∞`. -/
lemma contMDiff_acceleration (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov n] (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯)
    (hγ : ContMDiff 𝓘(ℝ) I (n + 2) γ) (hn : n + 1 ≤ ∞) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, E)) n
      (fun t ↦ (⟨t, cov.acceleration γ t⟩ :
        TotalSpace E ((γ : ℝ → M) *ᵖ (TangentSpace I : M → Type _)))) := by
  have hle : n + 1 ≤ n + 2 := by gcongr; norm_num
  have : IsManifold I (n + 1) M := IsManifold.of_le hle
  have : IsManifold I ((n + 1) + 1) M := by
    simpa only [add_assoc, one_add_one_eq_two] using
      (inferInstance : IsManifold I (n + 2) M)
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  simp only [acceleration_eq_covDerivAlong]
  exact cov.contMDiff_covDerivAlong γ (hγ.of_le hle) hn
    (fun t ↦ (hγ t).velocity_pullback (m := n + 1) (by
      simpa only [add_assoc, one_add_one_eq_two] using (le_rfl : n + 2 ≤ n + 2)))

end CovariantDerivative

end Real
