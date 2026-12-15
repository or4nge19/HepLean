/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.StressEnergy

/-!
# Material transport of the dust stress tensor and Ricci curvature

The induced connection differentiates the rank-one dust tensor `ρ U♭ ⊗ U♭` by the Leibniz rule.

## i. Overview

Mass conservation and density-weighted geodesic motion cancel its derivative along the flow
against the volume expansion, including at vacuum points. For a candidate reduced Ricci tensor,
the differentiated source equation is equivalent to the vanishing of the material covariant
derivative of the defect. For a solution of Einstein's equation with a dust source, Ricci obeys
the transport equation `∇_U Ric = -(div U) (Ric - (2Λ / (n - 2)) g)` outside dimension two.

**Implementation notes**

This is the third-order equation (2.8) of Choquet-Bruhat and Friedrich, which contains no
derivative of the density; here that derivative is eliminated by the continuity equation. The
hypothesis `finrank ℝ E ≠ 2` is that of
trace reversal: in dimension two the Einstein tensor vanishes
(`CovariantDerivative.IsPseudoMetricCompatible.einsteinTensor_eq_zero_of_finrank_eq_two`), so
Einstein's equation does not determine Ricci.

## ii. Key results

* `CovariantDerivative.IsPseudoMetricCompatible.homBundle_dust_of_continuity`: conserved mass and
  density-weighted geodesic motion transport the dust tensor.
* `CovariantDerivative.IsPseudoMetricCompatible.homBundle_sub_dust_source_eq_zero_iff`: the
  differentiated equation of a candidate tensor is transport of its defect from the dust source.
* `PseudoRiemannian.SatisfiesEinstein.homBundle_ricci_of_dust`: material transport of Ricci for
  Einstein dust.

## iii. Table of contents

- A. Material transport of the dust stress tensor and Ricci curvature

## iv. References

* Y. Choquet-Bruhat and H. Friedrich, *Motion of isolated bodies*, Class. Quantum Grav. 23
  (2006), 5941–5950, arXiv:gr-qc/0605096, §2.2, p. 5.
-/

/-!
## A. Material transport of the dust stress tensor and Ricci curvature
-/

public section

open Bundle FiberBundle Filter PseudoRiemannian
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {ρ : M → ℝ} {U : Π x : M, TangentSpace I x} {x : M}

local notation "metricTerm(" k ", " y ")" =>
  (k • PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)
local notation:max "D₂" A:max => CovariantDerivative.homBundle A
  (CovariantDerivative.homBundle A (CovariantDerivative.trivial I M ℝ))

/-- The dust tensor as the scalar multiple of a rank-one tensor field. -/
lemma PseudoRiemannian.dust_eq_smul (ρ : M → ℝ) (U : Π x : M, TangentSpace I x) :
    dust ρ U = ρ • fun y ↦ (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (U y)).smulRight
      (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (U y)) := by
  funext y
  ext v w
  simp only [Pi.smul_apply', smul_apply, dust_apply, ContinuousLinearMap.smulRight_apply,
    PseudoInnerProductSpace.pseudoInnerSL_apply, smul_eq_mul]

/-- The trace of dust records the squared length of its velocity, in every signature. -/
lemma PseudoRiemannian.metricTrace_dust [FiniteDimensional ℝ E] :
    PseudoInnerProductSpace.metricTrace (dust ρ U x) = ρ x * pseudoInner ℝ (U x) (U x) := by
  rw [dust_eq_smul, Pi.smul_apply', PseudoInnerProductSpace.metricTrace_smul,
    PseudoInnerProductSpace.metricTrace_smulRight, PseudoInnerProductSpace.sharpL_pseudoInnerSL,
    PseudoInnerProductSpace.pseudoInnerSL_apply]

namespace CovariantDerivative

section Transport

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The covariant derivative of dust in any direction, for any metric-compatible connection. -/
lemma IsPseudoMetricCompatible.homBundle_dust_apply (hcov : cov.IsPseudoMetricCompatible)
    (hρ : MDiffAt ρ x) (hU : MDiffAt (T% U) x) (z v w : TangentSpace I x) :
    D₂ cov (dust ρ U) x z v w =
      mvfderiv I ρ x z * (pseudoInner ℝ (U x) v * pseudoInner ℝ (U x) w) +
      ρ x * (pseudoInner ℝ (cov U x z) v * pseudoInner ℝ (U x) w +
        pseudoInner ℝ (U x) v * pseudoInner ℝ (cov U x z) w) := by
  have hK := hU.pseudoInnerSL_bundle.smulRight_bundle hU.pseudoInnerSL_bundle
  rw [dust_eq_smul, (D₂ cov).isCovariantDerivativeOnUniv.leibniz hK hρ]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, cov.homBundle_smulRight _ hU.pseudoInnerSL_bundle
      hU.pseudoInnerSL_bundle z, hcov.homBundle_flat hU,
        PseudoInnerProductSpace.pseudoInnerSL_apply,
    smul_eq_mul]
  ring

/-- Conserved mass and density-weighted geodesic motion transport the stress tensor through
vacuum as well as through positive density. No velocity normalization enters this implication. -/
lemma IsPseudoMetricCompatible.homBundle_dust_of_continuity (hcov : cov.IsPseudoMetricCompatible)
    (hρ : MDiffAt ρ x) (hU : MDiffAt (T% U) x) (hm : cov.divergence (ρ • U) x = 0)
    (ha : ρ x • cov U x (U x) = 0) :
    D₂ cov (dust ρ U) x (U x) = -cov.divergence U x • dust ρ U x := by
  rw [cov.divergence_smul hU hρ] at hm
  ext v w
  have hz (b : TangentSpace I x) : ρ x * pseudoInner ℝ (cov U x (U x)) b = 0 := by
    rw [← real_pseudoInner_smul_left, ha, pseudoInner_zero_left]
  rw [hcov.homBundle_dust_apply hρ hU]
  simp only [smul_apply, smul_eq_mul, dust_apply]
  linear_combination (pseudoInner ℝ (U x) v * pseudoInner ℝ (U x) w) * hm +
    pseudoInner ℝ (U x) w * hz v + pseudoInner ℝ (U x) v * hz w

omit [FiniteDimensional ℝ E] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
/-- A differentiable density and velocity give a differentiable dust tensor. -/
lemma _root_.PseudoRiemannian.mdifferentiableAt_dust
    (hρ : MDiffAt ρ x) (hU : MDiffAt (T% U) x) : MDiffAt (TB% (dust ρ U)) x := by
  have hT := hρ.smul_section (hU.pseudoInnerSL_bundle.smulRight_bundle hU.pseudoInnerSL_bundle)
  rwa [← dust_eq_smul] at hT

omit [FiniteDimensional ℝ E] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
/-- A tensor with the germ of a dust source has the regularity of the density, velocity and
metric. In particular its covariant derivative is defined without any regularity assumption
on the candidate used to represent the source. -/
lemma _root_.PseudoRiemannian.mdifferentiableAt_of_dust_source
    {S : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {b c : ℝ}
    (hS : ∀ᶠ y in 𝓝 x, S y = dust ρ U y + metricTerm(b * ρ y + c, y))
    (hρ : MDiffAt ρ x) (hU : MDiffAt (T% U) x) : MDiffAt (TB% S) x := by
  have hT := mdifferentiableAt_dust hρ hU
  have hf : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ b * ρ y + c) x :=
    (mdifferentiableAt_const.mul hρ).add mdifferentiableAt_const
  have h := mdifferentiableAt_add_section hT (hf.smul_section (mdifferentiableAt_pseudoInnerSL x))
  exact h.congr_of_eventuallyEq (hS.mono fun y hy ↦ congrArg (fun T ↦ TotalSpace.mk' _ y T) hy)

/-- A tensor locally equal to a dust source and a metric shift obeys a homogeneous transport
equation after subtraction of the constant metric term. This applies equally to the source
of a reduced equation and to the Ricci tensor of a solution. -/
lemma IsPseudoMetricCompatible.homBundle_of_dust_source (hcov : cov.IsPseudoMetricCompatible)
    {R : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {b c : ℝ}
    (hR : ∀ᶠ y in 𝓝 x, R y = dust ρ U y + metricTerm(b * ρ y + c, y))
    (hρ : MDiffAt ρ x) (hU : MDiffAt (T% U) x) (hm : cov.divergence (ρ • U) x = 0)
    (ha : ρ x • cov U x (U x) = 0) :
    D₂ cov R x (U x) = -cov.divergence U x • (R x - metricTerm(c, x)) := by
  let g : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun _ ↦ PseudoInnerProductSpace.pseudoInnerSL
  let f := (fun _ : M ↦ b) * ρ + fun _ ↦ c
  have hb : MDifferentiableAt I 𝓘(ℝ) (fun _ : M ↦ b) x := mdifferentiableAt_const
  have hc : MDifferentiableAt I 𝓘(ℝ) (fun _ : M ↦ c) x := mdifferentiableAt_const
  have hf : MDiffAt f x := (hb.mul hρ).add hc
  have hd : mvfderiv I f x (U x) = b * mvfderiv I ρ x (U x) := by
    simp [f, mvfderiv_add (hb.mul hρ) hc, mvfderiv_mul hb hρ, mvfderiv_const]
  have hT := mdifferentiableAt_dust hρ hU
  have hg : MDiffAt (TB% g) x := mdifferentiableAt_pseudoInnerSL (I := I) x
  have hfg := hf.smul_section hg
  let S := dust ρ U + f • g
  have he : ∀ᶠ y in 𝓝 x, R y = S y := hR
  have hS : MDiffAt (TB% S) x := mdifferentiableAt_add_section hT hfg
  have hRS := mdifferentiableAt_of_dust_source hR hρ hU
  have H := (D₂ cov).isCovariantDerivativeOnUniv
  rw [H.congr_of_eventuallyEq hRS hS Filter.univ_mem he, he.self_of_nhds]
  change D₂ cov (dust ρ U + f • g) x (U x) = -cov.divergence U x • (S x - c • g x)
  have hpar : D₂ cov g x = 0 := hcov.homBundle_pseudoInnerSL x
  rw [H.add hT hfg, H.leibniz hg hf, hpar]
  ext v w
  have hmass := hm
  rw [cov.divergence_smul hU hρ] at hmass
  simp only [S, Pi.add_apply, Pi.smul_apply', add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, zero_apply, mul_zero, zero_add,
    hcov.homBundle_dust_of_continuity hρ hU hm ha, hd]
  change _ = -(cov.divergence U x) * (dust ρ U x v w +
    (b * ρ x + c) * g x v w - c * g x v w)
  linear_combination b * (g x v w) * hmass

/-- The differentiated equation for a candidate tensor is exactly parallel transport of its
defect from the dust source. The right side uses the prescribed source at the point; the
candidate need not satisfy the undifferentiated equation, even at that point. -/
lemma IsPseudoMetricCompatible.homBundle_sub_dust_source_eq_zero_iff
    (hcov : cov.IsPseudoMetricCompatible)
    {R S : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {b c : ℝ}
    (hR : MDiffAt (TB% R) x)
    (hS : ∀ᶠ y in 𝓝 x, S y = dust ρ U y + metricTerm(b * ρ y + c, y))
    (hρ : MDiffAt ρ x) (hU : MDiffAt (T% U) x) (hm : cov.divergence (ρ • U) x = 0)
    (ha : ρ x • cov U x (U x) = 0) :
    D₂ cov (R - S) x (U x) = 0 ↔ D₂ cov R x (U x) =
      -cov.divergence U x • (S x - metricTerm(c, x)) := by
  have hs := mdifferentiableAt_of_dust_source hS hρ hU
  have hadd := (D₂ cov).isCovariantDerivativeOnUniv.add (mdifferentiableAt_sub_section hR hs) hs
  rw [sub_add_cancel] at hadd
  rw [← hcov.homBundle_of_dust_source hS hρ hU hm ha, hadd, add_apply, add_eq_right]

end Transport

end CovariantDerivative

namespace PseudoRiemannian

open CovariantDerivative

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 4 M]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 2]

/-- Material transport of Ricci for Einstein dust. The cosmological metric term is
parallel. Trace reversal, the contracted Bianchi identity and the dust transport identity
give the equation in every spacetime dimension other than two, including at zero density. -/
lemma SatisfiesEinstein.homBundle_ricci_of_dust {Λ κ : ℝ}
    (h : SatisfiesEinstein I M Λ κ (dust ρ U)) (hn : Module.finrank ℝ E ≠ 2)
    (hρ : MDiffAt ρ x) (hU : MDiffAt (T% U) x) (hUU : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (U y) (U y) = -1) :
    D₂ (pseudoLeviCivitaConnection I M) (pseudoLeviCivitaConnection I M).ricci x (U x) =
      -(pseudoLeviCivitaConnection I M).divergence U x •
        ((pseudoLeviCivitaConnection I M).ricci x -
          metricTerm(2 * Λ / ((Module.finrank ℝ E : ℝ) - 2), x)) := by
  let η := fun y ↦ κ * ρ y
  have hη : MDiffAt η x := mdifferentiableAt_const.mul hρ
  have h' : SatisfiesEinstein I M Λ 1 (dust η U) := by
    intro y
    rw [h y, one_smul]
    ext v w
    simp only [smul_apply, smul_eq_mul, dust_apply, η, mul_assoc]
  obtain ⟨hm, ha⟩ := h'.continuity_and_geodesic_of_dust one_ne_zero hη hU hUU
  apply (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).homBundle_of_dust_source
    (b := ((Module.finrank ℝ E : ℝ) - 2)⁻¹) _ hη hU hm ha
  filter_upwards [hUU] with y hy
  rw [(satisfiesEinstein_iff_ricci_eq hn |>.1 h') y, metricTrace_dust, hy, mul_neg_one, one_smul]
  ext v w
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

end PseudoRiemannian
