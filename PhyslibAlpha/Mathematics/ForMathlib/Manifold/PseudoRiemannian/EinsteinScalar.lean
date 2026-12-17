/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.ActionPrinciple
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.StressEnergy

/-!
# The Einstein–scalar system

A real scalar field `φ` with potential `V` on a pseudo-Riemannian manifold of any dimension and
signature has the relative action
`S_φ(G) = -∫ ((½ G⁻¹(dφ, dφ) + V(φ)) dvol_G - (½ ⟪∇φ, ∇φ⟫ + V(φ)) dvol_g)`,
for fields of forms `G` that agree with the metric `g` off a compact set; it asks nothing of `φ`,
`V` or `g` at infinity.

## i. Overview

We prove that its first variation in the metric is
`d/ds S_φ(g + s h) = ½ ∫ ⟨h, T_φ⟩_g dvol_g`, with `T_φ = dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g` the
stress tensor `PseudoRiemannian.scalarFieldStress`. So stationarity in the metric of
`S_rel + 2κ S_φ`, with `S_rel(G)` the relative Einstein–Hilbert integral, is Einstein's equation
with the scalar source. The coupled system `IsEinsteinScalarSolution` adds the Klein–Gordon equation
`□φ = V'(φ)`. For nonzero coupling and a potential differentiable at the attained values,
Einstein's equation implies this on every component where the field is nonconstant.
On a constant component the potential shifts the cosmological constant, and the field
equation requires the constant value to be a critical point of the potential.

* `PseudoRiemannian.IsEinsteinScalarSolution I M Λ κ φ V`: the Einstein–scalar system,
  `G + Λ g = κ T_φ` for the metric, `φ` of class `C²`, and `V` with derivative `□φ` at `φ`.

**Implementation notes**

The first variation of `S_φ` is the case `α = dφ`, `c = V(φ)` of
`PseudoRiemannian.hasDerivAt_densityIntegral_sub_inverse_flatEquiv_add_smul_mul_volumeDensity`;
it moves no derivative of `h`, so it needs no boundarylessness. The Klein–Gordon equation is a
separate condition because the flat metric with `Λ = 0`, `φ ≡ 0` and `V = id` solves
Einstein's equation at every coupling while `□φ ≠ V'(φ)`. Under conservation the scalar
path estimate forces the field to be locally constant wherever the equation fails,
even for a discontinuous potential derivative. The level set of the field and its
Laplacian there is both open and closed.

## ii. Key results

* `PseudoRiemannian.hasDerivAt_scalarFieldAction`: the first variation of `S_φ` is
  `½ ∫ ⟨h, T_φ⟩ dvol_g`, for a `C¹` field with `V(φ)` continuous and a continuous metric, on
  manifolds with corners.
* `PseudoRiemannian.contMDiff_scalarFieldStress` gives continuity of the stress tensor
  for a `C¹` field with continuous `V ∘ φ`.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.action_stationary_scalarField_iff`: the action
  principle in the metric, `δ (S_rel + 2κ S_φ) = 0 ↔ G + Λ g = κ T_φ`.
* `PseudoRiemannian.isEinsteinScalarSolution_iff_of_ne_zero` reduces the scalar equation to
  the test on constant components. On a connected spacetime
  `isEinsteinScalarSolution_iff_of_nonconstant` needs only two distinct field values.
* `PseudoRiemannian.satisfiesEinstein_scalarFieldStress_const_iff`,
  `isEinsteinScalarSolution_const`, `isEinsteinScalarSolution_const_iff`: a constant field is
  vacuum energy `V(c)`. On a nonempty manifold it solves the system exactly when
  `V'(c) = 0` and the metric solves vacuum with cosmological constant `Λ + κ V(c)`.

## iii. Table of contents

- A. The scalar field
- B. The coupled Einstein–scalar system

## iv. References

* D. Hilbert, *Die Grundlagen der Physik (Erste Mitteilung)*, Göttinger Nachrichten (1915).
* Robert M. Wald, *General Relativity*, University of Chicago Press (1984).
* Stephen W. Hawking and George F. R. Ellis, *The Large Scale Structure of Space-Time*,
  Cambridge University Press (1973).
-/

open Bundle Set Filter Module PseudoInnerProductSpace ContinuousLinearMap CovariantDerivative
open scoped Manifold Topology ContDiff

public section

namespace PseudoRiemannian

/-!
## A. The scalar field
-/

section ScalarField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- Local notation for a covector field, seen as a section of `T*M`. -/
local notation "TC% " α => fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (α y)

/-- The stress tensor of a `C¹` scalar field is continuous, when `V(φ)` is continuous (for
instance for a continuous potential), for a continuous metric of any signature: `dφ ⊗ dφ` and
`⟪∇φ, ∇φ⟫` are continuous. -/
lemma contMDiff_scalarFieldStress {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) {V : ℝ → ℝ}
    (hV : Continuous fun x ↦ V (φ x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% scalarFieldStress I φ V) := by
  have hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 0 (TC% mvfderiv I φ) :=
    fun x ↦ contMDiffAt_trivial (n := 0) (hφ x)
  have hf : ContMDiff I 𝓘(ℝ) 0
      (fun y ↦ pseudoInner ℝ (gradient I φ y) (gradient I φ y) / 2 + V (φ y)) :=
    contMDiff_zero_iff.2 ((((hφ.gradient (n := 0)).pseudoInner_bundle
      (hφ.gradient (n := 0))).continuous.div_const 2).add hV)
  exact ContMDiff.sub_section (fun x ↦ (hα x).smulRight_bundle (hα x))
    (hf.smul_section (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)))

variable {n : ℕ} [Fact (finrank ℝ E = n)]

/-- The volume density of the metric instance. -/
local notation "dvol" => Manifold.volumeDensity (n := n) I
  (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))

variable [T2Space M] [MeasurableSpace E] [BorelSpace E]

/-- The first variation of the scalar-field action, in every dimension and signature, on
manifolds with corners, with no integrability at infinity: for a `C¹` field `φ`, a potential `V`
with `V(φ)` continuous (for instance a continuous potential), a continuous metric `g` and a
continuous field of forms `h` vanishing off a compact set, the relative action
`S_φ(G) = -∫ ((½ G⁻¹(dφ, dφ) + V(φ)) dvol_G - (½ ⟪∇φ, ∇φ⟫ + V(φ)) dvol_g)`
has `d/ds S_φ(g + s h) = ½ ∫ ⟨h, T⟩_g dvol_g` at `s = 0`, with `T = scalarFieldStress I φ V`, the
stress tensor `dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g` (Hilbert's `T^{ab} = (2/√|g|) δS/δg_{ab}`): the case
`α = dφ`, `c = V(φ)` of the first variation of a relative inverse-metric Lagrangian
(`hasDerivAt_densityIntegral_sub_inverse_flatEquiv_add_smul_mul_volumeDensity`). -/
lemma hasDerivAt_scalarFieldAction {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) {V : ℝ → ℝ}
    (hV : Continuous fun x ↦ V (φ x)) {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% h))
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0) :
    HasDerivAt (fun s : ℝ ↦ -Manifold.densityIntegral I (fun x ↦
        (2⁻¹ * mvfderiv I φ x ((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse (mvfderiv I φ x)) +
            V (φ x)) • Manifold.volumeDensity (n :=
              n) I (fun x ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
              TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x) x -
          (2⁻¹ * pseudoInner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) • dvol x))
      (2⁻¹ * Manifold.densityIntegral I (fun x ↦
        metricInner (h x) (scalarFieldStress I φ V x) • dvol x)) 0 := by
  have hT : scalarFieldStress I φ V = fun x ↦ (mvfderiv I φ x).smulRight (mvfderiv I φ x) -
      ((pseudoInner ℝ (sharpL (TangentSpace I x) (mvfderiv I φ x))
        (sharpL (TangentSpace I x) (mvfderiv I φ x)) / 2 + V (φ x)) •
          PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
            ℝ) :=
    funext fun x ↦ by rw [scalarFieldStress, gradient]
  rw [hT]
  exact (hasDerivAt_densityIntegral_sub_inverse_flatEquiv_add_smul_mul_volumeDensity hh hK hhK
    (fun x ↦ contMDiffAt_trivial (n := 0) (hφ x)) hV).neg.congr_deriv (neg_neg _)

end ScalarField

end PseudoRiemannian

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- The volume density of the metric instance. -/
local notation "dvol" => Manifold.volumeDensity (n := k + 1) I
  (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))

/-- The action principle of the Einstein–scalar system in the metric, in every dimension and
signature, at every coupling, with no integrability at infinity: for a `C²` metric `g` with
Levi-Civita connection `∇` on a boundaryless `C³` manifold, a `C¹` field `φ` and a potential `V`
with `V(φ)` continuous, the total action
`∫ ((scal_{gₛ} - 2Λ) dvol_{gₛ} - (scal_g - 2Λ) dvol_g) + 2κ S_φ(gₛ)`, with the relative scalar
action `S_φ(G) = -∫ ((½ G⁻¹(dφ, dφ) + V(φ)) dvol_G - (½ ⟪∇φ, ∇φ⟫ + V(φ)) dvol_g)`, is stationary
at `s = 0` along every family of `C²` metrics `gₛ = g + s h` with Levi-Civita connections, for
every symmetric `C²` field `h` vanishing off a compact set, exactly when `g` solves Einstein's
equation `G + Λ g = κ T` with the scalar stress tensor `T = dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g`.
The matter variation is `hasDerivAt_scalarFieldAction`, `T` is continuous
(`contMDiff_scalarFieldStress`) and symmetric, and `action_stationary_iff` applies. -/
lemma action_stationary_scalarField_iff (hcov : cov.IsPseudoLeviCivitaConnection) (Λ κ : ℝ)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) {V : ℝ → ℝ} (hV : Continuous fun x ↦ V (φ x)) :
    (∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      IsCompact K → (∀ x ∉ K, h x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
        (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
            TangentSpace I x →L[ℝ] ℝ) +
            s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
                Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x -
              (cov.scalarCurvature x - 2 * Λ) • dvol x) +
            2 * κ * -Manifold.densityIntegral I (fun x ↦
              (2⁻¹ * mvfderiv I φ x (((gs s).pseudoInner x).inverse (mvfderiv I φ x)) + V (φ x)) •
                  Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x -
                (2⁻¹ * pseudoInner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) •
                  dvol x)) 0 0) ↔
      PseudoRiemannian.SatisfiesEinstein I M Λ κ (scalarFieldStress I φ V) :=
  hcov.action_stationary_iff Λ κ (contMDiff_scalarFieldStress hφ hV)
    (fun _ a b ↦ scalarFieldStress_apply_comm a b)
    (fun G ↦ -Manifold.densityIntegral I fun x ↦
      (2⁻¹ * mvfderiv I φ x ((G x).inverse (mvfderiv I φ x)) + V (φ x)) •
          Manifold.volumeDensity (n := k + 1) I G x -
        (2⁻¹ * pseudoInner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) • dvol x)
    fun _ hh _ _ hK hhK ↦ hasDerivAt_scalarFieldAction hφ hV (hh.of_le (by norm_num)) hK hhK

end CovariantDerivative.IsPseudoLeviCivitaConnection

namespace PseudoRiemannian

/-!
## B. The coupled Einstein–scalar system
-/

section Coupled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]

variable (I M) in
/-- The _Einstein–scalar system_, classical solutions: the metric solves Einstein's equation
`G + Λ g = κ T` with the stress tensor `T = dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g` of the field `φ`, the
field is `C²` at every point, and `V` has derivative `□φ` at `φ` there: the Klein–Gordon
equation `□φ = V'(φ)` for the metric's Levi-Civita connection, with `V'(φ)` a true derivative
at that value. This excludes the step field at its jump and the potential
`V = |·|` at its kink. The scalar equation is independent on constant components.
The zero field in flat space with `Λ = 0` and `V = id` solves Einstein's equation at every
coupling while `□φ = 0 ≠ 1 = V'(φ)`. -/
@[expose] def IsEinsteinScalarSolution (Λ κ : ℝ) (φ : M → ℝ) (V : ℝ → ℝ) : Prop :=
  PseudoRiemannian.SatisfiesEinstein I M Λ κ (scalarFieldStress I φ V) ∧
    ∀ x, ContMDiffAt I 𝓘(ℝ) 2 φ x ∧ HasDerivAt V
      (laplacian I φ x) (φ x)

omit [T2Space M] [IsManifold I 2 M] in
/-- The stress tensor of a constant field is vacuum energy: `T = -V(c) g`. -/
lemma scalarFieldStress_const (c : ℝ) (V : ℝ → ℝ) :
    scalarFieldStress I (fun _ : M ↦ c) V =
      fun x ↦ ((-V c) • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  funext x
  ext u v
  rw [scalarFieldStress_apply, gradient_const, Pi.zero_apply,
    pseudoInner_zero_left, mvfderiv_const, smul_apply, smul_apply,
    PseudoInnerProductSpace.pseudoInnerSL_apply, smul_eq_mul, zero_apply, zero_apply]
  ring

/-- Einstein's equation with the stress tensor of a constant field `φ ≡ c` is the vacuum
equation with cosmological constant `Λ + κ V(c)`. -/
lemma satisfiesEinstein_scalarFieldStress_const_iff {Λ κ : ℝ} (c : ℝ) (V : ℝ → ℝ) :
    PseudoRiemannian.SatisfiesEinstein I M Λ κ (scalarFieldStress I (fun _ ↦ c) V) ↔
      PseudoRiemannian.SatisfiesEinstein I M (Λ + κ * V c) 1 0 := by
  rw [scalarFieldStress_const]
  exact (satisfiesEinstein_smul_pseudoInnerSL_iff (κ' := 1)).trans
    (by rw [mul_neg, sub_neg_eq_add])

/-- A constant field at a critical point of the potential solves the Einstein–scalar system
when the metric solves the vacuum equation with cosmological constant `Λ + κ V(c)`: `V` has
derivative `0` at `c`. -/
lemma isEinsteinScalarSolution_const {Λ κ c : ℝ} {V : ℝ → ℝ}
    (h : PseudoRiemannian.SatisfiesEinstein I M (Λ + κ * V c) 1 0) (hc : HasDerivAt V 0 c) :
    IsEinsteinScalarSolution I M Λ κ (fun _ ↦ c) V :=
  ⟨(satisfiesEinstein_scalarFieldStress_const_iff c V).2 h, fun x ↦ ⟨contMDiffAt_const, by
    rw [laplacian, divergence_gradient_const, Pi.zero_apply]
    exact hc⟩⟩

/-- A constant field solves the Einstein–scalar system exactly at a critical point of the
potential, where its potential is a cosmological constant: `φ ≡ c` solves it iff
`G + (Λ + κ V(c)) g = 0` and `V` has derivative `0` at `c`. -/
lemma isEinsteinScalarSolution_const_iff [Nonempty M] {Λ κ : ℝ} (c : ℝ) (V : ℝ → ℝ) :
    IsEinsteinScalarSolution I M Λ κ (fun _ ↦ c) V ↔
      PseudoRiemannian.SatisfiesEinstein I M (Λ + κ * V c) 1 0 ∧ HasDerivAt V 0 c := by
  rw [IsEinsteinScalarSolution, satisfiesEinstein_scalarFieldStress_const_iff, laplacian,
    divergence_gradient_const]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ (h (Classical.arbitrary M)).2, fun h _ ↦ ⟨contMDiffAt_const, h⟩⟩

end Coupled

section KleinGordon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 2]
  {Λ κ : ℝ} {φ : M → ℝ} {V : ℝ → ℝ}

/-- For nonzero coupling the only scalar equations left after Einstein's equation
are `V'(c) = 0` on components where the field is identically `c`. In particular a
constant open region inside a nonconstant component needs no extra test. -/
lemma isEinsteinScalarSolution_iff_of_ne_zero (hκ : κ ≠ 0) (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hV : ∀ x, DifferentiableAt ℝ V (φ x)) :
    IsEinsteinScalarSolution I M Λ κ φ V ↔
      SatisfiesEinstein I M Λ κ (scalarFieldStress I φ V) ∧
        ∀ x, EqOn φ (fun _ ↦ φ x) (connectedComponent x) → HasDerivAt V 0 (φ x) := by
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (2 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num; infer_instance
  have : ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 0 :=
    ContMDiffCovariantDerivative.of_le _ (n := 2) (by norm_num) (by norm_num)
  have hm := isPseudoMetricCompatible_pseudoLeviCivitaConnection (M := M) I
  have he := hm.kleinGordon_iff_divergenceBilin_scalarFieldStress_eq_zero
      (fun x v ↦ by simp [torsion_pseudoLeviCivitaConnection_eq_zero]) hφ hV
  refine and_congr_right fun h ↦ ⟨fun hk ↦ (he.mp fun x ↦ (hk x).2.deriv.symm).2,
    fun hc x ↦ ⟨hφ x, ?_⟩⟩
  exact (hV x).hasDerivAt.congr_deriv (he.mpr ⟨h.divergenceBilin_eq_zero hκ, hc⟩ x).symm

/-- Two distinct field values suffice on a connected spacetime, even if the
differential vanishes on an open set. -/
lemma isEinsteinScalarSolution_iff_of_nonconstant [PreconnectedSpace M]
    (hκ : κ ≠ 0) (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hV : ∀ z, DifferentiableAt ℝ V (φ z))
    {x y : M} (hne : φ x ≠ φ y) :
    IsEinsteinScalarSolution I M Λ κ φ V ↔
      SatisfiesEinstein I M Λ κ (scalarFieldStress I φ V) := by
  rw [isEinsteinScalarSolution_iff_of_ne_zero hκ hφ hV]
  refine and_iff_left_of_imp fun _ z hz ↦ ?_
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hz
  exact (hne ((hz (mem_univ x)).trans (hz (mem_univ y)).symm)).elim

/-- A dense set of regular points meets every component, ruling out constant ones. -/
lemma isEinsteinScalarSolution_iff_of_dense (hκ : κ ≠ 0) (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hV : ContDiff ℝ 1 V) (hd : Dense {x | mvfderiv I φ x ≠ 0}) :
    IsEinsteinScalarSolution I M Λ κ φ V ↔
      PseudoRiemannian.SatisfiesEinstein I M Λ κ (scalarFieldStress I φ V) := by
  rw [isEinsteinScalarSolution_iff_of_ne_zero hκ hφ
    (fun z ↦ hV.differentiable one_ne_zero (φ z))]
  have := I.locallyPathConnectedSpace
  have := ChartedSpace.locallyConnectedSpace H M
  refine and_iff_left_of_imp fun _ x hx ↦ ?_
  obtain ⟨y, hy, hyx⟩ := hd.exists_mem_open isOpen_connectedComponent
    ⟨x, mem_connectedComponent⟩
  have he : φ =ᶠ[𝓝 y] fun _ ↦ φ x := by
    filter_upwards [isOpen_connectedComponent.mem_nhds hyx] with z hz using hx hz
  exact (hy (he.mvfderiv_eq.trans (mvfderiv_const _))).elim

end KleinGordon

end PseudoRiemannian
