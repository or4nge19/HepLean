/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Relativity.General.JT.FieldEquation
public import PhyslibAlpha.Relativity.General.JT.NullChart
public import PhyslibAlpha.Relativity.General.JT.PulseInvariant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The dilaton of a null pulse in de Sitter JT gravity

A null pulse `T = ρ(v) dv ⊗ dv` (`T_vv = ρ`, `T_uu = T_uv = 0`) sources the dilaton through the
equation `(□φ + φ) g - Hess φ = κ T` on `dS₂` ([CK], (4.60), `κ = g = 8πG`).

## i. Overview

Every solution is a
superposition of shocks: the charge vector `Y(v) = Y₀ + κ ∫_{v₀}^v ρ(s) n(s) ds` accumulates the
null generators `n(s) = nullCharge s`, and the dilaton is `φ(x) = η (Y(v(x)), x)`
(`pulseDilaton`). Since a shock does not source its own null line, `η (dY, x) = 0`, and the
Duhamel formula (`IsQuadricImmersion.hessian_inner_apply`) gives `Hess φ = -κ ρ dv ⊗ dv - φ g`;
the null covector `dv` is traceless, so this is the dilaton equation (`isSolutionOn_pulseDilaton`).
Only continuity of `ρ` is used: `φ` is `C²` although `Y` is only `C¹`
(`PseudoInnerProductSpace.contMDiffAt_inner_of_inner_mvfderiv_eq_zero`).

The choice of `Y₀` is the dressing, kept as data. With `Y₀ = Φ e₁` and `v₀` below the support of
`ρ`, `φ` is the retarded (past-fixed) dilaton (`pulseDilaton_dS2Null`), equal to the incoming
vacuum before the pulse; after the pulse it is the vacuum `η (Y_out, X)` of the jumped charge
`Y_out = Φ e₁ + κ Q`, `Q = ∫ ρ n` ([CK], (4.65)), whose invariant `η (Y_out)` is the post-pulse
invariant `C = (Φ + κ M₁)² - κ² M₀ M₂`, `M_j = ∫ sʲ ρ` (`η_pulseCharge_eq_postPulseInvariant`).
With `Y₀ = Φ e₁ - κ Q` it is the future-fixed dilaton, the vacuum of `Φ e₁` after the pulse, of
incoming invariant `(Φ - κ M₁)² - κ² M₀ M₂` (`η_futureFixed`). Solutions with the same source
that agree on an open set agree on the whole null patch (`isSolutionOn_nullPatch_eqOn`), which is
the uniqueness of both dressings. These statements concern the ambient vacuum, not the observer's
continuation through the pulse.

* `PseudoRiemannian.JT.nullFluxCharge n Y₀ s₀ κ ρ s`, `nullFluxDilaton n w Y₀ s₀ κ ρ`,
  `nullFluxStress w ρ`: the charge, dilaton and stress of a null flux along any null coordinate
  `w` with shock charges `n`.
* `PseudoRiemannian.JT.pulseCharge Y₀ v₀ κ ρ v`: `Y₀ + κ ∫_{v₀}^v ρ n`.
* `PseudoRiemannian.JT.pulseDilaton Y₀ v₀ κ ρ`: `x ↦ η (Y(v x), x)` on `dS₂`.
* `PseudoRiemannian.JT.pulseStress ρ`: the null stress tensor `ρ(v) dv ⊗ dv`.

## ii. Key results

* `isSolutionOn_nullFluxDilaton`: the null-flux dilaton solves the dilaton equation in any null
  direction where the shock charges are orthogonal to the point and frame the null covector.
* `isSolutionOn_pulseDilaton`: the pulse dilaton solves the dilaton equation on the null patch
  for every dressing, the instance `w = v`.
* `pulseDilaton_dS2Null`, `pulseDilaton_retarded_dS2Null`: the closed form in null coordinates.
* `pulseDilaton_of_eqOn_zero`: before the pulse the dilaton is the vacuum of `Y₀`.
* `pulseCharge_of_le`, `pulseDilaton_retarded_of_le`, `η_pulseCharge_eq_postPulseInvariant`:
  the post-pulse charge `Y₀ + κ Q` ([CK], (4.65)), the retarded post-pulse vacuum and its
  invariant `C`.
* `integral_smul_nullCharge_eq`: the total charge `∫ ρ n` of a compactly supported pulse.
* `pulseCharge_futureFixed_of_le`, `η_futureFixed`, `η_futureFixed_eq_postPulseInvariant`: the
  future-fixed dressing and its incoming invariant; `pulseDilaton_futureFixed_dS2Null`: its
  null-coordinate closed form.
* `isSolutionOn_nullPatch_eqOn`, `eqOn_pulseDilaton_retarded`: uniqueness given the vacuum on an
  open set; the retarded dilaton is determined by the incoming vacuum.
* `isSolutionOn_univ_zero_iff`, `isSolutionOn_zero_iff_existsUnique_dS2`: the vacuum dilatons on
  `dS₂`, or on a connected open subset, are `η (Y, X)` for a unique `Y` ([CK], (4.62)).
* `isSolutionOn_zero_iff_existsUnique_comp`,
  `exists_isometric_partialDiffeomorph_dS2_isSolutionOn_zero_iff`: on a surface with `R = 2` whose
  metric `g` has index one (`-g` Lorentzian, the convention of `PseudoRiemannian.IsLorentzian`) the
  vacuum dilatons are locally `η (Y, Ψ ·)` along a local isometry `Ψ` to `dS₂`
  (`exists_isometric_partialDiffeomorph_dS2_of_eventually`), `Y` unique on connected
  neighbourhoods.

## iii. Table of contents

- A. The dilaton of a null pulse in de Sitter JT gravity
- B. The dilaton of a null flux, in any null direction
- C. Closed forms and dressings
- D. Uniqueness
- E. Vacuum dilatons on a Lorentzian surface with `R = 2`

## iv. References

* [CK] W. Cui, D. K. Kolchmeyer, *A de Sitter anti-scrambling algebra*, arXiv:2607.13665, §4.3.
-/

/-!
## A. The dilaton of a null pulse in de Sitter JT gravity
-/

open QuadraticMap PseudoRiemannian CovariantDerivative MeasureTheory Set Filter Module
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian.JT

attribute [local instance] tangentPseudoInnerProductSpace

@[expose] public section

/-- The charge of a null flux along a null coordinate accumulated between `s₀` and `s`:
`Y₀ + κ ∫_{s₀}^s ρ n`, `n(s)` the charge of a unit shock on the null line at coordinate `s`. -/
noncomputable def nullFluxCharge (n : ℝ → Fin 3 → ℝ) (Y₀ : Fin 3 → ℝ) (s₀ κ : ℝ) (ρ : ℝ → ℝ)
    (s : ℝ) : Fin 3 → ℝ :=
  Y₀ + κ • ∫ t in s₀..s, ρ t • n t

/-- The dilaton of a null flux `T = ρ(w) dw ⊗ dw` along the null coordinate `w` with shock
charges `n`: `φ(x) = η (Y(w x), x)`, `Y = nullFluxCharge n Y₀ s₀ κ ρ`. It solves the dilaton
equation wherever `n(w x) ⊥ x` and `η (n(w x), dι b) = -dw(b)`
(`isSolutionOn_nullFluxDilaton`). For `w = v` and `n = nullCharge` it is `pulseDilaton`. -/
noncomputable def nullFluxDilaton (n : ℝ → Fin 3 → ℝ) (w : dS₂ → ℝ) (Y₀ : Fin 3 → ℝ) (s₀ κ : ℝ)
    (ρ : ℝ → ℝ) (x : dS₂) : ℝ :=
  associated η (nullFluxCharge n Y₀ s₀ κ ρ (w x)) x

/-- The stress tensor of a null flux along `w`, `T = ρ(w) dw ⊗ dw`. -/
noncomputable def nullFluxStress (w : dS₂ → ℝ) (ρ : ℝ → ℝ) (x : dS₂) :
    TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ :=
  ρ (w x) • (mvfderiv (𝓡 2) w x).smulRight (mvfderiv (𝓡 2) w x)

/-- The _charge vector_ of a pulse accumulated between `v₀` and `v`: `Y₀ + κ ∫_{v₀}^v ρ n`, with
`n(s) = nullCharge s` the charge of a unit shock on the line `v = s` ([CK], (4.64)). -/
noncomputable def pulseCharge (Y₀ : Fin 3 → ℝ) (v₀ κ : ℝ) (ρ : ℝ → ℝ) (v : ℝ) : Fin 3 → ℝ :=
  Y₀ + κ • ∫ s in v₀..v, ρ s • nullCharge s

/-- The dilaton of a null pulse, `φ(x) = η (Y(v x), x)` with `Y` the accumulated charge
`pulseCharge Y₀ v₀ κ ρ`. On the null patch it solves the dilaton equation with source
`κ ρ dv ⊗ dv` (`isSolutionOn_pulseDilaton`). -/
noncomputable def pulseDilaton (Y₀ : Fin 3 → ℝ) (v₀ κ : ℝ) (ρ : ℝ → ℝ) (x : dS₂) : ℝ :=
  associated η (pulseCharge Y₀ v₀ κ ρ (nullV x)) x

/-- The stress tensor of a null pulse, `T = ρ(v) dv ⊗ dv`: `T_vv = ρ`, `T_uu = T_uv = 0`. -/
noncomputable def pulseStress (ρ : ℝ → ℝ) (x : dS₂) :
    TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ :=
  ρ (nullV x) • (mvfderiv (𝓡 2) (fun y : dS₂ ↦ nullV y) x).smulRight
    (mvfderiv (𝓡 2) (fun y : dS₂ ↦ nullV y) x)

end

public section

/-!
## B. The dilaton of a null flux, in any null direction
-/

section NullFlux

variable {n : ℝ → Fin 3 → ℝ} {w : dS₂ → ℝ} {U : Set dS₂}

/-- The charge grows at the rate `κ ρ(s) n(s)` (fundamental theorem of calculus). -/
lemma hasDerivAt_nullFluxCharge (hn : Continuous n) (Y₀ : Fin 3 → ℝ) (s₀ κ : ℝ) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (s : ℝ) :
    HasDerivAt (nullFluxCharge n Y₀ s₀ κ ρ) (κ • (ρ s • n s)) s :=
  (((hρ.smul hn).integral_hasStrictDerivAt s₀ s).hasDerivAt.const_smul κ).const_add Y₀

lemma contDiff_nullFluxCharge (hn : Continuous n) (Y₀ : Fin 3 → ℝ) (s₀ κ : ℝ) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) : ContDiff ℝ 1 (nullFluxCharge n Y₀ s₀ κ ρ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_nullFluxCharge hn Y₀ s₀ κ hρ s).differentiableAt, ?_⟩
  rw [show deriv (nullFluxCharge n Y₀ s₀ κ ρ) = fun s ↦ κ • (ρ s • n s) from
    funext fun s ↦ (hasDerivAt_nullFluxCharge hn Y₀ s₀ κ hρ s).deriv]
  exact (hρ.smul hn).const_smul κ

/-- The differential of the charge along `dS₂`: `dY(b) = dw(b) κ ρ(w) n(w)`. -/
lemma mvfderiv_nullFluxCharge (hn : Continuous n) (Y₀ : Fin 3 → ℝ) (s₀ κ : ℝ) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) {y : dS₂} (hw : ContMDiffAt (𝓡 2) 𝓘(ℝ) 1 w y)
    (b : TangentSpace (𝓡 2) y) :
    mvfderiv (𝓡 2) (fun y : dS₂ ↦ nullFluxCharge n Y₀ s₀ κ ρ (w y)) y b =
      mvfderiv (𝓡 2) w y b • (κ • (ρ (w y) • n (w y))) := by
  have hg := hasDerivAt_nullFluxCharge hn Y₀ s₀ κ hρ (w y)
  have h := mvfderiv_comp_apply (g := nullFluxCharge n Y₀ s₀ κ ρ) (f := w) y
    hg.differentiableAt.mdifferentiableAt (hw.mdifferentiableAt one_ne_zero) b
  rw [mvfderiv_eq_fderiv, hg.hasFDerivAt.fderiv] at h
  exact h

/-- The charge varies along the null generator of the point, so `η (dY, x) = 0`. -/
lemma associated_η_mvfderiv_nullFluxCharge (hn : Continuous n) (Y₀ : Fin 3 → ℝ) (s₀ κ : ℝ)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) {y : dS₂} (hw : ContMDiffAt (𝓡 2) 𝓘(ℝ) 1 w y)
    (horth : associated η (n (w y)) y = 0) (b : TangentSpace (𝓡 2) y) :
    associated η (mvfderiv (𝓡 2) (fun y : dS₂ ↦ nullFluxCharge n Y₀ s₀ κ ρ (w y)) y b) y =
      0 := by
  rw [mvfderiv_nullFluxCharge hn Y₀ s₀ κ hρ hw, LinearMap.map_smul₂, LinearMap.map_smul₂,
    LinearMap.map_smul₂, horth]
  simp

/-- A null covector is traceless: `tr_g (dw ⊗ dw) = |dw|² = 0` when `dw` is represented by
`-n(w)` along `dι` and `n(w)` is null and orthogonal to the point. -/
lemma metricTrace_nullFluxStress (hnull : ∀ s, η (n s) = 0) (ρ : ℝ → ℝ) {x : dS₂}
    (horth : associated η (n (w x)) x = 0)
    (hframe : ∀ b : TangentSpace (𝓡 2) x,
      associated η (n (w x)) (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x b) =
        -mvfderiv (𝓡 2) w x b) :
    PseudoInnerProductSpace.metricTrace (nullFluxStress w ρ x) = 0 := by
  set dW := mvfderiv (𝓡 2) w x
  have hq := isQuadricImmersion_coe_pseudosphere (V := Fin 3 → ℝ) (c := 1) (n := 2)
  have hι := isIsometricImmersion_coe_pseudosphere (V := Fin 3 → ℝ) (c := 1) (n := 2)
  obtain ⟨u, hu⟩ := hq.exists_mvfderiv_eq (x := x) (w := -n (w x)) (by
    rw [pseudoInner_neg_right, inner_eq_associated_η,
      QuadraticMap.associated_isSymm ℝ η (x : Fin 3 → ℝ), horth, neg_zero])
  have hrep (b : TangentSpace (𝓡 2) x) : pseudoInner ℝ u b = dW b := by
    rw [← hι.inner_mvfderiv x u b]
    change pseudoInner ℝ (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x u)
      (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x b) = _
    rw [hu, pseudoInner_neg_left, inner_eq_associated_η, hframe, neg_neg]
  have hdu : dW u = 0 := by
    rw [← neg_eq_zero, ← hframe, hu, LinearMap.map_neg, associated_eq_self_apply, hnull,
      neg_zero]
  rw [nullFluxStress, PseudoInnerProductSpace.metricTrace_smul,
    PseudoInnerProductSpace.metricTrace_smulRight]
  change ρ (w x) * dW (PseudoInnerProductSpace.sharpL _ dW) = 0
  rw [← hrep, PseudoInnerProductSpace.pseudoInner_sharpL_right, hdu, mul_zero]

/-- The null-flux dilaton is `C²` where `w` is `C¹` near `x` and `n(w) ⊥` the point there,
although its charge is only `C¹`
(`PseudoInnerProductSpace.contMDiffAt_inner_of_inner_mvfderiv_eq_zero`). -/
lemma contMDiffAt_nullFluxDilaton (hn : Continuous n) (Y₀ : Fin 3 → ℝ) (s₀ κ : ℝ)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) {x : dS₂}
    (hw : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 2) 𝓘(ℝ) 1 w y)
    (horth : ∀ᶠ y in 𝓝 x, associated η (n (w y)) y = 0) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 (nullFluxDilaton n w Y₀ s₀ κ ρ) x := by
  have hZ : ContMDiffAt (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) 1
      (fun y : dS₂ ↦ nullFluxCharge n Y₀ s₀ κ ρ (w y)) x :=
    ((contDiff_nullFluxCharge hn Y₀ s₀ κ hρ).contMDiff.contMDiffAt).comp x hw.self_of_nhds
  exact PseudoInnerProductSpace.contMDiffAt_inner_of_inner_mvfderiv_eq_zero hZ
    (contMDiff_coe_pseudosphere x)
    ((hw.and horth).mono fun y hy b ↦
      associated_η_mvfderiv_nullFluxCharge hn Y₀ s₀ κ hρ hy.1 hy.2 b)

/-- The Hessian of the null-flux dilaton: `Hess φ = -κ ρ(w) dw ⊗ dw - φ g`, by the Duhamel
formula (`IsQuadricImmersion.hessian_inner_apply`) and the frame fact
`η (n(w), dι b) = -dw(b)`. -/
lemma hessian_nullFluxDilaton {cov : CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
    (TangentSpace (𝓡 2) : dS₂ → Type _)} (hcov : cov.IsPseudoLeviCivitaConnection)
    (hn : Continuous n) (Y₀ : Fin 3 → ℝ) (s₀ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) {x : dS₂}
    (hw : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 2) 𝓘(ℝ) 1 w y)
    (horth : ∀ᶠ y in 𝓝 x, associated η (n (w y)) y = 0)
    (hframe : ∀ b : TangentSpace (𝓡 2) x,
      associated η (n (w x)) (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x b) =
        -mvfderiv (𝓡 2) w x b)
    (a b : TangentSpace (𝓡 2) x) :
    cov.hessian (trivial (𝓡 2) dS₂ ℝ) (nullFluxDilaton n w Y₀ s₀ κ ρ) x a b =
      -(κ * nullFluxStress w ρ x a b) - nullFluxDilaton n w Y₀ s₀ κ ρ x * pseudoInner ℝ a b := by
  have hq : IsQuadricImmersion (𝓡 2) ω
      ((⟨(↑), contMDiff_coe_pseudosphere⟩ : C^1⟮(𝓡 2), dS₂; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) :
        dS₂ → Fin 3 → ℝ) 1 :=
    isQuadricImmersion_coe_pseudosphere (V := Fin 3 → ℝ) (c := 1) (n := 2)
  have hι := isIsometricImmersion_coe_pseudosphere (V := Fin 3 → ℝ) (c := 1) (n := 2)
  have h := hq.hessian_inner_apply hι hcov
    (Z := fun y : dS₂ ↦ nullFluxCharge n Y₀ s₀ κ ρ (w y)) (x := x)
    (hw.mono fun y hy ↦ (((contDiff_nullFluxCharge hn Y₀ s₀ κ hρ).contMDiff.contMDiffAt).comp y
      hy).mdifferentiableAt one_ne_zero)
    ((hw.and horth).mono fun y hy b ↦
      associated_η_mvfderiv_nullFluxCharge hn Y₀ s₀ κ hρ hy.1 hy.2 b) a b
  refine h.trans ?_
  change pseudoInner ℝ (mvfderiv (𝓡 2) (fun y : dS₂ ↦ nullFluxCharge n Y₀ s₀ κ ρ (w y)) x a)
    (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x b) - pseudoInner ℝ a b / 1 *
      pseudoInner ℝ (nullFluxCharge n Y₀ s₀ κ ρ (w x)) (x : Fin 3 → ℝ) = _
  rw [mvfderiv_nullFluxCharge hn Y₀ s₀ κ hρ hw.self_of_nhds, inner_eq_associated_η,
    LinearMap.map_smul₂, LinearMap.map_smul₂, LinearMap.map_smul₂, hframe, nullFluxStress]
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, div_one]
  rw [nullFluxDilaton, ← inner_eq_associated_η]
  ring

/-- The null-flux dilaton solves the dilaton equation
`(□φ + φ) g - Hess φ = κ ρ(w) dw ⊗ dw` on an open `U` on which `w` is `C¹`, `n(w) ⊥ x` and
`η (n(w x), dι b) = -dw(b)`, for continuous null charges `n` and density `ρ`: the source is
traceless (`metricTrace_nullFluxStress`), so in dimension two the equation is `Hess φ = -κ T - φ g`
(`hessian_nullFluxDilaton`). The retarded `v`-pulse (`isSolutionOn_pulseDilaton`) and the
reflected `u`-flux of an observer are instances. -/
lemma isSolutionOn_nullFluxDilaton {cov : CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
    (TangentSpace (𝓡 2) : dS₂ → Type _)} (hcov : cov.IsPseudoLeviCivitaConnection) (hU : IsOpen U)
    (hn : Continuous n) (hnull : ∀ s, η (n s) = 0)
    (hw : ∀ y ∈ U, ContMDiffAt (𝓡 2) 𝓘(ℝ) 1 w y)
    (horth : ∀ y ∈ U, associated η (n (w y)) y = 0)
    (hframe : ∀ y ∈ U, ∀ b : TangentSpace (𝓡 2) y,
      associated η (n (w y)) (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) y b) =
        -mvfderiv (𝓡 2) w y b)
    (Y₀ : Fin 3 → ℝ) (s₀ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    IsSolutionOn cov 1 κ (nullFluxStress w ρ) U (nullFluxDilaton n w Y₀ s₀ κ ρ) := by
  intro x hx
  have hw' : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 2) 𝓘(ℝ) 1 w y := eventually_of_mem (hU.mem_nhds hx) hw
  have ho' : ∀ᶠ y in 𝓝 x, associated η (n (w y)) y = 0 :=
    eventually_of_mem (hU.mem_nhds hx) horth
  have hφ := contMDiffAt_nullFluxDilaton hn Y₀ s₀ κ hρ hw' ho'
  refine ⟨hφ, (dilatonOperator_eq_iff_of_finrank_eq_two hcov.isPseudoMetricCompatible
    finrank_euclideanSpace_fin hφ).mpr ?_⟩
  ext a b
  rw [hessian_nullFluxDilaton hcov hn Y₀ s₀ κ hρ hw' ho' (hframe x hx)]
  simp only [sub_apply, smul_apply, smul_eq_mul, PseudoInnerProductSpace.metricTrace_smul,
    metricTrace_nullFluxStress hnull ρ (horth x hx) (hframe x hx), mul_zero, zero_sub, one_mul]
  rw [PseudoInnerProductSpace.real_pseudoInnerSL_apply]
  ring

end NullFlux

lemma continuous_nullCharge : Continuous nullCharge :=
  continuous_pi fun i ↦ by fin_cases i <;> simp [nullCharge] <;> fun_prop

/-- The charge vector grows at the rate `κ ρ(v) n(v)` (fundamental theorem of calculus). -/
lemma hasDerivAt_pulseCharge (Y₀ : Fin 3 → ℝ) (v₀ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (v : ℝ) : HasDerivAt (pulseCharge Y₀ v₀ κ ρ) (κ • (ρ v • nullCharge v)) v :=
  hasDerivAt_nullFluxCharge continuous_nullCharge Y₀ v₀ κ hρ v

lemma contDiff_pulseCharge (Y₀ : Fin 3 → ℝ) (v₀ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    ContDiff ℝ 1 (pulseCharge Y₀ v₀ κ ρ) :=
  contDiff_nullFluxCharge continuous_nullCharge Y₀ v₀ κ hρ

/-- The differential of the charge along `dS₂`: `dY(b) = dv(b) κ ρ(v) n(v)`. -/
lemma mvfderiv_pulseCharge_nullV (Y₀ : Fin 3 → ℝ) (v₀ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    {y : dS₂} (hy : y ∈ nullPatch) (b : TangentSpace (𝓡 2) y) :
    mvfderiv (𝓡 2) (fun y : dS₂ ↦ pulseCharge Y₀ v₀ κ ρ (nullV y)) y b =
      mvfderiv (𝓡 2) (fun y : dS₂ ↦ nullV y) y b • (κ • (ρ (nullV y) • nullCharge (nullV y))) :=
  mvfderiv_nullFluxCharge (w := fun y : dS₂ ↦ nullV y) continuous_nullCharge Y₀ v₀ κ hρ
    (contMDiffAt_nullV hy) b

/-- The charge varies along the null generator of the point, so `η (dY, x) = 0`: a shock does
not source its own null line. -/
lemma associated_η_mvfderiv_pulseCharge (Y₀ : Fin 3 → ℝ) (v₀ κ : ℝ) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) {y : dS₂} (hy : y ∈ nullPatch) (b : TangentSpace (𝓡 2) y) :
    associated η (mvfderiv (𝓡 2) (fun y : dS₂ ↦ pulseCharge Y₀ v₀ κ ρ (nullV y)) y b) y = 0 :=
  associated_η_mvfderiv_nullFluxCharge (w := fun y : dS₂ ↦ nullV y) continuous_nullCharge Y₀ v₀ κ
    hρ (contMDiffAt_nullV hy)
    (associated_η_nullCharge_nullV_self (mem_dS2_iff.mp y.2) hy) b

/-- The null covector `dv` is traceless: `tr_g (dv ⊗ dv) = |dv|² = 0`. The vector `u` with
`dι u = -n(v)` represents `dv`, and `η (n, n) = 0` (`η_nullCharge`). -/
lemma metricTrace_pulseStress (ρ : ℝ → ℝ) {x : dS₂} (hx : x ∈ nullPatch) :
    PseudoInnerProductSpace.metricTrace (pulseStress ρ x) = 0 :=
  metricTrace_nullFluxStress (n := nullCharge) (w := fun y : dS₂ ↦ nullV y) η_nullCharge ρ
    (associated_η_nullCharge_nullV_self (mem_dS2_iff.mp x.2) hx)
    (associated_η_nullCharge_mvfderiv hx)

/-- The pulse dilaton is `C²` on the null patch, for continuous `ρ`, although its charge
vector is only `C¹` (`PseudoInnerProductSpace.contMDiffAt_inner_of_inner_mvfderiv_eq_zero`). -/
lemma contMDiffAt_pulseDilaton (Y₀ : Fin 3 → ℝ) (v₀ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    {x : dS₂} (hx : x ∈ nullPatch) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 (pulseDilaton Y₀ v₀ κ ρ) x :=
  contMDiffAt_nullFluxDilaton (w := fun y : dS₂ ↦ nullV y) continuous_nullCharge Y₀ v₀ κ hρ
    (eventually_of_mem (isOpen_nullPatch.mem_nhds hx) fun _ hy ↦ contMDiffAt_nullV hy)
    (eventually_of_mem (isOpen_nullPatch.mem_nhds hx) fun y hy ↦
      associated_η_nullCharge_nullV_self (mem_dS2_iff.mp y.2) hy)

/-- The Hessian of the pulse dilaton on the null patch: `Hess φ = -κ ρ dv ⊗ dv - φ g`, by the
Duhamel formula (`IsQuadricImmersion.hessian_inner_apply`) and the frame fact
`η (n(v), dι b) = -dv(b)`. -/
lemma hessian_pulseDilaton {cov : CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
    (TangentSpace (𝓡 2) : dS₂ → Type _)} (hcov : cov.IsPseudoLeviCivitaConnection)
    (Y₀ : Fin 3 → ℝ) (v₀ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) {x : dS₂} (hx : x ∈ nullPatch)
    (a b : TangentSpace (𝓡 2) x) :
    cov.hessian (trivial (𝓡 2) dS₂ ℝ) (pulseDilaton Y₀ v₀ κ ρ) x a b =
      -(κ * pulseStress ρ x a b) - pulseDilaton Y₀ v₀ κ ρ x * pseudoInner ℝ a b :=
  hessian_nullFluxDilaton (w := fun y : dS₂ ↦ nullV y) hcov continuous_nullCharge Y₀ v₀ κ hρ
    (eventually_of_mem (isOpen_nullPatch.mem_nhds hx) fun _ hy ↦ contMDiffAt_nullV hy)
    (eventually_of_mem (isOpen_nullPatch.mem_nhds hx) fun y hy ↦
      associated_η_nullCharge_nullV_self (mem_dS2_iff.mp y.2) hy)
    (associated_η_nullCharge_mvfderiv hx) a b

/-- The pulse dilaton solves the dilaton equation `(□φ + φ) g - Hess φ = κ ρ dv ⊗ dv` on the
null patch of `dS₂`, for continuous `ρ` and every dressing `Y₀`, `v₀`: the source is traceless
(`metricTrace_pulseStress`), so in dimension two the
equation is `Hess φ = -κ T - φ g` (`dilatonOperator_eq_iff_of_finrank_eq_two`), which is
`hessian_pulseDilaton`. -/
lemma isSolutionOn_pulseDilaton {cov : CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
    (TangentSpace (𝓡 2) : dS₂ → Type _)} (hcov : cov.IsPseudoLeviCivitaConnection)
    (Y₀ : Fin 3 → ℝ) (v₀ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    IsSolutionOn cov 1 κ (pulseStress ρ) nullPatch (pulseDilaton Y₀ v₀ κ ρ) :=
  isSolutionOn_nullFluxDilaton (w := fun y : dS₂ ↦ nullV y) hcov isOpen_nullPatch
    continuous_nullCharge η_nullCharge
    (fun _ hy ↦ contMDiffAt_nullV hy)
    (fun y hy ↦ associated_η_nullCharge_nullV_self (mem_dS2_iff.mp y.2) hy)
    (fun _ hy b ↦ associated_η_nullCharge_mvfderiv hy b) Y₀ v₀ κ hρ

/-!
## C. Closed forms and dressings
-/

/-- `η (∫ ρ n, X) = ∫ ρ(s) η (n(s), X)`: the pairing commutes with the integral. -/
lemma associated_η_integral_smul_nullCharge {ρ : ℝ → ℝ} (hρ : Continuous ρ) (a b : ℝ)
    (X : Fin 3 → ℝ) :
    associated η (∫ s in a..b, ρ s • nullCharge s) X =
      ∫ s in a..b, ρ s * associated η (nullCharge s) X := by
  have h := (LinearMap.toContinuousLinearMap ((associated η).flip X)).intervalIntegral_comp_comm
    ((hρ.smul continuous_nullCharge).intervalIntegrable (μ := volume) a b)
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply] at h
  refine h.symm.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
  simp

/-- The pulse dilaton in null coordinates:
`φ(u, v) = η (Y₀, X) - κ ∫_{v₀}^v ρ(s) (v - s)(1 - s u) / (1 - u v) ds`, the superposition of the
Duhamel kernels of shocks (`associated_η_nullCharge_dS2Null`). -/
lemma pulseDilaton_dS2Null (Y₀ : Fin 3 → ℝ) (v₀ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    {u v : ℝ} (h : u * v < 1) :
    pulseDilaton Y₀ v₀ κ ρ ⟨dS2Null u v, dS2Null_mem h.ne⟩ = associated η Y₀ (dS2Null u v) -
      κ * ∫ s in v₀..v, ρ s * ((v - s) * (1 - s * u) / (1 - u * v)) := by
  change associated η (pulseCharge Y₀ v₀ κ ρ (nullV (dS2Null u v))) (dS2Null u v) = _
  rw [nullV_dS2Null h.ne, pulseCharge, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, associated_η_integral_smul_nullCharge hρ]
  have hk : (fun s ↦ ρ s * associated η (nullCharge s) (dS2Null u v)) =
      fun s ↦ -(ρ s * ((v - s) * (1 - s * u) / (1 - u * v))) := by
    funext s
    rw [associated_η_nullCharge_dS2Null]
    ring
  rw [hk, intervalIntegral.integral_neg]
  ring

/-- The retarded dilaton, for the incoming vacuum `φ_in = Φ (1 + u v)/(1 - u v)`
(`Y₀ = Φ e₁`): `φ = Φ (1 + u v)/(1 - u v) - κ ∫_{v₀}^v ρ(s) (v - s)(1 - s u)/(1 - u v) ds`; for `v₀`
below the support of `ρ` the lower limit may be replaced by `-∞`. -/
lemma pulseDilaton_retarded_dS2Null (Φ v₀ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) {u v : ℝ}
    (h : u * v < 1) :
    pulseDilaton (Φ • Pi.single 1 1) v₀ κ ρ ⟨dS2Null u v, dS2Null_mem h.ne⟩ =
      Φ * (1 + u * v) / (1 - u * v) -
        κ * ∫ s in v₀..v, ρ s * ((v - s) * (1 - s * u) / (1 - u * v)) := by
  rw [pulseDilaton_dS2Null _ v₀ κ hρ h, associated_η_single_dS2Null]

/-- Before the pulse the dilaton is the vacuum of `Y₀`: if `ρ` vanishes between `v₀` and
`v x`, then `φ x = η (Y₀, x)`. -/
lemma pulseDilaton_of_eqOn_zero (Y₀ : Fin 3 → ℝ) (v₀ κ : ℝ) {ρ : ℝ → ℝ} {x : dS₂}
    (hρ : ∀ s ∈ uIcc v₀ (nullV x), ρ s = 0) :
    pulseDilaton Y₀ v₀ κ ρ x = associated η Y₀ x := by
  have h0 : ∫ s in v₀..nullV x, ρ s • nullCharge s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : Fin 3 → ℝ)) fun s hs ↦ by
      simp [hρ s hs]]
    simp
  simp [pulseDilaton, pulseCharge, h0]

/-- An integral over `[v₀, v]` of a function supported in `[a, b] ⊆ (v₀, v]` is the integral over
`ℝ`. -/
lemma intervalIntegral_eq_integral_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b v₀ v : ℝ} (hf : ∀ s ∉ Icc a b, f s = 0) (h₀ : v₀ < a) (h₁ : b ≤ v) :
    ∫ s in v₀..v, f s = ∫ s, f s :=
  intervalIntegral.integral_eq_integral_of_support_subset fun s hs ↦ by
    by_contra h
    exact hs (hf s fun hs' ↦ h ⟨h₀.trans_le hs'.1, hs'.2.trans h₁⟩)

/-- The post-pulse charge ([CK], (4.65)): for `ρ` supported in `[a, b]`, `v₀ < a` and `v ≥ b`,
`Y(v) = Y₀ + κ ((M₀ + M₂)/2, M₁, (M₀ - M₂)/2)` with the moments `M_j = ∫ s^j ρ`
(`integral_smul_nullCharge`). -/
lemma pulseCharge_of_le (Y₀ : Fin 3 → ℝ) (κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    {a b v₀ v : ℝ} (hsupp : ∀ s ∉ Icc a b, ρ s = 0) (h₀ : v₀ < a) (h₁ : b ≤ v) :
    pulseCharge Y₀ v₀ κ ρ v = Y₀ + κ • ![((∫ s, ρ s) + ∫ s, s ^ 2 * ρ s) / 2, ∫ s, s * ρ s,
      ((∫ s, ρ s) - ∫ s, s ^ 2 * ρ s) / 2] := by
  have hz (g : ℝ → ℝ) : ∀ s ∉ Icc a b, g s * ρ s = 0 := fun s hs ↦ by rw [hsupp s hs, mul_zero]
  rw [pulseCharge, integral_smul_nullCharge (hρ.intervalIntegrable _ _),
    intervalIntegral_eq_integral_of_eqOn hsupp h₀ h₁,
    intervalIntegral_eq_integral_of_eqOn (hz fun s ↦ s ^ 2) h₀ h₁,
    intervalIntegral_eq_integral_of_eqOn (hz fun s ↦ s) h₀ h₁]

/-- The retarded post-pulse vacuum: after the pulse the retarded dilaton is
`((Φ + κ M₁)(1 + u v) - κ (M₀ v + M₂ u)) / (1 - u v)`, the vacuum of
`Y_out = Φ e₁ + κ ((M₀ + M₂)/2, M₁, (M₀ - M₂)/2)`. -/
lemma pulseDilaton_retarded_of_le (Φ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a b v₀ u v : ℝ}
    (hsupp : ∀ s ∉ Icc a b, ρ s = 0) (h₀ : v₀ < a) (h₁ : b ≤ v) (h : u * v < 1) :
    pulseDilaton (Φ • Pi.single 1 1) v₀ κ ρ ⟨dS2Null u v, dS2Null_mem h.ne⟩ =
      ((Φ + κ * ∫ s, s * ρ s) * (1 + u * v) -
        κ * ((∫ s, ρ s) * v + (∫ s, s ^ 2 * ρ s) * u)) / (1 - u * v) := by
  rw [pulseDilaton, nullV_dS2Null h.ne, pulseCharge_of_le _ κ hρ hsupp h₀ h₁]
  exact associated_η_postPulse_dS2Null Φ κ _ _ _ u v

/-- The invariant of the retarded post-pulse vacuum is the post-pulse invariant:
`η (Y_out) = (Φ + κ M₁)² - κ² M₀ M₂ = postPulseInvariant Φ κ ρ`. This identifies the closed formula
of `PseudoRiemannian/JT/PulseInvariant.lean` with the norm of the post-pulse charge. -/
lemma η_pulseCharge_eq_postPulseInvariant (Φ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    {a b v₀ v : ℝ} (hsupp : ∀ s ∉ Icc a b, ρ s = 0) (h₀ : v₀ < a) (h₁ : b ≤ v) :
    η (pulseCharge (Φ • Pi.single 1 1) v₀ κ ρ v) = postPulseInvariant Φ κ ρ := by
  rw [pulseCharge_of_le _ κ hρ hsupp h₀ h₁, η_postPulse, postPulseInvariant]

/-- The total charge of a pulse supported in `[a, b]`: `∫ ρ n = ((M₀ + M₂)/2, M₁, (M₀ - M₂)/2)`
(`integral_smul_nullCharge` on any interval containing the support). -/
lemma integral_smul_nullCharge_eq {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a b : ℝ}
    (hsupp : ∀ s ∉ Icc a b, ρ s = 0) :
    ∫ s, ρ s • nullCharge s = ![((∫ s, ρ s) + ∫ s, s ^ 2 * ρ s) / 2, ∫ s, s * ρ s,
      ((∫ s, ρ s) - ∫ s, s ^ 2 * ρ s) / 2] := by
  have h := pulseCharge_of_le 0 1 hρ hsupp (sub_one_lt a) le_rfl
  rw [pulseCharge, intervalIntegral_eq_integral_of_eqOn (fun s hs ↦ by simp [hsupp s hs])
    (sub_one_lt a) le_rfl] at h
  simpa using h

/-- The future-fixed dressing: with `Y₀ = Φ e₁ - κ Q`, `Q = ∫ ρ n` the
total charge, the dilaton after the pulse (`v ≥ b`) is the prescribed vacuum of `Φ e₁`. -/
lemma pulseCharge_futureFixed_of_le (Φ κ : ℝ) {ρ : ℝ → ℝ} {a b v₀ v : ℝ}
    (hsupp : ∀ s ∉ Icc a b, ρ s = 0) (h₀ : v₀ < a) (h₁ : b ≤ v) :
    pulseCharge (Φ • Pi.single 1 1 - κ • ∫ s, ρ s • nullCharge s) v₀ κ ρ v =
      Φ • Pi.single 1 1 := by
  rw [pulseCharge, intervalIntegral_eq_integral_of_eqOn (fun s hs ↦ by simp [hsupp s hs]) h₀ h₁,
    sub_add_cancel]

/-- The future-fixed dilaton in null coordinates: for `ρ` supported in
`[a, b]` and `v₀ < a`, the pulse dilaton of `Y₀ = Φ e₁ - κ Q`, `Q = ∫ ρ n`, is
`φ_ff(u, v) = Φ (1 + u v)/(1 - u v) + κ ∫_v^∞ ρ(s) (v - s)(1 - s u)/(1 - u v) ds`. The total
charge pairs to `-∫ ρ k` with the Duhamel kernel `k` (`associated_η_nullCharge_dS2Null`), and
`∫_ℝ - ∫_{v₀}^v = ∫_v^∞` on the support. -/
lemma pulseDilaton_futureFixed_dS2Null (Φ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a b v₀ u v : ℝ}
    (hsupp : ∀ s ∉ Icc a b, ρ s = 0) (h₀ : v₀ < a) (h : u * v < 1) :
    pulseDilaton (Φ • Pi.single 1 1 - κ • ∫ s, ρ s • nullCharge s) v₀ κ ρ
        ⟨dS2Null u v, dS2Null_mem h.ne⟩ =
      Φ * (1 + u * v) / (1 - u * v) +
        κ * ∫ s in Ioi v, ρ s * ((v - s) * (1 - s * u) / (1 - u * v)) := by
  set B := max b v
  set k : ℝ → ℝ := fun s ↦ ρ s * ((v - s) * (1 - s * u) / (1 - u * v))
  have hk : Continuous k := hρ.mul (by fun_prop)
  have hkz : ∀ s ∉ Icc a b, k s = 0 := fun s hs ↦ by simp [k, hsupp s hs]
  have hQ : ∫ s, ρ s • nullCharge s = ∫ s in v₀..B, ρ s • nullCharge s :=
    (intervalIntegral_eq_integral_of_eqOn (fun s hs ↦ by simp [hsupp s hs]) h₀
      (le_max_left b v)).symm
  have hη : associated η (∫ s in v₀..B, ρ s • nullCharge s) (dS2Null u v) =
      -∫ s in v₀..B, k s := by
    rw [associated_η_integral_smul_nullCharge hρ, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [k, associated_η_nullCharge_dS2Null]
    ring
  have hIoi : ∫ s in v..B, k s = ∫ s in Ioi v, k s := by
    rw [intervalIntegral.integral_of_le (le_max_right b v)]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun s hs ↦ hkz s fun h' ↦ hs.2 ⟨hs.1, h'.2.trans (le_max_left b v)⟩).symm
  rw [pulseDilaton_dS2Null _ v₀ κ hρ h, hQ, map_sub, LinearMap.sub_apply,
    associated_η_single_dS2Null, map_smul, LinearMap.smul_apply, smul_eq_mul, hη, ← hIoi,
    ← intervalIntegral.integral_interval_sub_left (hk.intervalIntegrable v₀ B)
      (hk.intervalIntegrable v₀ v)]
  simp only [k]
  ring

/-- The incoming invariant of the future-fixed dilaton: before the pulse the
future-fixed dilaton is the vacuum of `Φ e₁ - κ Q`, of invariant `(Φ - κ M₁)² - κ² M₀ M₂`, which is
`postPulseInvariant Φ (-κ) ρ`. -/
lemma η_futureFixed (Φ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a b : ℝ}
    (hsupp : ∀ s ∉ Icc a b, ρ s = 0) :
    η (Φ • Pi.single 1 1 - κ • ∫ s, ρ s • nullCharge s) =
      (Φ - κ * ∫ s, s * ρ s) ^ 2 - κ ^ 2 * (∫ s, ρ s) * ∫ s, s ^ 2 * ρ s := by
  rw [integral_smul_nullCharge_eq hρ hsupp, sub_eq_add_neg, ← neg_smul, η_postPulse]
  ring

/-- The future-fixed incoming invariant is the post-pulse invariant at coupling `-κ`:
`η (Φ e₁ - κ Q) = postPulseInvariant Φ (-κ) ρ`. -/
lemma η_futureFixed_eq_postPulseInvariant (Φ κ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a b : ℝ}
    (hsupp : ∀ s ∉ Icc a b, ρ s = 0) :
    η (Φ • Pi.single 1 1 - κ • ∫ s, ρ s • nullCharge s) = postPulseInvariant Φ (-κ) ρ := by
  rw [η_futureFixed Φ κ hρ hsupp, postPulseInvariant]
  ring

/-!
## D. Uniqueness
-/

/-- Uniqueness on the null patch: two solutions of the dilaton equation on the null patch of
`dS₂`, with the same source, that agree on a nonempty open subset of the patch agree on the whole
patch (`IsSolutionOn.eqOn_of_eqOn`; the patch is preconnected). -/
lemma isSolutionOn_nullPatch_eqOn {cov : CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
    (TangentSpace (𝓡 2) : dS₂ → Type _)} (hcov : cov.IsPseudoLeviCivitaConnection) {κ : ℝ}
    {T : Π x : dS₂, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ} {V : Set dS₂}
    (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ nullPatch) {φ ψ : dS₂ → ℝ}
    (hφ : IsSolutionOn cov 1 κ T nullPatch φ) (hψ : IsSolutionOn cov 1 κ T nullPatch ψ)
    (heq : EqOn φ ψ V) : EqOn φ ψ nullPatch := by
  have hq : IsQuadricImmersion (𝓡 2) ω
      ((⟨(↑), contMDiff_coe_pseudosphere⟩ : C^1⟮(𝓡 2), dS₂; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) :
        dS₂ → Fin 3 → ℝ) 1 :=
    isQuadricImmersion_coe_pseudosphere (V := Fin 3 → ℝ) (c := 1) (n := 2)
  have hΛ : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) / 1 = 1 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hφ' : IsSolutionOn cov (((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) / 1) κ T
      nullPatch φ := by
    rw [hΛ]
    exact hφ
  have hψ' : IsSolutionOn cov (((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) / 1) κ T
      nullPatch ψ := by
    rw [hΛ]
    exact hψ
  exact IsSolutionOn.eqOn_of_eqOn (W := Fin 3 → ℝ) isIsometricImmersion_coe_pseudosphere hq hcov
    (by rw [finrank_euclideanSpace_fin]; norm_num) isOpen_nullPatch isPreconnected_nullPatch hV
    hVne hVU hφ' hψ' heq

/-- The retarded dilaton is determined by the incoming vacuum:
a solution with the pulse source that is the incoming vacuum `η (Φ e₁, X)`
on a nonempty open set before the pulse (`v < a`) is the retarded dilaton on the whole patch. -/
lemma eqOn_pulseDilaton_retarded {cov : CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
    (TangentSpace (𝓡 2) : dS₂ → Type _)} (hcov : cov.IsPseudoLeviCivitaConnection) {Φ κ : ℝ}
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a b v₀ : ℝ} (hsupp : ∀ s ∉ Icc a b, ρ s = 0) (h₀ : v₀ < a)
    {V : Set dS₂} (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ nullPatch)
    (hVa : ∀ x ∈ V, nullV x < a) {φ : dS₂ → ℝ}
    (hφ : IsSolutionOn cov 1 κ (pulseStress ρ) nullPatch φ)
    (hin : ∀ x ∈ V, φ x = associated η (Φ • Pi.single 1 1) x) :
    EqOn φ (pulseDilaton (Φ • Pi.single 1 1) v₀ κ ρ) nullPatch :=
  isSolutionOn_nullPatch_eqOn hcov hV hVne hVU hφ
    (isSolutionOn_pulseDilaton hcov _ v₀ κ hρ) fun x hx ↦ by
      rw [hin x hx, pulseDilaton_of_eqOn_zero _ v₀ κ fun s hs ↦ hsupp s fun hs' ↦ ?_]
      have := hVa x hx
      rcases le_total v₀ (nullV x) with h | h
      · rw [uIcc_of_le h] at hs
        linarith [hs.2, hs'.1]
      · rw [uIcc_of_ge h] at hs
        linarith [hs.2, hs'.1]

/-- The vacuum dilatons of `dS₂` are `η (Y, X)` for a unique `Y` ([CK], (4.62)):
`dS₂` is connected, so this is
`isSolutionOn_zero_iff_existsUnique_inner` with `U = dS₂`. -/
lemma isSolutionOn_univ_zero_iff {cov : CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
    (TangentSpace (𝓡 2) : dS₂ → Type _)} (hcov : cov.IsPseudoLeviCivitaConnection) {κ : ℝ}
    {φ : dS₂ → ℝ} :
    IsSolutionOn cov 1 κ 0 univ φ ↔ ContMDiff (𝓡 2) 𝓘(ℝ) 2 φ ∧
      ∃! Y : Fin 3 → ℝ, ∀ x : dS₂, φ x = associated η Y x := by
  have hq : IsQuadricImmersion (𝓡 2) ω
      ((⟨(↑), contMDiff_coe_pseudosphere⟩ : C^1⟮(𝓡 2), dS₂; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) :
        dS₂ → Fin 3 → ℝ) 1 :=
    isQuadricImmersion_coe_pseudosphere (V := Fin 3 → ℝ) (c := 1) (n := 2)
  have hΛ : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) / 1 = 1 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have key := isSolutionOn_zero_iff_existsUnique_inner (W := Fin 3 → ℝ) (κ := κ) (φ := φ)
    isIsometricImmersion_coe_pseudosphere hq hcov (by rw [finrank_euclideanSpace_fin]; norm_num)
    isOpen_univ isPreconnected_univ univ_nonempty
  rw [hΛ] at key
  rw [key]
  simp only [mem_univ, forall_true_left]
  exact and_congr ⟨fun h x ↦ h x, fun h x ↦ h x⟩ Iff.rfl

/-- The vacuum dilatons on a connected open subset of `dS₂` are `η (Y, X)` for a unique `Y`
([CK], (4.62)): `isSolutionOn_zero_iff_existsUnique_inner` on `U`. -/
lemma isSolutionOn_zero_iff_existsUnique_dS2
    {cov : CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡 2) : dS₂ → Type _)} (hcov : cov.IsPseudoLeviCivitaConnection) {κ : ℝ}
    {U : Set dS₂} (hU : IsOpen U) (hU' : IsPreconnected U) (hne : U.Nonempty) {φ : dS₂ → ℝ} :
    IsSolutionOn cov 1 κ 0 U φ ↔ (∀ x ∈ U, ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 φ x) ∧
      ∃! Y : Fin 3 → ℝ, ∀ x ∈ U, φ x = associated η Y x := by
  have hq : IsQuadricImmersion (𝓡 2) ω
      ((⟨(↑), contMDiff_coe_pseudosphere⟩ : C^1⟮(𝓡 2), dS₂; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) :
        dS₂ → Fin 3 → ℝ) 1 :=
    isQuadricImmersion_coe_pseudosphere (V := Fin 3 → ℝ) (c := 1) (n := 2)
  have hΛ : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) / 1 = 1 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have key := isSolutionOn_zero_iff_existsUnique_inner (W := Fin 3 → ℝ) (κ := κ) (φ := φ)
    isIsometricImmersion_coe_pseudosphere hq hcov (by rw [finrank_euclideanSpace_fin]; norm_num)
    hU hU' hne
  rw [hΛ] at key
  exact key

end

/-!
## E. Vacuum dilatons on a Lorentzian surface with `R = 2`
-/

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

public section

/-- Vacuum dilatons through an isometry to `dS₂` are the pullbacks of `η (Y, ·)`
([CK], (4.62), on an abstract surface): for a `C^n` partial diffeomorphism `Ψ` into `dS₂`,
`2 ≤ n`, whose differential preserves the metric on its source, and a connected open `V` in its
source, the classical vacuum solutions on `V` are the `C²` functions `φ = η (Y, Ψ ·)` on `V`, for
a unique `Y`. The equation is transported by `Ψ` (`isSolutionOn_zero_comp_iff`) to `Ψ '' V`, where
`isSolutionOn_zero_iff_existsUnique_dS2` applies. -/
lemma isSolutionOn_zero_iff_existsUnique_comp
    (hcov : cov.IsPseudoLeviCivitaConnection) {n : ℕ∞ω} {Ψ : PartialDiffeomorph I (𝓡 2) M dS₂ n}
    (hn : 2 ≤ n) (hΨ : ∀ y ∈ Ψ.source, IsIsometricAt I (𝓡 2) Ψ y)
    {V : Set M} (hV : V ⊆ Ψ.source) (hVo : IsOpen V) (hV' : IsPreconnected V)
    (hne : V.Nonempty) {κ : ℝ} {φ : M → ℝ} :
    IsSolutionOn cov 1 κ 0 V φ ↔ (∀ x ∈ V, ContMDiffAt I 𝓘(ℝ) 2 φ x) ∧
      ∃! Y : Fin 3 → ℝ, ∀ x ∈ V, φ x = associated η Y (Ψ x) := by
  have hcovS := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (𝓡 2) (M := dS₂)
  set ψ : dS₂ → ℝ := φ ∘ Ψ.symm with hψ
  have hEq : EqOn φ (ψ ∘ Ψ) V := fun x hx ↦ (congrArg φ (Ψ.left_inv (hV hx))).symm
  have hW : IsOpen (Ψ '' V) := Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hVo hV
  have hW' : IsPreconnected (Ψ '' V) := hV'.image _ (Ψ.contMDiffOn.continuousOn.mono hV)
  rw [isSolutionOn_congr (cov := cov) hVo hEq,
    isSolutionOn_zero_comp_iff hcov hcovS hn hΨ hV,
    isSolutionOn_zero_iff_existsUnique_dS2 hcovS hW hW' (hne.image _)]
  simp only [forall_mem_image]
  refine and_congr (forall₂_congr fun x hx ↦ ?_) (existsUnique_congr fun Y ↦ forall₂_congr
    fun x hx ↦ by rw [show ψ (Ψ x) = φ x from (hEq hx).symm])
  rw [← Ψ.contMDiffAt_comp_iff (hV hx) hn]
  exact ⟨fun h ↦ h.congr_of_eventuallyEq (eventuallyEq_of_mem (hVo.mem_nhds hx) hEq),
    fun h ↦ h.congr_of_eventuallyEq (eventuallyEq_of_mem (hVo.mem_nhds hx) hEq).symm⟩

end

end Surface

section SurfaceRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {n : ℕ∞} [IsManifold I (n + 2) M] [cov.ContMDiffCovariantDerivative n]
  [cov.ContMDiffCovariantDerivative 1]

public section

/-- Vacuum dilatons on a surface of index one with `R = 2` ([CK], (4.62), for abstract surfaces):
near a point `p` with `scal ≡ 2` around it, there is a `C^n` isometric
partial diffeomorphism `Ψ` onto a neighbourhood of any prescribed `p' ∈ dS₂`, sending `p` to `p'`
(`exists_isometric_partialDiffeomorph_dS2_of_eventually`), along which, on every connected
open `V` in its source, the classical vacuum solutions are exactly the `C²` functions
`φ = η (Y, Ψ ·)`, with `Y` unique (`isSolutionOn_zero_iff_existsUnique_comp`). -/
lemma exists_isometric_partialDiffeomorph_dS2_isSolutionOn_zero_iff
    [letI := negMetric I M; IsLorentzian I M]
    (hdim : finrank ℝ E = 2) (hcov : cov.IsPseudoLeviCivitaConnection) (hn : 3 ≤ n) {p : M}
    (hscal : ∀ᶠ x in 𝓝 p, cov.scalarCurvature x = 2) (p' : dS₂) :
    ∃ Ψ : PartialDiffeomorph I (𝓡 2) M dS₂ n, p ∈ Ψ.source ∧ Ψ p = p' ∧
      (∀ x ∈ Ψ.source, IsIsometricAt I (𝓡 2) Ψ x) ∧
      ∀ V ⊆ Ψ.source, IsOpen V → IsPreconnected V → V.Nonempty → ∀ (κ : ℝ) (φ : M → ℝ),
        (IsSolutionOn cov 1 κ 0 V φ ↔ (∀ x ∈ V, ContMDiffAt I 𝓘(ℝ) 2 φ x) ∧
          ∃! Y : Fin 3 → ℝ, ∀ x ∈ V, φ x = associated η Y (Ψ x)) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := 3) (by norm_num)
  have : IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 2) (by norm_num)
  have hn2 : (2 : ℕ∞ω) ≤ n := le_trans (by norm_num) (WithTop.coe_le_coe.mpr hn)
  obtain ⟨Ψ, hp, hpp, hΨ⟩ := exists_isometric_partialDiffeomorph_dS2_of_eventually hdim hcov hn
    hscal p'
  exact ⟨Ψ, hp, hpp, hΨ, fun V hV hVo hV' hne κ φ ↦
    isSolutionOn_zero_iff_existsUnique_comp hcov hn2 hΨ hV hVo hV' hne⟩

end

end SurfaceRigidity

end PseudoRiemannian.JT
