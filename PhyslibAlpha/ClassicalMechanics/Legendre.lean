/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import PhyslibAlpha.ClassicalMechanics.CanonicalSymplectic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.FiberDerivative
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.VerticalBracket

/-!
# The Legendre transform between `TQ` and `T*Q`

The Legendre map of a `C^∞` Lagrangian `L : TQ → 𝕜` is its fibre derivative `𝔽L : TQ → T*Q`.

## i. Overview

The Lagrangian objects on `TQ` are pullbacks along `𝔽L` of the canonical objects on `T*Q`, with no
coordinate on `Q`: the Lagrangian two-form `Ω_L = 𝔽L^* ω`, which is closed, the one-form
`θ_L = 𝔽L^* θ` with `dθ_L = -Ω_L`, and the momentum `J_ξ = 𝔽L^* P_ξ` of a vector field `ξ` on
`Q`, where `P_ξ z = ⟨z, ξ (π z)⟩` is its phase momentum (Arnold, §20). The energy is
`E_L v = ⟨𝔽L v, v⟩ - L v` (Arnold, §15 A; McDuff–Salamon (1.1.5)), and a Lagrangian vector field
is a solution of `i(X) Ω_L = d E_L`.

The two-form `Ω_L` is nondegenerate exactly when the fibre Hessian of `L` is injective, if the
Hessian is symmetric, which is automatic over `ℝ` and `ℂ`; the Legendre condition
`Bundle.IsRegular L` gives nondegeneracy when the dual of `E` separates points. A Lagrangian field
is second order as soon as the transpose of the fibre Hessian is injective. Hamilton's equations
along a curve transfer across `𝔽L` both ways (McDuff–Salamon, Lemma 1.1.3; Arnold, §15 A): from
`T*Q` to `TQ` always, and back where `T𝔽L` is surjective along the curve, which the Legendre
condition supplies.

* `legendreMap L hL`: the Legendre map `𝔽L : TQ → T*Q`, as a `C^∞` map.
* `lagrangianTwoForm L hL`, `lagrangianOneForm L hL`: `Ω_L = 𝔽L^* ω` and `θ_L = 𝔽L^* θ`.
* `energyFun L`, `energy L hL`: the energy `E_L`, as a function and as a `0`-form.
* `IsSecondOrder X`: the base component of `X v` is `v`.
* `IsLagrangianField L hL X`: `i(X) Ω_L = d E_L`.
* `phaseMomentum ξ`: `P_ξ z = ⟨z, ξ (π z)⟩` on `T*Q`; `momentum L hL ξ`: `J_ξ = 𝔽L^* P_ξ`.

**Implementation notes**

The bound `hp : minSmoothness 𝕜 2 ≤ ∞`, that is `IsRCLikeNormedField 𝕜`, is asked by the
statements that commute `d` with `𝔽L^*`, which needs the second derivative of the chart
representative of `𝔽L` to be symmetric; `T*Q` itself needs no such bound because `ω` has a
constant chart representative. Over every field, `dθ_L = -Ω_L` holds for `L` of class
`minSmoothness 𝕜 ∞` (`extDerivₗ_lagrangianOneForm`). Some hypothesis on the fibre Hessian is
needed for nondegeneracy: `Ω_0` is degenerate (`not_isNondegenerate_lagrangianTwoForm_zero`).
Without symmetry, injectivity of the Hessian and of its transpose are independent conditions, so
the iff is stated for a symmetric Hessian. The Lagrangian is autonomous; Arnold and McDuff–Salamon
allow `L(t, q, q̇)`.

Arnold and McDuff–Salamon work in coordinates on finite-dimensional real manifolds; here the
field is any nontrivially normed field, corners are allowed, and no completeness or finite
dimension is asked.

## ii. Key results

* `extDerivₗ_lagrangianTwoForm`: `Ω_L` is closed; `extDerivₗ_lagrangianOneForm`: `dθ_L = -Ω_L`.
* `mfderiv_phaseMomentumFun_apply`: `d P_ξ z (a, β) = β (ξ q) + z ((T ξ a)_fib)`
  (McDuff–Salamon, Exercise 3.1.21 (ii)).
* `DifferentialForm.IsNondegenerate.injective_fiberHessianIn`,
  `isNondegenerate_lagrangianTwoForm_of_forall`, `isNondegenerate_lagrangianTwoForm_iff`,
  `isNondegenerate_lagrangianTwoForm_of_isRegular`: nondegeneracy of `Ω_L` against the fibre
  Hessian.
* `isSymplectic_lagrangianTwoForm_iff`: `Ω_L` is symplectic iff the fibre Hessian is injective.
* `IsLagrangianField.isSecondOrder`: a Lagrangian field is second order.
* `isHamiltonianCurve_lagrangianTwoForm_of_canonicalTwoForm`,
  `isHamiltonianCurve_canonicalTwoForm_of_lagrangianTwoForm_of_isRegular`: Hamilton's equations
  along a curve, from `T*Q` to `TQ` and back.

## iii. Table of contents

- A. The Legendre transform between `TQ` and `T*Q`

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer (1989), §15
  and §20.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd edition, Oxford University
  Press (2017), (1.1.2), (1.1.5), Lemma 1.1.3, Remark 1.1.4 and Exercise 3.1.21.
* S. Lang, *Differential and Riemannian Manifolds*, Springer (1995), IV §3 and V §7.
* D. J. Saunders, *The Geometry of Jet Bundles*, Cambridge University Press (1989), Exercises
  1.4.4 and 4.7.3.
-/

/-!
## A. The Legendre transform between `TQ` and `T*Q`
-/

@[expose] public section

open Bundle Set
open scoped Manifold ContDiff Topology
open ContinuousAlternatingMap

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (Q : Type*) [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I (minSmoothness 𝕜 ∞) Q]

/-- `TQ` carries the regularity `d` asks for, by the same case split as `T*Q`
(`instIsManifoldMinSmoothnessTwoCotangentBundle`). -/
instance instIsManifoldMinSmoothnessTwoTangentBundle :
    IsManifold (I.prod 𝓘(𝕜, E)) (minSmoothness 𝕜 2) (TangentBundle I Q) := by
  by_cases h : IsRCLikeNormedField 𝕜
  · have := h
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  · have hω : ∀ m : ℕ∞ω, minSmoothness 𝕜 m = ω := minSmoothness_of_not_isRCLikeNormedField h
    have : IsManifold I ω Q := by rw [← hω ∞]; exact ‹IsManifold I (minSmoothness 𝕜 ∞) Q›
    rw [hω 2]
    infer_instance

section Objects

/-- The _Legendre map_ `𝔽L : TQ → T*Q` of a `C^∞` Lagrangian, as a `C^∞` map:
`Bundle.contMDiff_fiberDerivMap` at `n = ∞` (`∞ + 1 = ∞`). The Lagrangian is autonomous; Arnold
(§15 A) and McDuff–Salamon (1.1.2) allow `L(t, q, q̇)`. -/
def legendreMap (L : TangentBundle I Q → 𝕜) (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L) :
    C^∞⟮I.prod 𝓘(𝕜, E), TangentBundle I Q; I.prod 𝓘(𝕜, E →L[𝕜] 𝕜), CotangentBundle I Q⟯ :=
  ⟨Bundle.fiberDerivMap L, Bundle.contMDiff_fiberDerivMap (n := ∞) (hL.of_le (by simp))⟩

lemma legendreMap_apply (L : TangentBundle I Q → 𝕜) (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L)
    (v : TangentBundle I Q) : legendreMap I Q L hL v = Bundle.fiberDerivMap L v :=
  rfl

/-- The _Lagrangian two-form_ `Ω_L := 𝔽L^* ω`: the linear pullback of the canonical form
(Saunders, Exercise 4.7.3, in the time-dependent setting). -/
def lagrangianTwoForm (L : TangentBundle I Q → 𝕜) (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L) :
    DifferentialForm (M := TangentBundle I Q) (I.prod 𝓘(𝕜, E)) 𝕜 2 ∞ :=
  DifferentialForm.pullbackₗ le_rfl (by simp) (legendreMap I Q L hL) (canonicalTwoForm I Q)

/-- `Ω_L(u, w) = ⟨(T𝔽L w)_fib, (T𝔽L u)_base⟩ - ⟨(T𝔽L u)_fib, (T𝔽L w)_base⟩`
(`canonicalTwoForm_apply` through `T𝔽L`). -/
lemma lagrangianTwoForm_apply (L : TangentBundle I Q → 𝕜)
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L) (v : TangentBundle I Q) (u w : E × E) :
    lagrangianTwoForm I Q L hL v ![u, w] =
      (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v w).2
          (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v u).1 -
        (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v u).2
          (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v w).1 := by
  refine Eq.trans ?_ (canonicalTwoForm_apply I Q (Bundle.fiberDerivMap L v)
    (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v u)
    (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v w))
  exact congrArg (canonicalTwoForm I Q (Bundle.fiberDerivMap L v))
    (funext fun i ↦ by fin_cases i <;> rfl)

/-- `Ω_L` is closed: `d ∘ 𝔽L^* = 𝔽L^* ∘ d` and `dω = 0`. The bound `minSmoothness 𝕜 2 ≤ ∞`
(`IsRCLikeNormedField 𝕜`) is the `hp` of `extDerivₗ_comp_pullbackₗ`. -/
lemma extDerivₗ_lagrangianTwoForm (hp : minSmoothness 𝕜 2 ≤ ∞) (L : TangentBundle I Q → 𝕜)
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L) :
    DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le
        (lagrangianTwoForm I Q L hL) = 0 := by
  have h := LinearMap.congr_fun (DifferentialForm.extDerivₗ_comp_pullbackₗ (F := 𝕜) (k := 2)
    (hmn := ENat.coe_top_add_one.le) (hn := le_rfl) (hnp := ENat.coe_top_add_one.le) hp
        (legendreMap I Q L hL)) (canonicalTwoForm I Q)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, extDerivₗ_canonicalTwoForm I Q,
    _root_.map_zero] at h
  exact h

/-- The _Lagrangian one-form_ `θ_L := 𝔽L^* θ`: the linear pullback of the tautological form
(Lang, V §7; the Cartan one-form `∂L/∂q̇ dq` of the autonomous case). -/
def lagrangianOneForm (L : TangentBundle I Q → 𝕜) (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L) :
    DifferentialForm (M := TangentBundle I Q) (I.prod 𝓘(𝕜, E)) 𝕜 1 ∞ :=
  DifferentialForm.pullbackₗ le_rfl (by simp) (legendreMap I Q L hL) (tautologicalForm I Q)

/-- `θ_L v (u) = 𝔽L v (u_base)`: `T π ∘ T 𝔽L = T π` on the base block. -/
lemma lagrangianOneForm_apply (L : TangentBundle I Q → 𝕜)
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L) (v : TangentBundle I Q) (u : E × E) :
    lagrangianOneForm I Q L hL v ![u] = Bundle.fiberDeriv L v u.1 :=
  congrArg (Bundle.fiberDeriv L v)
    ((DFunLike.congr_fun (Bundle.mfderiv_proj (IB := I) (F := E →L[𝕜] 𝕜)
      (E := fun x : Q ↦ TangentSpace I x →L[𝕜] Trivial Q 𝕜 x) (Bundle.fiberDerivMap L v))
      (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v u)).trans
      (Bundle.fst_mfderiv_fiberDerivMap_apply L
        (Bundle.mdifferentiableAt_fiberDerivMap (n := ∞) (hL.of_le (by simp)) (by simp) v) u))

/-- `dθ_L = -Ω_L`: `d ∘ 𝔽L^* = 𝔽L^* ∘ d` and `ω = -dθ`, over every field, for `L` of the class
`minSmoothness 𝕜 ∞` of `Q` (`C^∞` over `ℝ` or `ℂ`, analytic otherwise): `𝔽L` is then of that class,
and `minSmoothness 𝕜 2 ≤ minSmoothness 𝕜 ∞` is the `hp` of `extDerivₗ_comp_pullbackₗ`. The forms
are the `C^∞` ones. -/
lemma extDerivₗ_lagrangianOneForm (L : TangentBundle I Q → 𝕜)
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (minSmoothness 𝕜 ∞) L) :
    DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le
        (lagrangianOneForm I Q L (hL.of_le le_minSmoothness)) =
      -lagrangianTwoForm I Q L (hL.of_le le_minSmoothness) :=
  (LinearMap.congr_fun (DifferentialForm.extDerivₗ_comp_pullbackₗ (F := 𝕜) (k := 1)
    (hmn := ENat.coe_top_add_one.le) (hn := le_rfl)
        (hnp := ENat.coe_top_add_one.le.trans le_minSmoothness)
    (minSmoothness_monotone (WithTop.coe_le_coe.2 le_top))
    ⟨Bundle.fiberDerivMap L, Bundle.contMDiff_fiberDerivMap (hL.of_le
      ((minSmoothness_add (𝕜 := 𝕜)).symm.trans_le
          (minSmoothness_monotone ENat.coe_top_add_one.le)))⟩)
    (tautologicalForm I Q)).trans
    (by rw [LinearMap.comp_apply, lagrangianTwoForm, canonicalTwoForm, map_neg, neg_neg]; rfl)

/-- `dθ_L = -Ω_L` for a `C^∞` `L` over `ℝ` or `ℂ`: `minSmoothness 𝕜 2 ≤ ∞` is
`IsRCLikeNormedField 𝕜`, where `minSmoothness 𝕜 ∞ = ∞` (`extDerivₗ_lagrangianOneForm`). -/
lemma extDerivₗ_lagrangianOneForm_of_minSmoothness_le (hp : minSmoothness 𝕜 2 ≤ ∞)
    (L : TangentBundle I Q → 𝕜) (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L) :
    DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le
        (lagrangianOneForm I Q L hL) =
      -lagrangianTwoForm I Q L hL :=
  extDerivₗ_lagrangianOneForm I Q L (hL.of_le (minSmoothness_infty_le_iff.2
      ⟨ENat.coe_top_add_one.le, hp⟩))

/-- The _energy_ `E_L v = ⟨𝔽L v, v⟩ - L v` (Arnold, §15 A, `H = p q̇ - L`;
McDuff–Salamon (1.1.5)). -/
def energyFun (L : TangentBundle I Q → 𝕜) (v : TangentBundle I Q) : 𝕜 :=
  Bundle.fiberDeriv L v v.2 - L v

/-- `C^{n+1}` `L` makes the pairing `v ↦ 𝔽L v (v_fib)` `C^n`: `ContMDiff.clm_bundle_apply` on the
`C^n` bundle map `𝔽L` and the identity. -/
lemma contMDiff_fiberDeriv_apply_self {n : ℕ∞ω} {L : TangentBundle I Q → 𝕜}
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (n + 1) L) :
    ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) n
      (fun v : TangentBundle I Q ↦ Bundle.fiberDeriv L v v.2) := fun v₀ ↦
  (Bundle.contMDiffAt_totalSpace_iff.1 (ContMDiff.clm_bundle_apply (F₁ := E)
    (E₁ := (TangentSpace I : Q → Type _)) (F₂ := 𝕜) (E₂ := Trivial Q 𝕜)
    (b := fun v : TangentBundle I Q ↦ v.proj)
    (ϕ := fun v : TangentBundle I Q ↦ Bundle.fiberDeriv L v)
    (v := fun v : TangentBundle I Q ↦ v.2) (Bundle.contMDiff_fiberDerivMap hL) contMDiff_id v₀)).2

/-- `C^{n+1}` `L` gives `C^n` energy: the pairing `contMDiff_fiberDeriv_apply_self` minus `L`. -/
lemma contMDiff_energyFun {n : ℕ∞ω} {L : TangentBundle I Q → 𝕜}
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (n + 1) L) :
    ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) n (energyFun I Q L) :=
  (contMDiff_fiberDeriv_apply_self I Q hL).sub (hL.of_le le_self_add)

/-- The energy as a `0`-form, the shape `IsHamiltonian` consumes; its smoothness is
`contMDiff_energyFun` at `∞`. -/
def energy (L : TangentBundle I Q → 𝕜) (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L) :
    DifferentialForm (M := TangentBundle I Q) (I.prod 𝓘(𝕜, E)) 𝕜 0 ∞ :=
  (DifferentialForm.zeroFormEquiv (I.prod 𝓘(𝕜, E)) 𝕜).symm
    ⟨energyFun I Q L, contMDiff_energyFun I Q (n := ∞) (hL.of_le (by simp))⟩

/-- A _second-order_ vector field on `TQ` (Lang, IV §3, `π_* ∘ F = id`; Saunders,
Exercise 1.4.4): the base component of `X v` is `v` itself, spelled through `mfderiv π`. -/
def IsSecondOrder
    (X : Cₛ^∞⟮I.prod 𝓘(𝕜, E); E × E,
      (TangentSpace (I.prod 𝓘(𝕜, E)) : TangentBundle I Q → Type _)⟯) : Prop :=
  ∀ v : TangentBundle I Q, mfderiv (I.prod 𝓘(𝕜, E)) I (π E (TangentSpace I)) v (X v) = v.2

/-- A _Lagrangian vector field_, as a relation: `i(X) Ω_L = d E_L`, that is
`DifferentialForm.IsHamiltonian` at `(Ω_L, E_L)` (Saunders, Exercise 4.7.3, `X_L ⌟ ω_L = 0` in the
time-dependent setting). -/
def IsLagrangianField (L : TangentBundle I Q → 𝕜) (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L)
    (X : Cₛ^∞⟮I.prod 𝓘(𝕜, E); E × E,
      (TangentSpace (I.prod 𝓘(𝕜, E)) : TangentBundle I Q → Type _)⟯) : Prop :=
  DifferentialForm.IsHamiltonian (I.prod 𝓘(𝕜, E)) (by simp) (lagrangianTwoForm I Q L hL) X
    (energy I Q L hL)

/-- `P_ξ z = z (ξ (π z))` is `C^∞` on `T*Q`: `ContMDiff.clm_bundle_apply` on the identity of the
hom bundle and `ξ ∘ π`. -/
lemma contMDiff_phaseMomentumFun (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    ContMDiff (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝓘(𝕜) ∞
      (fun z : CotangentBundle I Q ↦ z.2 (ξ z.proj)) := by
  have hpair := ContMDiff.clm_bundle_apply (F₁ := E) (E₁ := (TangentSpace I : Q → Type _))
    (F₂ := 𝕜) (E₂ := Trivial Q 𝕜) (b := fun z : CotangentBundle I Q ↦ z.proj)
    (ϕ := fun z : CotangentBundle I Q ↦ z.2) (v := fun z : CotangentBundle I Q ↦ ξ z.proj)
    contMDiff_id (ξ.contMDiff.comp
      (Bundle.contMDiff_proj (E := fun x : Q ↦ TangentSpace I x →L[𝕜] Trivial Q 𝕜 x)))
  exact fun z₀ ↦ (Bundle.contMDiffAt_totalSpace_iff.1 (hpair z₀)).2

variable {I Q} in
/-- A covector is read in the chart at itself as `(φ_q q, z)`: the frame at `q`, read at `q`, is
the identity (`TangentBundle.symmL_trivializationAt_self`). -/
lemma extChartAt_cotangentBundle_self (z : CotangentBundle I Q) :
    extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z z =
      ((extChartAt I z.proj z.proj, @id (E →L[𝕜] 𝕜) z.2) : E × (E →L[𝕜] 𝕜)) :=
  Prod.ext (by rw [FiberBundle.extChartAt]; simp)
    ((extChartAt_totalSpace_apply_snd (IB := I) z z).trans
      ((Bundle.hom_trivializationAt_trivial_snd z.proj z.proj z.2).trans
        (by rw [TangentBundle.symmL_trivializationAt_self]; rfl)))

variable {I Q} in
/-- `P_ξ` in the chart at `z`: over the chart domain it pairs the fibre coordinate with the
fibre coordinate of `ξ` read in the chart at `π z`. No regularity of `ξ`. -/
lemma writtenInExtChartAt_phaseMomentumFun (ξ : Π q : Q, TangentSpace I q)
    (z : CotangentBundle I Q) {p : E × (E →L[𝕜] 𝕜)} (hp : p.1 ∈ (extChartAt I z.proj).target) :
    writtenInExtChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝓘(𝕜) z
        (fun z : CotangentBundle I Q ↦ z.2 (ξ z.proj)) p =
      p.2 ((writtenInExtChartAt I (I.prod 𝓘(𝕜, E)) z.proj
        (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) p.1).2) := by
  obtain ⟨y, β⟩ := p
  have hs : (extChartAt I z.proj).symm y ∈ (chartAt H z.proj).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I z.proj).map_target hp
  have hb : (extChartAt I z.proj).symm y ∈ (trivializationAt (E →L[𝕜] 𝕜)
      (fun x : Q ↦ TangentSpace I x →L[𝕜] Trivial Q 𝕜 x) z.proj).baseSet := by
    rw [hom_trivializationAt_baseSet]
    simpa using hs
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq]
  rw [extChartAt_totalSpace_symm_apply z hb β, extChartAt_totalSpace_apply_snd]
  refine (Bundle.hom_trivializationAt_trivial_snd_apply_snd z.proj
    (by rw [TangentBundle.trivializationAt_baseSet]; exact hs) _ _).symm.trans ?_
  rw [Trivialization.apply_mk_symm _ hb]

/-- The derivative of the phase momentum (McDuff–Salamon, Exercise 3.1.21 (ii)):
`d P_ξ z (a, β) = β (ξ q) + z ((T ξ a)_fib)` with `q = π z`, the fibre block of `T ξ` read in the
chart at `q`. Over any nontrivially normed field, corners included: in the chart at `z` it is the
derivative of the pairing `writtenInExtChartAt_phaseMomentumFun`. -/
lemma mfderiv_phaseMomentumFun_apply (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯)
    (z : CotangentBundle I Q) (w : E × (E →L[𝕜] 𝕜)) :
    mfderiv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝓘(𝕜) (fun z : CotangentBundle I Q ↦ z.2 (ξ z.proj)) z w =
      w.2 (ξ z.proj) + z.2 ((mfderiv I (I.prod 𝓘(𝕜, E))
        (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) z.proj w.1 : E × E).2) := by
  obtain ⟨q, φ⟩ := z
  have hξ : MDifferentiableAt I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) q :=
    (ξ.contMDiff q).mdifferentiableAt (by simp)
  have hy : extChartAt I q q ∈ range I :=
    extChartAt_target_subset_range q (mem_extChartAt_target q)
  rw [(contMDiff_phaseMomentumFun I Q ξ ⟨q, φ⟩).mdifferentiableAt (by simp) |>.mfderiv,
    hξ.mfderiv, (by rw [ModelWithCorners.range_prod]; simp :
      range (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) = range I ×ˢ univ), extChartAt_cotangentBundle_self,
    Filter.EventuallyEq.fderivWithin_eq_of_mem (Filter.eventually_of_mem
      (nhdsWithin_prod (extChartAt_target_mem_nhdsWithin q) Filter.univ_mem)
      fun p hp ↦ writtenInExtChartAt_phaseMomentumFun ξ ⟨q, φ⟩ hp.1) ⟨hy, mem_univ _⟩]
  refine (congrArg (fun T : E × (E →L[𝕜] 𝕜) →L[𝕜] 𝕜 ↦ T w)
    ((hasFDerivWithinAt_snd.clm_apply ((hasFDerivAt_snd.comp_hasFDerivWithinAt _
      hξ.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt).comp
        ((extChartAt I q q, @id (E →L[𝕜] 𝕜) φ) : E × (E →L[𝕜] 𝕜)) hasFDerivWithinAt_fst
        (mapsTo_fst_prod (s := range I) (t := (univ : Set (E →L[𝕜] 𝕜)))))).fderivWithin
      ((I.uniqueDiffOn.prod uniqueDiffOn_univ) _ ⟨hy, mem_univ _⟩))).trans ?_
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply]
  rw [add_comm]
  congr 1
  exact congrArg w.2 ((congrArg (fun x ↦ (extChartAt (I.prod 𝓘(𝕜, E))
    (⟨q, ξ q⟩ : TangentBundle I Q) ⟨x, ξ x⟩).2) (extChartAt_to_inv q)).trans
    ((extChartAt_totalSpace_apply_snd _ _).trans (TangentBundle.trivializationAt_self_snd _)))

/-- The _phase momentum_ `P_ξ z = ⟨z, ξ (π z)⟩` of a vector field `ξ` on `Q`, a `0`-form on `T*Q`
(Arnold, §20: the momentum of a one-parameter group). -/
def phaseMomentum (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    DifferentialForm (M := CotangentBundle I Q) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝕜 0 ∞ :=
  (DifferentialForm.zeroFormEquiv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝕜).symm
    ⟨fun z ↦ z.2 (ξ z.proj), contMDiff_phaseMomentumFun I Q ξ⟩

/-- The _Lagrangian momentum_ `J_ξ = 𝔽L^* P_ξ` of a vector field `ξ` on `Q`. -/
def momentum (L : TangentBundle I Q → 𝕜) (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    DifferentialForm (M := TangentBundle I Q) (I.prod 𝓘(𝕜, E)) 𝕜 0 ∞ :=
  DifferentialForm.pullbackₗ le_rfl (by simp) (legendreMap I Q L hL) (phaseMomentum I Q ξ)

/-- `J_ξ v = ⟨𝔽L v, ξ (π v)⟩`, by `rfl`. -/
lemma momentum_apply (L : TangentBundle I Q → 𝕜) (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (v : TangentBundle I Q) :
    momentum I Q L hL ξ v ![] = Bundle.fiberDeriv L v (ξ v.proj) :=
  rfl

end Objects

section Nondegeneracy

variable (L : TangentBundle I Q → 𝕜) (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L)

/-- `Ω_L(u, (0, b)) = Hess_v L (b, u_base)`: the vertical block and the base block of `T𝔽L`. -/
lemma lagrangianTwoForm_apply_inr (v : TangentBundle I Q) (u : E × E) (b : E) :
    lagrangianTwoForm I Q L hL v ![u, ((0 : E), b)] =
      Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v b u.1 := by
  have h2 : (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v
      ((0 : E), b)).2 = Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v b :=
    congrArg Prod.snd (Bundle.mfderiv_fiberDerivMap_inr_apply L
      (Bundle.mdifferentiableAt_fiberDerivMap (n := ∞) (hL.of_le (by simp)) (by simp) v) b)
  have h1 : (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v
      ((0 : E), b)).1 = 0 :=
    congrArg Prod.fst (Bundle.mfderiv_fiberDerivMap_inr_apply L
      (Bundle.mdifferentiableAt_fiberDerivMap (n := ∞) (hL.of_le (by simp)) (by simp) v) b)
  rw [lagrangianTwoForm_apply, h2, h1, Bundle.fst_mfderiv_fiberDerivMap_apply L
    (Bundle.mdifferentiableAt_fiberDerivMap (n := ∞) (hL.of_le (by simp)) (by simp) v) u,
    _root_.map_zero, sub_zero]

/-- `Ω_L((0, b), w) = -Hess_v L (b, w_base)`. -/
lemma lagrangianTwoForm_inr_apply (v : TangentBundle I Q) (b : E) (w : E × E) :
    lagrangianTwoForm I Q L hL v ![((0 : E), b), w] =
      -Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v b w.1 := by
  have h2 : (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v
      ((0 : E), b)).2 = Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v b :=
    congrArg Prod.snd (Bundle.mfderiv_fiberDerivMap_inr_apply L
      (Bundle.mdifferentiableAt_fiberDerivMap (n := ∞) (hL.of_le (by simp)) (by simp) v) b)
  have h1 : (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v
      ((0 : E), b)).1 = 0 :=
    congrArg Prod.fst (Bundle.mfderiv_fiberDerivMap_inr_apply L
      (Bundle.mdifferentiableAt_fiberDerivMap (n := ∞) (hL.of_le (by simp)) (by simp) v) b)
  rw [lagrangianTwoForm_apply, h2, h1, Bundle.fst_mfderiv_fiberDerivMap_apply L
    (Bundle.mdifferentiableAt_fiberDerivMap (n := ∞) (hL.of_le (by simp)) (by simp) v) w,
    _root_.map_zero, zero_sub]

variable {L hL}

/-- Nondegenerate `Ω_L` forces an injective fibre Hessian: a vertical vector `(0, b)`
with `Hess b = 0` is annihilated by `Ω_L`. -/
lemma DifferentialForm.IsNondegenerate.injective_fiberHessianIn
    (hnd : DifferentialForm.IsNondegenerate (I.prod 𝓘(𝕜, E)) (lagrangianTwoForm I Q L hL))
    (v : TangentBundle I Q) : Function.Injective
      (Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have h0 : (((0 : E), b) : TangentSpace (I.prod 𝓘(𝕜, E)) v) = 0 :=
    hnd v ((0 : E), b) fun w ↦ by
      rw [lagrangianTwoForm_inr_apply I Q L hL v b w, hb]
      simp
  exact (congrArg Prod.snd h0 : b = 0)

/-- An injective Hessian with injective transpose gives nondegenerate `Ω_L`:
test `(a, b)` against the verticals `(0, b')` to kill `a`, then `(0, b)` against `(a', 0)` to kill
`b`. The cross block `∂_q 𝔽L` is never computed. -/
lemma isNondegenerate_lagrangianTwoForm_of_forall
    (h : ∀ v : TangentBundle I Q,
      Function.Injective (Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v) ∧
      ∀ a : E, (∀ b : E,
        Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v b a = 0) → a = 0) :
    DifferentialForm.IsNondegenerate (I.prod 𝓘(𝕜, E)) (lagrangianTwoForm I Q L hL) := by
  intro v u hu
  obtain ⟨a, b⟩ := u
  have ha : a = 0 := (h v).2 a fun b' ↦
    (lagrangianTwoForm_apply_inr I Q L hL v (a, b) b').symm.trans (hu ((0 : E), b'))
  subst ha
  have hb : b = 0 := by
    refine (h v).1 (ContinuousLinearMap.ext fun a' ↦ ?_)
    rw [_root_.map_zero, zero_apply]
    exact neg_eq_zero.1
      ((lagrangianTwoForm_inr_apply I Q L hL v b (a', (0 : E))).symm.trans (hu (a', (0 : E))))
  rw [hb]
  rfl

/-- The Legendre condition gives a nondegenerate `Ω_L` when the dual of `E` separates
points: an invertible Hessian is injective and surjective onto `E^*`, so the transpose clause
`∀ a, (∀ b, Hess b a = 0) → a = 0` is `∀ φ ∈ E^*, φ a = 0 → a = 0`, i.e. `SeparatingDual 𝕜 E`,
an instance over `RCLike`. -/
lemma isNondegenerate_lagrangianTwoForm_of_isRegular [SeparatingDual 𝕜 E]
    (hreg : Bundle.IsRegular L) :
    DifferentialForm.IsNondegenerate (I.prod 𝓘(𝕜, E)) (lagrangianTwoForm I Q L hL) := by
  refine isNondegenerate_lagrangianTwoForm_of_forall I Q fun v ↦
    ⟨(hreg v).injective, fun a ha ↦ ?_⟩
  by_contra ha0
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) ha0
  obtain ⟨b, hb⟩ := (hreg v).surjective φ
  exact hφ (hb ▸ ha b)

/-- With a symmetric Hessian the two clauses are one: `Ω_L` is nondegenerate iff the
fibre Hessian is injective at every point. Without symmetry the clauses are independent at the
bilinear level, so the iff is stated for a symmetric Hessian. -/
lemma isNondegenerate_lagrangianTwoForm_iff_of_symm
    (hsymm : ∀ (v : TangentBundle I Q) (a b : E),
      Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v a b =
        Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v b a) :
    DifferentialForm.IsNondegenerate (I.prod 𝓘(𝕜, E)) (lagrangianTwoForm I Q L hL) ↔
      ∀ v : TangentBundle I Q, Function.Injective
        (Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v) :=
  ⟨fun h v ↦ h.injective_fiberHessianIn I Q v, fun h ↦
    isNondegenerate_lagrangianTwoForm_of_forall I Q fun v ↦ ⟨h v, fun a ha ↦
      h v (ContinuousLinearMap.ext fun b ↦ by
        rw [_root_.map_zero, zero_apply, hsymm]
        exact ha b)⟩⟩

/-- Symmetry of the fibre Hessian from `C^n` regularity of `L` along the fibre at
`minSmoothness 𝕜 2 ≤ n` (`ContDiffAt.isSymmSndFDerivAt`): the tangent-bundle Hessian is the plain
second `fderiv` (`fiberHessianIn_tangentBundle`). -/
lemma fiberHessianIn_symm (v : TangentBundle I Q) {n : ℕ∞ω}
    (hLv : ContDiffAt 𝕜 n (fun u : E ↦ L ⟨v.proj, u⟩) v.2) (hn : minSmoothness 𝕜 2 ≤ n) (a b : E) :
    Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v a b =
      Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v b a := by
  rw [Bundle.fiberHessianIn_tangentBundle]
  exact hLv.isSymmSndFDerivAt hn a b

/-- The symmetric criterion with the symmetry discharged by `hL`: under `hp`
(`IsRCLikeNormedField 𝕜`), `Ω_L` is nondegenerate iff the fibre Hessian is injective at every
point, with no other hypothesis. -/
lemma isNondegenerate_lagrangianTwoForm_iff (hp : minSmoothness 𝕜 2 ≤ ∞) :
    DifferentialForm.IsNondegenerate (I.prod 𝓘(𝕜, E)) (lagrangianTwoForm I Q L hL) ↔
      ∀ v : TangentBundle I Q, Function.Injective
        (Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v) :=
  isNondegenerate_lagrangianTwoForm_iff_of_symm I Q fun v ↦
    fiberHessianIn_symm I Q v (Bundle.contDiffAt_fiber_of_contMDiff hL v.proj v.2) hp

/-- `Ω_L` is symplectic iff `L` is fibrewise nondegenerate, for a symmetric Hessian:
closedness is `extDerivₗ_lagrangianTwoForm`. -/
lemma isSymplectic_lagrangianTwoForm_iff_of_symm (hp : minSmoothness 𝕜 2 ≤ ∞)
    (hsymm : ∀ (v : TangentBundle I Q) (a b : E),
      Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v a b =
        Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v b a) :
    DifferentialForm.IsSymplectic (I.prod 𝓘(𝕜, E)) (lagrangianTwoForm I Q L hL) ↔
      ∀ v : TangentBundle I Q, Function.Injective
        (Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v) :=
  ⟨fun h ↦ (isNondegenerate_lagrangianTwoForm_iff_of_symm I Q hsymm).1 h.2, fun h ↦
    ⟨funext fun x ↦ congrFun (congrArg DFunLike.coe
      (extDerivₗ_lagrangianTwoForm I Q hp L hL)) x,
      (isNondegenerate_lagrangianTwoForm_iff_of_symm I Q hsymm).2 h⟩⟩

/-- `Ω_L` is symplectic iff `L` is fibrewise nondegenerate, under `hp` alone. -/
lemma isSymplectic_lagrangianTwoForm_iff (hp : minSmoothness 𝕜 2 ≤ ∞) :
    DifferentialForm.IsSymplectic (I.prod 𝓘(𝕜, E)) (lagrangianTwoForm I Q L hL) ↔
      ∀ v : TangentBundle I Q, Function.Injective
        (Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v) :=
  isSymplectic_lagrangianTwoForm_iff_of_symm I Q hp fun v ↦
    fiberHessianIn_symm I Q v (Bundle.contDiffAt_fiber_of_contMDiff hL v.proj v.2) hp

/-- For `L = 0` the fibre Hessian is `0`, so `Ω_0` is degenerate
(`IsNondegenerate.injective_fiberHessianIn`): a hypothesis on the Hessian is needed in every
nondegeneracy statement above. -/
lemma not_isNondegenerate_lagrangianTwoForm_zero [Nontrivial E] (q : Q) :
    ¬ DifferentialForm.IsNondegenerate (I.prod 𝓘(𝕜, E))
      (lagrangianTwoForm I Q (fun _ ↦ (0 : 𝕜)) contMDiff_const) := by
  intro h
  obtain ⟨b, hb⟩ := exists_ne (0 : E)
  refine hb (h.injective_fiberHessianIn I Q ⟨q, 0⟩ ?_)
  rw [Bundle.fiberHessianIn_tangentBundle]
  simp
  rfl

end Nondegeneracy

section SecondOrder

variable (L : TangentBundle I Q → 𝕜) (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L)

/-- The vertical derivative of the energy: `d E_L (0, b) = Hess_v L (b, v_fib)`, since the
`𝔽L v (b)` terms of `⟨𝔽L v, v⟩` and `L` cancel (`HasFDerivAt.clm_apply` on `w ↦ D(L ∘ ι)(w) w`
through the fibre inclusion `hasMFDerivAt_fiberInclusion`). -/
lemma mfderiv_energyFun_inr (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L)
    (v : TangentBundle I Q) (b : E) :
    mfderiv (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (energyFun I Q L) v ((0 : E), b) =
      Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v b v.2 := by
  have hg : ContDiffAt 𝕜 ∞ (fun u : E ↦ L ⟨v.proj, u⟩) (@id E v.2) :=
    Bundle.contDiffAt_fiber_of_contMDiff hL v.proj v.2
  have hg1 : HasFDerivAt (fun u : E ↦ L ⟨v.proj, u⟩)
      (fderiv 𝕜 (fun u : E ↦ L ⟨v.proj, u⟩) (@id E v.2)) (@id E v.2) :=
    (hg.differentiableAt (by simp)).hasFDerivAt
  have hg2 : HasFDerivAt (fun w : E ↦ fderiv 𝕜 (fun u : E ↦ L ⟨v.proj, u⟩) w)
      (fderiv 𝕜 (fun w : E ↦ fderiv 𝕜 (fun u : E ↦ L ⟨v.proj, u⟩) w) (@id E v.2)) (@id E v.2) :=
    (((hg.of_le (by simp)).fderiv_right_succ (n := ∞)).differentiableAt (by simp)).hasFDerivAt
  have hcomp : energyFun I Q L ∘ (fun w : E ↦ (⟨v.proj, w⟩ : TangentBundle I Q)) =
      fun w : E ↦ fderiv 𝕜 (fun u : E ↦ L ⟨v.proj, u⟩) w w - L ⟨v.proj, w⟩ :=
    funext fun w ↦ congrArg (· - L ⟨v.proj, w⟩)
      (congrArg (fun T : E →L[𝕜] 𝕜 ↦ T w) (Bundle.fiberDeriv_tangentBundle L ⟨v.proj, w⟩))
  have hd : HasFDerivAt (fun w : E ↦ fderiv 𝕜 (fun u : E ↦ L ⟨v.proj, u⟩) w w - L ⟨v.proj, w⟩)
      (((fderiv 𝕜 (fun u : E ↦ L ⟨v.proj, u⟩) (@id E v.2)).comp (ContinuousLinearMap.id 𝕜 E) +
        (fderiv 𝕜 (fun w : E ↦ fderiv 𝕜 (fun u : E ↦ L ⟨v.proj, u⟩) w) (@id E v.2)).flip
          (@id E v.2)) - fderiv 𝕜 (fun u : E ↦ L ⟨v.proj, u⟩) (@id E v.2)) (@id E v.2) :=
    (hg2.clm_apply (hasFDerivAt_id (@id E v.2))).sub hg1
  have hι : HasMFDerivAt 𝓘(𝕜, E) (I.prod 𝓘(𝕜, E))
      (fun w : E ↦ (⟨v.proj, w⟩ : TangentBundle I Q)) (@id E v.2)
      (ContinuousLinearMap.inr 𝕜 E E) :=
    (Bundle.hasMFDerivAt_fiberInclusion (IB := I) (E := (TangentSpace I : Q → Type _)) v.proj
      (@id E v.2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
        congrArg (TotalSpace.mk v.proj) (TangentBundle.symm_trivializationAt_self (I := I)
          v.proj w).symm)
  have hEd : MDifferentiableAt (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (energyFun I Q L) v :=
    (contMDiff_energyFun I Q (n := ∞) (hL.of_le (by simp)) v).mdifferentiableAt (by simp)
  have h1 := (hEd.hasMFDerivAt.comp (@id E v.2) hι).mfderiv
  have h2 : mfderiv 𝓘(𝕜, E) 𝓘(𝕜) (energyFun I Q L ∘ fun w : E ↦ (⟨v.proj, w⟩ : TangentBundle I Q))
      (@id E v.2) = ((fderiv 𝕜 (fun u : E ↦ L ⟨v.proj, u⟩) (@id E v.2)).comp
          (ContinuousLinearMap.id 𝕜 E) +
        (fderiv 𝕜 (fun w : E ↦ fderiv 𝕜 (fun u : E ↦ L ⟨v.proj, u⟩) w) (@id E v.2)).flip
          (@id E v.2)) - fderiv 𝕜 (fun u : E ↦ L ⟨v.proj, u⟩) (@id E v.2) :=
    (hd.hasMFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ congrFun hcomp w)).mfderiv
  have h3 : mfderiv (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (energyFun I Q L) v ((0 : E), b) =
      mfderiv 𝓘(𝕜, E) 𝓘(𝕜) (energyFun I Q L ∘ fun w : E ↦ (⟨v.proj, w⟩ : TangentBundle I Q))
        (@id E v.2) b :=
    (congrArg (fun T : TangentSpace 𝓘(𝕜, E) (@id E v.2) →L[𝕜]
      TangentSpace 𝓘(𝕜) (energyFun I Q L v) ↦ T b) h1).symm
  have hval : (((fderiv 𝕜 (fun u : E ↦ L ⟨v.proj, u⟩) (@id E v.2)).comp
          (ContinuousLinearMap.id 𝕜 E) +
        (fderiv 𝕜 (fun w : E ↦ fderiv 𝕜 (fun u : E ↦ L ⟨v.proj, u⟩) w) (@id E v.2)).flip
          (@id E v.2)) - fderiv 𝕜 (fun u : E ↦ L ⟨v.proj, u⟩) (@id E v.2)) b =
      fderiv 𝕜 (fun w : E ↦ fderiv 𝕜 (fun u : E ↦ L ⟨v.proj, u⟩) w) (@id E v.2) b (@id E v.2) := by
    simp
  exact h3.trans ((congrArg (fun T : E →L[𝕜] 𝕜 ↦ T b) h2).trans (hval.trans
    (congrArg (fun T : E →L[𝕜] E →L[𝕜] 𝕜 ↦ T b v.2)
      (Bundle.fiberHessianIn_tangentBundle L v).symm)))

/-- A Lagrangian field is second order when the transpose of the Hessian is
injective: testing `i(X) Ω_L = d E_L` on verticals gives `Hess b ((X v)_base - v_fib) = 0` for all
`b` (`lagrangianTwoForm_apply_inr`, `mfderiv_energyFun_inr`). Only the transpose clause is used
(Lang, IV §3; Saunders, Exercise 4.7.3). -/
lemma IsLagrangianField.isSecondOrder
    (hnd : ∀ (v : TangentBundle I Q) (a : E), (∀ b : E,
      Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v b a = 0) → a = 0)
    {X : Cₛ^∞⟮I.prod 𝓘(𝕜, E); E × E,
      (TangentSpace (I.prod 𝓘(𝕜, E)) : TangentBundle I Q → Type _)⟯}
    (hX : IsLagrangianField I Q L hL X) : IsSecondOrder I Q X := by
  intro v
  have hnn : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
  refine (congrArg (fun T : TangentSpace (I.prod 𝓘(𝕜, E)) v →L[𝕜] E ↦ T (X v))
    (Bundle.mfderiv_proj (IB := I) v)).trans
    (sub_eq_zero.1 (hnd v ((X v).1 - @id E v.2) fun b ↦ ?_))
  have h : DifferentialForm.interiorProduct (I.prod 𝓘(𝕜, E)) X (lagrangianTwoForm I Q L hL) v
      ![((0 : E), b)] =
      DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E)) hnn (energy I Q L hL) v ![((0 : E), b)] :=
    congrArg (fun σ : DifferentialForm (M := TangentBundle I Q) (I.prod 𝓘(𝕜, E)) 𝕜 1 ∞ ↦
      σ v ![((0 : E), b)]) hX
  have hlhs : DifferentialForm.interiorProduct (I.prod 𝓘(𝕜, E)) X (lagrangianTwoForm I Q L hL) v
      ![((0 : E), b)] =
      Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v b (X v).1 :=
    lagrangianTwoForm_apply_inr I Q L hL v (X v) b
  have hrhs : DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E)) hnn (energy I Q L hL) v
      ![((0 : E), b)] =
      Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v b (@id E v.2) :=
    (DifferentialForm.extDerivₗ_zeroForm_apply (I.prod 𝓘(𝕜, E)) 𝕜 hnn (energy I Q L hL) v
      ((0 : E), b)).trans
      ((congrArg (fun g : C^∞⟮I.prod 𝓘(𝕜, E), TangentBundle I Q; 𝓘(𝕜), 𝕜⟯ ↦
        mfderiv (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) g v ((0 : E), b))
        ((DifferentialForm.zeroFormEquiv (I.prod 𝓘(𝕜, E)) 𝕜).apply_symm_apply
          ⟨energyFun I Q L, contMDiff_energyFun I Q (n := ∞) (hL.of_le (by simp))⟩)).trans
        (mfderiv_energyFun_inr I Q L hL v b))
  exact (map_sub (Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj) L v b)
    _ _).trans (sub_eq_zero.2 (hlhs.symm.trans (h.trans hrhs)))

end SecondOrder

section Curves

variable (L : TangentBundle I Q → 𝕜) (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L)

/-- A Hamiltonian descending the energy is the pullback of it: `Hm ∘ 𝔽L = E_L` as functions
makes `E_L = 𝔽L^* Hm` as `0`-forms (a `0`-form pulls back by its value). -/
lemma energy_eq_pullbackₗ
    (Hm : DifferentialForm (M := CotangentBundle I Q) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝕜 0 ∞)
    (hH : ∀ v, Hm (Bundle.fiberDerivMap L v) ![] = energyFun I Q L v) :
    energy I Q L hL = DifferentialForm.pullbackₗ le_rfl (by simp) (legendreMap I Q L hL) Hm := by
  refine ContMDiffSection.ext fun v ↦ ContinuousAlternatingMap.ext fun a ↦ ?_
  have h1 := DifferentialForm.zeroFormEquiv_symm_apply (I.prod 𝓘(𝕜, E)) 𝕜
    (⟨energyFun I Q L, contMDiff_energyFun I Q (n := ∞) (hL.of_le (by simp))⟩ :
      C^∞⟮I.prod 𝓘(𝕜, E), TangentBundle I Q; 𝓘(𝕜), 𝕜⟯) v
  refine (congrArg (fun σ : TangentSpace (I.prod 𝓘(𝕜, E)) v [⋀^Fin 0]→L[𝕜] 𝕜 ↦ σ a) h1).trans ?_
  exact (hH v).symm.trans (congrArg (fun b ↦ Hm (Bundle.fiberDerivMap L v) b)
    (Subsingleton.elim _ _))

/-- Hamilton ⇒ Lagrange along a curve (McDuff–Salamon, Lemma 1.1.3, one direction; Arnold,
§15 A): if `Hm ∘ 𝔽L = E_L` and `𝔽L ∘ c` solves Hamilton's equations for `(ω, Hm)`, then `c`
solves them for `(Ω_L, E_L)`. Only the closedness bound `hp` of `extDerivₗ_comp_pullbackₗ` is
asked. -/
lemma isHamiltonianCurve_lagrangianTwoForm_of_canonicalTwoForm (hp : minSmoothness 𝕜 2 ≤ ∞)
    (Hm : DifferentialForm (M := CotangentBundle I Q) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝕜 0 ∞)
    (hH : ∀ v, Hm (Bundle.fiberDerivMap L v) ![] = energyFun I Q L v)
    {c : 𝕜 → TangentBundle I Q} (hc : ∀ t, MDifferentiableAt 𝓘(𝕜) (I.prod 𝓘(𝕜, E)) c t)
    (h : DifferentialForm.IsHamiltonianCurve (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (by simp)
      (canonicalTwoForm I Q) Hm (legendreMap I Q L hL ∘ c)) :
    DifferentialForm.IsHamiltonianCurve (I.prod 𝓘(𝕜, E)) (by simp) (lagrangianTwoForm I Q L hL)
      (energy I Q L hL) c := by
  rw [energy_eq_pullbackₗ I Q L hL Hm hH]
  exact h.pullback (I.prod 𝓘(𝕜, E)) hp (by simp) le_rfl (by simp) le_rfl (by simp)
    (legendreMap I Q L hL) hc

/-- Lagrange ⇒ Hamilton along a curve, where `T𝔽L` is surjective on the curve: the
pulled-back equation tests `ω(T𝔽L ċ, ·)` on `range T𝔽L` only (McDuff–Salamon, Remark 1.1.4,
the inverse Legendre condition). -/
lemma isHamiltonianCurve_canonicalTwoForm_of_lagrangianTwoForm (hp : minSmoothness 𝕜 2 ≤ ∞)
    (Hm : DifferentialForm (M := CotangentBundle I Q) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝕜 0 ∞)
    (hH : ∀ v, Hm (Bundle.fiberDerivMap L v) ![] = energyFun I Q L v)
    {c : 𝕜 → TangentBundle I Q} (hc : ∀ t, MDifferentiableAt 𝓘(𝕜) (I.prod 𝓘(𝕜, E)) c t)
    (hsurj : ∀ t, Function.Surjective
      (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) (c t)))
    (h : DifferentialForm.IsHamiltonianCurve (I.prod 𝓘(𝕜, E)) (by simp)
      (lagrangianTwoForm I Q L hL) (energy I Q L hL) c) :
    DifferentialForm.IsHamiltonianCurve (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (by simp)
      (canonicalTwoForm I Q) Hm (legendreMap I Q L hL ∘ c) := by
  rw [energy_eq_pullbackₗ I Q L hL Hm hH] at h
  exact DifferentialForm.IsHamiltonianCurve.of_pullback (I.prod 𝓘(𝕜, E)) hp (by simp) le_rfl
    (by simp) le_rfl (by simp) (legendreMap I Q L hL) hc hsurj h

/-- Lagrange ⇒ Hamilton under the Legendre condition: `IsRegular L` makes `T𝔽L` invertible
(`Bundle.isInvertible_mfderiv_fiberDerivMap`), hence surjective along every curve. -/
lemma isHamiltonianCurve_canonicalTwoForm_of_lagrangianTwoForm_of_isRegular
    (hp : minSmoothness 𝕜 2 ≤ ∞)
    (Hm : DifferentialForm (M := CotangentBundle I Q) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝕜 0 ∞)
    (hH : ∀ v, Hm (Bundle.fiberDerivMap L v) ![] = energyFun I Q L v)
    {c : 𝕜 → TangentBundle I Q} (hc : ∀ t, MDifferentiableAt 𝓘(𝕜) (I.prod 𝓘(𝕜, E)) c t)
    (hreg : Bundle.IsRegular L)
    (h : DifferentialForm.IsHamiltonianCurve (I.prod 𝓘(𝕜, E)) (by simp)
      (lagrangianTwoForm I Q L hL) (energy I Q L hL) c) :
    DifferentialForm.IsHamiltonianCurve (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (by simp)
      (canonicalTwoForm I Q) Hm (legendreMap I Q L hL ∘ c) :=
  isHamiltonianCurve_canonicalTwoForm_of_lagrangianTwoForm I Q L hL hp Hm hH hc
    (fun t ↦ (Bundle.isInvertible_mfderiv_fiberDerivMap L
      (Bundle.mdifferentiableAt_fiberDerivMap (n := ∞) (hL.of_le (by simp)) (by simp) (c t))
      (hreg (c t))).surjective) h

end Curves

end
