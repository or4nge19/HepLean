/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Relativity.General.JT.Components
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Causal
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Neg
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Pseudosphere.Isometry

/-!
# Killing charges of de Sitter JT gravity

The Killing fields of `dS₂` are the restrictions of the `η`-skew maps of `ℝ³`
(`PseudoRiemannian.isKilling_skewField`).

## i. Overview

Every such map is the `η`-cross product
`killingGen Y : a ↦ J (Y × a)`, `J = diag (-1, 1, 1)`, characterized by
`η (killingGen Y a, b) = det (Y, a, b)`. Its Killing field
`K_Y = pseudosphere.skewField 2 (killingGen Y)` has `v`-component `dv (K_Y) = η (Y, n(v))` on the
null patch (`mvfderiv_nullV_skewField_killingGen`), a quadratic polynomial in `v`; so the flux of
the null pulse through the horizon line `u = 0` along `K_Y` is
`∫ ρ(v) η (Y, n(v)) dv = η (Y, ∫ ρ n)` (`integral_pulseStress_skewField_killingGen`). The fluxes
of the Killing fields with `K^v ∈ {1, v, v²}` are the moments `M₀`, `M₁`, `M₂` ([CK], (4.64);
`killing_fluxes_eq_moments`). On `Y^⊥` the cross product obeys the Lagrange identity
`η (Y × x) = -η (Y) η (x)` (`η_killingGen_of_associated_eq_zero`).

The static Killing vector of the observer's patch is `ξ = K_{-e₁} = u ∂_u - v ∂_v`
(`skewField_killingGen_static`), of square `4 u v / (1 - u v)²`, timelike in the static patch
`u > 0 > v`, along which the time coordinate `X⁰` increases, `dX⁰ (ξ) = X² > 0`
(`mvfderiv_time_skewField_killingGen_static`). For the time orientation `ambientTime` of
increasing `X⁰` (`PseudoRiemannian/JT/TimeOrientation.lean`), `ξ` is future-directed timelike in
the static patch (`isFutureTimelike_skewField_killingGen_static`). The boost energy
`𝒦 = 2π ∫ (-v) ρ` is the flux of `2π ξ`.

* `PseudoRiemannian.JT.killingGen Y`: the `η`-cross product `a ↦ J (Y × a)`.

**Conventions**

The metric `g` of `dS₂` has index one; the causal predicates, of signature `(+, -, …, -)`, are
applied to the spacetime metric `-g` (`PseudoRiemannian.negMetric`), so that `ξ` is timelike in
the physical sense where `u v < 0`.

## ii. Key results

* `associated_η_killingGen`, `isSkewAdjoint_killingGen`, `isKilling_killingGen`: `killingGen Y` is
  `η`-skew and restricts to a Killing field of `dS₂`.
* `η_killingGen_of_associated_eq_zero`: the Lagrange identity of the cross product.
* `mvfderiv_nullV_skewField_killingGen`: `dv (K_Y) = η (Y, n(v))`.
* `pulseStress_skewField_killingGen`, `integral_pulseStress_skewField_killingGen`,
  `killing_fluxes_eq_moments`: Killing fluxes of the pulse.
* `skewField_killingGen_static`, `inner_skewField_killingGen_static`,
  `isTimelike_skewField_killingGen_static_iff`, `mvfderiv_time_skewField_killingGen_static`:
  `ξ = u ∂_u - v ∂_v`, timelike exactly where `u v < 0`, with `X⁰` increasing where `v < u`.

## iii. Table of contents

- A. Killing charges of de Sitter JT gravity
- B. The static Killing vector

## iv. References

* [CK] W. Cui, D. K. Kolchmeyer, *A de Sitter anti-scrambling algebra*, arXiv:2607.13665, §4.3.
-/

/-!
## A. Killing charges of de Sitter JT gravity
-/

open QuadraticMap PseudoRiemannian CovariantDerivative PseudoInnerProductSpace Set Filter
  TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian.JT

@[expose] public section

/-- The _`η`-cross product_ `killingGen Y a = J (Y × a)`, `J = diag (-1, 1, 1)`: the element of
`so(η)` with `η (killingGen Y a, b) = det (Y, a, b)` (`associated_η_killingGen`). -/
noncomputable def killingGen (Y : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ ![-(Y 1 * a 2 - Y 2 * a 1), Y 2 * a 0 - Y 0 * a 2, Y 0 * a 1 - Y 1 * a 0]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp <;> ring }

end

public section

lemma killingGen_apply (Y a : Fin 3 → ℝ) :
    killingGen Y a = ![-(Y 1 * a 2 - Y 2 * a 1), Y 2 * a 0 - Y 0 * a 2, Y 0 * a 1 - Y 1 * a 0] :=
  rfl

/-- `η (killingGen Y a, b) = det (Y, a, b)`. -/
lemma associated_η_killingGen (Y a b : Fin 3 → ℝ) :
    associated η (killingGen Y a) b = (Matrix.of ![Y, a, b]).det := by
  rw [associated_η_apply, killingGen_apply, Matrix.det_fin_three]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, neg_sub, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one]
  ring

/-- `killingGen Y` is `η`-skew: `η (killingGen Y a, b) = -η (a, killingGen Y b)`. -/
lemma isSkewAdjoint_killingGen (Y : Fin 3 → ℝ) :
    LinearMap.IsSkewAdjoint (pseudoInnerSL (𝕜 := ℝ) (E := Fin 3 → ℝ)).toBilinForm (killingGen Y) :=
  isSkewAdjoint_toBilinForm_iff.mpr fun a b ↦ by
    simp only [inner_eq_associated_η, associated_η_apply, killingGen_apply]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, neg_sub, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, neg_add_rev, neg_neg]
    ring

/-- The `η`-cross products restrict to Killing fields of `dS₂`. -/
lemma isKilling_killingGen (Y : Fin 3 → ℝ) :
    IsKilling (𝓡 2) (pseudosphere.skewField (c := 1) 2 (killingGen Y)) :=
  isKilling_skewField (isSkewAdjoint_killingGen Y)

/-- The cross product `Y × x` is orthogonal to `Y`. -/
lemma associated_η_killingGen_left (Y x : Fin 3 → ℝ) : associated η (killingGen Y x) Y = 0 := by
  rw [associated_η_killingGen, Matrix.det_fin_three]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The cross product `Y × x` is orthogonal to `x`. -/
lemma associated_η_killingGen_right (Y x : Fin 3 → ℝ) :
    associated η (killingGen Y x) x = 0 := by
  rw [associated_η_killingGen, Matrix.det_fin_three]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The **Lagrange identity** of the `η`-cross product: for `x ⊥ Y`,
`η (killingGen Y x) = -η (Y) η (x)`. -/
lemma η_killingGen_of_associated_eq_zero {Y x : Fin 3 → ℝ} (h : associated η Y x = 0) :
    η (killingGen Y x) = -(η Y * η x) := by
  rw [associated_η_apply] at h
  rw [η_apply, η_apply, η_apply, killingGen_apply]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, neg_sub, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (-(Y 0 * x 0) + Y 1 * x 1 + Y 2 * x 2) * h

lemma mvfderiv_coe_skewField_killingGen (Y : Fin 3 → ℝ) (x : dS₂) :
    mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x (pseudosphere.skewField 2 (killingGen Y) x) =
      killingGen Y x :=
  pseudosphere.mvfderiv_coe_skewField (isSkewAdjoint_killingGen Y) x

/-- The embedding coordinates `X^i` of `dS₂` differentiate as the inclusion:
`dX^i (v) = (dι v)^i`. -/
lemma mvfderiv_coe_apply (i : Fin 3) (x : dS₂) (v : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) (fun y : dS₂ ↦ (y : Fin 3 → ℝ) i) x v =
      mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x v i := by
  have hι := (contMDiff_coe_pseudosphere (V := Fin 3 → ℝ) (c := 1) (n := 2) (m := 1)
    x).mdifferentiableAt one_ne_zero
  have h := mvfderiv_comp_apply (f := ((↑) : dS₂ → Fin 3 → ℝ)) x
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt
      (x := (x : Fin 3 → ℝ))).mdifferentiableAt hι v
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact h

/-- The `v`-component of a Killing field on the null patch: `dv (K_Y) = η (Y, n(v))`, a
quadratic polynomial in `v` (frame fact `associated_η_nullCharge_mvfderiv`). -/
lemma mvfderiv_nullV_skewField_killingGen (Y : Fin 3 → ℝ) {x : dS₂} (hx : x ∈ nullPatch) :
    mvfderiv (𝓡 2) (fun y : dS₂ ↦ nullV y) x (pseudosphere.skewField 2 (killingGen Y) x) =
      associated η Y (nullCharge (nullV x)) := by
  rw [← neg_neg (mvfderiv (𝓡 2) (fun y : dS₂ ↦ nullV y) x _),
    ← associated_η_nullCharge_mvfderiv hx, mvfderiv_coe_skewField_killingGen]
  have hxη := mem_dS2_iff.mp x.2
  have huv := nullU_mul_nullV_lt_one hxη hx
  have hX : (x : Fin 3 → ℝ) = dS2Null (nullU x) (nullV x) := (dS2Null_nullU_nullV hxη hx).symm
  have hD : 1 - nullU (x : Fin 3 → ℝ) * nullV x ≠ 0 := sub_ne_zero.mpr (ne_of_gt huv)
  generalize nullU (x : Fin 3 → ℝ) = u at hX hD
  generalize nullV (x : Fin 3 → ℝ) = v at hX hD ⊢
  have hD' : 1 - v * u ≠ 0 := by rwa [mul_comm]
  rw [hX, associated_η_apply, associated_η_apply, killingGen_apply]
  simp only [nullCharge, dS2Null, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- The pulse's flux density along a Killing field: `T(K_Y, ∂_v) = ρ(v) η (Y, n(v))`. -/
lemma pulseStress_skewField_killingGen (ρ : ℝ → ℝ) (Y : Fin 3 → ℝ) (p : nullDomain) :
    pulseStress ρ (nullChart p) (pseudosphere.skewField 2 (killingGen Y) (nullChart p))
      (nullFrame p (0, 1)) = ρ p.1.2 * associated η Y (nullCharge p.1.2) := by
  have hv : nullV (nullChart p : Fin 3 → ℝ) = p.1.2 := nullV_dS2Null (ne_of_lt p.2)
  rw [pulseStress]
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    mvfderiv_nullV_nullFrame, mvfderiv_nullV_skewField_killingGen Y (nullChart_mem_nullPatch p),
    hv]
  ring

lemma mem_nullDomain_horizon (s : ℝ) : ((0 : ℝ), s) ∈ nullDomain := by
  simp [mem_nullDomain]

/-- The Killing flux of the pulse through the horizon `u = 0` ([CK], (4.64)): along
`K_Y`, `∫ T(K_Y, ∂_v) dv = η (Y, ∫ ρ n)`. -/
lemma integral_pulseStress_skewField_killingGen {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (Y : Fin 3 → ℝ) (a b : ℝ) :
    ∫ s in a..b, pulseStress ρ (nullChart ⟨(0, s), mem_nullDomain_horizon s⟩)
        (pseudosphere.skewField 2 (killingGen Y) (nullChart ⟨(0, s), mem_nullDomain_horizon s⟩))
        (nullFrame ⟨(0, s), mem_nullDomain_horizon s⟩ (0, 1)) =
      associated η Y (∫ s in a..b, ρ s • nullCharge s) := by
  simp only [pulseStress_skewField_killingGen]
  rw [QuadraticMap.associated_isSymm ℝ η Y, associated_η_integral_smul_nullCharge hρ]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [QuadraticMap.associated_isSymm ℝ η]

/-- The moments are Killing fluxes ([CK], (4.64)): the Killing fields with `K^v = 1, v, v²` are
`K_Y` for `Y = (-1, 0, 1)`, `e₁`, `(-1, 0, -1)`, and their fluxes are `M₀`, `M₁`, `M₂`.
Integrability of `ρ` on `[a, b]` suffices. -/
lemma killing_fluxes_eq_moments {ρ : ℝ → ℝ} {a b : ℝ}
    (hρ : IntervalIntegrable ρ MeasureTheory.volume a b) :
    associated η ![-1, 0, 1] (∫ s in a..b, ρ s • nullCharge s) = ∫ s in a..b, ρ s ∧
      associated η (Pi.single 1 1) (∫ s in a..b, ρ s • nullCharge s) = ∫ s in a..b, s * ρ s ∧
      associated η ![-1, 0, -1] (∫ s in a..b, ρ s • nullCharge s) =
        ∫ s in a..b, s ^ 2 * ρ s := by
  rw [integral_smul_nullCharge hρ]
  refine ⟨?_, ?_, ?_⟩ <;> rw [associated_η_apply] <;> simp <;> ring

/-!
## B. The static Killing vector
-/

/-- The static Killing vector `ξ = K_{-e₁}` is `u ∂_u - v ∂_v` in the null frame. -/
lemma skewField_killingGen_static (p : nullDomain) :
    pseudosphere.skewField 2 (killingGen (-Pi.single 1 1)) (nullChart p) =
      nullFrame p (p.1.1, -p.1.2) := by
  have hq := isQuadricImmersion_coe_pseudosphere (V := Fin 3 → ℝ) (c := 1) (n := 2)
  apply hq.injective
  rw [mvfderiv_coe_skewField_killingGen, nullFrame]
  have hX := (contMDiff_nullChart p).mdifferentiableAt (by simp)
  have hι := (contMDiff_coe_pseudosphere (V := Fin 3 → ℝ) (c := 1) (n := 2) (m := 1)
    (nullChart p)).mdifferentiableAt one_ne_zero
  have he : ((↑) : dS₂ → Fin 3 → ℝ) ∘ nullChart =
      (fun q : ℝ × ℝ ↦ dS2Null q.1 q.2) ∘ Subtype.val := rfl
  have hD := one_sub_ne_zero_of_mem_nullDomain p.2
  rw [← mvfderiv_comp_apply p hι hX, he, Opens.mvfderiv_comp_val,
    ContinuousLinearEquiv.apply_symm_apply, fderiv_dS2Null_prod p.2, killingGen_apply,
    coe_nullChart]
  ext i
  fin_cases i <;> simp [dS2Null, nullCharge] <;> field_simp <;> ring

/-- `⟪ξ, ξ⟫ = 4 u v / (1 - u v)²`: the static Killing vector is timelike where `u v < 0`. -/
lemma inner_skewField_killingGen_static (p : nullDomain) :
    pseudoInner ℝ (pseudosphere.skewField 2 (killingGen (-Pi.single 1 1)) (nullChart p))
      (pseudosphere.skewField 2 (killingGen (-Pi.single 1 1)) (nullChart p)) =
        4 * (p.1.1 * p.1.2) / (1 - p.1.1 * p.1.2) ^ 2 := by
  rw [skewField_killingGen_static, inner_nullFrame, nullForm_apply]
  ring

/-- The static Killing vector is timelike for `-g` exactly where `u v < 0`, in particular in the
static patch `u > 0 > v`. -/
lemma isTimelike_skewField_killingGen_static_iff (p : nullDomain) :
    (letI := negMetric (𝓡 2) dS₂;
      IsTimelike (pseudosphere.skewField 2 (killingGen (-Pi.single 1 1)) (nullChart p))) ↔
      p.1.1 * p.1.2 < 0 := by
  have hD := one_sub_ne_zero_of_mem_nullDomain p.2
  rw [isTimelike_rescale_neg_iff, inner_skewField_killingGen_static, div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (sq_nonneg _).not_gt
    · linarith
  · intro h
    exact .inr ⟨by linarith, by positivity⟩

/-- The static Killing vector is timelike in the static patches `u v < 0`, in particular in
the observer's patch `u > 0 > v`. -/
lemma inner_skewField_killingGen_static_neg (p : nullDomain) (h : p.1.1 * p.1.2 < 0) :
    pseudoInner ℝ (pseudosphere.skewField 2 (killingGen (-Pi.single 1 1)) (nullChart p))
      (pseudosphere.skewField 2 (killingGen (-Pi.single 1 1)) (nullChart p)) < 0 :=
  isTimelike_rescale_neg_iff.mp ((isTimelike_skewField_killingGen_static_iff p).2 h)

/-- The time coordinate along the static Killing vector: `dX⁰ (ξ) = X² = (u - v)/(1 - u v)`. -/
lemma mvfderiv_time_skewField_killingGen_static_eq (p : nullDomain) :
    mvfderiv (𝓡 2) (fun y : dS₂ ↦ (y : Fin 3 → ℝ) 0) (nullChart p)
      (pseudosphere.skewField 2 (killingGen (-Pi.single 1 1)) (nullChart p)) =
        (p.1.1 - p.1.2) / (1 - p.1.1 * p.1.2) := by
  rw [mvfderiv_coe_apply, mvfderiv_coe_skewField_killingGen, killingGen_apply, coe_nullChart]
  simp [dS2Null]

/-- `X⁰` increases along the static Killing vector where `v < u`: `dX⁰ (ξ) = X² > 0`, in
particular in the static patch `u > 0 > v`. -/
lemma mvfderiv_time_skewField_killingGen_static (p : nullDomain) (h : p.1.2 < p.1.1) :
    0 < mvfderiv (𝓡 2) (fun y : dS₂ ↦ (y : Fin 3 → ℝ) 0) (nullChart p)
      (pseudosphere.skewField 2 (killingGen (-Pi.single 1 1)) (nullChart p)) := by
  rw [mvfderiv_time_skewField_killingGen_static_eq]
  exact div_pos (sub_pos.2 h) (sub_pos.2 (mem_nullDomain.mp p.2))

end

end PseudoRiemannian.JT
