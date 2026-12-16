/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Embedding coordinates of de Sitter JT gravity

Two-dimensional de Sitter space is the unit quadric `{η = 1}` of `(ℝ³, η)`,
`η = diag (-1, 1, 1)`, and every vacuum dilaton of de Sitter JT gravity is the restriction
`X ↦ η (Y, X)` of a linear functional ([CK], (4.62)).

## i. Overview

This file gives that picture in closed
formulas: the embedding of the null chart, the Killing-charge vector of a shock, and the isometry
of `(ℝ³, η)` with `(sl₂(ℝ), -det)`, with the algebra on which the retarded dilaton, the post-pulse
vacuum of the charge jump `ΔY = 8πG Q` ([CK], (4.65)) and its invariant are built. The post-pulse
identities concern the ambient post-pulse vacuum, not the observer's continuation through the
pulse.

* `PseudoRiemannian.JT.dS2Null u v`: embedding of the null chart
  `ds² = -4 du dv / (1 - u v)²` ([HZ], (3.15)).
* `PseudoRiemannian.JT.nullCharge s`: the null Killing-charge vector of a unit shock on the
  line `v = s` ([CK], (4.64)).
* `PseudoRiemannian.JT.toSl2`: the coordinate isometry `(ℝ³, η) ≃ (sl₂(ℝ), -det)`.

**Notation**

* `η` (scoped in `PseudoRiemannian.JT`): Mathlib's `weightedSumSquares ℝ ![-1, 1, 1]`.

**Implementation notes**

Every chart component has the denominator `1 - u v`, so `x / 0 = 0` makes `dS2Null u v = 0` on
`u v = 1`. Identities that are linear in `dS2Null` with right sides over `1 - u v` therefore hold
without hypotheses, both sides being the junk `0` there; the docstrings say when.

## ii. Key results

* `η_dS2Null`, `neg_one_lt_dS2Null_one_iff`, `dS2Null_swap`: the chart lands on `dS₂`, the
  patch `u v < 1` is the half `X¹ > -1`, and `u ↔ v` is the reflection `X² ↦ -X²`.
* `η_dS2Null_differential`: the pulled-back metric is `-4 du dv / (1 - u v)²`.
* `associated_η_nullCharge_dS2Null`: the Duhamel kernel of the retarded dilaton.
* `associated_η_nullCharge_derivRight`: `η (n(v), ∂_v X) = -1`, the source term of the `vv`
  equation.
* `det_toSl2`, `trace_toSl2_mul_toSl2`, `range_toSl2`: `toSl2` is a linear isomorphism onto
  `sl₂(ℝ)` carrying `η` to `-det` and to half the trace form.
* `integral_smul_nullCharge`: the Killing charges `∫ ρ • n` of a pulse are its moments.
* `associated_η_postPulse_dS2Null`, `η_postPulse`: the vacuum and the invariant
  `C = (Φ + g M₁)² - g² M₀ M₂` of the post-pulse charge `Y = Φ e₁ + g Q`, `Q` the moment vector of
  `integral_smul_nullCharge`; `toSl2_postPulse`: its `sl₂` image `Φ H + g N`.

## iii. Table of contents

- A. Embedding coordinates of de Sitter JT gravity

## iv. References

* [CK] W. Cui, D. K. Kolchmeyer, *A de Sitter anti-scrambling algebra*, arXiv:2607.13665, §4.3.
* [HZ] D. Harlow, Y. Zhao, *Anti-scrambling and Euclidean folds from observer correlators in de
  Sitter space*, arXiv:2607.14215, §3.
-/

/-!
## A. Embedding coordinates of de Sitter JT gravity
-/

namespace PseudoRiemannian.JT

open QuadraticMap

@[expose] public section

/-- The embedding-space form `η = diag (-1, 1, 1)` of signature `(2, 1)`; dS₂ is `{η = 1}`.
Lemma names spell it `η`. -/
scoped notation "η" => QuadraticMap.weightedSumSquares ℝ ![(-1 : ℝ), 1, 1]

/-- Embedding coordinates of the null chart `ds² = -4 du dv / (1 - u v)²` ([HZ], (3.15));
off `u v = 1` it lands in `{η = 1}` (`η_dS2Null`), and the patch `u v < 1` is the half
`X¹ > -1` (`neg_one_lt_dS2Null_one_iff`). -/
noncomputable def dS2Null (u v : ℝ) : Fin 3 → ℝ :=
  ![(u + v) / (1 - u * v), (1 + u * v) / (1 - u * v), (u - v) / (1 - u * v)]

/-- Null generator of the horizon line `v = s`: the Killing-charge vector of a unit shock at `s`
([CK], (4.64)); `∫ ρ • nullCharge` is the charge of a pulse. -/
noncomputable def nullCharge (s : ℝ) : Fin 3 → ℝ := ![(1 + s ^ 2) / 2, s, (1 - s ^ 2) / 2]

/-- The coordinate isometry `(ℝ³, η) ≃ (sl₂(ℝ), -det)`, `Y ↦ !![Y¹, Y² - Y⁰; Y⁰ + Y², -Y¹]`.
It sends `Φ e₁ + g Q`, with `Q = ((M₀ + M₂)/2, M₁, (M₀ - M₂)/2)`, to `Φ H + g N` with
`N = M₁ H - M₂ E + M₀ F` (`toSl2_postPulse`). -/
noncomputable def toSl2 : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun x := !![x 1, x 2 - x 0; x 0 + x 2, -x 1]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

end

public section

/-- `η` in coordinates: Mathlib's `weightedSumSquares` unfolded at the weights `![-1, 1, 1]`. -/
lemma η_apply (x : Fin 3 → ℝ) : η x = -x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [weightedSumSquares_apply, Fin.sum_univ_three]; ring

/-- The polar form of `η` is the Minkowski product `η_{μν} x^μ y^ν`, in which every vacuum dilaton
reads `φ = η (Y, X)` ([CK], (4.62)). -/
lemma associated_η_apply (x y : Fin 3 → ℝ) :
    associated η x y = -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 := by
  rw [associated_apply, Module.End.smul_def, half_moduleEnd_apply_eq_half_smul, η_apply, η_apply,
    η_apply]
  simp only [Pi.add_apply, smul_eq_mul, invOf_eq_inv]
  ring

/-- The null chart lands on `dS₂`: `(1 + u v)² - 4 u v = (1 - u v)²`. The hypothesis is forced:
on `u v = 1` every component is the junk `x / 0 = 0`, and `η 0 = 0`. -/
lemma η_dS2Null {u v : ℝ} (h : u * v ≠ 1) : η (dS2Null u v) = 1 := by
  have h' : 1 - u * v ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  rw [η_apply]; simp [dS2Null]; field_simp; ring

/-- The bifurcation point of the static patch. -/
lemma dS2Null_zero_zero : dS2Null 0 0 = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [dS2Null]

/-- `1 + X¹` has the sign of `1 - u v`, whence `neg_one_lt_dS2Null_one_iff`. The hypothesis
is forced: on `u v = 1` the left side is `1` and the right side the junk `2 / 0 = 0`. -/
lemma one_add_dS2Null_one {u v : ℝ} (h : u * v ≠ 1) : 1 + dS2Null u v 1 = 2 / (1 - u * v) := by
  have h' : 1 - u * v ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  simp [dS2Null]; field_simp; ring

/-- The patch `u v < 1` is the half `X¹ > -1` of the quadric. The hypothesis is forced: on
`u v = 1` the chart is the junk `0`, and `-1 < 0`. -/
lemma neg_one_lt_dS2Null_one_iff {u v : ℝ} (h : u * v ≠ 1) :
    -1 < dS2Null u v 1 ↔ u * v < 1 := by
  rw [← sub_pos, sub_neg_eq_add, add_comm, one_add_dS2Null_one h,
    div_pos_iff_of_pos_left two_pos, sub_pos]

/-- `u ↔ v` is the reflection `X² ↦ -X²`. -/
lemma dS2Null_swap (u v : ℝ) :
    dS2Null v u = ![dS2Null u v 0, dS2Null u v 1, -dS2Null u v 2] := by
  ext i; fin_cases i <;> simp [dS2Null, mul_comm u v, add_comm u v, ← neg_div]

/-- A shock's charge vector is null, `Q_μ Q^μ = 0` ([CK], §4.3): the width term
`g² (M₁² - M₀ M₂)` of `η_postPulse` vanishes for a shock and needs an extended pulse. -/
lemma η_nullCharge (s : ℝ) : η (nullCharge s) = 0 := by
  rw [η_apply]; simp [nullCharge]; ring

/-- Shocks at `s` and `t` pair to minus half their squared separation: the integrand whose
double integral against `g² ρ(s) ρ(t)` gives the width term `g² (M₁² - M₀ M₂) = -g² q² σ_v²` of
`η_postPulse`, with `q = M₀` and `σ_v² = M₂/q - (M₁/q)²`. -/
lemma associated_η_nullCharge (s t : ℝ) :
    associated η (nullCharge s) (nullCharge t) = -(s - t) ^ 2 / 2 := by
  rw [associated_η_apply]; simp [nullCharge]; ring

/-- The Duhamel kernel: the dilaton of a unit shock at `s` is
`-(v - s)(1 - s u) / (1 - u v)`. On `u v = 1` both sides are the junk value `x / 0 = 0`. -/
lemma associated_η_nullCharge_dS2Null (s u v : ℝ) :
    associated η (nullCharge s) (dS2Null u v) = -((v - s) * (1 - s * u)) / (1 - u * v) := by
  rw [associated_η_apply]; simp [nullCharge, dS2Null, div_eq_mul_inv]; ring

/-- A shock does not source its own null line (the boundary term of the Duhamel formula). -/
lemma associated_η_nullCharge_dS2Null_self (u v : ℝ) :
    associated η (nullCharge v) (dS2Null u v) = 0 := by
  rw [associated_η_nullCharge_dS2Null]; simp

/-- The static vacuum `φ_in = Φ (1 + u v) / (1 - u v)` is the dilaton of `Y_in = Φ e₁`
(both sides junk `0` on `u v = 1`). -/
lemma associated_η_single_dS2Null (Φ u v : ℝ) :
    associated η (Φ • Pi.single 1 1) (dS2Null u v) = Φ * (1 + u * v) / (1 - u * v) := by
  rw [associated_η_apply]; simp [dS2Null, mul_div_assoc]

/-- `∂_u X = 2 (1 - u v)⁻² n(v)`: the chart's `u`-lines are the null lines `v = const`, with
generator `nullCharge v`. The hypothesis is forced: the chart has a pole on `u v = 1`. -/
lemma hasDerivAt_dS2Null_left {u v : ℝ} (h : u * v ≠ 1) :
    HasDerivAt (fun u ↦ dS2Null u v) ((2 / (1 - u * v) ^ 2) • nullCharge v) u := by
  have h' : 1 - u * v ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have hd : HasDerivAt (fun u ↦ 1 - u * v) (-v) u := by
    simpa using ((hasDerivAt_id' u).mul_const v).const_sub 1
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have hn : HasDerivAt (fun u ↦ u + v) 1 u := (hasDerivAt_id' u).add_const v
    exact (hn.fun_div hd h').congr_deriv (by simp [nullCharge]; field_simp; ring)
  · have hn : HasDerivAt (fun u ↦ 1 + u * v) v u := by
      simpa using ((hasDerivAt_id' u).mul_const v).const_add 1
    exact (hn.fun_div hd h').congr_deriv (by simp [nullCharge]; field_simp; ring)
  · have hn : HasDerivAt (fun u ↦ u - v) 1 u := (hasDerivAt_id' u).sub_const v
    exact (hn.fun_div hd h').congr_deriv (by simp [nullCharge]; field_simp; ring)

/-- `∂_v X` is the reflection `X² ↦ -X²` of `2 (1 - u v)⁻² n(u)`, by `dS2Null_swap` and
`hasDerivAt_dS2Null_left`. The hypothesis is forced: the chart has a pole on `u v = 1`. -/
lemma hasDerivAt_dS2Null_right {u v : ℝ} (h : u * v ≠ 1) :
    HasDerivAt (fun v ↦ dS2Null u v)
      ((2 / (1 - u * v) ^ 2) • ![nullCharge u 0, nullCharge u 1, -nullCharge u 2]) v := by
  have h1 : v * u ≠ 1 := by rwa [mul_comm]
  have hl := hasDerivAt_dS2Null_left (u := v) (v := u) h1
  have hs : (fun v ↦ dS2Null u v) =
      fun v ↦ ![dS2Null v u 0, dS2Null v u 1, -dS2Null v u 2] := by
    funext w; rw [dS2Null_swap w u]
  rw [hs, hasDerivAt_pi]
  rw [hasDerivAt_pi] at hl
  intro i
  fin_cases i
  · exact (hl 0).congr_deriv (by simp [nullCharge, mul_comm u v])
  · exact (hl 1).congr_deriv (by simp [nullCharge, mul_comm u v])
  · exact (hl 2).fun_neg.congr_deriv (by simp [nullCharge, mul_comm u v])

/-- Pulled-back metric: `η` of the chart differential is `-4 du dv / (1 - u v)²`
(both sides junk `0` on `u v = 1`). -/
lemma η_dS2Null_differential (u v du dv : ℝ) :
    η (du • ((2 / (1 - u * v) ^ 2) • nullCharge v) +
        dv • ((2 / (1 - u * v) ^ 2) • ![nullCharge u 0, nullCharge u 1, -nullCharge u 2])) =
      -4 * du * dv / (1 - u * v) ^ 2 := by
  rcases eq_or_ne (1 - u * v) 0 with h' | h'
  · simp [h']
  have h'' : 1 - v * u ≠ 0 := by rwa [mul_comm]
  rw [η_apply]; simp [nullCharge]; field_simp; ring

/-- `η (n v, ∂_v X) = -1`: the `vv` equation picks up exactly `g ρ v` in the Duhamel formula.
The hypothesis is forced: on `u v = 1` the scalar is the junk `2 / 0 = 0`. -/
lemma associated_η_nullCharge_derivRight {u v : ℝ} (h : u * v ≠ 1) :
    associated η (nullCharge v)
      ((2 / (1 - u * v) ^ 2) • ![nullCharge u 0, nullCharge u 1, -nullCharge u 2]) = -1 := by
  have h' : 1 - u * v ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have h'' : 1 - v * u ≠ 0 := by rwa [mul_comm]
  rw [associated_η_apply]; simp [nullCharge]; field_simp; ring

/-- `toSl2` entrywise, the simp normal form for traces and determinants. -/
@[simp] lemma toSl2_apply (x : Fin 3 → ℝ) : toSl2 x = !![x 1, x 2 - x 0; x 0 + x 2, -x 1] := rfl

/-- `toSl2` lands in `sl₂(ℝ)`. -/
lemma trace_toSl2 (x : Fin 3 → ℝ) : (toSl2 x).trace = 0 := by
  simp [Matrix.trace_fin_two_of]

/-- `-det` on `sl₂` pulls back to `η`. With `trace_toSl2`, the discriminant
`tr² - 4 det` of `toSl2 Y` is `4 η Y`: the causal type of `Y` is the sign of the discriminant
of `toSl2 Y`. -/
lemma det_toSl2 (x : Fin 3 → ℝ) : (toSl2 x).det = -η x := by
  rw [η_apply]; simp [Matrix.det_fin_two_of]; ring

/-- The trace form of `sl₂` is `2 η`, the polarization of `det_toSl2`. -/
lemma trace_toSl2_mul_toSl2 (x y : Fin 3 → ℝ) :
    (toSl2 x * toSl2 y).trace = 2 * associated η x y := by
  rw [associated_η_apply]; simp [Matrix.trace_fin_two]; ring

/-- `Y` is read off the entries `(0, 0)`, `(0, 1)`, `(1, 0)` of `toSl2 Y`; with
`range_toSl2`, `toSl2` is a linear isomorphism onto `sl₂(ℝ)`. -/
lemma toSl2_injective : Function.Injective toSl2 := by
  intro x y hxy
  have h00 := congrFun (congrFun hxy 0) 0
  have h01 := congrFun (congrFun hxy 0) 1
  have h10 := congrFun (congrFun hxy 1) 0
  simp at h00 h01 h10
  ext i; fin_cases i <;> simp <;> linarith

/-- Every traceless `2 × 2` real matrix is `toSl2 Y` for
`Y = ((A₁₀ - A₀₁)/2, A₀₀, (A₀₁ + A₁₀)/2)`. -/
lemma range_toSl2 :
    LinearMap.range toSl2 = LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℝ ℝ) := by
  ext A
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.traceLinearMap_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ trace_toSl2 x, fun hA ↦ ⟨![(A 1 0 - A 0 1) / 2, A 0 0,
    (A 0 1 + A 1 0) / 2], ?_⟩⟩
  rw [Matrix.trace_fin_two] at hA
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- A unit shock at `s` is the point-mass moment `s H - s² E + F`. -/
lemma toSl2_nullCharge (s : ℝ) : toSl2 (nullCharge s) = !![s, -s ^ 2; 1, -s] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nullCharge] <;> ring

/-- Killing charges of a pulse: `∫ ρ • n = ((M₀ + M₂)/2, M₁, (M₀ - M₂)/2)` with
`M_j = ∫ s^j ρ s`, for any measure `μ`; a Dirac `μ` is a single shock. Integrability is forced:
for `ρ = 1/s` on `[0, 1]` with Lebesgue `μ` the left side is junk `0` while `M₁ = 1`. -/
lemma integral_smul_nullCharge {μ : MeasureTheory.Measure ℝ} {ρ : ℝ → ℝ} {a b : ℝ}
    (hρ : IntervalIntegrable ρ μ a b) :
    ∫ s in a..b, ρ s • nullCharge s ∂μ =
      ![((∫ s in a..b, ρ s ∂μ) + ∫ s in a..b, s ^ 2 * ρ s ∂μ) / 2, ∫ s in a..b, s * ρ s ∂μ,
        ((∫ s in a..b, ρ s ∂μ) - ∫ s in a..b, s ^ 2 * ρ s ∂μ) / 2] := by
  have h0 : IntervalIntegrable (fun s ↦ ρ s) μ a b := hρ
  have h2 : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) μ a b :=
    hρ.continuousOn_mul (continuous_pow 2).continuousOn
  have hvec : IntervalIntegrable (fun s ↦ ρ s • nullCharge s) μ a b := by
    refine hρ.smul_continuousOn (Continuous.continuousOn (continuous_pi fun i ↦ ?_))
    fin_cases i <;> simp [nullCharge] <;> fun_prop
  ext i
  have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)
    |>.intervalIntegral_comp_comm hvec
  simp only [ContinuousLinearMap.proj_apply] at hc
  rw [← hc]
  fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul, nullCharge]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Nat.succ_eq_add_one, Nat.reduceAdd]
    rw [← intervalIntegral.integral_add h0 h2, ← intervalIntegral.integral_div]
    congr 1; ext s; ring
  · simp [nullCharge, mul_comm]
  · simp only [Pi.smul_apply, smul_eq_mul, nullCharge]
    simp only [Fin.reduceFinMk, Matrix.cons_val, Nat.succ_eq_add_one, Nat.reduceAdd]
    rw [← intervalIntegral.integral_sub h0 h2, ← intervalIntegral.integral_div]
    congr 1; ext s; ring

/-- Algebraic core of the post-pulse vacuum: the post-pulse charge `Y = Φ e₁ + g Q` ([CK], (4.65)),
with `Q` the moment vector of `integral_smul_nullCharge`, is `(g (M₀ + M₂)/2, A, g (M₀ - M₂)/2)`,
`A = Φ + g M₁`, and its dilaton is the post-pulse vacuum (both sides junk `0` on `u v = 1`). -/
lemma associated_η_postPulse_dS2Null (Φ g M₀ M₁ M₂ u v : ℝ) :
    associated η (Φ • Pi.single 1 1 + g • ![(M₀ + M₂) / 2, M₁, (M₀ - M₂) / 2]) (dS2Null u v) =
      ((Φ + g * M₁) * (1 + u * v) - g * (M₀ * v + M₂ * u)) / (1 - u * v) := by
  rw [associated_η_apply]; simp [dS2Null, div_eq_mul_inv]; ring

/-- The post-pulse invariant: `C = η (Y, Y) = A² - g² M₀ M₂` for `Y = Φ e₁ + g Q` (the
vacuum invariant `κ = b² - a₊ a₋` of [HZ], §3). It concerns the ambient post-pulse
vacuum, not the observer's continuation. -/
lemma η_postPulse (Φ g M₀ M₁ M₂ : ℝ) :
    η (Φ • Pi.single 1 1 + g • ![(M₀ + M₂) / 2, M₁, (M₀ - M₂) / 2]) =
      (Φ + g * M₁) ^ 2 - g ^ 2 * M₀ * M₂ := by
  rw [η_apply]; simp; ring

/-- The post-pulse charge in `sl₂` is `Φ H + g N` with `N = M₁ H - M₂ E + M₀ F`; a single shock,
`M_j = s^j`, is `toSl2_nullCharge`. By `det_toSl2`, its `-det` is the `C` of
`η_postPulse`. -/
lemma toSl2_postPulse (Φ g M₀ M₁ M₂ : ℝ) :
    toSl2 (Φ • Pi.single 1 1 + g • ![(M₀ + M₂) / 2, M₁, (M₀ - M₂) / 2]) =
      !![Φ + g * M₁, -(g * M₂); g * M₀, -(Φ + g * M₁)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring

end

end PseudoRiemannian.JT
