/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Relativity.General.JT.DeSitter
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.OpenSubset
public import Mathlib.Analysis.Convex.PathConnected

/-!
# The null chart of de Sitter space

The null coordinates `(u, v)`, in which `ds² = -4 du dv / (1 - u v)²`, cover the half
`X¹ > -1` of `dS₂`, the image of the patch `u v < 1` under the embedding `dS2Null`.

## i. Overview

They are read
off the embedding by `u = (X⁰ + X²) / (1 + X¹)` and `v = (X⁰ - X²) / (1 + X¹)`, so they are
restrictions of smooth functions of `ℝ³`. The facts the dilaton equation uses are the frame facts
of the null generator `n(v) = nullCharge v` of the line `v = const`: it is orthogonal to the point
(`associated_η_nullCharge_nullV_self`), and its pairing with a tangent vector is minus the
differential of `v` (`associated_η_nullCharge_nullV`). The patch is open and preconnected. On the
domain `u v < 1` with the metric `-4 du dv / (1 - u v)²`, the chart `(u, v) ↦ dS2Null u v` is a
local isometry onto the patch.

* `PseudoRiemannian.JT.nullU`, `nullV`: the null coordinates as functions on `ℝ³`.
* `PseudoRiemannian.JT.nullPatch`: the half `X¹ > -1` of `dS₂`.
* `nullForm`, `nullDomain`, `nullMetric`: the metric `-4 du dv / (1 - u v)²` on `u v < 1`.
* `nullChart`: the null chart `(u, v) ↦ dS2Null u v`, a `C¹` map from the null domain to `dS₂`.

## ii. Key results

* `nullU_dS2Null`, `nullV_dS2Null`, `dS2Null_nullU_nullV`, `nullU_mul_nullV_lt_one`: the null
  coordinates invert `dS2Null` between `u v < 1` and the patch.
* `hasFDerivAt_nullV`, `contDiffOn_nullV`: `v` is smooth on `X¹ > -1`.
* `associated_η_nullCharge_nullV_self`, `associated_η_nullCharge_nullV`: the frame facts.
* `isOpen_nullPatch`, `isPreconnected_nullPatch`.
* `contMDiffAt_nullV`, `mvfderiv_nullV`, `associated_η_nullCharge_mvfderiv`: `v` is analytic on
  the patch of `dS₂`, and the frame fact for tangent vectors of `dS₂`.
* `exists_nullChart_eq`, `isIsometricImmersion_nullChart`: the null chart covers the patch and is
  a local isometry.

## iii. Table of contents

- A. The null chart of de Sitter space
- B. The null coordinate on `dS₂`
- C. The null metric and the null chart

## iv. References

* `Mathlib.Analysis.Convex.PathConnected`
-/

/-!
## A. The null chart of de Sitter space
-/

open QuadraticMap Set PseudoRiemannian
open scoped Manifold ContDiff

namespace PseudoRiemannian.JT

@[expose] public section

/-- The null coordinate `u = (X⁰ + X²) / (1 + X¹)` (junk `0` on `X¹ = -1`). -/
noncomputable def nullU (x : Fin 3 → ℝ) : ℝ := (x 0 + x 2) / (1 + x 1)

/-- The null coordinate `v = (X⁰ - X²) / (1 + X¹)` (junk `0` on `X¹ = -1`). -/
noncomputable def nullV (x : Fin 3 → ℝ) : ℝ := (x 0 - x 2) / (1 + x 1)

/-- The _null patch_: the half `X¹ > -1` of `dS₂`, the image of `u v < 1` under `dS2Null`. -/
def nullPatch : Set dS₂ := {x | -1 < (x : Fin 3 → ℝ) 1}

/-- The differential of `nullV` at `x` with `1 + X¹ ≠ 0`:
`w ↦ (w⁰ - w²) / (1 + x¹) - (x⁰ - x²) w¹ / (1 + x¹)²`. -/
noncomputable def nullVDeriv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (1 + x 1)⁻¹ • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) -
    ((x 0 - x 2) / (1 + x 1) ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1

/-- The differential of `nullU` at `x` with `1 + X¹ ≠ 0`:
`w ↦ (w⁰ + w²) / (1 + x¹) - (x⁰ + x²) w¹ / (1 + x¹)²`. -/
noncomputable def nullUDeriv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (1 + x 1)⁻¹ • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) -
    ((x 0 + x 2) / (1 + x 1) ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1

end

public section

lemma nullU_dS2Null {u v : ℝ} (h : u * v ≠ 1) : nullU (dS2Null u v) = u := by
  have h' : 1 - u * v ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  simp only [nullU, dS2Null, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

lemma nullV_dS2Null {u v : ℝ} (h : u * v ≠ 1) : nullV (dS2Null u v) = v := by
  have h' : 1 - u * v ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  simp only [nullV, dS2Null, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- On `dS₂`, `u v = (X¹ - 1) / (X¹ + 1)`, so `1 - u v = 2 / (1 + X¹)`. -/
lemma one_sub_nullU_mul_nullV {x : Fin 3 → ℝ} (hx : η x = 1) (h1 : -1 < x 1) :
    1 - nullU x * nullV x = 2 / (1 + x 1) := by
  have h1' : 1 + x 1 ≠ 0 := by linarith
  rw [η_apply] at hx
  simp only [nullU, nullV]
  field_simp
  linear_combination hx

lemma nullU_mul_nullV_lt_one {x : Fin 3 → ℝ} (hx : η x = 1) (h1 : -1 < x 1) :
    nullU x * nullV x < 1 := by
  have h := one_sub_nullU_mul_nullV hx h1
  have : 0 < 2 / (1 + x 1) := div_pos two_pos (by linarith)
  linarith

/-- The null coordinates invert the chart on the patch: `dS2Null (u x) (v x) = x`. -/
lemma dS2Null_nullU_nullV {x : Fin 3 → ℝ} (hx : η x = 1) (h1 : -1 < x 1) :
    dS2Null (nullU x) (nullV x) = x := by
  have h1' : 1 + x 1 ≠ 0 := by linarith
  have hd := one_sub_nullU_mul_nullV hx h1
  have hη := hx
  rw [η_apply] at hη
  ext i
  fin_cases i <;> simp only [dS2Null, hd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> simp only [nullU, nullV] <;> field_simp
  · ring
  · linear_combination (-1 : ℝ) * hη
  · ring

lemma hasFDerivAt_nullV {x : Fin 3 → ℝ} (h1 : 1 + x 1 ≠ 0) :
    HasFDerivAt nullV (nullVDeriv x) x := by
  let p (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hn : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0 - y 2) (p 0 - p 2) x :=
    (p 0).hasFDerivAt.fun_sub (p 2).hasFDerivAt
  have hd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (1 + y 1)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((1 + x 1) ^ 2)⁻¹)).comp (p 1)) x :=
    (hasFDerivAt_inv h1).comp x ((p 1).hasFDerivAt.const_add 1)
  refine (hn.fun_mul hd).congr_fderiv ?_
  ext w
  simp only [nullVDeriv, p, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp
  ring

lemma hasFDerivAt_nullU {x : Fin 3 → ℝ} (h1 : 1 + x 1 ≠ 0) :
    HasFDerivAt nullU (nullUDeriv x) x := by
  let p (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hn : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0 + y 2) (p 0 + p 2) x :=
    (p 0).hasFDerivAt.fun_add (p 2).hasFDerivAt
  have hd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (1 + y 1)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((1 + x 1) ^ 2)⁻¹)).comp (p 1)) x :=
    (hasFDerivAt_inv h1).comp x ((p 1).hasFDerivAt.const_add 1)
  refine (hn.fun_mul hd).congr_fderiv ?_
  ext w
  simp only [nullUDeriv, p, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp
  ring

lemma contDiffOn_nullV : ContDiffOn ℝ ω nullV {x : Fin 3 → ℝ | -1 < x 1} := by
  refine ContDiffOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  simp only [mem_ofPred_eq] at hx
  linarith

lemma contDiffOn_nullU : ContDiffOn ℝ ω nullU {x : Fin 3 → ℝ | -1 < x 1} := by
  refine ContDiffOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  simp only [mem_ofPred_eq] at hx
  linarith

/-- The null generator is orthogonal to the point: a shock on the line `v = s` does not source
the dilaton on that line (`associated_η_nullCharge_dS2Null_self`). -/
lemma associated_η_nullCharge_nullV_self {x : Fin 3 → ℝ} (hx : η x = 1) (h1 : -1 < x 1) :
    associated η (nullCharge (nullV x)) x = 0 := by
  conv_lhs => rw [← dS2Null_nullU_nullV hx h1]
  rw [nullV_dS2Null (nullU_mul_nullV_lt_one hx h1).ne]
  exact associated_η_nullCharge_dS2Null_self _ _

/-- Frame fact: for `w` tangent to `dS₂` at `x` (`η (x, w) = 0`), the pairing of the null
generator `n(v x)` with `w` is minus the differential of `v`: `η (n, ∂_u X) = 0` and
`η (n, ∂_v X) = -1` (`associated_η_nullCharge_derivRight`). -/
lemma associated_η_nullCharge_nullV {x w : Fin 3 → ℝ} (hx : η x = 1) (h1 : -1 < x 1)
    (hw : associated η x w = 0) :
    associated η (nullCharge (nullV x)) w = -nullVDeriv x w := by
  have h1' : 1 + x 1 ≠ 0 := by linarith
  have hη := hx
  rw [η_apply] at hη
  rw [associated_η_apply] at hw
  rw [← sub_eq_zero, sub_neg_eq_add]
  have key : (associated η (nullCharge (nullV x)) w + nullVDeriv x w) * (2 * (1 + x 1) ^ 2) =
      2 * (x 0 - x 2) * (-(x 0 * w 0) + x 1 * w 1 + x 2 * w 2) +
        (w 2 - w 0) * (-x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1) := by
    rw [associated_η_apply]
    simp only [nullVDeriv, nullCharge, nullV, sub_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [hw, hη, sub_self, mul_zero, mul_zero, add_zero] at key
  exact (mul_eq_zero.mp key).resolve_right (by positivity)

lemma isOpen_nullPatch : IsOpen nullPatch :=
  isOpen_lt continuous_const ((continuous_apply 1).comp continuous_subtype_val)

lemma continuousOn_dS2Null :
    ContinuousOn (fun p : ℝ × ℝ ↦ dS2Null p.1 p.2) {p | p.1 * p.2 ≠ 1} := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  have hden : ∀ p ∈ {p : ℝ × ℝ | p.1 * p.2 ≠ 1}, 1 - p.1 * p.2 ≠ 0 :=
    fun p hp ↦ sub_ne_zero.mpr (Ne.symm hp)
  fin_cases i <;> simp only [dS2Null, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> exact ContinuousOn.div (by fun_prop) (by fun_prop) hden

/-- The null patch is preconnected: it is the image of the star-shaped region `u v < 1`. -/
lemma isPreconnected_nullPatch : IsPreconnected nullPatch := by
  have hS : IsPreconnected {p : ℝ × ℝ | p.1 * p.2 < 1} := by
    refine (StarConvex.isPathConnected (a := 0) ?_ (by simp)).isConnected.isPreconnected
    intro p hp a b ha hb hab
    simp only [mem_ofPred_eq, smul_zero, zero_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hp ⊢
    have hb1 : b * b ≤ 1 := by nlinarith
    rw [show b * p.1 * (b * p.2) = b * b * (p.1 * p.2) by ring]
    rcases le_or_gt (p.1 * p.2) 0 with h | h
    · linarith [mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg b) h]
    · linarith [mul_le_of_le_one_left h.le hb1]
  have himg : Subtype.val '' nullPatch =
      (fun p : ℝ × ℝ ↦ dS2Null p.1 p.2) '' {p | p.1 * p.2 < 1} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyη := mem_dS2_iff.mp y.2
      exact ⟨(nullU y, nullV y), nullU_mul_nullV_lt_one hyη hy, dS2Null_nullU_nullV hyη hy⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨dS2Null p.1 p.2, dS2Null_mem hp.ne⟩, ?_, rfl⟩
      exact (neg_one_lt_dS2Null_one_iff hp.ne).mpr hp
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
  exact hS.image _ (continuousOn_dS2Null.mono fun p hp ↦ (show p.1 * p.2 < 1 from hp).ne)

/-!
## B. The null coordinate on `dS₂`
-/

lemma mem_nullPatch_iff {x : dS₂} : x ∈ nullPatch ↔ -1 < (x : Fin 3 → ℝ) 1 := Iff.rfl

/-- `v` is analytic on the null patch, as a function on `dS₂`. -/
lemma contMDiffAt_nullV {x : dS₂} (hx : x ∈ nullPatch) {m : ℕ∞ω} :
    ContMDiffAt (𝓡 2) 𝓘(ℝ) m (fun y : dS₂ ↦ nullV y) x := by
  have hopen : IsOpen {y : Fin 3 → ℝ | -1 < y 1} := isOpen_lt continuous_const (continuous_apply 1)
  have h := (contDiffOn_nullV.contDiffAt (hopen.mem_nhds hx)).of_le (m := m) le_top
  exact (contMDiffAt_iff_contDiffAt.mpr h).comp x (contMDiff_coe_pseudosphere x)

/-- The differential of `v` on `dS₂` is `nullVDeriv` of the differential of the inclusion. -/
lemma mvfderiv_nullV {x : dS₂} (hx : x ∈ nullPatch) (b : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) (fun y : dS₂ ↦ nullV y) x b =
      nullVDeriv x (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x b) := by
  have h1 : 1 + (x : Fin 3 → ℝ) 1 ≠ 0 := by
    have := mem_nullPatch_iff.mp hx
    linarith
  have hd := (hasFDerivAt_nullV h1).differentiableAt
  have := mvfderiv_comp_apply (g := nullV) (f := ((↑) : dS₂ → Fin 3 → ℝ)) x
    hd.mdifferentiableAt ((contMDiff_coe_pseudosphere (m := 1) x).mdifferentiableAt one_ne_zero) b
  rw [mvfderiv_eq_fderiv, (hasFDerivAt_nullV h1).fderiv] at this
  exact this

/-- `u` is analytic on the null patch, as a function on `dS₂`. -/
lemma contMDiffAt_nullU {x : dS₂} (hx : x ∈ nullPatch) {m : ℕ∞ω} :
    ContMDiffAt (𝓡 2) 𝓘(ℝ) m (fun y : dS₂ ↦ nullU y) x := by
  have hopen : IsOpen {y : Fin 3 → ℝ | -1 < y 1} := isOpen_lt continuous_const (continuous_apply 1)
  have h := (contDiffOn_nullU.contDiffAt (hopen.mem_nhds hx)).of_le (m := m) le_top
  exact (contMDiffAt_iff_contDiffAt.mpr h).comp x (contMDiff_coe_pseudosphere x)

/-- The differential of `u` on `dS₂` is `nullUDeriv` of the differential of the inclusion. -/
lemma mvfderiv_nullU {x : dS₂} (hx : x ∈ nullPatch) (b : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) (fun y : dS₂ ↦ nullU y) x b =
      nullUDeriv x (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x b) := by
  have h1 : 1 + (x : Fin 3 → ℝ) 1 ≠ 0 := by
    have := mem_nullPatch_iff.mp hx
    linarith
  have hd := (hasFDerivAt_nullU h1).differentiableAt
  have := mvfderiv_comp_apply (g := nullU) (f := ((↑) : dS₂ → Fin 3 → ℝ)) x
    hd.mdifferentiableAt ((contMDiff_coe_pseudosphere (m := 1) x).mdifferentiableAt one_ne_zero) b
  rw [mvfderiv_eq_fderiv, (hasFDerivAt_nullU h1).fderiv] at this
  exact this

/-- Frame fact on `dS₂`: the null generator pairs with a tangent vector `b` to minus the
differential of `v`, `η (n(v x), dι b) = -dv(b)`. -/
lemma associated_η_nullCharge_mvfderiv {x : dS₂} (hx : x ∈ nullPatch)
    (b : TangentSpace (𝓡 2) x) :
    associated η (nullCharge (nullV x)) (mvfderiv (𝓡 2) ((↑) : dS₂ → Fin 3 → ℝ) x b) =
      -mvfderiv (𝓡 2) (fun y : dS₂ ↦ nullV y) x b := by
  rw [mvfderiv_nullV hx]
  exact associated_η_nullCharge_nullV (mem_dS2_iff.mp x.2) hx
    (inner_mvfderiv_coe_pseudosphere x b)

end

/-!
## C. The null metric and the null chart
-/

@[expose] public section

/-- The _null form_ `-2 (a₁ b₂ + a₂ b₁) / (1 - u v)²` at `p = (u, v)`: the metric
`ds² = -4 du dv / (1 - u v)²` of `dS₂` in null coordinates (`nullForm_apply`). -/
noncomputable def nullForm (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (-2 / (1 - p.1 * p.2) ^ 2) •
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ))

/-- The _null domain_ `u v < 1`, the domain of the null coordinates. -/
def nullDomain : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{p | p.1 * p.2 < 1}, isOpen_lt (continuous_fst.mul continuous_snd) continuous_const⟩

end

public section

lemma nullForm_apply (p a b : ℝ × ℝ) :
    nullForm p a b = -2 * (a.1 * b.2 + a.2 * b.1) / (1 - p.1 * p.2) ^ 2 := by
  simp [nullForm]
  ring

lemma mem_nullDomain {p : ℝ × ℝ} : p ∈ nullDomain ↔ p.1 * p.2 < 1 := Iff.rfl

lemma one_sub_ne_zero_of_mem_nullDomain {p : ℝ × ℝ} (hp : p ∈ nullDomain) :
    1 - p.1 * p.2 ≠ 0 :=
  sub_ne_zero.mpr (ne_of_gt hp)

lemma contDiffOn_nullForm : ContDiffOn ℝ ∞ nullForm nullDomain := by
  rw [contDiffOn_clm_apply]
  intro a
  rw [contDiffOn_clm_apply]
  intro b
  refine ContDiffOn.congr ?_ fun p _ ↦ nullForm_apply p a b
  exact contDiffOn_const.div (by fun_prop) fun p hp ↦
    pow_ne_zero 2 (one_sub_ne_zero_of_mem_nullDomain hp)

lemma nullForm_comm (p a b : ℝ × ℝ) : nullForm p a b = nullForm p b a := by
  rw [nullForm_apply, nullForm_apply]
  ring

lemma eq_zero_of_nullForm {p : ℝ × ℝ} (hp : p ∈ nullDomain) {a : ℝ × ℝ}
    (ha : ∀ b, nullForm p a b = 0) : a = 0 := by
  have hD := pow_ne_zero 2 (one_sub_ne_zero_of_mem_nullDomain hp)
  have h1 := ha (1, 0)
  have h2 := ha (0, 1)
  rw [nullForm_apply] at h1 h2
  simp only [mul_zero, mul_one, zero_add, add_zero] at h1 h2
  refine Prod.ext ?_ ?_
  · simpa [hD] using h2
  · simpa [hD] using h1

end

@[expose] public section

/-- The metric `-4 du dv / (1 - u v)²` on the null domain, through
`Opens.metricOfContDiffOn`. -/
noncomputable def nullMetric : PseudoRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ nullDomain :=
  nullDomain.metricOfContDiffOn nullForm (fun _ _ _ ↦ nullForm_comm _ _ _)
    (fun x _ hv ↦ eq_zero_of_nullForm x.2 hv) contDiffOn_nullForm

/-- The fibres of the tangent bundle of the null domain carry `nullMetric`. -/
noncomputable scoped instance instPseudoInnerProductSpaceNullDomain (p : nullDomain) :
    PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :=
  nullMetric.toPseudoInnerProductSpace p

scoped instance instIsContMDiffPseudoRiemannianBundleNullDomain :
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : nullDomain → Type _) :=
  nullMetric.isContMDiffPseudoRiemannianBundle

end

public section

/-- The metric of the null domain is the null form, read through the chart frame. -/
lemma inner_nullDomain (p : nullDomain) (a b : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    pseudoInner ℝ a b = nullForm p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p a)
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p b) :=
  rfl

lemma contDiffOn_dS2Null_prod :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ dS2Null p.1 p.2) nullDomain := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  have hden : ∀ p ∈ nullDomain, 1 - p.1 * p.2 ≠ 0 := fun p hp ↦
    one_sub_ne_zero_of_mem_nullDomain hp
  fin_cases i <;> simp only [dS2Null, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> exact ContDiffOn.div (by fun_prop) (by fun_prop) hden

end

@[expose] public section

/-- The _null chart_ `(u, v) ↦ dS2Null u v` of `dS₂` on the null domain. -/
noncomputable def nullChart : C^1⟮𝓘(ℝ, ℝ × ℝ), nullDomain; 𝓡 2, dS₂⟯ :=
  ⟨Set.codRestrict (fun p : nullDomain ↦ dS2Null p.1.1 p.1.2) dS₂ fun p ↦ dS2Null_mem p.2.ne,
    ContMDiff.codRestrict_pseudosphere (fun p : nullDomain ↦
      (contDiffOn_dS2Null_prod.contDiffAt (nullDomain.isOpen.mem_nhds p.2)).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ ∞) |>.contMDiffAt.comp p contMDiff_subtype_val.contMDiffAt) _⟩

end

public section

@[simp]
lemma coe_nullChart (p : nullDomain) : (nullChart p : Fin 3 → ℝ) = dS2Null p.1.1 p.1.2 :=
  rfl

lemma contMDiff_nullChart : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ nullChart :=
  ContMDiff.codRestrict_pseudosphere (fun p : nullDomain ↦
    (contDiffOn_dS2Null_prod.contDiffAt (nullDomain.isOpen.mem_nhds p.2)).contMDiffAt.comp p
      contMDiff_subtype_val.contMDiffAt) _

lemma nullChart_mem_nullPatch (p : nullDomain) : nullChart p ∈ nullPatch :=
  (neg_one_lt_dS2Null_one_iff p.2.ne).mpr p.2

/-- Every point of the null patch is in the image of the null chart. -/
lemma exists_nullChart_eq {x : dS₂} (hx : x ∈ nullPatch) : ∃ p, nullChart p = x :=
  ⟨⟨(nullU x, nullV x), nullU_mul_nullV_lt_one (mem_dS2_iff.mp x.2) hx⟩,
    Subtype.ext (dS2Null_nullU_nullV (mem_dS2_iff.mp x.2) hx)⟩

/-- The partial derivatives of the chart are `∂_u X` and `∂_v X` of `hasDerivAt_dS2Null_left`
and `hasDerivAt_dS2Null_right`. -/
lemma fderiv_dS2Null_prod {p : ℝ × ℝ} (hp : p ∈ nullDomain) (a : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ dS2Null q.1 q.2) p a =
      a.1 • ((2 / (1 - p.1 * p.2) ^ 2) • nullCharge p.2) +
        a.2 • ((2 / (1 - p.1 * p.2) ^ 2) •
          ![nullCharge p.1 0, nullCharge p.1 1, -nullCharge p.1 2]) := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ dS2Null q.1 q.2) p :=
    (contDiffOn_dS2Null_prod.contDiffAt (nullDomain.isOpen.mem_nhds hp)).differentiableAt
      (by norm_num)
  have hu : fderiv ℝ (fun q : ℝ × ℝ ↦ dS2Null q.1 q.2) p (1, 0) =
      (2 / (1 - p.1 * p.2) ^ 2) • nullCharge p.2 := by
    have h := hd.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact h.unique (hasDerivAt_dS2Null_left (ne_of_lt hp))
  have hv : fderiv ℝ (fun q : ℝ × ℝ ↦ dS2Null q.1 q.2) p (0, 1) =
      (2 / (1 - p.1 * p.2) ^ 2) • ![nullCharge p.1 0, nullCharge p.1 1, -nullCharge p.1 2] := by
    have h := hd.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    exact h.unique (hasDerivAt_dS2Null_right (ne_of_lt hp))
  rw [show a = a.1 • ((1 : ℝ), (0 : ℝ)) + a.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
    map_smul, map_smul, hu, hv]
  simp

/-- The pulled-back metric `η (dX a, dX b) = -2 (a₁ b₂ + a₂ b₁) / (1 - u v)²`: the polar form
of `η_dS2Null_differential`. -/
lemma associated_η_fderiv_dS2Null_prod {p : ℝ × ℝ} (hp : p ∈ nullDomain) (a b : ℝ × ℝ) :
    associated η (fderiv ℝ (fun q : ℝ × ℝ ↦ dS2Null q.1 q.2) p a)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ dS2Null q.1 q.2) p b) = nullForm p a b := by
  have hD := one_sub_ne_zero_of_mem_nullDomain hp
  rw [fderiv_dS2Null_prod hp, fderiv_dS2Null_prod hp, associated_η_apply, nullForm_apply]
  simp only [nullCharge, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

attribute [local instance] PseudoRiemannian.tangentPseudoInnerProductSpace in
/-- The null chart is a local isometry from `(u v < 1, -4 du dv / (1 - u v)²)` onto the null
patch of `dS₂`. -/
lemma isIsometricImmersion_nullChart :
    IsIsometricImmersion 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ nullChart := by
  have hι := isIsometricImmersion_coe_pseudosphere (V := Fin 3 → ℝ) (c := 1) (n := 2)
  refine IsIsometricImmersion.of_comp hι (.of_inner_mvfderiv
    ((contMDiff_coe_pseudosphere (m := ∞)).comp contMDiff_nullChart) fun p a b ↦ ?_)
    contMDiff_nullChart (by simp)
  change pseudoInner ℝ (mvfderiv 𝓘(ℝ, ℝ × ℝ) ((fun q : ℝ × ℝ ↦ dS2Null q.1 q.2) ∘ Subtype.val) p a)
    (mvfderiv 𝓘(ℝ, ℝ × ℝ) ((fun q : ℝ × ℝ ↦ dS2Null q.1 q.2) ∘ Subtype.val) p b) = _
  rw [TopologicalSpace.Opens.mvfderiv_comp_val, TopologicalSpace.Opens.mvfderiv_comp_val,
    inner_eq_associated_η, associated_η_fderiv_dS2Null_prod p.2]
  rfl

end

end PseudoRiemannian.JT
