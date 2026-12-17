/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import Mathlib.LinearAlgebra.Center
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.DensityForm
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.OrientationOn
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.VolumeDensity
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Killing
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.HodgeStar

/-!
# Area on a pseudo-Riemannian surface

## i. Overview

The area of a moving frame has logarithmic derivative equal to the trace of the
connection matrix in that frame. This holds in every signature and for any
metric-compatible connection. The oriented area form ω defines an endomorphism J by
`ω(u, Jv) = g(u, v)`. It squares to the identity on a Lorentzian surface and to minus
the identity on a definite surface. The two trace terms in the derivative of J cancel.

## ii. Key results

* `CovariantDerivative.IsPseudoMetricCompatible.mvfderiv_area` computes the
  derivative of the metric volume density evaluated on a pair of vector fields.
* `ofDensity_areaDual` fixes the normalization of J.
* `inner_areaDual_areaDual` computes the pairing of two dual vectors.
* `cov_areaDual` shows that taking the area dual commutes with covariant differentiation.
* `lieDerivativeMetric_areaDual_gradient_eq_zero_iff` characterizes when the area dual
  of a gradient satisfies the Killing equation.

## iii. Table of contents

- A. Differentiating a two-frame
- B. The dual of a vector on an oriented surface
- C. Parallelism of the area dual
- D. Area duals of gradients

## iv. References

The area is the metric density of `Manifold.volumeDensity`.
-/

public section

open Bundle Module NormedSpace Filter FiberBundle CovariantDerivative PseudoRiemannian
  PseudoInnerProductSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology

/-!
## A. Differentiating a two-frame
-/

private lemma deriv_sqrt_abs_mul {t : ℝ} (ht : t ≠ 0) :
    deriv (fun s : ℝ ↦ √|s|) t * (2 * t) = √|t| := by
  have he := (Real.hasDerivAt_sqrt (abs_ne_zero.mpr ht)).comp t (hasDerivAt_abs ht)
  have hs : 0 < √|t| := Real.sqrt_pos.2 (abs_pos.2 ht)
  have hsign : (SignType.sign t : ℝ) * t = |t| := by
    rcases ht.lt_or_gt with h | h
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_pos h]
  rw [show deriv (fun s : ℝ ↦ √|s|) t = 1 / (2 * √|t|) * (SignType.sign t : ℝ)
    from he.deriv]
  field_simp
  rw [Real.sq_sqrt (abs_nonneg t)]
  linear_combination hsign

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [Fact (finrank ℝ E = 2)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {X Y Z : Π x : M, TangentSpace I x} {x : M}

local notation "μ" => Manifold.volumeDensity (n := 2) I (fun x : M ↦
  (pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))

omit [IsManifold I 1 M] [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
private lemma area_eq_sqrt_abs (hi : LinearIndependent ℝ ![X x, Y x]) :
    let D := fun y ↦ pseudoInner ℝ (X y) (X y) * pseudoInner ℝ (Y y) (Y y) -
      pseudoInner ℝ (X y) (Y y) * pseudoInner ℝ (X y) (Y y)
    (fun y ↦ μ y ![X y, Y y]) = (fun y ↦ √|D y|) ∧ D x ≠ 0 := by
  let D := fun y ↦ pseudoInner ℝ (X y) (X y) * pseudoInner ℝ (Y y) (Y y) -
    pseudoInner ℝ (X y) (Y y) * pseudoInner ℝ (X y) (Y y)
  have hμ : (fun y ↦ μ y ![X y, Y y]) = fun y ↦ √|D y| := by
    funext y
    rw [Manifold.volumeDensity_apply, Matrix.det_fin_two]
    have hi (a b : TangentSpace I y) : (pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) a b = pseudoInner ℝ a b :=
      pseudoInnerSL_apply a b
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hi, D,
      real_pseudoInner_comm (X y) (Y y)]
  have hn : D x ≠ 0 := by
    have hm : μ x ![X x, Y x] ≠ 0 :=
      (Manifold.volumeDensity_ne_zero_iff I _ x _).mpr
        ⟨hi, fun v hv ↦ PseudoInnerProductSpace.pseudoInner_nondegenerate v hv⟩
    rw [congrFun hμ x] at hm
    intro hz
    simp [hz] at hm
  exact ⟨hμ, hn⟩

/-- The area of a frame changes at the trace rate. The frame need not be orthogonal
and either vector may be null. -/
lemma CovariantDerivative.IsPseudoMetricCompatible.mvfderiv_area
    (hc : cov.IsPseudoMetricCompatible) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hi : LinearIndependent ℝ ![X x, Y x]) (u : TangentSpace I x) {a b c d : ℝ}
    (h₁ : cov X x u = a • X x + b • Y x) (h₂ : cov Y x u = c • X x + d • Y x) :
    MDiffAt (fun y ↦ μ y ![X y, Y y]) x ∧
      mvfderiv I (fun y ↦ μ y ![X y, Y y]) x u = (a + d) * μ x ![X x, Y x] := by
  let D := fun y ↦ pseudoInner ℝ (X y) (X y) * pseudoInner ℝ (Y y) (Y y) -
    pseudoInner ℝ (X y) (Y y) * pseudoInner ℝ (X y) (Y y)
  obtain ⟨hμ, hn⟩ := area_eq_sqrt_abs hi
  have hxx := hX.pseudoInner_bundle hX
  have hyy := hY.pseudoInner_bundle hY
  have hxy := hX.pseudoInner_bundle hY
  have hd : MDiffAt D x := (hxx.mul hyy).sub (hxy.mul hxy)
  have hs := (Real.hasDerivAt_sqrt (abs_ne_zero.mpr hn)).comp (D x) (hasDerivAt_abs hn)
  have hd' : mvfderiv I D x u = 2 * D x * (a + d) := by
    have hx := hc.mvfderiv_inner_eq (fun _ ↦ u) hX hX
    have hy := hc.mvfderiv_inner_eq (fun _ ↦ u) hY hY
    have hz := hc.mvfderiv_inner_eq (fun _ ↦ u) hX hY
    beta_reduce at hx hy hz
    have he : D =
        ((fun y ↦ pseudoInner ℝ (X y) (X y)) * fun y ↦ pseudoInner ℝ (Y y) (Y y)) -
        ((fun y ↦ pseudoInner ℝ (X y) (Y y)) * fun y ↦ pseudoInner ℝ (X y) (Y y)) := rfl
    conv_lhs => rw [he]
    rw [mvfderiv_sub (hxx.mul hyy) (hxy.mul hxy), mvfderiv_mul hxx hyy, mvfderiv_mul hxy hxy]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, D, hx, hy, hz, h₁, h₂,
      pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, real_pseudoInner_comm (X x) (Y x)]
    ring
  rw [hμ]
  refine ⟨hs.differentiableAt.comp_mdifferentiableAt hd, ?_⟩
  rw [mvfderiv_comp_apply_eq_deriv_mul (g := fun s : ℝ ↦ √|s|)
    hs.differentiableAt hd, hd', ← mul_assoc, deriv_sqrt_abs_mul hn, mul_comm, congrFun hμ x]

end

/-!
## B. The dual of a vector on an oriented surface
-/

private lemma det_smul_contraction {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin 2) ℝ V) (l : V →ₗ[ℝ] ℝ) (u v : V) :
    e.det ![u, v] • (l (e 0) • e 1 + (-l (e 1)) • e 0) =
      l u • v + (-l v) • u := by
  have he (w : V) : w = e.repr w 0 • e 0 + e.repr w 1 • e 1 := by
    simpa only [Fin.sum_univ_two] using (e.sum_repr w).symm
  rw [e.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  conv_rhs => rw [he u, he v]
  simp only [map_add, map_smul, smul_eq_mul]
  module

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] [Fact (finrank ℝ E = 2)]
  {x : M}

local notation "μ" => Manifold.volumeDensity (n := 2) I (fun x : M ↦
  (pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))
local notation "𝐞" => finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = 2)

/-- The vector obtained by contracting the metric dual of `z` into the oriented unit
bivector. The frame formula `volumeDensity_smul_areaDual` shows independence of the
model basis. -/
noncomputable def areaDual (o : Orientation ℝ E (Fin 2)) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  let p : TangentSpace I x := 𝐞 0
  let q : TangentSpace I x := 𝐞 1
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (o.frameSign 𝐞 * μ x 𝐞)⁻¹ •
        (pseudoInner ℝ z p • q + (-pseudoInner ℝ z q) • p)
      map_add' := by
        intro u v
        simp only [pseudoInner_add_left]
        module
      map_smul' := by
        intro c u
        simp only [real_pseudoInner_smul_left, RingHom.id_apply]
        module }

lemma area_ne_zero_iff (u v : TangentSpace I x) :
    μ x ![u, v] ≠ 0 ↔ LinearIndependent ℝ ![u, v] := by
  rw [Manifold.volumeDensity_ne_zero_iff]
  exact and_iff_left (fun w hw ↦ PseudoInnerProductSpace.pseudoInner_nondegenerate w hw)

/-- The oriented area of any pair scales the dual to its alternating contraction. -/
private lemma ofDensity_smul_areaDual (o : Orientation ℝ E (Fin 2))
    (z u v : TangentSpace I x) :
    DifferentialForm.ofDensity I μ x o ![u, v] • areaDual o z =
      pseudoInner ℝ z u • v + (-pseudoInner ℝ z v) • u := by
  have he : μ x 𝐞 ≠ 0 :=
    (Manifold.volumeDensity_ne_zero_iff I _ x _).mpr
      ⟨𝐞.linearIndependent, fun w hw ↦ PseudoInnerProductSpace.pseudoInner_nondegenerate w hw⟩
  have hdet := det_smul_contraction 𝐞 (pseudoInnerSL (𝕜 := ℝ) z).toLinearMap u v
  let p : TangentSpace I x := 𝐞 0
  let q : TangentSpace I x := 𝐞 1
  have hz : areaDual o z = (o.frameSign 𝐞 * μ x 𝐞)⁻¹ •
      (pseudoInner ℝ z p • q + (-pseudoInner ℝ z q) • p) := rfl
  rw [DifferentialForm.ofDensity_apply, hz, smul_eq_mul, smul_smul]
  have hscale : (o.frameSign 𝐞 * 𝐞.det ![u, v] * μ x 𝐞) * (o.frameSign 𝐞 * μ x 𝐞)⁻¹ =
      𝐞.det ![u, v] := by
    field_simp [o.frameSign_ne_zero 𝐞]
  exact (congrArg (fun c : ℝ ↦ c •
    (pseudoInner ℝ z p • q + (-pseudoInner ℝ z q) • p)) hscale).trans hdet

/-- In an arbitrary pair of tangent vectors, including dependent pairs. -/
lemma volumeDensity_smul_areaDual (o : Orientation ℝ E (Fin 2)) (z u v : TangentSpace I x) :
    μ x ![u, v] • areaDual o z =
      o.frameSign ![u, v] • (pseudoInner ℝ z u • v + (-pseudoInner ℝ z v) • u) := by
  have hw := congrArg (fun ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin 2) ↦
    ρ x ![u, v]) (DifferentialForm.orientedDensity_ofDensity I (ρ := μ) fun _ ↦ o)
  beta_reduce at hw
  rw [DifferentialForm.orientedDensity_apply] at hw
  rw [← hw, smul_eq_mul, mul_smul, ofDensity_smul_areaDual]
  rfl

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
private lemma span_pair (u v : TangentSpace I x) (hi : LinearIndependent ℝ ![u, v])
    (w : TangentSpace I x) : ∃ a b : ℝ, w = a • u + b • v := by
  have ht := hi.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin 2).trans
    (show finrank ℝ (TangentSpace I x) = 2 from (Fact.out : finrank ℝ E = 2)).symm)
  let e := Basis.mk hi ht.ge
  refine ⟨e.repr w 0, e.repr w 1, ?_⟩
  have h := (e.sum_repr w).symm
  rw [Fin.sum_univ_two] at h
  simpa only [e, Basis.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- The area dual is skew for the metric, in both signatures. -/
lemma areaDual_skew (o : Orientation ℝ E (Fin 2)) (u v : TangentSpace I x) :
    pseudoInner ℝ (areaDual o u) v + pseudoInner ℝ u (areaDual o v) = 0 := by
  let p : TangentSpace I x := 𝐞 0
  let q : TangentSpace I x := 𝐞 1
  have he (z : TangentSpace I x) : areaDual o z =
      (o.frameSign 𝐞 * μ x 𝐞)⁻¹ • (pseudoInner ℝ z p • q + (-pseudoInner ℝ z q) • p) := rfl
  simp only [he, real_pseudoInner_smul_left, pseudoInner_smul_right,
    pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_comm v p,
    real_pseudoInner_comm v q]
  ring

@[simp] lemma inner_areaDual_self (o : Orientation ℝ E (Fin 2)) (u : TangentSpace I x) :
    pseudoInner ℝ (areaDual o u) u = 0 := by
  have h := areaDual_skew o u u
  rw [real_pseudoInner_comm (areaDual o u) u] at h
  linarith only [h]

/-- The area dual is a complex structure on a definite plane and an involution on a
Lorentzian plane. The sign is the same index sign as in the Hodge star. -/
lemma areaDual_areaDual (o : Orientation ℝ E (Fin 2)) (u : TangentSpace I x) :
    areaDual o (areaDual o u) = -((-1 : ℝ) ^ index (TangentSpace I x)) • u := by
  have hd : finrank ℝ (TangentSpace I x) = 2 := (Fact.out : finrank ℝ E = 2)
  have he : ∃ e : Basis (Fin 2) ℝ (TangentSpace I x),
      metricForm.IsOrthoᵢ e ∧ (∀ i, |pseudoInner ℝ (e i) (e i)| = 1) ∧
        (-1 : ℝ) ^ index (TangentSpace I x) = ∏ i, pseudoInner ℝ (e i) (e i) := by
    rw [← hd]
    obtain ⟨e, ho, hn⟩ := exists_basis_isOrthoᵢ_abs_eq_one (V := TangentSpace I x)
    exact ⟨e, ho, hn, neg_one_pow_index_eq_prod ho hn⟩
  obtain ⟨e, ho, hn, hi⟩ := he
  let : Nonempty (Basis (Fin 2) ℝ (TangentSpace I x)) := ⟨e⟩
  have hp : ![e 0, e 1] = ⇑e := by
    funext i
    fin_cases i <;> rfl
  have hr : μ x ![e 0, e 1] = 1 := by
    rw [hp]
    refine Manifold.volumeDensity_eq_one I _ _ _ _ (fun i j ↦ ?_) hn
    split_ifs with h
    · subst j
      rfl
    · exact ho h
  let s := o.frameSign ![e 0, e 1]
  have hs : s * s = 1 := o.frameSign_mul_self_of_ne_zero
    (fun h ↦ o.frameSign_ne_zero e ((congrArg o.frameSign hp).symm.trans h))
  have h (z : TangentSpace I x) : areaDual o z =
      s • (pseudoInner ℝ z (e 0) • e 1 + (-pseudoInner ℝ z (e 1)) • e 0) := by
    simpa only [hr, one_smul] using volumeDensity_smul_areaDual o z (e 0) (e 1)
  have h₀ : pseudoInner ℝ (e 0) (e 1) = 0 := ho (by decide : (0 : Fin 2) ≠ 1)
  have h₁ : pseudoInner ℝ (e 1) (e 0) = 0 := ho (by decide : (1 : Fin 2) ≠ 0)
  have hu : u = e.repr u 0 • e 0 + e.repr u 1 • e 1 := by
    simpa only [Fin.sum_univ_two] using (e.sum_repr u).symm
  have hp₀ := h (e 0)
  have hp₁ := h (e 1)
  simp only [h₀, h₁, neg_zero, zero_smul, add_zero, zero_add] at hp₀ hp₁
  rw [hu, hi, Fin.prod_univ_two]
  simp only [map_add, map_smul, hp₀, hp₁]
  conv_rhs => rw [← one_smul ℝ ((-_) • _), ← hs]
  module

/-- Dualizing both arguments multiplies the metric by the signature sign. -/
lemma inner_areaDual_areaDual (o : Orientation ℝ E (Fin 2)) (u v : TangentSpace I x) :
    pseudoInner ℝ (areaDual o u) (areaDual o v) =
      (-1 : ℝ) ^ index (TangentSpace I x) * pseudoInner ℝ u v := by
  have h := areaDual_skew o u (areaDual o v)
  rw [areaDual_areaDual, pseudoInner_smul_right] at h
  linarith only [h]

@[simp] lemma areaDual_eq_zero_iff (o : Orientation ℝ E (Fin 2)) (u : TangentSpace I x) :
    areaDual o u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.symm ▸ map_zero _⟩
  have he := areaDual_areaDual o u
  rw [h, map_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num)))

/-- The oriented metric area of `(u, Jv)` is the pairing of `u` and `v`. This fixes
both the normalization and the sign of the dual, including in Lorentzian signature. -/
lemma ofDensity_areaDual (o : Orientation ℝ E (Fin 2)) (u v : TangentSpace I x) :
    DifferentialForm.ofDensity I μ x o ![u, areaDual o v] = pseudoInner ℝ u v := by
  by_cases hv : v = 0
  · rw [hv, map_zero, pseudoInner_zero_right]
    exact (DifferentialForm.ofDensity I μ x o).toAlternatingMap.map_coord_zero 1 rfl
  apply smul_left_injective ℝ (mt (areaDual_eq_zero_iff o v).mp hv)
  beta_reduce
  rw [ofDensity_smul_areaDual, real_pseudoInner_comm (areaDual o v) v, inner_areaDual_self,
    neg_zero, zero_smul, add_zero, real_pseudoInner_comm u v]

/-- On a surface an endomorphism followed by the area dual is skew exactly when
the endomorphism is scalar. This test does not require the endomorphism to be symmetric. -/
lemma areaDual_skew_iff (o : Orientation ℝ E (Fin 2))
    (A : TangentSpace I x →L[ℝ] TangentSpace I x) :
    (∀ u v, pseudoInner ℝ (areaDual o (A u)) v + pseudoInner ℝ u (areaDual o (A v)) = 0) ↔
      ∃ c : ℝ, ∀ u, A u = c • u := by
  constructor
  · intro h
    have hc (v : TangentSpace I x) : ¬ LinearIndependent ℝ ![v, A v] := by
      intro hi
      have hv := h v v
      rw [real_pseudoInner_comm (areaDual o (A v)) v] at hv
      have hz : pseudoInner ℝ (areaDual o (A v)) v = 0 := by linarith only [hv]
      have he := volumeDensity_smul_areaDual o (areaDual o (A v)) v (A v)
      rw [hz, inner_areaDual_self, neg_zero, zero_smul, zero_smul, add_zero, smul_zero] at he
      have h₀ := (smul_eq_zero.mp he).resolve_left ((area_ne_zero_iff _ _).mpr hi)
      simp only [areaDual_eq_zero_iff] at h₀
      exact hi.ne_zero 1 h₀
    obtain ⟨c, he⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
      (f := A.toLinearMap) hc
    exact ⟨c, fun u ↦ LinearMap.congr_fun he u⟩
  · rintro ⟨c, hc⟩ u v
    rw [hc, hc, map_smul, map_smul, real_pseudoInner_smul_left,
      pseudoInner_smul_right, ← mul_add, areaDual_skew, mul_zero]

/-!
## C. Parallelism of the area dual
-/

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {X Y Z : Π x : M, TangentSpace I x} {o : M → Orientation ℝ E (Fin 2)} {U : Set M}

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
private lemma chartFrame (ho : Manifold.IsOrientationOn I o U) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ (X Y : Π y : M, TangentSpace I y) (s : ℝ),
      CMDiffAt 1 (T% X) x ∧ CMDiffAt 1 (T% Y) x ∧ LinearIndependent ℝ ![X x, Y x] ∧
        ∀ᶠ y in 𝓝 x, (o y).frameSign ![X y, Y y] = s := by
  let b : Fin 2 → Π y : M, TangentSpace I y := fun i y ↦ tangentCoordChange I x y y (𝐞 i)
  have hd (i : Fin 2) : CMDiffAt 1 (T% (b i)) x := by
    rw [contMDiffAt_section_iff]
    refine (contMDiffAt_const (c := 𝐞 i)).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
    exact (tangentCoordChange_comp (I := I) (w := x) (x := y) (y := x) (z := y) (v := 𝐞 i)
      ⟨⟨hy, mem_extChartAt_source y⟩, hy⟩).trans (tangentCoordChange_self hy)
  have hb (y : M) : ![b 0 y, b 1 y] = ⇑(tangentCoordChange I x y y) ∘ ⇑𝐞 := by
    funext i
    fin_cases i <;> rfl
  refine ⟨b 0, b 1, (o x).frameSign 𝐞, hd 0, hd 1, ?_, ?_⟩
  · have he : ![b 0 x, b 1 x] = (⇑𝐞 : Fin 2 → TangentSpace I x) :=
      (hb x).trans (funext fun _ ↦ tangentCoordChange_self (mem_extChartAt_source x))
    rw [he]
    exact 𝐞.linearIndependent
  · filter_upwards [ho.eventually_eq I hU hx, extChartAt_source_mem_nhds (I := I) x]
      with y h hy
    refine (congrArg (o y).frameSign (hb y)).trans ?_
    rw [← h]
    exact Orientation.frameSign_ite_comp _
      (Manifold.det_tangentCoordChange_ne_zero I ⟨hy, mem_extChartAt_source y⟩) _

omit [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
/-- The area dual preserves C¹ regularity, including at the zeros of the field. -/
lemma _root_.ContMDiffAt.areaDual (hZ : CMDiffAt 1 (T% Z) x)
    (ho : Manifold.IsOrientationOn I o U) (hU : IsOpen U) (hx : x ∈ U) :
    CMDiffAt 1 (T% (fun y ↦ areaDual (o y) (Z y))) x := by
  obtain ⟨X, Y, s, hX, hY, hi, hs⟩ := chartFrame ho hU hx
  let r := fun y ↦ μ y ![X y, Y y]
  have hr : r x ≠ 0 := (area_ne_zero_iff _ _).mpr hi
  have hd : CMDiffAt 1 r x := by
    obtain ⟨he, hn⟩ := area_eq_sqrt_abs hi
    have hxy := hX.pseudoInner_bundle hY
    have hD := ((hX.pseudoInner_bundle hX).mul (hY.pseudoInner_bundle hY)).sub (hxy.mul hxy)
    unfold r
    rw [he]
    have hs := (Real.contDiffAt_sqrt (n := 1) (abs_ne_zero.mpr hn)).comp _ (contDiffAt_abs hn)
    have h := hs.contMDiffAt.comp x hD
    exact h
  have hW := ((hZ.pseudoInner_bundle hX).smul_section hY).add_section
    ((hZ.pseudoInner_bundle hY).neg.smul_section hX)
  have hc := (contMDiffAt_const (c := s)).smul_section hW
  refine ((hd.inv₀ hr).smul_section hc).congr_of_eventuallyEq ?_
  filter_upwards [hs, hd.continuousAt.eventually_ne hr] with y hy hy'
  apply congrArg (TotalSpace.mk' E y)
  exact (inv_smul_smul₀ hy' _).symm.trans (congrArg ((r y)⁻¹ • ·)
    ((volumeDensity_smul_areaDual (o y) (Z y) (X y) (Y y)).trans (by rw [hy]; rfl)))

omit [Fact (finrank ℝ E = 2)] in
private lemma cov_contraction (hc : cov.IsPseudoMetricCompatible)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (u : TangentSpace I x) {a b c d : ℝ}
    (h₁ : cov X x u = a • X x + b • Y x) (h₂ : cov Y x u = c • X x + d • Y x) :
    let W := (fun y ↦ pseudoInner ℝ (Z y) (X y)) • Y + (fun y ↦ -pseudoInner ℝ (Z y) (Y y)) • X
    MDiffAt (T% W) x ∧ cov W x u =
      pseudoInner ℝ (cov Z x u) (X x) • Y x + (-pseudoInner ℝ (cov Z x u) (Y x)) • X x +
        (a + d) • W x := by
  have hx := hZ.pseudoInner_bundle hX
  have hy : MDiffAt (fun y ↦ -pseudoInner ℝ (Z y) (Y y)) x := (hZ.pseudoInner_bundle hY).neg
  have hd := hx.smul_section hY
  have he := hy.smul_section hX
  refine ⟨mdifferentiableAt_add_section hd he, ?_⟩
  have h₃ := hc.mvfderiv_inner_eq (fun _ ↦ u) hZ hX
  have h₄ := hc.mvfderiv_inner_eq (fun _ ↦ u) hZ hY
  beta_reduce at h₃ h₄
  have h := cov.isCovariantDerivativeOnUniv
  rw [h.add hd he, h.leibniz hY hx, h.leibniz hX hy]
  have hs (g : M → ℝ) (V : Π y : M, TangentSpace I y) : (g • V) x = g x • V x := rfl
  simp only [add_apply, smul_apply, smulRight_apply, mvfderiv_fun_neg, neg_apply, h₃, h₄,
    h₁, h₂, pseudoInner_add_right, pseudoInner_smul_right, Pi.add_apply, hs]
  module

/-- The area dual is parallel for every metric-compatible connection. In particular
the derivative formula holds at a zero of the vector field. -/
lemma cov_areaDual (hc : cov.IsPseudoMetricCompatible) (ho : Manifold.IsOrientationOn I o U)
    (hU : IsOpen U) (hx : x ∈ U) (hZ : MDiffAt (T% Z) x) :
    let K := fun y ↦ areaDual (o y) (Z y)
    MDiffAt (T% K) x ∧ ∀ u : TangentSpace I x, cov K x u = areaDual (o x) (cov Z x u) := by
  obtain ⟨X, Y, s, hX', hY', hi, hs⟩ := chartFrame ho hU hx
  have hX := hX'.mdifferentiableAt one_ne_zero
  have hY := hY'.mdifferentiableAt one_ne_zero
  let r := fun y ↦ μ y ![X y, Y y]
  let K := fun y ↦ areaDual (o y) (Z y)
  let W := (fun y ↦ pseudoInner ℝ (Z y) (X y)) • Y + (fun y ↦ -pseudoInner ℝ (Z y) (Y y)) • X
  have hr : r x ≠ 0 := (area_ne_zero_iff _ _).mpr hi
  have he : ∀ᶠ y in 𝓝 x, r y • K y = s • W y := by
    filter_upwards [hs] with y hy
    rw [← hy]
    exact volumeDensity_smul_areaDual (o y) (Z y) (X y) (Y y)
  have he' (u : TangentSpace I x) : MDiffAt (T% K) x ∧
      cov K x u = areaDual (o x) (cov Z x u) := by
    obtain ⟨a, b, h₁⟩ := span_pair _ _ hi (cov X x u)
    obtain ⟨c, d, h₂⟩ := span_pair _ _ hi (cov Y x u)
    obtain ⟨hd, hd'⟩ := hc.mvfderiv_area hX hY hi u h₁ h₂
    obtain ⟨hw, hw'⟩ := cov_contraction hc hX hY hZ u h₁ h₂
    have hw₁ : MDiffAt (T% (s • W)) x :=
      (mdifferentiableAt_const (c := s)).smul_section hw
    have hk : MDiffAt (T% K) x := by
      have hinv : MDiffAt (fun y ↦ (r y)⁻¹) x :=
        (differentiableAt_inv hr).comp_mdifferentiableAt hd
      refine (hinv.smul_section hw₁).congr_of_eventuallyEq ?_
      filter_upwards [he, hd.continuousAt.eventually_ne hr] with y hy hy'
      exact congrArg (TotalSpace.mk' E y) (by
        show K y = (r y)⁻¹ • (s • W y)
        rw [← hy, inv_smul_smul₀ hy'])
    refine ⟨hk, smul_right_injective (TangentSpace I x) hr ?_⟩
    have h := cov.isCovariantDerivativeOnUniv
    have e := h.congr_of_eventuallyEq (hd.smul_section hk) hw₁ univ_mem he
    rw [h.leibniz hk hd, h.smul_const s hw] at e
    have ht := congrArg (fun L ↦ L u) e
    have h₃ : r x • areaDual (o x) (cov Z x u) =
        s • (pseudoInner ℝ (cov Z x u) (X x) • Y x +
          (-pseudoInner ℝ (cov Z x u) (Y x)) • X x) := by
      rw [← hs.self_of_nhds]
      exact volumeDensity_smul_areaDual (o x) (cov Z x u) (X x) (Y x)
    have h₄ : mvfderiv I r x u = (a + d) * r x := hd'
    have h₅ : cov W x u = pseudoInner ℝ (cov Z x u) (X x) • Y x +
        (-pseudoInner ℝ (cov Z x u) (Y x)) • X x + (a + d) • W x := hw'
    simp only [add_apply, smul_apply, smulRight_apply] at ht
    rw [h₄, mul_smul, he.self_of_nhds, h₅, smul_add, smul_comm s (a + d), ← h₃] at ht
    exact add_right_cancel ht
  exact ⟨(he' 0).1, fun u ↦ (he' u).2⟩

/-!
## D. Area duals of gradients
-/

omit [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- The area dual of a gradient is tangent to the level sets, even at a null gradient. -/
lemma mvfderiv_areaDual_gradient (o : Orientation ℝ E (Fin 2)) (f : M → ℝ) (x : M) :
    mvfderiv I f x (areaDual o (gradient I f x)) = 0 := by
  rw [← inner_gradient_right, inner_areaDual_self]

/-- A pure-trace Hessian determines the derivative of the area dual of the gradient,
without a torsion condition on the connection. -/
lemma cov_areaDual_gradient_of_hessian (hc : cov.IsPseudoMetricCompatible)
    (ho : Manifold.IsOrientationOn I o U) (hU : IsOpen U) (hx : x ∈ U)
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) {c : ℝ}
    (h : (cov.hessian (trivial I M ℝ) f x :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = c • pseudoInnerSL)
    (u : TangentSpace I x) :
    cov (fun y ↦ areaDual (o y) (gradient I f y)) x u = c • areaDual (o x) u := by
  obtain ⟨_, he⟩ := cov_areaDual hc ho hU hx hf.mdifferentiableAt_gradient
  rw [he, hc.cov_gradient hf, h, comp_apply, smul_apply, map_smul, sharpL_pseudoInnerSL,
    map_smul]

variable [IsManifold I 2 M]

/-- The area dual of a gradient satisfies the Killing equation precisely where the Hessian
is a scalar multiple of the metric. No division by the gradient is involved. -/
lemma lieDerivativeMetric_areaDual_gradient_eq_zero_iff (hc : cov.IsPseudoLeviCivitaConnection)
    (ho : Manifold.IsOrientationOn I o U) (hU : IsOpen U) (hx : x ∈ U)
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    lieDerivativeMetric I (fun y ↦ areaDual (o y) (gradient I f y)) x = 0 ↔
      ∃ c : ℝ, ∀ u v : TangentSpace I x,
        (cov.hessian (trivial I M ℝ) f x u v : ℝ) = c * pseudoInner ℝ u v := by
  obtain ⟨hd, hk⟩ := cov_areaDual hc.isPseudoMetricCompatible ho hU hx
    hf.mdifferentiableAt_gradient
  refine Iff.trans ?_ ((areaDual_skew_iff (o x) (cov (gradient I f) x)).trans ?_)
  · constructor
    · intro h u v
      have he := lieDerivativeMetric_eq_cov hc.isPseudoMetricCompatible hc.torsion hd u v
      rw [h, hk, hk] at he
      exact he.symm
    · intro h
      ext u v
      rw [lieDerivativeMetric_eq_cov hc.isPseudoMetricCompatible hc.torsion hd, hk, hk, h]
      rfl
  · refine exists_congr fun c ↦ forall_congr' fun u ↦ ?_
    constructor
    · intro h v
      rw [hc.isPseudoMetricCompatible.hessian_eq_inner_cov_gradient hf, h,
        real_pseudoInner_smul_left]
    · intro h
      apply ext_pseudoInner_right (𝕜 := ℝ)
      intro v
      rw [← hc.isPseudoMetricCompatible.hessian_eq_inner_cov_gradient hf,
        real_pseudoInner_smul_left]
      exact h v

end PseudoRiemannian
