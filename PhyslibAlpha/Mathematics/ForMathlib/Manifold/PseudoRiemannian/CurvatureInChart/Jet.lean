/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart

/-!
# The scalar curvature in a chart and the 2-jet of the metric

For a field of forms `g : E → (E →L E →L ℝ)` of class `C²` near `z`, invertible at `z`, the
derivative of the Christoffel symbols at `z` is read off the Koszul formula: differentiating
`g(Γ(v, w), c) = (∂_v g(w, c) + ∂_w g(v, c) - ∂_c g(v, w)) / 2` gives
`g(∂_u Γ(v, w), c) = (∂_u ∂_v g(w, c) + ∂_u ∂_w g(v, c) - ∂_u ∂_c g(v, w)) / 2 - ∂_u g(Γ(v, w), c)`
(`apply_fderiv_christoffel_apply`).

## i. Overview

So `Γ`, `∂Γ`, the Riemann and Ricci tensors and the scalar
curvature at `z` depend only on the 2-jet `(g z, ∂g z, ∂∂g z)`
(`scalarCurvatureInChart_eq_of_jet`), and the scalar curvature of `g` at `z` is that of the
quadratic form with the same 2-jet, a polynomial in the jet (`scalarCurvatureInChart_eq_jetForm`).

* `PseudoRiemannian.formJet e g z`: the 2-jet of `g` at `z` in the coordinates of a basis `e`.
* `PseudoRiemannian.jetForm e a z`: the quadratic field of forms with prescribed 2-jet `a` at `z`.

**Implementation notes**

The second derivatives enter through the scalar functions `y ↦ g y a b`, so no tower of more than
two continuous linear maps is formed. Invertibility of `g z` is what lets `∂Γ` be read off the
Koszul formula.

## ii. Key results

* `PseudoRiemannian.apply_fderiv_christoffel_apply`: the derivative of the Christoffel symbols.
* `PseudoRiemannian.fderiv_christoffel_eq_of_jet`, `scalarCurvatureInChart_eq_of_jet`: `∂Γ` and
  the scalar curvature at `z` depend only on the 2-jet of the form.
* `PseudoRiemannian.scalarCurvatureInChart_eq_jetForm`,
  `scalarCurvatureInChart_add_smul_eq_jetForm`: a `C²` form, or a linear family `G + s H` of them,
  has the scalar curvature of the quadratic form with its 2-jet.
* `PseudoRiemannian.contDiff_jetForm`, `contDiffAt_formJet`: `jetForm` is polynomial in the jet,
  the centre and the point, and the 2-jet of a `C²` form is continuous.

## iii. Table of contents

- A. The scalar curvature in a chart and the 2-jet of the metric
- B. The quadratic form with a prescribed 2-jet

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart`
-/

/-!
## A. The scalar curvature in a chart and the 2-jet of the metric
-/

open ContinuousLinearMap Module
open scoped ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

public section

omit [FiniteDimensional ℝ E] in
/-- The Christoffel symbols of a `C²` form are `C¹` at a point of invertibility. -/
lemma contDiffAt_christoffel {g : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E} (hg : ContDiffAt ℝ 2 g z)
    (hinv : (g z).IsInvertible) : ContDiffAt ℝ 1 (christoffel g) z :=
  ContDiffAt.christoffel (hg.of_le (by norm_num)) hinv

omit [FiniteDimensional ℝ E] in
/-- The scalar functions `y ↦ g y a b` of a `C^n` form are `C^n`. -/
lemma contDiffAt_apply_apply {g : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E} {n : ℕ∞ω}
    (hg : ContDiffAt ℝ n g z) (a b : E) : ContDiffAt ℝ n (fun y ↦ g y a b) z :=
  (hg.clm_apply contDiffAt_const).clm_apply contDiffAt_const

omit [FiniteDimensional ℝ E] in
/-- The partial derivatives `y ↦ ∂_v g(a, b)(y)` of a `C²` form are differentiable. -/
lemma differentiableAt_fderiv_apply_apply {g : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hg : ContDiffAt ℝ 2 g z) (a b v : E) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun y' ↦ g y' a b) y v) z :=
  (((contDiffAt_apply_apply hg a b).fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiffAt_const).differentiableAt one_ne_zero

/-- The derivative of the Christoffel symbols, from the Koszul formula: for `g` of class `C²`
at `z` and invertible there, `g(∂_u Γ(v, w), c)` is
`(∂_u ∂_v g(w, c) + ∂_u ∂_w g(v, c) - ∂_u ∂_c g(v, w)) / 2 - ∂_u g(Γ(v, w), c)`. -/
lemma apply_fderiv_christoffel_apply {g : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hg : ContDiffAt ℝ 2 g z) (hinv : (g z).IsInvertible) (u v w c : E) :
    g z (fderiv ℝ (fun y ↦ christoffel g y v w) z u) c =
      (fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ g y' w c) y v) z u +
          fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ g y' v c) y w) z u -
          fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ g y' v w) y c) z u) / 2 -
        fderiv ℝ g z u (christoffel g z v w) c := by
  have hinvev : ∀ᶠ y in 𝓝 z, (g y).IsInvertible :=
    hg.continuousAt.eventually hinv.eventually_nhds
  have hdev : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hk : (fun y ↦ g y (christoffel g y v w) c) =ᶠ[𝓝 z] fun y ↦
      (fderiv ℝ (fun y' ↦ g y' w c) y v + fderiv ℝ (fun y' ↦ g y' v c) y w -
        fderiv ℝ (fun y' ↦ g y' v w) y c) * 2⁻¹ := by
    filter_upwards [hinvev, hdev] with y hy hd
    rw [apply_christoffel hy, fderiv_apply₂ hd, fderiv_apply₂ hd, fderiv_apply₂ hd,
      div_eq_mul_inv]
  have hΓ : DifferentiableAt ℝ (fun y ↦ christoffel g y v w) z :=
    (((contDiffAt_christoffel hg hinv).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have hgd : HasFDerivAt g (fderiv ℝ g z) z := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have h1 := ((hgd.clm_apply hΓ.hasFDerivAt).clm_apply (hasFDerivAt_const c z)).fderiv
  have hA := differentiableAt_fderiv_apply_apply hg w c v
  have hB := differentiableAt_fderiv_apply_apply hg v c w
  have hC := differentiableAt_fderiv_apply_apply hg v w c
  have h2 := (((hA.hasFDerivAt.add hB.hasFDerivAt).sub hC.hasFDerivAt).mul_const (2⁻¹ : ℝ)).fderiv
  have key := congrArg (fun L : E →L[ℝ] ℝ ↦ L u) ((h1.symm.trans hk.fderiv_eq).trans h2)
  simp only [add_apply, sub_apply, comp_apply, flip_apply, zero_apply, zero_add, map_zero,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at key
  rw [div_eq_mul_inv]
  linarith

/-- The derivative of the Christoffel symbols depends on the 2-jet: two `C²` forms with the
same value, first derivative and second partial derivatives at `z`, invertible there, have the
same `∂Γ` at `z`. -/
lemma fderiv_christoffel_eq_of_jet {g₁ g₂ : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (h₁ : ContDiffAt ℝ 2 g₁ z) (h₂ : ContDiffAt ℝ 2 g₂ z) (hinv : (g₁ z).IsInvertible)
    (h0 : g₁ z = g₂ z) (h1 : fderiv ℝ g₁ z = fderiv ℝ g₂ z)
    (h2 : ∀ u v a b, fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ g₁ y' a b) y v) z u =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ g₂ y' a b) y v) z u) :
    fderiv ℝ (christoffel g₁) z = fderiv ℝ (christoffel g₂) z := by
  have hinv₂ : (g₂ z).IsInvertible := h0 ▸ hinv
  have hΓ : christoffel g₁ z = christoffel g₂ z := by
    ext u v
    rw [christoffel_apply, christoffel_apply, h0, h1]
  ext u v w
  rw [fderiv_christoffel_apply ((contDiffAt_christoffel h₁ hinv).differentiableAt one_ne_zero),
    fderiv_christoffel_apply ((contDiffAt_christoffel h₂ hinv₂).differentiableAt one_ne_zero)]
  refine hinv.injective (ContinuousLinearMap.ext fun c ↦ ?_)
  rw [apply_fderiv_christoffel_apply h₁ hinv, h0, apply_fderiv_christoffel_apply h₂ hinv₂,
    h2, h2, h2, h1, hΓ]

/-- The scalar curvature in a chart depends only on the 2-jet of the form: two `C²` forms with
the same value, first derivative and second partial derivatives at `z`, invertible there, have the
same `scalarCurvatureInChart` at `z`. -/
lemma scalarCurvatureInChart_eq_of_jet {g₁ g₂ : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (h₁ : ContDiffAt ℝ 2 g₁ z) (h₂ : ContDiffAt ℝ 2 g₂ z) (hinv : (g₁ z).IsInvertible)
    (h0 : g₁ z = g₂ z) (h1 : fderiv ℝ g₁ z = fderiv ℝ g₂ z)
    (h2 : ∀ u v a b, fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ g₁ y' a b) y v) z u =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ g₂ y' a b) y v) z u) :
    scalarCurvatureInChart g₁ z = scalarCurvatureInChart g₂ z := by
  have hΓ : christoffel g₁ z = christoffel g₂ z := by
    ext u v
    rw [christoffel_apply, christoffel_apply, h0, h1]
  have hDΓ := fderiv_christoffel_eq_of_jet h₁ h₂ hinv h0 h1 h2
  have hR (v w : E) : riemannInChartLM g₁ z v w = riemannInChartLM g₂ z v w := by
    ext u
    simp only [riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk, hDΓ, hΓ]
  have hRic : ricciInChart g₁ z = ricciInChart g₂ z := by
    ext v w
    rw [ricciInChart_apply, ricciInChart_apply, hR]
  rw [scalarCurvatureInChart, scalarCurvatureInChart, hRic, h0]

end

/-!
## B. The quadratic form with a prescribed 2-jet
-/

section JetForm

variable {n : ℕ} (e : Basis (Fin n) ℝ E)

@[expose] public section

/-- The quadratic field of forms with a prescribed 2-jet `a = (a₀, (a₁ᵢ), (a₂ᵢⱼ))` at `z`, in
the coordinates `cᵢ` of the basis `e`: `a₀ + Σᵢ cᵢ(y - z) a₁ᵢ + ½ Σᵢⱼ cᵢ(y - z) cⱼ(y - z) a₂ᵢⱼ`. It
is polynomial in `(a, z, y)`. -/
noncomputable def jetForm (a : (E →L[ℝ] E →L[ℝ] ℝ) × (Fin n → E →L[ℝ] E →L[ℝ] ℝ) ×
    (Fin n → Fin n → E →L[ℝ] E →L[ℝ] ℝ)) (z y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  a.1 + ∑ i, e.equivFunL (y - z) i • a.2.1 i +
    (2⁻¹ : ℝ) • ∑ i, ∑ j, (e.equivFunL (y - z) i * e.equivFunL (y - z) j) • a.2.2 i j

/-- The 2-jet of a field of forms at `z`, in the coordinates of the basis `e`:
`(g z, (∂ᵢ g z), (∂ᵢ ∂ⱼ g z))`. -/
noncomputable def formJet (g : E → E →L[ℝ] E →L[ℝ] ℝ) (z : E) :
    (E →L[ℝ] E →L[ℝ] ℝ) × (Fin n → E →L[ℝ] E →L[ℝ] ℝ) × (Fin n → Fin n → E →L[ℝ] E →L[ℝ] ℝ) :=
  (g z, fun i ↦ fderiv ℝ g z (e i), fun i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (e j)) z (e i))

end

public section

omit [FiniteDimensional ℝ E] in
/-- `jetForm` evaluated on a pair of vectors. -/
lemma jetForm_apply (a : (E →L[ℝ] E →L[ℝ] ℝ) × (Fin n → E →L[ℝ] E →L[ℝ] ℝ) ×
    (Fin n → Fin n → E →L[ℝ] E →L[ℝ] ℝ)) (z y u v : E) :
    jetForm e a z y u v = a.1 u v + ∑ i, e.equivFunL (y - z) i * a.2.1 i u v +
      2⁻¹ * ∑ i, ∑ j, e.equivFunL (y - z) i * e.equivFunL (y - z) j * a.2.2 i j u v := by
  simp only [jetForm, add_apply, sum_apply, smul_apply, smul_eq_mul, mul_assoc]

omit [FiniteDimensional ℝ E] in
/-- `jetForm` at its centre is the prescribed value. -/
lemma jetForm_self (a : (E →L[ℝ] E →L[ℝ] ℝ) × (Fin n → E →L[ℝ] E →L[ℝ] ℝ) ×
    (Fin n → Fin n → E →L[ℝ] E →L[ℝ] ℝ)) (z : E) : jetForm e a z z = a.1 := by
  ext u v
  simp [jetForm_apply]

/-- `jetForm` is polynomial, hence smooth, in `(a, z, y)`. -/
lemma contDiff_jetForm {m : ℕ∞ω} :
    ContDiff ℝ m (fun p : (((E →L[ℝ] E →L[ℝ] ℝ) × (Fin n → E →L[ℝ] E →L[ℝ] ℝ) ×
      (Fin n → Fin n → E →L[ℝ] E →L[ℝ] ℝ)) × E) × E ↦ jetForm e p.1.1 p.1.2 p.2) := by
  have hA : ContDiff ℝ m (fun p : (((E →L[ℝ] E →L[ℝ] ℝ) × (Fin n → E →L[ℝ] E →L[ℝ] ℝ) ×
      (Fin n → Fin n → E →L[ℝ] E →L[ℝ] ℝ)) × E) × E ↦ p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hc (i : Fin n) : ContDiff ℝ m (fun p : (((E →L[ℝ] E →L[ℝ] ℝ) ×
      (Fin n → E →L[ℝ] E →L[ℝ] ℝ) × (Fin n → Fin n → E →L[ℝ] E →L[ℝ] ℝ)) × E) × E ↦
        e.equivFunL (p.2 - p.1.2) i) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (e.equivFunL : E →L[ℝ] Fin n → ℝ)).contDiff.comp
        (contDiff_snd.sub (contDiff_snd.comp contDiff_fst))
  have h1 (i : Fin n) : ContDiff ℝ m (fun p : (((E →L[ℝ] E →L[ℝ] ℝ) ×
      (Fin n → E →L[ℝ] E →L[ℝ] ℝ) × (Fin n → Fin n → E →L[ℝ] E →L[ℝ] ℝ)) × E) × E ↦
        p.1.1.2.1 i) :=
    (contDiff_apply ℝ (fun _ ↦ E →L[ℝ] E →L[ℝ] ℝ) i).comp (contDiff_fst.comp (contDiff_snd.comp hA))
  have h2 (i j : Fin n) : ContDiff ℝ m (fun p : (((E →L[ℝ] E →L[ℝ] ℝ) ×
      (Fin n → E →L[ℝ] E →L[ℝ] ℝ) × (Fin n → Fin n → E →L[ℝ] E →L[ℝ] ℝ)) × E) × E ↦
        p.1.1.2.2 i j) :=
    (contDiff_apply ℝ (fun _ ↦ E →L[ℝ] E →L[ℝ] ℝ) j).comp
      ((contDiff_apply ℝ (fun _ ↦ Fin n → E →L[ℝ] E →L[ℝ] ℝ) i).comp
        (contDiff_snd.comp (contDiff_snd.comp hA)))
  rw [contDiff_clm_apply_iff]
  intro u
  rw [contDiff_clm_apply_iff]
  intro v
  simp only [jetForm_apply]
  refine ((((contDiff_fst.comp hA).clm_apply contDiff_const).clm_apply contDiff_const).add ?_).add
    (contDiff_const.mul ?_)
  · exact ContDiff.sum fun i _ ↦ (hc i).mul (((h1 i).clm_apply contDiff_const).clm_apply
      contDiff_const)
  · exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ((hc i).mul (hc j)).mul
      (((h2 i j).clm_apply contDiff_const).clm_apply contDiff_const)

/-- `jetForm` read on a pair of vectors is a quadratic polynomial
`α + ℓ(y - z) + ½ β(y - z, y - z)`, with `ℓ = Σᵢ a₁ᵢ(w₁, w₂) cᵢ` and
`β = Σᵢⱼ a₂ᵢⱼ(w₁, w₂) cᵢ ⊗ cⱼ`. -/
lemma jetForm_apply_eq_quadratic (a : (E →L[ℝ] E →L[ℝ] ℝ) × (Fin n → E →L[ℝ] E →L[ℝ] ℝ) ×
    (Fin n → Fin n → E →L[ℝ] E →L[ℝ] ℝ)) (z w₁ w₂ : E) :
    ∃ ℓ : E →L[ℝ] ℝ, ∃ β : E →L[ℝ] E →L[ℝ] ℝ,
      (∀ v, ℓ v = ∑ i, e.equivFunL v i * a.2.1 i w₁ w₂) ∧
      (∀ v v', β v v' = ∑ i, ∑ j, e.equivFunL v i * e.equivFunL v' j * a.2.2 i j w₁ w₂) ∧
      ∀ y, jetForm e a z y w₁ w₂ = a.1 w₁ w₂ + ℓ (y - z) + 2⁻¹ * β (y - z) (y - z) := by
  set cl : Fin n → E →L[ℝ] ℝ := fun i ↦ LinearMap.toContinuousLinearMap (e.coord i) with hcl_def
  have hcl (i : Fin n) (w : E) : cl i w = e.equivFunL w i := by simp [hcl_def]
  refine ⟨∑ i, a.2.1 i w₁ w₂ • cl i, ∑ i, ∑ j, a.2.2 i j w₁ w₂ • (cl i).smulRight (cl j),
    fun v ↦ ?_, fun v v' ↦ ?_, fun y ↦ ?_⟩
  · simp only [sum_apply, smul_apply, smul_eq_mul, hcl]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · simp only [sum_apply, smul_apply, smulRight_apply, smul_eq_mul, hcl]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [jetForm_apply]
    simp only [sum_apply, smul_apply, smulRight_apply, smul_eq_mul, hcl]
    congr 2
    · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The derivative of `jetForm`, read on a pair of vectors. -/
lemma fderiv_jetForm_apply_apply (a : (E →L[ℝ] E →L[ℝ] ℝ) × (Fin n → E →L[ℝ] E →L[ℝ] ℝ) ×
    (Fin n → Fin n → E →L[ℝ] E →L[ℝ] ℝ)) (z y w₁ w₂ v : E) :
    fderiv ℝ (fun y ↦ jetForm e a z y w₁ w₂) y v =
      ∑ i, e.equivFunL v i * a.2.1 i w₁ w₂ + 2⁻¹ * ∑ i, ∑ j,
        (e.equivFunL v i * e.equivFunL (y - z) j + e.equivFunL (y - z) i * e.equivFunL v j) *
          a.2.2 i j w₁ w₂ := by
  obtain ⟨ℓ, β, hℓ, hβ, hq⟩ := jetForm_apply_eq_quadratic e a z w₁ w₂
  have hsub : HasFDerivAt (fun y : E ↦ y - z) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const z
  have h1 : HasFDerivAt (fun y ↦ ℓ (y - z)) (ℓ.comp (ContinuousLinearMap.id ℝ E)) y :=
    ℓ.hasFDerivAt.comp y hsub
  have h2 : HasFDerivAt (fun y ↦ β (y - z) (y - z)) ((β (y - z)).comp (ContinuousLinearMap.id ℝ E) +
      (β.comp (ContinuousLinearMap.id ℝ E)).flip (y - z)) y :=
    (β.hasFDerivAt.comp y hsub).clm_apply hsub
  have hd := ((hasFDerivAt_const (a.1 w₁ w₂) y).fun_add h1).fun_add (h2.const_mul (2⁻¹ : ℝ))
  beta_reduce at hd
  rw [show (fun y ↦ jetForm e a z y w₁ w₂) = fun y ↦
    a.1 w₁ w₂ + ℓ (y - z) + 2⁻¹ * β (y - z) (y - z) from funext hq, hd.fderiv]
  simp only [add_apply, zero_add, smul_apply, smul_eq_mul, comp_apply, id_apply, flip_apply]
  rw [hℓ, hβ, hβ, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The second derivative of `jetForm` at its centre is the symmetrized prescribed one. -/
lemma fderiv_fderiv_jetForm_apply_apply (a : (E →L[ℝ] E →L[ℝ] ℝ) ×
    (Fin n → E →L[ℝ] E →L[ℝ] ℝ) × (Fin n → Fin n → E →L[ℝ] E →L[ℝ] ℝ)) (z w₁ w₂ u v : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ jetForm e a z y' w₁ w₂) y v) z u =
      2⁻¹ * ∑ i, ∑ j, (e.equivFunL v i * e.equivFunL u j + e.equivFunL u i * e.equivFunL v j) *
        a.2.2 i j w₁ w₂ := by
  obtain ⟨ℓ, β, hℓ, hβ, hq⟩ := jetForm_apply_eq_quadratic e a z w₁ w₂
  have hsub (y : E) : HasFDerivAt (fun y : E ↦ y - z) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const z
  have hD (y : E) : fderiv ℝ (fun y ↦ jetForm e a z y w₁ w₂) y v =
      ℓ v + 2⁻¹ * (β (y - z) v + β v (y - z)) := by
    have h1 : HasFDerivAt (fun y ↦ ℓ (y - z)) (ℓ.comp (ContinuousLinearMap.id ℝ E)) y :=
      ℓ.hasFDerivAt.comp y (hsub y)
    have h2 : HasFDerivAt (fun y ↦ β (y - z) (y - z))
        ((β (y - z)).comp (ContinuousLinearMap.id ℝ E) +
          (β.comp (ContinuousLinearMap.id ℝ E)).flip (y - z)) y :=
      (β.hasFDerivAt.comp y (hsub y)).clm_apply (hsub y)
    have hd := ((hasFDerivAt_const (a.1 w₁ w₂) y).fun_add h1).fun_add (h2.const_mul (2⁻¹ : ℝ))
    beta_reduce at hd
    rw [show (fun y ↦ jetForm e a z y w₁ w₂) = fun y ↦
      a.1 w₁ w₂ + ℓ (y - z) + 2⁻¹ * β (y - z) (y - z) from funext hq, hd.fderiv]
    simp only [add_apply, zero_add, smul_apply, smul_eq_mul, comp_apply, id_apply, flip_apply]
  have k1 : HasFDerivAt (fun y ↦ (β.flip v) (y - z))
      ((β.flip v).comp (ContinuousLinearMap.id ℝ E)) z := (β.flip v).hasFDerivAt.comp z (hsub z)
  have k2 : HasFDerivAt (fun y ↦ (β v) (y - z)) ((β v).comp (ContinuousLinearMap.id ℝ E)) z :=
    (β v).hasFDerivAt.comp z (hsub z)
  have hd2 := (hasFDerivAt_const (ℓ v) z).fun_add ((k1.fun_add k2).const_mul (2⁻¹ : ℝ))
  beta_reduce at hd2
  rw [show (fun y ↦ fderiv ℝ (fun y' ↦ jetForm e a z y' w₁ w₂) y v) = fun y ↦
    ℓ v + 2⁻¹ * ((β.flip v) (y - z) + (β v) (y - z)) from funext fun y ↦ by rw [hD]; rfl,
    hd2.fderiv]
  simp only [add_apply, zero_add, smul_apply, smul_eq_mul, comp_apply, id_apply, flip_apply]
  rw [hβ, hβ, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- A `C²` form and the quadratic form with its 2-jet have the same scalar curvature at `z`,
where the form is invertible (`scalarCurvatureInChart_eq_of_jet`; the second partial derivatives
of a `C²` function are symmetric, `ContDiffAt.isSymmSndFDerivAt`). -/
lemma scalarCurvatureInChart_eq_jetForm {g : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hg : ContDiffAt ℝ 2 g z) (hinv : (g z).IsInvertible) :
    scalarCurvatureInChart g z = scalarCurvatureInChart (jetForm e (formJet e g z) z) z := by
  have hJ : ContDiffAt ℝ 2 (jetForm e (formJet e g z) z) z :=
    ((contDiff_jetForm e).comp ((contDiff_const (c := (formJet e g z, z))).prodMk
      contDiff_id)).contDiffAt
  have hgd : DifferentiableAt ℝ g z := hg.differentiableAt (by norm_num)
  have hJd : DifferentiableAt ℝ (jetForm e (formJet e g z) z) z :=
    hJ.differentiableAt (by norm_num)
  refine scalarCurvatureInChart_eq_of_jet hg hJ hinv (jetForm_self e (formJet e g z) z).symm ?_ ?_
  · ext u w₁ w₂
    rw [fderiv_apply₂ hgd, fderiv_apply₂ hJd, fderiv_jetForm_apply_apply,
      ← fderiv_apply₂ hgd]
    simp only [sub_self, map_zero, Pi.zero_apply, mul_zero, zero_mul, add_zero, formJet]
    conv_lhs => rw [← e.sum_equivFun u]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Basis.equivFun_apply,
      Basis.equivFunL_apply, Finset.sum_const_zero, mul_zero, add_zero]
  · intro u v w₁ w₂
    rw [fderiv_fderiv_jetForm_apply_apply]
    set φ : E → ℝ := fun y ↦ g y w₁ w₂ with hφ
    have hφ2 : ContDiffAt ℝ 2 φ z := contDiffAt_apply_apply hg w₁ w₂
    have hD : DifferentiableAt ℝ (fderiv ℝ φ) z :=
      (hφ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    set S : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ φ) z with hS
    have hsymm : ∀ a b, S a b = S b a := fun a b ↦ hφ2.isSymmSndFDerivAt (by simp) a b
    have hS' (a b : E) : fderiv ℝ (fun y ↦ fderiv ℝ φ y b) z a = S a b := by
      rw [fderiv_clm_apply hD (differentiableAt_const b)]
      simp [hS]
    -- the prescribed second derivatives are those of `φ`
    have hgev : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g y :=
      (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    have hC (i j : Fin n) : (formJet e g z).2.2 i j w₁ w₂ = S (e i) (e j) := by
      have hgj : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y (e j)) z :=
        ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
          one_ne_zero
      have hev : (fun y ↦ fderiv ℝ g y (e j) w₁ w₂) =ᶠ[𝓝 z] fun y ↦ fderiv ℝ φ y (e j) := by
        filter_upwards [hgev] with y hy
        rw [fderiv_apply₂ hy]
      simp only [formJet]
      rw [fderiv_apply₂ hgj, hev.fderiv_eq, hS']
    have hL : fderiv ℝ (fun y ↦ fderiv ℝ φ y v) z u = S u v := hS' u v
    rw [hL]
    simp only [hC]
    have hexp (a b : E) : S a b = ∑ i, ∑ j, e.equivFunL a i * e.equivFunL b j * S (e i) (e j) := by
      conv_lhs => rw [← e.sum_equivFun a, ← e.sum_equivFun b]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Basis.equivFunL_apply,
        Basis.equivFun_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ i, ∑ j, (e.equivFunL v i * e.equivFunL u j + e.equivFunL u i * e.equivFunL v j) *
        S (e i) (e j) = S v u + S u v := by
      rw [hexp v u, hexp u v, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2, hsymm v u]
    ring

/-- `jetForm` of smooth jets, centres and points is smooth. -/
lemma _root_.ContDiff.jetForm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ∞ω}
    {a : X → (E →L[ℝ] E →L[ℝ] ℝ) × (Fin n → E →L[ℝ] E →L[ℝ] ℝ) ×
      (Fin n → Fin n → E →L[ℝ] E →L[ℝ] ℝ)} {z y : X → E} (ha : ContDiff ℝ m a)
    (hz : ContDiff ℝ m z) (hy : ContDiff ℝ m y) :
    ContDiff ℝ m (fun x ↦ jetForm e (a x) (z x) (y x)) := by
  have h := (contDiff_jetForm e (m := m)).comp ((ha.prodMk hz).prodMk hy)
  exact h

omit [FiniteDimensional ℝ E] in
/-- `jetForm` is linear in the jet. -/
lemma jetForm_add_smul (a b : (E →L[ℝ] E →L[ℝ] ℝ) × (Fin n → E →L[ℝ] E →L[ℝ] ℝ) ×
    (Fin n → Fin n → E →L[ℝ] E →L[ℝ] ℝ)) (s : ℝ) (z y : E) :
    jetForm e (a + s • b) z y = jetForm e a z y + s • jetForm e b z y := by
  ext u v
  simp only [jetForm_apply, add_apply, smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

omit [FiniteDimensional ℝ E] in
/-- The 2-jet of a linear family of `C²` forms is linear:
`j²(G + s H)(z) = j²G(z) + s j²H(z)`. -/
lemma formJet_add_smul {G H : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E} (hG : ContDiffAt ℝ 2 G z)
    (hH : ContDiffAt ℝ 2 H z) (s : ℝ) :
    formJet e (fun y ↦ G y + s • H y) z = formJet e G z + s • formJet e H z := by
  have hK : ContDiffAt ℝ 2 (fun y ↦ G y + s • H y) z := hG.add (hH.const_smul s)
  have hev (K : E → E →L[ℝ] E →L[ℝ] ℝ) (hK : ContDiffAt ℝ 2 K z) (w : E) (u v : E) :
      (fun y ↦ fderiv ℝ K y w u v) =ᶠ[𝓝 z] fun y ↦ fderiv ℝ (fun y' ↦ K y' u v) y w := by
    filter_upwards [(hK.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt
      (by norm_num)] with y hy
    rw [fderiv_apply₂ hy]
  have hdj (K : E → E →L[ℝ] E →L[ℝ] ℝ) (hK : ContDiffAt ℝ 2 K z) (j : Fin n) :
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ K y (e j)) z :=
    ((hK.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hsc (u v : E) : (fun y' ↦ (G y' + s • H y') u v) =
      fun y' ↦ G y' u v + s * H y' u v := by
    funext y'
    rw [add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul]
  simp only [formJet, Prod.mk_add_mk, Prod.smul_mk]
  refine Prod.ext (by rfl) (Prod.ext ?_ ?_)
  · funext i
    ext u v
    simp only [Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_apply₂ (hK.differentiableAt (by norm_num)), hsc,
      fderiv_apply₂ (hG.differentiableAt (by norm_num)),
      fderiv_apply₂ (hH.differentiableAt (by norm_num)),
      fderiv_fun_add ((contDiffAt_apply_apply hG u v).differentiableAt (by norm_num))
        (((contDiffAt_apply_apply hH u v).differentiableAt (by norm_num)).const_mul s),
      fderiv_const_mul ((contDiffAt_apply_apply hH u v).differentiableAt (by norm_num))]
    rfl
  · funext i j
    ext u v
    simp only [Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_apply₂ (hdj _ hK j), fderiv_apply₂ (hdj _ hG j), fderiv_apply₂ (hdj _ hH j),
      (hev _ hK (e j) u v).fderiv_eq, (hev _ hG (e j) u v).fderiv_eq,
      (hev _ hH (e j) u v).fderiv_eq, hsc]
    have hev2 : (fun y ↦ fderiv ℝ (fun y' ↦ G y' u v + s * H y' u v) y (e j)) =ᶠ[𝓝 z]
        fun y ↦ fderiv ℝ (fun y' ↦ G y' u v) y (e j) +
          s * fderiv ℝ (fun y' ↦ H y' u v) y (e j) := by
      filter_upwards [((contDiffAt_apply_apply hG u v).eventually (by simp)).mono
          fun y hy ↦ hy.differentiableAt (by norm_num),
        ((contDiffAt_apply_apply hH u v).eventually (by simp)).mono
          fun y hy ↦ hy.differentiableAt (by norm_num)] with y hy hy'
      rw [fderiv_fun_add hy (hy'.const_mul s), fderiv_const_mul hy', add_apply, smul_apply,
        smul_eq_mul]
    rw [hev2.fderiv_eq, fderiv_fun_add
      (differentiableAt_fderiv_apply_apply hG u v (e j))
      ((differentiableAt_fderiv_apply_apply hH u v (e j)).const_mul s),
      fderiv_const_mul (differentiableAt_fderiv_apply_apply hH u v (e j))]
    rfl


omit [FiniteDimensional ℝ E] in
/-- The 2-jet of a `C²` field of forms is continuous. -/
lemma contDiffAt_formJet {K : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E} (hK : ContDiffAt ℝ 2 K z) :
    ContDiffAt ℝ 0 (formJet e K) z := by
  have hK1 := hK.fderiv_right (m := 1) (by norm_num)
  refine (hK.of_le (by norm_num)).prodMk ((contDiffAt_pi.2 fun i ↦
    ((hK1.clm_apply contDiffAt_const).of_le (by norm_num))).prodMk (contDiffAt_pi.2 fun i ↦
      contDiffAt_pi.2 fun j ↦ ?_))
  have hKj : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ K y (e j)) z := hK1.clm_apply contDiffAt_const
  exact (hKj.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const

/-- The scalar curvature of a `C²` linear family is that of the polynomial family of its
jets: `scal(G + s H)(z) = scal(jetForm (j²G z) z + s jetForm (j²H z) z)(z)` where
`G z + s H z` is invertible (`scalarCurvatureInChart_eq_jetForm`, `formJet_add_smul`). -/
lemma scalarCurvatureInChart_add_smul_eq_jetForm {G H : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hG : ContDiffAt ℝ 2 G z) (hH : ContDiffAt ℝ 2 H z) {s : ℝ}
    (hinv : (G z + s • H z).IsInvertible) :
    scalarCurvatureInChart (fun y ↦ G y + s • H y) z =
      scalarCurvatureInChart (fun y ↦ jetForm e (formJet e G z) z y +
        s • jetForm e (formJet e H z) z y) z := by
  have hK : ContDiffAt ℝ 2 (fun y ↦ G y + s • H y) z := hG.add (hH.const_smul s)
  have hfam : jetForm e (formJet e (fun y ↦ G y + s • H y) z) z =
      fun y ↦ jetForm e (formJet e G z) z y + s • jetForm e (formJet e H z) z y := by
    funext y
    rw [formJet_add_smul e hG hH, jetForm_add_smul]
  rw [scalarCurvatureInChart_eq_jetForm e hK hinv, hfam]
end

end JetForm

end PseudoRiemannian
