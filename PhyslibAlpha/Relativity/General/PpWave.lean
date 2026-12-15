/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.VectorSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Neg
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EinsteinScalar
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Pseudosphere.SphericalHarmonics
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Causal
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Trace

/-!
# Plane-fronted waves with parallel rays

On `ℝ × ℝ × E` with coordinates `(u,v,x)`, the Brinkmann metric is
`2 du dv + H(u,x) du² + ⟪dx,dx⟫`.

## i. Overview

Its index is one. The library uses coindex one for
`IsLorentzian`, so `isLorentzian_negMetric` gives the corresponding mostly minus metric.

## ii. Key results

* `metric` builds the bundle metric from an arbitrary profile of the same regularity.
* `christoffel_form` computes the connection from the first differential of the profile.
* `ricci_apply` contracts the Levi-Civita curvature. We use `R(X,Y) = [∇_X,∇_Y] - ∇_[X,Y]`
  and trace `Z ↦ R(Z,X)Y`, giving `Ric = -(Δₓ H / 2) du ⊗ du`.

## iii. Table of contents

- A. Plane-fronted waves with parallel rays
- B. The connection
- C. Ricci contraction
- D. Plane waves

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.VectorSpace`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Neg`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EinsteinScalar`
-/

/-!
## A. Plane-fronted waves with parallel rays
-/

open ContinuousLinearMap Bundle NormedSpace CovariantDerivative PseudoInnerProductSpace Module
open scoped Manifold ContDiff Topology InnerProductSpace Laplacian

noncomputable section

namespace PseudoRiemannian.PpWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : ℝ × E → ℝ} {r : ℕ∞ω}

local notation "W" => ℝ × ℝ × E
local notation "𝓙" => 𝓘(ℝ, W)
local notation "πu" => ContinuousLinearMap.fst ℝ ℝ (ℝ × E)
local notation "πv" => ContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℝ E)
  (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))
local notation "πx" => ContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ E)
  (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))
local notation "ιx" => ContinuousLinearMap.inr ℝ ℝ E

@[expose] public section

/-- The pp-wave form, with Euclidean transverse space and null coordinate vector `∂ᵥ`. -/
def form (H : ℝ × E → ℝ) (p : W) : W →L[ℝ] W →L[ℝ] ℝ :=
  (πu).smulRight πv + (πv).smulRight πu + H (p.1, p.2.2) • (πu).smulRight πu +
    (((πx).precomp ℝ).comp ((innerSL ℝ).comp πx) : W →L[ℝ] W →L[ℝ] ℝ)

/-- The pairing in Brinkmann coordinates. -/
lemma form_apply (p a b : W) :
    form H p a b = a.1 * b.2.1 + a.2.1 * b.1 + H (p.1, p.2.2) * (a.1 * b.1) +
      ⟪a.2.2, b.2.2⟫_ℝ := by
  rfl

/-- Symmetry of the pp-wave pairing. -/
lemma form_comm (p a b : W) : form H p a b = form H p b a := by
  rw [form_apply, form_apply, real_inner_comm]
  ring

/-- Pairing successively with `∂ᵥ`, `∂ᵤ` and the transverse component detects every vector. -/
lemma form_nondegenerate (p a : W) (ha : ∀ b, form H p a b = 0) : a = 0 := by
  have hu : a.1 = 0 := by simpa [form_apply] using ha (0, 1, 0)
  have hv : a.2.1 = 0 := by simpa [form_apply, hu] using ha (1, 0, 0)
  have hx : a.2.2 = 0 := by simpa [form_apply] using ha (0, 0, a.2.2)
  exact Prod.ext hu (Prod.ext hv hx)

/-- The pairing varies as smoothly as the profile. -/
lemma contDiff_form (hH : ContDiff ℝ r H) :
    let _ : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) :=
      toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ)
    let _ : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] ℝ) :=
      toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ) (𝕜' := ℝ)
    ContDiff ℝ r (form H) := by
  let : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) :=
      toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ)
  let : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] ℝ) :=
      toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ) (𝕜' := ℝ)
  unfold form
  exact (contDiff_const.add
    ((hH.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).smul
      contDiff_const)).add contDiff_const

/-- The Brinkmann pp-wave as a pseudo-Riemannian metric on the tangent bundle. -/
def metric (hH : ContDiff ℝ r H) :
    ContMDiffPseudoRiemannianMetric 𝓙 r W (TangentSpace 𝓙 : W → Type _) :=
  .ofContDiff (form H) form_comm form_nondegenerate (contDiff_form hH)

/-- The bundle metric in the canonical identification of each tangent space. -/
lemma inner_metric (hH : ContDiff ℝ r H) :
    letI := (metric hH).toPseudoInnerProductSpace
    ∀ (p : W) (a b : TangentSpace 𝓙 p),
      pseudoInner ℝ a b = form H p (fromTangentSpace p a) (fromTangentSpace p b) :=
  fun _ _ _ ↦ rfl

variable [FiniteDimensional ℝ E]

/-- At each point a negative line and a positive hyperplane give index one, even for
zero transverse dimension. -/
lemma index_metric (hH : ContDiff ℝ r H) (p : W) :
    letI := (metric hH).toPseudoInnerProductSpace
    PseudoRiemannian.index 𝓙 p = 1 := by
  let _ := (metric hH).toPseudoInnerProductSpace
  let e := fromTangentSpace (𝕜 := ℝ) p
  let t := H (p.1, p.2.2)
  let k := e.symm (1, -(1 + t) / 2, 0)
  have hk : k ≠ 0 := by simp [k, e]
  let L : TangentSpace 𝓙 p →ₗ[ℝ] ℝ :=
    (πv - ((1 - t) / 2) • πu).toLinearMap.comp e.toLinearEquiv.toLinearMap
  have hL : Function.Surjective L := fun s ↦ ⟨e.symm (0, s, 0), by simp [L]⟩
  have hd := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top, finrank_self] at hd
  refine (index_eq_of_negDef_of_posDef (V := ℝ ∙ k) («W» := LinearMap.ker L) ?_ ?_ ?_).trans
    (finrank_span_singleton hk)
  · intro a ha hne
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp ha
    have hs : s ≠ 0 := fun h ↦ hne (by rw [h, zero_smul])
    rw [real_pseudoInner_smul_left, pseudoInner_smul_right, inner_metric hH, form_apply]
    simp only [k, e, ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, t]
    nlinarith [sq_pos_of_ne_zero hs]
  · intro a ha hne
    have hv : (e a).2.1 = (1 - t) / 2 * (e a).1 :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp ha)
    have hpos : 0 < (e a).1 ^ 2 + ‖(e a).2.2‖ ^ 2 := by
      by_cases hu : (e a).1 = 0
      · have hx : (e a).2.2 ≠ 0 := fun h ↦ hne (e.injective (by
          rw [map_zero]
          exact Prod.ext hu (Prod.ext (by rw [hv, hu, mul_zero]; rfl) h)))
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)
    rw [inner_metric hH, form_apply, real_inner_self_eq_norm_sq]
    dsimp [e, t] at hv hpos
    rw [hv]
    linarith
  · rw [finrank_span_singleton hk]
    exact hd

/-- The opposite metric has the library's Lorentzian signature `(+, -, …, -)`. -/
lemma isLorentzian_negMetric (hH : ContDiff ℝ r H) :
    letI := (metric hH).toPseudoInnerProductSpace
    letI := negMetric 𝓙 W
    IsLorentzian 𝓙 W := by
  let _ := (metric hH).toPseudoInnerProductSpace
  exact isLorentzian_negMetric_iff.mpr (index_metric hH)

/-!
## B. The connection
-/

omit [FiniteDimensional ℝ E] in
/-- The metric differential depends only on the derivative along `(u,x)`. -/
lemma fderiv_form (p a b c : W) (hH : DifferentiableAt ℝ H (p.1, p.2.2)) :
    fderiv ℝ (form H) p a b c =
      fderiv ℝ H (p.1, p.2.2) (a.1, a.2.2) * (b.1 * c.1) := by
  let : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) :=
      toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ)
  let : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] ℝ) :=
      toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ) (𝕜' := ℝ)
  let P := (πu).prod πx
  have hd : HasFDerivAt (form H)
      (((fderiv ℝ H (P p)).comp P).smulRight ((πu).smulRight πu)) p := by
    unfold form
    exact (((hH.hasFDerivAt.comp p P.hasFDerivAt).smul_const ((πu).smulRight πu)).const_add
      ((πu).smulRight πv + (πv).smulRight πu)).add_const
        (((πx).precomp ℝ).comp ((innerSL ℝ).comp πx) : W →L[ℝ] W →L[ℝ] ℝ)
  rw [hd.fderiv]
  rfl

/-- The Christoffel symbol on `a,b` is linear in the profile differential. -/
def symbol (a b : W) : (ℝ × E →L[ℝ] ℝ) →L[ℝ] W :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ (0,
        (q (a.1, a.2.2) * b.1 + q (b.1, b.2.2) * a.1 - q (1, 0) * (a.1 * b.1)) / 2,
        (-(a.1 * b.1) / 2) • sharpL E (q.comp ιx))
      map_add' := by
        intro q q'
        simp only [add_apply, add_comp, map_add, smul_add, Prod.mk_add_mk, add_zero]
        congr 2
        ring
      map_smul' := by
        intro s q
        simp only [smul_apply, smul_comp, map_smul, RingHom.id_apply, Prod.smul_mk,
          smul_eq_mul]
        exact Prod.ext (smul_zero s).symm (Prod.ext (by ring) (smul_comm _ _ _)) }

/-- The Christoffel symbols in all directions, with transverse component
`-aᵘ bᵘ gradₓ H / 2` and vanishing `u` component. -/
lemma christoffel_form (p a b : W) (hH : DifferentiableAt ℝ H (p.1, p.2.2)) :
    christoffel (form H) p a b = symbol a b (fderiv ℝ H (p.1, p.2.2)) := by
  have hi := isInvertible_of_nondegenerate (form_nondegenerate (H := H) p)
  refine hi.injective (ContinuousLinearMap.ext fun c ↦ ?_)
  rw [apply_christoffel hi, fderiv_form _ _ _ _ hH, fderiv_form _ _ _ _ hH,
    fderiv_form _ _ _ _ hH, form_apply]
  let q := fderiv ℝ H (p.1, p.2.2)
  have hc : q (c.1, c.2.2) = c.1 * q (1, 0) + q (0, c.2.2) := by
    have he : (c.1, c.2.2) = c.1 • (1, (0 : E)) + (0, c.2.2) := by simp
    rw [he, map_add, map_smul, smul_eq_mul]
  have hx : ⟪sharpL E (q.comp ιx), c.2.2⟫_ℝ = q (0, c.2.2) :=
    pseudoInner_sharpL_left c.2.2 (q.comp ιx)
  simp only [symbol, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    real_inner_smul_left]
  dsimp [q] at hx hc
  rw [hx, hc]
  ring

/-- Components of the symbol for an arbitrary covector on the profile space. -/
lemma symbol_apply (a b : W) (q : ℝ × E →L[ℝ] ℝ) :
    symbol a b q = (0,
      (q (a.1, a.2.2) * b.1 + q (b.1, b.2.2) * a.1 - q (1, 0) * (a.1 * b.1)) / 2,
      (-(a.1 * b.1) / 2) • sharpL E (q.comp ιx)) :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- The nonvanishing null vector field `∂ᵥ`. -/
lemma isNull_constField (hH : ContDiff ℝ r H) (p : W) :
    letI := (metric hH).toPseudoInnerProductSpace
    IsNull (constField ((0, 1, 0) : W) p) := by
  let _ := (metric hH).toPseudoInnerProductSpace
  constructor
  · rw [inner_metric hH]
    simp [constField, form_apply]
  · simp [constField]

/-- The Levi-Civita connection annihilates `∂ᵥ` already at `C¹` regularity. -/
lemma parallel_constField (hH : ContDiff ℝ 1 H) (p : W) :
    letI := (metric hH).toPseudoInnerProductSpace
    pseudoLeviCivitaConnection 𝓙 W (constField ((0, 1, 0) : W)) p = 0 := by
  let _ := (metric hH).toPseudoInnerProductSpace
  have hc := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := W) 𝓙
  have hd := (TangentBundle.mdifferentiableAt_section_model_space_iff
    (Y := constField ((0, 1, 0) : W)) (x := p)).mpr (by simp [constField])
  refine ContinuousLinearMap.ext fun a ↦ (fromTangentSpace (𝕜 := ℝ) p).injective ?_
  rw [hc.fromTangentSpace_apply (inner_metric hH) hd, christoffel_form _ _ _
    (hH.differentiable one_ne_zero _)]
  have he : ((0, 0) : ℝ × E) = 0 := rfl
  simp [symbol_apply, constField, he]

/-- Sharp regularity in Brinkmann coordinates. Reading the `v` component of `Γ(∂ᵤ,a)`
recovers half the full differential of the profile. Thus the library's connection regularity
hypothesis for the Ricci tensor is equivalent to the profile being `C²`. -/
lemma contMDiffCovariantDerivative_iff (hH : ContDiff ℝ 1 H) :
    letI := (metric hH).toPseudoInnerProductSpace
    ContMDiffCovariantDerivative (pseudoLeviCivitaConnection 𝓙 W) 1 ↔ ContDiff ℝ 2 H := by
  let _ := (metric hH).toPseudoInnerProductSpace
  constructor
  · intro h
    let D := pseudoLeviCivitaConnection 𝓙 W
    have hc := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := W) 𝓙
    have hΓ : ContDiff ℝ 1 (D.connectionCoeff 0) := by
      apply contDiffOn_univ.mp
      exact (D.contDiffOn_connectionCoeff (n := 1) (by norm_num) 0).mono
        fun z _ ↦ ⟨by simp [chartAt_self_eq], by simp [chartAt_self_eq]⟩
    rw [← one_add_one_eq_two, contDiff_succ_iff_fderiv_apply]
    refine ⟨hH.differentiable one_ne_zero, by simp, fun a ↦ ?_⟩
    let j := fun z : ℝ × E ↦ (z.1, (0 : ℝ), z.2)
    have hj : ContDiff ℝ 1 j := contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
    have he : (fun z ↦ fderiv ℝ H z a) = fun z ↦
        2 * (D.connectionCoeff 0 (j z) (1, 0, 0) (j a)).2.1 := by
      funext z
      dsimp only [D]
      rw [hc.connectionCoeff_eq_christoffel (by simp [chartAt_self_eq]),
        metricInChart_eq_of_inner_eq (inner_metric hH), christoffel_form _ _ _
          (hH.differentiable one_ne_zero _), symbol_apply]
      dsimp [j]
      ring
    rw [he]
    exact contDiff_const.mul
      ((((hΓ.comp hj).clm_apply contDiff_const).clm_apply contDiff_const).snd.fst)
  · intro h
    have : IsContMDiffPseudoRiemannianBundle 𝓙 2 W (TangentSpace 𝓙 : W → Type _) :=
      (isContMDiffPseudoRiemannianBundle_iff_contDiff (inner_metric hH)).mpr (contDiff_form h)
    infer_instance

/-!
## C. Ricci contraction
-/

/-- Differentiating the symbol inserts the Hessian of the profile in its covector slot. -/
lemma fderiv_christoffel_form (hH : ContDiff ℝ 2 H) (p c a b : W) :
    fderiv ℝ (christoffel (form H)) p c a b =
      symbol a b (fderiv ℝ (fderiv ℝ H) (p.1, p.2.2) (c.1, c.2.2)) := by
  let : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) :=
    toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ)
  let : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] ℝ) :=
    toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := W) (F := W →L[ℝ] ℝ) (𝕜' := ℝ)
  have hΓ : ContDiff ℝ 1 (christoffel (form H)) :=
    contDiffOn_univ.mp (contDiffOn_christoffel isOpen_univ
      ((contDiff_form hH).of_le (by norm_num)).contDiffOn
      fun x _ ↦ isInvertible_of_nondegenerate (form_nondegenerate x))
  let P := (πu).prod πx
  have he : (fun y ↦ christoffel (form H) y a b) = symbol a b ∘ fderiv ℝ H ∘ P :=
    funext fun y ↦ christoffel_form y a b (hH.differentiable two_ne_zero _)
  have hd := (hH.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (P p)
  rw [fderiv_christoffel_apply (hΓ.differentiable one_ne_zero p), he,
    ((symbol a b).hasFDerivAt.comp p (hd.hasFDerivAt.comp p P.hasFDerivAt)).fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The Hessian of a transverse slice is the transverse block of the full Hessian. -/
lemma fderiv_fderiv_slice (hH : ContDiff ℝ 2 H) (u : ℝ) (x z : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ H (u, y))) x z =
      (fderiv ℝ (fderiv ℝ H) (u, x) (0, z)).comp ιx := by
  let L : (ℝ × E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := (ιx).precomp ℝ
  have he : fderiv ℝ (fun y ↦ H (u, y)) = L ∘ fderiv ℝ H ∘ fun y ↦ (u, y) :=
    funext fun y ↦ ((hH.differentiable two_ne_zero (u, y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right u y)).fderiv
  have hd := (hH.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (u, x)
  rw [he, (L.hasFDerivAt.comp x (hd.hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right u x))).fderiv]
  rfl

/-- Contract an endomorphism whose two longitudinal diagonal blocks vanish. -/
lemma trace_eq_transverse (T : W →ₗ[ℝ] W) (A : E →ₗ[ℝ] E)
    (hu : ∀ s, (T (s, 0, 0)).1 = 0) (hv : ∀ s, (T (0, s, 0)).2.1 = 0)
    (hx : ∀ z, (T (0, 0, z)).2.2 = A z) :
    LinearMap.trace ℝ W T = LinearMap.trace ℝ E A := by
  rw [LinearMap.trace_eq_trace_inl_add_trace_inr,
    LinearMap.trace_eq_trace_inl_add_trace_inr (M := ℝ) (N := E)]
  have h₁ : LinearMap.fst ℝ ℝ (ℝ × E) ∘ₗ T ∘ₗ LinearMap.inl ℝ ℝ (ℝ × E) = 0 :=
    LinearMap.ext hu
  let B := LinearMap.snd ℝ ℝ (ℝ × E) ∘ₗ T ∘ₗ LinearMap.inr ℝ ℝ (ℝ × E)
  have h₂ : LinearMap.fst ℝ ℝ E ∘ₗ B ∘ₗ LinearMap.inl ℝ ℝ E = 0 := LinearMap.ext hv
  have h₃ : LinearMap.snd ℝ ℝ E ∘ₗ B ∘ₗ LinearMap.inr ℝ ℝ E = A := LinearMap.ext hx
  rw [h₁, h₂, h₃, map_zero, zero_add, zero_add]

/-- Ricci curvature in the canonical tangent coordinates, for arbitrary transverse dimension.
The only contributing diagonal block of `c ↦ R(c,a)b` is `-aᵘbᵘ D²ₓH / 2` with an index raised. -/
lemma ricci_apply (hH : ContDiff ℝ 2 H) (p a b : W) :
    letI := (metric hH).toPseudoInnerProductSpace
    (pseudoLeviCivitaConnection 𝓙 W).ricci p (constField a p) (constField b p) =
      -(Δ (fun x ↦ H (p.1, x)) p.2.2) / 2 * a.1 * b.1 := by
  let _ := (metric hH).toPseudoInnerProductSpace
  have hc := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := W) 𝓙
  have hd := hH.differentiable two_ne_zero (p.1, p.2.2)
  rw [constField, constField, hc.ricci_eq_trace (inner_metric hH),
    ← map_sub, ← map_add, ← map_sub, InnerProductSpace.laplacian_eq_metricTrace,
    metricTrace_eq_trace_sharpL]
  let A := (sharpL E).comp (fderiv ℝ (fderiv ℝ (fun x ↦ H (p.1, x))) p.2.2)
  refine (trace_eq_transverse _ ((-(a.1 * b.1) / 2) • A.toLinearMap) ?_ ?_ ?_).trans ?_
  · intro s
    simp only [LinearMap.sub_apply, LinearMap.add_apply, coe_coe, flip_apply, comp_apply,
      fderiv_christoffel_form hH, christoffel_form _ _ _ hd, symbol_apply, Prod.fst_sub,
      Prod.fst_add, sub_zero, add_zero]
  · intro s
    have he : ((0, 0) : ℝ × E) = 0 := rfl
    simp [fderiv_christoffel_form hH, christoffel_form _ _ _ hd, symbol_apply, he]
  · intro z
    simp [A, fderiv_christoffel_form hH, christoffel_form _ _ _ hd, symbol_apply,
      fderiv_fderiv_slice hH]
  · rw [map_smul, smul_eq_mul]
    dsimp [A]
    ring

omit [FiniteDimensional ℝ E] in
/-- The coordinate differential `du` reads the first component. -/
lemma mvfderiv_fst (p : W) (a : TangentSpace 𝓙 p) :
    mvfderiv 𝓙 Prod.fst p a = (fromTangentSpace (𝕜 := ℝ) p a).1 := by
  rw [mvfderiv_eq_fderiv]
  exact congrArg (fun L : W →L[ℝ] ℝ ↦ L (fromTangentSpace p a)) (πu).fderiv

/-- The metric dual of `du` is the ray field. -/
lemma gradient_fst (hH : ContDiff ℝ r H) (p : W) :
    letI := (metric hH).toPseudoInnerProductSpace
    PseudoRiemannian.gradient 𝓙 Prod.fst p = constField ((0, 1, 0) : W) p := by
  let _ := (metric hH).toPseudoInnerProductSpace
  refine gradient_eq_iff.mpr fun w ↦ ?_
  rw [inner_metric hH, form_apply, mvfderiv_fst]
  simp [constField]

/-- Ricci is the transverse Laplacian times the null square `-du ⊗ du / 2`. -/
lemma ricci (hH : ContDiff ℝ 2 H) (p : W) :
    letI := (metric hH).toPseudoInnerProductSpace
    (pseudoLeviCivitaConnection 𝓙 W).ricci p =
      (-(Δ (fun x ↦ H (p.1, x)) p.2.2) / 2) •
        (mvfderiv 𝓙 Prod.fst p).smulRight (mvfderiv 𝓙 Prod.fst p) := by
  let _ := (metric hH).toPseudoInnerProductSpace
  refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ?_
  have h := ricci_apply hH p (fromTangentSpace p a) (fromTangentSpace p b)
  simpa only [constField, ContinuousLinearEquiv.symm_apply_apply, smul_apply, smulRight_apply,
    smul_eq_mul, mvfderiv_fst, mul_assoc] using h

/-- The pp-wave is scalar flat, including where Ricci is nonzero. -/
lemma scalarCurvature (hH : ContDiff ℝ 2 H) (p : W) :
    letI := (metric hH).toPseudoInnerProductSpace
    (pseudoLeviCivitaConnection 𝓙 W).scalarCurvature p = 0 := by
  let _ := (metric hH).toPseudoInnerProductSpace
  rw [scalarCurvature_eq_metricTrace, ricci hH, metricTrace_smul, metricTrace_smulRight]
  have hg := gradient_fst hH p
  unfold PseudoRiemannian.gradient at hg
  rw [hg, mvfderiv_fst]
  simp [constField]

/-- Pointwise vacuum is precisely harmonicity of the transverse slice at the given point. -/
lemma ricci_eq_zero_iff (hH : ContDiff ℝ 2 H) (p : W) :
    letI := (metric hH).toPseudoInnerProductSpace
    (pseudoLeviCivitaConnection 𝓙 W).ricci p = 0 ↔
      Δ (fun x ↦ H (p.1, x)) p.2.2 = 0 := by
  let _ := (metric hH).toPseudoInnerProductSpace
  constructor
  · intro h
    have hu := ricci_apply hH p (1, 0, 0) (1, 0, 0)
    rw [h] at hu
    simp only [zero_apply, mul_one] at hu
    linarith
  · intro h
    rw [ricci hH, h]
    exact ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ by simp

/-- Vacuum Einstein's equation at `Λ = 0` is the transverse Laplace equation for each `u`. -/
lemma vacuum_iff (hH : ContDiff ℝ 2 H) (κ : ℝ) :
    letI := (metric hH).toPseudoInnerProductSpace
    SatisfiesEinstein 𝓙 W 0 κ 0 ↔ ∀ u x, Δ (fun y ↦ H (u, y)) x = 0 := by
  let _ := (metric hH).toPseudoInnerProductSpace
  have he (p : W) : (pseudoLeviCivitaConnection 𝓙 W).einsteinTensor p =
      (pseudoLeviCivitaConnection 𝓙 W).ricci p := by
    refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ?_
    rw [einsteinTensor_apply, scalarCurvature hH, zero_div, zero_mul, sub_zero]
  rw [satisfiesEinstein_iff_apply]
  simp only [he, zero_mul, add_zero, Pi.zero_apply, zero_apply, mul_zero]
  constructor
  · intro h u x
    exact (ricci_eq_zero_iff hH (u, 0, x)).mp (ContinuousLinearMap.ext fun a ↦
      ContinuousLinearMap.ext fun b ↦ h _ a b)
  · intro h p a b
    rw [(ricci_eq_zero_iff hH p).mpr (h _ _)]
    rfl

/-!
## D. Plane waves
-/

omit [FiniteDimensional ℝ E] in
/-- The Hessian of a quadratic function is the sum of its bilinear form and the transpose. -/
lemma hessian_quadratic (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ B y y)) x = B + B.flip := by
  have he : fderiv ℝ (fun y ↦ B y y) = ⇑(B + B.flip) := by
    funext y
    exact (B.hasFDerivAt.clm_apply (hasFDerivAt_id y)).fderiv.trans (by
      exact ContinuousLinearMap.ext fun _ ↦ rfl)
  rw [he, ContinuousLinearMap.fderiv]

/-- The Laplacian sees twice the trace, with no symmetry hypothesis on the representative. -/
lemma laplacian_quadratic (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    Δ (fun y ↦ B y y) x = 2 * metricTrace B := by
  classical
  have he : metricTrace B.flip = metricTrace B := by
    rw [metricTrace_eq_sum_orthonormalBasis (stdOrthonormalBasis ℝ E),
      metricTrace_eq_sum_orthonormalBasis (stdOrthonormalBasis ℝ E)]
    rfl
  rw [InnerProductSpace.laplacian_eq_metricTrace, hessian_quadratic, metricTrace_add, he, two_mul]

omit [FiniteDimensional ℝ E] in
/-- A family of transverse bilinear forms defines a plane-wave profile. -/
lemma contDiff_plane {B : ℝ → E →L[ℝ] E →L[ℝ] ℝ} (hB : ContDiff ℝ r B) :
    ContDiff ℝ r (fun z : ℝ × E ↦ B z.1 z.2 z.2) :=
  ((hB.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd

/-- A plane wave with time-dependent quadratic profile solves the vacuum equation precisely
when its transverse forms are trace free. -/
lemma vacuum_plane_iff {B : ℝ → E →L[ℝ] E →L[ℝ] ℝ} (hB : ContDiff ℝ 2 B) (κ : ℝ) :
    letI := (metric (contDiff_plane hB)).toPseudoInnerProductSpace
    SatisfiesEinstein 𝓙 W 0 κ 0 ↔ ∀ u, metricTrace (B u) = 0 := by
  let _ := (metric (contDiff_plane hB)).toPseudoInnerProductSpace
  rw [vacuum_iff (contDiff_plane hB)]
  simp [laplacian_quadratic]

end

end PseudoRiemannian.PpWave
