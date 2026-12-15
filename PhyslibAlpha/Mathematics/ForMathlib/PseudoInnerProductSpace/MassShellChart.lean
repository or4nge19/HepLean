/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MassShell
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.ProdDiff

/-!
# The spatial chart on a mass shell

In the model `prodDiff ℝ X`, the projection to `X` identifies the future shell with the
positive-energy locus.

## i. Overview

This includes zero mass, where the locus omits exactly the origin.

## ii. Key results

* `LinearEquiv.det_snd_comp_graph` computes a graph Jacobian by two shears and a rank-one
  update. It needs no choice of basis.
* `PseudoInnerProductSpace.det_fderiv_massShellAction` gives the signed Jacobian of the spatial
  action. Compared with the coordinate calculation for the massless shell, it handles both
  masses on an arbitrary finite-dimensional real inner product space.
* `PseudoInnerProductSpace.map_massShellAction` gives the invariant density for every spatial
  Haar measure and every time-orientation-preserving isometry, including spatial reflections.

## iii. Table of contents

- A. The spatial chart on a mass shell

## iv. References

* `Mathlib.Analysis.InnerProductSpace.Calculus`
* `Mathlib.LinearAlgebra.Transvection.Basic`
* `Mathlib.MeasureTheory.Function.Jacobian`
-/

/-!
## A. The spatial chart on a mass shell
-/

@[expose] public section

noncomputable section

open Module MeasureTheory Set
open scoped ENNReal

/-- Spatial determinant of a linear transformation on the graph of a functional. Subtract the
graph slope from the inverse image of the time vector to get the cofactor. -/
lemma LinearEquiv.det_snd_comp_graph {𝕜 X : Type*} [Field 𝕜]
    [AddCommGroup X] [Module 𝕜 X]
    [FiniteDimensional 𝕜 X] (L : (𝕜 × X) ≃ₗ[𝕜] (𝕜 × X)) (l : X →ₗ[𝕜] 𝕜) :
    (LinearMap.snd 𝕜 𝕜 X ∘ₗ L.toLinearMap ∘ₗ l.prod LinearMap.id).det =
      L.toLinearMap.det * ((L.symm (1, 0)).1 - l (L.symm (1, 0)).2) := by
  let e : 𝕜 × X := (1, 0)
  let π := LinearMap.snd 𝕜 𝕜 X
  let τ := LinearMap.fst 𝕜 𝕜 X
  let G := L.toLinearMap ∘ₗ l.prod LinearMap.id
  let S := LinearMap.transvection (l ∘ₗ π) e
  let T := LinearMap.transvection (τ - l ∘ₗ π) (L.symm e - e)
  let U := LinearMap.transvection (τ ∘ₗ G ∘ₗ π) e
  have heq : LinearMap.prodMap (LinearMap.id : 𝕜 →ₗ[𝕜] 𝕜) (π ∘ₗ G) ∘ₗ U =
      L.toLinearMap ∘ₗ T ∘ₗ S := by
    refine LinearMap.ext fun ⟨a, x⟩ ↦ ?_
    have h : T (S (a, x)) = (l x, x) + a • L.symm e := by
      simp only [T, S, LinearMap.transvection.apply, LinearMap.sub_apply, LinearMap.comp_apply,
        τ, π, LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, e, smul_eq_mul, mul_one, smul_zero, add_zero,
        add_sub_cancel_right]
      apply Prod.ext
      · simp
        ring
      · simp
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, h,
      LinearEquiv.coe_coe, map_add, map_smul, L.apply_symm_apply]
    have hg : G x = L (l x, x) := rfl
    simp [U, LinearMap.transvection.apply, τ, π, e, hg, add_comm, Prod.ext_iff]
  have hd := congrArg LinearMap.det heq
  rw [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
    LinearMap.det_comp, LinearMap.det_comp] at hd
  have hs : S.det = 1 := by simp [S, π, e]
  have hu : U.det = 1 := by simp [U, π, e]
  rw [hs, hu, mul_one, mul_one] at hd
  refine hd.trans (congrArg (L.toLinearMap.det * ·) ?_)
  simp [T, τ, π, e]
  ring

namespace PseudoInnerProductSpace

/-- An isometry in any finite signature has determinant of absolute value one. -/
lemma abs_det_of_mem_isometryGroup {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [PseudoInnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : E ≃ₗ[ℝ] E} (hL : L ∈ isometryGroup E) : |L.toLinearMap.det| = 1 := by
  let b := finBasis ℝ E
  let B := (pseudoInnerSL (𝕜 := ℝ) (E := E)).toBilinForm
  have hB : B.comp L.toLinearMap L.toLinearMap = B :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ hL x y
  have hn : (B.toMatrix b).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 toBilinForm_nondegenerate
  have h := congrArg (fun A ↦ (LinearMap.BilinForm.toMatrix b A).det) hB
  rw [LinearMap.BilinForm.toMatrix_comp b b, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix] at h
  have hs : L.toLinearMap.det ^ 2 = 1 := by
    apply mul_right_cancel₀ hn
    linear_combination h
  nlinarith [sq_abs L.toLinearMap.det, abs_nonneg L.toLinearMap.det]

variable {X : Type*} [NormedAddCommGroup X] {m : ℝ} {x : X}

attribute [local instance] prodDiff

/-- The nonnegative energy at mass parameter `m` and spatial momentum `x`. -/
def massShellEnergy (m : ℝ) (x : X) : ℝ := √(m ^ 2 + ‖x‖ ^ 2)

/-- The graph parametrization, including the vertex at zero mass and momentum. -/
def massShellPoint (m : ℝ) (x : X) : ℝ × X := (massShellEnergy m x, x)

/-- The dispersion relation. -/
@[simp] lemma massShellEnergy_sq (m : ℝ) (x : X) :
    massShellEnergy m x ^ 2 = m ^ 2 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)

/-- The only zero energy occurs at the massless vertex. -/
@[simp] lemma massShellEnergy_eq_zero_iff :
    massShellEnergy m x = 0 ↔ m = 0 ∧ x = 0 := by
  rw [← sq_eq_zero_iff, massShellEnergy_sq]
  exact ⟨fun h ↦ ⟨by nlinarith [sq_nonneg ‖x‖], norm_eq_zero.mp (by nlinarith [sq_nonneg m])⟩,
    by rintro ⟨rfl, rfl⟩; simp⟩

/-- Only the square of the mass enters the energy. -/
@[simp] lemma massShellEnergy_neg (m : ℝ) (x : X) :
    massShellEnergy (-m) x = massShellEnergy m x := by simp [massShellEnergy]

/-- At zero mass the dispersion relation is the norm. -/
@[simp] lemma massShellEnergy_zero (x : X) : massShellEnergy 0 x = ‖x‖ := by
  simp [massShellEnergy, Real.sqrt_sq]

/-- Energy coordinate of the graph. -/
@[simp] lemma massShellPoint_fst (m : ℝ) (x : X) :
    (massShellPoint m x).1 = massShellEnergy m x := rfl

/-- The inverse graph coordinate is spatial projection. -/
@[simp] lemma massShellPoint_snd (m : ℝ) (x : X) : (massShellPoint m x).2 = x := rfl

/-- The graph is unchanged by negating the mass. -/
@[simp] lemma massShellPoint_neg (m : ℝ) (x : X) :
    massShellPoint (-m) x = massShellPoint m x := by simp [massShellPoint]

/-- The energy is continuous even at the vertex. -/
@[fun_prop]
lemma continuous_massShellEnergy (m : ℝ) : Continuous (massShellEnergy (X := X) m) := by
  unfold massShellEnergy
  fun_prop

/-- Continuity of the graph parametrization. -/
@[fun_prop]
lemma continuous_massShellPoint (m : ℝ) : Continuous (massShellPoint (X := X) m) :=
  (continuous_massShellEnergy m).prodMk continuous_id

/-- The massive chart has no zero-energy point. -/
lemma massShellEnergy_pos (hm : m ≠ 0) (x : X) : 0 < massShellEnergy m x := by
  unfold massShellEnergy
  positivity

variable [InnerProductSpace ℝ X]

/-- The spatial part of the transformed momentum. -/
def massShellAction (m : ℝ) (L : (ℝ × X) ≃ₗ[ℝ] (ℝ × X)) (x : X) : X :=
  (L (massShellPoint m x)).2

/-- A point of positive energy is on the future shell exactly when it is on the graph. -/
lemma mem_massShell_prod_iff (p : ℝ × X) :
    p ∈ massShell (1, 0) m ↔ massShellPoint m p.2 = p ∧ 0 < p.1 := by
  simp only [mem_massShell, prodDiff_pseudoInner, real_inner_self_eq_norm_sq,
    Real.norm_eq_abs, sq_abs, Real.inner_apply,
    inner_zero_right, mul_one, sub_zero, massShellPoint, Prod.ext_iff, and_true]
  refine ⟨fun ⟨h, hp⟩ ↦ ⟨(Real.sqrt_eq_iff_eq_sq (by positivity) hp.le).2 (by linarith), hp⟩,
    fun ⟨h, hp⟩ ↦ ⟨?_, hp⟩⟩
  have hs := (Real.sqrt_eq_iff_eq_sq (by positivity) hp.le).1 h
  linarith

/-- Spatial momentum is a global coordinate on the shell, with domain the positive-energy
locus. No finite-dimensionality is needed for either direction. -/
def massShellHomeomorph (m : ℝ) :
    {x : X | 0 < massShellEnergy m x} ≃ₜ massShell ((1, 0) : ℝ × X) m := by
  refine ⟨⟨fun x ↦ ⟨massShellPoint m x, ?_⟩, fun p ↦ ⟨p.val.2, ?_⟩, fun _ ↦ rfl,
    fun p ↦ Subtype.ext ((mem_massShell_prod_iff _).1 p.property).1⟩, ?_, ?_⟩
  · exact (mem_massShell_prod_iff _).2 ⟨rfl, x.property⟩
  · obtain ⟨he, hp⟩ := (mem_massShell_prod_iff _).1 p.property
    exact lt_of_lt_of_eq hp (congrArg Prod.fst he).symm
  · exact ((continuous_massShellPoint m).comp continuous_subtype_val).subtype_mk _
  · exact continuous_subtype_val.snd.subtype_mk _

/-- The forward chart is the energy graph. -/
@[simp] lemma massShellHomeomorph_apply (x : {x : X | 0 < massShellEnergy m x}) :
    (massShellHomeomorph m x).val = massShellPoint m x.val := rfl

/-- The inverse chart forgets the time coordinate. -/
@[simp] lemma massShellHomeomorph_symm_apply (p : massShell ((1, 0) : ℝ × X) m) :
    ((massShellHomeomorph m).symm p).val = p.val.2 := rfl

/-- The differential of energy on the positive-energy locus. -/
lemma hasFDerivAt_massShellEnergy (hx : 0 < massShellEnergy m x) :
    HasFDerivAt (massShellEnergy m) ((massShellEnergy m x)⁻¹ • innerSL ℝ x) x := by
  have hx' : m ^ 2 + ‖x‖ ^ 2 ≠ 0 := (Real.sqrt_pos.1 hx).ne'
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (m ^ 2)).sqrt hx'
  refine h.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  simp [massShellEnergy, nsmul_eq_mul]
  ring

variable [FiniteDimensional ℝ X] {L : (ℝ × X) ≃ₗ[ℝ] (ℝ × X)}

/-- The induced action is continuous on the whole momentum space. -/
@[fun_prop]
lemma continuous_massShellAction (m : ℝ) (L : (ℝ × X) ≃ₗ[ℝ] (ℝ × X)) :
    Continuous (massShellAction m L) :=
  (L.continuous_of_finiteDimensional.comp (continuous_massShellPoint m)).snd

omit [FiniteDimensional ℝ X] in
/-- The graph intertwines a shell-preserving transformation and its spatial action. -/
lemma massShellPoint_action (h : MapsTo L (massShell (1, 0) m) (massShell (1, 0) m))
    (hx : 0 < massShellEnergy m x) :
    massShellPoint m (massShellAction m L x) = L (massShellPoint m x) ∧
      0 < massShellEnergy m (massShellAction m L x) := by
  have hp := (mem_massShell_prod_iff (m := m) (massShellPoint m x)).2 ⟨rfl, hx⟩
  have h' := (mem_massShell_prod_iff _).1 (h hp)
  exact ⟨h'.1, lt_of_lt_of_eq h'.2 (congrArg Prod.fst h'.1).symm⟩

omit [FiniteDimensional ℝ X] in
/-- Equivariance extends to zero energy since the vertex is fixed by linear maps. -/
lemma massShellPoint_massShellAction
    (h : MapsTo L (massShell (1, 0) m) (massShell (1, 0) m)) (x : X) :
    massShellPoint m (massShellAction m L x) = L (massShellPoint m x) := by
  rcases (Real.sqrt_nonneg (m ^ 2 + ‖x‖ ^ 2)).eq_or_lt with he | hp
  · obtain ⟨rfl, rfl⟩ := massShellEnergy_eq_zero_iff.1 he.symm
    have hz : massShellPoint (X := X) 0 0 = 0 := Prod.ext (by simp) rfl
    simp only [massShellAction, hz, map_zero, Prod.snd_zero]
  exact (massShellPoint_action h hp).1

omit [FiniteDimensional ℝ X] in
/-- The graph homeomorphism intertwines the spatial action and the ambient action. -/
lemma massShellHomeomorph_action
    (h : MapsTo L (massShell (1, 0) m) (massShell (1, 0) m))
    (x : {x : X | 0 < massShellEnergy m x}) :
    (massShellHomeomorph m
      ⟨massShellAction m L x, (massShellPoint_action h x.property).2⟩).val =
        L (massShellHomeomorph m x).val :=
  massShellPoint_massShellAction h x

omit [FiniteDimensional ℝ X] in
/-- Identity in spatial coordinates. -/
@[simp] lemma massShellAction_refl (m : ℝ) (x : X) :
    massShellAction m (LinearEquiv.refl ℝ _) x = x := rfl

omit [FiniteDimensional ℝ X] in
/-- Composition in spatial coordinates only needs the first map to preserve the sheet. -/
lemma massShellAction_trans (h : MapsTo L (massShell (1, 0) m) (massShell (1, 0) m))
    (G : (ℝ × X) ≃ₗ[ℝ] (ℝ × X)) (x : X) :
    massShellAction m (L.trans G) x = massShellAction m G (massShellAction m L x) :=
  congrArg (fun p ↦ (G p).2) (massShellPoint_massShellAction h x).symm

omit [FiniteDimensional ℝ X] in
/-- The inverse transformation recovers every spatial momentum, including the vertex. -/
lemma massShellAction_symm_apply_apply
    (h : MapsTo L (massShell (1, 0) m) (massShell (1, 0) m)) (x : X) :
    massShellAction m L.symm (massShellAction m L x) = x := by
  rw [← massShellAction_trans h, LinearEquiv.self_trans_symm, massShellAction_refl]

/-- Signed graph Jacobian. The cofactor of the spatial projection is the energy ratio. -/
lemma det_fderiv_massShellAction (hL : L ∈ isometryGroup (ℝ × X))
    (hx : 0 < massShellEnergy m x) :
    (fderiv ℝ (massShellAction m L) x).det =
      L.toLinearMap.det * ((L (massShellPoint m x)).1 / massShellEnergy m x) := by
  let l := (massShellEnergy m x)⁻¹ • innerSL ℝ x
  have hd : HasFDerivAt (massShellAction m L)
      ((ContinuousLinearMap.snd ℝ ℝ X).comp
        (L.toContinuousLinearEquiv.toContinuousLinearMap.comp (l.prod (.id ℝ X)))) x :=
    (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt.comp x
      (L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
        ((hasFDerivAt_massShellEnergy hx).prodMk (hasFDerivAt_id x)))
  rw [hd.fderiv]
  refine (L.det_snd_comp_graph l.toLinearMap).trans (congrArg (L.toLinearMap.det * ·) ?_)
  have h := pseudoInner_map_map hL (massShellPoint m x) (L.symm (1, 0))
  rw [L.apply_symm_apply] at h
  simp only [prodDiff_pseudoInner, Real.inner_apply, mul_one, inner_zero_right, sub_zero] at h
  rw [h]
  simp only [l, ContinuousLinearMap.coe_coe, smul_apply, smul_eq_mul,
    innerSL_apply_apply, massShellPoint]
  field_simp

/-- Differentiability of the spatial action away from the zero-energy vertex. -/
lemma differentiableAt_massShellAction (L : (ℝ × X) ≃ₗ[ℝ] (ℝ × X))
    (hx : 0 < massShellEnergy m x) : DifferentiableAt ℝ (massShellAction m L) x :=
  (L.toContinuousLinearEquiv.differentiableAt.comp x
    ((hasFDerivAt_massShellEnergy hx).differentiableAt.prodMk differentiableAt_id)).snd

omit [FiniteDimensional ℝ X] in
/-- A bijection of the shell induces a bijection of the positive-energy locus. -/
lemma bijOn_massShellAction
    (h : BijOn L (massShell (1, 0) m) (massShell (1, 0) m)) :
    BijOn (massShellAction m L) {x | 0 < massShellEnergy m x} {x | 0 < massShellEnergy m x} := by
  refine ⟨fun _ hx ↦ (massShellPoint_action h.mapsTo hx).2, ?_, ?_⟩
  · intro x hx y hy he
    have e := congrArg (massShellPoint m) he
    rw [(massShellPoint_action h.mapsTo hx).1, (massShellPoint_action h.mapsTo hy).1] at e
    exact congrArg Prod.snd (L.injective e)
  intro x hx
  obtain ⟨p, hp, he⟩ := h.surjOn ((mem_massShell_prod_iff (m := m) (massShellPoint m x)).2
    ⟨rfl, hx⟩)
  obtain ⟨hp', hp0⟩ := (mem_massShell_prod_iff _).1 hp
  refine ⟨p.2, lt_of_lt_of_eq hp0 (congrArg Prod.fst hp').symm, ?_⟩
  unfold massShellAction
  rw [hp', he]
  rfl

variable [MeasurableSpace X] [BorelSpace X]

/-- Spatial mass-shell density. At the vertex real inversion gives zero, also in spatial
dimension zero where the vertex has positive Haar measure. -/
def massShellDensity (m : ℝ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * massShellEnergy m x)⁻¹

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
/-- The density is Borel measurable. -/
@[fun_prop]
lemma measurable_massShellDensity (m : ℝ) : Measurable (massShellDensity (X := X) m) :=
  (measurable_const.mul (continuous_massShellEnergy m).measurable).inv.ennreal_ofReal

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
/-- The density is concentrated on positive energies. -/
lemma ae_massShellEnergy_pos (μ : Measure X) (m : ℝ) :
    ∀ᵐ x ∂μ.withDensity (massShellDensity m), 0 < massShellEnergy m x := by
  rw [ae_withDensity_iff (measurable_massShellDensity m)]
  exact Filter.Eventually.of_forall fun x hx ↦ by
    simpa [massShellDensity, ENNReal.ofReal_eq_zero, not_le] using hx

/-- Invariance under the induced action, for any normalization of spatial Haar measure. -/
lemma map_massShellAction (μ : Measure X) [μ.IsAddHaarMeasure]
    (hL : L ∈ isometryGroup (ℝ × X))
    (h : BijOn L (massShell (1, 0) m) (massShell (1, 0) m)) :
    (μ.withDensity (massShellDensity m)).map (massShellAction m L) =
      μ.withDensity (massShellDensity m) := by
  let s := {x : X | 0 < massShellEnergy m x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const
    (continuous_massShellEnergy m).measurable
  have hm := (continuous_massShellAction m L).measurable
  have hb := bijOn_massShellAction h
  have he (A : Set X) : μ.withDensity (massShellDensity m) A =
      μ.withDensity (massShellDensity m) (s ∩ A) :=
    (Measure.measure_inter_eq_of_ae (ae_massShellEnergy_pos μ m)).symm
  ext A hA
  have hB := hs.inter (hm hA)
  have hi : massShellAction m L '' (s ∩ massShellAction m L ⁻¹' A) = s ∩ A :=
    (image_inter_preimage _ _ _).trans (congrArg (· ∩ A) hb.image_eq)
  rw [Measure.map_apply hm hA, he _, he A, withDensity_apply _ hB,
    withDensity_apply _ (hs.inter hA), ← hi,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hB
      (fun x hx ↦ (differentiableAt_massShellAction L hx.1).hasFDerivAt.hasFDerivWithinAt)
      (hb.injOn.mono inter_subset_left) (massShellDensity m)]
  refine setLIntegral_congr_fun hB fun x hx ↦ ?_
  have hx0 : 0 < massShellEnergy m x := hx.1
  obtain ⟨hp, hy⟩ := massShellPoint_action h.mapsTo hx0
  have hp0 : massShellEnergy m (massShellAction m L x) = (L (massShellPoint m x)).1 :=
    congrArg Prod.fst hp
  rw [det_fderiv_massShellAction hL hx0, ← hp0, abs_mul, abs_det_of_mem_isometryGroup hL,
    one_mul, abs_of_pos (div_pos hy hx0), massShellDensity, massShellDensity,
    ← ENNReal.ofReal_mul (div_pos hy hx0).le]
  congr 1
  field_simp

end PseudoInnerProductSpace
