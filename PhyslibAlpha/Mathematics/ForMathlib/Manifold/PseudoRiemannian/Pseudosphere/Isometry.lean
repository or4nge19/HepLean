/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Pseudosphere
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Killing.Submanifold
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.IndefiniteDiagonal

/-!
# Isometries and Killing fields of pseudospheres

A linear isometry `f` of a pseudo-inner product space `V` maps each pseudosphere
`pseudosphere V c = {⟪x, x⟫ = c}` to itself and restricts to an analytic diffeomorphism of it
(`pseudosphere.diffeomorphOfIsOrthogonal`), which is an isometry of the induced metric
(`Diffeomorph.IsIsometry`): the inclusion composed with the restriction is `f` composed with the
inclusion, an isometric immersion (`PseudoRiemannian.IsIsometricImmersion.of_comp`). A
skew-adjoint `A ∈ so(V)` is tangent to every pseudosphere, and its restriction
`pseudosphere.skewField n A` is a Killing field: the linear field `y ↦ A y` of `V` is Killing
(O'Neill, Example 9.29(2)) and a tangent Killing field restricts to a Killing field (O'Neill,
Exercise 9.7(a)). Nothing depends on the signature or on the sign of
`c`.

## i. Overview

In coordinates, if `B = ⟪·, ·⟫` has Gram matrix `η` in a basis `b`
(`LinearMap.toMatrix₂ b b B = η`), then a linear map whose matrix lies in
`Matrix.indefiniteOrthogonalGroup p q ℝ` restricts to an isometry, and one whose matrix lies in
`LieAlgebra.Orthogonal.so' p q ℝ` restricts to a Killing field. On the model space `p ⊕ q → ℝ`
with `PseudoInnerProductSpace.ofIndefiniteDiagonal p q`, `O(p, q)` acts by matrix
multiplication.

## ii. Key results

* `PseudoRiemannian.isIsometry_diffeomorphOfIsOrthogonal`: linear isometries of `V`
  restrict to isometries of each pseudosphere, the restriction step in the proof of O'Neill,
  Proposition 4.30.
* `PseudoRiemannian.existsUnique_linearIsometry_pseudosphere`,
  `PseudoRiemannian.exists_isIsometry_pseudosphere`: **O'Neill, Proposition 4.30**, for every
  pseudosphere and pseudohyperbolic space: a linear isometry `T_p ≃ T_q` is induced by a unique
  linear isometry of `V` sending `p` to `q`, whose restriction is an isometry `Φ` with
  `Φ p = q` and `dΦ_p = L`.
* `PseudoRiemannian.isKilling_skewField`: `so(V)` acts by Killing fields.
* `PseudoRiemannian.isIsometry_of_toMatrix_mem_indefiniteOrthogonalGroup`,
  `PseudoRiemannian.isKilling_skewField_of_toMatrix_mem_so'`: the same in a basis with Gram matrix
  `η`, through `O(p, q)` and `so' p q`.
* `Matrix.IndefiniteOrthogonalGroup.smul_mem_pseudosphere`,
  `PseudoRiemannian.isIsometry_indefiniteOrthogonalGroup`,
  `PseudoRiemannian.isKilling_skewField_of_mem_so'`: on the model space `p ⊕ q → ℝ`.

## iii. Table of contents

- A. Isometries and Killing fields of pseudospheres
- B. Prescribed tangent isometries (O'Neill, Proposition 4.30)
- C. The indefinite orthogonal group

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Proposition 4.30, Example 9.29 and Exercise 9.7.
-/

/-!
## A. Isometries and Killing fields of pseudospheres
-/

public section

open Module Function Set
open scoped Manifold ContDiff

namespace PseudoRiemannian

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  {c : ℝ} [NeZero c] {n : ℕ} [Fact (finrank ℝ V = n + 1)]

attribute [local instance] tangentPseudoInnerProductSpace

/-- Linear isometries restrict to isometries of pseudospheres, the restriction step in the proof
of O'Neill, Proposition 4.30: for `f` preserving the form, the restriction of `f` to
`pseudosphere V c` is an isometry of the induced metric. Through the inclusion `ι` it reads
`ι ∘ f|_S = f ∘ ι`, a composition of isometric immersions. -/
lemma isIsometry_diffeomorphOfIsOrthogonal (f : V →L[ℝ] V)
    (hf : (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm.IsOrthogonal f) :
    (pseudosphere.diffeomorphOfIsOrthogonal (c := c) n f hf).IsIsometry :=
  (isIsometricImmersion_coe_pseudosphere.of_comp
    ((isIsometricImmersion_continuousLinearMap hf).comp isIsometricImmersion_coe_pseudosphere)
    ((pseudosphere.diffeomorphOfIsOrthogonal n f hf).contMDiff.of_le le_top)
    (by simp)).isIsometricAt

/-- `so(V)` acts on pseudospheres by Killing fields (O'Neill, Example 9.29(2) and
Exercise 9.7(a)): for skew-adjoint `A`, the restriction `skewField n A` of the linear field
`y ↦ A y` to `pseudosphere V c` is Killing for its induced metric, in every signature and for every
`c ≠ 0`. -/
lemma isKilling_skewField {A : V →L[ℝ] V}
    (hA : LinearMap.IsSkewAdjoint (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
      V)).toBilinForm
      A) :
    IsKilling (𝓡 n) (pseudosphere.skewField (c := c) n A) :=
  haveI : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  IsKilling.of_isIsometricImmersion isIsometricImmersion_coe_pseudosphere
    (isKilling_of_isSkewAdjoint hA) (fun x ↦ pseudosphere.mvfderiv_coe_skewField hA x)
    ((pseudosphere.contMDiff_skewField A).mdifferentiable one_ne_zero)

end General

/-!
## B. Prescribed tangent isometries (O'Neill, Proposition 4.30)
-/

section Prescribed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  {c : ℝ} [NeZero c] {n : ℕ} [Fact (finrank ℝ V = n + 1)]

attribute [local instance] tangentPseudoInnerProductSpace

/-- The derivative of the restriction of a linear isometry, read in `V`: `dι (dφ v) = f (dι v)`
for the restriction `φ` of `f` to `pseudosphere V c` and the inclusion `ι`. -/
lemma mvfderiv_coe_diffeomorphOfIsOrthogonal (f : V →L[ℝ] V)
    (hf : (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm.IsOrthogonal f)
    (x : pseudosphere V c) (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) (pseudosphere.diffeomorphOfIsOrthogonal n f hf x)
        (mfderiv (𝓡 n) (𝓡 n) (pseudosphere.diffeomorphOfIsOrthogonal n f hf) x v) =
      f (mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) x v) := by
  have hcoe (y : pseudosphere V c) :
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, V) ((↑) : pseudosphere V c → V) y :=
    (contMDiff_coe_pseudosphere (m := 1) y).mdifferentiableAt one_ne_zero
  have hφ : MDifferentiableAt (𝓡 n) (𝓡 n) (pseudosphere.diffeomorphOfIsOrthogonal n f hf) x :=
    ((pseudosphere.diffeomorphOfIsOrthogonal n f hf).contMDiff x).mdifferentiableAt (by simp)
  have h1 := mvfderiv_comp_apply x (hcoe (pseudosphere.diffeomorphOfIsOrthogonal n f hf x)) hφ v
  have hcomp : ((↑) : pseudosphere V c → V) ∘ pseudosphere.diffeomorphOfIsOrthogonal n f hf =
      f ∘ ((↑) : pseudosphere V c → V) := funext fun _ ↦ rfl
  rw [hcomp] at h1
  have h2 := mvfderiv_comp_apply x (f.contMDiff.mdifferentiableAt (n := 1) one_ne_zero) (hcoe x) v
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h2
  rw [← h1, h2]
  rfl

/-- **O'Neill, Proposition 4.30**, for every pseudosphere and pseudohyperbolic space
`⟪v, v⟫ = c ≠ 0` of every pseudo-inner product space, with a linear isometry `L` of tangent
spaces in place of frames: for points `p`, `q` and `L : T_p ≃ T_q` preserving the metric, there
is a unique linear isometry `A` of `V` with `A p = q` inducing `L`, that is
`A (dι u) = dι (L u)`. It is `A w = (⟪p, w⟫ / c) q + dι_q (L (g_p w))`, with `g_p` the graph
chart at `p`, the inverse of `dι_p` on `p^⊥`; it is determined on `ℝ p ⊕ p^⊥ = V`. Beats O'Neill
(frames, one sign of the form at a time) by quantifying over linear isometries in every signature,
and stating the uniqueness of `A`. -/
lemma existsUnique_linearIsometry_pseudosphere (p q : pseudosphere V c)
    (L : TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) q)
    (hL : ∀ u w, pseudoInner ℝ (L u) (L w) = pseudoInner ℝ u w) :
    ∃! A : V ≃ₗ[ℝ] V, (∀ x y, pseudoInner ℝ (A x) (A y) = pseudoInner ℝ x y) ∧ A p = q ∧
      ∀ u, A (mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) p u) =
        mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) q (L u) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have hc : c ≠ 0 := NeZero.ne c
  set ιp := mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) p with hιp
  set ιq := mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) q with hιq
  set g : V →L[ℝ] TangentSpace (𝓡 n) p := pseudosphere.graphChartFun n p with hg
  -- `w = (⟪p, w⟫ / c) p + ιp (g w)`
  have hdec (w : V) : ιp (g w) = w - (pseudoInner ℝ (p : V) w / c) • (p : V) :=
    pseudosphere.mvfderiv_coe_graphChartFun p w
  have hgι (u : TangentSpace (𝓡 n) p) : g (ιp u) = u := by
    apply injective_mvfderiv_subtypeVal_pseudosphere p
    rw [hdec, inner_mvfderiv_coe_pseudosphere, zero_div, zero_smul, sub_zero]
  have hmet (x : pseudosphere V c) (v v' : TangentSpace (𝓡 n) x) :
      pseudoInner ℝ (mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) x v)
        (mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) x v') = pseudoInner ℝ v v' :=
    isIsometricImmersion_coe_pseudosphere.inner_mvfderiv x v v'
  let A₀ : V →ₗ[ℝ] V :=
    ((c⁻¹ • PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (p : V) : V →L[ℝ] ℝ) :
      V →ₗ[ℝ] ℝ).smulRight (q : V) + (ιq : TangentSpace (𝓡 n) q →ₗ[ℝ] V) ∘ₗ L ∘ₗ
        (g : V →ₗ[ℝ] TangentSpace (𝓡 n) p)
  have hA₀ (w : V) : A₀ w = (pseudoInner ℝ (p : V) w / c) • (q : V) + ιq (L (g w)) := by
    simp [A₀, div_eq_inv_mul, PseudoInnerProductSpace.pseudoInnerSL_apply]
  have hiso (x y : V) : pseudoInner ℝ (A₀ x) (A₀ y) = pseudoInner ℝ x y := by
    have hq (v : TangentSpace (𝓡 n) q) : pseudoInner ℝ (q : V) (ιq v) = 0 :=
      inner_mvfderiv_coe_pseudosphere q v
    have hq' (v : TangentSpace (𝓡 n) q) : pseudoInner ℝ (ιq v) (q : V) = 0 := by
      rw [real_pseudoInner_comm, hq]
    have hLL : pseudoInner ℝ (ιq (L (g x))) (ιq (L (g y))) =
        pseudoInner ℝ (ιp (g x)) (ιp (g y)) := by
      rw [hιq, hιp, hmet, hmet, hL]
    have hpx : pseudoInner ℝ x (p : V) = pseudoInner ℝ (p : V) x := real_pseudoInner_comm _ _
    have hpp : pseudoInner ℝ (p : V) (p : V) = c := inner_coe_pseudosphere p
    have hqq : pseudoInner ℝ (q : V) (q : V) = c := inner_coe_pseudosphere q
    rw [hA₀, hA₀]
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, hqq, hq, hq', mul_zero, add_zero]
    rw [hLL, hdec, hdec]
    simp only [pseudoInner_sub_left, pseudoInner_sub_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, hpp, hpx]
    field_simp
    ring
  have hinj : Function.Injective A₀ :=
    PseudoInnerProductSpace.injective_of_inner_eq one_ne_zero fun u w ↦
      (hiso u w).trans (one_mul _).symm
  have hg0 : g (p : V) = 0 := pseudosphere.graphChartFun_self n p
  have hAp : A₀ p = q := by
    rw [hA₀, inner_coe_pseudosphere, div_self hc, one_smul, hg0, map_zero, map_zero, add_zero]
  have hAt (u : TangentSpace (𝓡 n) p) : A₀ (ιp u) = ιq (L u) := by
    rw [hA₀, inner_mvfderiv_coe_pseudosphere, zero_div, zero_smul, zero_add, hgι]
  refine ⟨LinearEquiv.ofInjectiveEndo A₀ hinj, ⟨hiso, hAp, hAt⟩, fun B hB ↦ ?_⟩
  refine LinearEquiv.ext fun w ↦ ?_
  have hw : w = (pseudoInner ℝ (p : V) w / c) • (p : V) + ιp (g w) := by
    rw [hdec]; abel
  rw [LinearEquiv.coe_ofInjectiveEndo, hw, map_add, map_add, map_smul, map_smul, hB.2.1, hAp,
    hB.2.2, hAt]

/-- **O'Neill, Proposition 4.30**, the isometry: for points `p`, `q` of a pseudosphere and a
linear isometry `L : T_p ≃ T_q`, there is an analytic isometry `Φ` of the pseudosphere with
`Φ p = q` and `dΦ_p = L`, the restriction of the linear isometry of
`existsUnique_linearIsometry_pseudosphere`. -/
lemma exists_isIsometry_pseudosphere (p q : pseudosphere V c)
    (L : TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) q)
    (hL : ∀ u w, pseudoInner ℝ (L u) (L w) = pseudoInner ℝ u w) :
    ∃ Φ : pseudosphere V c ≃ₘ^ω⟮𝓡 n, 𝓡 n⟯ pseudosphere V c,
      Φ.IsIsometry ∧ Φ p = q ∧ ∀ u, mfderiv (𝓡 n) (𝓡 n) Φ p u = L u := by
  obtain ⟨A, ⟨hA, hAp, hAt⟩, -⟩ := existsUnique_linearIsometry_pseudosphere p q L hL
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  set f : V →L[ℝ] V := LinearMap.toContinuousLinearMap (A : V →ₗ[ℝ] V) with hfdef
  have hf : (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm.IsOrthogonal f :=
    fun x y ↦ hA x y
  have hΦp : pseudosphere.diffeomorphOfIsOrthogonal n f hf p = q := Subtype.ext hAp
  refine ⟨pseudosphere.diffeomorphOfIsOrthogonal n f hf, isIsometry_diffeomorphOfIsOrthogonal f hf,
    hΦp, fun u ↦ injective_mvfderiv_subtypeVal_pseudosphere q ?_⟩
  have h := mvfderiv_coe_diffeomorphOfIsOrthogonal f hf p u
  rw [hΦp] at h
  exact h.trans (hAt u)

end Prescribed

/-!
## C. The indefinite orthogonal group
-/

section Basis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  {c : ℝ} [NeZero c] {n : ℕ} [Fact (finrank ℝ V = n + 1)]
  {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
  (b : Basis (p ⊕ q) ℝ V)

attribute [local instance] tangentPseudoInnerProductSpace

/-- `O(p, q)` acts on pseudospheres by isometries: in a basis `b` in which the form has Gram
matrix `η`, a linear map whose matrix lies in `O(p, q)` preserves the form
(`LinearMap.toMatrix_mem_indefiniteOrthogonalGroup_iff`), hence restricts to an isometry of each
pseudosphere. -/
lemma isIsometry_of_toMatrix_mem_indefiniteOrthogonalGroup
    (hb : LinearMap.toMatrix₂ b b (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
      V)).toBilinForm =
      LieAlgebra.Orthogonal.indefiniteDiagonal p q ℝ)
    {f : V →L[ℝ] V} (hf : LinearMap.toMatrix b b f ∈ Matrix.indefiniteOrthogonalGroup p q ℝ) :
    (pseudosphere.diffeomorphOfIsOrthogonal (c := c) n f
      ((LinearMap.toMatrix_mem_indefiniteOrthogonalGroup_iff b hb f).mp hf)).IsIsometry :=
  isIsometry_diffeomorphOfIsOrthogonal f _

/-- `so' p q` acts on pseudospheres by Killing fields: in a basis `b` in which the form has Gram
matrix `η`, a linear map whose matrix lies in `so' p q` is skew-adjoint
(`LinearMap.toMatrix_mem_so'_iff`), hence restricts to a Killing field of each pseudosphere. -/
lemma isKilling_skewField_of_toMatrix_mem_so'
    (hb : LinearMap.toMatrix₂ b b (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
      V)).toBilinForm =
      LieAlgebra.Orthogonal.indefiniteDiagonal p q ℝ)
    {A : V →L[ℝ] V} (hA : LinearMap.toMatrix b b A ∈ LieAlgebra.Orthogonal.so' p q ℝ) :
    IsKilling (𝓡 n) (pseudosphere.skewField (c := c) n A) :=
  isKilling_skewField ((LinearMap.toMatrix_mem_so'_iff b hb A).mp hA)

end Basis

section Model

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
  {c : ℝ} [NeZero c] {n : ℕ} [Fact (finrank ℝ (p ⊕ q → ℝ) = n + 1)]

attribute [local instance] PseudoInnerProductSpace.ofIndefiniteDiagonal
  tangentPseudoInnerProductSpace

/-- `O(p, q)` acts on `p ⊕ q → ℝ` by linear isometries of the form of signature `(p, q)`. -/
lemma _root_.Matrix.IndefiniteOrthogonalGroup.isOrthogonal_toContinuousLinearMap
    (A : Matrix.indefiniteOrthogonalGroup p q ℝ) :
    (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := p ⊕ q → ℝ)).toBilinForm.IsOrthogonal
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (A : Matrix (p ⊕ q) (p ⊕ q) ℝ))) := by
  have h := Matrix.mem_indefiniteOrthogonalGroup_iff_isOrthogonal.mp A.2
  intro x y
  simpa [Matrix.toLin'_apply] using h x y

omit [NeZero c] in
/-- `O(p, q)` acts on the pseudospheres of signature `(p, q)`. -/
lemma _root_.Matrix.IndefiniteOrthogonalGroup.smul_mem_pseudosphere
    (A : Matrix.indefiniteOrthogonalGroup p q ℝ) {v : p ⊕ q → ℝ}
    (hv : v ∈ pseudosphere (p ⊕ q → ℝ) c) : A • v ∈ pseudosphere (p ⊕ q → ℝ) c := by
  have h := pseudosphere.mapsTo_of_isOrthogonal (c := c)
    (Matrix.IndefiniteOrthogonalGroup.isOrthogonal_toContinuousLinearMap A) hv
  simpa [Matrix.toLin'_apply, Matrix.IndefiniteOrthogonalGroup.smul_def] using h

/-- `O(p, q)` acts on the pseudospheres of signature `(p, q)` by isometries: the restriction
of `x ↦ A x` is an isometry of the induced metric. For `q = Unit` and `c > 0`, or `p = Unit` and
`c < 0`, this is the Lorentz group acting on de Sitter space. -/
lemma isIsometry_indefiniteOrthogonalGroup (A : Matrix.indefiniteOrthogonalGroup p q ℝ) :
    (pseudosphere.diffeomorphOfIsOrthogonal (c := c) n
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (A : Matrix (p ⊕ q) (p ⊕ q) ℝ)))
      (Matrix.IndefiniteOrthogonalGroup.isOrthogonal_toContinuousLinearMap A)).IsIsometry :=
  isIsometry_diffeomorphOfIsOrthogonal _ _

/-- `so' p q` acts on the pseudospheres of signature `(p, q)` by Killing fields: the
restriction of `x ↦ X x` is Killing, for every `X ∈ so' p q ℝ`. -/
lemma isKilling_skewField_of_mem_so' {X : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hX : X ∈ LieAlgebra.Orthogonal.so' p q ℝ) :
    IsKilling (𝓡 n)
      (pseudosphere.skewField (c := c) n (LinearMap.toContinuousLinearMap (Matrix.toLin' X))) :=
  isKilling_skewField fun x y ↦ by
    simpa [Matrix.toLin'_apply] using Matrix.mem_so'_iff_isSkewAdjoint.mp hX x y

end Model

end PseudoRiemannian
