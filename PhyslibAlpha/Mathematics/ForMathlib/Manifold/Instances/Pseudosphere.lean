/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Musical
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.ProdDiff
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoAdjoint
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Manifold structure on pseudospheres

The pseudosphere `pseudosphere V c = {v | ⟪v, v⟫ = c}` of a finite-dimensional pseudo-inner product
space `V` is, for `c ≠ 0`, an analytic manifold modelled on `EuclideanSpace ℝ (Fin n)`, where
`finrank ℝ V = n + 1`.

## i. Overview

In a Lorentzian space it is de Sitter space for `c > 0` and the two-sheeted
hyperboloid for `c < 0`; anti-de Sitter space is the case `c < 0` of index `2`. In an inner product
space it is the sphere of radius `√c`, and the unit pseudosphere is analytically diffeomorphic to
the unit sphere.

The chart at `x` is the graph chart over the tangent hyperplane `ker ⟪x, ·⟫`. Since
`⟪x, x⟫ = c ≠ 0`, `V = ker ⟪x, ·⟫ ⊕ ℝ x`; the projection `y ↦ y - (⟪x, y⟫ / c) • x` along `x`
maps the half `0 < ⟪x, y⟫ / c` of the pseudosphere homeomorphically onto the region
`⟪u, u⟫ / c < 1` of the hyperplane, with inverse `u ↦ u + √(1 - ⟪u, u⟫ / c) • x`. The forward map
is linear on `V` and the inverse is analytic where the radicand is positive, so all chart
transitions are analytic.

* `pseudosphere V c`: the level set `{v | ⟪v, v⟫ = c}`, for any `Inner ℝ V`.
* `pseudosphere.graphChart n x`: the graph chart at `x`, an open partial homeomorphism onto an open
  subset of `EuclideanSpace ℝ (Fin n)`, with `pseudosphere.tangentEmbedding n x` the linear part
  of its inverse.
* `pseudosphere.instChartedSpace`, `pseudosphere.instIsManifold`: for `[NeZero c]` and
  `[Fact (finrank ℝ V = n + 1)]`, `pseudosphere V c` is an analytic manifold modelled on
  `EuclideanSpace ℝ (Fin n)`.
* `pseudosphere.smulDiffeomorph`: scaling by `a ≠ 0` is an analytic diffeomorphism from
  `pseudosphere V c` onto `pseudosphere V (a ^ 2 * c)`.
* `pseudosphere.diffeomorphSphere`: for an inner product space and `0 < c`, `pseudosphere E c` is
  analytically diffeomorphic to the unit sphere.
* `pseudosphere.sheet e`: the open subset `{x | ⟪x, e⟫ < 0}`.
* `pseudosphere.diffeomorphOfIsOrthogonal n f hf`: a linear map preserving the form restricts to an
  analytic diffeomorphism of the pseudosphere.
* `pseudosphere.skewField n A`: the restriction `x ↦ graphChartFun n x (A x)` of the linear field
  of `A`, tangent for skew-adjoint `A`.

**Implementation notes**

The nonvanishing of `c` is the class `NeZero c` and the dimension is fixed by
`Fact (finrank ℝ V = n + 1)`, as for `EuclideanSpace.instChartedSpaceSphere`. The identification
of `ker ⟪x, ·⟫` with `EuclideanSpace ℝ (Fin n)` is an arbitrary continuous linear equivalence,
chosen by dimension count. Off the target of a chart the inverse formula leaves the pseudosphere
(the radicand is negative), so the inverse chart takes the junk value `x` there.

## ii. Key results

* `contMDiff_coe_pseudosphere`: the inclusion `pseudosphere V c → V` is analytic.
* `ContMDiff.codRestrict_pseudosphere`: a `C^m` map into `V` with values in the pseudosphere is
  `C^m` into the pseudosphere.
* `mvfderiv_coe_pseudosphere`: the differential of the inclusion at `x` is
  `tangentEmbedding n x`.
* `range_mvfderiv_subtypeVal_pseudosphere`: its range is the tangent hyperplane `ker ⟪x, ·⟫`.
* `injective_mvfderiv_subtypeVal_pseudosphere`: it is injective.
* `pseudosphere_eq_sphere`: in an inner product space, `pseudosphere E c = sphere 0 √c` for
  `0 ≤ c`; `pseudosphere_eq_empty` for `c < 0`.
* `isConnected_pseudosphere_iff`: for `c > 0` the pseudosphere is connected iff the coindex is
  at least `2`, and then path-connected (`isPathConnected_pseudosphere`);
  `isConnected_pseudosphere_iff_of_neg`: for `c < 0`, iff the index is at least `2`. So de Sitter
  space is connected in dimension at least `2`, and the Lorentzian hyperboloid of `c < 0` is not.
* `PseudoInnerProductSpace.exists_posDef_add_orthogonal_nonpos`: a maximal positive subspace
  splits off orthogonally, with a nonpositive complement.
* `pseudosphere.mapsTo_of_isOrthogonal`, `pseudosphere.contMDiff_mapsTo_restrict`: maps
  preserving the form (`LinearMap.IsOrthogonal`) preserve pseudospheres, analytically.
* `pseudosphere.mvfderiv_coe_graphChartFun`: the graph chart at `x` is the tangential projection
  `w ↦ w - (⟪x, w⟫ / c) • x`; `pseudosphere.contMDiff_graphChartFun_section`: the tangential
  projection of a `C^m` map is a `C^m` vector field; `pseudosphere.mvfderiv_coe_skewField`,
  `pseudosphere.contMDiff_skewField`: the restricted linear fields.

## iii. Table of contents

- A. Manifold structure on pseudospheres
- B. The quadratic form
- C. The graph charts
- D. The manifold structure
- E. Scaling and spheres
- F. Linear isometries
- G. Tangential projections and vector fields
- H. Killing fields of `so(V)`
- I. Connectedness

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Proposition 4.30, Example 9.29 and Exercise 9.7.
-/

/-!
## A. Manifold structure on pseudospheres
-/

@[expose] public section

noncomputable section

open Module Function Set Metric
open scoped Manifold ContDiff Topology

/-- The pseudo-inner product, written as Mathlib writes a real inner product. -/
local notation "⟪" x ", " y "⟫" => pseudoInner ℝ x y

/-- The pseudosphere `{v | ⟪v, v⟫ = c}`, a level set of the quadratic form `v ↦ ⟪v, v⟫`.

For a pseudo-inner product space and `c ≠ 0` it is an analytic manifold
(`pseudosphere.instIsManifold`); for an inner product space and `0 ≤ c` it is `sphere 0 √c`
(`pseudosphere_eq_sphere`). -/
def pseudosphere (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [PseudoInnerProductSpace ℝ V] (c : ℝ) : Set V :=
  {v | ⟪v, v⟫ = c}

@[simp]
lemma mem_pseudosphere {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [PseudoInnerProductSpace ℝ V] {c : ℝ} {v : V} :
    v ∈ pseudosphere V c ↔ ⟪v, v⟫ = c :=
  Iff.rfl

lemma inner_coe_pseudosphere {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [PseudoInnerProductSpace ℝ V] {c : ℝ} (x : pseudosphere V c) :
    ⟪(x : V), x⟫ = c :=
  x.2

/-!
## B. The quadratic form
-/

namespace PseudoInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]

/-- The quadratic form of a pseudo-inner product is analytic. -/
lemma contDiff_inner_self {m : ℕ∞ω} : ContDiff ℝ m fun v : V ↦ ⟪v, v⟫ := by
  simp only [← pseudoInnerSL_apply (𝕜 := ℝ)]
  exact (pseudoInnerSL (𝕜 := ℝ) (E := V)).contDiff.clm_apply contDiff_id

/-- The derivative of the quadratic form at `v` is `2 ⟪v, ·⟫`. -/
lemma hasFDerivAt_inner_self (v : V) :
    HasFDerivAt (fun w : V ↦ ⟪w, w⟫) (2 • pseudoInnerSL (𝕜 := ℝ) v) v := by
  have h := (pseudoInnerSL (𝕜 := ℝ) (E := V)).hasFDerivAt.clm_apply (hasFDerivAt_id v)
  simp only [pseudoInnerSL_apply (𝕜 := ℝ)] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [pseudoInnerSL_apply (𝕜 := ℝ), real_pseudoInner_comm v w, two_smul]

/-- Membership in the kernel of `⟪x, ·⟫`, the tangent hyperplane of a pseudosphere at `x`. -/
lemma mem_ker_pseudoInnerSL {x u : V} : u ∈ (pseudoInnerSL (𝕜 := ℝ) x).ker ↔ ⟪x, u⟫ = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, pseudoInnerSL_apply]

end PseudoInnerProductSpace

namespace pseudosphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  {c : ℝ}

/-- Scaling by `a` maps `pseudosphere V c` into `pseudosphere V (a ^ 2 * c)`. -/
lemma smul_mem {a : ℝ} {v : V} (hv : v ∈ pseudosphere V c) :
    a • v ∈ pseudosphere V (a ^ 2 * c) := by
  rw [mem_pseudosphere] at hv ⊢
  rw [real_pseudoInner_smul_left, pseudoInner_smul_right, hv]
  ring

/-- The splitting `V = ker ⟪x, ·⟫ ⊕ ℝ x` is orthogonal: the square of `u + t • x` is
`⟪u, u⟫ + t ^ 2 * c`. -/
lemma inner_add_smul_self {x u : V} (hx : ⟪x, x⟫ = c) (hu : ⟪x, u⟫ = 0) (t : ℝ) :
    ⟪u + t • x, u + t • x⟫ = ⟪u, u⟫ + t ^ 2 * c := by
  have hu' : ⟪u, x⟫ = 0 := by rw [real_pseudoInner_comm]; exact hu
  simp only [pseudoInner_add_left, pseudoInner_add_right,
    real_pseudoInner_smul_left, pseudoInner_smul_right, hx,
    hu, hu']
  ring

/-- The open subset `{x | ⟪x, e⟫ < 0}` of a pseudosphere, an analytic manifold by restriction.
For `c < 0`, `V` Lorentzian and `⟪e, e⟫ < 0`, this is the half of the two-sheeted hyperboloid
taken as the hyperboloid model of hyperbolic space. -/
def sheet (e : V) : TopologicalSpace.Opens (pseudosphere V c) where
  carrier := {x | ⟪(x : V), e⟫ < 0}
  is_open' := isOpen_lt (by
    simp only [real_pseudoInner_comm e _,
      ← PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ)]
    fun_prop) continuous_const

@[simp]
lemma mem_sheet {e : V} {x : pseudosphere V c} : x ∈ sheet e ↔ ⟪(x : V), e⟫ < 0 :=
  Iff.rfl

/-!
## C. The graph charts
-/

variable [NeZero c]

/-- The projection `y ↦ y - (⟪x, y⟫ / c) • x` of `V` onto the tangent hyperplane `ker ⟪x, ·⟫`,
along `x`. -/
def tangentProj (x : pseudosphere V c) :
    V →L[ℝ] (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (x : V)).ker :=
  (ContinuousLinearMap.id ℝ V -
      (c⁻¹ • PseudoInnerProductSpace.pseudoInnerSL (𝕜 :=
        ℝ) (x : V)).smulRight (x : V)).codRestrict _
    fun y ↦ by
      rw [PseudoInnerProductSpace.mem_ker_pseudoInnerSL]
      simp only [FunLike.coe_sub, ContinuousLinearMap.coe_id', Pi.sub_apply, id_eq,
        ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
        pseudoInner_sub_right, pseudoInner_smul_right,
        PseudoInnerProductSpace.pseudoInnerSL_apply, inner_coe_pseudosphere, smul_eq_mul]
      rw [mul_comm c⁻¹, inv_mul_cancel_right₀ (NeZero.ne c), sub_self]

@[simp]
lemma coe_tangentProj_apply (x : pseudosphere V c) (y : V) :
    (tangentProj x y : V) = y - (⟪(x : V), y⟫ / c) • (x : V) := by
  simp [tangentProj, PseudoInnerProductSpace.pseudoInnerSL_apply, div_eq_inv_mul]

variable (n : ℕ) [Fact (finrank ℝ V = n + 1)]

/-- The tangent hyperplane `ker ⟪x, ·⟫` has dimension `n`. -/
lemma finrank_ker_pseudoInnerSL (x : pseudosphere V c) :
    finrank ℝ ((PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (x : V)).ker) = n := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have hne : (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (x : V) : V →ₗ[ℝ] ℝ) ≠ 0 := fun h ↦
    NeZero.ne c <| by
      simpa [PseudoInnerProductSpace.pseudoInnerSL_apply,
        inner_coe_pseudosphere] using congr($h (x : V))
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [Fact.out (p := finrank ℝ V = n + 1)] at h
  exact Nat.add_right_cancel h

/-- A continuous linear identification of the tangent hyperplane `ker ⟪x, ·⟫` with the model
space, chosen by dimension count. -/
def tangentEquiv (x : pseudosphere V c) :
    (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (x : V)).ker ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  haveI : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_ker_pseudoInnerSL n x,
    finrank_euclideanSpace_fin])

/-- The model space carried onto the tangent hyperplane `ker ⟪x, ·⟫` of `V` by `tangentEquiv`:
the linear part of the inverse graph chart, and the differential of the inclusion
(`mvfderiv_coe_pseudosphere`). -/
def tangentEmbedding (x : pseudosphere V c) : EuclideanSpace ℝ (Fin n) →L[ℝ] V :=
  ((PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (x : V)).ker).subtypeL ∘L
    ((tangentEquiv n x).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _)

lemma tangentEmbedding_apply (x : pseudosphere V c) (w : EuclideanSpace ℝ (Fin n)) :
    tangentEmbedding n x w = ((tangentEquiv n x).symm w : V) :=
  rfl

lemma inner_tangentEmbedding (x : pseudosphere V c) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪(x : V), tangentEmbedding n x w⟫ = 0 :=
  PseudoInnerProductSpace.mem_ker_pseudoInnerSL.mp ((tangentEquiv n x).symm w).2

lemma injective_tangentEmbedding (x : pseudosphere V c) : Injective (tangentEmbedding n x) :=
  Subtype.val_injective.comp (tangentEquiv n x).symm.injective

lemma range_tangentEmbedding (x : pseudosphere V c) :
    (tangentEmbedding n x).range =
      (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (x : V)).ker := by
  ext v
  refine ⟨?_, fun hv ↦ ⟨tangentEquiv n x ⟨v, hv⟩, by simp [tangentEmbedding_apply]⟩⟩
  rintro ⟨w, rfl⟩
  exact ((tangentEquiv n x).symm w).2

/-- The graph chart at `x`, extended linearly to `V`: `y ↦ eₓ (y - (⟪x, y⟫ / c) • x)`. -/
def graphChartFun (x : pseudosphere V c) : V →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (tangentEquiv n x : _ →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L tangentProj x

lemma tangentEmbedding_graphChartFun (x : pseudosphere V c) (y : V) :
    tangentEmbedding n x (graphChartFun n x y) = y - (⟪(x : V), y⟫ / c) • (x : V) := by
  simp [tangentEmbedding_apply, graphChartFun]

lemma graphChartFun_tangentEmbedding (x : pseudosphere V c) (w : EuclideanSpace ℝ (Fin n)) :
    graphChartFun n x (tangentEmbedding n x w) = w := by
  have h : tangentProj x (tangentEmbedding n x w) = (tangentEquiv n x).symm w := by
    ext
    rw [coe_tangentProj_apply, inner_tangentEmbedding, zero_div, zero_smul, sub_zero,
      tangentEmbedding_apply]
  simp [graphChartFun, h]

@[simp]
lemma graphChartFun_self (x : pseudosphere V c) : graphChartFun n x x = 0 := by
  have h : tangentProj x (x : V) = 0 := by
    ext
    simp [inner_coe_pseudosphere, NeZero.ne c]
  simp [graphChartFun, h]

/-- The inverse of the graph chart at `x`, as a map into `V`:
`w ↦ eₓ⁻¹ w + √(1 - ⟪eₓ⁻¹ w, eₓ⁻¹ w⟫ / c) • x`. It lands on the pseudosphere where the radicand is
nonnegative (`graphChartInvFun_mem`). -/
def graphChartInvFun (x : pseudosphere V c) (w : EuclideanSpace ℝ (Fin n)) : V :=
  tangentEmbedding n x w +
    √(1 - ⟪tangentEmbedding n x w, tangentEmbedding n x w⟫ / c) • (x : V)

lemma inner_self_graphChartInvFun (x : pseudosphere V c) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪graphChartInvFun n x w, graphChartInvFun n x w⟫ =
      ⟪tangentEmbedding n x w, tangentEmbedding n x w⟫ +
        √(1 - ⟪tangentEmbedding n x w, tangentEmbedding n x w⟫ / c) ^ 2 * c :=
  inner_add_smul_self (inner_coe_pseudosphere x) (inner_tangentEmbedding n x w) _

lemma inner_graphChartInvFun (x : pseudosphere V c) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪(x : V), graphChartInvFun n x w⟫ =
      √(1 - ⟪tangentEmbedding n x w, tangentEmbedding n x w⟫ / c) * c := by
  simp [graphChartInvFun, inner_tangentEmbedding, inner_coe_pseudosphere]

lemma graphChartInvFun_mem (x : pseudosphere V c) {w : EuclideanSpace ℝ (Fin n)}
    (hw : 0 ≤ 1 - ⟪tangentEmbedding n x w, tangentEmbedding n x w⟫ / c) :
    graphChartInvFun n x w ∈ pseudosphere V c := by
  rw [mem_pseudosphere, inner_self_graphChartInvFun, Real.sq_sqrt hw]
  field_simp [NeZero.ne c]
  ring

/-- Over a point `y` of the pseudosphere, the radicand of the inverse graph chart is the square of
the height `⟪x, y⟫ / c` of `y` above the tangent hyperplane. -/
lemma graphChartRadicand_graphChartFun (x : pseudosphere V c) {y : V}
    (hy : y ∈ pseudosphere V c) :
    1 - ⟪tangentEmbedding n x (graphChartFun n x y), tangentEmbedding n x (graphChartFun n x y)⟫
      / c = (⟪(x : V), y⟫ / c) ^ 2 := by
  set t := ⟪(x : V), y⟫ / c with ht
  have hxu : ⟪(x : V), y - t • (x : V)⟫ = 0 := by
    rw [pseudoInner_sub_right, pseudoInner_smul_right,
      inner_coe_pseudosphere, ht]
    field_simp [NeZero.ne c]
    ring
  have hq := inner_add_smul_self (inner_coe_pseudosphere x) hxu t
  rw [sub_add_cancel, mem_pseudosphere.mp hy] at hq
  rw [tangentEmbedding_graphChartFun, ← ht,
    show ⟪y - t • (x : V), y - t • (x : V)⟫ = c - t ^ 2 * c by linarith]
  field_simp [NeZero.ne c]
  ring

lemma graphChartInvFun_graphChartFun (x : pseudosphere V c) {y : V}
    (hy : y ∈ pseudosphere V c) (hxy : 0 < ⟪(x : V), y⟫ / c) :
    graphChartInvFun n x (graphChartFun n x y) = y := by
  rw [graphChartInvFun, graphChartRadicand_graphChartFun n x hy, Real.sqrt_sq hxy.le,
    tangentEmbedding_graphChartFun, sub_add_cancel]

/-- The radicand `1 - ⟪eₓ⁻¹ w, eₓ⁻¹ w⟫ / c` of the inverse graph chart is analytic. -/
lemma contDiff_graphChartRadicand {m : ℕ∞ω} (x : pseudosphere V c) :
    ContDiff ℝ m fun w ↦ 1 - ⟪tangentEmbedding n x w, tangentEmbedding n x w⟫ / c :=
  contDiff_const.sub
    ((PseudoInnerProductSpace.contDiff_inner_self.comp (tangentEmbedding n x).contDiff).div_const c)

/-- The inverse graph chart is analytic where its radicand is positive. -/
lemma contDiffOn_graphChartInvFun {m : ℕ∞ω} (x : pseudosphere V c) :
    ContDiffOn ℝ m (graphChartInvFun n x)
      {w | 0 < 1 - ⟪tangentEmbedding n x w, tangentEmbedding n x w⟫ / c} :=
  (tangentEmbedding n x).contDiff.contDiffOn.add
    (((contDiff_graphChartRadicand n x).contDiffOn.sqrt fun _ hw ↦ LT.lt.ne' hw).smul
      contDiffOn_const)

/-- The derivative of the inverse graph chart at the centre is its linear part. -/
lemma hasFDerivAt_graphChartInvFun (x : pseudosphere V c) :
    HasFDerivAt (graphChartInvFun n x) (tangentEmbedding n x) 0 := by
  have hq : HasFDerivAt
      (fun w ↦ ⟪tangentEmbedding n x w, tangentEmbedding n x w⟫) (0 : _ →L[ℝ] ℝ) 0 := by
    have h := (PseudoInnerProductSpace.hasFDerivAt_inner_self (tangentEmbedding n x 0)).comp
      (0 : EuclideanSpace ℝ (Fin n)) (tangentEmbedding n x).hasFDerivAt
    simpa [Function.comp_def] using h
  have hr : HasFDerivAt
      (fun w ↦ √(1 - ⟪tangentEmbedding n x w, tangentEmbedding n x w⟫ / c))
      (0 : _ →L[ℝ] ℝ) 0 := by
    have h := ((hasFDerivAt_const (1 : ℝ) 0).sub (hq.mul_const c⁻¹)).sqrt (by simp)
    simpa [div_eq_mul_inv] using h
  exact ((tangentEmbedding n x).hasFDerivAt.add (hr.smul_const (x : V))).congr_fderiv (by simp)

/-- The inverse of the graph chart at `x`, as a map into the pseudosphere. Off the chart's target
the formula `graphChartInvFun` may leave the pseudosphere, and the junk value `x` is taken. -/
def graphChartInv (x : pseudosphere V c) (w : EuclideanSpace ℝ (Fin n)) : pseudosphere V c :=
  if h : ⟪graphChartInvFun n x w, graphChartInvFun n x w⟫ = c then ⟨_, mem_pseudosphere.mpr h⟩
  else x

lemma coe_graphChartInv_of_mem (x : pseudosphere V c) {w : EuclideanSpace ℝ (Fin n)}
    (h : graphChartInvFun n x w ∈ pseudosphere V c) :
    (graphChartInv n x w : V) = graphChartInvFun n x w := by
  rw [graphChartInv, dite_eq_left (mem_pseudosphere.mp h)]

/-- The graph chart at `x`: the projection `y ↦ eₓ (y - (⟪x, y⟫ / c) • x)` of the half
`0 < ⟪x, y⟫ / c` of the pseudosphere onto the region `⟪eₓ⁻¹ w, eₓ⁻¹ w⟫ / c < 1`. -/
def graphChart (x : pseudosphere V c) :
    OpenPartialHomeomorph (pseudosphere V c) (EuclideanSpace ℝ (Fin n)) where
  toFun y := graphChartFun n x y
  invFun := graphChartInv n x
  source := {y | 0 < ⟪(x : V), y⟫ / c}
  target := {w | 0 < 1 - ⟪tangentEmbedding n x w, tangentEmbedding n x w⟫ / c}
  map_source' y hy := by
    simp only [mem_ofPred_eq] at hy ⊢
    rw [graphChartRadicand_graphChartFun n x y.2]
    positivity
  map_target' w hw := by
    simp only [mem_ofPred_eq] at hw ⊢
    rw [coe_graphChartInv_of_mem n x (graphChartInvFun_mem n x hw.le), inner_graphChartInvFun,
      mul_div_assoc, div_self (NeZero.ne c), mul_one]
    exact Real.sqrt_pos.mpr hw
  left_inv' y hy := Subtype.ext <| by
    have hm := graphChartInvFun_graphChartFun n x y.2 hy
    rw [coe_graphChartInv_of_mem n x (by rw [hm]; exact y.2), hm]
  right_inv' w hw := by
    rw [coe_graphChartInv_of_mem n x (graphChartInvFun_mem n x (le_of_lt hw)), graphChartInvFun,
      map_add, map_smul, graphChartFun_tangentEmbedding, graphChartFun_self, smul_zero, add_zero]
  open_source := isOpen_lt continuous_const <| by
    simp only [← PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ)]
    fun_prop
  open_target := isOpen_lt continuous_const (contDiff_graphChartRadicand n x (m := 0)).continuous
  continuousOn_toFun := ((graphChartFun n x).continuous.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (contDiffOn_graphChartInvFun n x (m := 0)).continuousOn.congr fun w hw ↦
      coe_graphChartInv_of_mem n x (graphChartInvFun_mem n x (le_of_lt hw))

@[simp]
lemma graphChart_apply (x y : pseudosphere V c) : graphChart n x y = graphChartFun n x y :=
  rfl

lemma graphChart_source (x : pseudosphere V c) :
    (graphChart n x).source = {y : pseudosphere V c | 0 < ⟪(x : V), y⟫ / c} :=
  rfl

lemma graphChart_target (x : pseudosphere V c) :
    (graphChart n x).target =
      {w | 0 < 1 - ⟪tangentEmbedding n x w, tangentEmbedding n x w⟫ / c} :=
  rfl

lemma coe_graphChart_symm_apply (x : pseudosphere V c) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ (graphChart n x).target) :
    ((graphChart n x).symm w : V) = graphChartInvFun n x w :=
  coe_graphChartInv_of_mem n x (graphChartInvFun_mem n x (le_of_lt hw))

lemma self_mem_graphChart_source (x : pseudosphere V c) : x ∈ (graphChart n x).source := by
  rw [graphChart_source, mem_ofPred_eq, inner_coe_pseudosphere, div_self (NeZero.ne c)]
  exact one_pos

lemma graphChart_self (x : pseudosphere V c) : graphChart n x x = 0 :=
  graphChartFun_self n x

/-!
## D. The manifold structure
-/

variable {n} in
/-- The pseudosphere `{v | ⟪v, v⟫ = c}`, `c ≠ 0`, in an `n + 1`-dimensional pseudo-inner product
space is a charted space modelled on `EuclideanSpace ℝ (Fin n)`, with the graph chart over the
tangent hyperplane as the chart at each point. -/
instance instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin n)) (pseudosphere V c) where
  atlas := {f | ∃ x, f = graphChart n x}
  chartAt x := graphChart n x
  mem_chart_source x := self_mem_graphChart_source n x
  chart_mem_atlas x := ⟨x, rfl⟩

lemma chartAt_eq (x : pseudosphere V c) :
    chartAt (EuclideanSpace ℝ (Fin n)) x = graphChart n x :=
  rfl

variable {n} in
/-- The pseudosphere `{v | ⟪v, v⟫ = c}`, `c ≠ 0`, in an `n + 1`-dimensional pseudo-inner product
space is an analytic manifold modelled on `EuclideanSpace ℝ (Fin n)`. -/
instance instIsManifold : IsManifold (𝓡 n) ω (pseudosphere V c) :=
  isManifold_of_contDiffOn (𝓡 n) ω _ <| by
    rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
    refine (((graphChartFun n x').contDiff.comp_contDiffOn
      (contDiffOn_graphChartInvFun n x)).mono ?_).congr ?_
    · intro w hw
      simp only [mfld_simps] at hw
      exact hw.1
    · intro w hw
      simp only [mfld_simps] at hw ⊢
      rw [← coe_graphChart_symm_apply n x hw.1]
      rfl

end pseudosphere

section Embedding

open pseudosphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  {c : ℝ} [NeZero c] {n : ℕ} [Fact (finrank ℝ V = n + 1)]

/-- The inclusion of the pseudosphere into `V` is analytic. -/
lemma contMDiff_coe_pseudosphere {m : ℕ∞ω} :
    ContMDiff (𝓡 n) 𝓘(ℝ, V) m ((↑) : pseudosphere V c → V) := by
  rw [contMDiff_iff]
  refine ⟨continuous_subtype_val, fun x _ ↦ ?_⟩
  refine ((contDiffOn_graphChartInvFun n x).mono ?_).congr ?_
  · intro w hw
    simp only [mfld_simps] at hw
    exact hw
  · intro w hw
    simp only [mfld_simps] at hw ⊢
    exact coe_graphChart_symm_apply n x hw

section CodRestrict

variable {m : ℕ∞ω} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I m M]

/-- A `C^m` map into `V` with values in the pseudosphere is `C^m` into the pseudosphere. -/
lemma ContMDiff.codRestrict_pseudosphere {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) m f)
    (hf' : ∀ y, f y ∈ pseudosphere V c) :
    ContMDiff I (𝓡 n) m (Set.codRestrict f (pseudosphere V c) hf') := by
  rw [contMDiff_iff_target]
  refine ⟨continuous_induced_rng.2 hf.continuous, fun x ↦ ?_⟩
  exact ((graphChartFun n x).contDiff.contMDiff.comp hf).contMDiffOn

end CodRestrict

/-- The differential of the inclusion at `x`, read in the graph chart at `x`, is the inclusion
`tangentEmbedding n x` of the model space onto the tangent hyperplane `ker ⟪x, ·⟫`. -/
lemma mvfderiv_coe_pseudosphere (x : pseudosphere V c) :
    mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) x = tangentEmbedding n x := by
  rw [((contMDiff_coe_pseudosphere (m := 1) x).mdifferentiableAt one_ne_zero).mvfderiv]
  simp only [mfld_simps, fderivWithin_univ, chartAt_self_eq, chartAt_eq, graphChart_self]
  refine (Filter.EventuallyEq.fderiv_eq ?_).trans (hasFDerivAt_graphChartInvFun n x).fderiv
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ (graphChart n x).target := by
    simpa using (graphChart n x).map_source (self_mem_graphChart_source n x)
  filter_upwards [(graphChart n x).open_target.mem_nhds h0] with w hw
  exact coe_graphChart_symm_apply n x hw

/-- The differential of the inclusion at `x` has range the tangent hyperplane `ker ⟪x, ·⟫`. -/
lemma range_mvfderiv_subtypeVal_pseudosphere (x : pseudosphere V c) :
    (mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) x).range =
      (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (x : V)).ker := by
  rw [mvfderiv_coe_pseudosphere]
  exact range_tangentEmbedding n x

/-- Tangent vectors to the pseudosphere at `x` are orthogonal to `x`. -/
lemma inner_mvfderiv_coe_pseudosphere (x : pseudosphere V c) (v : TangentSpace (𝓡 n) x) :
    ⟪(x : V), mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) x v⟫ = 0 := by
  rw [mvfderiv_coe_pseudosphere]
  exact inner_tangentEmbedding n x v

/-- The differential of the inclusion is injective. -/
lemma injective_mvfderiv_subtypeVal_pseudosphere (x : pseudosphere V c) :
    Injective (mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) x) := by
  rw [mvfderiv_coe_pseudosphere]
  exact injective_tangentEmbedding n x

/-!
## E. Scaling and spheres
-/

namespace pseudosphere

variable (n) in
/-- Scaling by `a ≠ 0` is an analytic diffeomorphism from the pseudosphere of `c` onto that of
`c' = a ^ 2 * c`. -/
def smulDiffeomorph {c' : ℝ} [NeZero c'] {a : ℝ} (ha : a ≠ 0) (h : c' = a ^ 2 * c) :
    Diffeomorph (𝓡 n) (𝓡 n) (pseudosphere V c) (pseudosphere V c') ω where
  toFun := codRestrict (fun y : pseudosphere V c ↦ a • (y : V)) _ fun y ↦ by
    rw [h]
    exact smul_mem y.2
  invFun := codRestrict (fun z : pseudosphere V c' ↦ a⁻¹ • (z : V)) _ fun z ↦ by
    rw [mem_pseudosphere, real_pseudoInner_smul_left,
      pseudoInner_smul_right, inner_coe_pseudosphere, h]
    field_simp
  left_inv y := Subtype.ext (inv_smul_smul₀ ha (y : V))
  right_inv z := Subtype.ext (smul_inv_smul₀ ha (z : V))
  contMDiff_toFun := ContMDiff.codRestrict_pseudosphere (n := n)
    ((contDiff_const_smul a).contMDiff.comp contMDiff_coe_pseudosphere) _
  contMDiff_invFun := ContMDiff.codRestrict_pseudosphere (n := n)
    ((contDiff_const_smul a⁻¹).contMDiff.comp contMDiff_coe_pseudosphere) _

@[simp]
lemma coe_smulDiffeomorph_apply {c' : ℝ} [NeZero c'] {a : ℝ} (ha : a ≠ 0) (h : c' = a ^ 2 * c)
    (y : pseudosphere V c) : (smulDiffeomorph n ha h y : V) = a • (y : V) :=
  rfl

/-!
## F. Linear isometries
-/

omit [NeZero c] [Fact (finrank ℝ V = n + 1)] in
/-- A map preserving the form maps each pseudosphere to itself. -/
lemma mapsTo_of_isOrthogonal {f : V → V}
    (hf : (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm.IsOrthogonal f) :
    MapsTo f (pseudosphere V c) (pseudosphere V c) := fun v hv ↦ by
  rw [mem_pseudosphere] at hv ⊢
  rw [← PseudoInnerProductSpace.pseudoInnerSL_apply, ← hv,
    ← PseudoInnerProductSpace.pseudoInnerSL_apply]
  exact hf v v

/-- The restriction of a linear isometry to a pseudosphere is analytic. -/
lemma contMDiff_mapsTo_restrict {f : V →L[ℝ] V}
    (hf : (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm.IsOrthogonal f)
    {m : ℕ∞ω} :
    ContMDiff (𝓡 n) (𝓡 n) m
      ((mapsTo_of_isOrthogonal hf).restrict f (pseudosphere V c) (pseudosphere V c)) :=
  ContMDiff.codRestrict_pseudosphere (n := n) (f.contDiff.contMDiff.comp contMDiff_coe_pseudosphere)
    fun y ↦ mapsTo_of_isOrthogonal hf y.2

omit [NeZero c] [Fact (finrank ℝ V = n + 1)] in
/-- A linear map preserving the nondegenerate form is injective. -/
lemma injective_of_isOrthogonal {f : V →ₗ[ℝ] V}
    (hf : (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm.IsOrthogonal f) :
    Injective f :=
  (injective_iff_map_eq_zero f).mpr fun v hv ↦
    PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ by
      rw [← PseudoInnerProductSpace.pseudoInnerSL_apply]
      have h := hf v w
      simp only [ContinuousLinearMap.toBilinForm_apply, hv, map_zero] at h
      exact h.symm

variable (n) in
/-- A linear isometry restricts to an analytic diffeomorphism of each pseudosphere (the
restriction step in the proof of O'Neill, Proposition 4.30). A linear map preserving the
nondegenerate form is injective, hence invertible in finite dimension, and its inverse preserves
the form as well. It is an isometry of the induced metric
(`PseudoRiemannian.isIsometry_diffeomorphOfIsOrthogonal`). -/
def diffeomorphOfIsOrthogonal (f : V →L[ℝ] V)
    (hf : (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm.IsOrthogonal f) :
    Diffeomorph (𝓡 n) (𝓡 n) (pseudosphere V c) (pseudosphere V c) ω :=
  haveI : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  let e := LinearEquiv.ofInjectiveEndo (f : V →ₗ[ℝ] V) (injective_of_isOrthogonal hf)
  let g : V →L[ℝ] V := LinearMap.toContinuousLinearMap (e.symm : V →ₗ[ℝ] V)
  have hg : (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm.IsOrthogonal g :=
    fun v w ↦ by
      have h := hf (e.symm v) (e.symm w)
      have hv : f (e.symm v) = v := e.apply_symm_apply v
      have hw : f (e.symm w) = w := e.apply_symm_apply w
      rw [hv, hw] at h
      exact h.symm
  { toFun := (mapsTo_of_isOrthogonal hf).restrict f _ _
    invFun := (mapsTo_of_isOrthogonal hg).restrict g _ _
    left_inv y := Subtype.ext (e.symm_apply_apply (y : V))
    right_inv y := Subtype.ext (e.apply_symm_apply (y : V))
    contMDiff_toFun := contMDiff_mapsTo_restrict hf
    contMDiff_invFun := contMDiff_mapsTo_restrict hg }

@[simp]
lemma coe_diffeomorphOfIsOrthogonal_apply (f : V →L[ℝ] V)
    (hf : (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm.IsOrthogonal f)
    (y : pseudosphere V c) : (diffeomorphOfIsOrthogonal n f hf y : V) = f y :=
  rfl

/-!
## G. Tangential projections and vector fields
-/

/-- The graph chart at `x` is the tangential projection at `x`: the inclusion carries
`graphChartFun n x w` to the projection `w - (⟪x, w⟫ / c) • x` of `w` along the normal `x`. -/
lemma mvfderiv_coe_graphChartFun (x : pseudosphere V c) (w : V) :
    mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) x (graphChartFun n x w) =
      w - (⟪(x : V), w⟫ / c) • (x : V) := by
  rw [mvfderiv_coe_pseudosphere]
  exact tangentEmbedding_graphChartFun n x w

/-- A vector orthogonal to `x` is the image of its tangential projection at `x`. -/
lemma mvfderiv_coe_graphChartFun_of_inner_eq_zero {x : pseudosphere V c} {w : V}
    (hw : ⟪(x : V), w⟫ = 0) :
    mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) x (graphChartFun n x w) = w := by
  rw [mvfderiv_coe_graphChartFun, hw, zero_div, zero_smul, sub_zero]

/-- On the source of the chart at `x₀`, the tangent frame at `x₀` reads a tangent vector `v` at `y`
as `graphChartFun n x₀ (dι v)`: the graph chart at `x₀` is the restriction of the linear map
`graphChartFun n x₀`. -/
lemma trivializationAt_snd_eq_graphChartFun {x₀ y : pseudosphere V c}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) (v : TangentSpace (𝓡 n) y) :
    (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀ ⟨y, v⟩).2 =
      graphChartFun n x₀ (mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) y v) := by
  have hext : ⇑(extChartAt (𝓡 n) x₀) = graphChartFun n x₀ ∘ ((↑) : pseudosphere V c → V) := by
    funext z
    simp [chartAt_eq]
  have hcoe : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V) ((↑) : pseudosphere V c → V) y :=
    (contMDiff_coe_pseudosphere (m := 1) y).mdifferentiableAt one_ne_zero
  have hd : HasMFDerivAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x₀) y
      ((graphChartFun n x₀).comp (mfderiv (𝓡 n) 𝓘(ℝ, V) ((↑) : pseudosphere V c → V) y)) := by
    rw [hext]
    exact (graphChartFun n x₀).hasMFDerivAt.comp y hcoe.hasMFDerivAt
  rw [← (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀
      ).continuousLinearMapAt_apply_of_mem ℝ (by simpa using hy) v,
    TangentBundle.continuousLinearMapAt_trivializationAt hy, hd.mfderiv]
  rfl

/-!
## H. Killing fields of `so(V)`
-/

variable (n) in
/-- The restriction to the pseudosphere of the linear vector field `A` of `V`: at `x` it is the
tangential projection `graphChartFun n x (A x)` of `A x`. For `A` skew-adjoint (`A ∈ so(V)`),
`A x ⊥ x`, so it is the tangent field carried to `A x` by the inclusion (`mvfderiv_coe_skewField`);
it is analytic for every `A` (`contMDiff_skewField`), and Killing for skew-adjoint `A`
(`PseudoRiemannian.isKilling_skewField`, O'Neill, Example 9.29 and Exercise 9.7). -/
def skewField (A : V →L[ℝ] V) (x : pseudosphere V c) : TangentSpace (𝓡 n) x :=
  graphChartFun n x (A x)

lemma skewField_apply (A : V →L[ℝ] V) (x : pseudosphere V c) :
    skewField n A x = graphChartFun n x (A x) :=
  rfl

/-- The field `skewField n A` is `A`: for skew-adjoint `A`, the inclusion carries it to
`x ↦ A x`. -/
lemma mvfderiv_coe_skewField {A : V →L[ℝ] V}
    (hA : LinearMap.IsSkewAdjoint (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
      V)).toBilinForm A)
    (x : pseudosphere V c) :
    mvfderiv (𝓡 n) ((↑) : pseudosphere V c → V) x (skewField n A x) = A x :=
  mvfderiv_coe_graphChartFun_of_inner_eq_zero
    (PseudoInnerProductSpace.inner_self_apply_eq_zero_of_isSkewAdjoint hA x)

/-- Tangential projections of a `C^m` map are `C^m` vector fields: for `Z` of class `C^m`, the
field `x ↦ graphChartFun n x (Z x)` is `C^m`. In the chart at `x₀` its coordinates are
`graphChartFun n x₀ (Z y - (⟪y, Z y⟫ / c) • y)`. When `Z` is tangent, `⟪x, Z x⟫ = 0`, this field is
the unique one with `dι K = Z` (`mvfderiv_coe_graphChartFun_of_inner_eq_zero`). -/
lemma contMDiff_graphChartFun_section {m : ℕ∞ω} {Z : pseudosphere V c → V}
    (hZ : ContMDiff (𝓡 n) 𝓘(ℝ, V) m Z) :
    ContMDiff (𝓡 n) (𝓡 n).tangent m
      (T% (fun x : pseudosphere V c ↦
        show TangentSpace (𝓡 n) x from graphChartFun n x (Z x))) := by
  intro x₀
  rw [Bundle.contMDiffAt_section_iff]
  have hι : ContMDiff (𝓡 n) 𝓘(ℝ, V) m ((↑) : pseudosphere V c → V) := contMDiff_coe_pseudosphere
  have hin : ContMDiff (𝓡 n) 𝓘(ℝ) m (fun y : pseudosphere V c ↦ ⟪(y : V), Z y⟫) := by
    simp only [← PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ)]
    exact (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V)).contDiff.contMDiff.comp hι
      |>.clm_apply hZ
  have hsmooth : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m
      (fun y : pseudosphere V c ↦ graphChartFun n x₀ (Z y - (⟪(y : V), Z y⟫ / c) • (y : V))) x₀ :=
    ((graphChartFun n x₀).contDiff.contMDiff.comp
      (hZ.sub ((((contDiff_id.div_const c).contMDiff).comp hin).smul hι))).contMDiffAt
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) x₀).open_source.mem_nhds
    (mem_chart_source _ x₀)] with y hy
  rw [trivializationAt_snd_eq_graphChartFun hy, mvfderiv_coe_graphChartFun]

/-- The restricted linear field `skewField n A` is analytic. -/
lemma contMDiff_skewField (A : V →L[ℝ] V) {m : ℕ∞ω} :
    ContMDiff (𝓡 n) (𝓡 n).tangent m (T% (skewField (c := c) n A)) :=
  contMDiff_graphChartFun_section (A.contDiff.contMDiff.comp contMDiff_coe_pseudosphere)

end pseudosphere

end Embedding

section Sphere

open pseudosphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- In an inner product space the pseudosphere of `c ≥ 0` is the sphere of radius `√c`. -/
lemma pseudosphere_eq_sphere {c : ℝ} (hc : 0 ≤ c) : pseudosphere E c = sphere (0 : E) √c := by
  ext v
  rw [mem_pseudosphere, mem_sphere_zero_iff_norm, pseudoInner_eq_inner, real_inner_self_eq_norm_sq]
  constructor
  · rintro rfl
    exact (Real.sqrt_sq (norm_nonneg v)).symm
  · intro h
    rw [h, Real.sq_sqrt hc]

lemma pseudosphere_one_eq_sphere : pseudosphere E 1 = sphere (0 : E) 1 := by
  rw [pseudosphere_eq_sphere zero_le_one, Real.sqrt_one]

/-- In an inner product space the pseudosphere of `c < 0` is empty. -/
lemma pseudosphere_eq_empty {c : ℝ} (hc : c < 0) : pseudosphere E c = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun v hv ↦
    (real_inner_self_nonneg (x := v)).not_gt (by rwa [← pseudoInner_eq_inner,
      mem_pseudosphere.mp hv])

variable [Fact (finrank ℝ E = n + 1)]

namespace pseudosphere

variable (n) in
/-- In an inner product space the unit pseudosphere is the unit sphere, as analytic manifolds. -/
def oneDiffeomorphSphere :
    Diffeomorph (𝓡 n) (𝓡 n) (pseudosphere E 1) (sphere (0 : E) 1) ω where
  toFun := codRestrict (fun y : pseudosphere E 1 ↦ (y : E)) _ fun y ↦ by
    rw [← pseudosphere_one_eq_sphere]
    exact y.2
  invFun := codRestrict (fun z : sphere (0 : E) 1 ↦ (z : E)) _ fun z ↦ by
    rw [pseudosphere_one_eq_sphere]
    exact z.2
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := ContMDiff.codRestrict_sphere (n := n) contMDiff_coe_pseudosphere _
  contMDiff_invFun := ContMDiff.codRestrict_pseudosphere (n := n) contMDiff_coe_sphere _

@[simp]
lemma coe_oneDiffeomorphSphere_apply (y : pseudosphere E 1) :
    (oneDiffeomorphSphere n y : E) = y :=
  rfl

variable (n) in
/-- In an inner product space the pseudosphere of `c > 0` is analytically diffeomorphic to the
unit sphere, by scaling with `(√c)⁻¹`. -/
def diffeomorphSphere {c : ℝ} [NeZero c] (hc : 0 < c) :
    Diffeomorph (𝓡 n) (𝓡 n) (pseudosphere E c) (sphere (0 : E) 1) ω :=
  (smulDiffeomorph n (inv_ne_zero (Real.sqrt_pos.mpr hc).ne') (by
    rw [inv_pow, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne'])).trans (oneDiffeomorphSphere n)

@[simp]
lemma coe_diffeomorphSphere_apply {c : ℝ} [NeZero c] (hc : 0 < c) (y : pseudosphere E c) :
    (diffeomorphSphere n hc y : E) = (√c)⁻¹ • (y : E) :=
  rfl

end pseudosphere

end Sphere

/-!
## I. Connectedness
-/

namespace PseudoInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Splitting along a maximal positive subspace: some subspace `P` of dimension `coindex V`
carries a positive definite form, and every vector is `u + w` with `u ∈ P` and `w` orthogonal to
`P` with `⟪w, w⟫ ≤ 0`. -/
lemma exists_posDef_add_orthogonal_nonpos :
    ∃ P : Submodule ℝ V, finrank ℝ P = coindex V ∧ (∀ u ∈ P, u ≠ 0 → 0 < ⟪u, u⟫) ∧
      ∀ v : V, ∃ u ∈ P, ∃ w, v = u + w ∧ (∀ u' ∈ P, ⟪u', w⟫ = 0) ∧ ⟪w, w⟫ ≤ 0 := by
  obtain ⟨P, hP, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (toQuadraticForm V)
  have hpos' : ∀ u ∈ P, u ≠ 0 → 0 < ⟪u, u⟫ := fun u hu hu0 ↦ by
    simpa using hpos ⟨u, hu⟩ (by simpa using hu0)
  set B := (pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm
  have hnd : (B.restrict P).Nondegenerate := by
    constructor
    · intro x hx
      by_contra hx0
      exact (hpos' x x.2 (by simpa using hx0)).ne' <| by
        simpa [B, pseudoInnerSL_apply (𝕜 := ℝ)] using hx x
    · intro x hx
      by_contra hx0
      exact (hpos' x x.2 (by simpa using hx0)).ne' <| by
        simpa [B, pseudoInnerSL_apply (𝕜 := ℝ)] using hx x
  have hcompl := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    toBilinForm_isSymm.isRefl hnd
  refine ⟨P, hP, hpos', fun v ↦ ?_⟩
  have hv : v ∈ P ⊔ B.orthogonal P := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  have hw' : ∀ u' ∈ P, ⟪u', w⟫ = 0 := fun u' hu' ↦ by
    simpa [B, pseudoInnerSL_apply (𝕜 := ℝ)] using
      (LinearMap.BilinForm.mem_orthogonal_iff.mp hw) u' hu'
  refine ⟨u, hu, w, rfl, hw', ?_⟩
  by_contra hneg
  rw [not_le] at hneg
  have hwP : w ∉ P := fun hwP ↦ (hw' w hwP ▸ hneg).false
  have hlt : P < P ⊔ ℝ ∙ w :=
    lt_of_le_of_ne le_sup_left fun h ↦ hwP (h ▸ Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self w))
  have hposdef : ((toQuadraticForm V).restrict (P ⊔ ℝ ∙ w)).PosDef := by
    rintro ⟨z, hz⟩ hz0
    obtain ⟨u', hu', y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hwu : ⟪w, u'⟫ = 0 := by rw [real_pseudoInner_comm]; exact hw' u' hu'
    simp only [QuadraticMap.restrict_apply, toQuadraticForm_apply, pseudoInner_add_left,
      pseudoInner_add_right, real_pseudoInner_smul_left, pseudoInner_smul_right, hw' u' hu', hwu]
    by_cases hu0 : u' = 0
    · have ha : a ≠ 0 := by
        rintro rfl
        exact hz0 (by simp [hu0])
      simp only [hu0, pseudoInner_zero_left, mul_zero, zero_add]
      nlinarith [mul_pos (mul_self_pos.mpr ha) hneg]
    · nlinarith [hpos' u' hu' hu0, mul_self_nonneg a, sq_nonneg a]
  have := le_sigPos_of_posDef _ hposdef
  have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hP] at hlt'
  exact absurd this (not_le.mpr hlt')

end PseudoInnerProductSpace

namespace pseudosphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  {c : ℝ}

/-- Pseudospheres are symmetric under `v ↦ -v`. -/
lemma neg_mem {v : V} (hv : v ∈ pseudosphere V c) : -v ∈ pseudosphere V c := by
  rw [mem_pseudosphere, pseudoInner_neg_left,
    pseudoInner_neg_right, neg_neg]
  exact hv

/-- Rescaling a vector of positive square onto the pseudosphere of `c > 0`. -/
lemma smul_mem_of_inner_self_pos (hc : 0 < c) {u : V} (hu : 0 < ⟪u, u⟫) :
    √(c / ⟪u, u⟫) • u ∈ pseudosphere V c := by
  rw [mem_pseudosphere, real_pseudoInner_smul_left,
    pseudoInner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (div_nonneg hc.le hu.le), div_mul_cancel₀ _ hu.ne']

/-- In a subspace `P` where the form is positive definite, two points of the pseudosphere of
`c > 0` that are not antipodal are joined in it by the normalized segment. -/
lemma joinedIn_of_posDef {P : Submodule ℝ V} (hP : ∀ u ∈ P, u ≠ 0 → 0 < ⟪u, u⟫) (hc : 0 < c)
    {u u' : V} (hu : u ∈ P) (hu' : u' ∈ P) (huc : ⟪u, u⟫ = c) (huc' : ⟪u', u'⟫ = c)
    (hne : u' ≠ -u) : JoinedIn (pseudosphere V c ∩ P) u u' := by
  set z : ℝ → V := fun t ↦ (1 - t) • u + t • u' with hz
  have hzP (t : ℝ) : z t ∈ P := P.add_mem (P.smul_mem _ hu) (P.smul_mem _ hu')
  have hz0 : ∀ t ∈ unitInterval, z t ≠ 0 := by
    rintro t - hzt
    have h1 : (1 - t) • u = -(t • u') := eq_neg_of_add_eq_zero_left hzt
    have h2 := congrArg (fun v ↦ ⟪v, v⟫) h1
    simp only [real_pseudoInner_smul_left,
      pseudoInner_smul_right, pseudoInner_neg_left,
      pseudoInner_neg_right, huc, huc'] at h2
    have ht : t = 1 / 2 := by
      have h3 : (1 - 2 * t) * c = 0 := by linear_combination h2
      rcases mul_eq_zero.mp h3 with h | h
      · linarith
      · exact absurd h hc.ne'
    refine hne (eq_neg_of_add_eq_zero_right ?_)
    have h4 := congrArg ((2 : ℝ) • ·) hzt
    simp only [hz, ht, smul_add, smul_smul, smul_zero] at h4
    norm_num at h4
    exact h4
  have hzc : Continuous z := by fun_prop
  have hq : Continuous fun t ↦ ⟪z t, z t⟫ :=
    (PseudoInnerProductSpace.contDiff_inner_self (m := 0)).continuous.comp hzc
  have hqpos : ∀ t ∈ unitInterval, 0 < ⟪z t, z t⟫ := fun t ht ↦ hP _ (hzP t) (hz0 t ht)
  refine JoinedIn.ofLine (f := fun t ↦ √(c / ⟪z t, z t⟫) • z t) ?_ ?_ ?_ ?_
  · exact (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.div hq.continuousOn
      fun t ht ↦ (hqpos t ht).ne')).smul hzc.continuousOn
  · simp [hz, huc, div_self hc.ne']
  · simp [hz, huc', div_self hc.ne']
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, P.smul_mem _ (hzP t)⟩
    exact smul_mem_of_inner_self_pos hc (hqpos t ht)

/-- A point `u + w` of the pseudosphere of `c > 0`, with `w` orthogonal to `u` and `⟪w, w⟫ ≤ 0`,
is joined in it to `√(c / ⟪u, u⟫) • u` by shrinking `w`. -/
lemma joinedIn_smul_of_inner_eq_zero (hc : 0 < c) {u w : V} (huw : ⟪u, w⟫ = 0)
    (hww : ⟪w, w⟫ ≤ 0) (hx : u + w ∈ pseudosphere V c) :
    JoinedIn (pseudosphere V c) (u + w) (√(c / ⟪u, u⟫) • u) := by
  have hwu : ⟪w, u⟫ = 0 := by rw [real_pseudoInner_comm]; exact huw
  have hsq (a b : ℝ) : ⟪a • u + b • w, a • u + b • w⟫ = a ^ 2 * ⟪u, u⟫ + b ^ 2 * ⟪w, w⟫ := by
    simp only [pseudoInner_add_left, pseudoInner_add_right,
      real_pseudoInner_smul_left, pseudoInner_smul_right, huw,
      hwu]
    ring
  have hxx : ⟪u, u⟫ + ⟪w, w⟫ = c := by
    simpa using (hsq 1 1).symm.trans (by simpa using mem_pseudosphere.mp hx)
  have huu : 0 < ⟪u, u⟫ := by linarith
  have hrad (t : ℝ) : 0 ≤ (c - (1 - t) ^ 2 * ⟪w, w⟫) / ⟪u, u⟫ :=
    div_nonneg (by nlinarith [sq_nonneg (1 - t)]) huu.le
  refine JoinedIn.ofLine
    (f := fun t ↦ √((c - (1 - t) ^ 2 * ⟪w, w⟫) / ⟪u, u⟫) • u + (1 - t) • w) (by fun_prop)
    ?_ ?_ ?_
  · have h1 : (c - 1 ^ 2 * ⟪w, w⟫) / ⟪u, u⟫ = 1 := by
      rw [div_eq_one_iff_eq huu.ne']
      linarith
    simp only [sub_zero, h1, Real.sqrt_one, one_smul]
  · simp
  · rintro _ ⟨t, -, rfl⟩
    rw [mem_pseudosphere, hsq, Real.sq_sqrt (hrad t), div_mul_cancel₀ _ huu.ne']
    ring

end pseudosphere

section Connected

open pseudosphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {c : ℝ}

/-- The pseudosphere of `c > 0` is path-connected when the coindex is at least `2`. For
de Sitter space, coindex `2` means spatial dimension at least `1`. -/
lemma isPathConnected_pseudosphere (hc : 0 < c) (hV : 2 ≤ PseudoInnerProductSpace.coindex V) :
    IsPathConnected (pseudosphere V c) := by
  obtain ⟨P, hPdim, hP, hsplit⟩ := PseudoInnerProductSpace.exists_posDef_add_orthogonal_nonpos
    (V := V)
  have hnorm {u : V} (hu : u ∈ P) (hu0 : u ≠ 0) :
      √(c / ⟪u, u⟫) • u ∈ pseudosphere V c ∩ P :=
    ⟨smul_mem_of_inner_self_pos hc (hP u hu hu0), P.smul_mem _ hu⟩
  have hSP : ∀ u ∈ pseudosphere V c ∩ P, ∀ u' ∈ pseudosphere V c ∩ P,
      JoinedIn (pseudosphere V c ∩ P) u u' := by
    rintro u ⟨huc, hu⟩ u' ⟨huc', hu'⟩
    by_cases hne : u' = -u
    · have hu0 : u ≠ 0 := by
        rintro rfl
        rw [mem_pseudosphere, pseudoInner_zero_left] at huc
        exact hc.ne huc
      obtain ⟨v, hvP, hvu⟩ : ∃ v ∈ P, v ∉ ℝ ∙ u := by
        by_contra! h
        have := Submodule.finrank_mono h
        rw [finrank_span_singleton hu0] at this
        lia
      have hv0 : v ≠ 0 := fun h ↦ hvu (h ▸ Submodule.zero_mem _)
      set s := √(c / ⟪v, v⟫)
      have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr (div_pos hc (hP v hvP hv0))).ne'
      have hspan {a : ℝ} (h : s • v = a • u) : False := hvu <| Submodule.mem_span_singleton.mpr
        ⟨s⁻¹ * a, by rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hs0, one_smul]⟩
      obtain ⟨hvc, hvP'⟩ := hnorm hvP hv0
      refine (joinedIn_of_posDef hP hc hu hvP' huc hvc fun h ↦ hspan (a := -1) ?_).trans
        (hne ▸ joinedIn_of_posDef hP hc hvP' (P.neg_mem hu) hvc ?_ fun h ↦ hspan (a := 1) ?_)
      · rw [h, neg_one_smul]
      · rw [mem_pseudosphere.mp (pseudosphere.neg_mem huc)]
      · rw [neg_inj] at h
        rw [one_smul, ← h]
    · exact joinedIn_of_posDef hP hc hu hu' huc huc' hne
  obtain ⟨e, heP, he0⟩ := P.exists_mem_ne_zero_of_ne_bot fun h ↦ by
    rw [h, finrank_bot] at hPdim
    lia
  refine ⟨_, (hnorm heP he0).1, fun x hx ↦ ?_⟩
  obtain ⟨u, hu, w, rfl, hw, hww⟩ := hsplit x
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_add, mem_pseudosphere] at hx
    linarith
  exact ((hSP _ (hnorm heP he0) _ (hnorm hu hu0)).mono inter_subset_left).trans
    (joinedIn_smul_of_inner_eq_zero hc (hw u hu) hww hx).symm

/-- The pseudosphere of `c > 0` is connected exactly from coindex `2`. At coindex `1` the
sign of `⟪x, e⟫`, for `e` spanning a maximal positive line, separates it; at coindex `0` it is
empty. -/
lemma isConnected_pseudosphere_iff (hc : 0 < c) :
    IsConnected (pseudosphere V c) ↔ 2 ≤ PseudoInnerProductSpace.coindex V := by
  refine ⟨fun h ↦ ?_, fun h ↦ (isPathConnected_pseudosphere hc h).isConnected⟩
  obtain ⟨P, hPdim, hP, hsplit⟩ := PseudoInnerProductSpace.exists_posDef_add_orthogonal_nonpos
    (V := V)
  have hpart {x u w : V} (hx : x ∈ pseudosphere V c) (hxuw : x = u + w) (hww : ⟪w, w⟫ ≤ 0) :
      u ≠ 0 := by
    rintro rfl
    rw [hxuw, zero_add, mem_pseudosphere] at hx
    linarith
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x₀, hx₀⟩ := h.nonempty
  rcases (Nat.lt_succ_iff.mp hlt).lt_or_eq with h0 | h1
  · have hP0 : P = ⊥ := Submodule.finrank_eq_zero.mp (by lia)
    obtain ⟨u, hu, w, hx, -, hww⟩ := hsplit x₀
    exact hpart hx₀ hx hww (by simpa [hP0] using hu)
  · obtain ⟨e, he0, hspan⟩ := finrank_eq_one_iff'.mp (hPdim.trans h1)
    have he'0 : (e : V) ≠ 0 := fun h ↦ he0 (Subtype.ext h)
    have hee : 0 < ⟪(e : V), e⟫ := hP e e.2 he'0
    have hg (x : V) (hx : x ∈ pseudosphere V c) : ⟪x, e⟫ ≠ 0 := by
      intro hxe
      obtain ⟨u, hu, w, rfl, hw, hww⟩ := hsplit x
      obtain ⟨a, ha⟩ := hspan ⟨u, hu⟩
      have hua : u = a • (e : V) := (congrArg Subtype.val ha).symm
      have hwe : ⟪w, e⟫ = 0 := by
        rw [real_pseudoInner_comm]
        exact hw e e.2
      rw [pseudoInner_add_left, hwe, add_zero, hua,
        real_pseudoInner_smul_left] at hxe
      have ha0 : a = 0 := (mul_eq_zero.mp hxe).resolve_right hee.ne'
      exact hpart hx rfl hww (by rw [hua, ha0, zero_smul])
    have hcont : Continuous fun x : V ↦ ⟪x, e⟫ := by
      simp only [real_pseudoInner_comm (e : V) _,
        ← PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ)]
      fun_prop
    have hp := smul_mem_of_inner_self_pos hc hee
    have hs : 0 < √(c / ⟪(e : V), e⟫) := Real.sqrt_pos.mpr (div_pos hc hee)
    obtain ⟨x, hx, hx0⟩ :=
      h.isPreconnected.intermediate_value (pseudosphere.neg_mem hp) hp hcont.continuousOn
        (show (0 : ℝ) ∈ Icc _ _ by
          simp only [pseudoInner_neg_left,
            real_pseudoInner_smul_left, mem_Icc, Left.neg_nonpos_iff]
          exact ⟨by positivity, by positivity⟩)
    exact hg x hx hx0

/-- The pseudosphere of `c < 0` is connected exactly from index `2`: the case `c > 0` for the
form `-⟪·, ·⟫`, whose coindex is the index. In a Lorentzian space it is disconnected; the
anti-de Sitter pseudosphere, of index `2`, is connected. -/
lemma isConnected_pseudosphere_iff_of_neg (hc : c < 0) :
    IsConnected (pseudosphere V c) ↔ 2 ≤ PseudoInnerProductSpace.index V := by
  have key := @isConnected_pseudosphere_iff V _ _ (PseudoInnerProductSpace.neg ℝ V)
    _ (-c) (neg_pos.mpr hc)
  convert key using 2
  · ext v
    exact neg_inj.symm
  · rw [PseudoInnerProductSpace.coindex_def, PseudoInnerProductSpace.index_def, ← sigPos_neg]
    congr 1

end Connected
