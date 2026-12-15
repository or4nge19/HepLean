/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Coordinates
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Flat
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Scalar
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.TrivialTangent
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Difference
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian.Function
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Non-constant metrics on a vector space

A vector space `V` is a manifold over itself whose charts are all the identity, so a metric on it
is read in coordinates as a field of forms `g : V → (V →L[ℝ] V →L[ℝ] ℝ)`, through the hypothesis
`⟪u, v⟫ = g x u v` on tangent vectors read by `NormedSpace.fromTangentSpace`; then
`metricInChart 𝓘(ℝ, V) x₀ = g` for every `x₀` (`metricInChart_eq_of_inner_eq`). Bundle smoothness
of a field of bilinear forms is ordinary smoothness of that map. Conversely, every smooth,
pointwise symmetric and nondegenerate map is a metric. Neither positivity nor constancy is
assumed: Minkowski space and globally nondegenerate FLRW metrics are instances.

## i. Overview

The connection and curvature statements are the chart theorems of `Coordinates.lean` read in the
identity chart, with the Christoffel symbols `PseudoRiemannian.christoffel g`:
`∇_u Y = DY(u) + Γ(u, Y)` (O'Neill, Proposition 3.13(1)), so every Levi-Civita connection of `V` is
the flat connection plus `Γ`, the connection `(trivialTangent ℝ V).addOneForm (christoffel g)`, and
`R(u, v)w = ∂_u Γ(v, w) - ∂_v Γ(u, w) + Γ(u, Γ(v, w)) - Γ(v, Γ(u, w))` in the convention
`R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]` of `CovariantDerivative.curvature`, the negative of
O'Neill's `R_{XY}` (Lemma 3.35); this is O'Neill's Lemma 3.38 with that sign. Ricci is its trace
in the first slot and scalar curvature the trace of `g⁻¹ Ric`, as in O'Neill (Definitions 3.51 and
3.53). A constant form has `Γ = 0` (`christoffel_vectorSpace`, O'Neill Lemma 3.14), and the
coordinate formula recovers the flatness of `trivialTangent`.

Tangent vectors are converted to and from coordinates with `NormedSpace.fromTangentSpace`, the
chart readout of the identity chart (`continuousLinearMapAt_trivializationAt_model_space`), so
the statements do not rely on the definitional identification `TangentSpace 𝓘(ℝ, V) x = V`.

* `Bundle.ContMDiffPseudoRiemannianMetric.ofContDiff`: the metric on `V` given by a `C^n` map of
  symmetric nondegenerate forms.

## ii. Key results

* `TangentBundle.trivializationAt_symm_model_space`,
  `continuousLinearMapAt_trivializationAt_model_space`,
  `TangentBundle.mdifferentiableAt_section_model_space_iff`, `TangentBundle.extend_model_space`:
  the tangent bundle of `V` is read through the identity chart.
* `PseudoRiemannian.contMDiffAt_bilinearForm_iff_contDiffAt`: a field of bilinear forms on the
  tangent bundle is `C^n` at a point exactly when its coordinate map is;
  `contMDiffAt_tensor_iff_contDiffAt`, `contMDiff_tensor_iff_contDiff`: the same for
  `(1, 2)`-tensors, over any nontrivially normed field.
* `CovariantDerivative.curvatureTensor_trivialTangent_addOneForm_const`: the flat connection plus
  a constant tensor `A` has curvature `A ∧ A`; its torsion is `torsion_addOneForm`.
* `PseudoRiemannian.metricInChart_model_space`, `metricInChart_eq_of_inner_eq`,
  `inner_ofContDiff`: the metric of `V` in its charts.
* `PseudoRiemannian.isContMDiffPseudoRiemannianBundle_iff_contDiff`, `symm_of_inner_eq`,
  `isInvertible_of_inner_eq`: regularity, symmetry and nondegeneracy of the coordinate form.
* `PseudoRiemannian.isPseudoLeviCivitaConnection_addOneForm_christoffel` and
  `CovariantDerivative.IsPseudoLeviCivitaConnection.eq_addOneForm_christoffel`,
  `IsPseudoLeviCivitaConnection.fromTangentSpace_apply`: every Levi-Civita connection of `V` is the
  flat connection plus `Γ` (O'Neill, Theorem 3.11 and Proposition 3.13).
* `CovariantDerivative.IsPseudoLeviCivitaConnection.fromTangentSpace_curvatureTensor`: the curvature
  tensor in coordinates (O'Neill, Lemma 3.38); `ricci_eq_trace` and
  `PseudoRiemannian.scalarCurvature_eq_trace` are its contractions.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.hessian_coord`:
  `Hess φ (u, w) = D²φ(u, w) - Dφ(Γ(u, w))`.
* `PseudoRiemannian.christoffel_vectorSpace`: a constant form has zero symbols.

## iii. Table of contents

- A. Non-constant metrics on a vector space
- B. The metric of `V` in its charts
- C. The Levi-Civita connection
- D. Constant metrics
- E. The flat connection plus a constant tensor

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 3.
-/

/-!
## A. Non-constant metrics on a vector space
-/

open Bundle ContinuousLinearMap NormedSpace PseudoInnerProductSpace CovariantDerivative
open scoped Manifold ContDiff Topology

namespace TangentBundle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

public section

/-- The preferred trivialization of the tangent bundle of `V` is the identity on fibres. -/
lemma trivializationAt_symm_model_space (x₀ x v : V) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).symm x v = v := by
  rw [← Trivialization.symmL_apply (R := ℝ) _ (by trivial), TangentBundle.symmL_model_space]
  rfl

/-- A vector field on `V` is differentiable exactly when its coordinate map is. -/
lemma mdifferentiableAt_section_model_space_iff {Y : ∀ y : V, TangentSpace 𝓘(ℝ, V) y}
    {x : V} :
    MDiffAt (T% Y) x ↔ DifferentiableAt ℝ (fun y ↦ fromTangentSpace (𝕜 := ℝ) y (Y y)) x := by
  rw [mdifferentiableAt_section, ← mdifferentiableAt_iff_differentiableAt]
  simp only [trivializationAt_model_space_apply]
  rfl

/-- Extending a tangent vector of `V` through the preferred trivialization gives a constant
field. -/
lemma extend_model_space (x u : V) :
    FiberBundle.extend V ((fromTangentSpace (𝕜 := ℝ) x).symm u) =
      fun y ↦ (fromTangentSpace (𝕜 := ℝ) y).symm u := by
  funext y
  simp only [FiberBundle.extend, trivializationAt_model_space_apply]
  exact trivializationAt_symm_model_space x y u

/-- The chart readout of the tangent bundle of `V` is the canonical identification. -/
lemma continuousLinearMapAt_trivializationAt_model_space (x₀ x : V)
    (v : TangentSpace 𝓘(ℝ, V) x) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).continuousLinearMapAt ℝ x v =
      fromTangentSpace x v := by
  rw [TangentBundle.continuousLinearMapAt_model_space]
  rfl

/-- The inverse chart readout of the tangent bundle of `V` is the canonical identification. -/
lemma symmL_trivializationAt_model_space (x₀ x v : V) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).symmL ℝ x v = (fromTangentSpace x).symm v := by
  rw [Trivialization.symmL_apply _ (by simp [chartAt_self_eq]), trivializationAt_symm_model_space]
  rfl

end

end TangentBundle

namespace PseudoRiemannian

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

public section

/-- Bilinear forms on the tangent bundle of `V` are read through the identity chart. The
regularity of a field of bilinear forms as a section is the regularity of its coordinate map. -/
lemma contMDiffAt_bilinearForm_iff_contDiffAt {n : ℕ∞ω} {g : V → V →L[ℝ] V →L[ℝ] ℝ}
    {x₀ : V} :
    ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
        (E := fun x : V ↦ TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ) x
          (g x)) x₀ ↔
      ContDiffAt ℝ n g x₀ := by
  have hread (x : V)
      (ϕ : TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ) :
      inCoordinates V (TangentSpace 𝓘(ℝ, V)) (V →L[ℝ] ℝ)
        (fun b ↦ TangentSpace 𝓘(ℝ, V) b →L[ℝ] ℝ) x₀ x x₀ x ϕ = ϕ := by
    ext v w
    rw [inCoordinates_apply_eq₂ (by trivial) (by trivial) (by trivial)]
    simp [TangentBundle.trivializationAt_symm_model_space]
    rfl
  refine (contMDiffAt_hom_bundle _).trans ((and_iff_right contMDiffAt_id).trans ?_)
  refine contMDiffAt_iff_contDiffAt.trans ?_
  exact Iff.of_eq (congrArg (ContDiffAt ℝ n · x₀) (funext fun x ↦ hread x (g x)))

end

section Tensor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

public section

/-- `(1, 2)`-tensors on the tangent bundle of `E` are read through the identity chart: a
field of them is `C^n` at a point exactly when its coordinate map is, over any field. -/
lemma contMDiffAt_tensor_iff_contDiffAt {n : ℕ∞ω} {f : E → E →L[𝕜] E →L[𝕜] E} {x : E} :
    ContMDiffAt 𝓘(𝕜, E) (𝓘(𝕜, E).prod 𝓘(𝕜, E →L[𝕜] E →L[𝕜] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[𝕜] E →L[𝕜] E)
        (E := fun y : E ↦ TangentSpace 𝓘(𝕜, E) y →L[𝕜] TangentSpace 𝓘(𝕜, E) y →L[𝕜]
          TangentSpace 𝓘(𝕜, E) y) y (f y)) x ↔ ContDiffAt 𝕜 n f x := by
  have hread (y : E) (A : TangentSpace 𝓘(𝕜, E) y →L[𝕜] TangentSpace 𝓘(𝕜, E) y →L[𝕜]
      TangentSpace 𝓘(𝕜, E) y) :
      ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(𝕜, E)) (E →L[𝕜] E)
        (fun b ↦ TangentSpace 𝓘(𝕜, E) b →L[𝕜] TangentSpace 𝓘(𝕜, E) b) x y x y A = A := by
    ext v w
    rw [inCoordinates_apply_eq₂ (by trivial) (by trivial) (by trivial),
      ← Trivialization.symmL_apply (R := 𝕜) _ (by trivial),
      ← Trivialization.symmL_apply (R := 𝕜) _ (by trivial), TangentBundle.symmL_model_space,
      ← Trivialization.continuousLinearMapAt_apply, TangentBundle.continuousLinearMapAt_model_space]
    rfl
  refine (contMDiffAt_hom_bundle _).trans ((and_iff_right contMDiffAt_id).trans ?_)
  refine contMDiffAt_iff_contDiffAt.trans ?_
  exact Iff.of_eq (congrArg (ContDiffAt 𝕜 n · x) (funext fun y ↦ hread y (f y)))

/-- `(1, 2)`-tensors on the tangent bundle of `E`: a field of them is `C^n` exactly when its
coordinate map is. -/
lemma contMDiff_tensor_iff_contDiff {n : ℕ∞ω} {f : E → E →L[𝕜] E →L[𝕜] E} :
    ContMDiff 𝓘(𝕜, E) (𝓘(𝕜, E).prod 𝓘(𝕜, E →L[𝕜] E →L[𝕜] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[𝕜] E →L[𝕜] E)
        (E := fun y : E ↦ TangentSpace 𝓘(𝕜, E) y →L[𝕜] TangentSpace 𝓘(𝕜, E) y →L[𝕜]
          TangentSpace 𝓘(𝕜, E) y) y (f y)) ↔ ContDiff 𝕜 n f :=
  (forall_congr' fun _ ↦ contMDiffAt_tensor_iff_contDiffAt).trans contDiff_iff_contDiffAt.symm

end

end Tensor

end PseudoRiemannian

namespace Bundle.ContMDiffPseudoRiemannianMetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

@[expose] public section

/-- The metric on `V` given by a field of forms: a `C^n` map `g : V → (V →L[ℝ] V →L[ℝ] ℝ)`
of symmetric nondegenerate forms, `g x` acting on the tangent space at `x`. -/
noncomputable def ofContDiff {n : ℕ∞ω} (g : V → V →L[ℝ] V →L[ℝ] ℝ)
    (symm : ∀ x v w, g x v w = g x w v) (nondegenerate : ∀ x v, (∀ w, g x v w = 0) → v = 0)
    (hg : ContDiff ℝ n g) :
    ContMDiffPseudoRiemannianMetric 𝓘(ℝ, V) n V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) where
  pseudoInner x := g x
  symm := symm
  nondegenerate := nondegenerate
  contMDiff _ := PseudoRiemannian.contMDiffAt_bilinearForm_iff_contDiffAt.mpr hg.contDiffAt

end

end Bundle.ContMDiffPseudoRiemannianMetric

/-!
## B. The metric of `V` in its charts
-/

namespace PseudoRiemannian

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

public section

omit [NormedSpace ℝ V] in
lemma extChartAt_model_space_symm_apply [NormedSpace ℝ V] (x₀ z : V) :
    (extChartAt 𝓘(ℝ, V) x₀).symm z = z := by
  simp [chartAt_self_eq]

variable [∀ x : V, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x)]

/-- In every chart of `V`, the metric components are the pairing of the canonical
identification. -/
@[simp]
lemma metricInChart_model_space (x₀ x u v : V) :
    metricInChart 𝓘(ℝ, V) x₀ x u v =
      pseudoInner ℝ ((fromTangentSpace (𝕜 := ℝ) x).symm u) ((fromTangentSpace (𝕜 :=
        ℝ) x).symm v) := by
  rw [metricInChart_apply_of_mem_target (by simp [chartAt_self_eq]),
    extChartAt_model_space_symm_apply,
    TangentBundle.symmL_trivializationAt_model_space,
    TangentBundle.symmL_trivializationAt_model_space]

/-- A field of forms reading the metric is its expression in every chart of `V`. -/
lemma metricInChart_eq_of_inner_eq {g : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hg : ∀ (x : V) (u v : TangentSpace 𝓘(ℝ, V) x),
      pseudoInner ℝ u v = g x (fromTangentSpace x u) (fromTangentSpace x v)) (x₀ : V) :
    metricInChart 𝓘(ℝ, V) x₀ = g := by
  funext x
  ext u v
  rw [metricInChart_model_space, hg, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

omit [∀ x : V, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x)] in
/-- The metric built from `g` is read by `g`. -/
lemma inner_ofContDiff {n : ℕ∞ω} (g : V → V →L[ℝ] V →L[ℝ] ℝ)
    (symm : ∀ x v w, g x v w = g x w v) (nondegenerate : ∀ x v, (∀ w, g x v w = 0) → v = 0)
    (hg : ContDiff ℝ n g) :
    letI := (ContMDiffPseudoRiemannianMetric.ofContDiff g symm nondegenerate
      hg).toPseudoInnerProductSpace
    ∀ (x : V) (u v : TangentSpace 𝓘(ℝ, V) x),
      pseudoInner ℝ u v = g x (fromTangentSpace x u) (fromTangentSpace x v) :=
  fun _ _ _ ↦ rfl

section Field

variable {g : V → V →L[ℝ] V →L[ℝ] ℝ}
  (hg : ∀ (x : V) (u v : TangentSpace 𝓘(ℝ, V) x),
    pseudoInner ℝ u v = g x (fromTangentSpace x u) (fromTangentSpace x v))

include hg

/-- A field of forms reading a metric is symmetric. -/
lemma symm_of_inner_eq (x u v : V) : g x u v = g x v u := by
  rw [← metricInChart_eq_of_inner_eq hg x]
  exact metricInChart_comm (by simp [chartAt_self_eq]) u v

/-- A field of forms reading a metric is nondegenerate: `g x` is an isomorphism onto the dual. -/
lemma isInvertible_of_inner_eq [FiniteDimensional ℝ V] (x : V) : (g x).IsInvertible := by
  rw [← metricInChart_eq_of_inner_eq hg x]
  exact isInvertible_metricInChart (by simp [chartAt_self_eq])

/-- Metric regularity is coordinate regularity. -/
lemma isContMDiffPseudoRiemannianBundle_iff_contDiff {n : ℕ∞ω} :
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) n V (TangentSpace 𝓘(ℝ, V) : V → Type _) ↔
      ContDiff ℝ n g := by
  refine ⟨fun h ↦ contDiff_iff_contDiffAt.mpr fun x ↦ ?_, fun h ↦ ?_⟩
  · have hc := contMDiffAt_bilinearForm_iff_contDiffAt.mp
      ((contMDiff_pseudoInnerSL 𝓘(ℝ, V) n V (TangentSpace 𝓘(ℝ, V))) x)
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    ext u v
    exact (hg y u v).symm.trans
      (pseudoInnerSL_apply (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, V) y) u v).symm
  · exact ⟨fun x ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, V) x),
      fun x ↦ contMDiffAt_bilinearForm_iff_contDiffAt.mpr (h.contDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          ext u v
          exact (pseudoInnerSL_apply (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, V) y) u v).trans (hg y u v))),
      fun x v w ↦ (pseudoInnerSL_apply (𝕜 := ℝ) v w).symm⟩

variable [FiniteDimensional ℝ V]

/-- Raising an index in coordinates is the inverse of the coordinate form. -/
lemma fromTangentSpace_sharpL (x : V) (η : TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ) :
    fromTangentSpace x (sharpL (TangentSpace 𝓘(ℝ, V) x) η) = (g x).inverse
      (η ∘L ((fromTangentSpace (𝕜 := ℝ) x).symm : V →L[ℝ] TangentSpace 𝓘(ℝ, V) x)) := by
  symm
  rw [(isInvertible_of_inner_eq hg x).inverse_apply_eq]
  ext w
  rw [comp_apply, ContinuousLinearEquiv.coe_coe]
  conv_rhs => rw [← (fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply w]
  rw [← hg, pseudoInner_sharpL_left]

/-- Scalar curvature in coordinates is the trace of `g⁻¹ Ric`, with the Ricci form read on
`V`. Neither torsion-freeness nor metric compatibility is used. -/
lemma scalarCurvature_eq_trace
    {cov : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : V → Type _)}
    [ContMDiffCovariantDerivative cov 1] (x : V) :
    cov.scalarCurvature x =
      LinearMap.trace ℝ V ((g x).inverse ∘L cov.ricci x).toLinearMap := by
  rw [scalarCurvature, ← LinearMap.trace_conj' _ (fromTangentSpace (𝕜 := ℝ) x).toLinearEquiv]
  congr 1
  ext w
  change fromTangentSpace x (sharpL (TangentSpace 𝓘(ℝ, V) x)
    (cov.ricci x ((fromTangentSpace (𝕜 := ℝ) x).symm w))) = _
  rw [fromTangentSpace_sharpL hg]
  rfl

/-!
## C. The Levi-Civita connection
-/

omit [FiniteDimensional ℝ V] in
/-- The coordinate connection `∇_u Y = DY(u) + Γ(u, Y)`, read in the chart. -/
lemma fromTangentSpace_addOneForm_christoffel (Y : ∀ y : V, TangentSpace 𝓘(ℝ, V) y) (x : V)
    (u : TangentSpace 𝓘(ℝ, V) x) :
    fromTangentSpace x ((trivialTangent ℝ V).addOneForm (christoffel g) Y x u) =
      fderiv ℝ (fun y ↦ fromTangentSpace y (Y y)) x (fromTangentSpace x u) +
        christoffel g x (fromTangentSpace x u) (fromTangentSpace x (Y x)) := by
  have h : fromTangentSpace x (trivialTangent ℝ V Y x u) =
      fderiv ℝ (fun y ↦ fromTangentSpace y (Y y)) x (fromTangentSpace x u) := by
    rw [trivialTangent_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [christoffel_comm (Filter.Eventually.of_forall fun y ↦ symm_of_inner_eq hg y)
    (fromTangentSpace x u), ← h]
  rfl

/-- The coordinate connection is torsion-free, by symmetry of the Christoffel symbols. -/
lemma torsion_addOneForm_christoffel :
    ((trivialTangent ℝ V).addOneForm (christoffel g)).torsion = 0 := by
  rw [torsion_eq_zero_iff]
  intro X Y x hX hY
  have h := congrArg (fromTangentSpace x)
    ((torsion_eq_zero_iff (trivialTangent ℝ V)).mp torsion_trivialTangent_eq_zero hX hY)
  rw [map_sub, trivialTangent_apply, trivialTangent_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply] at h
  apply (fromTangentSpace x).injective
  rw [map_sub, fromTangentSpace_addOneForm_christoffel hg,
    fromTangentSpace_addOneForm_christoffel hg, ← h,
    christoffel_comm (Filter.Eventually.of_forall fun y ↦ symm_of_inner_eq hg y)
      (fromTangentSpace x (X x))]
  abel

variable [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) 1 V (TangentSpace 𝓘(ℝ, V) : V → Type _)]

/-- The coordinate connection preserves the metric: the two Christoffel terms add up to the
derivative of the metric, by the Koszul formula and symmetry of `∂g`. -/
lemma isPseudoMetricCompatible_addOneForm_christoffel :
    ((trivialTangent ℝ V).addOneForm (christoffel g)).IsPseudoMetricCompatible := by
  rw [isPseudoMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  have hs : ∀ᶠ y in 𝓝 x, ∀ u v, g y u v = g y v u :=
    Filter.Eventually.of_forall fun y ↦ symm_of_inner_eq hg y
  have hgd : DifferentiableAt ℝ g x :=
    ((isContMDiffPseudoRiemannianBundle_iff_contDiff hg (n := 1)).mp inferInstance).differentiable
      one_ne_zero x
  have hinv := isInvertible_of_inner_eq hg x
  have h := (hgd.hasFDerivAt.clm_apply
    (TangentBundle.mdifferentiableAt_section_model_space_iff.mp hσ).hasFDerivAt).clm_apply
      (TangentBundle.mdifferentiableAt_section_model_space_iff.mp hτ).hasFDerivAt
  simp only [hg]
  rw [mvfderiv_eq_fderiv]
  change fderiv ℝ (fun y ↦ g y (fromTangentSpace y (σ y)) (fromTangentSpace y (τ y))) x
    (fromTangentSpace x (X x)) = _
  rw [h.fderiv, fromTangentSpace_addOneForm_christoffel hg,
    fromTangentSpace_addOneForm_christoffel hg]
  simp only [add_apply, comp_apply, flip_apply, map_add]
  set X' := fromTangentSpace x (X x)
  set σ' := fromTangentSpace x (σ x)
  set τ' := fromTangentSpace x (τ x)
  rw [symm_of_inner_eq hg x σ' (christoffel g x X' τ'), apply_christoffel hinv,
    apply_christoffel hinv]
  linarith [fderiv_comm_of_eventually_symm hs X' σ' τ', fderiv_comm_of_eventually_symm hs σ' X' τ',
    fderiv_comm_of_eventually_symm hs τ' X' σ',
    symm_of_inner_eq hg x σ' (fderiv ℝ (fun y ↦ fromTangentSpace y (τ y)) x X')]

/-- The coordinate connection `∇_u Y = DY(u) + Γ(u, Y)` is Levi-Civita. -/
lemma isPseudoLeviCivitaConnection_addOneForm_christoffel :
    ((trivialTangent ℝ V).addOneForm (christoffel g)).IsPseudoLeviCivitaConnection :=
  ⟨isPseudoMetricCompatible_addOneForm_christoffel hg, torsion_addOneForm_christoffel hg⟩

end Field

end

end PseudoRiemannian

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

open PseudoRiemannian

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [∀ x : V, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x)]
  [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) 1 V (TangentSpace 𝓘(ℝ, V) : V → Type _)]
  {g : V → V →L[ℝ] V →L[ℝ] ℝ}
  (hg : ∀ (x : V) (u v : TangentSpace 𝓘(ℝ, V) x),
    pseudoInner ℝ u v = g x (fromTangentSpace x u) (fromTangentSpace x v))
  {cov : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : V → Type _)}

include hg

public section

/-- The Levi-Civita connection in coordinates: `∇_u Y = DY(u) + Γ(u, Y)`, the chart formula
`IsPseudoLeviCivitaConnection.continuousLinearMapAt_apply` in the identity chart. -/
lemma fromTangentSpace_apply (hcov : cov.IsPseudoLeviCivitaConnection)
    {Y : ∀ y : V, TangentSpace 𝓘(ℝ, V) y} {x : V} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace 𝓘(ℝ, V) x) :
    fromTangentSpace x (cov Y x u) =
      fderiv ℝ (fun y ↦ fromTangentSpace y (Y y)) x (fromTangentSpace x u) +
        christoffel g x (fromTangentSpace x u) (fromTangentSpace x (Y x)) := by
  have h := hcov.continuousLinearMapAt_apply (x₀ := x) (mem_chart_source V x) hY u
  simp only [TangentBundle.continuousLinearMapAt_trivializationAt_model_space,
    metricInChart_eq_of_inner_eq hg] at h
  exact h

/-- Every Levi-Civita connection of `V` is the flat connection plus the Christoffel symbols,
on fields differentiable at the point. -/
lemma eq_addOneForm_christoffel (hcov : cov.IsPseudoLeviCivitaConnection)
    {Y : ∀ y : V, TangentSpace 𝓘(ℝ, V) y} {x : V} (hY : MDiffAt (T% Y) x) :
    cov Y x = (trivialTangent ℝ V).addOneForm (christoffel g) Y x := by
  ext u
  exact hcov.uniqueness 𝓘(ℝ, V) (isPseudoLeviCivitaConnection_addOneForm_christoffel hg) hY u

/-- The Hessian of a function on `V` in coordinates,
`Hess φ (u, w) = D²φ(u, w) - Dφ(Γ(u, w))`. -/
lemma hessian_coord (hcov : cov.IsPseudoLeviCivitaConnection) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : V → F} {x : V} (hφ : ContDiffAt ℝ 2 φ x) (u w : V) :
    cov.hessian (trivial 𝓘(ℝ, V) V F) φ x ((fromTangentSpace x).symm u)
        ((fromTangentSpace x).symm w) =
      fderiv ℝ (fderiv ℝ φ) x u w - fderiv ℝ φ x (christoffel g x u w) := by
  have hc : MDiffAt (T% (fun y : V ↦ (fromTangentSpace (𝕜 := ℝ) y).symm w)) x :=
    TangentBundle.mdifferentiableAt_section_model_space_iff.mpr (by simp)
  have h := cov.hessian_trivial_apply (contMDiffAt_iff_contDiffAt.mpr hφ) hc
    ((fromTangentSpace x).symm u)
  have h1 : (fun y : V ↦ mvfderiv 𝓘(ℝ, V) φ y ((fromTangentSpace (𝕜 := ℝ) y).symm w)) =
      fun z ↦ fderiv ℝ φ z w := by
    funext y
    rw [mvfderiv_eq_fderiv]
    rfl
  have hdφ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by rw [one_add_one_eq_two])).differentiableAt one_ne_zero
  have hY := hcov.fromTangentSpace_apply hg hc ((fromTangentSpace x).symm u)
  simp only [ContinuousLinearEquiv.apply_symm_apply, fderiv_const_apply, zero_apply,
    zero_add] at hY
  have h2 : fderiv ℝ (fun z ↦ fderiv ℝ φ z w) x u = fderiv ℝ (fderiv ℝ φ) x u w := by
    rw [fderiv_clm_apply hdφ (differentiableAt_const w)]
    simp
  rw [h, h1, mvfderiv_eq_fderiv, mvfderiv_eq_fderiv]
  change fderiv ℝ (fun z ↦ fderiv ℝ φ z w) x u -
    fderiv ℝ φ x (fromTangentSpace x (cov _ x ((fromTangentSpace x).symm u))) = _
  rw [h2, hY]

end

section Riemann

variable [ContMDiffCovariantDerivative cov 1]

public section

/-- The curvature tensor in coordinates,
`R(u, v)w = ∂_u Γ(v, w) - ∂_v Γ(u, w) + Γ(u, Γ(v, w)) - Γ(v, Γ(u, w))`, with the library's sign
convention `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]`: the chart formula
`IsPseudoLeviCivitaConnection.continuousLinearMapAt_curvatureTensor` in the identity chart. -/
lemma fromTangentSpace_curvatureTensor (hcov : cov.IsPseudoLeviCivitaConnection) (x u v w : V) :
    fromTangentSpace x (cov.curvatureTensor x ((fromTangentSpace x).symm u)
      ((fromTangentSpace x).symm v) ((fromTangentSpace x).symm w)) =
      fderiv ℝ (christoffel g) x u v w - fderiv ℝ (christoffel g) x v u w +
        christoffel g x u (christoffel g x v w) - christoffel g x v (christoffel g x u w) := by
  have h := hcov.continuousLinearMapAt_curvatureTensor (x₀ := x) (mem_chart_source V x) u v w
  simp only [TangentBundle.continuousLinearMapAt_trivializationAt_model_space,
    TangentBundle.symmL_trivializationAt_model_space, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq, metricInChart_eq_of_inner_eq hg] at h
  exact h

/-- Ricci curvature in coordinates, the trace of `w ↦ R(w, u)v`:
`Ric(u, v) = ∂_k Γ^k_{uv} - ∂_u Γ^k_{kv} + Γ^k_{kl} Γ^l_{uv} - Γ^k_{ul} Γ^l_{kv}`. -/
lemma ricci_eq_trace (hcov : cov.IsPseudoLeviCivitaConnection) (x u v : V) :
    cov.ricci x ((fromTangentSpace x).symm u) ((fromTangentSpace x).symm v) =
      LinearMap.trace ℝ V (((fderiv ℝ (christoffel g) x).flip u).flip v).toLinearMap -
        LinearMap.trace ℝ V ((fderiv ℝ (christoffel g) x u).flip v).toLinearMap +
        LinearMap.trace ℝ V ((christoffel g x).flip (christoffel g x u v)).toLinearMap -
        LinearMap.trace ℝ V ((christoffel g x u).comp ((christoffel g x).flip v)).toLinearMap := by
  rw [ricci_apply, ← LinearMap.trace_conj' _ (fromTangentSpace (𝕜 := ℝ) x).toLinearEquiv,
    ← map_sub, ← map_add, ← map_sub]
  congr 1
  ext w
  change fromTangentSpace x (cov.curvatureTensor x ((fromTangentSpace x).symm w)
    ((fromTangentSpace x).symm u) ((fromTangentSpace x).symm v)) = _
  rw [hcov.fromTangentSpace_curvatureTensor hg]
  simp

/-- Vanishing Christoffel symbols give zero curvature. -/
lemma curvatureTensor_eq_zero_of_christoffel_eq_zero (hcov : cov.IsPseudoLeviCivitaConnection)
    (hΓ : christoffel g = 0) (x : V) : cov.curvatureTensor x = 0 := by
  ext u v w
  apply (fromTangentSpace x).injective
  have h := hcov.fromTangentSpace_curvatureTensor hg x (fromTangentSpace x u)
    (fromTangentSpace x v) (fromTangentSpace x w)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [h, hΓ]
  simp

end

end Riemann

end CovariantDerivative.IsPseudoLeviCivitaConnection

/-!
## D. Constant metrics
-/

section Flat

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]

attribute [local instance] PseudoRiemannian.tangentPseudoInnerProductSpace

namespace PseudoRiemannian

public section

/-- A constant form has vanishing Christoffel symbols in every chart of `V` (O'Neill,
Lemma 3.14). -/
lemma christoffel_vectorSpace (x₀ : V) : christoffel (metricInChart 𝓘(ℝ, V) x₀) = 0 := by
  rw [metricInChart_eq_of_inner_eq (g := fun _ ↦ pseudoInnerSL (𝕜 := ℝ) (E := V))
    (fun _ _ _ ↦ (pseudoInnerSL_apply _ _).symm)]
  exact christoffel_const _

end

end PseudoRiemannian

end Flat

/-!
## E. The flat connection plus a constant tensor
-/

namespace CovariantDerivative

section ConstantTensor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

public section

/-- `d + A` is a `C^n` connection for a constant `(1, 2)`-tensor `A`, for every `n`, analytic
included. -/
instance contMDiffCovariantDerivative_trivialTangent_addOneForm_const (A : E →L[𝕜] E →L[𝕜] E)
    {n : ℕ∞ω} : ContMDiffCovariantDerivative ((trivialTangent 𝕜 E).addOneForm fun _ ↦ A) n :=
  _root_.ContMDiffCovariantDerivative.addOneForm (trivialTangent 𝕜 E)
    (PseudoRiemannian.contMDiff_tensor_iff_contDiff.2 contDiff_const)

end

end ConstantTensor

section ConstantField

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

public section

/-- The constant vector field of `V` with coordinates `z`. -/
@[expose] noncomputable def constField (z : V) : Π y : V, TangentSpace 𝓘(ℝ, V) y :=
  fun y ↦ (fromTangentSpace (𝕜 := ℝ) y).symm z

/-- The preferred extension of a tangent vector of `V` is the constant field. -/
lemma extend_constField (x z : V) :
    FiberBundle.extend V ((fromTangentSpace (𝕜 := ℝ) x).symm z) = constField z :=
  TangentBundle.extend_model_space x z

/-- The flat connection kills constant fields. -/
lemma trivialTangent_constField (z y : V) : trivialTangent ℝ V (constField z) y = 0 := by
  ext u
  rw [trivialTangent_apply]
  simp [constField]

/-- `d + A` for a constant tensor `A`: `(d + A)_u σ = dσ(u) + A(σ, u)`. -/
lemma trivialTangent_addOneForm_const_apply (A : V →L[ℝ] V →L[ℝ] V)
    (σ : Π y : V, TangentSpace 𝓘(ℝ, V) y) (y : V) (u : TangentSpace 𝓘(ℝ, V) y) :
    (trivialTangent ℝ V).addOneForm (fun _ ↦ A) σ y u =
      trivialTangent ℝ V σ y u + @id (TangentSpace 𝓘(ℝ, V) y) (A (σ y) u) :=
  rfl

/-- `d + A` sends a constant field to the field `A(z, ·)`. -/
lemma trivialTangent_addOneForm_const_constField (A : V →L[ℝ] V →L[ℝ] V) (z y : V)
    (u : TangentSpace 𝓘(ℝ, V) y) :
    (trivialTangent ℝ V).addOneForm (fun _ ↦ A) (constField z) y u = constField (A z u) y := by
  rw [trivialTangent_addOneForm_const_apply, trivialTangent_constField, zero_apply, zero_add]
  rfl

/-- `d + A` sends two constant fields to the constant field `A(z, z')`. -/
lemma trivialTangent_addOneForm_const_constField_comp (A : V →L[ℝ] V →L[ℝ] V) (z z' : V) :
    (fun y ↦ (trivialTangent ℝ V).addOneForm (fun _ ↦ A) (constField z) y (constField z' y)) =
      constField (A z z') :=
  funext fun y ↦ trivialTangent_addOneForm_const_constField A z y _

variable [FiniteDimensional ℝ V]

/-- Constant fields commute: the flat connection is torsion-free and kills them. -/
lemma mlieBracket_constField (z z' x : V) :
    VectorField.mlieBracket 𝓘(ℝ, V) (constField z) (constField z') x = 0 := by
  have h := (trivialTangent ℝ V).torsion_apply_eq_extend (x := x)
    ((fromTangentSpace (𝕜 := ℝ) x).symm z) ((fromTangentSpace (𝕜 := ℝ) x).symm z')
  rw [torsion_trivialTangent_eq_zero, extend_constField, extend_constField,
    trivialTangent_constField, trivialTangent_constField, Pi.zero_apply, zero_apply, zero_apply,
    zero_apply, zero_apply, sub_self, zero_sub] at h
  exact neg_eq_zero.1 h.symm

/-- The curvature of `d + A` for a constant tensor `A` is `A ∧ A`:
`R(u, v) w = A(A(w, v), u) - A(A(w, u), v)`, computed on constant fields. On a manifold,
`curvatureTensor_addOneForm` gives the curvature of `∇ + A` for every tensor field `A`. -/
lemma curvatureTensor_trivialTangent_addOneForm_const (A : V →L[ℝ] V →L[ℝ] V) (x : V)
    (u v w : TangentSpace 𝓘(ℝ, V) x) :
    ((trivialTangent ℝ V).addOneForm fun _ ↦ A).curvatureTensor x u v w =
      ((A (A w v) u - A (A w u) v : V) : TangentSpace 𝓘(ℝ, V) x) := by
  obtain ⟨u, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) x).symm.surjective u
  obtain ⟨v, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) x).symm.surjective v
  obtain ⟨w, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) x).symm.surjective w
  rw [curvatureTensor_apply_eq_extend, extend_constField, extend_constField, extend_constField,
    curvature_apply, mlieBracket_constField, map_zero, sub_zero,
    trivialTangent_addOneForm_const_constField_comp,
    trivialTangent_addOneForm_const_constField_comp,
    trivialTangent_addOneForm_const_constField, trivialTangent_addOneForm_const_constField]
  rfl

end

end ConstantField

end CovariantDerivative
