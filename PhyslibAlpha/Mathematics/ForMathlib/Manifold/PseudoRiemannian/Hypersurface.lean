/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Submanifold
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Regularity
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricDivergence

/-!
# Semi-Riemannian hypersurfaces

A hypersurface `ι : M → N` with a unit normal `ν` of sign `ε = ⟪ν, ν⟫ = ±1` (O'Neill,
Definitions 4.16 and 4.18) is two-sided: `ν` is a smooth section of `ι^* TN` orthogonal to
`dι (TM)`.

## i. Overview

The shape operator `S u = -D̄_u ν` is tangent (O'Neill, Lemma 4.19), and the second
fundamental form `B(u, v) = ⟪S u, v⟫ = -⟪D̄_u ν, dι v⟫ = ⟪II(u, v), ν⟫` is symmetric; the shape
tensor is `II = ε B ν`. The Gauss formula becomes `D̄_u (dι Y) = dι (∇_u Y) + ε B(u, Y) ν`, the
**Gauss equation** (O'Neill, Theorem 4.5 and Corollary 4.20)
`⟪R(u, v) w, t⟫ = ⟪R̄(dι u, dι v) dι w, dι t⟫ + ε (B(u, t) B(v, w) - B(u, w) B(v, t))`, and the
**Codazzi equation** (O'Neill, Proposition 4.33)
`⟪R̄(dι u, dι v) dι w, ν⟫ = (∇_u B)(v, w) - (∇_v B)(u, w)`. In general relativity `B` is the
extrinsic curvature, in the sign convention of Misner, Thorne and Wheeler.

* `PseudoRiemannian.IsUnitNormal ι ν ε`: `ν` is a smooth unit normal of sign `ε = ±1` along the
  codimension-one map `ι`.
* `PseudoRiemannian.IsUnitNormal.metric`: the induced metric.
* `CovariantDerivative.secondFundamentalForm covN ι ν`: `B(u, v) = -⟪D̄_u ν, dι v⟫`.
* `CovariantDerivative.shapeOperator covN ι ν`: `S u = -tan D̄_u ν`.

**Conventions**

The curvature tensor is `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]`, the negative of O'Neill's
`R_{XY}` (O'Neill, Lemma 3.35 and Remark 3.55); both equations are stated in it. The second
fundamental form is O'Neill's `⟨S u, v⟩` with `S = -D̄ ν`, so `B(u, v) = -⟪D̄_u ν, dι v⟫`.

**Implementation notes**

The definitions of `B` and `S` need no hypothesis; theorems take `hν : IsUnitNormal ι ν ε` and,
when the metric of `M` enters, `h : IsIsometricImmersion I J ∞ ι`. `IsUnitNormal.metric` provides
the induced metric, nondegenerate because `ν` is not null.

## ii. Key results

* `PseudoRiemannian.IsUnitNormal.pullbackForm_nondegenerate`, `isIsometricImmersion_metric`: the
  induced metric.
* `CovariantDerivative.secondFundamentalForm_apply`, `inner_shapeOperator`: `⟪S u, v⟫ = B(u, v)`.
* `PseudoRiemannian.IsUnitNormal.inner_pullback_self`, `inner_pullback_mfderivAlong`,
  `mfderivAlong_shapeOperator`: the Weingarten identities (O'Neill, Lemma 4.19).
* `PseudoRiemannian.IsUnitNormal.secondFundamentalForm_comm`: `B` is symmetric.
* `PseudoRiemannian.IsUnitNormal.neg`, `secondFundamentalForm_neg`: `-ν` is a unit normal, and
  `B` changes sign with the normal.
* `PseudoRiemannian.IsUnitNormal.shapeTensor_eq`, `inner_shapeTensor_normal`: `II = ε B ν` and
  `⟪II(u, v), ν⟫ = B(u, v)` (O'Neill, Definition 4.18).
* `PseudoRiemannian.IsUnitNormal.pullback_mfderivAlong`: the **Gauss formula**.
* `PseudoRiemannian.IsUnitNormal.inner_curvatureTensor`: the **Gauss equation**.
* `PseudoRiemannian.IsUnitNormal.contMDiff_secondFundamentalForm`,
  `homBundle_secondFundamentalForm_apply`: `B` is `C¹`, and its covariant derivative.
* `PseudoRiemannian.IsUnitNormal.inner_curvatureTensor_normal`: the **Codazzi equation**.

## iii. Table of contents

- A. Semi-Riemannian hypersurfaces
- B. The induced metric
- C. The second fundamental form and the shape operator
- D. The Weingarten identities
- E. The Gauss formula
- F. The Gauss equation

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 4 (Theorem 4.5, Definitions 4.16 and 4.18, Lemma 4.19,
  Corollary 4.20, Proposition 4.33).
* Charles W. Misner, Kip S. Thorne and John A. Wheeler, *Gravitation*, Freeman (1973).
-/

/-!
## A. Semi-Riemannian hypersurfaces
-/

public section

open Bundle FiberBundle Filter Set VectorField PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]

/-- A _unit normal field_ of sign `ε` along a map `ι : M → N` of codimension one
(O'Neill, Definitions 4.16 and 4.18): a smooth section `ν` of `ι^* TN` orthogonal to the image of
`dι`, with `⟪ν, ν⟫ = ε = ±1`. A hypersurface with a global unit normal is two-sided; a spacelike
hypersurface of a Lorentzian manifold, of signature `(+, -, …, -)`, has `ε = 1`, a timelike one
`ε = -1`, and the signs are exchanged in O'Neill's signature `(-, +, …, +)`. -/
structure IsUnitNormal (ι : C^1⟮I, M; J, N⟯) (ν : Π x, ((ι : M → N) *ᵖ (TangentSpace J)) x)
    (ε : ℝ) : Prop where
  /-- The normal is orthogonal to the tangent space. -/
  inner_mfderivAlong : ∀ x (u : TangentSpace I x), pseudoInner ℝ (ν x) (mfderivAlong I J ι x u) = 0
  /-- The normal has square `ε`. -/
  inner_self : ∀ x, pseudoInner ℝ (ν x) (ν x) = ε
  /-- The sign is `±1`. -/
  sign : ε = 1 ∨ ε = -1
  /-- The codimension is one. -/
  finrank_eq : Module.finrank ℝ E' = Module.finrank ℝ E + 1
  /-- The normal is smooth. -/
  contMDiff : ContMDiff I (I.prod 𝓘(ℝ, E')) ∞
    (fun x ↦ (⟨x, ν x⟩ : TotalSpace E' ((ι : M → N) *ᵖ (TangentSpace J))))

namespace IsUnitNormal

variable {ι : C^1⟮I, M; J, N⟯} {ν : Π x, ((ι : M → N) *ᵖ (TangentSpace J)) x} {ε : ℝ}

lemma mul_self (hν : IsUnitNormal ι ν ε) : ε * ε = 1 := by
  rcases hν.sign with rfl | rfl <;> norm_num

lemma ne_zero (hν : IsUnitNormal ι ν ε) : ε ≠ 0 := by
  rcases hν.sign with rfl | rfl <;> norm_num

lemma inv_eq (hν : IsUnitNormal ι ν ε) : ε⁻¹ = ε := by
  rcases hν.sign with rfl | rfl <;> norm_num

lemma inner_self_ne_zero (hν : IsUnitNormal ι ν ε) (x : M) : pseudoInner ℝ (ν x) (ν x) ≠ 0 := by
  rw [hν.inner_self]
  exact hν.ne_zero

lemma inner_mfderivAlong_left (hν : IsUnitNormal ι ν ε) (x : M) (u : TangentSpace I x) :
    pseudoInner ℝ (mfderivAlong I J ι x u) (ν x) = 0 := by
  rw [real_pseudoInner_comm, hν.inner_mfderivAlong]

lemma mdifferentiableAt (hν : IsUnitNormal ι ν ε) (x : M) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun x ↦ (⟨x, ν x⟩ : TotalSpace E' ((ι : M → N) *ᵖ (TangentSpace J)))) x :=
  (hν.contMDiff x).mdifferentiableAt (by simp)

/-- The opposite normal is a unit normal of the same sign. -/
lemma neg (hν : IsUnitNormal ι ν ε) : IsUnitNormal ι (-ν) ε where
  inner_mfderivAlong x u := by
    rw [Pi.neg_apply, pseudoInner_neg_left, hν.inner_mfderivAlong, neg_zero]
  inner_self x := by
    rw [Pi.neg_apply, pseudoInner_neg_left,
      pseudoInner_neg_right, neg_neg, hν.inner_self]
  sign := hν.sign
  finrank_eq := hν.finrank_eq
  contMDiff := hν.contMDiff.neg_section

/-!
## B. The induced metric
-/

section Metric

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- The metric induced on a hypersurface with a unit normal is nondegenerate: the tangent
space is the orthogonal complement of the non-null normal. -/
lemma pullbackForm_nondegenerate (hν : IsUnitNormal ι ν ε)
    (hinj : ∀ x, Function.Injective (mfderiv I J ι x)) (x : M) (v : TangentSpace I x)
    (hv : ∀ w, pullbackForm I J ι x v w = 0) : v = 0 := by
  have : FiniteDimensional ℝ (TangentSpace J (ι x)) := inferInstanceAs (FiniteDimensional ℝ E')
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let n : TangentSpace J (ι x) := ν x
  have hn : ∀ u, pseudoInner ℝ n (mfderiv I J ι x u) = 0 := hν.inner_mfderivAlong x
  refine hinj x ?_
  rw [map_zero]
  refine eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun z ↦ ?_
  obtain ⟨w, hw⟩ := exists_eq_smul_add_of_injective (A := (mfderiv I J ι x).toLinearMap)
    (hinj x) (x := n) hn (hν.inner_self_ne_zero x) hν.finrank_eq z
  change z = _ • n + mfderiv I J ι x w at hw
  rw [hw, pseudoInner_add_right, pseudoInner_smul_right,
    real_pseudoInner_comm n (mfderiv I J ι x v), hn v, mul_zero, zero_add,
    ← pullbackForm_apply]
  exact hv w

variable [IsManifold I ∞ M] [IsContMDiffPseudoRiemannianBundle J ∞ E' (TangentSpace J : N → Type _)]

@[expose] public section

/-- The _induced metric_ on a hypersurface with a unit normal, the pullback `ι^* g` of the
ambient metric. -/
noncomputable def metric (hν : IsUnitNormal ι ν ε) (hι : ContMDiff I J ∞ ι)
    (hinj : ∀ x, Function.Injective (mfderiv I J ι x)) : PseudoRiemannianMetric I ∞ M :=
  haveI : IsManifold I (∞ + 1) M := by
    rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]
    infer_instance
  Bundle.ContMDiffPseudoRiemannianMetric.pullback ι (by simpa using hι)
    (hν.pullbackForm_nondegenerate hinj)

end

/-- The induced metric makes `ι` an isometric immersion. -/
lemma isIsometricImmersion_metric (hν : IsUnitNormal ι ν ε) (hι : ContMDiff I J ∞ ι)
    (hinj : ∀ x, Function.Injective (mfderiv I J ι x)) :
    letI := (hν.metric hι hinj).toPseudoInnerProductSpace
    IsIsometricImmersion I J ∞ ι :=
  letI := (hν.metric hι hinj).toPseudoInnerProductSpace
  ⟨hι, fun x u v ↦ (pullbackForm_apply I J ι x u v).symm⟩

end Metric

end IsUnitNormal

/-!
## C. The second fundamental form and the shape operator
-/

section SecondFundamentalForm

variable [FiniteDimensional ℝ E'] [IsManifold J 2 N]
  (covN : CovariantDerivative J E' (TangentSpace J : N → Type _))
  (ι : C^1⟮I, M; J, N⟯) (ν : Π x, ((ι : M → N) *ᵖ (TangentSpace J)) x)

@[expose] public section

/-- The _second fundamental form_ of a hypersurface with unit normal `ν` (O'Neill,
Definition 4.18 and Lemma 4.19): `B(u, v) = ⟪S u, v⟫ = -⟪D̄_u ν, dι v⟫`, with `S u = -D̄_u ν` the
shape operator and `D̄` the induced connection. -/
noncomputable def _root_.CovariantDerivative.secondFundamentalForm (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  -(ContinuousLinearMap.precomp ℝ (mfderivAlong I J ι x) ∘L
    ((pseudoInnerSL : ((ι : M → N) *ᵖ (TangentSpace J)) x →L[ℝ]
        ((ι : M → N) *ᵖ (TangentSpace J)) x →L[ℝ] ℝ) ∘L covN.pullback ι ν x))

end

lemma _root_.CovariantDerivative.secondFundamentalForm_apply (x : M)
    (u v : TangentSpace I x) :
    covN.secondFundamentalForm ι ν x u v =
      -pseudoInner ℝ (covN.pullback ι ν x u) (mfderivAlong I J ι x v) := by
  exact congrArg Neg.neg (PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) _ _)

variable [FiniteDimensional ℝ E] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

@[expose] public section

/-- The _shape operator_ `S u = -tan D̄_u ν` of a hypersurface with unit normal `ν`
(O'Neill, Definition 4.18 and Lemma 4.19), the endomorphism with `⟪S u, v⟫ = B(u, v)`. -/
noncomputable def _root_.CovariantDerivative.shapeOperator (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  -(adjoint (mfderivAlong I J ι x) ∘L covN.pullback ι ν x)

end

lemma _root_.CovariantDerivative.shapeOperator_apply (x : M) (u : TangentSpace I x) :
    covN.shapeOperator ι ν x u = -adjoint (mfderivAlong I J ι x) (covN.pullback ι ν x u) :=
  rfl

/-- The shape operator represents the second fundamental form: `⟪S u, v⟫ = B(u, v)`. -/
lemma _root_.CovariantDerivative.inner_shapeOperator (x : M) (u v : TangentSpace I x) :
    pseudoInner ℝ (covN.shapeOperator ι ν x u) v = covN.secondFundamentalForm ι ν x u v := by
  rw [CovariantDerivative.shapeOperator_apply, pseudoInner_neg_left,
    PseudoInnerProductSpace.inner_adjoint_left, CovariantDerivative.secondFundamentalForm_apply]

end SecondFundamentalForm

namespace IsUnitNormal

/-!
## D. The Weingarten identities
-/

section Weingarten

variable [FiniteDimensional ℝ E'] [IsManifold I 2 M] [IsManifold J 2 N]
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]
  {covN : CovariantDerivative J E' (TangentSpace J : N → Type _)}
  {ι : C^1⟮I, M; J, N⟯} {ν : Π x, ((ι : M → N) *ᵖ (TangentSpace J)) x} {ε : ℝ}

omit [IsManifold I 2 M] in
/-- The derivative of a unit normal is tangent: `⟪D̄_u ν, ν⟫ = 0`, since `⟪ν, ν⟫` is
constant. -/
lemma inner_pullback_self (hν : IsUnitNormal ι ν ε) (hcovN : covN.IsPseudoMetricCompatible)
    (x : M) (u : TangentSpace I x) : pseudoInner ℝ (covN.pullback ι ν x u) (ν x) = 0 := by
  have hd := (hcovN.pullback ι).mvfderiv_inner_eq (fun _ ↦ u) (hν.mdifferentiableAt x)
    (hν.mdifferentiableAt x)
  have hconst : (fun y ↦ pseudoInner ℝ (ν y) (ν y)) = fun _ ↦ ε := funext hν.inner_self
  simp only at hd
  rw [hconst, mvfderiv_const, zero_apply, real_pseudoInner_comm _ (ν x)] at hd
  linarith

/-- The normal component of the induced derivative is the second fundamental form:
`⟪D̄_u (dι V), ν⟫ = B(u, V x)` (O'Neill, Lemma 4.19). -/
lemma inner_pullback_mfderivAlong (hν : IsUnitNormal ι ν ε)
    (hcovN : covN.IsPseudoMetricCompatible)
    {x : M} (hι : ContMDiffAt I J 2 ι x) {V : Π y, TangentSpace I y} (hV : MDiffAt (T% V) x)
    (u : TangentSpace I x) :
    pseudoInner ℝ (covN.pullback ι (fun y ↦ mfderivAlong I J ι y (V y)) x u) (ν x) =
      covN.secondFundamentalForm ι ν x u (V x) := by
  have hd := (hcovN.pullback ι).mvfderiv_inner_eq (fun _ ↦ u)
    (hι.mdifferentiableAt_mfderiv_section hV) (hν.mdifferentiableAt x)
  have hzero : (fun y ↦ pseudoInner ℝ (mfderivAlong I J ι y (V y)) (ν y)) = fun _ ↦ 0 :=
    funext fun y ↦ hν.inner_mfderivAlong_left y (V y)
  simp only at hd
  rw [hzero, mvfderiv_const, zero_apply] at hd
  rw [CovariantDerivative.secondFundamentalForm_apply,
    real_pseudoInner_comm _ (covN.pullback ι ν x u)]
  linarith

/-- The second fundamental form is symmetric (O'Neill, Lemma 4.19), by the torsion identity of
the induced connection. -/
lemma secondFundamentalForm_comm (hν : IsUnitNormal ι ν ε)
    (hcovN : covN.IsPseudoLeviCivitaConnection) {x : M} (hι : ContMDiffAt I J 2 ι x)
    (u v : TangentSpace I x) :
    covN.secondFundamentalForm ι ν x u v = covN.secondFundamentalForm ι ν x v u := by
  have hU := mdifferentiableAt_extend I E u
  have hV := mdifferentiableAt_extend I E v
  have key := covN.pullback_mfderivAlong_sub hcovN.torsion ι hι hU hV
  have h1 := hν.inner_pullback_mfderivAlong hcovN.isPseudoMetricCompatible hι hV u
  have h2 := hν.inner_pullback_mfderivAlong hcovN.isPseudoMetricCompatible hι hU v
  simp only [extend_apply_self] at key h1 h2
  have h3 := congrArg (fun z ↦ pseudoInner ℝ z (ν x)) key
  simp only [pseudoInner_sub_left, h1, h2, hν.inner_mfderivAlong_left] at h3
  linarith

variable [FiniteDimensional ℝ E] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- The shape tensor of a hypersurface is `II(u, v) = ε B(u, v) ν` (O'Neill, proof of
Corollary 4.20). -/
lemma shapeTensor_eq (hν : IsUnitNormal ι ν ε) (h : IsIsometricImmersion I J 2 ι)
    (hcovN : covN.IsPseudoMetricCompatible) (x : M) (u v : TangentSpace I x) :
    h.shapeTensor covN x u v = (ε * covN.secondFundamentalForm ι ν x u v) • ν x := by
  have : FiniteDimensional ℝ (((ι : M → N) *ᵖ (TangentSpace J)) x) :=
    inferInstanceAs (FiniteDimensional ℝ E')
  have hdim : Module.finrank ℝ (((ι : M → N) *ᵖ (TangentSpace J)) x) =
      Module.finrank ℝ (TangentSpace I x) + 1 := hν.finrank_eq
  have hV := mdifferentiableAt_extend I E v
  have hι : ContMDiffAt I J 2 ι x := h.contMDiffAt x (by simp)
  have hII : h.shapeTensor covN x u (extend E v x) = normalPart (mfderivAlong I J ι x)
      (covN.pullback ι (fun y ↦ mfderivAlong I J ι y (extend E v y)) x u) :=
    h.shapeTensor_apply covN hV u
  rw [← extend_apply_self E v, hII,
    normalPart_eq_smul (h.inner_mfderivAlong x) (hν.inner_mfderivAlong x)
      (hν.inner_self_ne_zero x) hdim,
    hν.inner_pullback_mfderivAlong hcovN hι hV, hν.inner_self, div_eq_mul_inv, hν.inv_eq,
    mul_comm]

/-- The second fundamental form is the normal component of the shape tensor (O'Neill,
Definition 4.18): `⟪II(u, v), ν⟫ = B(u, v)`. -/
lemma inner_shapeTensor_normal (hν : IsUnitNormal ι ν ε) (h : IsIsometricImmersion I J 2 ι)
    (hcovN : covN.IsPseudoMetricCompatible) (x : M) (u v : TangentSpace I x) :
    pseudoInner ℝ (h.shapeTensor covN x u v) (ν x) = covN.secondFundamentalForm ι ν x u v := by
  rw [hν.shapeTensor_eq h hcovN, real_pseudoInner_smul_left, hν.inner_self]
  linear_combination covN.secondFundamentalForm ι ν x u v * hν.mul_self

omit [FiniteDimensional ℝ E] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsManifold I 2 M] [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)] in
/-- The second fundamental form changes sign with the normal (O'Neill, after Lemma 4.19). -/
lemma secondFundamentalForm_neg (hν : IsUnitNormal ι ν ε) (x : M) :
    covN.secondFundamentalForm ι (-ν) x = -covN.secondFundamentalForm ι ν x := by
  have hneg : -ν = (-1 : ℝ) • ν := by
    funext y
    rw [Pi.neg_apply, Pi.smul_apply, neg_one_smul]
  have hD := (covN.pullback ι).isCovariantDerivativeOnUniv.smul_const (-1 : ℝ)
    (hν.mdifferentiableAt x)
  ext u v
  rw [CovariantDerivative.secondFundamentalForm_apply, neg_apply, neg_apply,
    CovariantDerivative.secondFundamentalForm_apply, hneg, hD]
  simp

omit [IsManifold I 2 M] in
/-- The shape operator `S u = -D̄_u ν` (O'Neill, Lemma 4.19) is tangent: `dι (S u) = -D̄_u ν`. -/
lemma mfderivAlong_shapeOperator (hν : IsUnitNormal ι ν ε) (h : IsIsometricImmersion I J ∞ ι)
    (hcovN : covN.IsPseudoMetricCompatible) (x : M) (u : TangentSpace I x) :
    mfderivAlong I J ι x (covN.shapeOperator ι ν x u) = -covN.pullback ι ν x u := by
  have : FiniteDimensional ℝ (((ι : M → N) *ᵖ (TangentSpace J)) x) :=
    inferInstanceAs (FiniteDimensional ℝ E')
  have hdim : Module.finrank ℝ (((ι : M → N) *ᵖ (TangentSpace J)) x) =
      Module.finrank ℝ (TangentSpace I x) + 1 := hν.finrank_eq
  have hnor := normalPart_eq_smul (h.inner_mfderivAlong x) (hν.inner_mfderivAlong x)
    (hν.inner_self_ne_zero x) hdim (covN.pullback ι ν x u)
  rw [hν.inner_pullback_self hcovN, zero_div, zero_smul] at hnor
  have hsplit := apply_adjoint_add_normalPart (mfderivAlong I J ι x) (covN.pullback ι ν x u)
  rw [hnor, add_zero] at hsplit
  rw [CovariantDerivative.shapeOperator_apply, map_neg, hsplit]

/-!
## E. The Gauss formula
-/

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The **Gauss formula** of a hypersurface: `D̄_u (dι Y) = dι (∇_u Y) + ε B(u, Y x) ν`. -/
lemma pullback_mfderivAlong (hν : IsUnitNormal ι ν ε) (h : IsIsometricImmersion I J 2 ι)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hcov : cov.IsPseudoLeviCivitaConnection)
    {Y : Π y, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    covN.pullback ι (fun y ↦ mfderivAlong I J ι y (Y y)) x u =
      mfderivAlong I J ι x (cov Y x u) +
        (ε * covN.secondFundamentalForm ι ν x u (Y x)) • ν x := by
  have hG := h.pullback_mfderivAlong hcovN hcov hY u
  rw [hν.shapeTensor_eq h hcovN.isPseudoMetricCompatible] at hG
  exact hG

end Weingarten

/-!
## F. The Gauss equation
-/

section GaussEquation

open CovariantDerivative

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space M] [IsManifold I ∞ M]
  [T2Space N] [IsManifold J ∞ N]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]
  {covN : CovariantDerivative J E' (TangentSpace J : N → Type _)}
  [ContMDiffCovariantDerivative covN 1]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]
  {ι : C^1⟮I, M; J, N⟯} {ν : Π x, ((ι : M → N) *ᵖ (TangentSpace J)) x} {ε : ℝ}

/-- The **Gauss equation** of a hypersurface (O'Neill, Theorem 4.5 and Corollary 4.20):
`⟪R(u, v) w, t⟫ = ⟪R̄(dι u, dι v) dι w, dι t⟫ + ε (B(u, t) B(v, w) - B(u, w) B(v, t))`, in the
convention `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]`. -/
lemma inner_curvatureTensor (hν : IsUnitNormal ι ν ε) (h : IsIsometricImmersion I J ∞ ι)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hcov : cov.IsPseudoLeviCivitaConnection) (x : M)
    (u v w t : TangentSpace I x) :
    pseudoInner ℝ (cov.curvatureTensor x u v w) t =
      pseudoInner ℝ (covN.curvatureTensor (ι x) (mfderiv I J ι x u) (mfderiv I J ι x v)
          (mfderiv I J ι x w)) (mfderiv I J ι x t) +
        ε * (covN.secondFundamentalForm ι ν x u t * covN.secondFundamentalForm ι ν x v w -
          covN.secondFundamentalForm ι ν x u w * covN.secondFundamentalForm ι ν x v t) := by
  rw [(h.of_le (m := 3) (by simp)).inner_curvatureTensor hcovN hcov]
  simp only [hν.shapeTensor_eq (h.of_le (by simp)) hcovN.isPseudoMetricCompatible,
    real_pseudoInner_smul_left,
    pseudoInner_smul_right, hν.inner_self]
  linear_combination (covN.secondFundamentalForm ι ν x u t * covN.secondFundamentalForm ι ν x v w -
    covN.secondFundamentalForm ι ν x u w * covN.secondFundamentalForm ι ν x v t) * ε *
    hν.mul_self

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative cov 1] in
/-- The second fundamental form is a `C¹` field of bilinear forms. -/
lemma contMDiff_secondFundamentalForm (hν : IsUnitNormal ι ν ε) (hι : ContMDiff I J ∞ ι) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (covN.secondFundamentalForm ι ν x)) := by
  have hι2 : ContMDiff I J 2 ι := hι.of_le (by simp)
  have : ContMDiffVectorBundle 2 E' ((ι : M → N) *ᵖ (TangentSpace J)) I :=
    ContMDiffVectorBundle.pullback_of_contMDiff hι2
  have : ContMDiffCovariantDerivative (covN.pullback ι) 1 := by
    have : ContMDiffVectorBundle (1 + 1) E' (TangentSpace J : N → Type _) J := by
      norm_num; infer_instance
    have : IsManifold J (1 + 1) N := by norm_num; infer_instance
    exact covN.contMDiffCovariantDerivative_pullback (n := 1) ι (hι.of_le (by norm_num))
      (by norm_num)
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E' ((ι : M → N) *ᵖ (TangentSpace J)) I := by
    norm_num; infer_instance
  have hDν (y : M) := (covN.pullback ι).contMDiffAt (n := 1) (x := y)
    ((hν.contMDiff y).of_le (by norm_num))
    (by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))
  rw [← contMDiffOn_univ]
  refine contMDiffOn_hom_section_of_apply (m := 1) isOpen_univ fun s _ hs V hV ↦ ?_
  refine contMDiffOn_hom_section_of_apply (m := 1) hs fun s' hs's hs' W hW ↦ ?_
  intro y hy
  have hVy := ((hV.mono hs's) y hy).contMDiffAt (hs'.mem_nhds hy)
  have hWy := (hW y hy).contMDiffAt (hs'.mem_nhds hy)
  have h1 := (hDν y).clm_bundle_apply hVy
  have h2 := (hι y).contMDiffAt_mfderiv_section (f := ι) (m := 1) hWy (by norm_num)
  have h3 := (h1.pseudoInner_bundle h2).neg
  rw [contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_id, ?_⟩
  refine h3.contMDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hy
  filter_upwards [] with z
  simp only [CovariantDerivative.secondFundamentalForm_apply]
  rfl

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative cov 1] in
/-- The covariant derivative of the second fundamental form:
`(∇_X B)(Y, Z) = X (B(Y, Z)) - B(∇_X Y, Z) - B(Y, ∇_X Z)` on differentiable fields. -/
lemma homBundle_secondFundamentalForm_apply (hν : IsUnitNormal ι ν ε)
    (hι : ContMDiff I J ∞ ι) {X Y Z : Π y, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    cov.homBundle (cov.homBundle (trivial I M ℝ)) (covN.secondFundamentalForm ι ν) x (X x)
        (Y x) (Z x) =
      mvfderiv I (fun y ↦ covN.secondFundamentalForm ι ν y (Y y) (Z y)) x (X x) -
        covN.secondFundamentalForm ι ν x (cov Y x (X x)) (Z x) -
        covN.secondFundamentalForm ι ν x (Y x) (cov Z x (X x)) := by
  have hB := ((hν.contMDiff_secondFundamentalForm (covN := covN) hι) x).mdifferentiableAt
    one_ne_zero
  rw [cov.homBundle_apply _ hB hY, sub_apply,
    cov.homBundle_apply _ (hB.clm_bundle_apply hY) hZ, trivial_apply]
  ring

omit [ContMDiffCovariantDerivative cov 1] in
/-- The **Codazzi equation** of a hypersurface (O'Neill, Proposition 4.33): the normal component
of the ambient curvature on tangent vectors is the antisymmetrized derivative of the second
fundamental form, `⟪R̄(dι u, dι v) dι w, ν⟫ = (∇_u B)(v, w) - (∇_v B)(u, w)`, in the convention
`R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]` (O'Neill's `R_{XY}` is its negative). -/
lemma inner_curvatureTensor_normal (hν : IsUnitNormal ι ν ε) (h : IsIsometricImmersion I J ∞ ι)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hcov : cov.IsPseudoLeviCivitaConnection) (x : M)
    (u v w : TangentSpace I x) :
    pseudoInner ℝ (covN.curvatureTensor (ι x) (mfderiv I J ι x u) (mfderiv I J ι x v)
        (mfderiv I J ι x w)) (ν x) =
      cov.homBundle (cov.homBundle (trivial I M ℝ)) (covN.secondFundamentalForm ι ν) x u v w -
        cov.homBundle (cov.homBundle (trivial I M ℝ)) (covN.secondFundamentalForm ι ν) x v u w := by
  have hι2 : ContMDiff I J 2 ι := h.contMDiff.of_le (by simp)
  have : ContMDiffVectorBundle 2 E' ((ι : M → N) *ᵖ (TangentSpace J)) I :=
    ContMDiffVectorBundle.pullback_of_contMDiff hι2
  have : ContMDiffCovariantDerivative (covN.pullback ι) 1 := by
    have : ContMDiffVectorBundle (1 + 1) E' (TangentSpace J : N → Type _) J := by
      norm_num; infer_instance
    have : IsManifold J (1 + 1) N := by norm_num; infer_instance
    exact covN.contMDiffCovariantDerivative_pullback (n := 1) ι
      (h.contMDiff.of_le (by norm_num)) (by norm_num)
  set B := covN.secondFundamentalForm ι ν
  set X : Π y, TangentSpace I y := extend E u
  set Y : Π y, TangentSpace I y := extend E v
  set Z : Π y, TangentSpace I y := extend E w
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hZ : CMDiffAt 2 (T% Z) x := contMDiffAt_extend I E w
  have hZ1 : MDiffAt (T% Z) x := hZ.mdifferentiableAt two_ne_zero
  have hιZ := (h.contMDiffAt x (n := 3) (by simp)).contMDiffAt_mfderiv_section hZ (by norm_num)
  have hZev : ∀ᶠ y in 𝓝 x, MDiffAt (T% Z) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hZ).mono
      fun y hy ↦ hy.mdifferentiableAt two_ne_zero
  -- the normal part of a second derivative
  have key (A C : Π y, TangentSpace I y) (hC : MDiffAt (T% C) x) :
      pseudoInner ℝ ((covN.pullback ι) (fun y ↦ (covN.pullback ι)
          (fun z ↦ mfderivAlong I J ι z (Z z)) y (C y)) x (A x)) (ν x) =
        mvfderiv I (fun y ↦ B y (C y) (Z y)) x (A x) + B x (A x) (cov Z x (C x)) := by
    have hDZC := (covN.pullback ι).mdifferentiableAt_apply hιZ hC
    have hd := (hcovN.isPseudoMetricCompatible.pullback ι).mvfderiv_inner_eq A hDZC
      (hν.mdifferentiableAt x)
    have hev : (fun y ↦ pseudoInner ℝ
      ((covN.pullback ι) (fun z ↦ mfderivAlong I J ι z (Z z)) y (C y))
        (ν y)) =ᶠ[𝓝 x] fun y ↦ B y (C y) (Z y) := by
      filter_upwards [hZev] with y hy
      exact hν.inner_pullback_mfderivAlong hcovN.isPseudoMetricCompatible
        (h.contMDiffAt y (by simp))
        hy (C y)
    simp only at hd
    rw [hev.mvfderiv_eq, hν.pullback_mfderivAlong (h.of_le (by simp)) hcovN hcov hZ1 (C x),
      pseudoInner_add_left, real_pseudoInner_smul_left,
      real_pseudoInner_comm _ (ν x),
        hν.inner_pullback_self hcovN.isPseudoMetricCompatible,
      mul_zero, add_zero, real_pseudoInner_comm _ (mfderivAlong I J ι x _)] at hd
    rw [show B x (A x) (cov Z x (C x)) =
      -pseudoInner ℝ (covN.pullback ι ν x (A x)) (mfderivAlong I J ι x (cov Z x (C x))) from
      CovariantDerivative.secondFundamentalForm_apply covN ι ν x _ _]
    linarith
  have hbr := hν.inner_pullback_mfderivAlong hcovN.isPseudoMetricCompatible
    (h.contMDiffAt x (by simp))
    hZ1 (mlieBracket I X Y x)
  have hR := (covN.pullback ι).curvatureTensor_apply hX hY hιZ
  have hbridge : pseudoInner ℝ (covN.curvatureTensor (ι x) (mfderiv I J ι x u) (mfderiv I J ι x v)
      (mfderiv I J ι x w)) (ν x) = pseudoInner ℝ ((covN.pullback ι).curvatureTensor x (X x) (Y x)
      (mfderivAlong I J ι x (Z x))) (ν x) := by
    rw [curvatureTensor_pullback covN ι (h.contMDiffAt x (by simp))]
    simp only [X, Y, Z, extend_apply_self]
    rfl
  rw [hbridge, hR, curvature_apply]
  simp only [pseudoInner_sub_left]
  rw [key X Y hY, key Y X hX, hbr]
  have hXu : X x = u := extend_apply_self E u
  have hYv : Y x = v := extend_apply_self E v
  have hZw : Z x = w := extend_apply_self E w
  have h1 := hν.homBundle_secondFundamentalForm_apply (covN := covN) (cov := cov) (X := X)
    h.contMDiff hY hZ1
  have h2 := hν.homBundle_secondFundamentalForm_apply (covN := covN) (cov := cov) (X := Y)
    h.contMDiff hX hZ1
  have ht := (cov.torsion_eq_zero_iff.mp hcov.torsion) hX hY
  rw [hXu, hYv, hZw] at h1 h2
  rw [h1, h2, ← ht, map_sub, sub_apply]
  simp only [B, hXu, hYv, hZw]
  ring

end GaussEquation

end IsUnitNormal

end PseudoRiemannian
