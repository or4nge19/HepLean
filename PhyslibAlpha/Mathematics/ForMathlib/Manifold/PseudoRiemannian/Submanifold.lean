/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Induced
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Isometry
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoAdjoint
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackCurvature
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricPullback
public import Mathlib.Geometry.Manifold.ImmersionDiff

/-!
# Semi-Riemannian submanifolds

An isometric immersion `ι : M → N` of pseudo-Riemannian manifolds (O'Neill, Definition 4.42)
carries the induced connection `D̄ = ι^* ∇̄` on vector fields along `ι`, the sections of `ι^* TN`.

## i. Overview

The pushforward `dι Y` of a vector field is such a section (`mfderivAlong`), and its induced
derivative splits into a tangential and a normal part (O'Neill, Lemmas 4.3 and 4.4):
`D̄_u (dι Y) = dι (∇_u Y) + II(u, Y x)`. The tangential part is the Levi-Civita connection `∇` of
the induced metric; the normal part is the shape tensor `II`, a symmetric tensor with values in
the normal space `(dι T_x M)^⊥`. The **Gauss equation** (O'Neill, Theorem 4.5) recovers the
curvature of `M` from the tangential curvature of `N` and `II`. Signature and codimension are
arbitrary.

* `PseudoRiemannian.IsIsometricImmersion.shapeTensor`: the shape tensor
  `II(u, v) = nor D̄_u (dι V)`.

**Conventions**

The curvature tensor is `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]`, the negative of O'Neill's
`R_{XY}` (O'Neill, Lemma 3.35 and Remark 3.55). O'Neill's Gauss equation therefore reads
`⟪R(u, v) w, t⟫ = ⟪R̄(u, v) w, t⟫ + ⟪II(u, t), II(v, w)⟫ - ⟪II(u, w), II(v, t)⟫`.

**Implementation notes**

The tangential part is the Koszul formula of `M` evaluated in `N`, whose brackets are the torsion
identity of the induced connection (`CovariantDerivative.pullback_mfderivAlong_sub`). The Gauss
equation pairs second derivatives with tangent vectors, as O'Neill does, and uses that the
curvature of `D̄` is the pullback of the curvature of `∇̄` (`curvatureTensor_pullback`). Theorems
take the fibrewise instance `[∀ x, PseudoInnerProductSpace ℝ (TangentSpace I x)]` with the
hypothesis `h : IsIsometricImmersion I J 2 ι` on a plain map (`3` for the Gauss equation), bundled
as `h.toContMDiffMap` for the pullback connection; `isIsometricImmersion_pullback` provides the
pullback metric `ι^* g` (`Bundle.ContMDiffPseudoRiemannianMetric.pullback`) when it is
nondegenerate. O'Neill works with a submanifold `M ⊆ N` and transfers the results to immersions
locally (Lemma 4.43); here they are proved for an isometric immersion directly.

## ii. Key results

* `ContMDiffAt.contMDiffAt_mfderiv_section`, `ContMDiffAt.mdifferentiableAt_mfderiv_section`:
  pushforwards of regular fields are regular sections along a map.
* `PseudoRiemannian.IsIsometricImmersion.inner_mfderivAlong`, `isDiffImmersionAt`,
  `isIsometricImmersion_pullback`: the isometry along `ι`, immersions, and the constructor from
  the pullback metric. The predicate `PseudoRiemannian.IsIsometricImmersion I J n ι` and its
  basic API are in `PseudoRiemannian.Isometry`.
* `PseudoRiemannian.IsIsometricImmersion.shapeTensor_apply`, `inner_shapeTensor_mfderivAlong`,
  `shapeTensor_comm`: the shape tensor is the normal part, is normal and is symmetric (O'Neill,
  Lemma 4.4).
* `PseudoRiemannian.IsIsometricImmersion.inner_pullback_normal`: **Weingarten's identity**
  `⟪D̄_u ξ, dι v⟫ = -⟪ξ, II(u, v)⟫` for normal sections `ξ`.
* `PseudoRiemannian.IsIsometricImmersion.inner_apply_eq_inner_pullback`,
  `adjoint_pullback_apply`: the Levi-Civita connection of `M` is the tangential part of the
  induced connection (O'Neill, Lemma 4.3).
* `PseudoRiemannian.IsIsometricImmersion.pullback_mfderivAlong`: the **Gauss formula**
  `D̄_u (dι Y) = dι (∇_u Y) + II(u, Y x)`.
* `PseudoRiemannian.IsIsometricImmersion.inner_curvatureTensor`: the **Gauss equation**.
* `PseudoRiemannian.isIsometricImmersion_continuousLinearMap`: a linear isometry of a
  pseudo-inner product space is an isometric immersion of its constant metric (O'Neill,
  Lemma 3.7).

## iii. Table of contents

- A. Pushforwards of vector fields along a map
- B. The shape tensor
- C. The Gauss formula
- D. The Gauss equation
- E. Isometric immersions into a pseudo-inner product space

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Lemma 3.7 and chapter 4 (Lemmas 4.3 and 4.4, Theorem 4.5, Definition 4.42).
-/

public section

open Bundle FiberBundle Filter Set VectorField PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

/-!
## A. Pushforwards of vector fields along a map
-/

section Pushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {f : C^1⟮I, M; J, N⟯} {V : Π x : M, TangentSpace I x} {x : M}

/-- The pushforward of a `C^m` vector field by a `C^n` map is a `C^m` section of the pullback
of the tangent bundle, for `m + 1 ≤ n`. -/
lemma ContMDiffAt.contMDiffAt_mfderiv_section {n m : ℕ∞ω} (hf : ContMDiffAt I J n f x)
    (hV : CMDiffAt m (T% V) x) (hmn : m + 1 ≤ n) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E')) m
      (fun y ↦ (⟨y, mfderivAlong I J f y (V y)⟩ :
        TotalSpace E' ((f : M → N) *ᵖ (TangentSpace J)))) x :=
  (contMDiffAt_section_pullback_iff (hf.of_le (le_self_add.trans hmn))).mpr
    ((hf.contMDiffAt_tangentMap (X := (⟨x, V x⟩ : TangentBundle I M)) hmn).comp x hV)

/-- The pushforward of a differentiable vector field by a map that is `C²` at `x` is a
differentiable section of the pullback of the tangent bundle. -/
lemma ContMDiffAt.mdifferentiableAt_mfderiv_section (hf : ContMDiffAt I J 2 f x)
    (hV : MDiffAt (T% V) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ (⟨y, mfderivAlong I J f y (V y)⟩ :
        TotalSpace E' ((f : M → N) *ᵖ (TangentSpace J)))) x :=
  (mdifferentiableAt_section_pullback_iff (hf.mdifferentiableAt two_ne_zero)).mpr
    (((hf.contMDiffAt_tangentMap (m := 1) (X := (⟨x, V x⟩ : TangentBundle I M))
      (by norm_num)).mdifferentiableAt one_ne_zero).comp x hV)

end Pushforward

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]

namespace IsIsometricImmersion

variable {ι : M → N}

/-- A `C²` isometric immersion bundled as a `C¹` map, the form the pullback connection
`D̄ = ι^* ∇̄` (`CovariantDerivative.pullback`) and the pullback bundle `ι^* TN` take. -/
abbrev toContMDiffMap (h : IsIsometricImmersion I J 2 ι) : C^1⟮I, M; J, N⟯ :=
  ⟨ι, h.contMDiff.of_le (by decide)⟩

@[simp]
lemma coe_toContMDiffMap (h : IsIsometricImmersion I J 2 ι) : ⇑h.toContMDiffMap = ι :=
  rfl

/-- The isometry, read in the fibres of `ι^* TN`. -/
lemma inner_mfderivAlong {n : ℕ∞ω} (h : IsIsometricImmersion I J n ι) (x : M)
    (u v : TangentSpace I x) :
    pseudoInner ℝ (mfderivAlong I J ι x u) (mfderivAlong I J ι x v) = pseudoInner ℝ u v :=
  h.inner_mfderiv x u v

/-- An isometric immersion is an immersion in the sense of differentials, when the target is
finite-dimensional. -/
lemma isDiffImmersionAt [FiniteDimensional ℝ E'] {n : ℕ∞ω} {f : M → N}
    (h : IsIsometricImmersion I J n f) (x : M) : IsDiffImmersionAt I J f x :=
  .of_injective_of_finiteDimensional (h.injective x)

variable [FiniteDimensional ℝ E]

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- The pullback metric makes an immersion isometric: if the pullback form `ι^* g` is
nondegenerate, the metric it defines (`Bundle.ContMDiffPseudoRiemannianMetric.pullback`) turns
`ι` into an isometric immersion. -/
lemma isIsometricImmersion_pullback [IsManifold I 1 M] [IsManifold J 1 N] {n : ℕ∞ω}
    [IsManifold I (n + 1) M]
    [IsContMDiffPseudoRiemannianBundle J n E' (TangentSpace J : N → Type _)] {f : M → N}
    (hf : ContMDiff I J (n + 1) f)
    (hnd : ∀ x (v : TangentSpace I x), (∀ w, pullbackForm I J f x v w = 0) → v = 0) :
    letI := (Bundle.ContMDiffPseudoRiemannianMetric.pullback f hf hnd).toPseudoInnerProductSpace
    IsIsometricImmersion I J (n + 1) f :=
  letI := (Bundle.ContMDiffPseudoRiemannianMetric.pullback f hf hnd).toPseudoInnerProductSpace
  ⟨hf, fun x ↦ isIsometricAt_iff.2 fun u v ↦ (pullbackForm_apply I J f x u v).symm⟩

/-!
## B. The shape tensor
-/

section ShapeTensor

variable [FiniteDimensional ℝ E'] [IsManifold I 2 M] [IsManifold J 2 N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The pushforward of a field differentiable at `x` is a section of `ι^* TN` differentiable at
`x`. -/
lemma mdifferentiableAt_mfderivAlong (h : IsIsometricImmersion I J 2 ι)
    {V : Π y, TangentSpace I y} {x : M} (hV : MDiffAt (T% V) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ (⟨y, mfderivAlong I J ι y (V y)⟩ :
        TotalSpace E' (h.toContMDiffMap *ᵖ (TangentSpace J)))) x :=
  ContMDiffAt.mdifferentiableAt_mfderiv_section (f := h.toContMDiffMap) (h.contMDiff x) hV

/-- The normal part of the induced derivative of a pushforward is tensorial in the field. -/
lemma tensorialAt_normalPart_pullback (h : IsIsometricImmersion I J 2 ι)
    (covN : CovariantDerivative J E' (TangentSpace J : N → Type _)) {x : M}
    (U : Π y, TangentSpace I y) :
    TensorialAt I E (fun V : Π y, TangentSpace I y ↦ normalPart (mfderivAlong I J ι x)
      (covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (V y)) x (U x))) x := by
  have hι : ContMDiffAt I J 2 h.toContMDiffMap x := h.contMDiff x
  refine ⟨fun {f V} hf hV ↦ ?_, fun {V W} hV hW ↦ ?_⟩
  · have hfun : (fun y ↦ mfderivAlong I J ι y ((f • V) y)) =
        f • fun y ↦ mfderivAlong I J ι y (V y) := by
      funext y
      exact map_smul (mfderivAlong I J ι y) (f y) (V y)
    rw [hfun, (covN.pullback h.toContMDiffMap).isCovariantDerivativeOnUniv.leibniz
      (h.mdifferentiableAt_mfderivAlong hV) hf]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      normalPart_apply (h.inner_mfderivAlong x), smul_zero, add_zero]
  · have hfun : (fun y ↦ mfderivAlong I J ι y ((V + W) y)) =
        (fun y ↦ mfderivAlong I J ι y (V y)) + fun y ↦ mfderivAlong I J ι y (W y) := by
      funext y
      exact map_add (mfderivAlong I J ι y) (V y) (W y)
    rw [hfun, (covN.pullback h.toContMDiffMap).isCovariantDerivativeOnUniv.add
      (h.mdifferentiableAt_mfderivAlong hV) (h.mdifferentiableAt_mfderivAlong hW)]
    simp only [add_apply, map_add]

/-- The normal part of the induced derivative is tensorial in the direction, along any `C¹`
map. -/
lemma tensorialAt_normalPart_pullback_left
    (covN : CovariantDerivative J E' (TangentSpace J : N → Type _)) (f : C^1⟮I, M; J, N⟯) {x : M}
    (V : Π y, TangentSpace I y) :
    TensorialAt I E (fun U : Π y, TangentSpace I y ↦ normalPart (mfderivAlong I J f x)
      (covN.pullback f (fun y ↦ mfderivAlong I J f y (V y)) x (U x))) x :=
  ⟨fun {f U} _ _ ↦ by simp, fun {U W} _ _ ↦ by simp⟩

@[expose] public section

/-- The _shape tensor_ (second fundamental form tensor, O'Neill, Lemma 4.4) of an isometric
immersion: `II(u, v) = nor D̄_u (dι V)` for any field `V` with `V x = v`, the normal part of the
induced derivative of a pushforward. It takes values in the normal space `(dι T_x M)^⊥`. -/
noncomputable def shapeTensor (h : IsIsometricImmersion I J 2 ι)
    (covN : CovariantDerivative J E' (TangentSpace J : N → Type _)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ((ι : M → N) *ᵖ (TangentSpace J)) x :=
  TensorialAt.mkHom₂ (fun U V : Π y, TangentSpace I y ↦ normalPart (mfderivAlong I J ι x)
      (covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (V y)) x (U x))) x
    (fun V _ ↦ tensorialAt_normalPart_pullback_left covN h.toContMDiffMap V)
    (fun U _ ↦ h.tensorialAt_normalPart_pullback covN U)

end

/-- The shape tensor on a differentiable field: `II(u, V x) = nor D̄_u (dι V)`. -/
lemma shapeTensor_apply (h : IsIsometricImmersion I J 2 ι)
    (covN : CovariantDerivative J E' (TangentSpace J : N → Type _)) {V : Π y, TangentSpace I y}
    {x : M} (hV : MDiffAt (T% V) x) (u : TangentSpace I x) :
    h.shapeTensor covN x u (V x) = normalPart (mfderivAlong I J ι x)
      (covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (V y)) x u) := by
  have := TensorialAt.mkHom₂_apply (Φ := fun U V : Π y, TangentSpace I y ↦
      normalPart (mfderivAlong I J ι x)
        (covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (V y)) x (U x)))
    (fun V _ ↦ tensorialAt_normalPart_pullback_left covN h.toContMDiffMap V)
    (fun U _ ↦ h.tensorialAt_normalPart_pullback covN U) (mdifferentiableAt_extend I E u) hV
  simp only [extend_apply_self] at this
  exact this

/-- The shape tensor is normal: `⟪II(u, v), dι w⟫ = 0`. -/
@[simp]
lemma inner_shapeTensor_mfderivAlong (h : IsIsometricImmersion I J 2 ι)
    (covN : CovariantDerivative J E' (TangentSpace J : N → Type _)) (x : M)
    (u v w : TangentSpace I x) :
    pseudoInner ℝ (h.shapeTensor covN x u v) (mfderivAlong I J ι x w) = 0 := by
  rw [← extend_apply_self E v, h.shapeTensor_apply covN (mdifferentiableAt_extend I E v)]
  exact inner_normalPart_apply (h.inner_mfderivAlong x) _ w

variable {covN : CovariantDerivative J E' (TangentSpace J : N → Type _)}
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]

/-- **Weingarten's identity** for a normal section `ξ` along `ι`:
`⟪D̄_u ξ, dι v⟫ = -⟪ξ, II(u, v)⟫`. -/
lemma inner_pullback_normal (h : IsIsometricImmersion I J 2 ι)
    (hcovN : covN.IsPseudoMetricCompatible)
    {ξ : Π y, ((ι : M → N) *ᵖ (TangentSpace J)) y}
    (hξ : ∀ y (w : TangentSpace I y), pseudoInner ℝ (ξ y) (mfderivAlong I J ι y w) = 0) {x : M}
    (hξx : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ (⟨y, ξ y⟩ : TotalSpace E' (h.toContMDiffMap *ᵖ (TangentSpace J)))) x)
    (u v : TangentSpace I x) :
    pseudoInner ℝ (covN.pullback h.toContMDiffMap ξ x u) (mfderivAlong I J ι x v) =
      -pseudoInner ℝ (ξ x) (h.shapeTensor covN x u v) := by
  set V : Π y, TangentSpace I y := extend E v
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hι : ContMDiffAt I J 2 h.toContMDiffMap x := h.contMDiff x
  have hd := (hcovN.pullback h.toContMDiffMap).mvfderiv_inner_eq (fun _ ↦ u) hξx
    (h.mdifferentiableAt_mfderivAlong hV)
  have hzero : (fun y ↦ pseudoInner ℝ (ξ y) (mfderivAlong I J ι y (V y))) = fun _ ↦ 0 :=
    funext fun y ↦ hξ y (V y)
  simp only at hd
  rw [hzero, mvfderiv_const, zero_apply] at hd
  have hnor : pseudoInner ℝ (ξ x)
      (covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (V y)) x u) =
      pseudoInner ℝ (ξ x) (h.shapeTensor covN x u v) := by
    rw [← extend_apply_self E v, h.shapeTensor_apply covN hV]
    conv_lhs => rw [← apply_adjoint_add_normalPart (mfderivAlong I J ι x)
      (covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (V y)) x u)]
    rw [pseudoInner_add_right, hξ, zero_add]
  have hVx : V x = v := extend_apply_self E v
  rw [hVx] at hd
  linarith

omit [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)] in
/-- The shape tensor is symmetric (O'Neill, Lemma 4.4), by the torsion identity of the induced
connection. -/
lemma shapeTensor_comm (h : IsIsometricImmersion I J 2 ι) (hcovN : covN.torsion = 0) (x : M)
    (u v : TangentSpace I x) :
    h.shapeTensor covN x u v = h.shapeTensor covN x v u := by
  have hU := mdifferentiableAt_extend I E u
  have hV := mdifferentiableAt_extend I E v
  have hι : ContMDiffAt I J 2 h.toContMDiffMap x := h.contMDiff x
  have key : covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (extend E v y)) x
      (extend E u x) - covN.pullback h.toContMDiffMap
        (fun y ↦ mfderivAlong I J ι y (extend E u y)) x (extend E v x) =
      mfderivAlong I J ι x (mlieBracket I (extend E u) (extend E v) x) :=
    covN.pullback_mfderivAlong_sub hcovN h.toContMDiffMap hι hU hV
  have h1 := h.shapeTensor_apply covN hV u
  have h2 := h.shapeTensor_apply covN hU v
  simp only [extend_apply_self] at h1 h2 key
  rw [h1, h2, ← sub_eq_zero, ← map_sub, key, normalPart_apply (h.inner_mfderivAlong x)]

/-!
## C. The Gauss formula
-/

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The Levi-Civita connection of `M` is the tangential part of the induced connection
(O'Neill, Lemma 4.3): `⟪∇_u Y, v⟫ = ⟪D̄_u (dι Y), dι v⟫`, with `D̄` the pullback of the Levi-Civita
connection of `N`. The Koszul formula of `M` is evaluated in `N`, where the brackets are the
torsion of `D̄` along `ι`. -/
lemma inner_apply_eq_inner_pullback (h : IsIsometricImmersion I J 2 ι)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hcov : cov.IsPseudoLeviCivitaConnection)
    {Y : Π y, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u v : TangentSpace I x) :
    pseudoInner ℝ (cov Y x u) v =
      pseudoInner ℝ (covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (Y y)) x u)
        (mfderivAlong I J ι x v) := by
  set X : Π y, TangentSpace I y := extend E u
  set Z : Π y, TangentSpace I y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E v
  have hXx : X x = u := extend_apply_self _ u
  have hZx : Z x = v := extend_apply_self _ v
  have hι : ContMDiffAt I J 2 h.toContMDiffMap x := h.contMDiff x
  have hD := hcovN.isPseudoMetricCompatible.pullback h.toContMDiffMap
  have K := hcov.apply_eq I hX hY hZ
  have hpair (A B : Π y, TangentSpace I y) :
      (fun y ↦ pseudoInner ℝ (A y) (B y)) =
        fun y ↦ pseudoInner ℝ (mfderivAlong I J ι y (A y)) (mfderivAlong I J ι y (B y)) :=
    funext fun y ↦ (h.inner_mfderivAlong y _ _).symm
  have hd (A B C : Π y, TangentSpace I y) (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
      mvfderiv I (fun y ↦ pseudoInner ℝ (A y) (B y)) x (C x) =
        pseudoInner ℝ (covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (A y)) x (C x))
          (mfderivAlong I J ι x (B x)) +
        pseudoInner ℝ (mfderivAlong I J ι x (A x))
          (covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (B y)) x (C x)) := by
    rw [hpair]
    exact hD.mvfderiv_inner_eq C (h.mdifferentiableAt_mfderivAlong hA)
      (h.mdifferentiableAt_mfderivAlong hB)
  have hb (A B C : Π y, TangentSpace I y) (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
      pseudoInner ℝ (C x) (mlieBracket I A B x) =
        pseudoInner ℝ (mfderivAlong I J ι x (C x))
          (covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (B y)) x (A x) -
            covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (A y)) x (B x)) := by
    have hs : covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (B y)) x (A x) -
        covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (A y)) x (B x) =
        mfderivAlong I J ι x (mlieBracket I A B x) :=
      covN.pullback_mfderivAlong_sub hcovN.torsion h.toContMDiffMap hι hA hB
    rw [← h.inner_mfderivAlong, hs]
  simp only at K
  rw [hd Y Z X hY hZ, hd Z X Y hZ hX, hd X Y Z hX hY, hb X Z Y hX hZ, hb Y X Z hY hX,
    hb Z Y X hZ hY, hXx, hZx] at K
  rw [K]
  simp only [pseudoInner_sub_right]
  set a := mfderivAlong I J ι x u
  set b := mfderivAlong I J ι x (Y x)
  set c := mfderivAlong I J ι x v
  set DYZ := covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (Z y)) x (Y x)
  set DZX := covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (X y)) x v
  set DXY := covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (Y y)) x u
  rw [real_pseudoInner_comm a DYZ, real_pseudoInner_comm b DZX,
    real_pseudoInner_comm DXY c]
  ring

/-- The tangential part of the induced derivative is the Levi-Civita connection of `M`
(O'Neill, Lemma 4.3): `D_u Y = tan D̄_u (dι Y)`, read through the adjoint of `dι`. -/
lemma adjoint_pullback_apply (h : IsIsometricImmersion I J 2 ι)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hcov : cov.IsPseudoLeviCivitaConnection)
    {Y : Π y, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    PseudoInnerProductSpace.adjoint (mfderivAlong I J ι x)
        (covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (Y y)) x u) = cov Y x u := by
  refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun v ↦ ?_)
  rw [pseudoInner_sub_left, PseudoInnerProductSpace.inner_adjoint_left,
    h.inner_apply_eq_inner_pullback hcovN hcov hY, sub_self]

/-- The **Gauss formula** (O'Neill, after Lemma 4.4): the induced derivative of a pushforward splits
into its tangential part, the pushforward of the Levi-Civita derivative of `M`, and its normal
part, the shape tensor: `D̄_u (dι Y) = dι (∇_u Y) + II(u, Y x)`. -/
lemma pullback_mfderivAlong (h : IsIsometricImmersion I J 2 ι)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hcov : cov.IsPseudoLeviCivitaConnection)
    {Y : Π y, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (Y y)) x u =
      mfderivAlong I J ι x (cov Y x u) + h.shapeTensor covN x u (Y x) := by
  rw [h.shapeTensor_apply covN hY, ← h.adjoint_pullback_apply hcovN hcov hY,
    apply_adjoint_add_normalPart]

end ShapeTensor

/-!
## D. The Gauss equation
-/

section GaussEquation

open CovariantDerivative

variable [FiniteDimensional ℝ E'] [T2Space M] [IsManifold I ∞ M] [T2Space N] [IsManifold J ∞ N]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]
  {covN : CovariantDerivative J E' (TangentSpace J : N → Type _)}
  [ContMDiffCovariantDerivative covN 1]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The **Gauss equation** (O'Neill, Theorem 4.5): the curvature of `M` is the tangential
curvature of `N` corrected by the shape tensor,
`⟪R(u, v) w, t⟫ = ⟪R̄(dι u, dι v) dι w, dι t⟫ + ⟪II(u, t), II(v, w)⟫ - ⟪II(u, w), II(v, t)⟫`,
in the curvature convention `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]` (O'Neill's `R_{XY}` is its
negative). -/
lemma inner_curvatureTensor (h : IsIsometricImmersion I J 3 ι)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hcov : cov.IsPseudoLeviCivitaConnection) (x : M)
    (u v w t : TangentSpace I x) :
    pseudoInner ℝ (cov.curvatureTensor x u v w) t =
      pseudoInner ℝ (covN.curvatureTensor (ι x) (mfderiv I J ι x u) (mfderiv I J ι x v)
          (mfderiv I J ι x w)) (mfderiv I J ι x t) +
        pseudoInner ℝ ((h.of_le (by norm_num)).shapeTensor covN x u t)
          ((h.of_le (by norm_num)).shapeTensor covN x v w) -
        pseudoInner ℝ ((h.of_le (by norm_num)).shapeTensor covN x u w)
          ((h.of_le (by norm_num)).shapeTensor covN x v t) := by
  set h2 : IsIsometricImmersion I J 2 ι := h.of_le (by norm_num)
  have hι2 : ContMDiff I J 2 h2.toContMDiffMap := h2.contMDiff
  have : ContMDiffVectorBundle 2 E' (h2.toContMDiffMap *ᵖ (TangentSpace J)) I :=
    ContMDiffVectorBundle.pullback_of_contMDiff hι2
  have : ContMDiffCovariantDerivative (covN.pullback h2.toContMDiffMap) 1 := by
    have : ContMDiffVectorBundle (1 + 1) E' (TangentSpace J : N → Type _) J := by
      norm_num; infer_instance
    have : IsManifold J (1 + 1) N := by norm_num; infer_instance
    exact covN.contMDiffCovariantDerivative_pullback (n := 1) h2.toContMDiffMap
      (h.contMDiff.of_le (by norm_num)) (by norm_num)
  set X : Π y, TangentSpace I y := extend E u
  set Y : Π y, TangentSpace I y := extend E v
  set Z : Π y, TangentSpace I y := extend E w
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hZ : CMDiffAt 2 (T% Z) x := contMDiffAt_extend I E w
  have hZ1 : MDiffAt (T% Z) x := hZ.mdifferentiableAt two_ne_zero
  have hι : ContMDiffAt I J 2 h2.toContMDiffMap x := h2.contMDiff x
  have hιZ : ContMDiffAt I (I.prod 𝓘(ℝ, E')) 2 (fun y ↦ (⟨y, mfderivAlong I J ι y (Z y)⟩ :
      TotalSpace E' (h2.toContMDiffMap *ᵖ (TangentSpace J)))) x :=
    ContMDiffAt.contMDiffAt_mfderiv_section (f := h2.toContMDiffMap) (n := 3) (h.contMDiff x) hZ
      (by norm_num)
  have hZev : ∀ᶠ y in 𝓝 x, MDiffAt (T% Z) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hZ).mono
      fun y hy ↦ hy.mdifferentiableAt two_ne_zero
  -- the second covariant derivative of `M`, paired with a tangent vector
  have key (A B : Π y, TangentSpace I y) (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
      pseudoInner ℝ (cov (fun y ↦ cov Z y (B y)) x (A x)) t =
        pseudoInner ℝ ((covN.pullback h2.toContMDiffMap) (fun y ↦ (covN.pullback h2.toContMDiffMap)
            (fun z ↦ mfderivAlong I J ι z (Z z)) y (B y)) x (A x)) (mfderivAlong I J ι x t) +
          pseudoInner ℝ (h2.shapeTensor covN x (B x) (Z x)) (h2.shapeTensor covN x (A x) t) := by
    have hW : MDiffAt (T% (fun y ↦ cov Z y (B y))) x := cov.mdifferentiableAt_apply hZ hB
    have hDZ := (covN.pullback h2.toContMDiffMap).mdifferentiableAt_apply hιZ hB
    let S : Π y, ((ι : M → N) *ᵖ (TangentSpace J)) y :=
      fun y ↦ h2.shapeTensor covN y (B y) (Z y)
    have hdιW := h2.mdifferentiableAt_mfderivAlong hW
    have hev : ∀ᶠ y in 𝓝 x, mfderivAlong I J ι y (cov Z y (B y)) + S y =
        (covN.pullback h2.toContMDiffMap) (fun z ↦ mfderivAlong I J ι z (Z z)) y (B y) := by
      filter_upwards [hZev] with y hy
      exact (h2.pullback_mfderivAlong hcovN hcov hy (B y)).symm
    have hS : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
        (fun y ↦ (⟨y, S y⟩ : TotalSpace E' (h2.toContMDiffMap *ᵖ (TangentSpace J)))) x := by
      refine (mdifferentiableAt_sub_section hDZ hdιW).congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      exact congrArg (TotalSpace.mk' E' y) (eq_sub_of_add_eq' hy)
    have hsum : (covN.pullback h2.toContMDiffMap)
          (fun y ↦ mfderivAlong I J ι y (cov Z y (B y))) x (A x) +
        (covN.pullback h2.toContMDiffMap) S x (A x) =
        (covN.pullback h2.toContMDiffMap) (fun y ↦ (covN.pullback h2.toContMDiffMap)
          (fun z ↦ mfderivAlong I J ι z (Z z)) y (B y)) x (A x) := by
      rw [← add_apply, ← (covN.pullback h2.toContMDiffMap).isCovariantDerivativeOnUniv.add hdιW hS,
        (covN.pullback h2.toContMDiffMap).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (mdifferentiableAt_add_section hdιW hS) hDZ univ_mem hev]
    have hwein := h2.inner_pullback_normal hcovN.isPseudoMetricCompatible (ξ := S)
      (fun y w ↦ h2.inner_shapeTensor_mfderivAlong covN y (B y) (Z y) w) hS (A x) t
    rw [h2.inner_apply_eq_inner_pullback hcovN hcov hW, eq_sub_of_add_eq hsum,
      pseudoInner_sub_left, hwein]
    ring
  have hbracket := h2.inner_apply_eq_inner_pullback hcovN hcov hZ1 (mlieBracket I X Y x) t
  have hR := (covN.pullback h2.toContMDiffMap).curvatureTensor_apply hX hY hιZ
  have hM := cov.curvatureTensor_apply hX hY hZ
  have hbridge : pseudoInner ℝ ((covN.pullback h2.toContMDiffMap).curvatureTensor x (X x) (Y x)
      (mfderivAlong I J ι x (Z x))) (mfderivAlong I J ι x t) =
      pseudoInner ℝ (covN.curvatureTensor (ι x) (mfderiv I J ι x u) (mfderiv I J ι x v)
        (mfderiv I J ι x w)) (mfderiv I J ι x t) := by
    rw [curvatureTensor_pullback covN h2.toContMDiffMap hι]
    simp only [X, Y, Z, extend_apply_self]
    rfl
  rw [hR, curvature_apply] at hbridge
  rw [← extend_apply_self E u, ← extend_apply_self E v, ← extend_apply_self E w, hM,
    curvature_apply]
  simp only [pseudoInner_sub_left] at hbridge ⊢
  rw [key X Y hX hY, key Y X hY hX, hbracket]
  simp only [X, Y, Z, extend_apply_self] at hbridge ⊢
  rw [real_pseudoInner_comm _ (h2.shapeTensor covN x v w)]
  linarith

end GaussEquation

end IsIsometricImmersion

/-!
## E. Isometric immersions into a pseudo-inner product space
-/

section VectorSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]

attribute [local instance] tangentPseudoInnerProductSpace

omit [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)] in
/-- An isometric immersion into a pseudo-inner product space `W`, with its constant metric,
read in `W`: `⟪dι u, dι v⟫ = ⟪u, v⟫` for the `W`-valued derivative `mvfderiv`. -/
lemma IsIsometricImmersion.inner_mvfderiv {n : ℕ∞ω} {ι : M → W}
    (h : IsIsometricImmersion I 𝓘(ℝ, W) n ι) (x : M) (u v : TangentSpace I x) :
    pseudoInner ℝ (mvfderiv I ι x u) (mvfderiv I ι x v) = pseudoInner ℝ u v :=
  (pseudoInnerSL_apply (𝕜 := ℝ) (E := W) _ _).symm.trans (h.inner_mfderiv x u v)

omit [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)] in
/-- A `C^n` map into a pseudo-inner product space with `⟪dι u, dι v⟫ = ⟪u, v⟫` is an isometric
immersion. -/
lemma IsIsometricImmersion.of_inner_mvfderiv {n : ℕ∞ω} {ι : M → W}
    (hι : ContMDiff I 𝓘(ℝ, W) n ι)
    (h : ∀ x (u v : TangentSpace I x), pseudoInner ℝ (mvfderiv I ι x u) (mvfderiv I ι x v) =
      pseudoInner ℝ u v) :
    IsIsometricImmersion I 𝓘(ℝ, W) n ι :=
  ⟨hι, fun x ↦ isIsometricAt_iff.2 fun u v ↦
    (pseudoInnerSL_apply (𝕜 := ℝ) (E := W) _ _).trans (h x u v)⟩

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)] in
/-- A linear isometry of a pseudo-inner product space is an isometric immersion of its
constant metric, of every class (O'Neill, Lemma 3.7). -/
lemma isIsometricImmersion_continuousLinearMap {n : ℕ∞ω} {f : W →L[ℝ] W}
    (hf : (pseudoInnerSL (𝕜 := ℝ) (E := W)).toBilinForm.IsOrthogonal f) :
    IsIsometricImmersion 𝓘(ℝ, W) 𝓘(ℝ, W) n
      ((⟨f, f.contMDiff⟩ : C^1⟮𝓘(ℝ, W), W; 𝓘(ℝ, W), W⟯) : W → W) :=
  .of_inner_mvfderiv f.contMDiff fun x u v ↦ by
    rw [mvfderiv_eq_fderiv, f.fderiv]
    exact hf u v

end VectorSpace

end PseudoRiemannian
