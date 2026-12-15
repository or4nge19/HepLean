/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Minkowski
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.ContMDiffMFDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.LieBracket
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivita
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.VectorValued

/-!
# Pullback and induced metrics

A map `φ : M → N` into a pseudo-Riemannian manifold pulls the metric back to the field of
bilinear forms `(φ^* g)_x (u, v) = g (dφ u, dφ v)`.

## i. Overview

It is `C^n` when `φ` is `C^{n+1}` and `g` is
`C^n`, and it is a metric, of some signature, exactly when it is nondegenerate. A pseudo-inner
product space `W` is a pseudo-Riemannian manifold through its constant metric
(`PseudoRiemannian.tangentPseudoInnerProductSpace`), so the metric induced by a map `ι : M → W`
is the same `pullbackForm I 𝓘(ℝ, W) ι`, read in `W` through `mvfderiv` by
`PseudoRiemannian.pullbackForm_vectorSpace_apply`: `⟪dι u, dι v⟫`.

The Levi-Civita connection of an induced metric is the tangential part of the ambient
derivative: `⟪∇_u Y, v⟫ = ⟪D_u (dι Y), dι v⟫` for every Levi-Civita connection, in every
signature and codimension (O'Neill, Lemma 4.3, for a flat ambient space). The proof evaluates the
Koszul formula of `CovariantDerivative.IsPseudoLeviCivitaConnection.apply_eq` in `W`, where the
brackets are commutators of directional derivatives (`VectorField.mvfderiv_mlieBracket`).

* `PseudoRiemannian.pullbackForm I J φ x`: the pullback `(φ^* g)_x` of the metric of `N`.
* `Bundle.ContMDiffPseudoRiemannianMetric.pullback`: the pullback metric, given nondegeneracy.

**Implementation notes**

There is no type of induced metrics. A theorem about an induced metric takes the fibrewise
instance `[∀ x, PseudoInnerProductSpace ℝ (TangentSpace I x)]` together with the defining
hypothesis, an isometric immersion (`PseudoRiemannian.IsIsometricImmersion`) or its pointwise form
`⟪u, v⟫ = ⟪dι u, dι v⟫`; `Bundle.ContMDiffPseudoRiemannianMetric.pullback` provides such an
instance. O'Neill takes a semi-Riemannian submanifold; here `ι` is any map satisfying the pointwise
hypothesis, `C²` at the point.

## ii. Key results

* `PseudoRiemannian.pullbackForm_apply`, `pullbackForm_vectorSpace_apply`: evaluation, and the
  form `⟪dι u, dι v⟫` induced by a map into a pseudo-inner product space.
* `PseudoRiemannian.contMDiff_pullbackForm`: a `C^{n+1}` map pulls a `C^n` metric back to a
  `C^n` field of forms, by evaluating on a local frame twice.
* `Bundle.ContMDiffPseudoRiemannianMetric.inner_pullback`, `inner_pullback_vectorSpace`: the
  pullback metric satisfies `⟪u, v⟫ = ⟪dφ u, dφ v⟫`.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.inner_apply_eq_inner_mvfderiv`: the Levi-Civita
  connection of an induced metric is the tangential part of the ambient derivative
  (O'Neill, Lemma 4.3).

## iii. Table of contents

- A. Pullback and induced forms
- B. Pullback and induced metrics
- C. The Levi-Civita connection of an induced metric

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Lemma 4.3.
-/

open Bundle NormedSpace PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

/-!
## A. Pullback and induced forms
-/

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]

section Defs

variable [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]

@[expose] public section

/-- The _pullback_ of the metric of `N` along `φ`, `(φ^* g)_x (u, v) = g (dφ u, dφ v)`. It is
degenerate where `dφ` is not injective, or where its image is degenerate. -/
noncomputable def pullbackForm (φ : M → N) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ContinuousLinearMap.precomp ℝ (mfderiv I J φ x) ∘L
    ((pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace J (φ x)) :
      TangentSpace J (φ x) →L[ℝ] TangentSpace J (φ x) →L[ℝ] ℝ) ∘L mfderiv I J φ x)

end

end Defs

public section

section Apply

variable [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]

@[simp]
lemma pullbackForm_apply (φ : M → N) (x : M) (u v : TangentSpace I x) :
    pullbackForm I J φ x u v = pseudoInner ℝ (mfderiv I J φ x u) (mfderiv I J φ x v) :=
  pseudoInnerSL_apply _ _

end Apply

section VectorSpace

attribute [local instance] tangentPseudoInnerProductSpace

/-- The metric induced by a map into a pseudo-inner product space is `⟪dι u, dι v⟫`, read in
`W`. -/
lemma pullbackForm_vectorSpace_apply (ι : M → W) (x : M) (u v : TangentSpace I x) :
    pullbackForm I 𝓘(ℝ, W) ι x u v = pseudoInner ℝ (mvfderiv I ι x u) (mvfderiv I ι x v) :=
  pseudoInnerSL_apply (𝕜 := ℝ) (E := W) (mvfderiv I ι x u) (mvfderiv I ι x v)

end VectorSpace

variable [FiniteDimensional ℝ E]

variable {I J} in
/-- Pullbacks of metrics are smooth. A `C^{n+1}` map pulls a `C^n` metric back to a `C^n`
field of bilinear forms. Evaluating twice on a local frame reduces this to the pairing of the
pushed-forward frame fields, which are `C^n` sections along `φ`. -/
lemma contMDiff_pullbackForm {n : ℕ∞ω} [IsManifold I 1 M] [IsManifold I (n + 1) M]
    [IsManifold J 1 N] [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
    [IsContMDiffPseudoRiemannianBundle J n E' (TangentSpace J : N → Type _)]
    {φ : M → N} (hφ : ContMDiff I J (n + 1) φ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (pullbackForm I J φ x)) := by
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro x₀
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ x₀
  have hpush (w : E) : ContMDiffOn I (J.prod 𝓘(ℝ, E')) n
      (fun x ↦ (⟨φ x, mfderiv I J φ x (e.symmL ℝ x w)⟩ : TangentBundle J N)) e.baseSet := by
    intro x hx
    have hσ := ((e.contMDiffOn_symmL_const (I := I) (n := n) w) x hx).contMDiffAt
      (e.open_baseSet.mem_nhds hx)
    have hT := (hφ x).contMDiffAt_tangentMap (m := n)
      (X := (⟨x, e.symmL ℝ x w⟩ : TangentBundle I M)) le_rfl
    exact (hT.comp x hσ).contMDiffWithinAt
  refine (e.contMDiffOn_hom_section_of_symmL_of_subset e.open_baseSet subset_rfl _
    fun w ↦ ?_).contMDiffAt (e.open_baseSet.mem_nhds hx₀)
  refine e.contMDiffOn_hom_section_of_symmL_of_subset (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ)
    e.open_baseSet subset_rfl _ fun w' x hx ↦ ?_
  rw [contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_id, ?_⟩
  simp only [pullbackForm_apply]
  exact (hpush w x hx).pseudoInner_bundle (hpush w' x hx)

end

end PseudoRiemannian

/-!
## B. Pullback and induced metrics
-/

namespace Bundle.ContMDiffPseudoRiemannianMetric

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {n : ℕ∞ω} [IsManifold I (n + 1) M]

@[expose] public section

/-- The _pullback metric_ along a `C^{n+1}` map whose pullback form is nondegenerate. -/
noncomputable def pullback [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
    [IsContMDiffPseudoRiemannianBundle J n E' (TangentSpace J : N → Type _)]
    (φ : M → N) (hφ : ContMDiff I J (n + 1) φ)
    (hnd : ∀ x (v : TangentSpace I x), (∀ w, pullbackForm I J φ x v w = 0) → v = 0) :
    PseudoRiemannianMetric I n M where
  pseudoInner := pullbackForm I J φ
  symm x v w := by simp only [pullbackForm_apply, real_pseudoInner_comm]
  nondegenerate := hnd
  contMDiff := contMDiff_pullbackForm hφ

end

public section

/-- The pullback metric satisfies its defining hypothesis. -/
lemma inner_pullback [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
    [IsContMDiffPseudoRiemannianBundle J n E' (TangentSpace J : N → Type _)]
    {φ : M → N} (hφ : ContMDiff I J (n + 1) φ)
    (hnd : ∀ x (v : TangentSpace I x), (∀ w, pullbackForm I J φ x v w = 0) → v = 0)
    (x : M) (u v : TangentSpace I x) :
    letI := (pullback φ hφ hnd).toPseudoInnerProductSpace
    pseudoInner ℝ u v = pseudoInner ℝ (mfderiv I J φ x u) (mfderiv I J φ x v) :=
  pullbackForm_apply I J φ x u v

section VectorSpace

attribute [local instance] tangentPseudoInnerProductSpace

/-- The metric induced by a map into a pseudo-inner product space satisfies its defining
hypothesis `⟪u, v⟫ = ⟪dι u, dι v⟫`, read in `W`. -/
lemma inner_pullback_vectorSpace {ι : M → W} (hι : ContMDiff I 𝓘(ℝ, W) (n + 1) ι)
    (hnd : ∀ x (v : TangentSpace I x), (∀ w, pullbackForm I 𝓘(ℝ, W) ι x v w = 0) → v = 0)
    (x : M) (u v : TangentSpace I x) :
    letI := (pullback ι hι hnd).toPseudoInnerProductSpace
    pseudoInner ℝ u v = pseudoInner ℝ (mvfderiv I ι x u) (mvfderiv I ι x v) :=
  pullbackForm_vectorSpace_apply I ι x u v

end VectorSpace

end

end Bundle.ContMDiffPseudoRiemannianMetric

/-!
## C. The Levi-Civita connection of an induced metric
-/

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

open FiberBundle VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {ι : M → W} {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

public section

/-- The Levi-Civita connection of an induced metric is the tangential part of the ambient
derivative: `⟪∇_u Y, v⟫ = ⟪D_u (dι Y), dι v⟫` whenever the metric is `⟪dι ·, dι ·⟫`. This holds
in every signature and codimension, and needs `ι` to be `C²` at the point only. The Koszul
formula is evaluated in `W`, where Lie brackets are commutators of directional derivatives. -/
lemma inner_apply_eq_inner_mvfderiv (hcov : cov.IsPseudoLeviCivitaConnection)
    (hg : ∀ y (u v : TangentSpace I y),
      pseudoInner ℝ u v = pseudoInner ℝ (mvfderiv I ι y u) (mvfderiv I ι y v))
    {x : M} (hι : ContMDiffAt I 𝓘(ℝ, W) 2 ι x) {Y : Π y, TangentSpace I y}
    (hY : MDiffAt (T% Y) x) (u v : TangentSpace I x) :
    pseudoInner ℝ (cov Y x u) v =
      pseudoInner ℝ (mvfderiv I (fun y ↦ mvfderiv I ι y (Y y)) x u) (mvfderiv I ι x v) := by
  set X : Π y, TangentSpace I y := extend E u
  set Z : Π y, TangentSpace I y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E v
  have hXx : X x = u := extend_apply_self _ u
  have hZx : Z x = v := extend_apply_self _ v
  have K := hcov.apply_eq I hX hY hZ
  have hpair (A B : Π y, TangentSpace I y) :
      (fun y ↦ pseudoInner ℝ (A y) (B y)) =
        fun y ↦ pseudoInner ℝ (mvfderiv I ι y (A y)) (mvfderiv I ι y (B y)) :=
    funext fun y ↦ hg y _ _
  have hd (A B C : Π y, TangentSpace I y) (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
      mvfderiv I (fun y ↦ pseudoInner ℝ (A y) (B y)) x (C x) =
        pseudoInner ℝ (mvfderiv I (fun y ↦ mvfderiv I ι y (A y)) x (C x)) (mvfderiv I ι x (B x)) +
        pseudoInner ℝ (mvfderiv I ι x (A x))
            (mvfderiv I (fun y ↦ mvfderiv I ι y (B y)) x (C x)) := by
    rw [hpair]
    exact mvfderiv_inner_apply (hι.mdifferentiableAt_mvfderiv hA)
      (hι.mdifferentiableAt_mvfderiv hB) _
  have hb (A B C : Π y, TangentSpace I y) (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
      pseudoInner ℝ (C x) (mlieBracket I A B x) =
        pseudoInner ℝ (mvfderiv I ι x (C x)) (mvfderiv I (fun y ↦ mvfderiv I ι y (B y)) x (A x) -
          mvfderiv I (fun y ↦ mvfderiv I ι y (A y)) x (B x)) := by
    rw [hg, mvfderiv_mlieBracket hι hA hB]
  simp only at K
  rw [hd Y Z X hY hZ, hd Z X Y hZ hX, hd X Y Z hX hY, hb X Z Y hX hZ, hb Y X Z hY hX,
    hb Z Y X hZ hY, hXx, hZx] at K
  rw [K]
  simp only [pseudoInner_sub_right]
  set a := mvfderiv I ι x u
  set b := mvfderiv I ι x (Y x)
  set c := mvfderiv I ι x v
  set DYZ := mvfderiv I (fun y ↦ mvfderiv I ι y (Z y)) x (Y x)
  set DZX := mvfderiv I (fun y ↦ mvfderiv I ι y (X y)) x v
  set DXY := mvfderiv I (fun y ↦ mvfderiv I ι y (Y y)) x u
  rw [real_pseudoInner_comm a DYZ, real_pseudoInner_comm b DZX,
    real_pseudoInner_comm DXY c]
  ring

end

end CovariantDerivative.IsPseudoLeviCivitaConnection
