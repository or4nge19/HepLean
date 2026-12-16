/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivita
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannianFrame
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Spray

/-!
# Regularity of the pseudo-Riemannian Levi-Civita connection

On a `C^{n+2}` manifold with a `C^{n+1}` metric of any signature, the Levi-Civita connection is
`C^n`, for every `n` including `∞` and `ω`.

## i. Overview

By the Koszul formula its pairings with the vector
fields of a local frame are `C^n`; the inverse metric recovers the vector field, and evaluation on
the frame recovers the section of `Hom(TM, TM)`. Every Levi-Civita connection has the same
regularity, and so does its geodesic spray, with no Hausdorff hypothesis.

**Implementation notes**

The `C¹` metric and the `C²` manifold are separate instance arguments because
`CovariantDerivative.pseudoLeviCivitaConnection` needs them to be stated; the `C^{n+1}` and
`C^{n+2}` hypotheses imply them. The instances
`CovariantDerivative.instContMDiffCovariantDerivativePseudoLeviCivitaConnection`,
`CovariantDerivative.instContMDiffCovariantDerivativePseudoLeviCivitaConnectionOne` and
`CovariantDerivative.instContMDiffCovariantDerivativePseudoLeviCivitaConnectionTwo` provide the
regularity at which curvature and its contracted Bianchi identity are stated: every `C^n`,
`n ≤ ∞`, for smooth data, `C¹` for a `C²` metric on a `C³` manifold, and `C²` for a `C³` metric
on a `C⁴` manifold.

## ii. Key results

* `CovariantDerivative.contMDiffCovariantDerivative_pseudoLeviCivitaConnection`: a `C^{n+1}` metric
  on a `C^{n+2}` manifold has a `C^n` Levi-Civita connection.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.contMDiffCovariantDerivative_of`: regularity
  passes between Levi-Civita connections.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.contMDiff_geodesicSpray`: the geodesic spray is
  `C^n`.

## iii. Table of contents

- A. Regularity of the pseudo-Riemannian Levi-Civita connection

## iv. References

* `Mathlib.Geometry.Manifold.Algebra.Structures`
-/

/-!
## A. Regularity of the pseudo-Riemannian Levi-Civita connection
-/

public section

open Bundle Set VectorField
open scoped Manifold ContDiff Topology

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {m : ℕ∞ω} [IsContMDiffPseudoRiemannianBundle I m E (TangentSpace I : M → Type _)]
  {Y Z : ∀ x : M, TangentSpace I x} {x : M}

/-- The metric pairing of two vector fields `C^m` at `x` is `C^m` at `x`:
`ContMDiffAt.pseudoInner_bundle` for the tangent bundle, whose fibres unification would otherwise
take for those of a trivial bundle. -/
lemma ContMDiffAt.inner_tangentSpace
    (hY : ContMDiffAt I (I.prod 𝓘(ℝ, E)) m (T% Y) x)
    (hZ : ContMDiffAt I (I.prod 𝓘(ℝ, E)) m (T% Z) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) m (fun y ↦ pseudoInner ℝ (Y y) (Z y)) x :=
  ContMDiffAt.pseudoInner_bundle (F := E) (E := TangentSpace I) (b := id) hY hZ

end Pairing

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {n : ℕ∞ω} [IsManifold I (n + 2) M]
  [IsContMDiffPseudoRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _)]

/-- On an open set where `X`, `Y`, `Z` are `C^{n+1}`, the pairing `⟪∇_X Y, Z⟫` is `C^n`, by the
Koszul formula. -/
lemma contMDiffOn_pseudoLeviCivitaConnection_apply_inner {s : Set M} (hs : IsOpen s)
    {X Y Z : ∀ x : M, TangentSpace I x}
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (n + 1) (T% X) s)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (n + 1) (T% Y) s)
    (hZ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (n + 1) (T% Z) s) :
    ContMDiffOn I 𝓘(ℝ, ℝ) n
      (fun x ↦ pseudoInner ℝ (pseudoLeviCivitaConnection I M Y x (X x)) (Z x)) s := by
  have : IsManifold I (n + 1 + 1) M := by
    rw [add_assoc, one_add_one_eq_two]
    infer_instance
  have : IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := n + 1) le_self_add
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  intro x hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hXx := hX.contMDiffAt (hs.mem_nhds hx)
  have hYx := hY.contMDiffAt (hs.mem_nhds hx)
  have hZx := hZ.contMDiffAt (hs.mem_nhds hx)
  have hX' := hXx.of_le (le_self_add : n ≤ n + 1)
  have hY' := hYx.of_le (le_self_add : n ≤ n + 1)
  have hZ' := hZx.of_le (le_self_add : n ≤ n + 1)
  have hbr : ∀ {U V : ∀ x : M, TangentSpace I x},
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) (n + 1) (T% U) x →
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) (n + 1) (T% V) x →
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) n (T% (mlieBracket I U V)) x := by
    intro U V hU hV
    have h := ContMDiffWithinAt.mlieBracketWithin_vectorField (I := I) (U := U) (V := V)
      (s := univ) (m := n) (x := x) (contMDiffWithinAt_univ.2 hU)
      (contMDiffWithinAt_univ.2 hV) uniqueMDiffOn_univ (mem_univ x) (by simp)
    rw [mlieBracketWithin_univ] at h
    exact contMDiffWithinAt_univ.1 h
  have h1 := (hYx.inner_tangentSpace hZx).mvfderiv hX' le_rfl
  have h2 := (hZx.inner_tangentSpace hXx).mvfderiv hY' le_rfl
  have h3 := (hXx.inner_tangentSpace hYx).mvfderiv hZ' le_rfl
  have h4 := hY'.inner_tangentSpace (hbr hXx hZx)
  have h5 := hZ'.inner_tangentSpace (hbr hYx hXx)
  have h6 := hX'.inner_tangentSpace (hbr hZx hYx)
  have hK := ((((h1.add h2).sub h3).sub h4).sub h5).add h6
  refine (hK.div_const 2).congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  exact pseudoLeviCivitaConnection_apply_inner I
    ((hX.contMDiffAt (hs.mem_nhds hy)).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (hs.mem_nhds hy)).mdifferentiableAt (by simp))
    ((hZ.contMDiffAt (hs.mem_nhds hy)).mdifferentiableAt (by simp))

/-- A `C^{n+1}` metric has a Levi-Civita connection that is `C^n` on every open set. -/
lemma contMDiffCovariantDerivativeOn_pseudoLeviCivitaConnection {s : Set M} (hs : IsOpen s) :
    ContMDiffCovariantDerivativeOn E n (pseudoLeviCivitaConnection I M).toFun s where
  contMDiff {σ} hσ := by
    have : IsManifold I (n + 1 + 1) M := by
      rw [add_assoc, one_add_one_eq_two]
      infer_instance
    have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
      ContMDiffVectorBundle.of_le (n := n + 1) le_self_add
    have : IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _) :=
      IsContMDiffPseudoRiemannianBundle.of_le (n := n + 1) le_self_add
    intro x hx
    let e := trivializationAt E (TangentSpace I : M → Type _) x
    have ht : IsOpen (s ∩ e.baseSet) := hs.inter e.open_baseSet
    have hconn : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
          (pseudoLeviCivitaConnection I M σ y)) (s ∩ e.baseSet) := by
      refine e.contMDiffOn_hom_section_of_symmL_of_subset ht inter_subset_right _ fun w ↦ ?_
      rw [e.contMDiffOn_section_iff_inner_symmL_of_subset ht inter_subset_right]
      intro w'
      exact contMDiffOn_pseudoLeviCivitaConnection_apply_inner ht
        ((e.contMDiffOn_symmL_const w).mono inter_subset_right)
        (hσ.mono inter_subset_left)
        ((e.contMDiffOn_symmL_const w').mono inter_subset_right)
    exact (hconn.contMDiffAt (ht.mem_nhds
      ⟨hx, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩)).contMDiffWithinAt

variable (I M) in
/-- The Levi-Civita connection of a `C^{n+1}` metric on a `C^{n+2}` manifold is `C^n`, for every
`n` including `∞` and `ω`. -/
lemma contMDiffCovariantDerivative_pseudoLeviCivitaConnection :
    ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) n :=
  ⟨contMDiffCovariantDerivativeOn_pseudoLeviCivitaConnection isOpen_univ⟩

/-- Every Levi-Civita connection of a `C^{n+1}` metric is `C^n` on every open set. -/
lemma IsPseudoLeviCivitaConnection.contMDiffCovariantDerivativeOn
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) {s : Set M} (hs : IsOpen s) :
    ContMDiffCovariantDerivativeOn E n cov.toFun s where
  contMDiff {σ} hσ := by
    have h := (contMDiffCovariantDerivativeOn_pseudoLeviCivitaConnection hs).contMDiff hσ
    refine h.congr fun x hx ↦ ?_
    congr 1
    ext v
    exact hcov.uniqueness I (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I)
      ((hσ.contMDiffAt (hs.mem_nhds hx)).mdifferentiableAt (by simp)) v

/-- Every Levi-Civita connection of a `C^{n+1}` metric on a `C^{n+2}` manifold is `C^n`. -/
lemma IsPseudoLeviCivitaConnection.contMDiffCovariantDerivative
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) : ContMDiffCovariantDerivative cov n :=
  ⟨hcov.contMDiffCovariantDerivativeOn isOpen_univ⟩

/-- The geodesic spray of a Levi-Civita connection is `C^n` on `TM`, for a `C^{n+1}` metric on a
`C^{n+2}` manifold, with no Hausdorff hypothesis. -/
lemma IsPseudoLeviCivitaConnection.contMDiff_geodesicSpray
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) :
    ContMDiff I.tangent I.tangent.tangent n (T% cov.geodesicSpray) := fun v₀ ↦ by
  have : IsManifold I (n + 1 + 1) M := by
    rw [add_assoc, one_add_one_eq_two]
    infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivativeOn E n cov
      (trivializationAt E (TangentSpace I) v₀.proj).baseSet :=
    hcov.contMDiffCovariantDerivativeOn (trivializationAt E (TangentSpace I) v₀.proj).open_baseSet
  exact cov.contMDiffAt_horizontalLift v₀ (U := fun v ↦ v.2) contMDiffAt_id

end CovariantDerivative

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- Regularity passes between Levi-Civita connections, at every order and with no regularity of
the metric beyond `C¹`, since two of them agree on differentiable sections
(`CovariantDerivative.IsPseudoLeviCivitaConnection.uniqueness`). -/
lemma CovariantDerivative.IsPseudoLeviCivitaConnection.contMDiffCovariantDerivative_of {n : ℕ∞ω}
    (hcov : cov.IsPseudoLeviCivitaConnection) (hcov' : cov'.IsPseudoLeviCivitaConnection)
    [hn : ContMDiffCovariantDerivative cov' n] : ContMDiffCovariantDerivative cov n where
  contMDiff := ⟨fun {σ} hσ ↦ (hn.contMDiff.contMDiff hσ).congr fun x hx ↦ by
    congr 1
    ext v
    exact hcov.uniqueness I hcov'
      ((hσ.contMDiffAt (isOpen_univ.mem_nhds hx)).mdifferentiableAt (by simp)) v⟩

end Transfer

section InfiniteRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- A smooth nondegenerate metric has a smooth Levi-Civita connection. -/
lemma CovariantDerivative.contMDiffCovariantDerivative_pseudoLeviCivitaConnection_infty
    [IsManifold I ∞ M]
    [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] :
    ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) ∞ := by
  have h2 : (∞ : ℕ∞ω) + 2 = ∞ := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, ← add_assoc]
    simp
  have : IsManifold I (∞ + 2) M := by rw [h2]; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (∞ + 1) E (TangentSpace I : M → Type _) := by
    rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]
    infer_instance
  exact contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M

/-- The Levi-Civita connection of a smooth metric is `C^n` for every `n ≤ ∞`. -/
instance CovariantDerivative.instContMDiffCovariantDerivativePseudoLeviCivitaConnection {n : ℕ∞ω}
    [ENat.LEInfty n] [IsManifold I ∞ M]
    [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] :
    ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) n := by
  have hle (k : ℕ) : n + k ≤ ∞ := by
    have hn : n ≤ ∞ := ENat.LEInfty.out
    induction n with
    | top => simp at hn
    | coe m => exact_mod_cast le_top
  have : IsManifold I (n + 2) M := IsManifold.of_le (n := ∞) (by exact_mod_cast hle 2)
  have : IsContMDiffPseudoRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _) :=
    .of_le (n := ∞) (by exact_mod_cast hle 1)
  exact contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M

/-- The Levi-Civita connection of a `C²` metric on a `C³` manifold is `C¹`. -/
instance CovariantDerivative.instContMDiffCovariantDerivativePseudoLeviCivitaConnectionOne
    [IsManifold I 3 M] [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)] :
    ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1 := by
  have : IsManifold I (1 + 2) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (1 + 1) E (TangentSpace I : M → Type _) := by
    norm_num; infer_instance
  exact contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M

/-- The Levi-Civita connection of a `C³` metric on a `C⁴` manifold is `C²`: the regularity of the
contracted Bianchi identity. -/
instance CovariantDerivative.instContMDiffCovariantDerivativePseudoLeviCivitaConnectionTwo
    [IsManifold I 4 M] [IsContMDiffPseudoRiemannianBundle I 3 E (TangentSpace I : M → Type _)] :
    ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 2 := by
  have : IsManifold I (2 + 2) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (2 + 1) E (TangentSpace I : M → Type _) := by
    norm_num; infer_instance
  exact contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M

/-- An analytic nondegenerate metric has an analytic Levi-Civita connection. -/
lemma CovariantDerivative.contMDiffCovariantDerivative_pseudoLeviCivitaConnection_analytic
    [IsManifold I ω M]
    [IsContMDiffPseudoRiemannianBundle I ω E (TangentSpace I : M → Type _)] :
    ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) ω := by
  have : IsManifold I (ω + 2) M := by simp; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (ω + 1) E (TangentSpace I : M → Type _) := by
    simp only [WithTop.top_add]
    infer_instance
  exact contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M

end InfiniteRegularity
