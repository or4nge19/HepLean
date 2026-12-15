/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Pullback
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LocalConnectionFormSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.VectorValued

/-!
# The pullback connection within a set

Let `∇` be a connection on a vector bundle `V → M`, `f : N → M` any map and `u ⊆ N` any set.

## i. Overview

A
section of `V` along `f` is a dependent function `σ : Π y, V (f y)` (O'Neill's vector field on a
map, Definition 1.47, for `V = TM`). Its covariant derivative within `u` at `x`, in the direction
`a ∈ T_x N`, reads `σ` in the trivialization of `V` at `f x`: the derivative within `u` of the
coordinates of `σ`, plus `∇` of the section through `σ x` constant in that trivialization, in the
direction `df_u a`. This is one operator for curves (`N = 𝕜`), two-parameter maps (`N = ℝ × ℝ`,
`u` a rectangle with corners, O'Neill 4.44) and maps.

Its definition needs no rank, regularity or openness hypothesis. It is local, additive and
satisfies the Leibniz rule on sections differentiable within `u`, with no smoothness of the
bundle. On a finite-rank `C¹` bundle it satisfies the chain rule `D (τ ∘ f) = ∇τ ∘ df_u`, and
these three laws characterize it: any operator satisfying them agrees with it on sections
differentiable within `u` (O'Neill's characterization of the induced connection, Proposition
3.18). So the trivialization in the definition is a means of computation: every trivialization of
the atlas computes the same operator, and on a neighbourhood of `x` it is the pullback connection
`cov.pullback f`.

* `CovariantDerivative.pullbackWithin`: the covariant derivative within `u` of sections along a
  map.

**Implementation notes**

The rules that compare derivatives of different maps (additivity, Leibniz, chain rule, chart
independence) assume `UniqueMDiffWithinAt J u x`. Off it the derivative within `u` is one choice
among the derivatives that agree on the tangent cone of `u`, made separately for each map, so
these identities are not determined by the definitions there: within `ℝ × {0} ⊆ ℝ²` two different
linear maps are derivatives of one function
(`Counterexample.UniqueDiffWithin.not_uniqueMDiffWithinAt_axis` in `tests/Counterexamples`). The
chain rule and chart independence also assume finite rank: they compare `∇` on two sections with
the same value at a point, and Mathlib's `CovariantDerivative` gives that comparison only through
its scalar Leibniz rule and a frame.

The operator beats O'Neill's induced covariant derivative (Proposition 3.18, smooth curves in a
semi-Riemannian manifold) by acting within any parameter set, along any map, on any vector bundle
with any connection: its laws hold within every set of unique differentiability, at the ends of
closed intervals and at corners.

## ii. Key results

* `CovariantDerivative.pullbackWithin_congr_of_eventuallyEq`,
  `CovariantDerivative.pullbackWithin_congr`: locality within `u`.
* `CovariantDerivative.pullbackWithin_add`, `CovariantDerivative.pullbackWithin_smul`: additivity
  and the Leibniz rule within `u`.
* `CovariantDerivative.pullbackWithin_comp`: the chain rule within `u`.
* `CovariantDerivative.pullbackWithin_comp_right`: precomposition with a map, the
  reparametrization rule.
* `CovariantDerivative.pullbackWithin_eq_of_mem_baseSet`: chart independence.
* `CovariantDerivative.eq_pullbackWithin_of_add_of_smul_of_comp`: the covariant derivative within
  `u` is the unique operator satisfying additivity, the Leibniz rule and the chain rule.
* `CovariantDerivative.pullbackWithin_eq_pullback`: on a neighbourhood it is the pullback
  connection.

## iii. Table of contents

- A. Coordinates of sections along a map
- B. The operator
- C. Finite rank: the chain rule and chart independence

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Definition 1.47, Proposition 3.18 and Proposition 4.44.
-/

public section

open Bundle Set Filter NormedSpace
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

/-!
## A. Coordinates of sections along a map
-/

namespace Bundle.Trivialization

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- The section with constant coordinates `c` in the trivialization at `b₀` is differentiable at
`b₀`, with no smoothness of the bundle. -/
lemma mdifferentiableAt_symmL_trivializationAt (b₀ : M) (c : F) :
    MDiffAt (T% (fun b ↦ (trivializationAt F V b₀).symmL 𝕜 b c)) b₀ := by
  refine (mdifferentiableAt_section I _).2
    ((mdifferentiableAt_const (c := c)).congr_of_eventuallyEq ?_)
  filter_upwards [(trivializationAt F V b₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt F V b₀)] with b hb
  rw [← (trivializationAt F V b₀).continuousLinearMapAt_apply_of_mem (R := 𝕜) hb,
    (trivializationAt F V b₀).continuousLinearMapAt_symmL hb]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- Along a map `f`, the coordinates in the trivialization at `f x` of a section differentiable
within `u` at `x` are differentiable within `u` at `x`, with no smoothness of the bundle. -/
lemma mdifferentiableWithinAt_continuousLinearMapAt_trivializationAt {f : N → M}
    {σ : Π y, V (f y)} {u : Set N} {x : N}
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x) :
    MDifferentiableWithinAt J 𝓘(𝕜, F)
      (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y) (σ y)) u x := by
  rw [mdifferentiableWithinAt_totalSpace] at hσ
  have hx := FiberBundle.mem_baseSet_trivializationAt F V (f x)
  refine hσ.2.congr_of_eventuallyEq ?_
    ((trivializationAt F V (f x)).continuousLinearMapAt_apply_of_mem (R := 𝕜) hx (σ x))
  filter_upwards [hσ.1.continuousWithinAt.preimage_mem_nhdsWithin
    ((trivializationAt F V (f x)).open_baseSet.mem_nhds hx)] with y hy
  exact (trivializationAt F V (f x)).continuousLinearMapAt_apply_of_mem (R := 𝕜) hy (σ y)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- Along a map `f`, the coordinates in a trivialization `e` of the atlas of a section
differentiable within `u` at `x` are differentiable within `u` at `x`, for `f x ∈ e.baseSet`. -/
lemma mdifferentiableWithinAt_continuousLinearMapAt [ContMDiffVectorBundle 1 F V I]
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e] {f : N → M}
    {σ : Π y, V (f y)} {u : Set N} {x : N} (hx : f x ∈ e.baseSet)
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x) :
    MDifferentiableWithinAt J 𝓘(𝕜, F) (fun y ↦ e.continuousLinearMapAt 𝕜 (f y) (σ y)) u x := by
  rw [mdifferentiableWithinAt_totalSpace_iff I e _ (e.mem_source.mpr hx)] at hσ
  refine hσ.2.congr_of_eventuallyEq ?_ (e.continuousLinearMapAt_apply_of_mem (R := 𝕜) hx (σ x))
  filter_upwards [hσ.1.continuousWithinAt.preimage_mem_nhdsWithin
    (e.open_baseSet.mem_nhds hx)] with y hy
  exact e.continuousLinearMapAt_apply_of_mem (R := 𝕜) hy (σ y)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- A section along `f` is differentiable within `u` at `x` exactly when `f` is and its
coordinates in the trivialization at `f x` are, with no smoothness of the bundle. -/
lemma mdifferentiableWithinAt_totalSpace_iff_trivializationAt {f : N → M}
    {σ : Π y, V (f y)} {u : Set N} {x : N} :
    MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F)) (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x ↔
      MDifferentiableWithinAt J I f u x ∧ MDifferentiableWithinAt J 𝓘(𝕜, F)
        (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y) (σ y)) u x := by
  have hx := FiberBundle.mem_baseSet_trivializationAt F V (f x)
  refine ⟨fun h ↦ ⟨((mdifferentiableWithinAt_totalSpace I _).1 h).1,
    mdifferentiableWithinAt_continuousLinearMapAt_trivializationAt h⟩, fun h ↦ ?_⟩
  rw [mdifferentiableWithinAt_totalSpace]
  refine ⟨h.1, h.2.congr_of_eventuallyEq ?_
    ((trivializationAt F V (f x)).continuousLinearMapAt_apply_of_mem (R := 𝕜) hx (σ x)).symm⟩
  filter_upwards [h.1.continuousWithinAt.preimage_mem_nhdsWithin
    ((trivializationAt F V (f x)).open_baseSet.mem_nhds hx)] with y hy
  exact ((trivializationAt F V (f x)).continuousLinearMapAt_apply_of_mem (R := 𝕜) hy (σ y)).symm

end Bundle.Trivialization

section SectionsAlong

variable {f : N → M} {u : Set N} {x : N} {σ τ : Π y, V (f y)}

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- Sums of sections along `f` differentiable within `u` at `x` are differentiable there. -/
lemma MDifferentiableWithinAt.add_section_along
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x)
    (hτ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, τ y⟩ : TotalSpace F V)) u x) :
    MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y + τ y⟩ : TotalSpace F V)) u x := by
  rw [Bundle.Trivialization.mdifferentiableWithinAt_totalSpace_iff_trivializationAt] at hσ hτ ⊢
  exact ⟨hσ.1, (hσ.2.add hτ.2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp only [Pi.add_apply, map_add])
    (by simp only [Pi.add_apply, map_add])⟩

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- Differences of sections along `f` differentiable within `u` at `x` are differentiable
there. -/
lemma MDifferentiableWithinAt.sub_section_along
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x)
    (hτ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, τ y⟩ : TotalSpace F V)) u x) :
    MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y - τ y⟩ : TotalSpace F V)) u x := by
  rw [Bundle.Trivialization.mdifferentiableWithinAt_totalSpace_iff_trivializationAt] at hσ hτ ⊢
  exact ⟨hσ.1, (hσ.2.sub hτ.2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp only [Pi.sub_apply, map_sub])
    (by simp only [Pi.sub_apply, map_sub])⟩

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- The negative of a section along `f` differentiable within `u` at `x` is differentiable
there. -/
lemma MDifferentiableWithinAt.neg_section_along
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x) :
    MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, -σ y⟩ : TotalSpace F V)) u x := by
  rw [Bundle.Trivialization.mdifferentiableWithinAt_totalSpace_iff_trivializationAt] at hσ ⊢
  exact ⟨hσ.1, hσ.2.neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp only [Pi.neg_apply, map_neg])
    (by simp only [Pi.neg_apply, map_neg])⟩

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- A section along `f` differentiable within `u` at `x`, multiplied by a function
differentiable within `u` at `x`, is differentiable there. -/
lemma MDifferentiableWithinAt.smul_section_along {g : N → 𝕜}
    (hg : MDifferentiableWithinAt J 𝓘(𝕜) g u x)
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x) :
    MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, g y • σ y⟩ : TotalSpace F V)) u x := by
  rw [Bundle.Trivialization.mdifferentiableWithinAt_totalSpace_iff_trivializationAt] at hσ ⊢
  exact ⟨hσ.1, (hg.smul hσ.2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp only [map_smul])
    (by simp only [map_smul])⟩

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- Finite sums of sections along `f` differentiable within `u` at `x` are differentiable
there. -/
lemma MDifferentiableWithinAt.sum_section_along {ι : Type*} {s : Finset ι}
    {σ : ι → Π y, V (f y)} (hf : MDifferentiableWithinAt J I f u x)
    (hσ : ∀ i ∈ s, MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ i y⟩ : TotalSpace F V)) u x) :
    MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, (∑ i ∈ s, σ i) y⟩ : TotalSpace F V)) u x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Pi.zero_apply]
    rw [Bundle.Trivialization.mdifferentiableWithinAt_totalSpace_iff_trivializationAt]
    exact ⟨hf, by simpa only [map_zero] using mdifferentiableWithinAt_const (c := (0 : F))⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Pi.add_apply]
    exact (hσ i (Finset.mem_insert_self i s)).add_section_along
      (ih fun j hj ↦ hσ j (Finset.mem_insert_of_mem hj))

end SectionsAlong

namespace CovariantDerivative

/-!
## B. The operator
-/

variable (J) in
/-- **The pullback connection within a set.** For `f : N → M`, `u ⊆ N` and a section `σ` of `V`
along `f`, `D_a σ` at `x` in the direction `a ∈ T_x N`: the derivative within `u` of the
coordinates of `σ` in the trivialization at `f x`, plus `∇` of the section through `σ x` constant
in that trivialization, in the direction `df_u a`. -/
@[expose] noncomputable def pullbackWithin (cov : CovariantDerivative I F V) (f : N → M)
    (u : Set N) (σ : Π x : N, V (f x)) (x : N) : TangentSpace J x →L[𝕜] V (f x) :=
  (trivializationAt F V (f x)).symmL 𝕜 (f x) ∘L
      mvfderivWithin J (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y) (σ y))
        u x +
    cov (fun y ↦ (trivializationAt F V (f x)).symmL 𝕜 y
        ((trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f x) (σ x))) (f x) ∘L
      mfderivWithin J I f u x

variable (cov : CovariantDerivative I F V) {f : N → M} {u : Set N} {x : N}

/-- The covariant derivative within `u` depends only on the germ of the section within `u` and its
value at the point. -/
lemma pullbackWithin_congr_of_eventuallyEq {σ σ' : Π y, V (f y)}
    (h : ∀ᶠ y in 𝓝[u] x, σ y = σ' y) (hx : σ x = σ' x) :
    cov.pullbackWithin J f u σ x = cov.pullbackWithin J f u σ' x := by
  have hd : mvfderivWithin J (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜
        (f y) (σ y)) u x =
      mvfderivWithin J (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜
        (f y) (σ' y)) u x :=
    Filter.EventuallyEq.mvfderivWithin_eq (h.mono fun y hy ↦ by simp only [hy])
      (by simp only [hx])
  unfold pullbackWithin
  rw [hd, hx]

lemma pullbackWithin_congr_of_eventuallyEq_of_mem {σ σ' : Π y, V (f y)}
    (h : ∀ᶠ y in 𝓝[u] x, σ y = σ' y) (hx : x ∈ u) :
    cov.pullbackWithin J f u σ x = cov.pullbackWithin J f u σ' x :=
  cov.pullbackWithin_congr_of_eventuallyEq h (mem_of_mem_nhdsWithin hx h :)

/-- The covariant derivative within `u` depends only on the section on `u` and its value at the
point. -/
lemma pullbackWithin_congr {σ σ' : Π y, V (f y)} (h : ∀ y ∈ u, σ y = σ' y)
    (hx : σ x = σ' x) : cov.pullbackWithin J f u σ x = cov.pullbackWithin J f u σ' x :=
  cov.pullbackWithin_congr_of_eventuallyEq (eventually_mem_nhdsWithin.mono h) hx

lemma pullbackWithin_congr_of_mem {σ σ' : Π y, V (f y)} (h : ∀ y ∈ u, σ y = σ' y)
    (hx : x ∈ u) : cov.pullbackWithin J f u σ x = cov.pullbackWithin J f u σ' x :=
  cov.pullbackWithin_congr h (h x hx)

@[simp] lemma pullbackWithin_zero : cov.pullbackWithin J f u 0 x = 0 := by
  have h0 : cov (fun y : M ↦ (0 : V y)) = 0 := cov.zero
  unfold pullbackWithin
  simp only [Pi.zero_apply, map_zero, mvfderivWithin_const, h0,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero]

/-- The covariant derivative within `u` is additive on sections differentiable within `u`. -/
lemma pullbackWithin_add {σ τ : Π y, V (f y)} (hu : UniqueMDiffWithinAt J u x)
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x)
    (hτ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, τ y⟩ : TotalSpace F V)) u x) :
    cov.pullbackWithin J f u (σ + τ) x =
      cov.pullbackWithin J f u σ x + cov.pullbackWithin J f u τ x := by
  have hφ :=
    Bundle.Trivialization.mdifferentiableWithinAt_continuousLinearMapAt_trivializationAt hσ
  have hψ :=
    Bundle.Trivialization.mdifferentiableWithinAt_continuousLinearMapAt_trivializationAt hτ
  have hc := Bundle.Trivialization.mdifferentiableAt_symmL_trivializationAt (I := I) (V := V)
    (𝕜 := 𝕜) (f x) ((trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f x) (σ x))
  have hc' := Bundle.Trivialization.mdifferentiableAt_symmL_trivializationAt (I := I) (V := V)
    (𝕜 := 𝕜) (f x) ((trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f x) (τ x))
  have hcoord : (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y)
      ((σ + τ) y)) = (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y) (σ y)) +
        fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y) (τ y) := by
    funext y
    simp
  have hconst : (fun y ↦ (trivializationAt F V (f x)).symmL 𝕜 y
      ((trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f x) ((σ + τ) x))) =
      (fun y ↦ (trivializationAt F V (f x)).symmL 𝕜 y
        ((trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f x) (σ x))) +
      fun y ↦ (trivializationAt F V (f x)).symmL 𝕜 y
        ((trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f x) (τ x)) := by
    funext y
    simp
  unfold pullbackWithin
  rw [hcoord, mvfderivWithin_add hφ hψ hu, hconst, cov.isCovariantDerivativeOnUniv.add hc hc']
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
  abel

/-- **The Leibniz rule within `u`**: a scalar coefficient contributes its derivative within
`u`. -/
lemma pullbackWithin_smul {σ : Π y, V (f y)} {g : N → 𝕜} (hu : UniqueMDiffWithinAt J u x)
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x)
    (hg : MDifferentiableWithinAt J 𝓘(𝕜) g u x) :
    cov.pullbackWithin J f u (fun y ↦ g y • σ y) x =
      g x • cov.pullbackWithin J f u σ x + (mvfderivWithin J g u x).smulRight (σ x) := by
  have hφ :=
    Bundle.Trivialization.mdifferentiableWithinAt_continuousLinearMapAt_trivializationAt hσ
  have hc := Bundle.Trivialization.mdifferentiableAt_symmL_trivializationAt (I := I) (V := V)
    (𝕜 := 𝕜) (f x) ((trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f x) (σ x))
  have hcoord : (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y)
      (g y • σ y)) =
        g • fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y) (σ y) := by
    funext y
    simp
  have hconst : (fun y ↦ (trivializationAt F V (f x)).symmL 𝕜 y
      ((trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f x) (g x • σ x))) =
      g x • fun y ↦ (trivializationAt F V (f x)).symmL 𝕜 y
        ((trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f x) (σ x)) := by
    funext y
    simp
  unfold pullbackWithin
  rw [hcoord, mvfderivWithin_smul hg hφ hu, hconst,
    cov.isCovariantDerivativeOnUniv.smul_const (g x) hc]
  ext a
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    (trivializationAt F V (f x)).symmL_continuousLinearMapAt
      (FiberBundle.mem_baseSet_trivializationAt F V (f x)), smul_add]
  abel

/-- Constant scalars commute with the covariant derivative within `u`. -/
lemma pullbackWithin_const_smul {σ : Π y, V (f y)} (c : 𝕜) (hu : UniqueMDiffWithinAt J u x)
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x) :
    cov.pullbackWithin J f u (fun y ↦ c • σ y) x = c • cov.pullbackWithin J f u σ x := by
  rw [cov.pullbackWithin_smul (g := fun _ ↦ c) hu hσ mdifferentiableWithinAt_const,
    mvfderivWithin_const, ContinuousLinearMap.zero_smulRight, add_zero]

/-- Shrinking `u` to a set of unique differentiability at `x` does not change the covariant
derivative of a section differentiable within the larger set. -/
lemma pullbackWithin_subset {u' : Set N} {σ : Π y, V (f y)} (huu' : u ⊆ u')
    (hu : UniqueMDiffWithinAt J u x)
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u' x) :
    cov.pullbackWithin J f u σ x = cov.pullbackWithin J f u' σ x := by
  have hφ :=
    Bundle.Trivialization.mdifferentiableWithinAt_continuousLinearMapAt_trivializationAt hσ
  have hf : MDifferentiableWithinAt J I f u' x :=
    ((mdifferentiableWithinAt_totalSpace I _).1 hσ).1
  unfold pullbackWithin
  simp only [mvfderivWithin, mfderivWithin_subset huu' hu hφ, mfderivWithin_subset huu' hu hf]

/-- The covariant derivative within `u` commutes with negation; no differentiability of the
section is needed. -/
lemma pullbackWithin_neg (σ : Π y, V (f y)) (hu : UniqueMDiffWithinAt J u x) :
    cov.pullbackWithin J f u (-σ) x = -cov.pullbackWithin J f u σ x := by
  have hc := Bundle.Trivialization.mdifferentiableAt_symmL_trivializationAt (I := I) (V := V)
    (𝕜 := 𝕜) (f x) ((trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f x) (σ x))
  have hcoord : (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y) ((-σ) y)) =
      -fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y) (σ y) := by
    funext y
    simp
  have hconst : (fun y ↦ (trivializationAt F V (f x)).symmL 𝕜 y
      ((trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f x) ((-σ) x))) =
      (-1 : 𝕜) • fun y ↦ (trivializationAt F V (f x)).symmL 𝕜 y
        ((trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f x) (σ x)) := by
    funext y
    simp
  unfold pullbackWithin
  rw [hcoord, mvfderivWithin_neg hu, hconst, cov.isCovariantDerivativeOnUniv.smul_const (-1) hc]
  simp only [ContinuousLinearMap.comp_neg, neg_smul, one_smul, ContinuousLinearMap.neg_comp,
    neg_add]

/-- The covariant derivative within `u` is subtractive on sections differentiable within `u`. -/
lemma pullbackWithin_sub {σ τ : Π y, V (f y)} (hu : UniqueMDiffWithinAt J u x)
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x)
    (hτ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, τ y⟩ : TotalSpace F V)) u x) :
    cov.pullbackWithin J f u (σ - τ) x =
      cov.pullbackWithin J f u σ x - cov.pullbackWithin J f u τ x := by
  rw [sub_eq_add_neg, cov.pullbackWithin_add (τ := -τ) hu hσ hτ.neg_section_along,
    cov.pullbackWithin_neg τ hu, sub_eq_add_neg]

/-- The covariant derivative within `u` of a finite sum of sections differentiable within `u` is
the sum of the covariant derivatives. -/
lemma pullbackWithin_sum {ι : Type*} (s : Finset ι) {σ : ι → Π y, V (f y)}
    (hu : UniqueMDiffWithinAt J u x)
    (hσ : ∀ i ∈ s, MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ i y⟩ : TotalSpace F V)) u x) :
    cov.pullbackWithin J f u (∑ i ∈ s, σ i) x = ∑ i ∈ s, cov.pullbackWithin J f u (σ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, pullbackWithin_zero]
  | insert i s hi ih =>
    have hi' := hσ i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
        (fun y ↦ (⟨f y, σ j y⟩ : TotalSpace F V)) u x :=
      fun j hj ↦ hσ j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, cov.pullbackWithin_add hu hi'
      (MDifferentiableWithinAt.sum_section_along
        ((mdifferentiableWithinAt_totalSpace I _).1 hi').1 hs), ih hs]

/-- Adding the point to `u` does not change the covariant derivative within `u` at the point. -/
lemma pullbackWithin_insert (σ : Π y, V (f y)) :
    cov.pullbackWithin J f (insert x u) σ x = cov.pullbackWithin J f u σ x := by
  have h : insert x u =ᶠ[𝓝[{x}ᶜ] x] u :=
    eventually_mem_nhdsWithin.mono fun y hy ↦ (or_iff_right hy : y = x ∨ y ∈ u ↔ y ∈ u)
  unfold pullbackWithin
  simp only [mvfderivWithin, mfderivWithin_congr_set' x h]

/-- Within a neighbourhood of `x`, the covariant derivative within the set is the one within
`univ`. -/
lemma pullbackWithin_of_mem_nhds (σ : Π y, V (f y)) (hu : u ∈ 𝓝 x) :
    cov.pullbackWithin J f u σ x = cov.pullbackWithin J f univ σ x := by
  unfold pullbackWithin
  simp only [mvfderivWithin, mfderivWithin_of_mem_nhds hu, mfderivWithin_univ]

/-- Intersecting `u` with a neighbourhood of `x` does not change the covariant derivative within
it. -/
lemma pullbackWithin_inter (σ : Π y, V (f y)) {w : Set N} (hw : w ∈ 𝓝 x) :
    cov.pullbackWithin J f (u ∩ w) σ x = cov.pullbackWithin J f u σ x := by
  unfold pullbackWithin
  simp only [mvfderivWithin, mfderivWithin_inter hw]

/-- Sets that agree near `x` give the same covariant derivative within them. -/
lemma pullbackWithin_congr_set (σ : Π y, V (f y)) {u' : Set N} (h : u =ᶠ[𝓝 x] u') :
    cov.pullbackWithin J f u σ x = cov.pullbackWithin J f u' σ x := by
  unfold pullbackWithin
  simp only [mvfderivWithin, mfderivWithin_congr_set h]

section CompRight

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

/-- **Precomposition with a map**: along `f ∘ g`, the covariant derivative within `w` of `σ ∘ g`
is the covariant derivative within `u` of `σ` at `g y` composed with the derivative of `g` within
`w`, for `g` mapping `w` into `u`. For curves it is the reparametrization rule. -/
lemma pullbackWithin_comp_right {g : P → N} {w : Set P} {y : P} {σ : Π z, V (f z)}
    (hw : UniqueMDiffWithinAt K w y) (hg : MDifferentiableWithinAt K J g w y)
    (hwu : MapsTo g w u)
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun z ↦ (⟨f z, σ z⟩ : TotalSpace F V)) u (g y)) :
    cov.pullbackWithin K (f ∘ g) w (fun z ↦ σ (g z)) y =
      cov.pullbackWithin J f u σ (g y) ∘L mfderivWithin K J g w y := by
  have hφ :=
    Bundle.Trivialization.mdifferentiableWithinAt_continuousLinearMapAt_trivializationAt hσ
  have hf : MDifferentiableWithinAt J I f u (g y) :=
    ((mdifferentiableWithinAt_totalSpace I _).1 hσ).1
  have hd : mvfderivWithin K (fun z ↦ (trivializationAt F V (f (g y))).continuousLinearMapAt 𝕜
        (f (g z)) (σ (g z))) w y =
      (mvfderivWithin J (fun z ↦ (trivializationAt F V (f (g y))).continuousLinearMapAt 𝕜
        (f z) (σ z)) u (g y)).comp (mfderivWithin K J g w y) :=
    mvfderivWithin_comp y hφ hg hwu hw
  have hm : mfderivWithin K I (f ∘ g) w y =
      (mfderivWithin J I f u (g y)).comp (mfderivWithin K J g w y) :=
    mfderivWithin_comp y hf hg hwu hw
  unfold pullbackWithin
  simp only [Function.comp_apply]
  rw [hd, hm, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc]

end CompRight

/-!
## C. Finite rank: the chain rule and chart independence
-/

section FiniteRank

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I]

/-- At `p`, `∇τ` is the flat derivative of the trivialization at `p` plus `∇` of the section
through `τ p` constant in that trivialization. -/
lemma apply_eq_flatCovariantDerivative_add_apply_symmL {τ : Π p, V p} {p : M}
    (hτ : MDiffAt (T% τ) p) :
    cov τ p = (trivializationAt F V p).flatCovariantDerivative I τ p +
      cov (fun q ↦ (trivializationAt F V p).symmL 𝕜 q
        ((trivializationAt F V p).continuousLinearMapAt 𝕜 p (τ p))) p := by
  have hp := FiberBundle.mem_baseSet_trivializationAt F V p
  have hs := Bundle.Trivialization.mdifferentiableAt_symmL_trivializationAt (I := I) (V := V)
    (𝕜 := 𝕜) p ((trivializationAt F V p).continuousLinearMapAt 𝕜 p (τ p))
  have hcov := cov.isCovariantDerivativeOn (s := {p})
  have hflat :=
    Bundle.Trivialization.isCovariantDerivativeOn_flatCovariantDerivative_trivializationAt
      (I := I) (F := F) (V := V) p
  have h1 := hcov.difference_apply hflat (mem_singleton p) hτ
  have h2 := hcov.difference_apply hflat (mem_singleton p) hs
  rw [(trivializationAt F V p).symmL_continuousLinearMapAt hp,
    (trivializationAt F V p).flatCovariantDerivative_symmL_const _ hp, sub_zero] at h2
  rw [← h2, h1]
  abel

/-- **The chain rule within `u`**: on a section `τ ∘ f` of `V` along `f`, the covariant
derivative within `u` is `∇τ` composed with the derivative of `f` within `u`. -/
lemma pullbackWithin_comp {τ : Π p, V p} (hu : UniqueMDiffWithinAt J u x)
    (hf : MDifferentiableWithinAt J I f u x) (hτ : MDiffAt (T% τ) (f x)) :
    cov.pullbackWithin J f u (fun y ↦ τ (f y)) x = cov τ (f x) ∘L mfderivWithin J I f u x := by
  have hd := Bundle.Trivialization.mdifferentiableAt_continuousLinearMapAt_trivializationAt hτ
  have hcomp : mvfderivWithin J (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜
        (f y) (τ (f y))) u x =
      (mvfderiv I (fun p ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 p (τ p))
        (f x)).comp (mfderivWithin J I f u x) :=
    mvfderiv_comp_mfderivWithin x hd hf hu
  unfold pullbackWithin
  rw [hcomp, cov.apply_eq_flatCovariantDerivative_add_apply_symmL hτ,
    ContinuousLinearMap.add_comp]
  rfl

/-- The covariant derivative within `u` with the local connection form of the trivialization at
`f x`. -/
lemma pullbackWithin_eq_localConnectionForm (σ : Π y, V (f y)) :
    cov.pullbackWithin J f u σ x =
      (trivializationAt F V (f x)).symmL 𝕜 (f x) ∘L
          mvfderivWithin J (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜
            (f y) (σ y)) u x +
        localConnectionForm I (trivializationAt F V (f x)) cov.isCovariantDerivativeOn (f x)
          (σ x) ∘L mfderivWithin J I f u x := by
  have hx := FiberBundle.mem_baseSet_trivializationAt F V (f x)
  unfold pullbackWithin
  rw [← localConnectionForm_symmL I _ cov.isCovariantDerivativeOn hx,
    (trivializationAt F V (f x)).symmL_continuousLinearMapAt hx]

/-- **Chart independence.** Every trivialization of the atlas whose base set contains `f x`
computes the covariant derivative within `u`. -/
lemma pullbackWithin_eq_of_mem_baseSet (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] {σ : Π y, V (f y)} (hx : f x ∈ e.baseSet)
    (hu : UniqueMDiffWithinAt J u x)
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x) :
    cov.pullbackWithin J f u σ x =
      e.symmL 𝕜 (f x) ∘L mvfderivWithin J (fun y ↦ e.continuousLinearMapAt 𝕜 (f y) (σ y)) u x +
        cov (fun y ↦ e.symmL 𝕜 y (e.continuousLinearMapAt 𝕜 (f x) (σ x))) (f x) ∘L
          mfderivWithin J I f u x := by
  have hp₀ := FiberBundle.mem_baseSet_trivializationAt F V (f x)
  have hf : MDifferentiableWithinAt J I f u x :=
    ((mdifferentiableWithinAt_totalSpace I _).1 hσ).1
  have hφ := e.mdifferentiableWithinAt_continuousLinearMapAt hx hσ
  have hs : MDiffAt (T% (fun q ↦ e.symmL 𝕜 q (e.continuousLinearMapAt 𝕜 (f x) (σ x)))) (f x) :=
    ((e.contMDiffOn_symmL_const (I := I) (n := 1) _).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have h1 := cov.apply_eq_flatCovariantDerivative_add_apply_symmL hs
  rw [e.symmL_continuousLinearMapAt hx] at h1
  -- the coordinate change from `e` to the trivialization at `f x`
  let G : M → F →L[𝕜] F :=
    fun q ↦ (e.coordChangeL 𝕜 (trivializationAt F V (f x)) q : F →L[𝕜] F)
  have hG : MDifferentiableAt I 𝓘(𝕜, F →L[𝕜] F) G (f x) :=
    (contMDiffAt_coordChangeL (n := 1) hx hp₀).mdifferentiableAt one_ne_zero
  have hGeq {q : M} (hq : q ∈ e.baseSet ∩ (trivializationAt F V (f x)).baseSet) (v : F) :
      G q v = (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 q (e.symmL 𝕜 q v) := by
    simp only [G, ContinuousLinearEquiv.coe_coe]
    rw [Bundle.Trivialization.coordChangeL_apply e _ hq, e.symmL_apply hq.1,
      (trivializationAt F V (f x)).continuousLinearMapAt_apply_of_mem (R := 𝕜) hq.2]
  have hU : e.baseSet ∩ (trivializationAt F V (f x)).baseSet ∈ 𝓝 (f x) :=
    (e.open_baseSet.inter (trivializationAt F V (f x)).open_baseSet).mem_nhds ⟨hx, hp₀⟩
  -- the flat derivative of the `e`-constant section
  have hflat (w : TangentSpace I (f x)) :
      (trivializationAt F V (f x)).flatCovariantDerivative I
          (fun q ↦ e.symmL 𝕜 q (e.continuousLinearMapAt 𝕜 (f x) (σ x))) (f x) w =
        (trivializationAt F V (f x)).symmL 𝕜 (f x)
          (mvfderiv I G (f x) w (e.continuousLinearMapAt 𝕜 (f x) (σ x))) := by
    have hev : (fun q ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 q
          (e.symmL 𝕜 q (e.continuousLinearMapAt 𝕜 (f x) (σ x)))) =ᶠ[𝓝 (f x)]
        fun q ↦ G q (e.continuousLinearMapAt 𝕜 (f x) (σ x)) := by
      filter_upwards [hU] with q hq
      rw [hGeq hq]
    simp only [Bundle.Trivialization.flatCovariantDerivative, ContinuousLinearMap.comp_apply,
      hev.mvfderiv_eq, mvfderiv_clm_apply_const hG]
  -- the coordinates of `σ` in the two trivializations
  have hev : (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y) (σ y))
      =ᶠ[𝓝[u] x] fun y ↦ G (f y) (e.continuousLinearMapAt 𝕜 (f y) (σ y)) := by
    filter_upwards [hf.continuousWithinAt.preimage_mem_nhdsWithin hU] with y hy
    rw [hGeq hy, e.symmL_continuousLinearMapAt hy.1]
  have hGf : MDifferentiableWithinAt J 𝓘(𝕜, F →L[𝕜] F) (fun y ↦ G (f y)) u x :=
    hG.comp_mdifferentiableWithinAt x hf
  have hdG : mvfderivWithin J (fun y ↦ G (f y)) u x = (mvfderiv I G (f x)).comp
      (mfderivWithin J I f u x) := mvfderiv_comp_mfderivWithin x hG hf hu
  have hd (a : TangentSpace J x) :
      mvfderivWithin J (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y)
          (σ y)) u x a =
        mvfderiv I G (f x) (mfderivWithin J I f u x a) (e.continuousLinearMapAt 𝕜 (f x) (σ x)) +
          G (f x) (mvfderivWithin J (fun y ↦ e.continuousLinearMapAt 𝕜 (f y) (σ y)) u x a) := by
    rw [hev.mvfderivWithin_eq (by rw [hGeq ⟨hx, hp₀⟩, e.symmL_continuousLinearMapAt hx]),
      mvfderivWithin_clm_apply hu hGf hφ, hdG, ContinuousLinearMap.comp_apply]
  have hback (v : F) :
      (trivializationAt F V (f x)).symmL 𝕜 (f x) (G (f x) v) = e.symmL 𝕜 (f x) v := by
    rw [hGeq ⟨hx, hp₀⟩, (trivializationAt F V (f x)).symmL_continuousLinearMapAt hp₀]
  unfold pullbackWithin
  rw [h1]
  ext a
  simp only [add_apply, ContinuousLinearMap.comp_apply, hd, map_add, hback, hflat]
  abel

/-- On a neighbourhood of `x`, the covariant derivative within `u` along a `C¹` map is the pullback
connection. -/
lemma pullbackWithin_eq_pullback (f : C^1⟮J, N; I, M⟯) (hu : u ∈ 𝓝 x)
    (σ : Π x : N, ((f : N → M) *ᵖ V) x) :
    cov.pullbackWithin J f u σ x = cov.pullback f σ x := by
  refine (cov.pullbackWithin_eq_localConnectionForm (J := J) (u := u) (x := x) σ).trans ?_
  rw [pullback_apply, mfderivWithin_of_mem_nhds hu, mvfderivWithin_of_mem_nhds hu]
  congr 1
  ext a
  exact (Pullback.symmL_trivializationAt (𝕜 := 𝕜) f x x _).symm

/-- Within `univ`, the covariant derivative along a `C¹` map is the pullback connection. -/
lemma pullbackWithin_univ (f : C^1⟮J, N; I, M⟯) (σ : Π x : N, ((f : N → M) *ᵖ V) x) :
    cov.pullbackWithin J f univ σ x = cov.pullback f σ x :=
  cov.pullbackWithin_eq_pullback f univ_mem σ

/-- **The pullback connection within a set is characterized by its axioms** (O'Neill,
Proposition 3.18, along any map and within any set). Let `D` assign to each section along `f` a
linear map `T_x N → V (f x)`, additive and satisfying the Leibniz rule on sections differentiable
within `u` at `x`, and equal to `∇τ ∘ df_u` on sections `τ ∘ f` of `V`. Then `D` is the covariant
derivative within `u` on every section differentiable within `u` at `x`; the covariant derivative
within `u` satisfies the three axioms (`pullbackWithin_add`, `pullbackWithin_smul`,
`pullbackWithin_comp`), so it is the unique such operator. -/
lemma eq_pullbackWithin_of_add_of_smul_of_comp
    (D : (Π y, V (f y)) → TangentSpace J x →L[𝕜] V (f x)) (hu : UniqueMDiffWithinAt J u x)
    (hadd : ∀ {σ τ : Π y, V (f y)},
      MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F)) (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x →
      MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F)) (fun y ↦ (⟨f y, τ y⟩ : TotalSpace F V)) u x →
      D (σ + τ) = D σ + D τ)
    (hsmul : ∀ {σ : Π y, V (f y)} {g : N → 𝕜},
      MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F)) (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x →
      MDifferentiableWithinAt J 𝓘(𝕜) g u x →
      D (fun y ↦ g y • σ y) = g x • D σ + (mvfderivWithin J g u x).smulRight (σ x))
    (hcomp : ∀ {τ : Π p, V p}, MDiffAt (T% τ) (f x) →
      D (fun y ↦ τ (f y)) = cov τ (f x) ∘L mfderivWithin J I f u x)
    {σ : Π y, V (f y)}
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x) :
    D σ = cov.pullbackWithin J f u σ x := by
  classical
  have hf : MDifferentiableWithinAt J I f u x :=
    ((mdifferentiableWithinAt_totalSpace I _).1 hσ).1
  -- the difference of `D` and the covariant derivative within `u` is additive, `C^1`-linear, and
  -- vanishes on pulled-back sections
  have hTadd {ρ ρ' : Π y, V (f y)}
      (hρ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
        (fun y ↦ (⟨f y, ρ y⟩ : TotalSpace F V)) u x)
      (hρ' : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
        (fun y ↦ (⟨f y, ρ' y⟩ : TotalSpace F V)) u x) :
      D (ρ + ρ') - cov.pullbackWithin J f u (ρ + ρ') x =
        (D ρ - cov.pullbackWithin J f u ρ x) + (D ρ' - cov.pullbackWithin J f u ρ' x) := by
    rw [hadd hρ hρ', cov.pullbackWithin_add hu hρ hρ']
    abel
  have hTsmul {ρ : Π y, V (f y)} {g : N → 𝕜}
      (hρ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
        (fun y ↦ (⟨f y, ρ y⟩ : TotalSpace F V)) u x)
      (hg : MDifferentiableWithinAt J 𝓘(𝕜) g u x) :
      D (fun y ↦ g y • ρ y) - cov.pullbackWithin J f u (fun y ↦ g y • ρ y) x =
        g x • (D ρ - cov.pullbackWithin J f u ρ x) := by
    rw [hsmul hρ hg, cov.pullbackWithin_smul hu hρ hg, smul_sub]
    abel
  have hTcomp {τ : Π p, V p} (hτ : MDiffAt (T% τ) (f x)) :
      D (fun y ↦ τ (f y)) - cov.pullbackWithin J f u (fun y ↦ τ (f y)) x = 0 := by
    rw [hcomp hτ, cov.pullbackWithin_comp hu hf hτ, sub_self]
  have hT0 : D (fun _ ↦ 0) - cov.pullbackWithin J f u (fun _ ↦ 0) x = 0 := by
    have h := hTsmul (g := fun _ ↦ (0 : 𝕜)) hσ mdifferentiableWithinAt_const
    simp only [zero_smul] at h
    exact h
  -- locality: a section vanishing near `x` within `u`, and at `x`, is not seen
  have hloc {ρ : Π y, V (f y)}
      (hρ : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
        (fun y ↦ (⟨f y, ρ y⟩ : TotalSpace F V)) u x)
      {W : Set N} (hW : W ∈ 𝓝 x) (hρW : ∀ y ∈ W ∩ insert x u, ρ y = 0) :
      D ρ - cov.pullbackWithin J f u ρ x = 0 := by
    let ψ : N → 𝕜 := fun y ↦ if y ∈ W ∩ insert x u then 1 else 0
    have hxW : x ∈ W ∩ insert x u := ⟨mem_of_mem_nhds hW, mem_insert x u⟩
    have hψx : ψ x = 1 := by simp only [ψ, hxW, ↓reduceIte]
    have hψ : MDifferentiableWithinAt J 𝓘(𝕜) ψ u x := by
      refine (mdifferentiableWithinAt_const (c := (1 : 𝕜))).congr_of_eventuallyEq ?_ hψx
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hW] with y hyu hyW
      have hy : y ∈ W ∩ insert x u := ⟨hyW, mem_insert_of_mem x hyu⟩
      simp only [ψ, hy, ↓reduceIte]
    have hψρ : (fun y ↦ ψ y • ρ y) = fun _ ↦ 0 := by
      funext y
      by_cases hy : y ∈ W ∩ insert x u
      · rw [hρW y hy, smul_zero]
      · simp only [ψ, hy, ↓reduceIte, zero_smul]
    have h := hTsmul hρ hψ
    rw [hψρ, hT0, hψx, one_smul] at h
    exact h.symm
  -- the frame of the trivialization at `f x`
  let b := Module.finBasis 𝕜 F
  let S : Fin (Module.finrank 𝕜 F) → Π p, V p :=
    fun i p ↦ (trivializationAt F V (f x)).symmL 𝕜 p (b i)
  let α : Fin (Module.finrank 𝕜 F) → N → 𝕜 :=
    fun i y ↦ b.coord i ((trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y) (σ y))
  have hS (i) : MDiffAt (T% (S i)) (f x) :=
    Bundle.Trivialization.mdifferentiableAt_symmL_trivializationAt (I := I) (f x) (b i)
  have hSf (i) : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, S i (f y)⟩ : TotalSpace F V)) u x :=
    (hS i).comp_mdifferentiableWithinAt x hf
  have hα (i) : MDifferentiableWithinAt J 𝓘(𝕜) (α i) u x :=
    (LinearMap.toContinuousLinearMap (b.coord i)).differentiableAt.comp_mdifferentiableWithinAt
      (Bundle.Trivialization.mdifferentiableWithinAt_continuousLinearMapAt_trivializationAt hσ)
  -- on the frame expansion, `D` is the covariant derivative within `u`
  have hsum (s : Finset (Fin (Module.finrank 𝕜 F))) :
      MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
        (fun y ↦ (⟨f y, ∑ i ∈ s, α i y • S i (f y)⟩ : TotalSpace F V)) u x ∧
      D (fun y ↦ ∑ i ∈ s, α i y • S i (f y)) -
        cov.pullbackWithin J f u (fun y ↦ ∑ i ∈ s, α i y • S i (f y)) x = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨?_, hT0⟩
      rw [Bundle.Trivialization.mdifferentiableWithinAt_totalSpace_iff_trivializationAt]
      exact ⟨hf, by simpa only [map_zero] using mdifferentiableWithinAt_const (c := (0 : F))⟩
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hA := (hα i).smul_section_along (hSf i)
      refine ⟨hA.add_section_along ih.1, ?_⟩
      have hTA : D (fun y ↦ α i y • S i (f y)) -
          cov.pullbackWithin J f u (fun y ↦ α i y • S i (f y)) x = 0 := by
        rw [hTsmul (hSf i) (hα i), hTcomp (hS i), smul_zero]
      exact (hTadd hA ih.1).trans (by rw [hTA, ih.2, add_zero])
  -- the expansion agrees with `σ` near `x` within `u`
  have hexp {y : N} (hy : f y ∈ (trivializationAt F V (f x)).baseSet) :
      ∑ i, α i y • S i (f y) = σ y := by
    calc ∑ i, α i y • S i (f y) =
        (trivializationAt F V (f x)).symmL 𝕜 (f y) (∑ i, α i y • b i) := by
          simp only [S, map_sum, map_smul]
      _ = (trivializationAt F V (f x)).symmL 𝕜 (f y)
          ((trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y) (σ y)) := by
          simp only [α, Module.Basis.coord_apply, Module.Basis.sum_repr]
      _ = σ y := (trivializationAt F V (f x)).symmL_continuousLinearMapAt hy _
  obtain ⟨W, hW, hWu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((continuousWithinAt_insert_self.2 hf.continuousWithinAt).preimage_mem_nhdsWithin
      ((trivializationAt F V (f x)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt F V (f x))))
  have hρ := hσ.sub_section_along (hsum Finset.univ).1
  have hρ0 := hloc hρ hW fun y hy ↦ sub_eq_zero.2 (hexp (hWu hy)).symm
  have hsplit : σ = (fun y ↦ ∑ i, α i y • S i (f y)) + fun y ↦ σ y - ∑ i, α i y • S i (f y) := by
    funext y
    simp only [Pi.add_apply]
    abel
  have h := hTadd (hsum Finset.univ).1 hρ
  rw [← hsplit, (hsum Finset.univ).2, hρ0, add_zero] at h
  exact sub_eq_zero.1 h

end FiniteRank

end CovariantDerivative
