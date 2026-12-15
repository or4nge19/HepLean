/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoSum
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Diffeomorph.Group
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.InverseFunctionTheorem

/-!
# Isometries of pseudo-Riemannian manifolds

A map `f : M → N` between manifolds whose tangent spaces carry pseudo-inner products is
*isometric at `x`* when its differential preserves them, `⟪df u, df w⟫ = ⟪u, w⟫` (O'Neill,
Definition 3.6, pointwise).

## i. Overview

This one predicate builds the isometry notions of O'Neill, each
with a regularity parameter `n`:

* a **local isometry at `x`** is `C^n` at `x`, isometric near `x`, with invertible differential
  at `x` (O'Neill, Definition 3.60, as a germ);
* a **local isometry** is one at every point;
* an **isometric immersion** is `C^n` and isometric everywhere (O'Neill, Definition 4.42);
* an **isometry** is a `C^n` diffeomorphism that is isometric everywhere (O'Neill,
  Definition 3.6).

The isometries of `M` form a subgroup of the group of `C^n` diffeomorphisms
(`Diffeomorph.instGroup`), the **isometry group** `PseudoRiemannian.isometryGroup I M n`.

No regularity, signature or dimension is asked of the metrics: these are definitions about one
differential at a time. Equal finite dimension turns isometric differentials into invertible ones
(`PseudoRiemannian.IsIsometricAt.isInvertible_mfderiv`), which is how local isometries arise
(`PseudoRiemannian.isLocalIsometryAt_of_finrank_eq`); it cannot be dropped, since the inclusion
`t ↦ (t, 0)` has no surjective differential (`Counterexample.Isometry.inl_not_isLocalIsometryAt`).

* `PseudoRiemannian.IsIsometricAt I J f x`: `df_x` preserves the metric.
* `PseudoRiemannian.IsLocalIsometryAt I J n f x`, `PseudoRiemannian.IsLocalIsometry I J n f`:
  `C^n` local isometries (O'Neill, Definition 3.60).
* `PseudoRiemannian.IsIsometricImmersion I J n f`: `C^n` isometric immersions (O'Neill,
  Definition 4.42).
* `Diffeomorph.IsIsometry Φ`: a `C^n` diffeomorphism is an isometry (O'Neill, Definition 3.6).
* `PseudoRiemannian.isometryGroup I M n`: the isometry group, a subgroup of the diffeomorphism
  group.

**Implementation notes**

The predicates take the fibrewise instances `[∀ x, PseudoInnerProductSpace ℝ (TangentSpace I x)]`,
so they apply to every metric of the library, and to inner products through
`InnerProductSpace.toPseudoInnerProductSpace`. A diffeomorphism of class `0` is a homeomorphism,
whose inverse need not be differentiable where it is; the isometry group at `n = 0` therefore asks
both `Φ` and `Φ⁻¹` to be isometric, and for `n ≠ 0` the second condition follows from the first.

## ii. Key results

* `PseudoRiemannian.IsIsometricAt.comp`, `IsIsometricAt.mdifferentiableAt`: isometric
  differentials compose, with no differentiability hypothesis, since an isometric differential
  on a nonzero space is a genuine derivative.
* `PseudoRiemannian.isLocalIsometryAt_of_finrank_eq`: in equal finite dimension, a map `C^n` at
  `x` and isometric near `x` is a local isometry at `x`.
* `PseudoRiemannian.IsLocalIsometryAt.eventually_isInvertible_mfderiv`,
  `IsLocalIsometryAt.eventually_isLocalIsometryAt`: a local isometry at `x` of a
  finite-dimensional manifold is one near `x`, for `n ≠ ∞`.
* `PartialDiffeomorph.isLocalIsometryAt`, `IsLocalIsometryAt.exists_partialDiffeomorph_iff`: a
  partial diffeomorphism isometric on its source is a local isometry at each point of it, and
  conversely at interior points for `n ≠ 0` given `C^n` regularity on a neighbourhood, including
  `n = ∞` (O'Neill, Definition 3.60, second form).
* `Diffeomorph.IsIsometry.symm`, `Diffeomorph.IsIsometry.trans`: isometries form a groupoid.
* `PseudoRiemannian.mem_isometryGroup_iff`: for `n ≠ 0` the isometry group consists of the
  isometries.

## iii. Table of contents

- A. Linear isometries
- B. Isometric differentials
- C. Local isometries
- D. Isometric immersions
- E. Isometries and the isometry group

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definitions 3.6, 3.60 and 4.42.
-/

@[expose] public section

open Filter Function Module Set PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

/-!
## A. Linear isometries
-/

/-- A linear map between pseudo-inner product spaces of the same finite dimension that preserves
the pairing is invertible. -/
lemma ContinuousLinearMap.isInvertible_of_inner_map_map {U V : Type*}
    [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
    [ContinuousSMul ℝ U] [T2Space U] [FiniteDimensional ℝ U] [PseudoInnerProductSpace ℝ U]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] [PseudoInnerProductSpace ℝ V]
    (hdim : finrank ℝ U = finrank ℝ V) {L : U →L[ℝ] V}
    (hL : ∀ u w, pseudoInner ℝ (L u) (L w) = pseudoInner ℝ u w) : L.IsInvertible :=
  ⟨(LinearMap.linearEquivOfInjective L.toLinearMap
    (injective_of_inner_eq one_ne_zero fun u w ↦ (hL u w).trans (one_mul _).symm)
    hdim).toContinuousLinearEquiv, by ext; rfl⟩

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  [∀ z : P, PseudoInnerProductSpace ℝ (TangentSpace K z)]
  {f f' : M → N} {g : N → P} {x : M} {m n : ℕ∞ω}

/-!
## B. Isometric differentials
-/

variable (I J) in
/-- `f` is **isometric at `x`**: its differential preserves the metric,
`⟪df u, df w⟫ = ⟪u, w⟫` (O'Neill, Definition 3.6, at one point). -/
def IsIsometricAt (f : M → N) (x : M) : Prop :=
  ∀ u w : TangentSpace I x,
    pseudoInner ℝ (mfderiv I J f x u) (mfderiv I J f x w) = pseudoInner ℝ u w

lemma isIsometricAt_iff : IsIsometricAt I J f x ↔ ∀ u w : TangentSpace I x,
    pseudoInner ℝ (mfderiv I J f x u) (mfderiv I J f x w) = pseudoInner ℝ u w :=
  Iff.rfl

variable (I) in
lemma isIsometricAt_id : IsIsometricAt I I (id : M → M) x := fun u w ↦ by
  rw [mfderiv_id]
  rfl

/-- Every map is isometric at a point of a zero-dimensional manifold. -/
lemma isIsometricAt_of_subsingleton [Subsingleton E] : IsIsometricAt I J f x := fun u w ↦ by
  have : Subsingleton (TangentSpace I x) := ‹Subsingleton E›
  rw [Subsingleton.elim u 0, Subsingleton.elim w 0, map_zero, pseudoInner_zero_left,
    pseudoInner_zero_left]

lemma _root_.Filter.EventuallyEq.isIsometricAt_iff (h : f' =ᶠ[𝓝 x] f) :
    IsIsometricAt I J f' x ↔ IsIsometricAt I J f x := by
  rw [PseudoRiemannian.isIsometricAt_iff, PseudoRiemannian.isIsometricAt_iff, h.mfderiv_eq,
    h.eq_of_nhds]
  rfl

namespace IsIsometricAt

lemma pseudoInner_mfderiv_mfderiv (h : IsIsometricAt I J f x) (u w : TangentSpace I x) :
    pseudoInner ℝ (mfderiv I J f x u) (mfderiv I J f x w) = pseudoInner ℝ u w :=
  h u w

lemma congr_of_eventuallyEq (h : IsIsometricAt I J f x) (hf : f' =ᶠ[𝓝 x] f) :
    IsIsometricAt I J f' x :=
  hf.isIsometricAt_iff.2 h

/-- An isometric differential is injective, since the metric of the source is nondegenerate. -/
lemma injective (h : IsIsometricAt I J f x) : Injective (mfderiv I J f x) :=
  injective_of_inner_eq (A := (mfderiv I J f x).toLinearMap) one_ne_zero fun u w ↦
    (h u w).trans (one_mul _).symm

/-- An isometric differential between spaces of the same finite dimension is invertible. -/
lemma isInvertible_mfderiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (h : IsIsometricAt I J f x) (hdim : finrank ℝ E = finrank ℝ E') :
    (mfderiv I J f x).IsInvertible := by
  have hdim' : finrank ℝ (TangentSpace I x) = finrank ℝ (TangentSpace J (f x)) := hdim
  exact ContinuousLinearMap.isInvertible_of_inner_map_map hdim' h

/-- A map isometric at a point of a manifold of positive dimension is differentiable there: the
junk value `0` of `mfderiv` is not isometric. -/
lemma mdifferentiableAt [Nontrivial E] (h : IsIsometricAt I J f x) :
    MDifferentiableAt I J f x := by
  by_contra hf
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  refine hu (h.injective ?_)
  rw [mfderiv_zero_of_not_mdifferentiableAt hf]
  rfl

/-- The target of a map isometric at a point of a manifold of positive dimension has positive
dimension. -/
lemma nontrivial [Nontrivial E] (h : IsIsometricAt I J f x) : Nontrivial E' :=
  have : Nontrivial (TangentSpace I x) := ‹Nontrivial E›
  h.injective.nontrivial

/-- Isometric differentials compose; no differentiability is assumed, since on a manifold of
positive dimension isometric maps are differentiable (`IsIsometricAt.mdifferentiableAt`). -/
lemma comp (hg : IsIsometricAt J K g (f x)) (hf : IsIsometricAt I J f x) :
    IsIsometricAt I K (g ∘ f) x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact isIsometricAt_of_subsingleton
  · have := hf.nontrivial
    intro u w
    rw [mfderiv_comp_apply x hg.mdifferentiableAt hf.mdifferentiableAt,
      mfderiv_comp_apply x hg.mdifferentiableAt hf.mdifferentiableAt, hg, hf]

/-- A map through which a map isometric at `f x` factors isometrically is isometric at `x`. -/
lemma of_comp (hg : IsIsometricAt J K g (f x)) (h : IsIsometricAt I K (g ∘ f) x)
    (hgd : MDifferentiableAt J K g (f x)) (hfd : MDifferentiableAt I J f x) :
    IsIsometricAt I J f x := fun u w ↦ by
  rw [← hg, ← mfderiv_comp_apply x hgd hfd, ← mfderiv_comp_apply x hgd hfd, h]

end IsIsometricAt

/-!
## C. Local isometries
-/

variable (I J) in
/-- A **`C^n` local isometry at `x`** (O'Neill, Definition 3.60, as a germ, with a regularity
parameter): `f` is `C^n` at `x`, isometric near `x`, and its differential at `x` is invertible. -/
structure IsLocalIsometryAt (n : ℕ∞ω) (f : M → N) (x : M) : Prop where
  /-- The map is `C^n` at the point. -/
  contMDiffAt : ContMDiffAt I J n f x
  /-- The differential preserves the metric near the point. -/
  eventually_isIsometricAt : ∀ᶠ y in 𝓝 x, IsIsometricAt I J f y
  /-- The differential at the point is invertible. -/
  isInvertible_mfderiv : (mfderiv I J f x).IsInvertible

variable (I J) in
/-- A **`C^n` local isometry** (O'Neill, Definition 3.60): a local isometry at every point. -/
def IsLocalIsometry (n : ℕ∞ω) (f : M → N) : Prop :=
  ∀ x, IsLocalIsometryAt I J n f x

lemma isLocalIsometry_iff : IsLocalIsometry I J n f ↔ ∀ x, IsLocalIsometryAt I J n f x :=
  Iff.rfl

/-- In equal finite dimension, a map that is `C^n` at `x` and isometric near `x` is a local
isometry at `x`. See `Counterexample.Isometry.inl_not_isLocalIsometryAt` for unequal dimensions. -/
lemma isLocalIsometryAt_of_finrank_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hdim : finrank ℝ E = finrank ℝ E') (hf : ContMDiffAt I J n f x)
    (hiso : ∀ᶠ y in 𝓝 x, IsIsometricAt I J f y) : IsLocalIsometryAt I J n f x :=
  ⟨hf, hiso, hiso.self_of_nhds.isInvertible_mfderiv hdim⟩

lemma isLocalIsometryAt_iff_of_finrank_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hdim : finrank ℝ E = finrank ℝ E') :
    IsLocalIsometryAt I J n f x ↔
      ContMDiffAt I J n f x ∧ ∀ᶠ y in 𝓝 x, IsIsometricAt I J f y :=
  ⟨fun h ↦ ⟨h.contMDiffAt, h.eventually_isIsometricAt⟩,
    fun h ↦ isLocalIsometryAt_of_finrank_eq hdim h.1 h.2⟩

variable (I n) in
lemma isLocalIsometryAt_id : IsLocalIsometryAt I I n (id : M → M) x :=
  ⟨contMDiffAt_id, .of_forall fun _ ↦ isIsometricAt_id I, by
    rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩⟩

variable (I n) in
lemma isLocalIsometry_id : IsLocalIsometry I I n (id : M → M) :=
  fun _ ↦ isLocalIsometryAt_id I n

namespace IsLocalIsometryAt

lemma isIsometricAt (h : IsLocalIsometryAt I J n f x) : IsIsometricAt I J f x :=
  h.eventually_isIsometricAt.self_of_nhds

lemma continuousAt (h : IsLocalIsometryAt I J n f x) : ContinuousAt f x :=
  h.contMDiffAt.continuousAt

lemma mdifferentiableAt (h : IsLocalIsometryAt I J n f x) (hn : n ≠ 0) :
    MDifferentiableAt I J f x :=
  h.contMDiffAt.mdifferentiableAt hn

lemma of_le (h : IsLocalIsometryAt I J n f x) (hmn : m ≤ n) : IsLocalIsometryAt I J m f x :=
  ⟨h.contMDiffAt.of_le hmn, h.eventually_isIsometricAt, h.isInvertible_mfderiv⟩

lemma congr_of_eventuallyEq (h : IsLocalIsometryAt I J n f x) (hf : f' =ᶠ[𝓝 x] f) :
    IsLocalIsometryAt I J n f' x :=
  ⟨h.contMDiffAt.congr_of_eventuallyEq hf,
    (hf.eventually_nhds.and h.eventually_isIsometricAt).mono fun _ hy ↦
      hy.2.congr_of_eventuallyEq hy.1,
    by rw [hf.mfderiv_eq]; exact h.isInvertible_mfderiv⟩

lemma _root_.Filter.EventuallyEq.isLocalIsometryAt_iff (hf : f' =ᶠ[𝓝 x] f) :
    IsLocalIsometryAt I J n f' x ↔ IsLocalIsometryAt I J n f x :=
  ⟨fun h ↦ h.congr_of_eventuallyEq hf.symm, fun h ↦ h.congr_of_eventuallyEq hf⟩

/-- The model spaces of a local isometry have the same dimension. -/
lemma finrank_eq (h : IsLocalIsometryAt I J n f x) : finrank ℝ E = finrank ℝ E' := by
  obtain ⟨e, -⟩ := h.isInvertible_mfderiv
  exact e.toLinearEquiv.finrank_eq

/-- The differential of a local isometry at `x` of a finite-dimensional manifold is invertible
near `x`. -/
lemma eventually_isInvertible_mfderiv [FiniteDimensional ℝ E] (h : IsLocalIsometryAt I J n f x) :
    ∀ᶠ y in 𝓝 x, (mfderiv I J f y).IsInvertible := by
  obtain ⟨e, -⟩ := h.isInvertible_mfderiv
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have : FiniteDimensional ℝ E' := e.toLinearEquiv.finiteDimensional
  exact h.eventually_isIsometricAt.mono fun _ hy ↦ hy.isInvertible_mfderiv h.finrank_eq

/-- A `C^n` local isometry at `x` of a finite-dimensional manifold is one at every point near `x`,
for `n ≠ ∞` (a map `C^∞` at `x` need not be `C^∞` on any neighbourhood of `x`). -/
lemma eventually_isLocalIsometryAt [FiniteDimensional ℝ E] [IsManifold I n M]
    [IsManifold J n N] (h : IsLocalIsometryAt I J n f x) (hn : n ≠ ∞) :
    ∀ᶠ y in 𝓝 x, IsLocalIsometryAt I J n f y := by
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds hn).1 h.contMDiffAt,
    h.eventually_isIsometricAt.eventually_nhds, h.eventually_isInvertible_mfderiv]
    with y h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma comp (hg : IsLocalIsometryAt J K n g (f x)) (hf : IsLocalIsometryAt I J n f x) :
    IsLocalIsometryAt I K n (g ∘ f) x where
  contMDiffAt := hg.contMDiffAt.comp x hf.contMDiffAt
  eventually_isIsometricAt :=
    (hf.continuousAt.tendsto.eventually hg.eventually_isIsometricAt).and
      hf.eventually_isIsometricAt |>.mono fun _ hy ↦ hy.1.comp hy.2
  isInvertible_mfderiv := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · have : Subsingleton (TangentSpace I x) := hE
      have : Subsingleton (TangentSpace J (f x)) :=
        hf.isInvertible_mfderiv.surjective.subsingleton
      have : Subsingleton (TangentSpace K (g (f x))) :=
        hg.isInvertible_mfderiv.surjective.subsingleton
      rw [Subsingleton.elim (mfderiv I K (g ∘ f) x) 0]
      exact ContinuousLinearMap.isInvertible_zero_iff.2 ⟨hE, ‹_›⟩
    · have := hf.isIsometricAt.nontrivial
      rw [mfderiv_comp x hg.isIsometricAt.mdifferentiableAt hf.isIsometricAt.mdifferentiableAt]
      exact hg.isInvertible_mfderiv.comp hf.isInvertible_mfderiv

end IsLocalIsometryAt

namespace IsLocalIsometry

lemma isLocalIsometryAt (h : IsLocalIsometry I J n f) (x : M) : IsLocalIsometryAt I J n f x :=
  h x

lemma contMDiff (h : IsLocalIsometry I J n f) : ContMDiff I J n f :=
  fun x ↦ (h x).contMDiffAt

lemma isIsometricAt (h : IsLocalIsometry I J n f) (x : M) : IsIsometricAt I J f x :=
  (h x).isIsometricAt

lemma isInvertible_mfderiv (h : IsLocalIsometry I J n f) (x : M) :
    (mfderiv I J f x).IsInvertible :=
  (h x).isInvertible_mfderiv

lemma of_le (h : IsLocalIsometry I J n f) (hmn : m ≤ n) : IsLocalIsometry I J m f :=
  fun x ↦ (h x).of_le hmn

lemma comp {g : N → P} (hg : IsLocalIsometry J K n g) (hf : IsLocalIsometry I J n f) :
    IsLocalIsometry I K n (g ∘ f) :=
  fun x ↦ (hg (f x)).comp (hf x)

end IsLocalIsometry

/-- A partial diffeomorphism of class `n ≠ 0` that is isometric on its source is a local isometry
at every point of its source. -/
lemma _root_.PartialDiffeomorph.isLocalIsometryAt {Ψ : PartialDiffeomorph I J M N n}
    (hn : n ≠ 0) (hΨ : ∀ y ∈ Ψ.source, IsIsometricAt I J Ψ y) (hx : x ∈ Ψ.source) :
    IsLocalIsometryAt I J n Ψ x :=
  ⟨Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hx),
    Filter.eventually_of_mem (Ψ.open_source.mem_nhds hx) hΨ,
    (Ψ.isLocalDiffeomorphAt I J n hx).isInvertible_mfderiv hn⟩

/-- Restrict an arbitrary local inverse witness to the isometric neighbourhood. -/
lemma IsLocalIsometryAt.exists_partialDiffeomorph_of_isLocalDiffeomorphAt
    (hf : IsLocalIsometryAt I J n f x) (hd : IsLocalDiffeomorphAt I J n f x) :
    ∃ Φ : PartialDiffeomorph I J M N n, x ∈ Φ.source ∧ EqOn f Φ Φ.source ∧
      ∀ y ∈ Φ.source, IsIsometricAt I J f y := by
  let L := hd.localInverse
  have hL : ∀ᶠ y in 𝓝 x, f y ∈ L.source :=
    hf.continuousAt.preimage_mem_nhds (hd.localInverse_open_source.mem_nhds
      hd.localInverse_mem_source)
  obtain ⟨w, hw, hwo, hxw⟩ := mem_nhds_iff.1 (hL.and hf.eventually_isIsometricAt)
  refine ⟨L.symm.restrOpen w hwo, ⟨hd.localInverse_mem_target, hxw⟩, fun y hy ↦ ?_,
    fun y hy ↦ (hw hy.2).2⟩
  exact L.injOn (hw hy.2).1 (L.map_target hy.1)
    ((hd.localInverse_left_inv hy.1).trans (L.right_inv hy.1).symm)

/-- The inverse function criterion in the native local diffeomorphism predicate.
At smooth order the right hand side asks for a single neighbourhood for all orders. -/
lemma IsLocalIsometryAt.isLocalDiffeomorphAt_iff [CompleteSpace E] [IsManifold I n M]
    [IsManifold J n N] (hf : IsLocalIsometryAt I J n f x) (hx : I.IsInteriorPoint x)
    (hn : n ≠ 0) :
    IsLocalDiffeomorphAt I J n f x ↔ ∃ s ∈ 𝓝 x, ContMDiffOn I J n f s := by
  constructor
  · intro hd
    obtain ⟨Φ, hxΦ, he, -⟩ := hf.exists_partialDiffeomorph_of_isLocalDiffeomorphAt hd
    exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, Φ.contMDiffOn.congr he⟩
  rintro ⟨s, hs, hfs⟩
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.1 hs
  exact isLocalDiffeomorphAt_of_isInvertible_mfderiv' hx ht hxt (hfs.mono hts)
    hf.isInvertible_mfderiv hn

/-- At nonsmooth order the neighbourhood in the inverse function criterion is automatic. -/
lemma IsLocalIsometryAt.isLocalDiffeomorphAt [CompleteSpace E] [IsManifold I n M]
    [IsManifold J n N] (hf : IsLocalIsometryAt I J n f x) (hx : I.IsInteriorPoint x)
    (hn : n ≠ 0) (hn' : n ≠ ∞) : IsLocalDiffeomorphAt I J n f x :=
  (hf.isLocalDiffeomorphAt_iff hx hn).2
    ((contMDiffAt_iff_contMDiffOn_nhds hn').1 hf.contMDiffAt)

/-- **O'Neill, Definition 3.60, second formulation** for germs. At an interior point of a
Banach manifold, a local isometry admits an isometric partial diffeomorphism of class `C^n`
exactly when it is `C^n` on a neighbourhood. This includes smooth order, where the neighbourhood
must work for all finite orders at once. -/
lemma IsLocalIsometryAt.exists_partialDiffeomorph_iff [CompleteSpace E] [IsManifold I n M]
    [IsManifold J n N] (hf : IsLocalIsometryAt I J n f x) (hx : I.IsInteriorPoint x)
    (hn : n ≠ 0) :
    (∃ Φ : PartialDiffeomorph I J M N n, x ∈ Φ.source ∧ EqOn f Φ Φ.source ∧
      ∀ y ∈ Φ.source, IsIsometricAt I J f y) ↔ ∃ s ∈ 𝓝 x, ContMDiffOn I J n f s := by
  constructor
  · rintro ⟨Φ, hxΦ, he, -⟩
    exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, Φ.contMDiffOn.congr he⟩
  exact fun h ↦ hf.exists_partialDiffeomorph_of_isLocalDiffeomorphAt
    ((hf.isLocalDiffeomorphAt_iff hx hn).mpr h)

/-- Away from smooth order, pointwise regularity suffices for the germ criterion. The
source atlas assumption cannot simply be dropped at `n = 2`, by
`Counterexample.Kink.not_exists_partialDiffeomorph_two`. -/
lemma IsLocalIsometryAt.exists_partialDiffeomorph [CompleteSpace E] [IsManifold I n M]
    [IsManifold J n N] (hf : IsLocalIsometryAt I J n f x) (hx : I.IsInteriorPoint x)
    (hn : n ≠ 0) (hn' : n ≠ ∞) :
    ∃ Φ : PartialDiffeomorph I J M N n, x ∈ Φ.source ∧ EqOn f Φ Φ.source ∧
      ∀ y ∈ Φ.source, IsIsometricAt I J f y :=
  (hf.exists_partialDiffeomorph_iff hx hn).2
    ((contMDiffAt_iff_contMDiffOn_nhds hn').1 hf.contMDiffAt)

/-- A local isometry restricts near each interior point to an isometric partial diffeomorphism
of the same nonzero regularity, including smooth order. -/
lemma IsLocalIsometry.exists_partialDiffeomorph [CompleteSpace E] [IsManifold I n M]
    [IsManifold J n N] (hf : IsLocalIsometry I J n f) (hx : I.IsInteriorPoint x)
    (hn : n ≠ 0) :
    ∃ Φ : PartialDiffeomorph I J M N n, x ∈ Φ.source ∧ EqOn f Φ Φ.source ∧
      ∀ y ∈ Φ.source, IsIsometricAt I J Φ y := by
  obtain ⟨Φ, hxΦ, he, hi⟩ :=
    ((hf x).exists_partialDiffeomorph_iff hx hn).2 ⟨univ, univ_mem, hf.contMDiff.contMDiffOn⟩
  refine ⟨Φ, hxΦ, he, fun y hy ↦ (hi y hy).congr_of_eventuallyEq ?_⟩
  exact eventually_of_mem (Φ.open_source.mem_nhds hy) fun z hz ↦ (he hz).symm

/-- In equal finite dimension, a local isometry is a `C^n` map with isometric differentials. -/
lemma isLocalIsometry_iff_of_finrank_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hdim : finrank ℝ E = finrank ℝ E') :
    IsLocalIsometry I J n f ↔ ContMDiff I J n f ∧ ∀ x, IsIsometricAt I J f x :=
  ⟨fun h ↦ ⟨h.contMDiff, h.isIsometricAt⟩,
    fun h x ↦ isLocalIsometryAt_of_finrank_eq hdim (h.1 x) (.of_forall h.2)⟩

/-!
## D. Isometric immersions
-/

variable (I J) in
/-- A **`C^n` isometric immersion** (O'Neill, Definition 4.42): a `C^n` map with
`f^* g_N = g_M`, that is `⟪df u, df v⟫ = ⟪u, v⟫` at every point. The differential is then
injective, since the metric of `M` is nondegenerate, and its image is a nondegenerate subspace. A
semi-Riemannian submanifold is the case of an inclusion. -/
structure IsIsometricImmersion (n : ℕ∞ω) (f : M → N) : Prop where
  /-- The immersion is `C^n`. -/
  contMDiff : ContMDiff I J n f
  /-- The differential preserves the metric at every point. -/
  isIsometricAt : ∀ x, IsIsometricAt I J f x

namespace IsIsometricImmersion

/-- An isometric immersion of class `m` is `C^n` at every point for `n ≤ m`. -/
lemma contMDiffAt {m n : ℕ∞ω} (h : IsIsometricImmersion I J m f) (x : M) (hnm : n ≤ m) :
    ContMDiffAt I J n f x :=
  (h.contMDiff x).of_le hnm

/-- The metric of `M` is induced by `f`. -/
lemma inner_mfderiv (h : IsIsometricImmersion I J n f) (x : M) (u v : TangentSpace I x) :
    pseudoInner ℝ (mfderiv I J f x u) (mfderiv I J f x v) = pseudoInner ℝ u v :=
  h.isIsometricAt x u v

/-- The differential of an isometric immersion is injective. -/
lemma injective (h : IsIsometricImmersion I J n f) (x : M) : Injective (mfderiv I J f x) :=
  (h.isIsometricAt x).injective

lemma of_le (h : IsIsometricImmersion I J n f) (hmn : m ≤ n) : IsIsometricImmersion I J m f :=
  ⟨h.contMDiff.of_le hmn, h.isIsometricAt⟩

/-- A composition of isometric immersions is an isometric immersion. -/
lemma comp {g : N → P} (hg : IsIsometricImmersion J K n g) (hf : IsIsometricImmersion I J n f) :
    IsIsometricImmersion I K n (g ∘ f) :=
  ⟨hg.contMDiff.comp hf.contMDiff, fun x ↦ (hg.isIsometricAt (f x)).comp (hf.isIsometricAt x)⟩

/-- A `C^n` map, `n ≠ 0`, through which an isometric immersion factors isometrically is an
isometric immersion: if `g` and `g ∘ f` are isometric immersions, so is `f`. Ambient isometries
that preserve a submanifold restrict to isometries of it this way. -/
lemma of_comp {g : N → P} (hg : IsIsometricImmersion J K n g)
    (h : IsIsometricImmersion I K n (g ∘ f)) (hf : ContMDiff I J n f) (hn : n ≠ 0) :
    IsIsometricImmersion I J n f :=
  ⟨hf, fun x ↦ (hg.isIsometricAt (f x)).of_comp (h.isIsometricAt x)
    ((hg.contMDiff (f x)).mdifferentiableAt hn) ((hf x).mdifferentiableAt hn)⟩

/-- In equal finite dimension, an isometric immersion is a local isometry. -/
lemma isLocalIsometry [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (h : IsIsometricImmersion I J n f) (hdim : finrank ℝ E = finrank ℝ E') :
    IsLocalIsometry I J n f :=
  (isLocalIsometry_iff_of_finrank_eq hdim).2 ⟨h.contMDiff, h.isIsometricAt⟩

end IsIsometricImmersion

variable (I n) in
lemma isIsometricImmersion_id : IsIsometricImmersion I I n (id : M → M) :=
  ⟨contMDiff_id, fun _ ↦ isIsometricAt_id I⟩

/-- A local isometry is an isometric immersion. -/
lemma IsLocalIsometry.isIsometricImmersion (h : IsLocalIsometry I J n f) :
    IsIsometricImmersion I J n f :=
  ⟨h.contMDiff, h.isIsometricAt⟩

end PseudoRiemannian

/-!
## E. Isometries and the isometry group
-/

namespace Diffeomorph

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  [∀ z : P, PseudoInnerProductSpace ℝ (TangentSpace K z)]
  {m n : ℕ∞ω}

/-- A `C^n` diffeomorphism is an **isometry** if its differential preserves the metric at every
point (O'Neill, Definition 3.6). -/
def IsIsometry (Φ : M ≃ₘ^n⟮I, J⟯ N) : Prop :=
  ∀ x, IsIsometricAt I J Φ x

lemma isIsometry_iff {Φ : M ≃ₘ^n⟮I, J⟯ N} : Φ.IsIsometry ↔ ∀ x, IsIsometricAt I J Φ x :=
  Iff.rfl

variable (I M n) in
lemma isIsometry_refl : (Diffeomorph.refl I M n).IsIsometry :=
  fun _ ↦ isIsometricAt_id I

namespace IsIsometry

variable {Φ : M ≃ₘ^n⟮I, J⟯ N} {Ψ : N ≃ₘ^n⟮J, K⟯ P}

lemma isIsometricAt (h : Φ.IsIsometry) (x : M) : IsIsometricAt I J Φ x :=
  h x

lemma isIsometricImmersion (h : Φ.IsIsometry) : IsIsometricImmersion I J n Φ :=
  ⟨Φ.contMDiff, h⟩

/-- An isometry of class `n ≠ 0` is a local isometry. -/
lemma isLocalIsometry (h : Φ.IsIsometry) (hn : n ≠ 0) : IsLocalIsometry I J n Φ :=
  fun _ ↦ ⟨Φ.contMDiffAt, .of_forall h, Φ.isInvertible_mfderiv hn⟩

lemma trans (hΦ : Φ.IsIsometry) (hΨ : Ψ.IsIsometry) : (Φ.trans Ψ).IsIsometry :=
  fun x ↦ (hΨ (Φ x)).comp (hΦ x)

lemma ofLE (h : Φ.IsIsometry) (hmn : m ≤ n) : (Φ.ofLE hmn).IsIsometry :=
  h

lemma mul {Φ Ψ : M ≃ₘ^n⟮I, I⟯ M} (hΦ : Φ.IsIsometry) (hΨ : Ψ.IsIsometry) :
    (Φ * Ψ).IsIsometry :=
  hΨ.trans hΦ

/-- The inverse of an isometry of class `n ≠ 0` is an isometry: its differential is the inverse of
an isometric one. -/
lemma symm (h : Φ.IsIsometry) (hn : n ≠ 0) : Φ.symm.IsIsometry := fun y u w ↦ by
  have hid (v : TangentSpace J y) : mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y v) = v := by
    rw [← mfderiv_comp_apply y (Φ.contMDiffAt.mdifferentiableAt hn)
      (Φ.symm.contMDiffAt.mdifferentiableAt hn),
      (funext Φ.apply_symm_apply : (Φ ∘ Φ.symm : N → N) = id), mfderiv_id]
    rfl
  have htr : ∀ z : N, z = y →
      @pseudoInner ℝ (TangentSpace J z) _ _ _ _ _ u w = pseudoInner ℝ u w := by
    rintro z rfl
    rfl
  rw [← h (Φ.symm y), hid, hid]
  exact htr _ (Φ.apply_symm_apply y)

end IsIsometry

end Diffeomorph

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] {n : ℕ∞ω}

variable (I M) in
/-- **The isometry group** `I(M)` (O'Neill, Chapter 9): the `C^n` isometries of `M`, a subgroup of
the group of `C^n` diffeomorphisms. For `n ≠ 0` its elements are the isometries
(`mem_isometryGroup_iff`); a diffeomorphism of class `0` is only a homeomorphism, and the group
asks its inverse to be isometric too. -/
def isometryGroup (n : ℕ∞ω) : Subgroup (M ≃ₘ^n⟮I, I⟯ M) where
  carrier := {Φ | Φ.IsIsometry ∧ Φ.symm.IsIsometry}
  mul_mem' {Φ Ψ} hΦ hΨ := ⟨hΦ.1.mul hΨ.1, by
    rw [Diffeomorph.mul_def, Diffeomorph.symm_trans']
    exact hΦ.2.trans hΨ.2⟩
  one_mem' := by
    rw [Diffeomorph.one_def, Set.mem_ofPred_eq, Diffeomorph.symm_refl]
    exact ⟨Diffeomorph.isIsometry_refl I M n, Diffeomorph.isIsometry_refl I M n⟩
  inv_mem' {Φ} h := by
    rw [Diffeomorph.inv_def, Set.mem_ofPred_eq, Diffeomorph.symm_symm]
    exact ⟨h.2, h.1⟩

lemma mem_isometryGroup_iff' {Φ : M ≃ₘ^n⟮I, I⟯ M} :
    Φ ∈ isometryGroup I M n ↔ Φ.IsIsometry ∧ Φ.symm.IsIsometry :=
  Iff.rfl

@[simp]
lemma mem_isometryGroup_iff {Φ : M ≃ₘ^n⟮I, I⟯ M} (hn : n ≠ 0) :
    Φ ∈ isometryGroup I M n ↔ Φ.IsIsometry :=
  ⟨And.left, fun h ↦ ⟨h, h.symm hn⟩⟩

end PseudoRiemannian
