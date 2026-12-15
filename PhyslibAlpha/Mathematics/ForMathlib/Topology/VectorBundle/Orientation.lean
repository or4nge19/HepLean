/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.VectorBundle.Constructions
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Orientation.Defs

/-!
# Orientations of real vector bundles

An orientation of a real vector bundle `E` with model fibre `F` (`VectorBundleOrientation F E ι`,
defined in `PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Orientation.Defs`) is an
orientation
of every fibre that is locally constant when read in the preferred trivializations
(`Bundle.Trivialization.mapOrientation`): a continuous section of the orientation double cover
(Bourbaki, *Variétés* 10.2.3).

## i. Overview

When `card ι`
is the rank, the coordinate changes between linear trivializations have continuous nonvanishing
determinants, so local constancy in one trivialization gives it in every other. Over a
preconnected base two orientations agree or are opposite.

* `VectorBundleOrientation.trivial`: the constant orientations of a trivial bundle.
* `VectorBundleOrientation.pullback`: the pullback of an orientation along a continuous map.
* `VectorBundleOrientation.reindex`: an orientation reindexed along an equivalence of index types.
* `VectorBundleOrientation.ofEventually`: an orientation from local constancy in chosen
  trivializations of the atlas.
* `VectorBundleOrientation.positive`: the orientation by the empty index type.

## ii. Key results

* `Bundle.Trivialization.continuousOn_coordChangeL`: the coordinate change between two linear
  trivializations of a bundle of finite rank is continuous on the common base set.
* `Bundle.Trivialization.eventually_mapOrientation_eq_of_eventually`: local constancy in one
  linear trivialization gives local constancy in any other.
* `VectorBundleOrientation.eventually_mapOrientation_eq`: an orientation is locally constant in
  every trivialization of the atlas.
* `VectorBundleOrientation.eq_or_eq_neg`: over a preconnected base, two orientations agree or are
  opposite.
* `VectorBundleOrientation.eq_trivial`: over a preconnected base, every orientation of a trivial
  bundle is constant, in every degree.
* `VectorBundleOrientation.mapOrientation_eq_of_isPreconnected`,
  `VectorBundleOrientation.isEmpty_of_det_coordChangeL_pos_of_neg`: an orientation reads as one
  orientation of the model fibre over a preconnected set, and the resulting obstruction.

The names and the field follow the vector bundle orientations of the Tau Ceti library, with which
this object agrees field for field. The degree must be the rank in the last three statements: in
a degree below the rank, two orientations of the real plane over a point are neither equal nor
opposite.

## iii. Table of contents

- A. Orientations of real vector bundles

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.2.2 and
  10.2.3.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, §9.
-/

/-!
## A. Orientations of real vector bundles
-/

@[expose] public section

open Bundle Filter Module Set Topology

section Linear

section Semiring

variable {R M N P : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
  {ι : Type*}

/-- Transport of orientations along a composite is the composite of the transports. -/
lemma Orientation.map_trans (f : M ≃ₗ[R] N) (g : N ≃ₗ[R] P) (x : Orientation R M ι) :
    Orientation.map ι (f.trans g) x = Orientation.map ι g (Orientation.map ι f x) := by
  induction x using Module.Ray.ind with
  | h v hv => rw [Orientation.map_apply, Orientation.map_apply, Orientation.map_apply]; rfl

/-- Transport of orientations commutes with reindexing. -/
lemma Orientation.map_reindex {ι' : Type*} (L : M ≃ₗ[R] N) (f : ι ≃ ι')
    (x : Orientation R M ι) :
    Orientation.map ι' L (Orientation.reindex R M f x) =
      Orientation.reindex R N f (Orientation.map ι L x) := by
  induction x using Module.Ray.ind with
  | h v hv => rw [Orientation.reindex_apply, Orientation.map_apply, Orientation.map_apply,
      Orientation.reindex_apply]; rfl

/-- Reindexing orientations along a composite is the composite of the reindexings. -/
lemma Orientation.reindex_trans {ι' ι'' : Type*} (f : ι ≃ ι') (f' : ι' ≃ ι'')
    (x : Orientation R M ι) :
    Orientation.reindex R M (f.trans f') x =
      Orientation.reindex R M f' (Orientation.reindex R M f x) := by
  induction x using Module.Ray.ind with
  | h v hv =>
    rw [Orientation.reindex_apply, Orientation.reindex_apply, Orientation.reindex_apply]; rfl

end Semiring

variable {R M : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] {ι : Type*}

/-- Transport along an automorphism keeps an orientation when the determinant is positive and
reverses it otherwise, in the degree of the dimension. -/
lemma Orientation.map_eq_ite [Fintype ι] [FiniteDimensional R M] (x : Orientation R M ι)
    (f : M ≃ₗ[R] M) (h : Fintype.card ι = finrank R M) :
    Orientation.map ι f x = if 0 < LinearMap.det (f : M →ₗ[R] M) then x else -x := by
  split_ifs with hf
  · exact (x.map_eq_iff_det_pos f h).2 hf
  · exact (x.map_eq_neg_iff_det_neg f h).2
      ((not_lt.1 hf).lt_of_ne (LinearEquiv.isUnit_det' f).ne_zero)

end Linear

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] {ι : Type*}

namespace Bundle.Trivialization

lemma mapOrientation_apply (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B}
    (hb : b ∈ e.baseSet) (o : Orientation ℝ (E b) ι) :
    e.mapOrientation ι hb o = Orientation.map ι (e.linearEquivAt ℝ b hb) o :=
  rfl

/-- Reading a fibre orientation in a second trivialization applies the coordinate change to its
reading in the first. -/
lemma mapOrientation_eq_map_coordChangeL (e e' : Trivialization F (π F E)) [e.IsLinear ℝ]
    [e'.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)
    (o : Orientation ℝ (E b) ι) :
    e'.mapOrientation ι hb' o =
      Orientation.map ι (e.coordChangeL ℝ e' b).toLinearEquiv (e.mapOrientation ι hb o) := by
  have hcomp : (e.linearEquivAt ℝ b hb).trans (e.coordChangeL ℝ e' b).toLinearEquiv =
      e'.linearEquivAt ℝ b hb' := LinearEquiv.ext fun v ↦ by
    rw [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      e.coordChangeL_apply e' ⟨hb, hb'⟩, linearEquivAt_apply, linearEquivAt_apply,
      e.symm_apply_apply_mk hb]
  rw [mapOrientation_apply, mapOrientation_apply, ← Orientation.map_trans, hcomp]

/-- A pulled-back trivialization reads the fibre at `b` as the original one reads the fibre at
the image point. -/
lemma linearEquivAt_pullback {B' : Type*} [TopologicalSpace B'] (e : Trivialization F (π F E))
    [e.IsLinear ℝ] (f : C(B', B)) {b : B'} (hb : b ∈ (e.pullback f).baseSet) :
    (e.pullback f).linearEquivAt ℝ b hb = e.linearEquivAt ℝ (f b) hb :=
  LinearEquiv.ext fun _ ↦ rfl

/-- Reading an orientation in a pulled-back trivialization is reading it in the original one at
the image point. -/
lemma mapOrientation_pullback {B' : Type*} [TopologicalSpace B'] (e : Trivialization F (π F E))
    [e.IsLinear ℝ] (f : C(B', B)) {b : B'} (hb : b ∈ (e.pullback f).baseSet)
    (o : Orientation ℝ (E (f b)) ι) :
    (e.pullback f).mapOrientation ι hb o = e.mapOrientation ι hb o :=
  congrArg (fun L ↦ Orientation.map ι L o) (e.linearEquivAt_pullback f hb)

attribute [simp] mapOrientation_neg

/-- Transporting an orientation of the model fibre back to the fibre commutes with negation. -/
@[simp]
lemma mapOrientation_symm_neg (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B}
    (hb : b ∈ e.baseSet) (o : Orientation ℝ F ι) :
    (e.mapOrientation ι hb).symm (-o) = -(e.mapOrientation ι hb).symm o := by
  rw [Equiv.symm_apply_eq, mapOrientation_neg, Equiv.apply_symm_apply]

/-- Reading a fibre orientation in a trivialization commutes with reindexing it. -/
@[simp]
lemma mapOrientation_reindex {ι' : Type*} (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {b : B} (hb : b ∈ e.baseSet) (f : ι ≃ ι') (o : Orientation ℝ (E b) ι) :
    e.mapOrientation ι' hb (Orientation.reindex ℝ (E b) f o) =
      Orientation.reindex ℝ F f (e.mapOrientation ι hb o) :=
  Orientation.map_reindex _ f o

/-- The coordinate change between two linear trivializations of a bundle of finite rank is
continuous on the common base set; no atlas is asked. -/
lemma continuousOn_coordChangeL [FiniteDimensional ℝ F] (e e' : Trivialization F (π F E))
    [e.IsLinear ℝ] [e'.IsLinear ℝ] :
    ContinuousOn (fun b ↦ (e.coordChangeL ℝ e' b : F →L[ℝ] F)) (e.baseSet ∩ e'.baseSet) := by
  refine continuousOn_clm_apply.2 fun y ↦ ?_
  have hsymm : ContinuousOn (fun b ↦ e.toOpenPartialHomeomorph.symm (b, y)) e.baseSet :=
    e.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn fun b hb ↦ e.mem_target.2 hb
  refine (((e'.continuousOn.comp (hsymm.mono inter_subset_left) fun b hb ↦ ?_).snd).congr
    fun b hb ↦ e.coordChangeL_apply' e' hb y)
  rw [e'.mem_source, e.proj_symm_apply' hb.1]
  exact hb.2

variable [Fintype ι]

/-- **Local constancy does not depend on the trivialization**: fibre orientations locally constant
near `b` in one linear trivialization are locally constant near `b` in any other, in the degree of
the rank. The coordinate change has a continuous nonvanishing determinant. -/
lemma eventually_mapOrientation_eq_of_eventually (hι : Fintype.card ι = finrank ℝ F)
    (e e' : Trivialization F (π F E)) [e.IsLinear ℝ] [e'.IsLinear ℝ]
    {o : ∀ b, Orientation ℝ (E b) ι} {b : B} (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)
    (h : ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ e.baseSet,
      e.mapOrientation ι hx (o x) = e.mapOrientation ι hb (o b)) :
    ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ e'.baseSet,
      e'.mapOrientation ι hx (o x) = e'.mapOrientation ι hb' (o b) := by
  have hU : e.baseSet ∩ e'.baseSet ∈ 𝓝 b :=
    (e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hb, hb'⟩
  rcases isEmpty_or_nonempty ι with hι' | hι'
  · filter_upwards [h, hU] with x hx hxU hxe
    rw [mapOrientation_eq_map_coordChangeL e e' hxU.1 hxe,
      mapOrientation_eq_map_coordChangeL e e' hb hb', hx hxU.1, Orientation.map_of_isEmpty,
      Orientation.map_of_isEmpty]
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (hι ▸ Fintype.card_pos)
  set d : B → ℝ := fun x ↦ LinearMap.det ((e.coordChangeL ℝ e' x).toLinearEquiv : F →ₗ[ℝ] F)
  have hd : ContinuousAt d b :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((e.continuousOn_coordChangeL e').continuousAt hU)
  have hsign : ∀ᶠ x in 𝓝 b, (0 < d x ↔ 0 < d b) := by
    rcases ((LinearEquiv.isUnit_det' (e.coordChangeL ℝ e' b).toLinearEquiv).ne_zero :
        d b ≠ 0).lt_or_gt with hneg | hpos
    · exact (hd.eventually (gt_mem_nhds hneg)).mono fun x hx ↦
        ⟨fun hx' ↦ absurd hx' (not_lt.2 hx.le), fun hx' ↦ absurd hx' (not_lt.2 hneg.le)⟩
    · exact (hd.eventually (lt_mem_nhds hpos)).mono fun x hx ↦ ⟨fun _ ↦ hpos, fun _ ↦ hx⟩
  filter_upwards [h, hU, hsign] with x hx hxU hxs hxe
  rw [mapOrientation_eq_map_coordChangeL e e' hxU.1 hxe,
    mapOrientation_eq_map_coordChangeL e e' hb hb', hx hxU.1, Orientation.map_eq_ite _ _ hι,
    Orientation.map_eq_ite _ _ hι]
  exact if_congr hxs rfl rfl

end Bundle.Trivialization

namespace VectorBundleOrientation

variable [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

@[simp]
lemma coe_mk (o : ∀ b, Orientation ℝ (E b) ι) (ho) :
    ⇑(⟨o, ho⟩ : VectorBundleOrientation F E ι) = o :=
  rfl

@[ext]
lemma ext {o o' : VectorBundleOrientation F E ι} (h : ∀ b, o b = o' b) : o = o' :=
  DFunLike.ext _ _ h

lemma coe_injective : Function.Injective
    (DFunLike.coe : VectorBundleOrientation F E ι → ∀ b, Orientation ℝ (E b) ι) :=
  DFunLike.coe_injective

/-- Near each point, an orientation read in the preferred trivialization there is constant. -/
lemma eventually_mapOrientation_eq_trivializationAt (o : VectorBundleOrientation F E ι)
    (b : B) : ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ (trivializationAt F E b).baseSet,
      (trivializationAt F E b).mapOrientation ι hx (o x) =
        (trivializationAt F E b).mapOrientation ι (FiberBundle.mem_baseSet_trivializationAt' b)
          (o b) :=
  o.eventually_mapOrientation_eq' b

@[simp]
lemma neg_apply (o : VectorBundleOrientation F E ι) (b : B) : (-o) b = -o b :=
  rfl

protected lemma neg_neg (o : VectorBundleOrientation F E ι) : - -o = o :=
  ext fun b ↦ neg_neg (o b)

instance instInvolutiveNeg : InvolutiveNeg (VectorBundleOrientation F E ι) where
  neg_neg := VectorBundleOrientation.neg_neg

/-- Over a nonempty base, an orientation differs from the opposite orientation. -/
lemma ne_neg [Nonempty B] (o : VectorBundleOrientation F E ι) : o ≠ -o := fun h ↦
  Module.Ray.ne_neg_self (o (Classical.arbitrary B)) (by rw [← neg_apply, ← h])

variable (B) in
/-- The constant orientation `o` of the fibres of the trivial bundle `B × F`. -/
def trivial (o : Orientation ℝ F ι) : VectorBundleOrientation F (Bundle.Trivial B F) ι where
  toFun _ := o
  eventually_mapOrientation_eq' _ := Eventually.of_forall fun _ _ ↦ rfl

@[simp]
lemma trivial_apply (o : Orientation ℝ F ι) (b : B) : trivial B o b = o :=
  rfl

@[simp]
lemma neg_trivial (o : Orientation ℝ F ι) : -trivial B o = trivial B (-o) :=
  ext fun _ ↦ rfl

variable (B) in
/-- The trivialization of the trivial bundle `B × F` reads every orientation of a fibre as the
same orientation of `F`. -/
@[simp]
lemma _root_.Bundle.Trivial.mapOrientation_trivialization {b : B}
    (hb : b ∈ (Bundle.Trivial.trivialization B F).baseSet) (o : Orientation ℝ F ι) :
    (Bundle.Trivial.trivialization B F).mapOrientation ι hb o = o := by
  have h : (Bundle.Trivial.trivialization B F).linearEquivAt ℝ b hb = LinearEquiv.refl ℝ F :=
    LinearEquiv.ext fun v ↦ by simp [Trivialization.linearEquivAt_apply]
  rw [Trivialization.mapOrientation_apply, h, Orientation.map_refl, Equiv.refl_apply]

section Pullback

variable {B' : Type*} [TopologicalSpace B'] (f : C(B', B))

/-- **The pullback of an orientation** along a continuous map `f : B' → B`: the fibre of `f*E` over
`b'` is oriented as the fibre of `E` over `f b'`. -/
def pullback (o : VectorBundleOrientation F E ι) : VectorBundleOrientation F ((⇑f) *ᵖ E) ι where
  toFun b' := o (f b')
  eventually_mapOrientation_eq' b' := by
    filter_upwards [f.continuous.continuousAt.eventually
      (o.eventually_mapOrientation_eq' (f b'))] with x hx hx'
    exact ((trivializationAt F E (f b')).mapOrientation_pullback f hx' _).trans <|
      (hx _).trans ((trivializationAt F E (f b')).mapOrientation_pullback f _ _).symm

@[simp]
lemma pullback_apply (o : VectorBundleOrientation F E ι) (b' : B') :
    o.pullback f b' = o (f b') :=
  rfl

@[simp]
lemma pullback_neg (o : VectorBundleOrientation F E ι) : (-o).pullback f = -o.pullback f :=
  ext fun _ ↦ rfl

end Pullback

section Reindex

variable {ι' : Type*}

/-- **Reindexing an orientation** along an equivalence of index types, fibre by fibre. -/
def reindex (f : ι ≃ ι') : VectorBundleOrientation F E ι ≃ VectorBundleOrientation F E ι' where
  toFun o := ⟨fun b ↦ Orientation.reindex ℝ (E b) f (o b), fun b ↦
    (o.eventually_mapOrientation_eq' b).mono fun _ hx hx' ↦ by
      rw [Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply,
        Orientation.map_reindex, Orientation.map_reindex]
      exact congrArg _ (hx hx')⟩
  invFun o := ⟨fun b ↦ Orientation.reindex ℝ (E b) f.symm (o b), fun b ↦
    (o.eventually_mapOrientation_eq' b).mono fun _ hx hx' ↦ by
      rw [Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply,
        Orientation.map_reindex, Orientation.map_reindex]
      exact congrArg _ (hx hx')⟩
  left_inv o := ext fun b ↦ by
    simp only [coe_mk, ← Orientation.reindex_symm, Equiv.symm_apply_apply]
  right_inv o := ext fun b ↦ by
    simp only [coe_mk, ← Orientation.reindex_symm, Equiv.apply_symm_apply]

@[simp]
lemma reindex_apply (f : ι ≃ ι') (o : VectorBundleOrientation F E ι) (b : B) :
    reindex f o b = Orientation.reindex ℝ (E b) f (o b) :=
  rfl

@[simp]
lemma reindex_symm (f : ι ≃ ι') :
    (reindex f : VectorBundleOrientation F E ι ≃ _).symm = reindex f.symm :=
  rfl

@[simp]
lemma reindex_neg (f : ι ≃ ι') (o : VectorBundleOrientation F E ι) :
    reindex f (-o) = -reindex f o :=
  ext fun b ↦ Module.Ray.map_neg _ (o b)

@[simp]
lemma reindex_refl :
    (reindex (Equiv.refl ι) : VectorBundleOrientation F E ι ≃ _) = Equiv.refl _ :=
  Equiv.ext fun o ↦ ext fun b ↦ by
    rw [reindex_apply, Orientation.reindex_refl, Equiv.refl_apply, Equiv.refl_apply]

lemma reindex_trans {ι'' : Type*} (f : ι ≃ ι') (f' : ι' ≃ ι'')
    (o : VectorBundleOrientation F E ι) : reindex (f.trans f') o = reindex f' (reindex f o) :=
  ext fun b ↦ Orientation.reindex_trans f f' (o b)

/-- Reindexing commutes with pullback along a continuous map of bases. -/
@[simp]
lemma pullback_reindex {B' : Type*} [TopologicalSpace B'] (g : C(B', B)) (f : ι ≃ ι')
    (o : VectorBundleOrientation F E ι) : (reindex f o).pullback g = reindex f (o.pullback g) :=
  ext fun _ ↦ rfl

/-- Reindexing a constant orientation of a trivial bundle reindexes the constant. -/
@[simp]
lemma reindex_trivial (f : ι ≃ ι') (o : Orientation ℝ F ι) :
    reindex f (trivial B o) = trivial B (Orientation.reindex ℝ F f o) :=
  ext fun _ ↦ rfl

end Reindex

/-- The set of points where two orientations agree is open. -/
lemma isOpen_setOf_eq (o o' : VectorBundleOrientation F E ι) : IsOpen {b | o b = o' b} := by
  refine isOpen_iff_mem_nhds.2 fun b hb ↦ ?_
  filter_upwards [o.eventually_mapOrientation_eq' b, o'.eventually_mapOrientation_eq' b,
    (trivializationAt F E b).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' b)]
    with x hx hx' hxs
  exact (Trivialization.mapOrientation ι _ hxs).injective
    ((hx hxs).trans ((congrArg _ hb).trans (hx' hxs).symm))

/-- Over a preconnected base, an orientation of a trivial bundle is the constant orientation given
by its value at any point, in every degree: read in `F`, it is locally constant. -/
lemma eq_trivial [PreconnectedSpace B] (o : VectorBundleOrientation F (Bundle.Trivial B F) ι)
    (b : B) : o = trivial B (o b) := by
  have hlc : IsLocallyConstant (Y := Orientation ℝ F ι) fun x ↦ o x :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦
      (isOpen_setOf_eq o (trivial B (o x))).mem_nhds (trivial_apply _ x).symm
  exact ext fun x ↦ hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ b)


section Positive

variable [IsEmpty ι]

variable (F E ι) in
/-- **The positive orientation** of a bundle oriented by an empty index type: every fibre carries
`positiveOrientation`, the orientation of its empty basis. For a bundle of rank zero it is the
canonical orientation. -/
def positive : VectorBundleOrientation F E ι where
  toFun _ := positiveOrientation
  eventually_mapOrientation_eq' _ := Eventually.of_forall fun _ _ ↦ by
    rw [Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply,
      Orientation.map_positiveOrientation_of_isEmpty,
      Orientation.map_positiveOrientation_of_isEmpty]

variable (F E ι) in
@[simp]
lemma positive_apply (b : B) : positive F E ι b = positiveOrientation :=
  rfl

/-- The pullback of the positive orientation is the positive orientation of the pullback bundle. -/
@[simp]
lemma pullback_positive {B' : Type*} [TopologicalSpace B'] (f : C(B', B)) :
    (positive F E ι).pullback f = positive F ((⇑f) *ᵖ E) ι :=
  ext fun _ ↦ rfl

/-- At every point, an orientation indexed by an empty type is the positive orientation of the
fibre or its opposite. -/
lemma eq_positiveOrientation_or_eq_neg (o : VectorBundleOrientation F E ι) (b : B) :
    o b = positiveOrientation ∨ o b = -positiveOrientation := by
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) b
  have hpos : (trivializationAt F E b).mapOrientation ι hb positiveOrientation =
      positiveOrientation :=
    Orientation.map_positiveOrientation_of_isEmpty _ _
  rcases ((trivializationAt F E b).mapOrientation ι hb (o b)).eq_or_eq_neg_of_isEmpty with h | h
  · exact Or.inl (((trivializationAt F E b).mapOrientation ι hb).injective (h.trans hpos.symm))
  · refine Or.inr (((trivializationAt F E b).mapOrientation ι hb).injective ?_)
    rw [h, Trivialization.mapOrientation_neg, hpos]

/-- An orientation indexed by an empty type is positive on a clopen set of the base, and
`-positiveOrientation` on its complement. -/
lemma isClopen_setOf_eq_positiveOrientation (o : VectorBundleOrientation F E ι) :
    IsClopen {b | o b = positiveOrientation} := by
  have hcompl : {b | o b = positiveOrientation}ᶜ = {b | o b = (-positive F E ι) b} := by
    ext b
    rcases o.eq_positiveOrientation_or_eq_neg b with hb | hb
    · exact iff_of_false (fun h ↦ h hb) fun h ↦ Module.Ray.ne_neg_self _ (hb.symm.trans h)
    · exact iff_of_true (fun h ↦ Module.Ray.ne_neg_self _ (h.symm.trans hb)) hb
  exact ⟨isOpen_compl_iff.1 (hcompl ▸ o.isOpen_setOf_eq (-positive F E ι)),
    o.isOpen_setOf_eq (positive F E ι)⟩

end Positive

section Fintype

variable [Fintype ι]

/-- **An orientation is locally constant in every trivialization of the atlas**, not only in the
preferred ones. -/
lemma eventually_mapOrientation_eq (hι : Fintype.card ι = finrank ℝ F)
    (o : VectorBundleOrientation F E ι) (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    {b : B} (hb : b ∈ e.baseSet) :
    ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ e.baseSet, e.mapOrientation ι hx (o x) = e.mapOrientation ι hb (o b) :=
  (trivializationAt F E b).eventually_mapOrientation_eq_of_eventually hι e
    (FiberBundle.mem_baseSet_trivializationAt' b) hb (o.eventually_mapOrientation_eq' b)

/-- On a preconnected subset of the base set of a trivialization of the atlas, an orientation reads
as a single orientation of the model fibre. -/
lemma mapOrientation_eq_of_isPreconnected (hι : Fintype.card ι = finrank ℝ F)
    (o : VectorBundleOrientation F E ι) (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    {s : Set B} (hs : IsPreconnected s) (hse : s ⊆ e.baseSet) {x y : B} (hx : x ∈ s)
    (hy : y ∈ s) : e.mapOrientation ι (hse hx) (o x) = e.mapOrientation ι (hse hy) (o y) := by
  have := isPreconnected_iff_preconnectedSpace.1 hs
  have hlc : IsLocallyConstant fun z : s ↦ e.mapOrientation ι (hse z.2) (o z) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z ↦
      ((continuous_subtype_val.tendsto z).eventually
        (o.eventually_mapOrientation_eq hι e (hse z.2))).mono fun w hw ↦ hw (hse w.2)
  exact hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- **A criterion for non-orientability.** If trivializations `e`, `e'` of the atlas are defined
over preconnected sets `s`, `s'` both containing `x` and `y`, and the coordinate change from `e` to
`e'` has positive determinant at `x` and negative determinant at `y`, the bundle has no
orientation in the degree of its rank. -/
lemma isEmpty_of_det_coordChangeL_pos_of_neg (hι : Fintype.card ι = finrank ℝ F)
    (e e' : Trivialization F (π F E)) [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    {s s' : Set B} (hs : IsPreconnected s) (hs' : IsPreconnected s') (hse : s ⊆ e.baseSet)
    (hse' : s' ⊆ e'.baseSet) {x y : B} (hx : x ∈ s) (hx' : x ∈ s') (hy : y ∈ s) (hy' : y ∈ s')
    (hpos : 0 < LinearMap.det ((e.coordChangeL ℝ e' x).toLinearEquiv : F →ₗ[ℝ] F))
    (hneg : LinearMap.det ((e.coordChangeL ℝ e' y).toLinearEquiv : F →ₗ[ℝ] F) < 0) :
    IsEmpty (VectorBundleOrientation F E ι) := by
  refine ⟨fun o ↦ ?_⟩
  have : FiniteDimensional ℝ F := by
    by_contra hF
    rw [LinearMap.det_eq_one_of_not_module_finite hF] at hneg
    exact zero_lt_one.not_gt hneg
  have h := o.mapOrientation_eq_of_isPreconnected hι e hs hse hx hy
  have h' := o.mapOrientation_eq_of_isPreconnected hι e' hs' hse' hx' hy'
  rw [Trivialization.mapOrientation_eq_map_coordChangeL e e' (hse hx) (hse' hx'),
    Trivialization.mapOrientation_eq_map_coordChangeL e e' (hse hy) (hse' hy'),
    (Orientation.map_eq_iff_det_pos _ _ hι).2 hpos,
    (Orientation.map_eq_neg_iff_det_neg _ _ hι).2 hneg, h] at h'
  exact Module.Ray.ne_neg_self _ h'

/-- An orientation from fibre orientations that are locally constant near each point `b` when read
in some trivialization `e b` of the atlas whose base set contains `b`. -/
def ofEventually (hι : Fintype.card ι = finrank ℝ F) (o : ∀ b, Orientation ℝ (E b) ι)
    (e : B → Trivialization F (π F E)) [∀ b, MemTrivializationAtlas (e b)]
    (he : ∀ b, b ∈ (e b).baseSet)
    (ho : ∀ b, ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ (e b).baseSet,
      (e b).mapOrientation ι hx (o x) = (e b).mapOrientation ι (he b) (o b)) :
    VectorBundleOrientation F E ι where
  toFun := o
  eventually_mapOrientation_eq' b :=
    (e b).eventually_mapOrientation_eq_of_eventually hι (trivializationAt F E b) (he b)
      (FiberBundle.mem_baseSet_trivializationAt' b) (ho b)

@[simp]
lemma coe_ofEventually (hι : Fintype.card ι = finrank ℝ F) (o : ∀ b, Orientation ℝ (E b) ι)
    (e : B → Trivialization F (π F E)) [∀ b, MemTrivializationAtlas (e b)]
    (he : ∀ b, b ∈ (e b).baseSet) (ho) : ⇑(ofEventually hι o e he ho) = o :=
  rfl

/-- In the degree of the rank, two orientations of a fibre that differ are opposite. -/
lemma eq_neg_of_ne (hι : Fintype.card ι = finrank ℝ F) (o o' : VectorBundleOrientation F E ι)
    {b : B} (hb : o b ≠ o' b) : o b = -o' b := by
  have hmem := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) b
  set L := (trivializationAt F E b).mapOrientation ι hmem
  refine L.injective ?_
  rw [Trivialization.mapOrientation_neg]
  have hne : L (o b) ≠ L (o' b) := fun h ↦ hb (L.injective h)
  rcases isEmpty_or_nonempty ι with hι' | hι'
  · rcases (L (o b)).eq_or_eq_neg_of_isEmpty with h₁ | h₁ <;>
      rcases (L (o' b)).eq_or_eq_neg_of_isEmpty with h₂ | h₂
    · exact absurd (h₁.trans h₂.symm) hne
    · rw [h₁, h₂]
      exact (neg_neg (positiveOrientation : Orientation ℝ F ι)).symm
    · rw [h₁, h₂]
    · exact absurd (h₁.trans h₂.symm) hne
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (hι ▸ Fintype.card_pos)
  exact ((L (o b)).ne_iff_eq_neg (L (o' b)) hι).1 hne

/-- **Over a preconnected base two orientations agree or are opposite** (Bourbaki, *Variétés*
10.2.3, for real vector bundles of finite rank over a topological space), in the degree of the
rank. -/
lemma eq_or_eq_neg [PreconnectedSpace B] (hι : Fintype.card ι = finrank ℝ F)
    (o o' : VectorBundleOrientation F E ι) : o = o' ∨ o = -o' := by
  have hcompl : {b | o b = o' b}ᶜ = {b | o b = (-o') b} := by
    ext b
    exact ⟨fun h ↦ eq_neg_of_ne hι o o' h,
      fun h h' ↦ Module.Ray.ne_neg_self (o' b) (h'.symm.trans h)⟩
  have hS : IsClopen {b | o b = o' b} :=
    ⟨isOpen_compl_iff.1 (hcompl ▸ isOpen_setOf_eq o (-o')), isOpen_setOf_eq o o'⟩
  rcases isClopen_iff.1 hS with hS | hS
  · exact Or.inr (ext fun b ↦ eq_neg_of_ne hι o o' fun hb ↦ (hS ▸ hb : b ∈ (∅ : Set B)))
  · exact Or.inl (ext fun b ↦ (hS.symm ▸ mem_univ b : b ∈ {b | o b = o' b}))

end Fintype

end VectorBundleOrientation
