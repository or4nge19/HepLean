/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Density
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.Inclusion
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Constructions
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Orientation

/-!
# Orientations on subsets of a manifold

The frame sign criterion `Manifold.IsOrientationOn` describes a bundle orientation.

## i. Overview

On a
subset we use the pullback of the ambient tangent bundle. On an open subset the same criterion
describes the tangent bundle of the open submanifold, with its own preferred trivializations.

## ii. Key results

* `VectorBundleOrientation.exists_iff_isOrientationOn_subtype` works on any subset.
* `VectorBundleOrientation.exists_iff_isOrientationOn_opens` uses the open submanifold.
* `VectorBundleOrientation.eventually_eq_of_mem` gives the chart transport formula on the
  ambient manifold, for any pointwise representative of the orientation.
* `DifferentialForm.twistedExtDeriv_eq_extDeriv` reads a twisted derivative locally.

## iii. Table of contents

- A. Orientations on subsets of a manifold

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.2.3–10.2.4.
-/

/-!
## A. Orientations on subsets of a manifold
-/

@[expose] public section

open Bundle Filter Function Module Set Topology
open scoped Manifold ContDiff

section Linear

variable {V V' ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

/-- The frame sign against a transported orientation is the frame sign of the frame carried
back. -/
lemma Orientation.frameSign_map (f : V ≃ₗ[ℝ] V') (o : Orientation ℝ V ι) (v : ι → V') :
    (Orientation.map ι f o).frameSign v = o.frameSign (⇑f.symm ∘ v) := by
  conv_lhs => rw [← Module.Ray.someVector_ray o]
  rw [Orientation.map_apply, Orientation.frameSign_rayOfNeZero, Orientation.frameSign]
  rfl

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- The tangent bundle trivialization at `x₀`, read at `x` in the chart, is the transition from
the chart at `x` to the chart at `x₀`. -/
lemma TangentBundle.coe_continuousLinearEquivAt_trivializationAt {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ⇑((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x hx) =
      ⇑(tangentCoordChange I x x₀ x) := by
  rw [Trivialization.coe_continuousLinearEquivAt_eq,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I) (M := M) hx]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The inverse of the tangent bundle trivialization at `x₀`, read at `x` in the chart, is the
transition from the chart at `x₀` to the chart at `x`. -/
lemma TangentBundle.coe_continuousLinearEquivAt_trivializationAt_symm {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ⇑((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x hx).symm =
      ⇑(tangentCoordChange I x₀ x x) := by
  rw [Trivialization.symm_continuousLinearEquivAt_eq,
    TangentBundle.symmL_trivializationAt_eq_core (I := I) (M := M) hx]
  rfl

omit [FiniteDimensional ℝ E] in
/-- `TangentBundle.coe_continuousLinearEquivAt_trivializationAt` for the linear equivalence. -/
lemma TangentBundle.coe_linearEquivAt_trivializationAt {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ⇑((trivializationAt E (TangentSpace I) x₀).linearEquivAt ℝ x hx) =
      ⇑(tangentCoordChange I x x₀ x) :=
  TangentBundle.coe_continuousLinearEquivAt_trivializationAt I hx

omit [FiniteDimensional ℝ E] in
/-- `TangentBundle.coe_continuousLinearEquivAt_trivializationAt_symm` for the linear
equivalence. -/
lemma TangentBundle.coe_linearEquivAt_trivializationAt_symm {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ⇑((trivializationAt E (TangentSpace I) x₀).linearEquivAt ℝ x hx).symm =
      ⇑(tangentCoordChange I x₀ x x) :=
  TangentBundle.coe_continuousLinearEquivAt_trivializationAt_symm I hx

omit [FiniteDimensional ℝ E] in
/-- A chart transition and the reverse transition have determinants of one sign: their
composite is the identity. -/
lemma Manifold.sign_det_tangentCoordChange_comm {a b y : M}
    (hy : y ∈ (extChartAt I a).source ∩ (extChartAt I b).source) :
    SignType.sign (tangentCoordChange I a b y).det =
      SignType.sign (tangentCoordChange I b a y).det := by
  have h : (tangentCoordChange I b a y).comp (tangentCoordChange I a b y) =
      ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v ↦ (tangentCoordChange_comp ⟨hy, hy.1⟩).trans
      (tangentCoordChange_self hy.1)
  have hd : (tangentCoordChange I b a y).det * (tangentCoordChange I a b y).det = 1 :=
    (LinearMap.det_comp _ _).symm.trans
      ((congrArg ContinuousLinearMap.det h).trans LinearMap.det_id)
  rcases lt_trichotomy (tangentCoordChange I a b y).det 0 with h₁ | h₁ | h₁
  · rw [sign_neg h₁, sign_neg (neg_of_mul_pos_left (hd ▸ one_pos) h₁.le)]
  · rw [h₁, mul_zero] at hd
    exact absurd hd zero_ne_one
  · rw [sign_pos h₁, sign_pos (pos_of_mul_pos_left (hd ▸ one_pos) h₁.le)]

variable [Fact (finrank ℝ E = n)]

/-- Near `x` in an open `U`, an orientation on `U` is its value at `x` carried by the sign of the
preferred chart transition: the frame sign against the chart at `x` is continuous with values in
`{-1, 0, 1}` and `± 1` at `x`. -/
lemma Manifold.IsOrientationOn.eventually_eq
    {o : M → Orientation ℝ E (Fin n)} {U : Set M} (ho : Manifold.IsOrientationOn I o U)
    (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, (if 0 < (tangentCoordChange I x y y).det then o x else -o x) = o y := by
  have hx0 : ⇑(tangentCoordChange I x x x) ∘ ⇑(finBasisOfFinrankEq ℝ E
      (Fact.out : finrank ℝ E = n)) = ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) :=
    funext fun _ ↦ tangentCoordChange_self (mem_extChartAt_source x)
  filter_upwards [((ho x).continuousAt (inter_mem (chart_source_mem_nhds H x)
    (hU.mem_nhds hx))).eventually_mem (Metric.ball_mem_nhds _ one_pos)] with y hy
  rw [Metric.mem_ball, Real.dist_eq, hx0, Orientation.frameSign_comp] at hy
  rcases lt_trichotomy (tangentCoordChange I x y y).det 0 with hd | hd | hd
  · rw [ite_eq_right (not_lt.2 hd.le)]
    rw [sign_neg hd, SignType.coe_neg, SignType.coe_one, neg_one_mul,
      ← Orientation.frameSign_neg] at hy
    rw [← Orientation.eq_of_frameSign_eq (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
      (Orientation.frameSign_eq_of_abs_sub_lt_one hy), neg_neg (o y)]
  · rw [hd, sign_zero, SignType.coe_zero, zero_mul, zero_sub, abs_neg,
      Orientation.frameSign] at hy
    rcases ((o x).someVector_apply_basis_ne_zero
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))).lt_or_gt with h | h
    · rw [sign_neg h] at hy
      norm_num at hy
    · rw [sign_pos h] at hy
      norm_num at hy
  · rw [ite_eq_left hd]
    rw [sign_pos hd, SignType.coe_one, one_mul] at hy
    exact (Orientation.eq_of_frameSign_eq (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
      (Orientation.frameSign_eq_of_abs_sub_lt_one hy)).symm

/-- The pointwise orientation of an orientation of the tangent bundle is an orientation of `M`
in the sense of `Manifold.IsOrientationOn`. -/
lemma VectorBundleOrientation.isOrientationOn_univ
    (o : VectorBundleOrientation E (TangentSpace I : M → Type _) (Fin n)) :
    Manifold.IsOrientationOn I (fun x ↦ (o x : _root_.Orientation ℝ E (Fin n))) univ := by
  intro x₀ y hy
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  set T := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hread : ∀ z (hz : z ∈ T.baseSet),
      (o z : _root_.Orientation ℝ E (Fin n)).frameSign (⇑(tangentCoordChange I x₀ z z) ∘ ⇑e) =
        (T.mapOrientation (Fin n) hz (o z)).frameSign e :=
    fun z hz ↦ (congrArg (o z : _root_.Orientation ℝ E (Fin n)).frameSign (congrArg (· ∘ ⇑e)
      (TangentBundle.coe_linearEquivAt_trivializationAt_symm I hz).symm)).trans
        (Orientation.frameSign_map (T.linearEquivAt ℝ z hz) (o z) e).symm
  refine (continuousWithinAt_const (b := (T.mapOrientation (Fin n) hy.1 (o y)).frameSign
    e)).congr_of_eventuallyEq ?_ (hread y hy.1)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (o.eventually_mapOrientation_eq ((Fintype.card_fin n).trans (Fact.out : finrank ℝ E = n).symm)
      T hy.1), self_mem_nhdsWithin] with z hz hzs
  exact (hread z hzs.1).trans (congrArg (Orientation.frameSign · ⇑e) (hz hzs.1))

/-- A pointwise orientation `o` whose frame sign is continuous in the charts
(`Manifold.IsOrientationOn I o univ`) is an orientation of the tangent bundle. -/
def Manifold.IsOrientationOn.toVectorBundleOrientation
    {o : M → _root_.Orientation ℝ E (Fin n)} (ho : Manifold.IsOrientationOn I o univ) :
    VectorBundleOrientation E (TangentSpace I : M → Type _) (Fin n) where
  toFun := o
  eventually_mapOrientation_eq' b₀ := by
    have hcard : Fintype.card (Fin n) = finrank ℝ E :=
      (Fintype.card_fin n).trans (Fact.out : finrank ℝ E = n).symm
    have hmap : ∀ x (hx : x ∈ (trivializationAt E (TangentSpace I : M → Type _) b₀).baseSet),
        (trivializationAt E (TangentSpace I : M → Type _) b₀).mapOrientation (Fin n) hx (o x) =
          if 0 < (tangentCoordChange I x b₀ x).det then o x else -o x := fun x hx ↦
      (Orientation.map_eq_ite (M := E) (o x) ((trivializationAt E (TangentSpace I : M → Type _)
        b₀).linearEquivAt ℝ x hx : E ≃ₗ[ℝ] E) hcard).trans
          (if_congr (iff_of_eq (congrArg (0 < ·) (congrArg LinearMap.det (LinearMap.ext fun v ↦
            congrFun (TangentBundle.coe_linearEquivAt_trivializationAt I hx) v))))
            rfl rfl)
    have hid : (tangentCoordChange I b₀ b₀ b₀).det = 1 := by
      rw [ContinuousLinearMap.ext (g := ContinuousLinearMap.id ℝ E) fun v ↦
        tangentCoordChange_self (mem_extChartAt_source b₀)]
      exact LinearMap.det_id
    filter_upwards [ho.eventually_eq I isOpen_univ (mem_univ b₀),
      chart_source_mem_nhds H b₀] with x hx hxs hxb
    refine (hmap x hxb).trans (Eq.trans ?_
      (hmap b₀ (FiberBundle.mem_baseSet_trivializationAt' b₀)).symm)
    have hmem : x ∈ (extChartAt I b₀).source ∩ (extChartAt I x).source :=
      ⟨by rw [extChartAt_source]; exact hxs, mem_extChartAt_source x⟩
    have hsgn := Manifold.sign_det_tangentCoordChange_comm I hmem
    have hsame : 0 < (tangentCoordChange I x b₀ x).det ↔ 0 < (tangentCoordChange I b₀ x x).det :=
      by rcases (Manifold.det_tangentCoordChange_ne_zero I hmem).lt_or_gt with hd | hd
         · rw [sign_neg hd] at hsgn
           exact iff_of_false (not_lt.2 (sign_eq_neg_one_iff.1 hsgn.symm).le) (not_lt.2 hd.le)
         · rw [sign_pos hd] at hsgn
           exact iff_of_true (sign_eq_one_iff.1 hsgn.symm) hd
    rw [hid, ite_eq_left one_pos, ← hx]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hsame.1 h₁) h₂
    · exact absurd (hsame.2 h₂) h₁
    · exact neg_neg (o b₀)

/-- The orientation built from the chart criterion has the given values. -/
@[simp]
lemma Manifold.IsOrientationOn.toVectorBundleOrientation_apply
    {o : M → _root_.Orientation ℝ E (Fin n)} (ho : Manifold.IsOrientationOn I o univ) (x : M) :
    ho.toVectorBundleOrientation I x = o x :=
  rfl

/-- **Orientations of `M` are continuous sections** (Bourbaki, *Variétés* 10.2.3–10.2.4): a
pointwise orientation is an orientation of the tangent bundle exactly when its frame sign is
continuous in the charts. -/
lemma VectorBundleOrientation.exists_iff_isOrientationOn
    (o : M → _root_.Orientation ℝ E (Fin n)) :
    (∃ o' : VectorBundleOrientation E (TangentSpace I : M → Type _) (Fin n), ∀ x, o' x = o x) ↔
      Manifold.IsOrientationOn I o univ := by
  refine ⟨fun ⟨o', ho'⟩ ↦ ?_, fun ho ↦ ⟨ho.toVectorBundleOrientation I, fun _ ↦ rfl⟩⟩
  have h := o'.isOrientationOn_univ I
  simp only [ho'] at h
  exact h

/-- A family is continuous in every chart as soon as its values locally agree with
transport from each point of the set. This works also at non-interior points. -/
lemma Manifold.isOrientationOn_of_eventually_eq
    {o : M → Orientation ℝ E (Fin n)} {s : Set M}
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x,
      (if 0 < (tangentCoordChange I x y y).det then o x else -o x) = o y) :
    Manifold.IsOrientationOn I o s := by
  intro c x hx
  let ξ := if 0 < (tangentCoordChange I c x x).det then o x else -o x
  have hc : x ∈ (extChartAt I c).source := by rw [extChartAt_source]; exact hx.1
  have hξ : (if 0 < (tangentCoordChange I c x x).det then ξ else -ξ) = o x := by
    unfold ξ
    split_ifs
    · rfl
    · exact neg_neg (o x)
  have ht := Manifold.eventually_ite_det_tangentCoordChange I hc ξ
  rw [hξ] at ht
  let e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  refine (continuousWithinAt_const (b := ξ.frameSign e)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [(h x hx.2).filter_mono (nhdsWithin_mono x inter_subset_right),
      eventually_nhdsWithin_of_eventually_nhds ht, self_mem_nhdsWithin] with y hy hty hys
    rw [← hy, hty]
    exact ξ.frameSign_ite_comp (Manifold.det_tangentCoordChange_ne_zero I
      ⟨by rw [extChartAt_source]; exact hys.1, mem_extChartAt_source y⟩) e
  · exact (congrArg (fun u ↦ Orientation.frameSign u (⇑(tangentCoordChange I c x x) ∘ ⇑e))
      hξ.symm).trans (ξ.frameSign_ite_comp
        (Manifold.det_tangentCoordChange_ne_zero I ⟨hc, mem_extChartAt_source x⟩) e)

/-- The tangent bundle admits an orientation on the source of each extended chart.
Transport the model orientation by the sign of the coordinate change. -/
lemma Manifold.exists_isOrientationOn_extChartAt (p : M) :
    ∃ o : M → Orientation ℝ E (Fin n), Manifold.IsOrientationOn I o (extChartAt I p).source := by
  let e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  refine ⟨fun y ↦ if 0 < (tangentCoordChange I p y y).det then e.orientation else -e.orientation,
    Manifold.isOrientationOn_of_eventually_eq I fun _ hy ↦ ?_⟩
  exact (Manifold.eventually_ite_det_tangentCoordChange I hy e.orientation).filter_mono
    nhdsWithin_le_nhds

/-- An orientation on an open submanifold transports any ambient pointwise representative
locally by the sign of the transition. No value outside the open set is prescribed. -/
lemma VectorBundleOrientation.eventually_eq_of_mem {U : TopologicalSpace.Opens M}
    (o : VectorBundleOrientation E (TangentSpace I : U → Type _) (Fin n))
    {o' : M → Orientation ℝ E (Fin n)} (ho' : ∀ x : U, o' x = o x) {x : M} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, (if 0 < (tangentCoordChange I x y y).det then o' x else -o' x) = o' y := by
  let u : U := ⟨x, hx⟩
  rw [← U.isOpenEmbedding'.map_nhds_eq u, eventually_map]
  filter_upwards [(o.isOrientationOn_univ I).eventually_eq I isOpen_univ (mem_univ u),
    chart_source_mem_nhds H u] with y hy hyu
  rw [TopologicalSpace.Opens.tangentCoordChange_subtype_val y hyu] at hy
  rw [ho' u, ho' y]
  exact hy

/-- On an open set the chart criterion is exactly the existence of an orientation of
the tangent bundle of the open submanifold with the prescribed values there. -/
lemma VectorBundleOrientation.exists_iff_isOrientationOn_opens (U : TopologicalSpace.Opens M)
    (o' : M → Orientation ℝ E (Fin n)) :
    (∃ o : VectorBundleOrientation E (TangentSpace I : U → Type _) (Fin n), ∀ x : U, o x = o' x) ↔
      Manifold.IsOrientationOn I o' U := by
  constructor
  · rintro ⟨o, ho⟩
    exact Manifold.isOrientationOn_of_eventually_eq I fun _ hx ↦
      eventually_nhdsWithin_of_eventually_nhds
        (o.eventually_eq_of_mem I (fun x ↦ (ho x).symm) hx)
  · intro h
    refine (VectorBundleOrientation.exists_iff_isOrientationOn I (fun x : U ↦ o' x)).2
      (Manifold.isOrientationOn_of_eventually_eq I fun x _ ↦ ?_)
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (h.eventually_eq I U.isOpen x.2), chart_source_mem_nhds H x] with y hy hyx
    rw [TopologicalSpace.Opens.tangentCoordChange_subtype_val y hyx]
    exact hy

/-- An orientation of an open submanifold has a pointwise representative on the ambient
manifold. No continuity is asserted off the open set. -/
lemma VectorBundleOrientation.exists_extension {U : TopologicalSpace.Opens M}
    (o : VectorBundleOrientation E (TangentSpace I : U → Type _) (Fin n)) :
    ∃ o' : M → Orientation ℝ E (Fin n), ∀ x : U, o' x = o x := by
  classical
  exact ⟨fun x ↦ if hx : x ∈ U then o ⟨x, hx⟩ else
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).orientation, fun x ↦ dite_eq_left x.2⟩

omit [FiniteDimensional ℝ E] [Fact (finrank ℝ E = n)] in
/-- In a tangent trivialization, the sign of a model basis is the sign of its chart frame. -/
lemma TangentBundle.frameSign_mapOrientation {x y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (ξ : Orientation ℝ E (Fin n)) (v : Fin n → E) :
    ((trivializationAt E (TangentSpace I) x).mapOrientation (Fin n) hy ξ).frameSign v =
      ξ.frameSign (⇑(tangentCoordChange I x y y) ∘ v) :=
  (Orientation.frameSign_map ((trivializationAt E (TangentSpace I) x).linearEquivAt ℝ y hy)
    ξ v).trans (congrArg ξ.frameSign (congrArg (· ∘ v)
      (TangentBundle.coe_linearEquivAt_trivializationAt_symm I hy)))

/-- On any subset, even one with no manifold structure, the chart criterion is the
orientation of the ambient tangent bundle pulled back along the inclusion. -/
lemma VectorBundleOrientation.exists_iff_isOrientationOn_subtype (s : Set M)
    (o' : M → Orientation ℝ E (Fin n)) :
    (∃ o : VectorBundleOrientation E (⇑(ContinuousMap.subtypeVal s) *ᵖ (TangentSpace I)) (Fin n),
      ∀ x : s, o x = o' x) ↔ Manifold.IsOrientationOn I o' s := by
  let f := ContinuousMap.subtypeVal s
  let T (c : M) := trivializationAt E (TangentSpace I : M → Type _) c
  let e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  have read : ∀ (c : M) (z : s) (hz : z ∈ ((T c).pullback f).baseSet),
      (((T c).pullback f).mapOrientation (Fin n) hz (o' z)).frameSign e =
        (o' z).frameSign (⇑(tangentCoordChange I c z z) ∘ ⇑e) :=
    fun c z hz ↦ (congrArg (Orientation.frameSign · ⇑e)
      ((T c).mapOrientation_pullback (ι := Fin n) f (b := z) hz (o' z))).trans
        (TangentBundle.frameSign_mapOrientation I (x := c) (y := (z : M)) hz (o' z) e)
  constructor
  · rintro ⟨o, ho⟩ c y hy
    let x : s := ⟨y, hy.2⟩
    have hev : ∀ᶠ z in 𝓝[s] y, z ∈ (chartAt H c).source →
        (o' z).frameSign (⇑(tangentCoordChange I c z z) ∘ ⇑e) =
          (o' y).frameSign (⇑(tangentCoordChange I c y y) ∘ ⇑e) := by
      refine (eventually_nhds_subtype_iff s x _).1 ?_
      filter_upwards [o.eventually_mapOrientation_eq
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ E = n).symm)
        ((T c).pullback f) (b := x) hy.1] with z hz hzc
      have he := (congrArg (((T c).pullback f).mapOrientation (Fin n) (b := z) hzc)
        (ho z).symm).trans ((hz hzc).trans
          (congrArg (((T c).pullback f).mapOrientation (Fin n) (b := x) hy.1) (ho x)))
      exact (read c z hzc).symm.trans
        ((congrArg (Orientation.frameSign · ⇑e) he).trans (read c x hy.1))
    refine (continuousWithinAt_const
      (b := (o' y).frameSign (⇑(tangentCoordChange I c y y) ∘ ⇑e))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [hev.filter_mono (nhdsWithin_mono y inter_subset_right),
      self_mem_nhdsWithin] with z hz hzs
    exact hz hzs.1
  · intro h
    refine ⟨⟨fun x ↦ o' x, fun x ↦ ?_⟩, fun _ ↦ rfl⟩
    have hc := (h x x ⟨mem_chart_source H (x : M), x.2⟩).tendsto.eventually_mem
      (Metric.ball_mem_nhds _ one_pos)
    rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
      (chart_source_mem_nhds H (x : M)))] at hc
    filter_upwards [(eventually_nhds_subtype_iff s x _).2 hc] with y hy hyx
    refine Orientation.eq_of_frameSign_eq e ?_
    rw [Metric.mem_ball, Real.dist_eq] at hy
    refine (read x y hyx).trans (Eq.trans ?_ (read x x (mem_chart_source H (x : M))).symm)
    exact Orientation.frameSign_eq_of_abs_sub_lt_one hy

/-- With an orientation on the open submanifold, the twisted derivative agrees with the
ordinary derivative of the reading in any pointwise representative. -/
lemma DifferentialForm.twistedExtDeriv_eq_extDeriv
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
    {η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    {U : TopologicalSpace.Opens M}
    (o : VectorBundleOrientation E (TangentSpace I : U → Type _) (Fin n))
    {o' : M → Orientation ℝ E (Fin n)} (ho' : ∀ x : U, o' x = o x) {x : M} (hx : x ∈ U) :
    DifferentialForm.twistedExtDeriv I η x (o' x) =
      DifferentialForm.extDeriv I (fun y ↦ η y (o' y)) x :=
  DifferentialForm.extDeriv_congr_of_eventuallyEq I
    ((o.eventually_eq_of_mem I ho' hx).mono fun y hy ↦ by simp only [hy])
