/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IsManifold.ExtChartAt
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.OrientationOn

/-!
# Orientations and volume forms

An orientation on an open set orients its tangent bundle.

## i. Overview

On any subset the same data
orient the pullback of the ambient tangent bundle along the inclusion.

**Implementation notes**

The volume form of `VectorBundleOrientation.exists_differentialForm` glues the chart
determinants of the orientation by a smooth partition of unity; the sign is preserved because
the top forms of one orientation form a convex set (`Orientation.convex_setOf_frameSign_eq`). The
hypotheses `T2Space`, `SigmaCompactSpace` and class `∞` are those of
`SmoothPartitionOfUnity.exists_isSubordinate`.

## ii. Key results

* `VectorBundleOrientation.exists_of_frameSign_eq_sign` constructs an orientation from the
  sign of a top form continuous on a subset.
* `VectorBundleOrientation.exists_differentialForm` realizes an orientation on an open set
  by a smooth top form on each closed subset in a Hausdorff σ-compact smooth manifold.
* `VectorBundleOrientation.nonempty_iff_exists_smooth_ne_zero` characterizes orientability
  by the existence of a nowhere vanishing smooth top form.
* `VectorBundleOrientation.exists_of_det_nonneg` constructs a bundle orientation from charts
  with nonnegative transition determinants.

## iii. Table of contents

- A. Orientations and volume forms

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.2.3 and
  10.2.4.
-/

/-!
## A. Orientations and volume forms
-/

@[expose] public section

open Set Module Function Bundle
open scoped Manifold Topology ContDiff

noncomputable section

section Trivialization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}

/-- The preferred trivialization of the form bundle at `x`, inverted at `y` in its chart domain:
the model map `α` read on frames carried from the tangent space at `y` into the chart at `x`. -/
lemma DifferentialForm.trivializationAt_symm_apply {x y : M}
    (hy : y ∈ (chartAt H x).source) (α : E [⋀^Fin k]→L[𝕜] F) (v : Fin k → E) :
    ((trivializationAt (E [⋀^Fin k]→L[𝕜] F) (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[𝕜]
      (Trivial M F x)) x).symm y α v : F) = α (⇑(tangentCoordChange I y x y) ∘ v) := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap,
    Trivialization.continuousAlternatingMap_symm_apply _ _ (by simpa using hy) α]
  simp [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy]
  rfl

end Trivialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- **A top form orients where it is continuous** (Bourbaki, *Variétés* 10.2.3): if `μ` is
continuous on `U` and `o` signs every frame as `μ` does on `U`, then `o` is an orientation on
`U`. Such a `μ` vanishes nowhere on `U`, and `o x = rayOfNeZero ℝ (μ x) _` qualifies
(`Orientation.frameSign_rayOfNeZero`). -/
lemma VectorBundleOrientation.exists_of_frameSign_eq_sign [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)]
    {μ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Trivial M ℝ x} {U : Set M}
    (hμ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ)) 0
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] ℝ) x (μ x)) U)
    {o : M → Orientation ℝ E (Fin n)}
    (ho : ∀ x ∈ U, ∀ v, (o x).frameSign v = (SignType.sign (μ x v : ℝ) : ℝ)) :
    ∃ u : VectorBundleOrientation E (⇑(ContinuousMap.subtypeVal U) *ᵖ (TangentSpace I)) (Fin n),
      ∀ x : U, u x = o x := by
  apply (VectorBundleOrientation.exists_iff_isOrientationOn_subtype I U o).2
  intro x₀ y hy
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  have hb : y ∈ (trivializationAt (E [⋀^Fin n]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x [⋀^Fin n]→L[ℝ] (Trivial M ℝ x)) x₀).baseSet := by
    simpa using hy.1
  have hc : ContinuousWithinAt (fun y' ↦ (DifferentialForm.coord I μ x₀ y' (fun j ↦ e j) : ℝ))
      ((chartAt H x₀).source ∩ U) y :=
    (((Trivialization.contMDiffWithinAt_section_iff U hb).1
      (hμ y hy.2)).continuousWithinAt.eval_const (fun j ↦ e j)).mono inter_subset_right
  have heq : ∀ y' ∈ (chartAt H x₀).source ∩ U,
      (o y').frameSign (⇑(tangentCoordChange I x₀ y' y') ∘ ⇑e) =
        (SignType.sign (DifferentialForm.coord I μ x₀ y' (fun j ↦ e j) : ℝ) : ℝ) :=
      fun y' hy' ↦ by
    rw [ho y' hy'.2]
    simp only [DifferentialForm.coord, ContinuousAlternatingMap.inCoordinates,
      Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_compContinuousAlternatingMap,
      TangentBundle.symmL_trivializationAt_eq_core hy'.1]
    rfl
  have hne : (DifferentialForm.coord I μ x₀ y (fun j ↦ e j) : ℝ) ≠ 0 :=
    fun h0 ↦ by
    rcases mul_eq_zero.1 (((o y).frameSign_comp (tangentCoordChange I x₀ y y) e).symm.trans
      ((heq y hy).trans (by rw [h0, sign_zero, SignType.coe_zero]))) with h2 | h2
    · rcases (Manifold.det_tangentCoordChange_ne_zero I
        ⟨by simpa using hy.1, mem_extChartAt_source y⟩).lt_or_gt with h3 | h3
      · rw [sign_neg h3] at h2
        norm_num at h2
      · rw [sign_pos h3] at h2
        norm_num at h2
    · exact (o y).frameSign_ne_zero e h2
  exact (ContinuousAt.comp_continuousWithinAt (x := y) (g := fun a : ℝ ↦ (SignType.sign a : ℝ))
    ((continuous_of_discreteTopology (f := fun s : SignType ↦ (s : ℝ))).continuousAt.comp
      (continuousAt_sign_of_ne_zero hne)) hc).congr heq (heq y hy)

/-- A nowhere vanishing continuous top form orients the tangent bundle by its sign. -/
noncomputable def VectorBundleOrientation.of_ne_zero [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {r : ℕ∞ω} (μ : DifferentialForm (M := M) I ℝ n r)
    (hμ : ∀ x, μ x ≠ 0) : VectorBundleOrientation E (TangentSpace I : M → Type _) (Fin n) :=
  let o := fun x ↦ rayOfNeZero ℝ (μ x).toAlternatingMap fun h ↦ hμ x
    (ContinuousAlternatingMap.ext fun v ↦ congrArg (· v) h)
  ((VectorBundleOrientation.exists_iff_isOrientationOn_subtype I univ o).1
    (VectorBundleOrientation.exists_of_frameSign_eq_sign I
      (μ.contMDiff.of_le zero_le).contMDiffOn (o := o)
      fun _ _ v ↦ Orientation.frameSign_rayOfNeZero _ _ v)).toVectorBundleOrientation I

/-- The orientation of a nowhere vanishing top form reads a model frame by the sign
of the form evaluated on it. -/
@[simp]
lemma VectorBundleOrientation.frameSign_of_ne_zero [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {r : ℕ∞ω} (μ : DifferentialForm (M := M) I ℝ n r)
    (hμ : ∀ x, μ x ≠ 0) (x : M) (b : Fin n → E) :
    (VectorBundleOrientation.of_ne_zero I μ hμ x).frameSign b =
      (SignType.sign (μ x b : ℝ) : ℝ) :=
  Orientation.frameSign_rayOfNeZero (μ x).toAlternatingMap
    (fun h ↦ hμ x (ContinuousAlternatingMap.ext fun v ↦ congrArg (· v) h)) b

/-- **An orientation is the sign of a volume form** (Bourbaki, *Variétés* 10.2.4): on a `T2`,
`σ`-compact `C^∞` manifold, an orientation `o` on an open `U` signs frames, on any closed
`s ⊆ U`, as one `C^∞` top form `μ` on `M` does; `μ` vanishes nowhere on `s`. -/
lemma VectorBundleOrientation.exists_differentialForm [T2Space M] [SigmaCompactSpace M]
    [IsManifold I ∞ M] [Fact (finrank ℝ E = n)]
    {U : TopologicalSpace.Opens M} {s : Set M}
    (u : VectorBundleOrientation E (TangentSpace I : U → Type _) (Fin n))
    (hs : IsClosed s) (hsU : s ⊆ U) :
    ∃ μ : DifferentialForm (M := M) I ℝ n ∞, ∀ x (hx : x ∈ s), ∀ v : Fin n → E,
      (u ⟨x, hsU hx⟩).frameSign v = (SignType.sign (μ x v : ℝ) : ℝ) := by
  obtain ⟨o, ho⟩ := u.exists_extension I
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  have hV : ∀ x ∈ U, x ∈ interior {y | y ∈ (chartAt H x).source ∧ ∀ v,
      (o y).frameSign v = (o x).frameSign (⇑(tangentCoordChange I y x y) ∘ v)} :=
    fun x hx ↦ mem_interior_iff_mem_nhds.2 (((u.eventually_eq_of_mem I ho hx).and
      (chart_source_mem_nhds H x)).mono fun y ⟨hy, hyx⟩ ↦ ⟨hyx, fun v ↦ by
        rw [← hy, Orientation.ite_frameSign_eq_frameSign_comp (o x)
          (Manifold.det_tangentCoordChange_ne_zero I ⟨by rw [extChartAt_source]; exact hyx,
            mem_extChartAt_source y⟩) v, Orientation.frameSign_comp, Orientation.frameSign_comp,
          Manifold.sign_det_tangentCoordChange_comm I ⟨by rw [extChartAt_source]; exact hyx,
            mem_extChartAt_source y⟩]⟩)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hs (fun x ↦ interior
    {y | y ∈ (chartAt H x).source ∧ ∀ v, (o y).frameSign v =
      (o x).frameSign (⇑(tangentCoordChange I y x y) ∘ v)})
    (fun _ ↦ isOpen_interior) fun x hx ↦ mem_iUnion.2 ⟨x, hV x (hsU hx)⟩
  refine ⟨⟨fun y ↦ ∑ᶠ i, ρ i y • (trivializationAt (E [⋀^Fin n]→L[ℝ] ℝ) (fun x : M ↦
      TangentSpace I x [⋀^Fin n]→L[ℝ] (Trivial M ℝ x)) i).symm y
        (Module.Ray.someVector (o i) e • e.detCLM), ?_⟩, fun x hx v ↦ ?_⟩
  · exact ContMDiff.finsum_section_of_locallyFinite
      (ρ.locallyFinite.subset fun i y hy ↦ mem_support.2 fun h0 ↦ hy (by simp [h0]))
      fun i ↦ ContMDiffOn.smul_section_of_tsupport (ρ i).contMDiff.contMDiffOn
        (trivializationAt _ _ i).open_baseSet
        ((hρ i).trans (interior_subset.trans fun y hy ↦ by simpa using hy.1))
        (((trivializationAt _ _ i).contMDiffOn_section_iff (trivializationAt _ _ i).open_baseSet
          subset_rfl).mpr (contMDiffOn_const.congr fun y hy ↦ by
            rw [(trivializationAt _ _ i).apply_mk_symm hy]))
  · refine (congrArg (fun ξ : Orientation ℝ E (Fin n) ↦ ξ.frameSign v)
      (ho ⟨x, hsU hx⟩).symm).trans ?_
    refine ((o x).convex_setOf_frameSign_eq.finsum_mem (ρ.nonneg · x) (ρ.sum_eq_one hx)
      fun i hi w ↦ ?_) v
    obtain ⟨hxc, hP⟩ := interior_subset ((hρ i) (subset_tsupport _ hi))
    rw [hP w, Orientation.frameSign]
    exact congrArg (fun a : ℝ ↦ (SignType.sign a : ℝ))
      ((congrArg (fun a : E [⋀^Fin n]→ₗ[ℝ] ℝ ↦ a (⇑(tangentCoordChange I x i x) ∘ w))
        (AlternatingMap.eq_smul_basis_det e (Module.Ray.someVector (o i)))).trans
          (DifferentialForm.trivializationAt_symm_apply I hxc
            (Module.Ray.someVector (o i) e • e.detCLM) w).symm)

/-- **Orientable iff a volume form exists** (Bourbaki, *Variétés* 10.2.4): a `T2`, `σ`-compact
`C^∞` manifold has an orientation exactly when it has a nowhere-vanishing `C^∞` top form. -/
lemma VectorBundleOrientation.nonempty_iff_exists_smooth_ne_zero [T2Space M] [SigmaCompactSpace M]
    [IsManifold I ∞ M] [Fact (finrank ℝ E = n)] :
    Nonempty (VectorBundleOrientation E (TangentSpace I : M → Type _) (Fin n)) ↔
      ∃ μ : DifferentialForm (M := M) I ℝ n ∞, ∀ x, μ x ≠ 0 := by
  constructor
  · rintro ⟨o⟩
    obtain ⟨u, -⟩ := (VectorBundleOrientation.exists_iff_isOrientationOn_opens I
      (⊤ : TopologicalSpace.Opens M) (fun x ↦ o x)).2 (o.isOrientationOn_univ I)
    obtain ⟨μ, hμ⟩ := u.exists_differentialForm I isClosed_univ (subset_univ univ)
    refine ⟨μ, fun x h0 ↦ (u ⟨x, mem_univ x⟩).frameSign_ne_zero
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
      ((hμ x (mem_univ x) _).trans ?_)⟩
    rw [h0]
    exact (by simp : (SignType.sign (0 : ℝ) : ℝ) = 0)
  · rintro ⟨μ, hμ⟩
    exact ⟨VectorBundleOrientation.of_ne_zero I μ hμ⟩

/-- **Locality of orientations**: an orientation on a neighbourhood in `U` of each point of `U` is
an orientation on `U`. -/
lemma VectorBundleOrientation.exists_of_forall_exists_isOpen [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {o : M → Orientation ℝ E (Fin n)} {U : Set M}
    (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ u : VectorBundleOrientation E
      (⇑(ContinuousMap.subtypeVal (V ∩ U)) *ᵖ (TangentSpace I)) (Fin n),
        ∀ x : ↥(V ∩ U), u x = o x) :
    ∃ u : VectorBundleOrientation E (⇑(ContinuousMap.subtypeVal U) *ᵖ (TangentSpace I)) (Fin n),
      ∀ x : U, u x = o x := by
  apply (VectorBundleOrientation.exists_iff_isOrientationOn_subtype I U o).2
  intro x₀ y hy
  obtain ⟨V, hV, hyV, hu⟩ := h y hy.2
  have hoV := (VectorBundleOrientation.exists_iff_isOrientationOn_subtype I (V ∩ U) o).1 hu
  exact (continuousWithinAt_inter (hV.mem_nhds hyV)).1
    ((hoV x₀ y ⟨hy.1, hyV, hy.2⟩).mono fun z hz ↦ ⟨hz.1.1, hz.2, hz.1.2⟩)

/-- **The frame sign against a continuous frame is continuous**: for an orientation on `U`, the
sign of a frame field continuous in the chart at `x₀` and linearly independent at `y` is
continuous at `y`. -/
lemma VectorBundleOrientation.continuousWithinAt_frameSign [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {o : M → Orientation ℝ E (Fin n)} {U : Set M}
    (u : VectorBundleOrientation E (⇑(ContinuousMap.subtypeVal U) *ᵖ (TangentSpace I)) (Fin n))
    (hu : ∀ x : U, u x = o x) (x₀ : M) {b : M → Fin n → E} {y : M}
    (hy : y ∈ (chartAt H x₀).source ∩ U)
    (hb : ContinuousWithinAt b ((chartAt H x₀).source ∩ U) y) (hli : LinearIndependent ℝ (b y)) :
    ContinuousWithinAt (fun z ↦ (o z).frameSign (⇑(tangentCoordChange I x₀ z z) ∘ b z))
      ((chartAt H x₀).source ∩ U) y := by
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  have ho := (VectorBundleOrientation.exists_iff_isOrientationOn_subtype I U o).1 ⟨u, hu⟩
  refine ContinuousWithinAt.congr_of_mem
    (f := fun z ↦ (SignType.sign (e.det (b z)) : ℝ) *
      (o z).frameSign (⇑(tangentCoordChange I x₀ z z) ∘ ⇑e))
    ((((continuous_of_discreteTopology (f := fun s : SignType ↦ (s : ℝ))).continuousAt.comp
      (continuousAt_sign_of_ne_zero (e.is_basis_iff_det.1 ⟨hli,
        hli.span_eq_top_of_card_eq_finrank'
          ((Fintype.card_fin n).trans (Fact.out : finrank ℝ E = n).symm)⟩).ne_zero)
      ).comp_continuousWithinAt (f := fun z ↦ e.det (b z))
      (ContinuousAt.comp_continuousWithinAt (f := b) e.continuous_det.continuousAt hb)).mul
        (ho x₀ y hy))
    (fun z _ ↦ ?_) hy
  rw [Orientation.frameSign_comp, Orientation.frameSign_comp, Orientation.frameSign,
    Orientation.frameSign, AlternatingMap.eq_smul_basis_det e (Module.Ray.someVector (o z))]
  simp only [smul_apply, smul_eq_mul, Basis.det_self, mul_one, sign_mul,
    SignType.coe_mul]
  ring

/-- **Charts of one sign orient** (Bourbaki, *Variétés* 10.2.2 b), 10.2.4): an orientation that
near each point of `U` signs the frames of one chart of the maximal atlas as one model orientation
does is an orientation on `U`. In the chart at `x₀` its frame sign is that of the transition into
the given chart, continuous with nonzero determinant. -/
lemma VectorBundleOrientation.exists_of_forall_mem_maximalAtlas [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {o : M → Orientation ℝ E (Fin n)} {U : Set M}
    (h : ∀ x ∈ U, ∃ e ∈ IsManifold.maximalAtlas I 1 M, x ∈ e.source ∧
      ∃ o₀ : Orientation ℝ E (Fin n), ∀ y ∈ e.source ∩ U, ∀ v : Fin n → E,
        (o y).frameSign
          (⇑(fderivWithin ℝ (extChartAt I y ∘ (e.extend I).symm) (range I) (e.extend I y)) ∘ v) =
            o₀.frameSign v) :
    ∃ u : VectorBundleOrientation E (⇑(ContinuousMap.subtypeVal U) *ᵖ (TangentSpace I)) (Fin n),
      ∀ x : U, u x = o x := by
  refine VectorBundleOrientation.exists_of_forall_exists_isOpen I fun x hx ↦ ?_
  obtain ⟨e, he, hxe, o₀, ho₀⟩ := h x hx
  refine ⟨e.source, e.open_source, hxe,
    (VectorBundleOrientation.exists_iff_isOrientationOn_subtype I (e.source ∩ U) o).2
      (fun x₀ z hz ↦ ContinuousWithinAt.congr_of_mem
    (f := fun w ↦ (SignType.sign (fderivWithin ℝ (e.extend I ∘ ((chartAt H x₀).extend I).symm)
      (range I) ((chartAt H x₀).extend I w)).det : ℝ) *
        o₀.frameSign ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))
    ((((continuous_of_discreteTopology (f := fun s : SignType ↦ (s : ℝ))).continuousAt.comp
      (continuousAt_sign_of_ne_zero (I.det_fderivWithin_extend_comp_extend_symm_ne_zero
        one_ne_zero (IsManifold.chart_mem_maximalAtlas x₀) he ⟨hz.1, hz.2.1⟩))
      ).comp_continuousWithinAt (f := fun w ↦ (fderivWithin ℝ
        (e.extend I ∘ ((chartAt H x₀).extend I).symm) (range I) ((chartAt H x₀).extend I w)).det)
      ((ContinuousLinearMap.continuous_det.comp_continuousOn
        (I.continuousOn_fderivWithin_extend_comp_extend_symm le_rfl
          (IsManifold.chart_mem_maximalAtlas x₀) he) z ⟨hz.1, hz.2.1⟩).mono
            (inter_subset_inter_right _ inter_subset_left))).mul continuousWithinAt_const)
    (fun w hw ↦ ?_) hz)⟩
  exact (congrArg (o w).frameSign (funext fun i ↦
    (I.fderivWithin_extend_comp_extend_symm_comp one_ne_zero
      (IsManifold.chart_mem_maximalAtlas x₀) he (IsManifold.chart_mem_maximalAtlas w)
        ⟨⟨hw.1, hw.2.1⟩, mem_chart_source H w⟩
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)).symm)).trans
    ((ho₀ w hw.2 _).trans (Orientation.frameSign_comp o₀ _ _))

/-- **An atlas with nonnegative Jacobians orients** (Bourbaki, *Variétés* 10.2.4): charts of the
maximal atlas covering `U` whose transitions have nonnegative determinant over `U` carry one model
orientation to an orientation on `U`, for which every chart is positive. -/
lemma VectorBundleOrientation.exists_of_det_nonneg [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {U : Set M} {ι : Type*} {e : ι → OpenPartialHomeomorph M H}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas I 1 M) (hU : U ⊆ ⋃ i, (e i).source)
    (hdet : ∀ i j, ∀ y ∈ ((e j).extend I).target, ((e j).extend I).symm y ∈ (e i).source ∩ U →
      0 ≤ (fderivWithin ℝ ((e i).extend I ∘ ((e j).extend I).symm) (range I) y).det)
    (o₀ : Orientation ℝ E (Fin n)) :
    ∃ u : VectorBundleOrientation E (⇑(ContinuousMap.subtypeVal U) *ᵖ (TangentSpace I)) (Fin n),
      ∀ i, ∀ y ∈ ((e i).extend I).target, ∀ hy : ((e i).extend I).symm y ∈ U, ∀ v : Fin n → E,
        (u ⟨((e i).extend I).symm y, hy⟩).frameSign
          (⇑(fderivWithin ℝ (extChartAt I (((e i).extend I).symm y) ∘ ((e i).extend I).symm)
            (range I) y) ∘ v) = o₀.frameSign v := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨u, -⟩ := (VectorBundleOrientation.exists_iff_isOrientationOn_subtype I U
      (fun _ ↦ o₀)).2 fun _ y hy ↦ (mem_iUnion.1 (hU hy.2)).elim fun i _ ↦ isEmptyElim i
    exact ⟨u, fun i ↦ isEmptyElim i⟩
  choose! c hc using fun x (hx : x ∈ U) ↦ mem_iUnion.1 (hU hx)
  set o : M → Orientation ℝ E (Fin n) := fun x ↦
    if 0 < (fderivWithin ℝ ((e (c x)).extend I ∘ ((chartAt H x).extend I).symm) (range I)
      ((chartAt H x).extend I x)).det then o₀ else -o₀
  have hW : ∀ j, ∀ y ∈ (e j).source ∩ U, ∀ v : Fin n → E,
      (o y).frameSign (⇑(fderivWithin ℝ (extChartAt I y ∘ ((e j).extend I).symm) (range I)
        ((e j).extend I y)) ∘ v) = o₀.frameSign v := fun j y hy v ↦
    (Orientation.ite_frameSign_eq_frameSign_comp o₀
      (I.det_fderivWithin_extend_comp_extend_symm_ne_zero one_ne_zero
        (IsManifold.chart_mem_maximalAtlas y) (he (c y)) ⟨mem_chart_source H y, hc y hy.2⟩)
      _).trans
    ((congrArg o₀.frameSign (funext fun i ↦
      I.fderivWithin_extend_comp_extend_symm_comp one_ne_zero (he j)
        (IsManifold.chart_mem_maximalAtlas y) (he (c y))
          ⟨⟨hy.1, mem_chart_source H y⟩, hc y hy.2⟩ (v i))).trans
      ((Orientation.frameSign_comp o₀ _ v).trans (by
        rw [sign_pos (lt_of_le_of_ne (hdet (c y) j ((e j).extend I y)
          (((e j).extend I).map_source (by rw [(e j).extend_source]; exact hy.1)) (by
            rw [(e j).extend_left_inv hy.1]
            exact ⟨hc y hy.2, hy.2⟩))
          (I.det_fderivWithin_extend_comp_extend_symm_ne_zero one_ne_zero (he j)
            (he (c y)) ⟨hy.1, hc y hy.2⟩).symm), SignType.coe_one, one_mul])))
  obtain ⟨u, hu⟩ := VectorBundleOrientation.exists_of_forall_mem_maximalAtlas I
    (U := U) (o := o) fun x hx ↦ ⟨e (c x), he (c x), hc x hx, o₀, hW (c x)⟩
  refine ⟨u, fun i y hy hyU v ↦ ?_⟩
  rw [hu]
  have h := hW i _ ⟨by
    rw [← (e i).extend_source (I := I)]
    exact ((e i).extend I).map_target hy, hyU⟩ v
  rw [((e i).extend I).right_inv hy] at h
  exact h
