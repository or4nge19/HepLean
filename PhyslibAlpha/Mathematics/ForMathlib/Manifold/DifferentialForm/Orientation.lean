/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.PartitionOfUnity
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.VolumeForm
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Orientation

/-!
# Orientations of a manifold as continuous sections

An orientation of a manifold `M` modelled on `E` is an orientation of its tangent bundle,
`VectorBundleOrientation E (TangentSpace I) (Fin n)` (Bourbaki, *Variétés* 10.2.4): a continuous
section of the orientation double cover, with no chart data.

## i. Overview

The chart criterion and its
equivalence with this object are in `OrientationOn`. This file shows that a paracompact Hausdorff
manifold with corners is orientable exactly when it carries a nowhere vanishing continuous
top form.

**Bridge to Mathlib's manifold orientations (mathlib4#35376, open)**

The pull request defines `Manifold.Orientation I M ι` as chart-sign data (`OrientationLift`)
modulo simultaneous reversal, and the classes `Manifold.Orientable I M ι` and
`Manifold.OrientedManifold I M ι`, under `[IsManifold I 1 M] [FiniteDimensional ℝ E]` and
`[Fact (Fintype.card ι = finrank ℝ E)]`. Its point orientation `Manifold.Orientation.orientationAt
o z : Orientation ℝ E ι` is the orientation of `TangentSpace I z = E` in the preferred chart at
`z`, which is the value at `z` of an orientation of the tangent bundle, since the preferred
trivialization at `z` reads the fibre over `z` by the identity. When it lands, the bridge is the
equivalence

```
noncomputable def VectorBundleOrientation.manifoldOrientationEquiv :
    VectorBundleOrientation E (TangentSpace I : M → Type _) ι ≃ Manifold.Orientation I M ι

theorem VectorBundleOrientation.orientationAt_manifoldOrientationEquiv
    (o : VectorBundleOrientation E (TangentSpace I : M → Type _) ι) (z : M) :
    (VectorBundleOrientation.manifoldOrientationEquiv o).orientationAt z = o z

theorem VectorBundleOrientation.orientable_iff :
    Manifold.Orientable I M ι ↔
      Nonempty (VectorBundleOrientation E (TangentSpace I : M → Type _) ι)
```

The forward map picks a model orientation `ω` and sets `chartSign x z` to `1` when `o z`, read in
the preferred trivialization at `x`, is `ω`, to `-1` otherwise, and to `1` off the chart domain;
`compatible` is `Bundle.Trivialization.mapOrientation_eq_map_coordChangeL`, continuity on the
chart domain is `VectorBundleOrientation.eventually_mapOrientation_eq`, and another `ω` changes the
lift by the diagonal action, so the class does not depend on it. The inverse is
`fun o ↦ ⟨o.orientationAt, _⟩`, its local constancy being `continuousOn_chartSign`.
`orientable_iff` is `⟨fun h ↦ h.1.map _, fun h ↦ ⟨h.map _⟩⟩` through the equivalence. Mathlib's
Möbius band (#40652) then transfers as `IsEmpty (VectorBundleOrientation … MoebiusBand …)`.

## ii. Key results

* `VectorBundleOrientation.exists_differentialForm_zero`: on a paracompact Hausdorff manifold,
  an orientation on an open `U` is, on a closed `s ⊆ U`, the sign of a continuous top form.
* `VectorBundleOrientation.nonempty_iff_exists_ne_zero`: orientability is the existence of a
  nowhere-vanishing continuous top form (Bourbaki, *Variétés* 10.2.4; O'Neill, Exercise 7.8).

## iii. Table of contents

- A. Orientations of a manifold as continuous sections

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.2.3 and
  10.2.4.
* B. O'Neill, *Semi-Riemannian Geometry*, Exercise 7.8.
-/

/-!
## A. Orientations of a manifold as continuous sections
-/

@[expose] public section

open Bundle Filter Function Module Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ}

/-- **An orientation is the sign of a continuous top form** (Bourbaki, *Variétés* 10.2.4): on a
paracompact Hausdorff manifold with corners, an orientation `o` on an open `U` signs frames, on
any closed `s ⊆ U`, as one continuous top form `μ` on `M` does. The smooth version
`VectorBundleOrientation.exists_differentialForm` gives a smooth form on a `σ`-compact smooth
manifold; this one asks paracompactness and `C¹` only, and gives a continuous form. -/
lemma VectorBundleOrientation.exists_differentialForm_zero [T2Space M] [ParacompactSpace M]
    [Fact (finrank ℝ E = n)]
    {U : TopologicalSpace.Opens M} {s : Set M}
    (u : VectorBundleOrientation E (TangentSpace I : U → Type _) (Fin n))
    (hs : IsClosed s) (hsU : s ⊆ U) :
    ∃ μ : DifferentialForm (M := M) I ℝ n 0, ∀ x (hx : x ∈ s), ∀ v : Fin n → E,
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
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate hs (fun x ↦ interior
    {y | y ∈ (chartAt H x).source ∧ ∀ v, (o y).frameSign v =
      (o x).frameSign (⇑(tangentCoordChange I y x y) ∘ v)})
    (fun _ ↦ isOpen_interior) fun x hx ↦ mem_iUnion.2 ⟨x, hV x (hsU hx)⟩
  refine ⟨⟨fun y ↦ ∑ᶠ i, ρ i y • (trivializationAt (E [⋀^Fin n]→L[ℝ] ℝ) (fun x : M ↦
      TangentSpace I x [⋀^Fin n]→L[ℝ] (Trivial M ℝ x)) i).symm y
        (Module.Ray.someVector (o i) e • e.detCLM), ?_⟩, fun x hx v ↦ ?_⟩
  · exact ContMDiff.finsum_section_of_locallyFinite
      (ρ.locallyFinite.subset fun i y hy ↦ mem_support.2 fun h0 ↦ hy (by simp [h0]))
      fun i ↦ ContMDiffOn.smul_section_of_tsupport
        (contMDiff_zero_iff.2 (ρ i).continuous).contMDiffOn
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

/-- **Orientable iff a nowhere-vanishing continuous top form exists** (Bourbaki, *Variétés*
10.2.4; O'Neill, Exercise 7.8, (i) ⇔ (iii), with a continuous form), on a paracompact Hausdorff
`C¹` manifold with corners. See `VectorBundleOrientation.nonempty_iff_exists_smooth_ne_zero`
for the smooth version. -/
lemma VectorBundleOrientation.nonempty_iff_exists_ne_zero [T2Space M] [ParacompactSpace M]
    (hn : finrank ℝ E = n) :
    Nonempty (VectorBundleOrientation E (TangentSpace I : M → Type _) (Fin n)) ↔
      ∃ σ : DifferentialForm (M := M) I ℝ n 0, ∀ x, σ x ≠ 0 := by
  have : Fact (finrank ℝ E = n) := ⟨hn⟩
  constructor
  · rintro ⟨o⟩
    obtain ⟨u, -⟩ := (VectorBundleOrientation.exists_iff_isOrientationOn_opens I
      (⊤ : TopologicalSpace.Opens M) (fun x ↦ o x)).2 (o.isOrientationOn_univ I)
    obtain ⟨μ, hμ⟩ := u.exists_differentialForm_zero I isClosed_univ (subset_univ univ)
    refine ⟨μ, fun x h0 ↦ (u ⟨x, mem_univ x⟩).frameSign_ne_zero
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
      ((hμ x (mem_univ x) _).trans ?_)⟩
    rw [h0]
    exact (by simp : (SignType.sign (0 : ℝ) : ℝ) = 0)
  · rintro ⟨μ, hμ⟩
    exact ⟨VectorBundleOrientation.of_ne_zero I μ hμ⟩
