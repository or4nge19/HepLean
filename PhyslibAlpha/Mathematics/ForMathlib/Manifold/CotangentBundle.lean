/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.MDifferentiable
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Alternating.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.ContinuousAlternatingMap
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Pullback

/-!
# The cotangent bundle and its tautological one-form

The cotangent bundle `CotangentBundle I M` is the hom bundle `Hom(TM, M × 𝕜)`, whose fibre at `x`
is `TangentSpace I x →L[𝕜] 𝕜`; it is a manifold modelled on `I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)`.

## i. Overview

Its
tautological one-form is $\theta_z = z.2 \circ T_z\pi$, with $\pi$ the projection to `M`. In the
preferred chart at any point, $\theta$ is the constant-coefficient model form `w ↦ w.2 ∘ pr₁`:
this is $\theta = p\,dq$, a theorem about the intrinsic definition rather than the definition.

* `CotangentBundle I M`: the hom bundle `Hom(TM, M × 𝕜)`.
* `tautologicalOneForm`: the tautological one-form $\theta_z = z.2 \circ T_z\pi$, fibrewise.
* `tautologicalForm`: $\theta$ as a `C^∞` differential one-form on $T^*M$.

**Implementation notes**

The fibre `TangentSpace I x →L[𝕜] 𝕜` is the cotangent space itself, so the hom bundle is the
object; the bundle of one-forms is isomorphic to it by `ContinuousAlternatingMap.ofSubsingleton`.
`instTopologicalSpaceCotangentBundle` is a shortcut instance: without it, instance search fails
on the bundle of one-forms over $T^*M$, an alternating bundle whose base is itself a hom bundle.

Each declaration carries the regularity its own proof uses: $\theta$ and its defining identity
need `IsManifold I 1 M`, the chart theorem `IsManifold I 2 M`, and only the `C^∞` statements
`IsManifold I ∞ M`. Lang constructs $\theta$ on a real Banach manifold (Chapter V,
Proposition 7.1); here the base field is any nontrivially normed field, the model need not be
complete, and the manifold may have boundary or corners.

## ii. Key results

* `tautologicalOneForm_apply`: the defining identity, by definition.
* `chartRepr_tautologicalOneForm`: $\theta = p\,dq$ in the preferred chart.
* `contMDiffAt_tautologicalOneForm`: $\theta$ is `C^∞`.

## iii. Table of contents

- A. The cotangent bundle and its tautological one-form

## iv. References

* Serge Lang, *Differential and Riemannian Manifolds*, Springer (1995), Chapter V, §7.
-/

/-!
## A. The cotangent bundle and its tautological one-form
-/

@[expose] public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {HM : Type*} [TopologicalSpace HM]

/-- The cotangent bundle of `M`: the hom bundle `Hom(TM, M × 𝕜)`, whose fibre at `x` is
`TangentSpace I x →L[𝕜] 𝕜`. -/
abbrev CotangentBundle (I : ModelWithCorners 𝕜 E HM) (M : Type*) [TopologicalSpace M]
    [ChartedSpace HM M] : Type _ :=
  TotalSpace (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x)

section OneOrder

variable (I : ModelWithCorners 𝕜 E HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I 1 M]

instance instTopologicalSpaceCotangentBundle :
    TopologicalSpace (TotalSpace (E →L[𝕜] 𝕜)
      (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x)) :=
  inferInstance

/-- The tautological one-form of $T^*M$, fibrewise: $\theta_z = z.2 \circ T_z\pi$. -/
def tautologicalOneForm (z : CotangentBundle I M) :
    TangentSpace (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z [⋀^Fin 1]→L[𝕜]
      Trivial (CotangentBundle I M) 𝕜 z :=
  (ContinuousAlternatingMap.ofSubsingleton 𝕜 (TangentSpace I z.proj) (Trivial M 𝕜 z.proj)
      (0 : Fin 1) z.2).compContinuousLinearMap
    (mfderiv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) I
      (π (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x)) z)

/-- The defining identity of $\theta$, on the nose. -/
lemma tautologicalOneForm_apply (z : CotangentBundle I M)
    (v : Fin 1 → TangentSpace (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z) :
    tautologicalOneForm I M z v =
      z.2 (mfderiv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) I
        (π (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x)) z (v 0)) :=
  rfl

end OneOrder

section TwoOrder

variable (I : ModelWithCorners 𝕜 E HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I 2 M]

/-- $\theta = p\,dq$, as a theorem: in the preferred chart at any `z₀` the representative of
$\theta$ is the constant-coefficient model one-form `w ↦ w.2 ∘ pr₁` on `E × (E →L[𝕜] 𝕜)`. The
canonical coordinates are read off the intrinsic definition; they are not part of it. -/
lemma chartRepr_tautologicalOneForm (z₀ : CotangentBundle I M) {w : E × (E →L[𝕜] 𝕜)}
    (hw : w ∈ (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).target) :
    DifferentialForm.chartRepr (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M) z₀ w =
      ContinuousAlternatingMap.ofSubsingleton 𝕜 (E × (E →L[𝕜] 𝕜)) 𝕜 (0 : Fin 1)
        (w.2.comp (ContinuousLinearMap.fst 𝕜 E (E →L[𝕜] 𝕜))) := by
  have hzs : (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w ∈
      (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).source :=
    (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).map_target hw
  have hzc : (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w ∈
      (chartAt (ModelProd HM (E →L[𝕜] 𝕜)) z₀).source := by
    simpa [extChartAt_source] using hzs
  have hbase := hzc
  rw [FiberBundle.chartedSpace_chartAt] at hbase
  have hb : ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).proj ∈
      (trivializationAt (E →L[𝕜] 𝕜)
        (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x) z₀.proj).baseSet :=
    (trivializationAt (E →L[𝕜] 𝕜)
      (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x) z₀.proj).mem_source.mp hbase.1
  have hproj : ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).proj ∈
      (chartAt HM z₀.proj).source := by
    have h2 : ((trivializationAt (E →L[𝕜] 𝕜)
        (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x) z₀.proj)
        ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w)).1 ∈
          (chartAt HM z₀.proj).source := hbase.2.1
    rwa [Trivialization.coe_fst' _ hb] at h2
  have hw2 : ContinuousLinearMap.inCoordinates E (TangentSpace I) 𝕜 (Trivial M 𝕜)
      z₀.proj ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).proj z₀.proj
      ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).proj
      ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).2 = w.2 := by
    have h := extChartAt_totalSpace_apply (IB := I) (p := z₀)
      (x := (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w) hb
    rw [(extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).right_inv hw] at h
    exact (congrArg Prod.snd h).symm
  have hcoord := DifferentialForm.coord_compContinuousLinearMap_mfderiv
    (I := I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (I' := I)
    (π (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x))
    (fun z : CotangentBundle I M ↦ ContinuousAlternatingMap.ofSubsingleton 𝕜
      (TangentSpace I z.proj) (Trivial M 𝕜 z.proj) (0 : Fin 1) z.2) hproj
  have halt := ContinuousAlternatingMap.inCoordinates_ofSubsingleton
    (E₁ := (TangentSpace I : M → Type _)) (E₂ := (Trivial M 𝕜 : M → Type _))
    (F₁ := E) (F₂ := 𝕜) (0 : Fin 1) (x₀ := z₀.proj)
    (x := ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).proj) (y₀ := z₀.proj)
    (y := ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).proj)
    ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w).2
  have hchart : DifferentialForm.chartRepr (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
      (tautologicalOneForm I M) z₀ w =
      DifferentialForm.coord (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M) z₀
        ((extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm w) := by
    simp only [DifferentialForm.chartRepr, writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.comp_apply, id_eq]
  rw [hchart]
  refine hcoord.trans ?_
  rw [Bundle.inTangentCoordinates_mfderiv_proj hzc, halt, hw2,
    ContinuousAlternatingMap.ofSubsingleton_compContinuousLinearMap]

end TwoOrder

section Smooth

variable (I : ModelWithCorners 𝕜 E HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ∞ M]

/-- $\theta$ is `C^∞`. The lift `z ↦ z.2` along $\pi$ is the identity of $T^*M$, so the fibre
half of `Bundle.contMDiffAt_totalSpace_iff` for the identity is already the coordinate expression of
$\theta$: no chart computation is needed. -/
lemma contMDiffAt_tautologicalOneForm (z₀ : CotangentBundle I M) :
    ContMDiffAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
        ((I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)).prod 𝓘(𝕜, (E × (E →L[𝕜] 𝕜)) [⋀^Fin 1]→L[𝕜] 𝕜)) ∞
        (fun z ↦ TotalSpace.mk' ((E × (E →L[𝕜] 𝕜)) [⋀^Fin 1]→L[𝕜] 𝕜) z
          (tautologicalOneForm I M z)) z₀ := by
  have hf : ContMDiffAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) I ∞
      (π (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x)) z₀ :=
    Bundle.contMDiffAt_proj _
  refine DifferentialForm.contMDiffAt_compContinuousLinearMap_mfderiv le_rfl (by simp) hf
    (ψ := fun z ↦ ContinuousAlternatingMap.ofSubsingleton 𝕜 (TangentSpace I z.proj)
      (Trivial M 𝕜 z.proj) (0 : Fin 1) z.2) ?_
  have hsnd : ContMDiffAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝓘(𝕜, E →L[𝕜] 𝕜) ∞
      (fun z ↦ (trivializationAt (E →L[𝕜] 𝕜)
        (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x) z₀.proj z).2) z₀ :=
    (Bundle.contMDiffAt_totalSpace_iff.mp contMDiffAt_id).2
  have hpt : ∀ z : CotangentBundle I M,
      ContinuousAlternatingMap.inCoordinates E 𝕜 z₀.proj z.proj z₀.proj z.proj
          (ContinuousAlternatingMap.ofSubsingleton 𝕜 (TangentSpace I z.proj)
            (Trivial M 𝕜 z.proj) (0 : Fin 1) z.2) =
        ContinuousAlternatingMap.ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1)
          (trivializationAt (E →L[𝕜] 𝕜)
            (fun x : M ↦ TangentSpace I x →L[𝕜] Trivial M 𝕜 x) z₀.proj z).2 := fun z ↦
    ContinuousAlternatingMap.inCoordinates_ofSubsingleton (E₁ := (TangentSpace I : M → Type _))
      (E₂ := (Trivial M 𝕜 : M → Type _)) (F₁ := E) (F₂ := 𝕜) (0 : Fin 1) (x₀ := z₀.proj)
      (x := z.proj) (y₀ := z₀.proj) (y := z.proj) z.2
  simp only [hpt]
  exact (ContinuousLinearMap.contMDiff
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := 𝕜)
      (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap).contMDiffAt.comp z₀ hsnd

/-- The tautological one-form as a bundled `C^∞` one-form on $T^*M$. -/
def tautologicalForm : DifferentialForm (M := CotangentBundle I M)
    (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝕜 1 ∞ :=
  ⟨tautologicalOneForm I M, fun z₀ ↦ contMDiffAt_tautologicalOneForm I M z₀⟩

end Smooth

end
