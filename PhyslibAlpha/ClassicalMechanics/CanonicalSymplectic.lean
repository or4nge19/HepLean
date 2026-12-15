/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IsManifold.MinSmoothness
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.CotangentBundle
public import PhyslibAlpha.ClassicalMechanics.Hamiltonian
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Mixed

/-!
# The canonical symplectic manifold

The canonical two-form `ω := -dθ` on the cotangent bundle `T*M` is closed and nondegenerate
(`isSymplectic_canonicalTwoForm`), for an arbitrary manifold with corners `M` over a nontrivially
normed field whose dual separates points.

## i. Overview

In the preferred chart at any point the tautological
one-form `θ` is the constant-coefficient linear map `modelLiouville`, `w ↦ w.2 ∘ pr₁`
(`chartRepr_tautologicalOneForm`), so its chartwise derivative is `modelLiouville` itself at
every point of the chart target, and the value of `ω`, its nondegeneracy and its closedness are
three readouts of that. In particular `ω_z((v, β), (w, γ)) = γ v - β w` at every point: Darboux's
normal form, obtained rather than assumed.

* `modelLiouville 𝕜 E`: the constant model one-form `(q, p) ↦ p ∘ pr₁` on `E × E^*`.
* `canonicalTwoForm I M`: the canonical two-form `ω = -dθ` on `T*M`.

**Implementation notes**

`IsManifold I (minSmoothness 𝕜 ∞) M` is what `d` costs: `C^∞` over `ℝ` and `ℂ`, analytic
otherwise, since `minSmoothness` is the regularity at which second derivatives are symmetric.
Closedness is read off the chart: the chart representative of `dθ` is the constant
`alternatizeUncurryFin modelLiouville` on the chart target
(`chartRepr_extDeriv_tautologicalOneForm_eventuallyEq`), so `d(dθ) = 0` does not go through
`d ∘ d = 0`. `SeparatingDual 𝕜 E` is asked only for nondegeneracy and its consumers. Nondegeneracy
is injectivity of `ω♭`; its surjectivity would need reflexivity.

The usual statement is for a finite-dimensional real manifold without boundary; here no
`IsRCLikeNormedField`, finite dimension, completeness, boundarylessness or reflexivity is asked.

## ii. Key results

* `canonicalTwoForm_apply`: `ω_z((v, β), (w, γ)) = γ v - β w`.
* `extDeriv_canonicalTwoForm`, `extDerivₗ_canonicalTwoForm`: `ω` is closed.
* `isNondegenerate_canonicalTwoForm`: `ω` is nondegenerate.
* `isSymplectic_canonicalTwoForm`: `T*M` is a symplectic manifold.
* `isHamiltonian_canonicalTwoForm_unique`: a Hamiltonian field on `T*M` is unique.
* `lieDeriv_canonicalTwoForm_eq_zero`: a Hamiltonian field preserves `ω` infinitesimally.

## iii. Table of contents

- A. The canonical symplectic manifold

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer (1989),
  §16 and §38.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd edition, Oxford University
  Press (2017), §3.1.
-/

/-!
## A. The canonical symplectic manifold
-/

@[expose] public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The model Liouville one-form on `E × E^*`: at `(q, p)` it is `p ∘ pr₁`. It is a continuous
*linear* function of the base point, which is why `d` of it is constant. -/
def modelLiouville (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : (E × (E →L[𝕜] 𝕜)) →L[𝕜] ((E × (E →L[𝕜] 𝕜)) [⋀^Fin 1]→L[𝕜] 𝕜) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E × (E →L[𝕜] 𝕜)) (F := 𝕜)
        (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.compL 𝕜 (E × (E →L[𝕜] 𝕜)) E 𝕜).flip
      (ContinuousLinearMap.fst 𝕜 E (E →L[𝕜] 𝕜))) ∘L
    ContinuousLinearMap.snd 𝕜 E (E →L[𝕜] 𝕜)

/-- `modelLiouville` as a one-slot alternating map. -/
lemma modelLiouville_apply (u : E × (E →L[𝕜] 𝕜)) :
    modelLiouville 𝕜 E u = ContinuousAlternatingMap.ofSubsingleton 𝕜 (E × (E →L[𝕜] 𝕜)) 𝕜
      (0 : Fin 1) (u.2.comp (ContinuousLinearMap.fst 𝕜 E (E →L[𝕜] 𝕜))) := rfl

/-- `λ_(q, p)(v) = p v_q`. -/
lemma modelLiouville_apply_apply (u : E × (E →L[𝕜] 𝕜)) (a : Fin 1 → E × (E →L[𝕜] 𝕜)) :
    modelLiouville 𝕜 E u a = u.2 (a 0).1 := rfl

variable {HM : Type*} [TopologicalSpace HM]
  (I : ModelWithCorners 𝕜 E HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]
  [hM : IsManifold I (minSmoothness 𝕜 ∞) M]

/-- `minSmoothness 𝕜 n` is `n` over `ℝ` and `ℂ` and `ω` otherwise, so it is never below `n`: the
regularity `d` asks for implies the `C^∞` one the bundled statements below are stated at. -/
instance instIsManifoldInftyOfMinSmoothness : IsManifold I ∞ M := hM.of_le le_minSmoothness

/-- `T*M` carries the regularity `d` asks for. This is the one declaration that cases on
`IsRCLikeNormedField 𝕜`: under it `minSmoothness 𝕜 2` is `2` and Mathlib's hom-bundle chain
applies, and without it every `minSmoothness 𝕜 m` is `ω`, where the hypothesis on `M` is
analyticity and the chain applies at `ω`. -/
instance instIsManifoldMinSmoothnessTwoCotangentBundle :
    IsManifold (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (minSmoothness 𝕜 2) (CotangentBundle I M) := by
  by_cases h : IsRCLikeNormedField 𝕜
  · have := h
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  · have hω : ∀ m : ℕ∞ω, minSmoothness 𝕜 m = ω := minSmoothness_of_not_isRCLikeNormedField h
    have : IsManifold I ω M := by rw [← hω ∞]; exact hM
    rw [hω 2]
    infer_instance

/-- The chartwise derivative of `θ` is the constant model `modelLiouville` at every point of
the chart target: there `θ` is that linear map, by `chartRepr_tautologicalOneForm`. -/
lemma fderivWithin_chartRepr_tautologicalOneForm_of_mem (z₀ : CotangentBundle I M)
    {w : E × (E →L[𝕜] 𝕜)} (hw : w ∈ (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).target) :
    fderivWithin 𝕜 (DifferentialForm.chartRepr (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
        (tautologicalOneForm I M) z₀) (range (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))) w
      = modelLiouville 𝕜 E := by
  have heq : DifferentialForm.chartRepr (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
      (tautologicalOneForm I M) z₀ =ᶠ[𝓝[range (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))] w]
        ⇑(modelLiouville 𝕜 E) :=
    Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin_of_mem hw)
      fun _ hy ↦ chartRepr_tautologicalOneForm I M z₀ hy
  rw [heq.fderivWithin_eq (chartRepr_tautologicalOneForm I M z₀ hw)]
  exact ContinuousLinearMap.fderivWithin _
    ((I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)).uniqueDiffOn _ (extChartAt_target_subset_range z₀ hw))

/-- The same at the chart centre, which is the point `extDeriv` differentiates at. -/
lemma fderivWithin_chartRepr_tautologicalOneForm (z₀ : CotangentBundle I M) :
    fderivWithin 𝕜 (DifferentialForm.chartRepr (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
        (tautologicalOneForm I M) z₀) (range (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)))
        (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀ z₀) = modelLiouville 𝕜 E :=
  fderivWithin_chartRepr_tautologicalOneForm_of_mem I M z₀ (mem_extChartAt_target z₀)

/-- `dθ_z((v, β), (w, γ)) = β w - γ v`: the alternatization of the constant model. -/
lemma extDeriv_tautologicalOneForm_apply (z : CotangentBundle I M)
    (v w : E × (E →L[𝕜] 𝕜)) :
    DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M) z ![v, w] =
      v.2 w.1 - w.2 v.1 := by
  have hd : DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M) z =
      ContinuousAlternatingMap.alternatizeUncurryFin (modelLiouville 𝕜 E) := by
    rw [DifferentialForm.extDeriv_eq_alternatizeUncurryFin (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) _ z,
      fderivWithin_chartRepr_tautologicalOneForm I M z]
  have hv : ContinuousAlternatingMap.alternatizeUncurryFin (modelLiouville 𝕜 E) ![v, w] =
      v.2 w.1 - w.2 v.1 := by
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    simp [Fin.sum_univ_two, Fin.removeNth, modelLiouville_apply_apply, sub_eq_add_neg]
  exact (congrArg (fun g ↦ g ![v, w]) hd).trans hv

/-- The canonical symplectic form `ω = -dθ` of `T*M`. -/
def canonicalTwoForm : DifferentialForm (M := CotangentBundle I M)
    (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝕜 2 ∞ :=
  -(DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (m := ∞) (n := ∞) (by simp)
    (tautologicalForm I M))

/-- `ω_z((v, β), (w, γ)) = γ v - β w`, at every point of every `T*M`: Darboux's normal form,
obtained and not assumed. -/
lemma canonicalTwoForm_apply (z : CotangentBundle I M) (v w : E × (E →L[𝕜] 𝕜)) :
    canonicalTwoForm I M z ![v, w] = w.2 v.1 - v.2 w.1 := by
  have h : canonicalTwoForm I M z ![v, w] =
      -(DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M) z
        ![v, w]) := rfl
  rw [h, extDeriv_tautologicalOneForm_apply]
  ring

/-- In the preferred chart at any centre, `dθ` is the constant alternating map
`alternatizeUncurryFin (modelLiouville 𝕜 E)`: `chartRepr_extDeriv_eventuallyEq` reads the chart
representative of `dθ` off the chartwise derivative of `θ`, which is that constant everywhere on
the chart target. -/
lemma chartRepr_extDeriv_tautologicalOneForm_eventuallyEq (z₀ : CotangentBundle I M) :
    DifferentialForm.chartRepr (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
        (DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M)) z₀
      =ᶠ[𝓝[range (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))] (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀ z₀)]
        fun _ ↦ ContinuousAlternatingMap.alternatizeUncurryFin (modelLiouville 𝕜 E) := by
  have hσ : ContMDiffAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
      ((I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)).prod 𝓘(𝕜, (E × (E →L[𝕜] 𝕜)) [⋀^Fin 1]→L[𝕜] 𝕜)) 1
      (fun y ↦ TotalSpace.mk' ((E × (E →L[𝕜] 𝕜)) [⋀^Fin 1]→L[𝕜] 𝕜) y
        (tautologicalOneForm I M y)) z₀ :=
    (contMDiffAt_tautologicalOneForm I M z₀).of_le (by simp)
  filter_upwards [DifferentialForm.chartRepr_extDeriv_eventuallyEq
      (I := I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) hσ,
    extChartAt_target_mem_nhdsWithin z₀] with w hw hwt
  rw [hw]
  show ContinuousAlternatingMap.alternatizeUncurryFin
    (fderivWithin 𝕜 (DifferentialForm.chartRepr (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
      (tautologicalOneForm I M) z₀) (range (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))) w) = _
  rw [fderivWithin_chartRepr_tautologicalOneForm_of_mem I M z₀ hwt]

/-- `d(dθ) = 0`, pointwise and through the chart identity: the chart representative of `dθ` is
constant near the centre, and `fderivWithin` of a constant is `0`. No use is made of
`extDerivₗ_comp_extDerivₗ`, whose regularity hypothesis `minSmoothness 𝕜 2 ≤ ∞` is exactly
`IsRCLikeNormedField 𝕜`. -/
lemma extDeriv_extDeriv_tautologicalOneForm (z₀ : CotangentBundle I M) :
    DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
      (DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M)) z₀ = 0 := by
  have hc := chartRepr_extDeriv_tautologicalOneForm_eventuallyEq I M z₀
  rw [DifferentialForm.extDeriv_eq_alternatizeUncurryFin,
    hc.fderivWithin_eq (hc.eq_of_nhdsWithin (mem_of_mem_nhdsWithin
      (extChartAt_target_subset_range z₀ (mem_extChartAt_target z₀)) self_mem_nhdsWithin))]
  simp only [fderivWithin_fun_const]
  exact map_zero _

/-- `ω` is closed, in the unbundled spelling `IsSymplectic` asks for. -/
lemma extDeriv_canonicalTwoForm :
    DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) ⇑(canonicalTwoForm I M) = 0 := by
  have hcoe : (⇑(canonicalTwoForm I M) :
      Π y : CotangentBundle I M, TangentSpace (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) y [⋀^Fin 2]→L[𝕜]
        Trivial (CotangentBundle I M) 𝕜 y) = (-1 : 𝕜) •
      DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M) := by
    funext y
    show -(DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (tautologicalOneForm I M) y) = _
    simp
  funext z
  show DifferentialForm.extDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) ⇑(canonicalTwoForm I M) z = 0
  rw [hcoe, DifferentialForm.extDeriv_smul, extDeriv_extDeriv_tautologicalOneForm, smul_zero]

/-- `ω` is closed, as an equation between bundled forms. -/
lemma extDerivₗ_canonicalTwoForm :
    DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) ENat.coe_top_add_one.le
        (canonicalTwoForm I M) = 0 := by
  refine DFunLike.ext _ _ fun z ↦ ?_
  rw [DifferentialForm.extDerivₗ_apply, extDeriv_canonicalTwoForm]
  rfl

/-- `ω` is nondegenerate: `ω♭` is injective. This is where `SeparatingDual 𝕜 E` is paid, and it is
paid once — a vector killed by every `γ v - β w` has `v` killed by every `γ`, hence `v = 0`, and
then `β` killed by every `w`. Surjectivity of `ω♭` is a different statement, which needs
reflexivity. -/
lemma isNondegenerate_canonicalTwoForm [SeparatingDual 𝕜 E] :
    DifferentialForm.IsNondegenerate (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (canonicalTwoForm I M) := by
  intro z v hv
  have hv' : ∀ u : E × (E →L[𝕜] 𝕜), u.2 v.1 - v.2 u.1 = 0 := fun u ↦ by
    rw [← canonicalTwoForm_apply I M z v u]
    exact hv u
  have h1 : v.1 = 0 :=
    SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun f ↦ by
      simpa using hv' (0, f)
  have h2 : v.2 = 0 := by
    ext u
    simpa using hv' (u, 0)
  exact Prod.ext h1 h2

/-- `T*M` is a symplectic manifold: the canonical two-form is closed and nondegenerate, over
any nontrivially normed field whose dual separates points, with corners allowed and no dimension,
completeness or reflexivity hypothesis. -/
lemma isSymplectic_canonicalTwoForm [SeparatingDual 𝕜 E] :
    DifferentialForm.IsSymplectic (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (canonicalTwoForm I M) :=
  ⟨extDeriv_canonicalTwoForm I M, isNondegenerate_canonicalTwoForm I M⟩

/-- Uniqueness of a Hamiltonian field on `T*M`: `DifferentialForm.IsHamiltonian.unique` at the
canonical form. It consumes nondegeneracy alone, so `SeparatingDual 𝕜 E` and nothing else. -/
lemma isHamiltonian_canonicalTwoForm_unique [SeparatingDual 𝕜 E]
    {X Y : Cₛ^∞⟮I.prod 𝓘(𝕜, E →L[𝕜] 𝕜); E × (E →L[𝕜] 𝕜),
      (TangentSpace (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) : CotangentBundle I M → Type _)⟯}
    {f : DifferentialForm (M := CotangentBundle I M) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝕜 0 ∞}
    (hX : DifferentialForm.IsHamiltonian (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) ENat.coe_top_add_one.le
      (canonicalTwoForm I M) X f)
    (hY : DifferentialForm.IsHamiltonian (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) ENat.coe_top_add_one.le
      (canonicalTwoForm I M) Y f) :
    X = Y :=
  DifferentialForm.IsHamiltonian.unique (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
    (isNondegenerate_canonicalTwoForm I M) hX hY

/-- `θ_X ω = 0` on `T*M`, the infinitesimal invariance of the canonical form (Arnold, §38 A): a
solution of `i(X) ω = d f` preserves `ω` infinitesimally. It uses closedness alone, no
nondegeneracy, hence no `SeparatingDual`. The Hamiltonian function is of class
`minSmoothness 𝕜 ∞`, which is `∞` over `ℝ` and `ℂ`, because `IsHamiltonian.lieDeriv_eq_zero`
differentiates `f` twice. -/
lemma lieDeriv_canonicalTwoForm_eq_zero
    {X : Cₛ^∞⟮I.prod 𝓘(𝕜, E →L[𝕜] 𝕜); E × (E →L[𝕜] 𝕜),
      (TangentSpace (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) : CotangentBundle I M → Type _)⟯}
    {f : DifferentialForm (M := CotangentBundle I M) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝕜 0
      (minSmoothness 𝕜 ∞)}
    (hX : DifferentialForm.IsHamiltonian (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
        (ENat.coe_top_add_one.le.trans le_minSmoothness)
      (canonicalTwoForm I M) X f) :
    DifferentialForm.lieDeriv (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) ENat.coe_top_add_one.le X 2
        (canonicalTwoForm I M) = 0 :=
  DifferentialForm.IsHamiltonian.lieDeriv_eq_zero (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) ENat.coe_top_add_one.le
      (ENat.coe_top_add_one.le.trans le_minSmoothness)
    (minSmoothness_monotone ENat.LEInfty.out)
    (extDerivₗ_canonicalTwoForm I M) hX

end
