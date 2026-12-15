/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hessian
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricDivergence
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.RoughLaplacian
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.HomSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-!
# Scalar reduction and metric contraction of the rough Laplacian

The rough Laplacian on a trivial real line is the metric trace of the scalar Hessian.

## i. Overview

For any
metric connection this equals the divergence of the gradient. For Levi-Civita it therefore
recovers the intrinsic Laplacian. On bilinear forms the metric trace itself is parallel, so
the rough Laplacian commutes with it. Taking the form to be Ricci yields the scalar curvature
identity.

## ii. Key results

* `CovariantDerivative.IsPseudoMetricCompatible.roughLaplacian_trivial` gives div grad.
* `CovariantDerivative.IsPseudoMetricCompatible.roughLaplacian_metricTrace` commutes the rough
  Laplacian through the inverse metric contraction.
* `PseudoRiemannian.laplacian_metricTrace` applies this result to a `C²` germ.

## iii. Table of contents

- A. Scalar reduction and metric contraction of the rough Laplacian

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.LocalFrame`
-/

/-!
## A. Scalar reduction and metric contraction of the rough Laplacian
-/

open Bundle Filter PseudoInnerProductSpace CovariantDerivative
open scoped Manifold ContDiff Topology

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {f : M → ℝ} {x : M}

namespace CovariantDerivative

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

section Regularity

open FiberBundle Module Set

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ∞ω}

/-- Contraction in the two covariant tangent slots preserves differentiability of any
order available for the metric. Only the tangent bundle needs finite rank. -/
lemma contMDiffAt_metricContraction
    [ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I]
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)]
    {A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] V y}
    (hA : CMDiffAt n (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] F)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] V y) y (A y)) x) :
    CMDiffAt n (T% (fun y ↦ metricContraction (A y).toLinearMap₁₂)) x := by
  classical
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt ..
  let b := finBasis ℝ E
  let α := fun i y ↦ (e.localFrameCoeff I b i y).toContinuousLinearMap
  have hc (i) : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (α i y)) e.baseSet := by
    refine contMDiffOn_hom_section_of_apply (V₂ := Bundle.Trivial M ℝ)
      (m := n) e.open_baseSet fun s hs ho σ hσ y hy ↦ ?_
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_section_iff y).2
    exact contMDiffAt_localFrameCoeff (e := e) b (hs hy) (hσ.contMDiffAt (ho.mem_nhds hy)) i
  have h : CMDiffAt n (T% (fun y ↦ ∑ i, A y (e.localFrame b i y)
      (sharpL (TangentSpace I y) (α i y)))) x := by
    refine .sum_section fun i _ ↦ hA.clm_bundle_apply₂ ?_ ?_
    · exact (e.contMDiffOn_localFrame_baseSet n b i).contMDiffAt (e.open_baseSet.mem_nhds hx)
    · exact ((hc i).contMDiffAt (e.open_baseSet.mem_nhds hx)).sharpL_bundle
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [metricContraction_eq_sum (e.basisAt b hy)]
  apply congrArg (TotalSpace.mk' F y)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : e.localFrameCoeff I b i y = (e.basisAt b hy).coord i := by
    ext v
    have hc' := e.localFrameCoeff_apply_of_mem_baseSet (I := I) b hy (extend E v) i
    rw [extend_apply_self] at hc'
    exact hc'
  rw [e.localFrame_apply_of_mem_baseSet b hy, ← sharpL_coord_eq_dualBasis, ← hi]
  rfl

/-- The order drops by two when the two successive connection operators have the
indicated orders. This version also works for an infinite-dimensional target fibre. -/
lemma contMDiff_roughLaplacian_of_homBundle
    [ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I]
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)]
    (D : CovariantDerivative I E (TangentSpace I : M → Type _)) (C : CovariantDerivative I F V)
    [hD : ContMDiffCovariantDerivative (D.homBundle C) n]
    [hC : ContMDiffCovariantDerivative C (n + 1)]
    {s : Π y, V y} (hs : CMDiff (n + 1 + 1) (T% s)) :
    CMDiff n (T% (D.roughLaplacian C s)) := by
  have hh := hD.contMDiff.contMDiff (hC.contMDiff.contMDiff hs.contMDiffOn)
  exact fun y ↦ contMDiffAt_metricContraction
    ((contMDiffOn_univ.mp hh).contMDiffAt (x := y))

/-- Two derivatives are lost by the rough Laplacian. The base connection only enters
in the second differentiation, so one fewer derivative of it is used. -/
lemma contMDiff_roughLaplacian [FiniteDimensional ℝ F] [T2Space M] [IsManifold I (n + 1 + 1) M]
    [ContMDiffVectorBundle (n + 1 + 1) F V I] [ContMDiffVectorBundle 1 F V I]
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)]
    (D : CovariantDerivative I E (TangentSpace I : M → Type _)) (C : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative D n] [hC : ContMDiffCovariantDerivative C (n + 1)]
    (hn : n + 1 + 1 ≤ ∞) {s : Π y, V y} (hs : CMDiff (n + 1 + 1) (T% s)) :
    CMDiff n (T% (D.roughLaplacian C s)) := by
  have : IsManifold I (n + 1) M := .of_le (n := n + 1 + 1) le_self_add
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le (n := n + 1) le_self_add
  have : ContMDiffCovariantDerivative C n :=
    ContMDiffCovariantDerivative.of_le C le_self_add hn
  have hD := D.contMDiffCovariantDerivative_homBundle C (le_trans le_self_add hn)
  exact D.contMDiff_roughLaplacian_of_homBundle C hs

end Regularity

/-- The trace formula for the trivial real bundle needs no compatibility. -/
lemma roughLaplacian_trivial_eq_metricTrace (f : M → ℝ) (x : M) :
    cov.roughLaplacian (trivial I M ℝ) f x =
      metricTrace (cov.hessian (trivial I M ℝ) f x) :=
  metricContraction_toLinearMap₁₂ _

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- For differentiable differentials, metric compatibility identifies the two contractions. -/
lemma IsPseudoMetricCompatible.roughLaplacian_trivial_of_mdiff
    (hm : cov.IsPseudoMetricCompatible)
    (hd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (mvfderiv I f y)) x) :
    cov.roughLaplacian (trivial I M ℝ) f x = cov.divergence (PseudoRiemannian.gradient I f) x := by
  rw [roughLaplacian_trivial_eq_metricTrace, metricTrace_eq_trace_sharpL, divergence_apply]
  exact congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x ↦
    LinearMap.trace ℝ _ A.toLinearMap) (hm.cov_sharpL hd).symm

/-- On functions a metric connection suffices to identify the rough operator with div grad. -/
lemma IsPseudoMetricCompatible.roughLaplacian_trivial (hm : cov.IsPseudoMetricCompatible)
    (hf : CMDiffAt 2 f x) :
    cov.roughLaplacian (trivial I M ℝ) f x = cov.divergence (PseudoRiemannian.gradient I f) x := by
  exact hm.roughLaplacian_trivial_of_mdiff
    ((contMDiffAt_trivial (n := 1) hf).mdifferentiableAt one_ne_zero)

end CovariantDerivative

namespace CovariantDerivative

section Intrinsic

open PseudoRiemannian

variable [IsManifold I 2 M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- The intrinsic Laplacian is the metric trace of the Levi-Civita Hessian. -/
lemma _root_.PseudoRiemannian.laplacian_eq_metricTrace_hessian (hf : CMDiffAt 2 f x) :
    laplacian I f x =
      metricTrace ((pseudoLeviCivitaConnection I M).hessian (trivial I M ℝ) f x) := by
  rw [laplacian, ← (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).roughLaplacian_trivial
    hf, roughLaplacian_trivial_eq_metricTrace]

/-- The intrinsic scalar term in the section product rule is the metric Laplacian. -/
lemma IsPseudoLeviCivitaConnection.roughLaplacian_smul [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
    {D : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 1]
    (hD : D.IsPseudoLeviCivitaConnection) {s : Π y, V y}
    (hf : CMDiffAt 2 f x) (hs : CMDiffAt 2 (T% s) x) :
    D.roughLaplacian cov (f • s) x =
      laplacian I f x • s x + (2 : ℝ) • cov s x (gradient I f x) +
        f x • D.roughLaplacian cov s x := by
  rw [D.roughLaplacian_smul cov hf hs, hD.isPseudoMetricCompatible.roughLaplacian_trivial hf,
    hD.divergence_gradient_eq_laplacian hf.mdifferentiableAt_gradient]

variable {n : ℕ∞ω} [IsManifold I (n + 2) M]
  [IsContMDiffPseudoRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _)]

/-- The intrinsic operator takes `C^(n+2)` functions to `C^n` functions. -/
lemma _root_.PseudoRiemannian.contMDiff_laplacian
    (hf : ContMDiff I 𝓘(ℝ) (n + 1 + 1) f) : ContMDiff I 𝓘(ℝ) n (laplacian I f) := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M (n := n)
  exact (pseudoLeviCivitaConnection I M).contMDiff_divergence_gradient hf

/-- On an open set the same regularity follows directly from the local Koszul formula. -/
lemma _root_.PseudoRiemannian.contMDiffOn_laplacian {s : Set M}
    (hf : ContMDiffOn I 𝓘(ℝ) (n + 1 + 1) f s) (hs : IsOpen s) :
    ContMDiffOn I 𝓘(ℝ) n (laplacian I f) s :=
  (pseudoLeviCivitaConnection I M).contMDiffOn_divergence_gradient
    (contMDiffCovariantDerivativeOn_pseudoLeviCivitaConnection hs) hf hs

end Intrinsic

variable [T2Space M] [IsManifold I 2 M]

/-- Pulling a section through a parallel covector commutes with the rough Laplacian. -/
lemma roughLaplacian_linear_of_commute
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 1]
    (L : Π y, V y →ₗ[ℝ] ℝ) {s : Π y, V y}
    (hL : ∀ᶠ y in 𝓝 x, ∀ t : Π z, V z, MDiffAt (T% t) y → ∀ u : TangentSpace I y,
      mvfderiv I (fun z ↦ L z (t z)) y u = L y (cov t y u))
    (hs : CMDiffAt 2 (T% s) x)
    (ht : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (mvfderiv I (fun z ↦ L z (s z)) y)) x) :
    D.roughLaplacian (trivial I M ℝ) (fun z ↦ L z (s z)) x = L x (D.roughLaplacian cov s x) :=
  D.roughLaplacian_map_of_commute cov (trivial I M ℝ) L hL
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hs).mono
      fun _ hy ↦ hy.mdifferentiableAt two_ne_zero)
    (cov.mdifferentiableAt_covariantDerivative hs) ht

variable [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- An independent tangent connection can be used in the two Hessians. Only the connection
on the tensor indices must preserve the metric. -/
lemma IsPseudoMetricCompatible.roughLaplacian_metricTrace (hm : cov.IsPseudoMetricCompatible)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    {h : Π y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiffAt 2 (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)) x) :
    D.roughLaplacian (trivial I M ℝ) (fun y ↦ metricTrace (h y)) x =
      metricTrace (D.roughLaplacian (cov.homBundle (cov.homBundle (trivial I M ℝ))) h x) := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num
    infer_instance
  have hn : (1 + 1 : ℕ∞ω) ≤ ∞ := (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)).le
  have hdual := cov.contMDiffCovariantDerivative_homBundle (trivial I M ℝ) (n := 1) hn
  have := cov.contMDiffCovariantDerivative_homBundle (cov.homBundle (trivial I M ℝ)) (n := 1) hn
  let L (y : M) : (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := metricTrace
      map_add' := metricTrace_add
      map_smul' := metricTrace_smul }
  have (y : M) : ContinuousAdd (TangentSpace I y →L[ℝ] ℝ) := inferInstance
  let (y : M) : AddCommGroup (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :=
    inferInstance
  let C := cov.homBundle (cov.homBundle (trivial I M ℝ))
  have hd := C.mdifferentiableAt_covariantDerivative hh
  have he := ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hh).mono
    fun _ hy ↦ hy.mdifferentiableAt two_ne_zero
  refine D.roughLaplacian_map_of_commute C (trivial I M ℝ) L
    (.of_forall fun _ _ hA u ↦ hm.mvfderiv_metricTrace hA u) he hd ?_
  refine mdifferentiableAt_hom_section_of_apply (V₂ := Bundle.Trivial M ℝ) fun Y hY ↦ ?_
  refine (mdifferentiableAt_section I _).2 ?_
  have htr := (mdifferentiableAt_sharpL_comp (hd.clm_bundle_apply hY)).trace_bundle
  refine htr.congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy
  exact (hm.mvfderiv_metricTrace hy _).trans (metricTrace_eq_trace_sharpL _)

end CovariantDerivative

namespace PseudoRiemannian

/-- The metric trace of a `C²` field is `C²` for a `C²` metric. -/
lemma contMDiffAt_metricTrace [IsManifold I 2 M]
    [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiffAt 2 (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)) x) :
    CMDiffAt 2 (fun y ↦ metricTrace (h y)) x := by
  have (y : M) : ContinuousAdd (TangentSpace I y →L[ℝ] ℝ) := inferInstance
  have (y : M) : AddCommGroup (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := inferInstance
  obtain ⟨s, hhs, hso, hxs⟩ :=
    eventually_nhds_iff.mp ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hh)
  exact (contMDiffOn_metricTrace (h := h) hso
    fun y hy ↦ (hhs y hy).contMDiffWithinAt).contMDiffAt (hso.mem_nhds hxs)

variable [IsManifold I 3 M] [T2Space M]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

local notation "D" => pseudoLeviCivitaConnection I M

/-- Taking the metric trace of the tensor Laplacian gives the Laplacian of the trace. -/
lemma laplacian_metricTrace {h : Π y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiffAt 2 (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)) x) :
    laplacian I (fun y ↦ metricTrace (h y)) x =
      metricTrace ((D).roughLaplacian ((D).homBundle ((D).homBundle (trivial I M ℝ))) h x) := by
  have ht := contMDiffAt_metricTrace hh
  rw [laplacian,
    ← (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).roughLaplacian_trivial ht]
  exact (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).roughLaplacian_metricTrace (D) hh

/-- The Laplacian of scalar curvature is the trace of the rough Laplacian of Ricci.
Regularity is imposed directly on the Ricci field. -/
lemma laplacian_scalarCurvature
    (hr : CMDiffAt 2 (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y ((D).ricci y)) x) :
    laplacian I (D).scalarCurvature x =
      metricTrace ((D).roughLaplacian ((D).homBundle ((D).homBundle (trivial I M ℝ)))
        (D).ricci x) :=
  laplacian_metricTrace (h := (D).ricci) hr

end PseudoRiemannian
