/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IsManifold.MinSmoothness
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Deriv.Abs
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Mixed
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IsManifold.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.TangentCoordChange
public import PhyslibAlpha.ClassicalMechanics.EulerLagrange

/-!
# Momentum and the complete lift

An infinitesimal symmetry of a Lagrangian gives a first integral on the tangent bundle.

## i. Overview

The complete lift differentiates the tangent map of the flow. Pairing the fibre derivative
with the base field gives the conserved momentum, up to the boundary term of the symmetry.

## ii. Key results

* `contMDiff_tangentLiftFun`: the complete lift is `C^∞`.
* `hasMFDerivAt_tangentMap_flow`, `isMIntegralCurve_tangentMap_flow`: tangent-lifted flow curves
  are integral curves of `ξ^T`.
* `isInfinitesimalSymmetry_of_tangentMap_flow`: invariance of `L` under the lifted flow is a
  strict symmetry.
* `snd_mfderiv_fiberDerivMap_tangentLiftFun`: under a symmetry, the fibre block of
  `T𝔽L (ξ^T v)` is `-𝔽L v ∘ (Tξ)_fib + d f`.
* `mfderiv_energyFun_tangentLiftFun`: a symmetry preserves the energy, `ξ^T E_L = 0`.
* `isHamiltonian_tangentLift_momentum`: `i(ξ^T) Ω_L = d (J_ξ - f ∘ π)`.
* `lieDeriv_tangentLift_lagrangianOneForm`: `θ_{ξ^T} θ_L = d (f ∘ π)`, over `ℝ` or `ℂ`.
* `lieDeriv_momentum_sub_eq_zero`, `extDerivₗ_momentum_sub_apply_eq_zero_of_isHamiltonianCurve`:
  **Noether's theorem** on `TQ`; `lieDeriv_momentum_eq_zero` for a strict symmetry.
* `hasDerivAt_momentum_sub_eulerLagrange_model_space`: Noether's theorem along solutions of the
  Euler–Lagrange equation, on the model.

## iii. Table of contents

- A. The complete lift and Noether's theorem on `TQ`

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer (1989), §20.
* Y. Kosmann-Schwarzbach, *The Noether Theorems*, Springer (2011), §2.2.
* D. J. Saunders, *The Geometry of Jet Bundles*, Cambridge University Press (1989),
  Example 4.4.10.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd edition, Oxford University
  Press (2017), Exercise 3.1.21.
* S. Lang, *Differential and Riemannian Manifolds*, Springer (1995), V §7.
-/

/-!
## A. The complete lift and Noether's theorem on `TQ`
-/

@[expose] public section

open Bundle Set
open scoped Manifold ContDiff Topology
open ContinuousAlternatingMap

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H]

section FiberDerivChart

variable {I : ModelWithCorners 𝕜 E H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]

section One

variable [IsManifold I 1 Q]

/-- `𝔽L` in the chart at `p₀`: over the chart domain its fibre coordinate is the fibre
derivative of the chart readout `L̃` of `L` (`trivializationAt_fiberDerivMap_snd`). -/
lemma snd_writtenInExtChartAt_fiberDerivMap (L : TangentBundle I Q → 𝕜)
    (p₀ : TangentBundle I Q) {p : E × E} (hp : p.1 ∈ (extChartAt I p₀.proj).target) :
    (writtenInExtChartAt (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) p₀
        (Bundle.fiberDerivMap L) p).2 =
      fderiv 𝕜 (fun u : E ↦ writtenInExtChartAt (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) p₀ L (p.1, u)) p.2 := by
  obtain ⟨y, u₀⟩ := p
  have hb : (extChartAt I p₀.proj).symm y ∈
      (trivializationAt E (TangentSpace I) p₀.proj).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
    exact (extChartAt I p₀.proj).map_target hp
  refine (extChartAt_totalSpace_apply_snd (IB := I) (Bundle.fiberDerivMap L p₀) _).trans ?_
  rw [Function.comp_apply, Bundle.fiberDerivMap_proj, extChartAt_totalSpace_symm_apply p₀ hb u₀,
    Bundle.trivializationAt_fiberDerivMap_snd L p₀.proj hb,
    (trivializationAt E (TangentSpace I) p₀.proj).apply_mk_symm hb u₀]
  exact congrArg (fun φ : E → 𝕜 ↦ fderiv 𝕜 φ u₀) (funext fun u : E ↦
    (congrArg L (extChartAt_totalSpace_symm_apply p₀ hb u)).symm)

/-- The pairing `v ↦ 𝔽L v (v_fib)` in the chart at `v₀`: over the chart domain it pairs the
fibre coordinate of `𝔽L` with that of `v` (`Bundle.hom_trivializationAt_trivial_snd_apply_snd`).
-/
lemma writtenInExtChartAt_fiberDeriv_apply_self (L : TangentBundle I Q → 𝕜)
    (v₀ : TangentBundle I Q) {p : E × E} (hp : p.1 ∈ (extChartAt I v₀.proj).target) :
    writtenInExtChartAt (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) v₀
        (fun v : TangentBundle I Q ↦ Bundle.fiberDeriv L v v.2) p =
      (writtenInExtChartAt (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) v₀
        (Bundle.fiberDerivMap L) p).2 p.2 := by
  obtain ⟨y, u⟩ := p
  have hb : (extChartAt I v₀.proj).symm y ∈
      (trivializationAt E (TangentSpace I) v₀.proj).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
    exact (extChartAt I v₀.proj).map_target hp
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq]
  rw [extChartAt_totalSpace_symm_apply v₀ hb u, extChartAt_totalSpace_apply_snd,
    Bundle.fiberDerivMap]
  refine (Bundle.hom_trivializationAt_trivial_snd_apply_snd v₀.proj hb _ _).symm.trans ?_
  rw [Trivialization.apply_mk_symm _ hb]
  rfl

end One

variable [IsManifold I (minSmoothness 𝕜 ∞) Q] in
/-- The derivative of the pairing `v ↦ 𝔽L v (v_fib)`: `T𝔽L` on the covector, the identity on
the vector, `d (𝔽L v (v_fib)) x = (T𝔽L x)_fib (v_fib) + 𝔽L v (x_fib)`. -/
lemma mfderiv_fiberDeriv_apply_self {L : TangentBundle I Q → 𝕜}
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (1 + 1) L) (v : TangentBundle I Q) (x : E × E) :
    mfderiv (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (fun v : TangentBundle I Q ↦ Bundle.fiberDeriv L v v.2) v x =
      (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v
        x : E × (E →L[𝕜] 𝕜)).2 (@id E v.2) + Bundle.fiberDeriv L v x.2 := by
  obtain ⟨q, w⟩ := v
  have hR : range (I.prod 𝓘(𝕜, E)) = range I ×ˢ univ := by
    rw [ModelWithCorners.range_prod]; simp
  have hy : extChartAt I q q ∈ range I :=
    extChartAt_target_subset_range q (mem_extChartAt_target q)
  have hT := Bundle.mdifferentiableAt_fiberDerivMap hL one_ne_zero (⟨q, w⟩ : TangentBundle I Q)
  have hW := hT.differentiableWithinAt_writtenInExtChartAt
  rw [hR, extChartAt_tangentBundle_mk (I := I) q w w] at hW
  rw [((contMDiff_fiberDeriv_apply_self I Q hL ⟨q, w⟩).mdifferentiableAt one_ne_zero).mfderiv,
    hT.mfderiv, hR, extChartAt_tangentBundle_mk (I := I) q w w]
  refine (congrArg (fun T : E × E →L[𝕜] 𝕜 ↦ T x)
    (Filter.EventuallyEq.fderivWithin_eq_of_mem (Filter.eventually_of_mem
      (nhdsWithin_prod (extChartAt_target_mem_nhdsWithin q) Filter.univ_mem)
      fun p hp ↦ writtenInExtChartAt_fiberDeriv_apply_self L ⟨q, w⟩ hp.1)
      ⟨hy, mem_univ _⟩)).trans ?_
  refine (congrArg (fun T : E × E →L[𝕜] 𝕜 ↦ T x)
    (((hasFDerivAt_snd.comp_hasFDerivWithinAt _ hW.hasFDerivWithinAt).clm_apply
      hasFDerivWithinAt_snd).fderivWithin
      ((I.uniqueDiffOn.prod uniqueDiffOn_univ) _ ⟨hy, mem_univ _⟩))).trans ?_
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply]
  rw [add_comm]
  congr 1
  exact congrArg (fun φ : E →L[𝕜] 𝕜 ↦ φ x.2) (congrArg Prod.snd
    ((congrArg (fun z ↦ extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
      (Bundle.fiberDerivMap L ⟨q, w⟩) (Bundle.fiberDerivMap L z))
      (extChartAt_tangentBundle_symm_mk (I := I) q w w)).trans
      (extChartAt_cotangentBundle_self (Bundle.fiberDerivMap L ⟨q, w⟩))))

end FiberDerivChart

section General

variable (I : ModelWithCorners 𝕜 E H)
  (Q : Type*) [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I (minSmoothness 𝕜 ∞) Q]

/-- The _complete lift_ `ξ^T = κ ∘ Tξ` of a vector field on `Q`, pointwise: in the chart at
`π v`, the base block is `ξ` and the fibre block is that of `Tξ` at `v`. -/
def tangentLiftFun (ξ : Π q : Q, TangentSpace I q) (v : TangentBundle I Q) :
    TangentSpace (I.prod 𝓘(𝕜, E)) v :=
  ((ξ v.proj : E), (mfderiv I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q))
    v.proj v.2 : E × E).2)

/-- `T π ∘ ξ^T = ξ ∘ π`. -/
lemma mfderiv_proj_tangentLiftFun (ξ : Π q : Q, TangentSpace I q) (v : TangentBundle I Q) :
    mfderiv (I.prod 𝓘(𝕜, E)) I (π E (TangentSpace I)) v (tangentLiftFun I Q ξ v) = ξ v.proj :=
  DFunLike.congr_fun (Bundle.mfderiv_proj (IB := I) v) (tangentLiftFun I Q ξ v)

variable {I Q} in
/-- The complete lift in the chart at `v₀`: its base block is `ξ` read at `q₀`, its fibre block
is the fibre block of `Tξ` read at `q₀` (`inTangentCoordinates`). -/
lemma tangentCoordChange_tangentLiftFun {ξ : Π q : Q, TangentSpace I q} {v₀ v : TangentBundle I Q}
    (hξ : MDifferentiableAt I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) v.proj)
    (hv : v.proj ∈ (chartAt H v₀.proj).source) :
    tangentCoordChange (I.prod 𝓘(𝕜, E)) v v₀ v (tangentLiftFun I Q ξ v) =
      (tangentCoordChange I v.proj v₀.proj v.proj (ξ v.proj),
        (inTangentCoordinates I (I.prod 𝓘(𝕜, E)) (π E (TangentSpace I))
          (fun v : TangentBundle I Q ↦ (⟨v.proj, ξ v.proj⟩ : TangentBundle I Q))
          (fun v ↦ mfderiv I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) v.proj)
          v₀ v (tangentCoordChange I v.proj v₀.proj v.proj v.2) : E × E).2) := by
  refine Prod.ext ?_ ?_
  · exact (congrArg Prod.fst (tangentCoordChange_tangentBundle_apply hv (ξ v.proj)
      (mfderiv I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) v.proj v.2 : E × E).2) :)
  refine (tangentCoordChange_tangentBundle_apply_snd_swap hv v.2 (ξ v.proj)
    (mfderiv I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) v.proj
      v.2 : E × E).2).trans ?_
  refine (congrArg (fun y : E × E ↦ (tangentCoordChange (I.prod 𝓘(𝕜, E))
    (⟨v.proj, ξ v.proj⟩ : TangentBundle I Q) v₀ ⟨v.proj, ξ v.proj⟩ y).2)
    (Prod.ext (congrArg Prod.fst (DFunLike.congr_fun (Bundle.hasMFDerivAt_section hξ).mfderiv
      v.2)).symm rfl : ((@id E v.2,
      (mfderiv I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) v.proj v.2 : E × E).2) :
        E × E) = mfderiv I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) v.proj
          v.2)).trans ?_
  refine (congrArg (fun L : E × E →L[𝕜] E × E ↦ (L (mfderiv I (I.prod 𝓘(𝕜, E))
    (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) v.proj v.2)).2)
    (congrFun (tangentCoordChange_tangentBundle_congr (p₀ := v₀) (p₀' := ⟨v₀.proj, ξ v₀.proj⟩) rfl
      ⟨v.proj, ξ v.proj⟩) ⟨v.proj, ξ v.proj⟩)).trans ?_
  refine (congrArg (fun w : E ↦ (tangentCoordChange (I.prod 𝓘(𝕜, E))
    (⟨v.proj, ξ v.proj⟩ : TangentBundle I Q) ⟨v₀.proj, ξ v₀.proj⟩ ⟨v.proj, ξ v.proj⟩
    (mfderiv I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) v.proj w)).2)
    ((tangentCoordChange_comp (I := I) (w := v.proj) (x := v₀.proj) (y := v.proj) (z := v.proj)
      (v := v.2) ⟨⟨mem_extChartAt_source _, by rwa [extChartAt_source]⟩,
        mem_extChartAt_source _⟩).trans
      (tangentCoordChange_self (I := I) (mem_extChartAt_source _))).symm).trans ?_
  exact (congrArg (fun L : E →L[𝕜] E × E ↦ (L (tangentCoordChange I v.proj v₀.proj v.proj v.2)).2)
    (inTangentCoordinates_eq (I := I) (I' := I.prod 𝓘(𝕜, E)) (π E (TangentSpace I))
      (fun v : TangentBundle I Q ↦ (⟨v.proj, ξ v.proj⟩ : TangentBundle I Q))
      (fun v ↦ mfderiv I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) v.proj)
      (x₀ := v₀) (x := v) hv ((TangentBundle.mem_chart_source_iff _ _).2 hv)) :).symm

/-- The complete lift is `C^∞`, over any nontrivially normed field and with corners: near
`v₀` its readout is `tangentCoordChange_tangentLiftFun`, whose blocks are `ξ` and `Tξ` read at
`v₀`, `C^∞` by `contMDiffAt_section_iff` and Mathlib's `ContMDiffAt.mfderiv`. -/
lemma contMDiff_tangentLiftFun (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    ContMDiff (I.prod 𝓘(𝕜, E)) ((I.prod 𝓘(𝕜, E)).prod 𝓘(𝕜, E × E)) ∞
      (fun v ↦ TotalSpace.mk' (E × E)
        (E := (TangentSpace (I.prod 𝓘(𝕜, E)) : TangentBundle I Q → Type _)) v
        (tangentLiftFun I Q ξ v)) := fun v₀ ↦ by
  rw [contMDiffAt_section_iff]
  refine ContMDiffAt.congr_of_eventuallyEq ((((contMDiffAt_section_iff _).1
    (ξ.contMDiff v₀.proj)).comp v₀ (Bundle.contMDiff_proj _ v₀)).prodMk_space
    ((ContinuousLinearMap.snd 𝕜 E E).contMDiff.contMDiffAt.comp v₀
      ((ContMDiffAt.mfderiv (fun _ : TangentBundle I Q ↦
        fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) (π E (TangentSpace I))
        ((ξ.contMDiff v₀.proj).comp (v₀, v₀.proj) contMDiffAt_snd)
        (Bundle.contMDiff_proj _ v₀) (by simp)).clm_apply
        (Bundle.contMDiffAt_totalSpace_iff.1 contMDiffAt_id).2))) ?_
  filter_upwards [(FiberBundle.continuous_proj E (TangentSpace I : Q → Type _)).continuousAt
    |>.preimage_mem_nhds ((chartAt H v₀.proj).open_source.mem_nhds (mem_chart_source H v₀.proj))]
    with v hv
  exact tangentCoordChange_tangentLiftFun
    ((ξ.contMDiff v.proj).mdifferentiableAt (by simp)) hv

/-- The complete lift as a smooth vector field on `TQ`. -/
def tangentLift (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    Cₛ^∞⟮I.prod 𝓘(𝕜, E); E × E,
      (TangentSpace (I.prod 𝓘(𝕜, E)) : TangentBundle I Q → Type _)⟯ :=
  ⟨tangentLiftFun I Q ξ, contMDiff_tangentLiftFun I Q ξ⟩

@[simp] lemma tangentLift_apply (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯)
    (v : TangentBundle I Q) : tangentLift I Q ξ v = tangentLiftFun I Q ξ v :=
  rfl

/-- `ξ` is an _infinitesimal symmetry_ of `L` up to the divergence of `f`: `ξ^T L = (f ∘ π)˙`,
chart-free `T L (ξ^T v) = d f (v)`. Strict symmetry is `f = 0`
(`isInfinitesimalSymmetry_zero_iff`). `mfderiv` reads `0` where `f` is not differentiable, so the
theorems that use `f` ask it to be differentiable. -/
def IsInfinitesimalSymmetry (L : TangentBundle I Q → 𝕜) (ξ : Π q : Q, TangentSpace I q)
    (f : Q → 𝕜) : Prop :=
  ∀ v : TangentBundle I Q,
    mfderiv (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) L v (tangentLiftFun I Q ξ v) = mfderiv I 𝓘(𝕜) f v.proj v.2

/-- Strict symmetry, `ξ^T L = 0`, is the case `f = 0`. -/
lemma isInfinitesimalSymmetry_zero_iff (L : TangentBundle I Q → 𝕜)
    (ξ : Π q : Q, TangentSpace I q) :
    IsInfinitesimalSymmetry I Q L ξ 0 ↔
      ∀ v : TangentBundle I Q, mfderiv (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) L v (tangentLiftFun I Q ξ v) = 0 :=
  forall_congr' fun v ↦ Eq.congr_right
    ((congrArg (fun g : Q → 𝕜 ↦ mfderiv I 𝓘(𝕜) g v.proj v.2) Pi.zero_def).trans
      (DFunLike.congr_fun (mfderiv_const (I := I) (I' := 𝓘(𝕜)) (x := v.proj) (c := (0 : 𝕜))) _))

/-- The defect formula: under a symmetry up to the divergence of `f`, the fibre block of
`T𝔽L (ξ^T v)` is `-𝔽L v ∘ (Tξ)_fib + d f (π v)`, so `ξ^T` is `𝔽L`-related to the cotangent lift up
to `d f`. Only the fibre over `π v` is used, read in the chart at `π v`; `hn` is Schwarz on the
chart readout of `L`. No regularity of `ξ` or `f`: both sides read `mfderiv`. -/
lemma snd_mfderiv_fiberDerivMap_tangentLiftFun {n : ℕ∞ω} {L : TangentBundle I Q → 𝕜}
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) n L) (hn : minSmoothness 𝕜 2 ≤ n)
    {ξ : Π q : Q, TangentSpace I q} {f : Q → 𝕜} (hsym : IsInfinitesimalSymmetry I Q L ξ f)
    (v : TangentBundle I Q) :
    (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v
      (tangentLiftFun I Q ξ v) : E × (E →L[𝕜] 𝕜)).2 =
      -(Bundle.fiberDeriv L v).comp ((ContinuousLinearMap.snd 𝕜 E E).comp
        (mfderiv I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) v.proj)) +
        @id (TangentSpace I v.proj →L[𝕜] 𝕜) (mfderiv I 𝓘(𝕜) f v.proj) := by
  obtain ⟨q, w⟩ := v
  have h2 : (1 : ℕ∞ω) + 1 ≤ n := (by norm_num : (1 : ℕ∞ω) + 1 = 2).le.trans
    (le_minSmoothness.trans hn)
  have hR : range (I.prod 𝓘(𝕜, E)) = range I ×ˢ univ := by
    rw [ModelWithCorners.range_prod]; simp
  have hT := Bundle.mdifferentiableAt_fiberDerivMap (hL.of_le h2) one_ne_zero
    (⟨q, w⟩ : TangentBundle I Q)
  have hW := hT.differentiableWithinAt_writtenInExtChartAt
  rw [hR, extChartAt_tangentBundle_mk (I := I) q w w] at hW
  have hg := (contMDiffAt_iff.1 (hL ⟨q, w⟩)).2
  rw [hR, extChartAt_tangentBundle_mk (I := I) q w w] at hg
  have hy : extChartAt I q q ∈ range I :=
    extChartAt_target_subset_range q (mem_extChartAt_target q)
  rw [hT.mfderiv, hR, extChartAt_tangentBundle_mk (I := I) q w w]
  refine (congrArg (fun T : E × E →L[𝕜] E →L[𝕜] 𝕜 ↦ T (tangentLiftFun I Q ξ ⟨q, w⟩))
    ((hasFDerivAt_snd.comp_hasFDerivWithinAt _ hW.hasFDerivWithinAt).fderivWithin
      ((I.uniqueDiffOn.prod uniqueDiffOn_univ) _ ⟨hy, mem_univ w⟩)).symm).trans ?_
  refine (congrArg (fun T : E × E →L[𝕜] E →L[𝕜] 𝕜 ↦ T (tangentLiftFun I Q ξ ⟨q, w⟩))
    (Filter.EventuallyEq.fderivWithin_eq_of_mem (f := fun p : E × E ↦ fderiv 𝕜
      (fun u : E ↦ writtenInExtChartAt (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (⟨q, w⟩ : TangentBundle I Q) L
        (p.1, u)) p.2) (Filter.eventually_of_mem
          (nhdsWithin_prod (extChartAt_target_mem_nhdsWithin q) Filter.univ_mem)
          fun p hp ↦ snd_writtenInExtChartAt_fiberDerivMap L ⟨q, w⟩ hp.1)
      ⟨hy, mem_univ w⟩)).trans ?_
  refine (fderivWithin_fderiv_comp_prodMk_apply_eq hg hn I.uniqueDiffOn
    (I.range_subset_closure_interior hy) hy (c := (ξ q : E))
    (A := (ContinuousLinearMap.snd 𝕜 E E).comp
      (mfderiv I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) q))
    (D := mfderiv I 𝓘(𝕜) f q) fun w' ↦ Eq.trans (by
      rw [((hL ⟨q, w'⟩).mdifferentiableAt
        (lt_of_lt_of_le (by norm_num : (0 : ℕ∞ω) < 1 + 1) h2).ne').mfderiv, hR,
        extChartAt_tangentBundle_mk (I := I) q w' w']
      rfl) (hsym ⟨q, w'⟩)).trans ?_
  rw [Bundle.fiberDeriv_tangentBundle]
  exact congrArg (fun T : E →L[𝕜] 𝕜 ↦ -T.comp ((ContinuousLinearMap.snd 𝕜 E E).comp
      (mfderiv I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) q)) +
        @id (TangentSpace I q →L[𝕜] 𝕜) (mfderiv I 𝓘(𝕜) f q))
    (congrArg (fun φ : E → 𝕜 ↦ fderiv 𝕜 φ (@id E w)) (funext fun u : E ↦
      congrArg L (extChartAt_tangentBundle_symm_mk (I := I) q w u)))

/-- The energy is invariant under every symmetry up to a divergence: `ξ^T E_L = 0`. With
`A = (Tξ)_fib`, the pairing rule (`mfderiv_fiberDeriv_apply_self`) and the defect formula give
`ξ^T (𝔽L v (v_fib)) = -𝔽L v (A v_fib) + d f (v_fib) + 𝔽L v (A v_fib)`, and `ξ^T L = d f (v_fib)`:
the divergence term is fibre-linear and cancels. `hn` is that of the defect formula. -/
lemma mfderiv_energyFun_tangentLiftFun {n : ℕ∞ω} {L : TangentBundle I Q → 𝕜}
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) n L) (hn : minSmoothness 𝕜 2 ≤ n)
    {ξ : Π q : Q, TangentSpace I q} {f : Q → 𝕜} (hsym : IsInfinitesimalSymmetry I Q L ξ f)
    (v : TangentBundle I Q) :
    mfderiv (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (energyFun I Q L) v (tangentLiftFun I Q ξ v) = 0 := by
  have h2 : (1 : ℕ∞ω) + 1 ≤ n := (by norm_num : (1 : ℕ∞ω) + 1 = 2).le.trans
    (le_minSmoothness.trans hn)
  refine (congrArg (fun T : TangentSpace (I.prod 𝓘(𝕜, E)) v →L[𝕜] 𝕜 ↦
    T (tangentLiftFun I Q ξ v))
    ((((contMDiff_fiberDeriv_apply_self I Q (hL.of_le h2) v).mdifferentiableAt
      one_ne_zero).hasMFDerivAt.sub ((hL v).mdifferentiableAt
        (lt_of_lt_of_le (by norm_num : (0 : ℕ∞ω) < 1 + 1) h2).ne').hasMFDerivAt).mfderiv)).trans ?_
  refine sub_eq_zero.2 (((mfderiv_fiberDeriv_apply_self (hL.of_le h2) v
    (tangentLiftFun I Q ξ v)).trans ?_).trans (hsym v).symm)
  refine (congrArg (fun T : E →L[𝕜] 𝕜 ↦ T (@id E v.2) +
    Bundle.fiberDeriv L v (tangentLiftFun I Q ξ v).2)
    (snd_mfderiv_fiberDerivMap_tangentLiftFun I Q hL hn hsym v)).trans ?_
  exact (add_comm _ _).trans (add_neg_cancel_left (Bundle.fiberDeriv L v
    (mfderiv I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) v.proj v.2).2)
    (mfderiv I 𝓘(𝕜) f v.proj v.2))

/-- `J_ξ = θ_L (ξ^T)`, pointwise: the Noether current is the contraction of the Lagrangian
one-form with the complete lift. -/
lemma lagrangianOneForm_apply_tangentLiftFun (L : TangentBundle I Q → 𝕜)
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L) (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯)
    (v : TangentBundle I Q) :
    lagrangianOneForm I Q L hL v ![tangentLiftFun I Q ξ v] = momentum I Q L hL ξ v ![] :=
  lagrangianOneForm_apply I Q L hL v _

/-- `J_ξ = i(ξ^T) θ_L` as `0`-forms. -/
lemma interiorProduct_tangentLift_lagrangianOneForm (L : TangentBundle I Q → 𝕜)
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L) (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    DifferentialForm.interiorProduct (I.prod 𝓘(𝕜, E)) (tangentLift I Q ξ)
      (lagrangianOneForm I Q L hL) = momentum I Q L hL ξ :=
  ContMDiffSection.ext fun v ↦ ContinuousAlternatingMap.ext fun w ↦ by
    obtain rfl := Subsingleton.elim w ![]
    exact lagrangianOneForm_apply_tangentLiftFun I Q L hL ξ v

/-- The derivative of the Noether current:
`d J_ξ (x) = (T𝔽L x)_fib (ξ q) + 𝔽L v ((Tξ x_base)_fib)` with `q = π v`, `J_ξ = P_ξ ∘ 𝔽L`
differentiated through `mfderiv_phaseMomentumFun_apply`. No symmetry, over any nontrivially
normed field, corners included. -/
lemma mfderiv_momentumFun_apply {L : TangentBundle I Q → 𝕜}
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (1 + 1) L)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (v : TangentBundle I Q) (x : E × E) :
    mfderiv (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (fun v : TangentBundle I Q ↦ Bundle.fiberDeriv L v (ξ v.proj))
        v x =
      (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v
        x : E × (E →L[𝕜] 𝕜)).2 (ξ v.proj) + Bundle.fiberDeriv L v ((mfderiv I (I.prod 𝓘(𝕜, E))
          (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) v.proj x.1 : E × E).2) := by
  have hT := Bundle.mdifferentiableAt_fiberDerivMap hL one_ne_zero v
  refine (DFunLike.congr_fun (mfderiv_comp v (g := fun z : CotangentBundle I Q ↦ z.2 (ξ z.proj))
    ((contMDiff_phaseMomentumFun I Q ξ _).mdifferentiableAt (by simp)) hT) x).trans
    ((mfderiv_phaseMomentumFun_apply I Q ξ _ _).trans ?_)
  exact congrArg (fun a : E ↦ (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
    (Bundle.fiberDerivMap L) v x : E × (E →L[𝕜] 𝕜)).2 (ξ v.proj) + Bundle.fiberDeriv L v
      ((mfderiv I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) v.proj a : E × E).2))
    (Bundle.fst_mfderiv_fiberDerivMap_apply L hT x)

/-- `Ω_L (ξ^T, x) = d (J_ξ - f ∘ π) (x)` under a symmetry up to the divergence of `f`: the
defect formula and `mfderiv_momentumFun_apply`, with `f` differentiable at `π v`. The one
smoothness hypothesis, `C^{minSmoothness 𝕜 ∞}` (`C^∞` over `ℝ` or `ℂ`, analytic otherwise), is
the conjunction of `C^∞`, which types `Ω_L`, and the defect formula's `C^{minSmoothness 𝕜 2}`
(`minSmoothness_infty_le_iff`), so the statement holds over any nontrivially normed field. -/
lemma lagrangianTwoForm_tangentLiftFun_apply {L : TangentBundle I Q → 𝕜}
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (minSmoothness 𝕜 ∞) L)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) {f : Q → 𝕜}
    (hsym : IsInfinitesimalSymmetry I Q L ξ f) (v : TangentBundle I Q)
    (hf : MDifferentiableAt I 𝓘(𝕜) f v.proj) (x : E × E) :
    lagrangianTwoForm I Q L (hL.of_le le_minSmoothness) v ![tangentLiftFun I Q ξ v, x] =
      mfderiv (I.prod 𝓘(𝕜, E)) 𝓘(𝕜)
        (fun v : TangentBundle I Q ↦ Bundle.fiberDeriv L v (ξ v.proj) - f v.proj) v x := by
  have hT := Bundle.mdifferentiableAt_fiberDerivMap (n := ∞)
    (hL.of_le (ENat.coe_top_add_one.le.trans le_minSmoothness)) (by simp) v
  refine (lagrangianTwoForm_apply I Q L _ v _ x).trans (Eq.trans ?_ (DFunLike.congr_fun
    ((((contMDiff_phaseMomentumFun I Q ξ).comp (Bundle.contMDiff_fiberDerivMap (n := ∞)
      (hL.of_le (ENat.coe_top_add_one.le.trans le_minSmoothness))) v).mdifferentiableAt
        (by simp)).hasMFDerivAt.sub
      (hf.hasMFDerivAt.comp v (Bundle.hasMFDerivAt_proj v))).mfderiv x).symm)
  refine (congrArg₂ HSub.hSub (congrArg (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
    (Bundle.fiberDerivMap L) v x : E × (E →L[𝕜] 𝕜)).2
      (Bundle.fst_mfderiv_fiberDerivMap_apply L hT (tangentLiftFun I Q ξ v)))
    ((congrArg (fun φ : E →L[𝕜] 𝕜 ↦ φ (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
      (Bundle.fiberDerivMap L) v x : E × (E →L[𝕜] 𝕜)).1)
      (snd_mfderiv_fiberDerivMap_tangentLiftFun I Q hL (minSmoothness_infty_le_iff.1 le_rfl).2 hsym
        v)).trans
      (congrArg (fun a : E ↦ (-(Bundle.fiberDeriv L v).comp ((ContinuousLinearMap.snd 𝕜 E E).comp
        (mfderiv I (I.prod 𝓘(𝕜, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) v.proj)) +
        @id (TangentSpace I v.proj →L[𝕜] 𝕜) (mfderiv I 𝓘(𝕜) f v.proj)) a)
        (Bundle.fst_mfderiv_fiberDerivMap_apply L hT x)))).trans ?_
  refine (sub_add_eq_sub_sub _ _ _).trans ((congrArg (· - _) (sub_neg_eq_add _ _)).trans ?_)
  exact congrArg (· - _) (mfderiv_momentumFun_apply I Q (hL.of_le ((by norm_num :
    (1 : ℕ∞ω) + 1 = 2).le.trans (le_minSmoothness.trans (minSmoothness_infty_le_iff.1 le_rfl).2)))
      ξ v x).symm

/-- `i(ξ^T) Ω_L = d (J_ξ - f ∘ π)`: under a symmetry up to the divergence of a `C^∞` `f`, the
complete lift solves Hamilton's equation for `(Ω_L, J_ξ - f ∘ π)`. Over any nontrivially normed
field (`hL` as in `lagrangianTwoForm_tangentLiftFun_apply`); no nondegeneracy. -/
lemma isHamiltonian_tangentLift_momentum {L : TangentBundle I Q → 𝕜}
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (minSmoothness 𝕜 ∞) L)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) {f : Q → 𝕜}
    (hf : ContMDiff I 𝓘(𝕜) ∞ f) (hsym : IsInfinitesimalSymmetry I Q L ξ f) :
    DifferentialForm.IsHamiltonian (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le
      (lagrangianTwoForm I Q L (hL.of_le le_minSmoothness)) (tangentLift I Q ξ)
      (momentum I Q L (hL.of_le le_minSmoothness) ξ - (DifferentialForm.zeroFormEquiv
        (M := TangentBundle I Q) (I.prod 𝓘(𝕜, E)) 𝕜 (n := ∞)).symm
        ⟨fun v ↦ f v.proj, hf.comp (Bundle.contMDiff_proj _)⟩) :=
  ContMDiffSection.ext fun v ↦ ContinuousAlternatingMap.ext fun w ↦ by
    refine Fin.consCases (fun x₀ x ↦ ?_) w
    obtain rfl := Subsingleton.elim x ![]
    refine Eq.trans ?_
      (DifferentialForm.extDerivₗ_zeroForm_apply
          (I.prod 𝓘(𝕜, E)) 𝕜 ENat.coe_top_add_one.le _ v x₀).symm
    exact lagrangianTwoForm_tangentLiftFun_apply I Q hL ξ hsym v
      ((hf v.proj).mdifferentiableAt (by simp)) x₀

/-- `i(ξ^T) Ω_L = d J_ξ` for a strict symmetry: `isHamiltonian_tangentLift_momentum` at
`f = 0`. -/
lemma isHamiltonian_tangentLift_momentum_of_zero {L : TangentBundle I Q → 𝕜}
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (minSmoothness 𝕜 ∞) L)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯)
    (hsym : IsInfinitesimalSymmetry I Q L ξ 0) :
    DifferentialForm.IsHamiltonian (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le
      (lagrangianTwoForm I Q L (hL.of_le le_minSmoothness))
      (tangentLift I Q ξ) (momentum I Q L (hL.of_le le_minSmoothness) ξ) :=
  Eq.trans (isHamiltonian_tangentLift_momentum I Q hL ξ contMDiff_const hsym)
    (congrArg (DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le) (sub_eq_self.2
      (ContMDiffSection.ext fun _ ↦ ContinuousAlternatingMap.ext fun _ ↦ rfl)))

/-- `θ_{ξ^T} θ_L` is the defect: `θ_{ξ^T} θ_L (x) = (T𝔽L (ξ^T v))_fib (x_base) +
𝔽L v ((Tξ x_base)_fib)`, for every vector field `ξ`, by Cartan
(`lieDeriv_eq_extDerivₗ_interiorProduct_sub`): it vanishes exactly where `ξ^T` is `𝔽L`-related
to the cotangent lift (the defect term of Saunders, Example 4.4.10).
Over `ℝ` or `ℂ` only: `hp`, which `dθ_L = -Ω_L` consumes, is `IsRCLikeNormedField 𝕜`
(`minSmoothness_infty_le_iff`, `minSmoothness_eq_infty`). -/
lemma lieDeriv_tangentLift_lagrangianOneForm_apply (hp : minSmoothness 𝕜 2 ≤ ∞)
    {L : TangentBundle I Q → 𝕜} (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯)
    (v : TangentBundle I Q) (x : E × E) :
    DifferentialForm.lieDeriv (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le (tangentLift I Q ξ) 1
        (lagrangianOneForm I Q L hL) v ![x] =
      (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v
        (tangentLiftFun I Q ξ v) : E × (E →L[𝕜] 𝕜)).2 x.1 +
      Bundle.fiberDeriv L v ((mfderiv I (I.prod 𝓘(𝕜, E))
        (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I Q)) v.proj x.1 : E × E).2) := by
  have hT := Bundle.mdifferentiableAt_fiberDerivMap (n := ∞) (hL.of_le (by simp)) (by simp) v
  rw [DifferentialForm.lieDeriv_eq_extDerivₗ_interiorProduct_sub _ ENat.coe_top_add_one.le
    (extDerivₗ_lagrangianOneForm_of_minSmoothness_le I Q hp L hL),
    interiorProduct_tangentLift_lagrangianOneForm]
  refine (congrArg₂ HSub.hSub ((DifferentialForm.extDerivₗ_zeroForm_apply (I.prod 𝓘(𝕜, E)) 𝕜
    ENat.coe_top_add_one.le (momentum I Q L hL ξ) v x).trans (mfderiv_momentumFun_apply I Q
        (hL.of_le
      ((by norm_num : (1 : ℕ∞ω) + 1 = 2).le.trans (le_minSmoothness.trans hp))) ξ v x))
    ((lagrangianTwoForm_apply I Q L hL v _ x).trans (congrArg₂ HSub.hSub
      (congrArg (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v
        x : E × (E →L[𝕜] 𝕜)).2
        (Bundle.fst_mfderiv_fiberDerivMap_apply L hT (tangentLiftFun I Q ξ v)))
      (congrArg (mfderiv (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (Bundle.fiberDerivMap L) v
        (tangentLiftFun I Q ξ v) : E × (E →L[𝕜] 𝕜)).2
        (Bundle.fst_mfderiv_fiberDerivMap_apply L hT x))))).trans ?_
  exact (add_sub_sub_cancel _ _ _).trans (add_comm _ _)

/-- The Lie derivative of `θ_L` along a symmetry: under a symmetry up to the divergence of a `C^∞`
`f`, `θ_{ξ^T} θ_L = d (f ∘ π)` (Cartan with `i(ξ^T) θ_L = J_ξ` and `i(ξ^T) Ω_L = d (J_ξ - f ∘ π)`).
Over `ℝ` or `ℂ` only: `hp`, which `dθ_L = -Ω_L` consumes, is `IsRCLikeNormedField 𝕜`
(`minSmoothness_infty_le_iff`, `minSmoothness_eq_infty`). -/
lemma lieDeriv_tangentLift_lagrangianOneForm (hp : minSmoothness 𝕜 2 ≤ ∞)
    {L : TangentBundle I Q → 𝕜} (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) {f : Q → 𝕜}
    (hf : ContMDiff I 𝓘(𝕜) ∞ f) (hsym : IsInfinitesimalSymmetry I Q L ξ f) :
    DifferentialForm.lieDeriv (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le (tangentLift I Q ξ) 1
        (lagrangianOneForm I Q L hL) =
      DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le
          ((DifferentialForm.zeroFormEquiv
        (M := TangentBundle I Q) (I.prod 𝓘(𝕜, E)) 𝕜 (n := ∞)).symm
        ⟨fun v ↦ f v.proj, hf.comp (Bundle.contMDiff_proj _)⟩) := by
  rw [(isHamiltonian_tangentLift_momentum I Q
    (hL.of_le (minSmoothness_infty_le_iff.2
        ⟨ENat.coe_top_add_one.le, hp⟩)) ξ hf hsym).lieDeriv_eq_extDerivₗ_sub
    _ ENat.coe_top_add_one.le (extDerivₗ_lagrangianOneForm_of_minSmoothness_le I Q hp L hL),
    interiorProduct_tangentLift_lagrangianOneForm, sub_sub_cancel]

/-- A strict symmetry preserves `θ_L`: `θ_{ξ^T} θ_L = 0`. Over `ℝ` or `ℂ` only: `hp`, which
`dθ_L = -Ω_L` consumes, is `IsRCLikeNormedField 𝕜` (`minSmoothness_infty_le_iff`,
`minSmoothness_eq_infty`). -/
lemma lieDeriv_tangentLift_lagrangianOneForm_eq_zero (hp : minSmoothness 𝕜 2 ≤ ∞)
    {L : TangentBundle I Q → 𝕜} (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) ∞ L)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (hsym : IsInfinitesimalSymmetry I Q L ξ 0) :
    DifferentialForm.lieDeriv (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le (tangentLift I Q ξ) 1
      (lagrangianOneForm I Q L hL) = 0 :=
  (isHamiltonian_tangentLift_momentum_of_zero I Q
    (hL.of_le (minSmoothness_infty_le_iff.2 ⟨ENat.coe_top_add_one.le, hp⟩)) ξ hsym
    ).lieDeriv_eq_zero_of_interiorProduct _ ENat.coe_top_add_one.le
      (extDerivₗ_lagrangianOneForm_of_minSmoothness_le I Q hp L hL)
    (interiorProduct_tangentLift_lagrangianOneForm I Q L hL ξ)

/-- `i(ξ^T) d E_L = 0`: `mfderiv_energyFun_tangentLiftFun` as `0`-forms. -/
lemma interiorProduct_tangentLift_extDerivₗ_energy {L : TangentBundle I Q → 𝕜}
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (minSmoothness 𝕜 ∞) L)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) {f : Q → 𝕜}
    (hsym : IsInfinitesimalSymmetry I Q L ξ f) :
    DifferentialForm.interiorProduct (I.prod 𝓘(𝕜, E)) (tangentLift I Q ξ)
      (DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le
        (energy I Q L (hL.of_le le_minSmoothness))) = 0 :=
  ContMDiffSection.ext fun v ↦ ContinuousAlternatingMap.ext fun w ↦ by
    obtain rfl := Subsingleton.elim w ![]
    exact (extDerivₗ_energy_apply I Q L _ v _).trans
      (mfderiv_energyFun_tangentLiftFun I Q hL (minSmoothness_infty_le_iff.1 le_rfl).2 hsym v)

/-- **Noether's theorem** on `TQ`: for a symmetry up to the divergence of a `C^∞` `f`,
`J_ξ - f ∘ π` is a first integral of every Lagrangian field, `θ_X (J_ξ - f ∘ π) = 0`:
`IsHamiltonian.lieDeriv_eq_zero_iff` with `i(ξ^T) d E_L = 0`. Over any nontrivially normed field
(`hL` as above), with no nondegeneracy of `Ω_L`. -/
lemma lieDeriv_momentum_sub_eq_zero {L : TangentBundle I Q → 𝕜}
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (minSmoothness 𝕜 ∞) L)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) {f : Q → 𝕜}
    (hf : ContMDiff I 𝓘(𝕜) ∞ f)
        (hsym : IsInfinitesimalSymmetry I Q L ξ f) {X : Cₛ^∞⟮I.prod 𝓘(𝕜, E); E × E,
      (TangentSpace (I.prod 𝓘(𝕜, E)) : TangentBundle I Q → Type _)⟯}
    (hX : IsLagrangianField I Q L (hL.of_le le_minSmoothness) X) :
    DifferentialForm.lieDeriv (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le X 0
      (momentum I Q L (hL.of_le le_minSmoothness) ξ -
      (DifferentialForm.zeroFormEquiv (M := TangentBundle I Q) (I.prod 𝓘(𝕜, E)) 𝕜).symm
        ⟨fun v ↦ f v.proj, hf.comp (Bundle.contMDiff_proj _)⟩) = 0 :=
  (DifferentialForm.IsHamiltonian.lieDeriv_eq_zero_iff (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le
    (isHamiltonian_tangentLift_momentum I Q hL ξ hf hsym) (X := X)).2
    ((congrArg (DifferentialForm.interiorProduct (I.prod 𝓘(𝕜, E)) (tangentLift I Q ξ)) hX).trans
      (interiorProduct_tangentLift_extDerivₗ_energy I Q hL ξ hsym))

/-- **Noether's theorem** on `TQ` for a strict symmetry (Arnold, §20 A): `J_ξ` is a first
integral of every Lagrangian field. -/
lemma lieDeriv_momentum_eq_zero {L : TangentBundle I Q → 𝕜}
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (minSmoothness 𝕜 ∞) L)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯)
    (hsym : IsInfinitesimalSymmetry I Q L ξ 0)
    {X : Cₛ^∞⟮I.prod 𝓘(𝕜, E); E × E,
      (TangentSpace (I.prod 𝓘(𝕜, E)) : TangentBundle I Q → Type _)⟯}
    (hX : IsLagrangianField I Q L (hL.of_le le_minSmoothness) X) :
    DifferentialForm.lieDeriv (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le X 0
      (momentum I Q L (hL.of_le le_minSmoothness) ξ) = 0 :=
  (DifferentialForm.IsHamiltonian.lieDeriv_eq_zero_iff (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le
    (isHamiltonian_tangentLift_momentum_of_zero I Q hL ξ hsym) (X := X)).2
    ((congrArg (DifferentialForm.interiorProduct (I.prod 𝓘(𝕜, E)) (tangentLift I Q ξ)) hX).trans
      (interiorProduct_tangentLift_extDerivₗ_energy I Q hL ξ hsym))

/-- **Noether's theorem** along a Hamiltonian curve of `(Ω_L, E_L)`: `d (J_ξ - f ∘ π) (ċ) = 0`, by
`IsHamiltonian.extDerivₗ_apply_eq_zero_of_isHamiltonianCurve`; no closedness, no nondegeneracy. -/
lemma extDerivₗ_momentum_sub_apply_eq_zero_of_isHamiltonianCurve {L : TangentBundle I Q → 𝕜}
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (minSmoothness 𝕜 ∞) L)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) {f : Q → 𝕜}
    (hf : ContMDiff I 𝓘(𝕜) ∞ f)
        (hsym : IsInfinitesimalSymmetry I Q L ξ f) {c : 𝕜 → TangentBundle I Q}
    (hc : DifferentialForm.IsHamiltonianCurve (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le
      (lagrangianTwoForm I Q L (hL.of_le le_minSmoothness))
      (energy I Q L (hL.of_le le_minSmoothness)) c) (t : 𝕜) :
    DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le (momentum I Q L
        (hL.of_le le_minSmoothness) ξ -
      (DifferentialForm.zeroFormEquiv (M := TangentBundle I Q) (I.prod 𝓘(𝕜, E)) 𝕜).symm
        ⟨fun v ↦ f v.proj, hf.comp (Bundle.contMDiff_proj _)⟩) (c t)
      ![mfderiv 𝓘(𝕜) (I.prod 𝓘(𝕜, E)) c t (1 : 𝕜)] = 0 :=
  (isHamiltonian_tangentLift_momentum I Q hL ξ hf hsym
    ).extDerivₗ_apply_eq_zero_of_isHamiltonianCurve _ ENat.coe_top_add_one.le
    (interiorProduct_tangentLift_extDerivₗ_energy I Q hL ξ hsym) hc t

/-- **Noether's theorem** along a Hamiltonian curve, for a strict symmetry: `d J_ξ (ċ) = 0`. -/
lemma extDerivₗ_momentum_apply_eq_zero_of_isHamiltonianCurve {L : TangentBundle I Q → 𝕜}
    (hL : ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) (minSmoothness 𝕜 ∞) L)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯)
    (hsym : IsInfinitesimalSymmetry I Q L ξ 0)
    {c : 𝕜 → TangentBundle I Q}
    (hc : DifferentialForm.IsHamiltonianCurve (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le
      (lagrangianTwoForm I Q L (hL.of_le le_minSmoothness))
      (energy I Q L (hL.of_le le_minSmoothness)) c) (t : 𝕜) :
    DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le
      (momentum I Q L (hL.of_le le_minSmoothness) ξ) (c t)
      ![mfderiv 𝓘(𝕜) (I.prod 𝓘(𝕜, E)) c t (1 : 𝕜)] = 0 :=
  (isHamiltonian_tangentLift_momentum_of_zero I Q hL ξ hsym
    ).extDerivₗ_apply_eq_zero_of_isHamiltonianCurve _ ENat.coe_top_add_one.le
    (interiorProduct_tangentLift_extDerivₗ_energy I Q hL ξ hsym) hc t

/-- `d (f ∘ π) (x) = d f (x_base)`: `extDerivₗ_zeroForm_apply` and the chain rule through
`T π`. -/
lemma extDerivₗ_zeroForm_comp_proj_apply {f : Q → 𝕜} (hf : ContMDiff I 𝓘(𝕜) ∞ f)
    (v : TangentBundle I Q) (x : E × E) :
    DifferentialForm.extDerivₗ (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le
        ((DifferentialForm.zeroFormEquiv
        (M := TangentBundle I Q) (I.prod 𝓘(𝕜, E)) 𝕜 (n := ∞)).symm
        ⟨fun v ↦ f v.proj, hf.comp (Bundle.contMDiff_proj _)⟩) v ![x] =
      mfderiv I 𝓘(𝕜) f v.proj x.1 :=
  (DifferentialForm.extDerivₗ_zeroForm_apply (I.prod 𝓘(𝕜, E)) 𝕜 ENat.coe_top_add_one.le _ v x).trans
    (DFunLike.congr_fun ((((hf v.proj).mdifferentiableAt (by simp)).hasMFDerivAt.comp v
      (Bundle.hasMFDerivAt_proj v)).mfderiv) x)

/-- `θ_X (f ∘ π) = d f (X_base)` for every field `X` on `TQ`. -/
lemma lieDeriv_zeroForm_comp_proj_apply {f : Q → 𝕜} (hf : ContMDiff I 𝓘(𝕜) ∞ f)
    (X : Cₛ^∞⟮I.prod 𝓘(𝕜, E); E × E,
      (TangentSpace (I.prod 𝓘(𝕜, E)) : TangentBundle I Q → Type _)⟯) (v : TangentBundle I Q) :
    DifferentialForm.lieDeriv (I.prod 𝓘(𝕜, E)) ENat.coe_top_add_one.le X 0
        ((DifferentialForm.zeroFormEquiv
        (M := TangentBundle I Q) (I.prod 𝓘(𝕜, E)) 𝕜 (n := ∞)).symm
        ⟨fun v ↦ f v.proj, hf.comp (Bundle.contMDiff_proj _)⟩) v ![] =
      mfderiv I 𝓘(𝕜) f v.proj (X v).1 :=
  (DifferentialForm.lieDeriv_zeroForm_apply _ 𝕜 ENat.coe_top_add_one.le X _ v).trans
    ((DifferentialForm.extDerivₗ_zeroForm_apply _ 𝕜 ENat.coe_top_add_one.le _ v (X v)).symm.trans
      (extDerivₗ_zeroForm_comp_proj_apply I Q hf v (X v)))

end General

section Flow

variable {I : ModelWithCorners 𝕜 E H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  [IsManifold I (minSmoothness 𝕜 ∞) Q]

/-- The flow relation at one time: for a `C^{minSmoothness 𝕜 2}` family `φ` (`C²` over `ℝ`
or `ℂ`, analytic otherwise) whose curves `t ↦ φ t x` are tangent to `ξ` at `t₀` for every `x`
near `π v`, the curve `t ↦ T φ_t v` has velocity
`ξ^T (T φ_{t₀} v)` at `t₀`, `ξ` differentiable at `φ_{t₀} (π v)`. In the charts at `π v` and
`φ_{t₀} (π v)` the fibre block is `∂_y φ̃ (t, y₀) w`, and `∂_t ∂_y φ̃ = ∂_y ∂_t φ̃ = ∂_y (ξ̃ ∘ φ̃)`
(`hasDerivAt_fderivWithin_apply_of_hasDerivAt`, Schwarz within `univ ×ˢ range I`, corners
included). -/
lemma hasMFDerivAt_tangentMap_flow {φ : 𝕜 → Q → Q} {ξ : Π x : Q, TangentSpace I x} {t₀ : 𝕜}
    {v : TangentBundle I Q}
    (hφ : ContMDiffAt (𝓘(𝕜, 𝕜).prod I) I (minSmoothness 𝕜 2) (Function.uncurry φ)
      (t₀, v.proj))
    (hflow : ∀ᶠ x in 𝓝 v.proj, HasMFDerivAt 𝓘(𝕜, 𝕜) I (fun t ↦ φ t x) t₀
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (ξ (φ t₀ x))))
    (hξ : MDifferentiableAt I (I.prod 𝓘(𝕜, E)) (fun x ↦ (⟨x, ξ x⟩ : TangentBundle I Q))
      (φ t₀ v.proj)) :
    HasMFDerivAt 𝓘(𝕜, 𝕜) (I.prod 𝓘(𝕜, E)) (fun t ↦ tangentMap I I (φ t) v) t₀
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (tangentLiftFun I Q ξ (tangentMap I I (φ t₀) v))) := by
  obtain ⟨q, w⟩ := v
  have hq : extChartAt I q q ∈ range I :=
    extChartAt_target_subset_range q (mem_extChartAt_target q)
  have hφ₀ : MDifferentiableAt I I (φ t₀) q :=
    (hφ.comp q (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
      (zero_lt_two.trans_le le_minSmoothness).ne'
  have hη := (mdifferentiableAt_section I ξ).mp hξ
  have hX : ∀ᶠ y in 𝓝[range I] extChartAt I q q, HasDerivAt
      (fun t ↦ extChartAt I (φ t₀ q) (φ t ((extChartAt I q).symm y)))
      ((trivializationAt E (TangentSpace I) (φ t₀ q)
        ⟨φ t₀ ((extChartAt I q).symm y), ξ (φ t₀ ((extChartAt I q).symm y))⟩).2) t₀ := by
    filter_upwards [(hflow.and ((hφ.continuousAt.comp
      (Continuous.prodMk_right t₀).continuousAt).preimage_mem_nhds
        ((chartAt H (φ t₀ q)).open_source.mem_nhds (mem_chart_source H (φ t₀ q))))).filter_mono
          (map_extChartAt_symm_nhdsWithin_range q).le] with y hy
    exact hasDerivAt_iff_hasFDerivAt.2 (hasMFDerivAt_iff_hasFDerivAt.1
      (((hasMFDerivAt_extChartAt hy.2).comp t₀ hy.1).congr_mfderiv
        (ContinuousLinearMap.ext fun a ↦ (map_smul (mfderiv I I (chartAt H (φ t₀ q))
          (φ t₀ ((extChartAt I q).symm y))) (@id 𝕜 a) (ξ (φ t₀ ((extChartAt I q).symm y)))).trans
            (congrArg (@id 𝕜 a • ·)
              (DFunLike.congr_fun (mfderiv_chartAt_eq_tangentCoordChange hy.2) _)))))
  have hR : ∀ᶠ t in 𝓝 t₀, extChartAt (I.prod 𝓘(𝕜, E)) (tangentMap I I (φ t₀) ⟨q, w⟩)
      (tangentMap I I (φ t) ⟨q, w⟩) =
        (extChartAt I (φ t₀ q) (φ t ((extChartAt I q).symm (extChartAt I q q))),
          fderivWithin 𝕜 (fun y ↦ extChartAt I (φ t₀ q) (φ t ((extChartAt I q).symm y)))
            (range I) (extChartAt I q q) w) := by
    filter_upwards [(((Continuous.prodMk_left q).tendsto t₀).eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hφ)).mono fun t ht ↦
        (ht.comp q (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
          (zero_lt_two.trans_le le_minSmoothness).ne',
      hflow.self_of_nhds.continuousAt.preimage_mem_nhds
        ((chartAt H (φ t₀ q)).open_source.mem_nhds (mem_chart_source H (φ t₀ q)))] with t hd hs
    rw [extChartAt_totalSpace_apply hs, extChartAt_to_inv]
    refine Prod.ext rfl ?_
    exact ((DFunLike.congr_fun (mfderiv_chartAt_eq_tangentCoordChange hs) _).symm.trans
      (DFunLike.congr_fun (hasMFDerivAt_extChartAt hs).mfderiv _).symm).trans
      ((mfderiv_comp_apply q (mdifferentiableAt_extChartAt hs) hd w).symm.trans
        (DFunLike.congr_fun ((mdifferentiableAt_extChartAt hs).comp q hd).mfderiv w))
  have hfib := hasDerivAt_fderivWithin_apply_of_hasDerivAt
    (K := fun z : 𝕜 × E ↦ extChartAt I (φ t₀ q) (φ z.1 ((extChartAt I q).symm z.2)))
    (by simpa only [extChartAt_prod, PartialEquiv.prod_symm, PartialEquiv.prod_coe,
      extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id, Function.comp_def,
      Function.uncurry_apply_pair, id_eq] using
      (contMDiffAt_iff.1 hφ).2) le_rfl I.uniqueDiffOn
    (I.range_subset_closure_interior hq) hq hX (hη.comp q hφ₀).hasMFDerivAt.2 w
  refine ⟨(FiberBundle.continuousAt_totalSpace E _).2 ⟨hflow.self_of_nhds.continuousAt,
    hfib.continuousAt.congr (hR.mono fun t ht ↦
      (congrArg Prod.snd ht).symm.trans (extChartAt_totalSpace_apply_snd _ _))⟩, ?_⟩
  refine (((hX.self_of_nhdsWithin hq).prodMk hfib).congr_deriv ?_).congr_of_eventuallyEq
    hR |>.hasFDerivAt.hasFDerivWithinAt
  refine Prod.ext ?_ ((mfderiv_comp_apply q hη hφ₀ w).trans
    (congrArg Prod.snd (Bundle.mfderiv_section_eq hξ _)).symm)
  rw [extChartAt_to_inv]
  exact TangentBundle.trivializationAt_self_snd ⟨φ t₀ q, ξ (φ t₀ q)⟩

/-- Arnold's hypothesis is a strict symmetry (Arnold, §20 A): if the tangent-lifted flow `T φ_s` of
`ξ`, with `φ₀ = id`, preserves `L` near `s = 0`, then `ξ^T L = 0`, so `lieDeriv_momentum_eq_zero` is
Arnold's form of Noether's theorem. `L` is arbitrary: where it is not differentiable both sides read
`0`. -/
lemma isInfinitesimalSymmetry_of_tangentMap_flow {L : TangentBundle I Q → 𝕜}
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) {φ : 𝕜 → Q → Q}
    (hφ : ∀ x, ContMDiffAt (𝓘(𝕜, 𝕜).prod I) I (minSmoothness 𝕜 2) (Function.uncurry φ)
      (0, x))
    (hflow : ∀ x, HasMFDerivAt 𝓘(𝕜, 𝕜) I (fun t ↦ φ t x) 0
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (ξ (φ 0 x))))
    (hid : φ 0 = id) (hinv : ∀ v, ∀ᶠ s in 𝓝 0, L (tangentMap I I (φ s) v) = L v) :
    IsInfinitesimalSymmetry I Q L ξ 0 := by
  refine (isInfinitesimalSymmetry_zero_iff I Q L ξ).2 fun v ↦ ?_
  by_cases hL : MDifferentiableAt (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) L v
  · rw [← (by rw [hid, tangentMap_id]; rfl : tangentMap I I (φ 0) v = v)] at hL ⊢
    exact (congrArg (mfderiv (I.prod 𝓘(𝕜, E)) 𝓘(𝕜) L (tangentMap I I (φ 0) v))
      (one_smul 𝕜 (@id (E × E) (tangentLiftFun I Q ξ (tangentMap I I (φ 0) v)))).symm).trans
      (DFunLike.congr_fun ((HasMFDerivAt.mfderiv (hL.hasMFDerivAt.comp (0 : 𝕜)
        (hasMFDerivAt_tangentMap_flow (hφ v.proj) (Filter.Eventually.of_forall hflow)
          ((ξ.contMDiff _).mdifferentiableAt (by simp))))).symm.trans
        (HasMFDerivAt.mfderiv ((hasMFDerivAt_const (L v) (0 : 𝕜)).congr_of_eventuallyEq
          (hinv v)))) (1 : 𝕜))
  · rw [mfderiv_zero_of_not_mdifferentiableAt hL]
    rfl

end Flow

section FlowReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : ModelWithCorners ℝ F H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

/-- The flow relation (Arnold's `d h^s / ds`, §20 A): the tangent-lifted curves `t ↦ T φ_t v` of a
`C²` flow family of `ξ` are integral curves of the complete lift `ξ^T`. Over `ℝ` because
`IsMIntegralCurve` is: the one-time statement it reads, `hasMFDerivAt_tangentMap_flow`, holds over
any nontrivially normed field. -/
lemma isMIntegralCurve_tangentMap_flow {φ : ℝ → Q → Q} {ξ : Π x : Q, TangentSpace I x}
    {v : TangentBundle I Q}
    (hφ : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 2 (Function.uncurry φ) (t, v.proj))
    (hflow : ∀ t, ∀ᶠ x in 𝓝 v.proj, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ φ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ (φ t x))))
    (hξ : ∀ t, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ (⟨x, ξ x⟩ : TangentBundle I Q))
      (φ t v.proj)) :
    IsMIntegralCurve (fun t ↦ tangentMap I I (φ t) v) (tangentLiftFun I Q ξ) :=
  fun t ↦ hasMFDerivAt_tangentMap_flow ((hφ t).of_le minSmoothness_of_isRCLikeNormedField.le)
    (hflow t) (hξ t)

end FlowReal

section Model

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- `ξ^T (q, w) = (ξ q, D ξ q w)` on the model. -/
lemma tangentLiftFun_model_space
    (ξ : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯) (v : TangentBundle 𝓘(𝕜, F) F) :
    tangentLiftFun 𝓘(𝕜, F) F ξ v =
      (((ξ v.proj : F), fderiv 𝕜 (fun q ↦ (ξ q : F)) v.proj v.2) : F × F) :=
  congrArg (fun y : F × F ↦ ((ξ v.proj : F), y.2))
    (DFunLike.congr_fun (hasMFDerivAt_section_model_space ξ v.proj).mfderiv v.2)

namespace ContMDiffSection

/-- The _free-particle field_ `(q, w) ↦ (w, 0)` on `TF`, the flat spray. -/
def flatSpray : Cₛ^∞⟮𝓘(𝕜, F).prod 𝓘(𝕜, F); F × F,
    (TangentSpace (𝓘(𝕜, F).prod 𝓘(𝕜, F)) : TangentBundle 𝓘(𝕜, F) F → Type _)⟯ :=
  ⟨fun v ↦ ((v.2 : F), (0 : F)), fun p₀ ↦
    (contMDiffAt_section_iff (F := F × F)
      (E := (TangentSpace (𝓘(𝕜, F).prod 𝓘(𝕜, F)) : TangentBundle 𝓘(𝕜, F) F → Type _)) p₀).2
      ((contMDiff_tangentBundle_model_space_of_contDiff (G := F × F)
        (f := fun v : TangentBundle 𝓘(𝕜, F) F ↦ ((v.2 : F), (0 : F)))
        (contDiff_snd.prodMk contDiff_const) p₀).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦
          snd_trivializationAt_tangentBundle_model_space_apply p₀ p _))⟩

@[simp] lemma flatSpray_apply (v : TangentBundle 𝓘(𝕜, F) F) :
    (flatSpray : Cₛ^∞⟮𝓘(𝕜, F).prod 𝓘(𝕜, F); F × F,
      (TangentSpace (𝓘(𝕜, F).prod 𝓘(𝕜, F)) : TangentBundle 𝓘(𝕜, F) F → Type _)⟯) v =
      ((v.2 : F), (0 : F)) :=
  rfl

end ContMDiffSection

open ContMDiffSection (flatSpray flatSpray_apply)

variable {L : TangentBundle 𝓘(𝕜, F) F → 𝕜}

/-- `ξ^T L (q, w) = D L̃ (q, w) (ξ q, D ξ q w)` on the model, for `L` of class `C^n`, `n ≠ 0`. -/
lemma mfderiv_tangentLiftFun_model_space {n : ℕ∞ω}
    (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) n L) (hn : n ≠ 0)
    (ξ : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯) (v : TangentBundle 𝓘(𝕜, F) F) :
    mfderiv (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) L v (tangentLiftFun 𝓘(𝕜, F) F ξ v) =
      fderiv 𝕜 (fun p : F × F ↦ L ⟨p.1, p.2⟩) (v.proj, v.2)
        ((ξ v.proj : F), fderiv 𝕜 (fun q ↦ (ξ q : F)) v.proj v.2) :=
  (mfderiv_model_space_apply L hL hn v _).trans
    (congrArg (fderiv 𝕜 (fun p : F × F ↦ L ⟨p.1, p.2⟩) (v.proj, v.2))
      (tangentLiftFun_model_space ξ v))

/-- A symmetry up to a divergence on the model: `D L̃ (q, w) (ξ q, D ξ q w) = D f q w`. -/
lemma isInfinitesimalSymmetry_model_space_iff {n : ℕ∞ω}
    (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) n L) (hn : n ≠ 0)
    {ξ : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯} {f : F → 𝕜} :
    IsInfinitesimalSymmetry 𝓘(𝕜, F) F L ξ f ↔ ∀ q w : F,
      fderiv 𝕜 (fun p : F × F ↦ L ⟨p.1, p.2⟩) (q, w)
        ((ξ q : F), fderiv 𝕜 (fun q ↦ (ξ q : F)) q w) = fderiv 𝕜 f q w :=
  ⟨fun h q w ↦ (mfderiv_tangentLiftFun_model_space hL hn ξ ⟨q, w⟩).symm.trans
      ((h ⟨q, w⟩).trans (DFunLike.congr_fun (mfderiv_eq_fderiv (f := f) (x := q)) w)),
    fun h v ↦ (mfderiv_tangentLiftFun_model_space hL hn ξ v).trans ((h v.proj v.2).trans
      (DFunLike.congr_fun (mfderiv_eq_fderiv (f := f) (x := v.proj)) v.2).symm)⟩

/-- **Noether's theorem** up to a divergence, on the model: along a solution `γ` of the
Euler–Lagrange equation at `t`, `J_ξ - f ∘ γ` has derivative `0` at `t` (Arnold, §20 B, with the
divergence of Kosmann-Schwarzbach, §2.2), for `L` of class `C^n`, `2 ≤ n`, over any nontrivially
normed field. No Schwarz, so no `hp`; `2 ≤ n` is necessary
(`not_forall_hasDerivAt_momentum_sub_eulerLagrange_one`). -/
lemma hasDerivAt_momentum_sub_eulerLagrange_model_space {n : ℕ∞ω}
    (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) n L) (hn : 2 ≤ n)
    {ξ : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯} {f : F → 𝕜}
    (hsym : IsInfinitesimalSymmetry 𝓘(𝕜, F) F L ξ f) {γ : 𝕜 → F} (hγ : ContDiff 𝕜 2 γ)
    {t : 𝕜} (hf : DifferentiableAt 𝕜 f (γ t))
    (hEL : deriv (fun s ↦ fderiv 𝕜 (fun w : F ↦ L ⟨γ s, w⟩) (deriv γ s)) t =
      fderiv 𝕜 (fun q : F ↦ L ⟨q, deriv γ t⟩) (γ t)) :
    HasDerivAt (fun s ↦ fderiv 𝕜 (fun w : F ↦ L ⟨γ s, w⟩) (deriv γ s) (ξ (γ s)) - f (γ s))
      0 t := by
  refine (((DifferentiableAt.comp (g := fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2)
    (f := fun s ↦ (γ s, deriv γ s)) t
    ((contDiff_fiberDeriv_model_space (m := 1) L hL ((by norm_num : (1 : ℕ∞ω) + 1 = 2).le.trans
      hn)).differentiable one_ne_zero (γ t, deriv γ t))
    ((hγ.differentiable two_ne_zero t).prodMk
      (ContDiff.differentiable_deriv_two hγ t))).hasDerivAt.clm_apply
    (((contDiff_section_model_space ξ).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt
      t (hγ.differentiable two_ne_zero t).hasDerivAt)).sub
    (hf.hasFDerivAt.comp_hasDerivAt t (hγ.differentiable two_ne_zero t).hasDerivAt)).congr_deriv ?_
  simp only [Function.comp_def]
  rw [hEL]
  exact sub_eq_zero.2 ((fderiv_model_space_apply L
    ((contDiff_tangentBundle_model_space_of_contMDiff hL).differentiable
      (lt_of_lt_of_le (by norm_num) hn).ne' (γ t, deriv γ t))
    ((ξ (γ t) : F), fderiv 𝕜 (fun q ↦ (ξ q : F)) (γ t) (deriv γ t))).symm.trans
    ((isInfinitesimalSymmetry_model_space_iff hL (lt_of_lt_of_le (by norm_num) hn).ne').1 hsym
      (γ t) (deriv γ t)))

/-- **Noether's theorem** for a strict symmetry, on the model: `J_ξ` has derivative `0` along a
solution of the Euler–Lagrange equation (Arnold, §20 A). -/
lemma hasDerivAt_momentum_eulerLagrange_model_space {n : ℕ∞ω}
    (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) n L) (hn : 2 ≤ n)
    {ξ : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯}
    (hsym : IsInfinitesimalSymmetry 𝓘(𝕜, F) F L ξ 0) {γ : 𝕜 → F} (hγ : ContDiff 𝕜 2 γ) {t : 𝕜}
    (hEL : deriv (fun s ↦ fderiv 𝕜 (fun w : F ↦ L ⟨γ s, w⟩) (deriv γ s)) t =
      fderiv 𝕜 (fun q : F ↦ L ⟨q, deriv γ t⟩) (γ t)) :
    HasDerivAt (fun s ↦ fderiv 𝕜 (fun w : F ↦ L ⟨γ s, w⟩) (deriv γ s) (ξ (γ s))) 0 t :=
  (hasDerivAt_momentum_sub_eulerLagrange_model_space hL hn hsym hγ (differentiableAt_const 0)
    hEL).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ (sub_zero _).symm)

/-- The defect on the model: `θ_{ξ^T} θ_L (x) = D𝔽L̃ (v) (ξ q, D ξ q w) (x_base) +
∂_w L (v) (D ξ q x_base)` (`lieDeriv_tangentLift_lagrangianOneForm_apply` through the model
charts). Over `ℝ` or `ℂ` only: `hp`, which `dθ_L = -Ω_L` consumes, is `IsRCLikeNormedField 𝕜`
(`minSmoothness_infty_le_iff`, `minSmoothness_eq_infty`). -/
lemma lieDeriv_tangentLift_lagrangianOneForm_model_space_apply
    (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) ∞ L) (hp : minSmoothness 𝕜 2 ≤ ∞)
    (ξ : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯)
    (v : TangentBundle 𝓘(𝕜, F) F) (x : F × F) :
    DifferentialForm.lieDeriv (𝓘(𝕜, F).prod 𝓘(𝕜, F)) ENat.coe_top_add_one.le
        (tangentLift 𝓘(𝕜, F) F ξ) 1
        (lagrangianOneForm 𝓘(𝕜, F) F L hL) v ![x] =
      fderiv 𝕜 (fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2) (v.proj, v.2)
          ((ξ v.proj : F), fderiv 𝕜 (fun q ↦ (ξ q : F)) v.proj v.2) x.1 +
        fderiv 𝕜 (fun w : F ↦ L ⟨v.proj, w⟩) v.2 (fderiv 𝕜 (fun q ↦ (ξ q : F)) v.proj x.1) :=
  (lieDeriv_tangentLift_lagrangianOneForm_apply 𝓘(𝕜, F) F hp hL ξ v x).trans
    (congrArg₂ HAdd.hAdd ((congrArg (fun φ : F →L[𝕜] 𝕜 ↦ φ x.1)
      (snd_mfderiv_fiberDerivMap_model_space_apply L hL v _)).trans
      (congrArg (fun y : F × F ↦ fderiv 𝕜 (fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2)
        (v.proj, v.2) y x.1) (tangentLiftFun_model_space ξ v)))
      ((congrArg (fun φ : F →L[𝕜] 𝕜 ↦ φ _) (Bundle.fiberDeriv_tangentBundle L v)).trans
        (congrArg (fderiv 𝕜 (fun w : F ↦ L ⟨v.proj, w⟩) v.2) (congrArg Prod.snd
          (DFunLike.congr_fun (hasMFDerivAt_section_model_space ξ v.proj).mfderiv x.1)))))

end Model
