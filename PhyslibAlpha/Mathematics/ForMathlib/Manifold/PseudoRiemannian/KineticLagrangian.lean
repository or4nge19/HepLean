/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.ClassicalMechanics.Momentum
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.ZeroForm
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.VectorValued
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.FirstIntegrals
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.KineticEnergy
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackTorsion

/-!
# The kinetic Lagrangian of a pseudo-Riemannian metric

The kinetic Lagrangian of a pseudo-Riemannian metric is `L v = ⟪v, v⟫ / 2` on `TM`.

## i. Overview

For a `C^∞`
metric of any signature, this file computes the objects of autonomous Lagrangian mechanics on
`TM` (`legendreMap`, `lagrangianTwoForm`, `energyFun`, `IsLagrangianField`) at `L`: the Legendre
map is the flat map, the energy is `L`, `Ω_L` is symplectic, and the Lagrangian field of `L` is
the geodesic spray of the Levi-Civita connection, so that the Euler–Lagrange equations of `L` are
the geodesic equation. A Killing field `ξ` is a symmetry of `L`, so the Hamiltonian Noether
theorem makes `⟪ξ, γ'⟫` a first integral of geodesics, and energy conservation makes `⟪γ', γ'⟫`
one. The file defines nothing.

**Implementation notes**

The mechanics objects take a `C^∞` Lagrangian; the metric is the fibre Hessian of `L`, so `L` is
`C^∞` exactly when the metric is. The cross block `(T𝔽L (a, 0))_fib` of the tangent map of `𝔽L`
is computed in the chart at `v`, along the section `s_v` through `v` that is constant in the
tangent frame at `π v` (`Bundle.mfderiv_apply_inl`): the readout of `𝔽L ∘ s_v` is
`y ↦ ⟪s_v y, ∂_·⟫`, which metric compatibility differentiates
(`CovariantDerivative.IsPseudoMetricCompatible.mvfderiv_inner_symmL_trivializationAt`). The spray
reads `(v, -∇_v s_v)` (`CovariantDerivative.snd_geodesicSpray`), and `i(S) Ω_L - d E_L` tested
on `(a, b)` is `⟪v, ∇_a s_v - ∇_v ∂_a⟫`, which vanishes because a torsion-free connection is
symmetric on frame fields at the centre (`CovariantDerivative.apply_symmL_trivializationAt_comm`).
The Killing computation is the same: `T L (ξ^T v) = ⟪∇_v ξ, v⟫`
(`CovariantDerivative.snd_mfderiv_section_eq`).

## ii. Key results

* `PseudoRiemannian.contMDiff_inner_self_div_two`,
  `PseudoRiemannian.fiberDeriv_inner_self_div_two`,
  `PseudoRiemannian.legendreMap_inner_self_div_two`,
  `PseudoRiemannian.fiberHessianIn_inner_self_div_two`: `L` is as regular as the metric, its
  Legendre map `𝔽L` is `v ↦ ⟪v, ·⟫`, and its fibre Hessian is the metric.
* `PseudoRiemannian.energyFun_inner_self_div_two`: the energy `⟨𝔽L v, v⟩ - L v` is `L` itself
  (Arnold, §15).
* `PseudoRiemannian.isSymplectic_lagrangianTwoForm_inner_self_div_two`: `Ω_L = 𝔽L^* ω` is
  symplectic, the fibre Hessian being nondegenerate in every signature.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.isLagrangianField_geodesicSpray`,
  `CovariantDerivative.IsPseudoLeviCivitaConnection.isLagrangianField_inner_self_div_two_iff`: the
  geodesic spray `S` is the Lagrangian field of `L`, `i(S) Ω_L = d E_L`, and the only one. Lang
  defines the canonical spray this way (VII, Theorem 7.1) and identifies it with the spray of the
  metric derivative (VIII, Theorem 4.2).
* `CovariantDerivative.IsPseudoLeviCivitaConnection.isHamiltonianCurve_velocity_iff`: the
  Euler–Lagrange equations of `L` are the geodesic equation: a curve with differentiable velocity is
  a geodesic exactly when its velocity lift is a Hamiltonian curve of `(Ω_L, E_L)`.
* `PseudoRiemannian.momentum_inner_self_div_two_apply`,
  `PseudoRiemannian.IsKilling.isInfinitesimalSymmetry_inner_self_div_two`: the momentum of a field
  `ξ` is `⟪ξ, v⟫`, and a Killing field is a strict symmetry of `L`.
* `PseudoRiemannian.IsKilling.inner_eq_of_isHamiltonianCurve`: by **Noether's theorem**,
  `⟪ξ, c⟫` is constant along every Hamiltonian curve `c`;
  `PseudoRiemannian.inner_eq_of_isHamiltonianCurve`: so is `⟪c, c⟫`, by energy conservation.
* `PseudoRiemannian.IsKilling.inner_velocity_eq_of_forall_acceleration_eq_zero`,
  `IsPseudoLeviCivitaConnection.inner_velocity_eq_of_forall_acceleration_eq_zero`:
  the same first integrals along geodesics (O'Neill, Lemma 9.26 for the first).

## iii. Table of contents

- A. The kinetic Lagrangian of a pseudo-Riemannian metric

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Springer (1989), §14
  (Legendre transformations), §15 (Hamilton's equations), §20 (E. Noether's theorem).
* Serge Lang, *Differential and Riemannian Manifolds*, Springer (1995), VII §7 (the canonical
  spray, Theorem 7.1) and VIII §4 (Theorem 4.2).
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 3 (geodesics) and Lemma 9.26.
-/

/-!
## A. The kinetic Lagrangian of a pseudo-Riemannian metric
-/

public section

open Bundle
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

section Fibre

/-- The kinetic Lagrangian is as regular as the metric: `v ↦ ⟪v, v⟫ / 2` pairs the identity
section of `TM` with itself (`ContMDiff.pseudoInner_bundle`). -/
lemma contMDiff_inner_self_div_two [IsManifold I 1 M] {n : ℕ∞ω}
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] :
    ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) n (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2) :=
  (ContMDiff.pseudoInner_bundle (F := E) (E := TangentSpace I) (IM := I.prod 𝓘(ℝ, E)) (n := n)
    (b := fun v : TangentBundle I M ↦ v.proj) (v := fun v ↦ v.2) (w := fun v ↦ v.2)
    contMDiff_id contMDiff_id).div_const 2

variable [FiniteDimensional ℝ E]

/-- On one fibre, `w ↦ ⟪w, w⟫ / 2` has derivative `♭ w₀ = ⟪w₀, ·⟫` at `w₀`: the quadratic form of
the symmetric bilinear `♭` (`ContinuousLinearMap.hasFDerivAt_apply_self`). -/
lemma hasFDerivAt_inner_self_div_two {x : M} (w₀ : TangentSpace I x) :
    HasFDerivAt (fun w : TangentSpace I x ↦ pseudoInner ℝ w w / 2)
      (PseudoInnerProductSpace.flatEquiv ℝ (TangentSpace I x) w₀ : TangentSpace I x →L[ℝ] ℝ) w₀ :=
  @PseudoInnerProductSpace.hasFDerivAt_inner_self_div_two E _ _
    (show PseudoInnerProductSpace ℝ (TangentSpace I x) from inferInstance) w₀

variable [IsManifold I 1 M]

/-- The fibre derivative of the kinetic Lagrangian is the flat map: `𝔽L v = ⟪v, ·⟫`. -/
lemma fiberDeriv_inner_self_div_two (v : TangentBundle I M) :
    Bundle.fiberDeriv (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2) v =
      PseudoInnerProductSpace.flatEquiv ℝ (TangentSpace I v.proj) v.2 :=
  Bundle.fiberDeriv_inner_self_div_two v

/-- The fibre Hessian of the kinetic Lagrangian is the metric, at every `v`. -/
lemma fiberHessianIn_inner_self_div_two (v : TangentBundle I M) :
    Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj)
        (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2) v =
      ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I v.proj)).symm :
        TangentSpace I v.proj →L[ℝ] TangentSpace I v.proj →L[ℝ] ℝ) := by
  rw [Bundle.fiberHessianIn_tangentBundle]
  have h : (fun w : TangentSpace I v.proj ↦ fderiv ℝ (fun u : TangentSpace I v.proj ↦
      pseudoInner ℝ u u / 2) w) = fun w ↦
        ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I v.proj)).symm :
        TangentSpace I v.proj →L[ℝ] TangentSpace I v.proj →L[ℝ] ℝ) w :=
    funext fun w ↦ (hasFDerivAt_inner_self_div_two (I := I) w).fderiv
  exact h ▸ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I v.proj)).symm :
    TangentSpace I v.proj →L[ℝ] TangentSpace I v.proj →L[ℝ] ℝ).fderiv

end Fibre

section Legendre

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The Legendre map of the kinetic Lagrangian is the flat map `v ↦ ⟪v, ·⟫`, into the cotangent
bundle. -/
lemma legendreMap_inner_self_div_two (v : TangentBundle I M) :
    legendreMap I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)
      contMDiff_inner_self_div_two v =
      ⟨v.proj, PseudoInnerProductSpace.flatEquiv ℝ (TangentSpace I v.proj) v.2⟩ := by
  rw [legendreMap_apply, Bundle.fiberDerivMap, fiberDeriv_inner_self_div_two]

omit [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- The energy of the kinetic Lagrangian is the Lagrangian:
`E = ⟨p, q̇⟩ - L = ⟪v, v⟫ - ⟪v, v⟫ / 2` (Arnold, §15). -/
lemma energyFun_inner_self_div_two :
    energyFun I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2) =
      fun v ↦ pseudoInner ℝ v.2 v.2 / 2 := by
  funext v
  rw [energyFun, fiberDeriv_inner_self_div_two, PseudoInnerProductSpace.flatEquiv_apply]
  ring

/-- `Ω_L` is symplectic in every signature: it is closed (`extDerivₗ_lagrangianTwoForm`) and
its fibre Hessian is the metric, injective by nondegeneracy; positivity is never used. -/
lemma isSymplectic_lagrangianTwoForm_inner_self_div_two :
    DifferentialForm.IsSymplectic (I.prod 𝓘(ℝ, E)) (lagrangianTwoForm I M
      (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2) contMDiff_inner_self_div_two) :=
  (isSymplectic_lagrangianTwoForm_iff I M (by simp [minSmoothness_of_isRCLikeNormedField])).2
    fun v ↦ by
      rw [fiberHessianIn_inner_self_div_two]
      exact (PseudoInnerProductSpace.flatEquiv ℝ (TangentSpace I v.proj)).injective

/-- The fibre block of `T𝔽L` in the chart at `v`: along `(a, b)` and tested on `d`, the
derivative along `a` of the pairing of the frame sections `s_v`, `∂_d`, plus `⟪b, d⟫`; the
vertical block is the fibre Hessian, and the cross block is read along `s_v`
(`Bundle.mfderiv_apply_inl`). -/
lemma snd_mfderiv_fiberDerivMap_inner_self_div_two_apply (v : TangentBundle I M) (w : E × E)
    (d : E) :
    (mfderiv (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) v w).2 d =
      mvfderiv I (fun y ↦ pseudoInner ℝ ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
        ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y d)) v.proj w.1 +
      pseudoInner ℝ (show TangentSpace I v.proj from w.2) d := by
  have hL : ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2) := contMDiff_inner_self_div_two
  have hT : ∀ p : TangentBundle I M, MDifferentiableAt (I.prod 𝓘(ℝ, E))
      (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (Bundle.fiberDerivMap
        (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) p :=
    Bundle.mdifferentiableAt_fiberDerivMap (n := ∞) (hL.of_le (by simp)) (by simp)
  have hw : w = ((w.1, 0) : E × E) + ((0, w.2) : E × E) := by simp
  have hsum := congrArg (fun z : E × (E →L[ℝ] ℝ) ↦ z.2 d)
    ((congrArg (mfderiv (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) v) hw).trans
      ((mfderiv (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) v).map_add
        ((w.1, 0) : E × E) ((0, w.2) : E × E)))
  have h2 : (mfderiv (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) v
        ((0, w.2) : E × E)).2 d = pseudoInner ℝ (show TangentSpace I v.proj from w.2) d := by
    rw [Bundle.mfderiv_fiberDerivMap_inr_apply _ (hT v), fiberHessianIn_inner_self_div_two]
    exact PseudoInnerProductSpace.flatEquiv_apply (𝕜 := ℝ) (E := TangentSpace I v.proj) _ _
  have h1 : (mfderiv (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) v
        ((w.1, 0) : E × E)).2 d =
      mvfderiv I (fun y ↦ pseudoInner ℝ ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
        ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y d)) v.proj w.1 := by
    rw [Bundle.mfderiv_apply_inl (hT v) w.1, TangentBundle.trivializationAt_self_snd]
    have hS := Bundle.hasMFDerivAt_mk_symmL_trivializationAt (I := I) v
    rw [TangentBundle.trivializationAt_self_snd] at hS
    have hFS : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun y ↦ Bundle.fiberDerivMap
        (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)
          ⟨y, (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2⟩) v.proj :=
      (hT _).comp v.proj hS.mdifferentiableAt
    refine (congrArg (fun z : E × (E →L[ℝ] ℝ) ↦ z.2 d)
      (Bundle.mfderiv_totalSpace hFS w.1)).trans ?_
    let G : M → E →L[ℝ] ℝ := fun y ↦ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x) v.proj (Bundle.fiberDerivMap
        (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)
          ⟨y, (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2⟩)).2
    have hG : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] ℝ) G v.proj := by
      have := (Bundle.hasMFDerivAt_trivializationAt_snd (IB := I) (F := E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)
        (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)
          ⟨v.proj, (trivializationAt E (TangentSpace I) v.proj).symmL ℝ v.proj v.2⟩)
        ).mdifferentiableAt.comp v.proj hFS
      exact this
    have hGd : (fun y ↦ G y d) = fun y ↦ pseudoInner ℝ
        ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
        ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y d) := by
      funext y
      have h := Bundle.hom_trivializationAt_trivial_snd (𝕜 := ℝ) (F := E) (E := TangentSpace I)
        v.proj y (Bundle.fiberDeriv (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)
          ⟨y, (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2⟩)
      refine (congrArg (fun φ : E →L[ℝ] ℝ ↦ φ d) h).trans ?_
      rw [ContinuousLinearMap.comp_apply, fiberDeriv_inner_self_div_two]
      exact PseudoInnerProductSpace.flatEquiv_apply (𝕜 := ℝ) (E := TangentSpace I y) _ _
    rw [← hGd, mvfderiv_clm_apply_const hG d w.1]
    rfl
  exact hsum.trans (congrArg₂ (· + ·) h1 h2)

/-- `d E_L` of the kinetic Lagrangian in the chart at `v`: along `(a, b)`, the derivative along
`a` of half the squared frame section `s_v`, plus `⟪b, v⟫`. -/
lemma mvfderiv_energyFun_inner_self_div_two_apply (v : TangentBundle I M) (w : E × E) :
    mvfderiv (I.prod 𝓘(ℝ, E))
      (energyFun I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) v w =
      mvfderiv I (fun y ↦ pseudoInner ℝ ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
        ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2) / 2) v.proj w.1 +
      pseudoInner ℝ (show TangentSpace I v.proj from w.2) v.2 := by
  have hL : ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2) := contMDiff_inner_self_div_two
  have hE : MDifferentiableAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ)
      (energyFun I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) v :=
    (contMDiff_energyFun I M (n := ∞) (hL.of_le (by simp)) v).mdifferentiableAt (by simp)
  have hw : w = ((w.1, 0) : E × E) + ((0, w.2) : E × E) := by simp
  have hsum := (congrArg (mfderiv (I.prod 𝓘(ℝ, E)) 𝓘(ℝ)
      (energyFun I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) v) hw).trans
    ((mfderiv (I.prod 𝓘(ℝ, E)) 𝓘(ℝ)
      (energyFun I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) v).map_add
        ((w.1, 0) : E × E) ((0, w.2) : E × E))
  have h2 : mfderiv (I.prod 𝓘(ℝ, E)) 𝓘(ℝ)
      (energyFun I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) v ((0, w.2) : E × E) =
      pseudoInner ℝ (show TangentSpace I v.proj from w.2) v.2 := by
    rw [mfderiv_energyFun_inr I M _ hL v w.2, fiberHessianIn_inner_self_div_two]
    exact PseudoInnerProductSpace.flatEquiv_apply (𝕜 := ℝ) (E := TangentSpace I v.proj) _ _
  have h1 : mfderiv (I.prod 𝓘(ℝ, E)) 𝓘(ℝ)
      (energyFun I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) v ((w.1, 0) : E × E) =
      mvfderiv I (fun y ↦ pseudoInner ℝ ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
        ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2) / 2) v.proj w.1 := by
    rw [Bundle.mfderiv_apply_inl hE w.1, TangentBundle.trivializationAt_self_snd,
      energyFun_inner_self_div_two]
    rfl
  exact hsum.trans (congrArg₂ (· + ·) h1 h2)

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- Metric compatibility on frame fields at the centre: with `∂_a` the field constant `a` in
the tangent frame at `x`, `d⟪∂_b, ∂_d⟫(a) = ⟪∇_a ∂_b, d⟫ + ⟪b, ∇_a ∂_d⟫` at `x`. -/
lemma _root_.CovariantDerivative.IsPseudoMetricCompatible.mvfderiv_inner_symmL_trivializationAt
    (hcov : cov.IsPseudoMetricCompatible) (x : M) (b d a : E) :
    mvfderiv I (fun y ↦ pseudoInner ℝ ((trivializationAt E (TangentSpace I) x).symmL ℝ y b)
      ((trivializationAt E (TangentSpace I) x).symmL ℝ y d)) x a =
      pseudoInner ℝ (cov (fun y ↦ (trivializationAt E (TangentSpace I) x).symmL ℝ y b) x a)
        (show TangentSpace I x from d) +
      pseudoInner ℝ (show TangentSpace I x from b)
        (cov (fun y ↦ (trivializationAt E (TangentSpace I) x).symmL ℝ y d) x a) := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x
  have hσ (b : E) : MDiffAt (T% (fun y ↦ (trivializationAt E (TangentSpace I) x).symmL ℝ y b)) x :=
    (((trivializationAt E (TangentSpace I) x).contMDiffOn_symmL_const (n := 1) b).contMDiffAt
      ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hx)).mdifferentiableAt
        one_ne_zero
  have h := hcov.mvfderiv_inner_eq (fun _ : M ↦ a) (hσ b) (hσ d)
  simp only [TangentBundle.symmL_trivializationAt_self] at h
  exact h

/-- `d E_L` for a metric connection: in the chart at `v`,
`d E_L (a, b) = ⟪∇_a s_v, v⟫ + ⟪b, v⟫`, with `s_v` the section through `v` constant in the tangent
frame at `π v`. -/
lemma mvfderiv_energyFun_inner_self_div_two_apply_eq (hcov : cov.IsPseudoMetricCompatible)
    (v : TangentBundle I M) (w : E × E) :
    mvfderiv (I.prod 𝓘(ℝ, E))
      (energyFun I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) v w =
      pseudoInner ℝ (cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2) v.proj
        w.1) v.2 + pseudoInner ℝ (show TangentSpace I v.proj from w.2) v.2 := by
  have hx : v.proj ∈ (trivializationAt E (TangentSpace I) v.proj).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) v.proj
  have hσ : MDiffAt (T% (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2))
      v.proj :=
    (((trivializationAt E (TangentSpace I) v.proj).contMDiffOn_symmL_const (n := 1)
      v.2).contMDiffAt ((trivializationAt E (TangentSpace I) v.proj).open_baseSet.mem_nhds
        hx)).mdifferentiableAt one_ne_zero
  have hC := mvfderiv_comp_apply_eq_deriv_mul (g := fun r : ℝ ↦ r / 2)
    (differentiableAt_id.div_const 2) (hσ.pseudoInner_bundle hσ) w.1
  simp only [deriv_div_const, deriv_id''] at hC
  have hA := hcov.mvfderiv_inner_symmL_trivializationAt v.proj v.2 v.2 w.1
  have hsym : pseudoInner ℝ v.2 (cov
    (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
      v.proj w.1) = pseudoInner ℝ (cov
        (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y
        v.2) v.proj w.1) v.2 :=
    real_pseudoInner_comm _ _
  dsimp only at hA hC
  rw [mvfderiv_energyFun_inner_self_div_two_apply, hC, hA]
  dsimp only
  linarith

/-- The fibre block of `T𝔽L` for a metric connection, in the chart at `v`:
`(T𝔽L (a, b))_fib d = ⟪∇_a s_v, d⟫ + ⟪v, ∇_a ∂_d⟫ + ⟪b, d⟫`. -/
lemma snd_mfderiv_fiberDerivMap_inner_self_div_two_apply_eq (hcov : cov.IsPseudoMetricCompatible)
    (v : TangentBundle I M) (w : E × E) (d : E) :
    (mfderiv (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) v w).2 d =
      pseudoInner ℝ (cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2) v.proj
        w.1) (show TangentSpace I v.proj from d) +
      pseudoInner ℝ v.2 (cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y d)
        v.proj
        w.1) + pseudoInner ℝ (show TangentSpace I v.proj from w.2) d := by
  rw [snd_mfderiv_fiberDerivMap_inner_self_div_two_apply,
    hcov.mvfderiv_inner_symmL_trivializationAt v.proj v.2 d w.1]

/-- `i(S) Ω_L = d E_L` pointwise for the spray `S` of a torsion-free metric connection: in the
chart at `v` the two sides differ by `⟪v, ∇_a s_v - ∇_v ∂_a⟫`, which torsion-freeness kills
(`CovariantDerivative.apply_symmL_trivializationAt_comm`). -/
lemma lagrangianTwoForm_inner_self_div_two_geodesicSpray (hcov : cov.IsPseudoMetricCompatible)
    (hT : cov.torsion = 0) (v : TangentBundle I M) (w : E × E) :
    lagrangianTwoForm I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)
        contMDiff_inner_self_div_two v ![cov.geodesicSpray v, w] =
      mfderiv (I.prod 𝓘(ℝ, E)) 𝓘(ℝ)
        (energyFun I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) v w := by
  have hL : ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2) := contMDiff_inner_self_div_two
  have hT' : MDifferentiableAt (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)) v :=
    Bundle.mdifferentiableAt_fiberDerivMap (n := ∞) (hL.of_le (by simp)) (by simp) v
  refine (lagrangianTwoForm_apply I M _ _ v (cov.geodesicSpray v) w).trans ?_
  rw [Bundle.fst_mfderiv_fiberDerivMap_apply _ hT' (cov.geodesicSpray v),
    Bundle.fst_mfderiv_fiberDerivMap_apply _ hT' w,
    snd_mfderiv_fiberDerivMap_inner_self_div_two_apply_eq hcov]
  rw [snd_mfderiv_fiberDerivMap_inner_self_div_two_apply_eq hcov v (cov.geodesicSpray v) w.1]
  refine Eq.trans ?_ (mvfderiv_energyFun_inner_self_div_two_apply_eq hcov v w).symm
  rw [cov.snd_geodesicSpray]
  dsimp only
  have hfst : (cov.geodesicSpray v).1 = v.2 := rfl
  simp only [hfst]
  rw [cov.apply_symmL_trivializationAt_comm hT v.proj w.1 v.2]
  have hneg : pseudoInner ℝ (-cov
    (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
      v.proj v.2) (show TangentSpace I v.proj from w.1) = -pseudoInner ℝ (cov (fun y ↦
        (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2) v.proj v.2)
          (show TangentSpace I v.proj from w.1) :=
    pseudoInner_neg_left _ _
  dsimp only at hneg
  linarith

end Legendre

section Noether

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The momentum of a vector field is its metric pairing with the velocity:
`J_ξ v = ⟨𝔽L v, ξ⟩ = ⟪ξ, v⟫`. -/
lemma momentum_inner_self_div_two_apply (ξ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v : TangentBundle I M) :
    momentum I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 /
      2) contMDiff_inner_self_div_two ξ
      v ![] = pseudoInner ℝ (ξ v.proj) v.2 := by
  rw [momentum_apply, fiberDeriv_inner_self_div_two, PseudoInnerProductSpace.flatEquiv_apply,
    real_pseudoInner_comm]

/-- Killing fields are strict symmetries of the kinetic Lagrangian: the complete lift kills
`L`. In the chart at `v`, `T L (ξ^T v) = ⟪∇_v ξ, v⟫` for any torsion-free metric connection (the
Levi-Civita connection, which exists), and the Killing equation makes `∇ξ` skew. -/
lemma IsKilling.isInfinitesimalSymmetry_inner_self_div_two {ξ : Π x : M, TangentSpace I x}
    (hξ : IsKilling I ξ) :
    IsInfinitesimalSymmetry I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2) ξ 0 := by
  have hcov :=
    CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  rw [isInfinitesimalSymmetry_zero_iff]
  intro v
  rw [← energyFun_inner_self_div_two]
  refine (mvfderiv_energyFun_inner_self_div_two_apply_eq hcov.isPseudoMetricCompatible v
    (tangentLiftFun I M ξ v)).trans ?_
  change pseudoInner ℝ (CovariantDerivative.pseudoLeviCivitaConnection I M (fun y ↦
      (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2) v.proj (ξ v.proj)) v.2 +
    pseudoInner ℝ (E := TangentSpace I v.proj) (mfderiv I (I.prod 𝓘(ℝ, E))
      (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I M)) v.proj v.2).2 v.2 = 0
  have hsec := (CovariantDerivative.pseudoLeviCivitaConnection I M).snd_mfderiv_section_eq
    (hξ.mdifferentiable v.proj) v.2
  have hself : (trivializationAt E (TangentSpace I) v.proj ⟨v.proj, ξ v.proj⟩).2 = ξ v.proj :=
    TangentBundle.trivializationAt_self_snd (⟨v.proj, ξ v.proj⟩ : TangentBundle I M)
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_self, hself] at hsec
  have hsec' : (mfderiv I (I.prod 𝓘(ℝ, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I M)) v.proj
      v.2).2 = CovariantDerivative.pseudoLeviCivitaConnection I M ξ v.proj v.2 -
        CovariantDerivative.pseudoLeviCivitaConnection I M (fun y ↦
          (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y (ξ v.proj)) v.proj v.2 :=
    hsec
  rw [hsec', (CovariantDerivative.pseudoLeviCivitaConnection I M).apply_symmL_trivializationAt_comm
    hcov.torsion v.proj v.2 (ξ v.proj), pseudoInner_sub_left]
  have hskew := ((isKilling_iff_cov hcov.isPseudoMetricCompatible hcov.torsion).mp hξ).2
    v.proj v.2 v.2
  rw [real_pseudoInner_comm _ (v.2 : TangentSpace I v.proj)] at hskew
  linarith

/-- Energy conservation: along every differentiable Hamiltonian curve `c` of the kinetic
Lagrangian, `⟪c, c⟫` is constant (`hasDerivAt_energyFun_of_isHamiltonianCurve`, with
`E_L = L`). -/
lemma inner_eq_of_isHamiltonianCurve {c : ℝ → TangentBundle I M}
    (hc : DifferentialForm.IsHamiltonianCurve (I.prod 𝓘(ℝ, E)) ENat.coe_top_add_one.le
      (lagrangianTwoForm I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)
        contMDiff_inner_self_div_two)
      (energy I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)
        contMDiff_inner_self_div_two) c)
    (hcd : ∀ t, MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E)) c t) (a b : ℝ) :
    pseudoInner ℝ (c a).2 (c a).2 = pseudoInner ℝ (c b).2 (c b).2 := by
  have hd (t : ℝ) := hasDerivAt_energyFun_of_isHamiltonianCurve I M _ _ hc (hcd t)
  have h := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) a b
  rw [energyFun_inner_self_div_two] at h
  linarith

/-- Killing momentum is conserved, by **Noether's theorem**: along every differentiable
Hamiltonian curve `c` of the kinetic Lagrangian, `⟪ξ, c⟫` is constant for a smooth Killing field:
the Hamiltonian Noether theorem (`extDerivₗ_momentum_apply_eq_zero_of_isHamiltonianCurve`) at the
symmetry `IsKilling.isInfinitesimalSymmetry_inner_self_div_two`. -/
lemma IsKilling.inner_eq_of_isHamiltonianCurve {ξ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hξ : IsKilling I ξ) {c : ℝ → TangentBundle I M}
    (hc : DifferentialForm.IsHamiltonianCurve (I.prod 𝓘(ℝ, E)) ENat.coe_top_add_one.le
      (lagrangianTwoForm I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)
        contMDiff_inner_self_div_two)
      (energy I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)
        contMDiff_inner_self_div_two) c)
    (hcd : ∀ t, MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E)) c t) (a b : ℝ) :
    pseudoInner ℝ (ξ (c a).proj) (c a).2 = pseudoInner ℝ (ξ (c b).proj) (c b).2 := by
  have hL : ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) (minSmoothness ℝ ∞)
      (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2) :=
    (contMDiff_inner_self_div_two (n := ∞)).of_le minSmoothness_of_isRCLikeNormedField.le
  have h := DifferentialForm.apply_eq_apply_of_extDerivₗ_apply_eq_zero _
    (momentum I M _ (hL.of_le le_minSmoothness) ξ) hcd
    (extDerivₗ_momentum_apply_eq_zero_of_isHamiltonianCurve I M hL ξ
      (hξ.isInfinitesimalSymmetry_inner_self_div_two) hc) a b
  rwa [momentum_inner_self_div_two_apply, momentum_inner_self_div_two_apply] at h

end Noether

end PseudoRiemannian

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The geodesic spray is the Lagrangian field of the kinetic Lagrangian: `i(S) Ω_L = d E_L`
for the spray `S` of a Levi-Civita connection, in every signature. -/
lemma isLagrangianField_geodesicSpray
    (hcov : cov.IsPseudoLeviCivitaConnection) :
    IsLagrangianField I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)
      contMDiff_inner_self_div_two ⟨cov.geodesicSpray, hcov.contMDiff_geodesicSpray⟩ := by
  refine ContMDiffSection.ext fun v ↦ ContinuousAlternatingMap.ext fun u ↦ ?_
  have hu : u = ![u 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hu]
  exact (lagrangianTwoForm_inner_self_div_two_geodesicSpray hcov.isPseudoMetricCompatible
    hcov.torsion v (u 0)).trans (extDerivₗ_energy_apply I M _ _ v (u 0)).symm

/-- The Lagrangian field of the kinetic Lagrangian is the geodesic spray, and only it: `Ω_L`
is nondegenerate, so `i(X) Ω_L = d E_L` has one solution
(`DifferentialForm.IsHamiltonian.unique`). -/
lemma isLagrangianField_inner_self_div_two_iff
    (hcov : cov.IsPseudoLeviCivitaConnection) (X : Cₛ^∞⟮I.prod 𝓘(ℝ, E); E × E,
      (TangentSpace (I.prod 𝓘(ℝ, E)) : TangentBundle I M → Type _)⟯) :
    IsLagrangianField I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)
      contMDiff_inner_self_div_two X ↔ ∀ v, X v = cov.geodesicSpray v := by
  constructor
  · intro hX v
    exact congrArg (fun Y : Cₛ^∞⟮I.prod 𝓘(ℝ, E); E × E,
      (TangentSpace (I.prod 𝓘(ℝ, E)) : TangentBundle I M → Type _)⟯ ↦ Y v)
      (DifferentialForm.IsHamiltonian.unique _ isSymplectic_lagrangianTwoForm_inner_self_div_two.2
        hX hcov.isLagrangianField_geodesicSpray)
  · intro hX
    have : X = ⟨cov.geodesicSpray, hcov.contMDiff_geodesicSpray⟩ := ContMDiffSection.ext hX
    exact this ▸ hcov.isLagrangianField_geodesicSpray

/-- The Euler–Lagrange equations of `⟪v, v⟫ / 2` are the geodesic equation: a curve with
differentiable velocity is a geodesic of the Levi-Civita connection exactly when its velocity lift
is a Hamiltonian curve of `(Ω_L, E_L)`; a `C²` curve has differentiable velocity. -/
lemma isHamiltonianCurve_velocity_iff
    (hcov : cov.IsPseudoLeviCivitaConnection) (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯)
    (hγ : ∀ t, MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) t) :
    DifferentialForm.IsHamiltonianCurve (I.prod 𝓘(ℝ, E)) ENat.coe_top_add_one.le
        (lagrangianTwoForm I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)
          contMDiff_inner_self_div_two)
        (energy I M (fun v : TangentBundle I M ↦ pseudoInner ℝ v.2 v.2 / 2)
          contMDiff_inner_self_div_two) (velocity I γ) ↔
      ∀ t, cov.acceleration γ t = 0 := by
  constructor
  · intro hc t
    exact (cov.mfderiv_velocity_eq_geodesicSpray_iff γ (hγ t)).1
      (hcov.isLagrangianField_geodesicSpray.mfderiv_eq_of_isHamiltonianCurve _
        isSymplectic_lagrangianTwoForm_inner_self_div_two.2 hc t)
  · intro ha
    exact hcov.isLagrangianField_geodesicSpray.isHamiltonianCurve _ fun t ↦
      (cov.mfderiv_velocity_eq_geodesicSpray_iff γ (hγ t)).2 (ha t)

/-- The energy first integral of geodesics, by energy conservation: along a geodesic of a
Levi-Civita connection with differentiable velocity, `⟪γ̇, γ̇⟫` is constant. The direct proof from
metric compatibility is `PseudoRiemannian.inner_velocity_eq_of_acceleration_eq_zero`. -/
lemma inner_velocity_eq_of_forall_acceleration_eq_zero
    (hcov : cov.IsPseudoLeviCivitaConnection) (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯)
    (hγ : ∀ t, MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) t)
    (ha : ∀ t, cov.acceleration γ t = 0) (a b : ℝ) :
    pseudoInner ℝ (velocity I γ a).2 (velocity I γ a).2 =
      pseudoInner ℝ (velocity I γ b).2 (velocity I γ b).2 :=
  inner_eq_of_isHamiltonianCurve ((hcov.isHamiltonianCurve_velocity_iff γ hγ).2 ha) hγ a b

/-- The Killing first integral of geodesics, by **Noether's theorem**: along a geodesic of a
Levi-Civita connection with differentiable velocity, `⟪ξ, γ̇⟫` is constant for a smooth Killing
field (O'Neill, Lemma 9.26). The direct proof from the Killing equation is
`PseudoRiemannian.IsKilling.inner_velocity_eq_of_acceleration_eq_zero`. -/
lemma _root_.PseudoRiemannian.IsKilling.inner_velocity_eq_of_forall_acceleration_eq_zero
    {ξ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (hξ : IsKilling I ξ)
    (hcov : cov.IsPseudoLeviCivitaConnection) (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯)
    (hγ : ∀ t, MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) t)
    (ha : ∀ t, cov.acceleration γ t = 0) (a b : ℝ) :
    pseudoInner ℝ (ξ (γ a)) (velocity I γ a).2 = pseudoInner ℝ (ξ (γ b)) (velocity I γ b).2 :=
  hξ.inner_eq_of_isHamiltonianCurve ((hcov.isHamiltonianCurve_velocity_iff γ hγ).2 ha) hγ a b

end CovariantDerivative.IsPseudoLeviCivitaConnection
