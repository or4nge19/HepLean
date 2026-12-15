/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LocalConnectionFormSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tensoriality.Pointwise
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Vertical

/-!
# Horizontal lifts of a covariant derivative

A connection `∇` on a vector bundle `V` splits the tangent map of the projection `π`: the
horizontal lift at `v` sends a base vector `u` to the tangent of a section `σ` through `v`
along `u`, minus the vertical lift of `∇_u σ`.

## i. Overview

In a trivialization `e` it differs from the
tangent of the section through `v` constant in `e` by the vertical lift of the local connection
form of `∇` in `e`. The regularity statements hold for vectors along the projection, such as the
tautological vector field on the tangent bundle that defines the geodesic spray.

* `CovariantDerivative.horizontalLift`: the horizontal lift at a point of the total space.

**Implementation notes**

`CovariantDerivative.horizontalLift` is defined in the chart at `v`, as `u ↦ (u, -∇_u s)` for the
section `s` through `v` constant in the trivialization at `π v`. That section has tangent
`a ↦ (a, 0)` there (`Bundle.hasMFDerivAt_mk_symmL_trivializationAt`), so a map out of the total
space is differentiated along `(a, 0)` by restricting it to `s` (`Bundle.mfderiv_apply_inl`).

## ii. Key results

* `CovariantDerivative.mfderiv_proj_horizontalLift`: the horizontal lift is a right inverse of the
  tangent map of `π`.
* `CovariantDerivative.horizontalLift_eq`: along a section `σ`, the horizontal lift is the tangent
  of `σ` minus the vertical lift of `∇σ`.
* `CovariantDerivative.horizontalLift_add_verticalAt_difference`: the horizontal lift in any
  trivialization.
* `CovariantDerivative.snd_mfderiv_section_eq`: the fibre component of the tangent of a section.

## iii. Table of contents

- A. Horizontal lifts of a covariant derivative

## iv. References

* Shoshichi Kobayashi, Katsumi Nomizu, *Foundations of Differential Geometry*, Volume I,
  Interscience (1963), Chapter II §1 (horizontal lifts) and Chapter III §1 (connections in a
  vector bundle).
-/

/-!
## A. Horizontal lifts of a covariant derivative
-/

public noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

section Bundle

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x : M, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

local notation "TV" => TangentSpace (I.prod 𝓘(𝕜, F)) (M := TotalSpace F V)

namespace Bundle.Trivialization

variable (e : Trivialization F (π F V)) [MemTrivializationAtlas e]

/-- The flat derivative of `e`, read back in `e`, is the derivative of the fibre readout. -/
lemma continuousLinearMapAt_flatCovariantDerivative {x : M} (hx : x ∈ e.baseSet)
    (σ : Π x : M, V x) (u : TangentSpace I x) :
    e.continuousLinearMapAt 𝕜 x (e.flatCovariantDerivative I σ x u) =
      mfderiv I 𝓘(𝕜, F) (fun y => (e ⟨y, σ y⟩).2) x u :=
  (e.continuousLinearMapAt_symmL hx _).trans (congrArg (fun L : TangentSpace I x →L[𝕜] F => L u)
    (Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(𝕜, F))
      (f₁ := fun y => e.continuousLinearMapAt 𝕜 y (σ y)) (f := fun y => (e ⟨y, σ y⟩).2)
      (Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx)
        fun y hy => e.continuousLinearMapAt_apply_of_mem 𝕜 hy (σ y))))

end Bundle.Trivialization

/-- The sections through the points `v` of the total space that are constant in the
trivialization at `π v₀`, as one function of `(v, y)`, are `C^n` at `(v₀, π v₀)`. -/
lemma Bundle.contMDiffAt_uncurry_symmL_trivializationAt {n : ℕ∞ω} (v₀ : TotalSpace F V) :
    ContMDiffAt ((I.prod 𝓘(𝕜, F)).prod I) (I.prod 𝓘(𝕜, F)) n
      (Function.uncurry fun (v : TotalSpace F V) (y : M) => TotalSpace.mk' F y
        ((trivializationAt F V v₀.proj).symmL 𝕜 y (trivializationAt F V v₀.proj v).2))
      (v₀, v₀.proj) :=
  contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_snd,
    ((contMDiffAt_totalSpace_iff.mp (contMDiffAt_id (x := v₀))).2.comp (v₀, v₀.proj)
      contMDiffAt_fst).congr_of_eventuallyEq
      (Filter.eventually_of_mem (continuousAt_snd.preimage_mem_nhds
        ((trivializationAt F V v₀.proj).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt F V v₀.proj))) fun p hp =>
        (congrArg (fun z => ((trivializationAt F V v₀.proj) ⟨p.2, z⟩).2)
          ((trivializationAt F V v₀.proj).symmL_apply hp _)).trans
          (Prod.ext_iff.mp ((trivializationAt F V v₀.proj).apply_mk_symm hp
            (trivializationAt F V v₀.proj p.1).2)).2)⟩

/-- The tangent of the section through `v` constant in the trivialization at `π v₀`, applied to a
`C^n` vector along the projection, is a `C^n` field on the total space near `v₀`. -/
lemma Bundle.contMDiffAt_mfderiv_symmL_trivializationAt {n : ℕ∞ω} [IsManifold I 1 M]
    [ContMDiffVectorBundle 1 F V I] {U : Π v : TotalSpace F V, TangentSpace I v.proj}
    (v₀ : TotalSpace F V)
    (hU : ContMDiffAt (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, E)) n
      (fun v => TotalSpace.mk' E v.proj (U v)) v₀) :
    ContMDiffAt (I.prod 𝓘(𝕜, F)) ((I.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, E × F)) n
      (fun v => TotalSpace.mk' (E × F) (E := TV) v
        (mfderiv I (I.prod 𝓘(𝕜, F)) (fun y => TotalSpace.mk' F y
          ((trivializationAt F V v₀.proj).symmL 𝕜 y (trivializationAt F V v₀.proj v).2))
          v.proj (U v))) v₀ := by
  refine (ContMDiffAt.clm_apply_of_inCoordinates (F₁ := E) (E₁ := TangentSpace I)
    (F₂ := E × F) (E₂ := TV) (b₁ := π F V)
    (b₂ := fun v => TotalSpace.mk' F v.proj
      ((trivializationAt F V v₀.proj).symmL 𝕜 v.proj (trivializationAt F V v₀.proj v).2))
    (ϕ := fun v => mfderiv I (I.prod 𝓘(𝕜, F)) (fun y => TotalSpace.mk' F y
      ((trivializationAt F V v₀.proj).symmL 𝕜 y (trivializationAt F V v₀.proj v).2)) v.proj)
    (v := fun v => U v)
    (ContMDiffAt.mfderiv (fun (v : TotalSpace F V) (y : M) => TotalSpace.mk' F y
        ((trivializationAt F V v₀.proj).symmL 𝕜 y (trivializationAt F V v₀.proj v).2))
      (π F V) (contMDiffAt_uncurry_symmL_trivializationAt (n := ω) v₀) (contMDiffAt_proj V)
      le_top)
    hU
    ((contMDiffAt_uncurry_symmL_trivializationAt v₀).comp v₀
      (contMDiffAt_id.prodMk (contMDiffAt_proj V)))).congr_of_eventuallyEq ?_
  filter_upwards [(FiberBundle.continuous_proj F V).continuousAt.preimage_mem_nhds
    ((trivializationAt F V v₀.proj).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V v₀.proj))] with v hv
  exact congrArg (fun p => TotalSpace.mk' (E × F) (E := TV) p _)
    (congrArg (TotalSpace.mk' F v.proj)
      (((trivializationAt F V v₀.proj).symmL_apply hv _).trans
        ((trivializationAt F V v₀.proj).symm_apply_apply_mk hv v.2))).symm

/-- The section through `p` constant in the frame at `π p` passes through `p`. -/
lemma Bundle.mk_symmL_trivializationAt_self (p : TotalSpace F V) :
    TotalSpace.mk' F p.proj ((trivializationAt F V p.proj).symmL 𝕜 p.proj
      (trivializationAt F V p.proj p).2) = p :=
  congrArg (TotalSpace.mk p.proj)
    (((trivializationAt F V p.proj).symmL_apply (mem_baseSet_trivializationAt F V p.proj) _).trans
      ((trivializationAt F V p.proj).symm_apply_apply_mk
        (mem_baseSet_trivializationAt F V p.proj) p.2))

/-- The section through `p` constant in the frame at `π p` has tangent map `a ↦ (a, 0)` at `π p`,
in the chart at `p`. -/
lemma Bundle.hasMFDerivAt_mk_symmL_trivializationAt
    [ContMDiffVectorBundle 1 F V I] (p : TotalSpace F V) :
    HasMFDerivAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y
      ((trivializationAt F V p.proj).symmL 𝕜 y (trivializationAt F V p.proj p).2)) p.proj
      ((ContinuousLinearMap.id 𝕜 E).prod 0) := by
  have hx : p.proj ∈ (trivializationAt F V p.proj).baseSet :=
    mem_baseSet_trivializationAt F V p.proj
  have hσ : MDiffAt (T% (fun y ↦ (trivializationAt F V p.proj).symmL 𝕜 y
      (trivializationAt F V p.proj p).2)) p.proj :=
    (((trivializationAt F V p.proj).contMDiffOn_symmL_const (n := 1) _).contMDiffAt
      ((trivializationAt F V p.proj).open_baseSet.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have h0 : HasMFDerivAt I 𝓘(𝕜, F) (fun y ↦ (trivializationAt F V p.proj
      ⟨y, (trivializationAt F V p.proj).symmL 𝕜 y (trivializationAt F V p.proj p).2⟩).2)
      p.proj 0 := by
    refine (hasMFDerivAt_const (I := I) (trivializationAt F V p.proj p).2
      p.proj).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt F V p.proj).open_baseSet.mem_nhds hx] with y hy
    rw [(trivializationAt F V p.proj).symmL_apply hy,
      (trivializationAt F V p.proj).apply_mk_symm hy]
  have h := Bundle.hasMFDerivAt_section (IB := I) hσ
  rwa [h0.mfderiv] at h

/-- In the chart at `p`, the tangent map at `p` of a map `f` out of the total space sends
`(a, 0)` to the tangent map of `f ∘ s` at `π p` applied to `a`, where `s` is the section through
`p` constant in the frame at `π p`. -/
lemma Bundle.mfderiv_apply_inl [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : TotalSpace F V → N}
    {p : TotalSpace F V} (hf : MDifferentiableAt (I.prod 𝓘(𝕜, F)) I' f p) (a : E) :
    mfderiv (I.prod 𝓘(𝕜, F)) I' f p (a, 0) = mfderiv I I' (fun y ↦ f ⟨y,
      (trivializationAt F V p.proj).symmL 𝕜 y (trivializationAt F V p.proj p).2⟩) p.proj a := by
  have hS := Bundle.hasMFDerivAt_mk_symmL_trivializationAt (I := I) p
  have h := mfderiv_comp_apply_of_eq p.proj hf hS.mdifferentiableAt
    (Bundle.mk_symmL_trivializationAt_self p) a
  rw [hS.mfderiv] at h
  exact h.symm

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]

namespace CovariantDerivative

variable (cov : CovariantDerivative I F V)

/-- The *horizontal lift* at `v` of a base vector for `∇`, in the chart at `v`: `u ↦ (u, -∇_u s)`,
where `s` is the section through `v` constant in the trivialization at `π v`. -/
@[expose] def horizontalLift (v : TotalSpace F V) : TangentSpace I v.proj →L[𝕜] TV v :=
  (ContinuousLinearMap.id 𝕜 (TangentSpace I v.proj)).prod
    (-((trivializationAt F V v.proj).continuousLinearMapAt 𝕜 v.proj ∘L
      cov (fun y => (trivializationAt F V v.proj).symmL 𝕜 y (trivializationAt F V v.proj v).2)
        v.proj))

@[simp] lemma fst_horizontalLift (v : TotalSpace F V) (u : TangentSpace I v.proj) :
    (cov.horizontalLift v u).1 = u :=
  rfl

/-- The horizontal lift is a right inverse of the tangent map of `π`. -/
lemma mfderiv_proj_horizontalLift (v : TotalSpace F V) (u : TangentSpace I v.proj) :
    mfderiv (I.prod 𝓘(𝕜, F)) I (π F V) v (cov.horizontalLift v u) = u :=
  (DFunLike.congr_fun (Bundle.mfderiv_proj (IB := I) v) _).trans (cov.fst_horizontalLift v u)

/-- Along a section `σ` differentiable at `x`, the horizontal lift at `σ x` is the tangent of
`σ` minus the vertical lift of `∇σ`: `h (u) = T σ u - (∇_u σ)^v`. -/
lemma horizontalLift_eq [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] {σ : Π x : M, V x} {x : M}
    (hσ : MDiffAt (T% σ) x)
    (u : TangentSpace I x) :
    cov.horizontalLift ⟨x, σ x⟩ u =
      mfderiv I (I.prod 𝓘(𝕜, F)) (fun y => TotalSpace.mk' F y (σ y)) x u -
        verticalAt (IB := I) (⟨x, σ x⟩ : TotalSpace F V) (cov σ x u) := by
  have hx := mem_baseSet_trivializationAt F V x
  have hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) 1 (fun y => TotalSpace.mk' F y
      ((trivializationAt F V x).symmL 𝕜 y (trivializationAt F V x ⟨x, σ x⟩).2)) x :=
    (contMDiffAt_section_iff x).2 (contMDiffAt_const.congr_of_eventuallyEq (by
      filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds hx] with y hy
      rw [(trivializationAt F V x).symmL_apply hy, (trivializationAt F V x).apply_mk_symm hy]))
  rw [Bundle.mfderiv_section_eq hσ]
  refine Prod.ext (sub_zero u).symm ?_
  exact (congrArg (fun L : TangentSpace I x →L[𝕜] V x =>
      -(trivializationAt F V x).continuousLinearMapAt 𝕜 x (L u))
    ((sub_zero _).symm.trans ((congrArg (cov (fun y => (trivializationAt F V x).symmL 𝕜 y
      (trivializationAt F V x ⟨x, σ x⟩).2) x - ·)
        ((trivializationAt F V x).flatCovariantDerivative_symmL_const _ hx)).symm.trans
          (((cov.isCovariantDerivativeOnUniv.mono (subset_univ _)).tensorialAt_sub
            (Trivialization.isCovariantDerivativeOn_flatCovariantDerivative_trivializationAt x)
            (mem_singleton x)).pointwise_of_finiteDimensional_fibre hσ
            (hs.mdifferentiableAt one_ne_zero)
            (((trivializationAt F V x).symmL_apply hx _).trans
              ((trivializationAt F V x).symm_apply_apply_mk hx (σ x))).symm).symm))).trans
    ((congrArg Neg.neg (map_sub ((trivializationAt F V x).continuousLinearMapAt 𝕜 x)
      (cov σ x u) ((trivializationAt F V x).flatCovariantDerivative I σ x u))).trans
      ((neg_sub _ _).trans (congrArg (· - _)
        ((trivializationAt F V x).continuousLinearMapAt_flatCovariantDerivative hx σ u))))

section Difference

variable [ContMDiffVectorBundle 1 F V I] [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  (e : Trivialization F (π F V)) [MemTrivializationAtlas e]

/-- The horizontal lift in a trivialization `e` over `π v`: it differs from the tangent of the
section through `v` constant in `e` by the vertical lift of the local connection form of `∇`
in `e`. -/
lemma horizontalLift_add_verticalAt_difference {v : TotalSpace F V} (hv : v.proj ∈ e.baseSet)
    (u : TangentSpace I v.proj) :
    cov.horizontalLift v u + verticalAt (IB := I) v
        (localConnectionForm I e cov.isCovariantDerivativeOn v.proj v.2 u) =
      mfderiv I (I.prod 𝓘(𝕜, F)) (fun y => TotalSpace.mk' F y (e.symmL 𝕜 y (e v).2)) v.proj u := by
  obtain ⟨x, w⟩ := v
  generalize hc : (e ⟨x, w⟩).2 = c
  obtain rfl : e.symmL 𝕜 x c = w := by
    rw [← hc, e.symmL_apply hv]
    exact e.symm_apply_apply_mk hv w
  rw [localConnectionForm_symmL I e cov.isCovariantDerivativeOn hv c]
  exact (congrArg (· + _) (cov.horizontalLift_eq (((e.contMDiffOn_symmL_const (n := 1) c
    ).contMDiffAt (e.open_baseSet.mem_nhds hv)).mdifferentiableAt (by simp)) u)).trans
    (sub_add_cancel _ _)

/-- For `σ` differentiable at `x`, in the chart at `σ x` the fibre component of `T σ (u)` is the
readout of `∇_u σ - ∇_u s`, where `s` is the section through `σ x` constant in the frame at `x`. -/
lemma snd_mfderiv_section_eq {σ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x)
    (u : TangentSpace I x) :
    (mfderiv I (I.prod 𝓘(𝕜, F)) (fun y => TotalSpace.mk' F y (σ y)) x u).2 =
      (trivializationAt F V x).continuousLinearMapAt 𝕜 x (cov σ x u - cov (fun y =>
        (trivializationAt F V x).symmL 𝕜 y (trivializationAt F V x ⟨x, σ x⟩).2) x u) := by
  have hx := mem_baseSet_trivializationAt F V x
  have hs : (trivializationAt F V x).symmL 𝕜 x (trivializationAt F V x ⟨x, σ x⟩).2 = σ x :=
    ((trivializationAt F V x).symmL_apply hx _).trans
      ((trivializationAt F V x).symm_apply_apply_mk hx (σ x))
  have hΓ := localConnectionForm_symmL I (trivializationAt F V x) cov.isCovariantDerivativeOn hx
    (trivializationAt F V x ⟨x, σ x⟩).2
  rw [hs] at hΓ
  rw [Bundle.mfderiv_section_eq hσ u, eq_flatCovariantDerivative_add_localConnectionForm
    (trivializationAt F V x) cov.isCovariantDerivativeOn hx hσ, ← hΓ,
    _root_.add_apply, add_sub_cancel_right]
  exact ((trivializationAt F V x).continuousLinearMapAt_flatCovariantDerivative hx σ u).symm

end Difference

end CovariantDerivative

end Bundle
