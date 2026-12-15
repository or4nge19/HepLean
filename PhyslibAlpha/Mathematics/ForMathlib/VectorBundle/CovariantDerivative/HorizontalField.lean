/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.SpecificFunctions
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LiftSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Trivial
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tensoriality.FiniteBase

/-!
# Horizontal fields on vector bundles

A second-order expansion gives the formula along a section over a finite-dimensional base.

## i. Overview

Regularity follows either from a local Christoffel form or from regularity of the connection
on preferred chart domains. The horizontal field on a trivial bundle has zero fibre component.

## ii. Key results

* `coordChangeL_apply_symmL`
* `flatCovariantDerivative_trivializationAt_trivial`
* `horizontalLift_trivial`
* `horizontalField_trivial`

## iii. Table of contents

- A. Horizontal fields on vector bundles
- B. The trivial connection

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.SpecificFunctions`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LiftSmooth`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Trivial`
-/

/-!
## A. Horizontal fields on vector bundles
-/

@[expose] public section

noncomputable section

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

section CoordChange

variable (e' : Trivialization F (π F V)) [MemTrivializationAtlas e']

/-- The `e`-readout of an `e'`-parallel section is the coordinate change applied to its value. -/
lemma coordChangeL_apply_symmL {y : M} (hy : y ∈ e'.baseSet ∩ e.baseSet) (c : F) :
    (e ⟨y, e'.symmL 𝕜 y c⟩).2 = (e'.coordChangeL 𝕜 e y : F →L[𝕜] F) c :=
  (congrArg (fun z => (e ⟨y, z⟩).2) (e'.symmL_apply hy.1 c)).trans
    (e'.coordChangeL_apply e hy c).symm

/-- The coordinate changes `e → e'` and `e' → e` are inverse on the overlap. -/
lemma coordChangeL_apply_coordChangeL {y : M} (hy : y ∈ e.baseSet ∩ e'.baseSet) (c : F) :
    e'.coordChangeL 𝕜 e y (e.coordChangeL 𝕜 e' y c) = c :=
  (congrArg (fun L : F ≃L[𝕜] F => L (e.coordChangeL 𝕜 e' y c))
    (e.symm_coordChangeL e' hy.symm).symm).trans ((e.coordChangeL 𝕜 e' y).symm_apply_apply c)

/-- **Two trivializations, two parallel sections**: at a point of both base sets, the flat
derivative of `e` on the `e'`-parallel section through `w`, read in `e'`, is minus the derivative
of the `e'`-readout of the `e`-parallel section through `w`. The coordinate changes need only be
continuous: the two derivatives exist together (`mfderiv_clm_apply_const_of_eventually_eq`). -/
lemma continuousLinearMapAt_flatCovariantDerivative_symmL {x : M}
    (hx : x ∈ e.baseSet ∩ e'.baseSet) (w : V x) (u : TangentSpace I x) :
    e'.continuousLinearMapAt 𝕜 x
        (e.flatCovariantDerivative I (fun y => e'.symmL 𝕜 y (e' ⟨x, w⟩).2) x u) =
      -mfderiv I 𝓘(𝕜, F) (fun y => (e' ⟨y, e.symmL 𝕜 y (e ⟨x, w⟩).2⟩).2) x u := by
  have hU : e.baseSet ∩ e'.baseSet ∈ 𝓝 x := (e.open_baseSet.inter e'.open_baseSet).mem_nhds hx
  have hU' : e'.baseSet ∩ e.baseSet ∈ 𝓝 x :=
    (e'.open_baseSet.inter e.open_baseSet).mem_nhds hx.symm
  have hb : (e ⟨x, w⟩).2 = e'.coordChangeL 𝕜 e x (e' ⟨x, w⟩).2 :=
    ((e'.coordChangeL_apply (R := 𝕜) e hx.symm _).trans
      (congrArg (fun z => (e ⟨x, z⟩).2) (e'.symm_apply_apply_mk hx.2 w))).symm
  rw [hb, Filter.EventuallyEq.mfderiv_eq (Filter.eventually_of_mem hU fun y hy =>
      coordChangeL_apply_symmL e' e hy _),
    mfderiv_clm_apply_const_of_eventually_eq (K := fun y => (e.coordChangeL 𝕜 e' y : F →L[𝕜] F))
      (L := fun y => (e'.coordChangeL 𝕜 e y : F →L[𝕜] F))
      ((continuousOn_coordChange 𝕜 e e').continuousAt hU)
      ((continuousOn_coordChange 𝕜 e' e).continuousAt hU')
      (Filter.eventually_of_mem hU' fun y hy =>
        (e'.coordChangeL_apply_coordChangeL e hy _).trans
          (e'.coordChangeL_apply_coordChangeL e hx.symm _).symm)
      (Filter.eventually_of_mem hU fun y hy => e.coordChangeL_apply_coordChangeL e' hy)]
  refine ((e.coordChangeL_apply (R := 𝕜) e' hx _).trans (congrArg (fun z => (e' ⟨x, z⟩).2)
    ((congrArg (e.symm x) (e.continuousLinearMapAt_apply_of_mem 𝕜 hx.1 _)).trans
      (e.symm_apply_apply_mk hx.1 _))) |>.trans
    (e'.continuousLinearMapAt_apply_of_mem 𝕜 hx.2 _).symm).symm.trans ((congrArg
      (e.coordChangeL 𝕜 e' x) ((e.continuousLinearMapAt_flatCovariantDerivative hx.1 _ u).trans
        (congrArg (fun L : TangentSpace I x →L[𝕜] F => L u)
          (Filter.EventuallyEq.mfderiv_eq (Filter.eventually_of_mem hU' fun y hy =>
            coordChangeL_apply_symmL e e' hy _))))).trans (neg_neg _).symm)

end CoordChange

end Bundle.Trivialization

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]

namespace CovariantDerivative

variable (cov : CovariantDerivative I F V)

/-- **The horizontal lift, chart-free** (linear connection): along a section `σ`
differentiable at `x`, `h (u) = T σ u - (∇_u σ)^v` at `σ x`, when the fibre is finite-dimensional
or the base is and `σ` is of class `minSmoothness 𝕜 2` at `x`. -/
lemma horizontalLift_eq_of_or [CompleteSpace 𝕜] {σ : Π x : M, V x} {x : M}
    (hσ : MDiffAt (T% σ) x)
    (hEF : FiniteDimensional 𝕜 F ∨ FiniteDimensional 𝕜 E ∧
      ContMDiffAt I (I.prod 𝓘(𝕜, F)) (minSmoothness 𝕜 2) (T% σ) x)
    (u : TangentSpace I x) :
    cov.horizontalLift ⟨x, σ x⟩ u =
      mfderiv I (I.prod 𝓘(𝕜, F)) (fun y => TotalSpace.mk' F y (σ y)) x u -
        verticalAt (IB := I) (⟨x, σ x⟩ : TotalSpace F V) (cov σ x u) := by
  have hx := mem_baseSet_trivializationAt F V x
  have hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) (minSmoothness 𝕜 2) (fun y => TotalSpace.mk' F y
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
            (mem_singleton x)).pointwise_of_or hσ (hs.mdifferentiableAt
              (lt_of_lt_of_le (by norm_num : (0 : ℕ∞ω) < 2) le_minSmoothness).ne')
            (hEF.imp_right fun h => ⟨h.1, h.2.sub_section hs⟩)
            (((trivializationAt F V x).symmL_apply hx _).trans
              ((trivializationAt F V x).symm_apply_apply_mk hx (σ x))).symm).symm))).trans
    ((congrArg Neg.neg (map_sub ((trivializationAt F V x).continuousLinearMapAt 𝕜 x)
      (cov σ x u) ((trivializationAt F V x).flatCovariantDerivative I σ x u))).trans
      ((neg_sub _ _).trans (congrArg (· - _)
        ((trivializationAt F V x).continuousLinearMapAt_flatCovariantDerivative hx σ u))))

/-- **The horizontal lift in a trivialization, from a Christoffel form** at the point: if `∇`
reads `flat_e + Γ` on the parallel section of the preferred trivialization through `v`, the lift
differs from the tangent of the `e`-parallel section through `v` by the vertical lift of
`Γ v`. -/
lemma horizontalLift_add_verticalAt_of_eq_add [ContMDiffVectorBundle 1 F V I]
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e] {v : TotalSpace F V}
    (hv : v.proj ∈ e.baseSet) (Γ : V v.proj →L[𝕜] TangentSpace I v.proj →L[𝕜] V v.proj)
    (hΓ : cov (fun y => (trivializationAt F V v.proj).symmL 𝕜 y
        (trivializationAt F V v.proj v).2) v.proj =
      e.flatCovariantDerivative I (fun y => (trivializationAt F V v.proj).symmL 𝕜 y
        (trivializationAt F V v.proj v).2) v.proj + Γ v.2)
    (u : TangentSpace I v.proj) :
    cov.horizontalLift v u + verticalAt (IB := I) v (Γ v.2 u) =
      mfderiv I (I.prod 𝓘(𝕜, F)) (fun y => TotalSpace.mk' F y (e.symmL 𝕜 y (e v).2)) v.proj u := by
  rw [Bundle.mfderiv_section_eq (((e.contMDiffOn_symmL_const (n := 1) (e v).2).contMDiffAt
    (e.open_baseSet.mem_nhds hv)).mdifferentiableAt one_ne_zero)]
  exact Prod.ext (add_zero u) ((congrArg (fun L : TangentSpace I v.proj →L[𝕜] V v.proj =>
      -(trivializationAt F V v.proj).continuousLinearMapAt 𝕜 v.proj (L u) +
        (trivializationAt F V v.proj).continuousLinearMapAt 𝕜 v.proj (Γ v.2 u)) hΓ).trans
    ((congrArg (· + _) ((congrArg Neg.neg (map_add _ _ _)).trans (neg_add _ _))).trans
      ((neg_add_cancel_right _ _).trans ((congrArg Neg.neg
        (e.continuousLinearMapAt_flatCovariantDerivative_symmL (trivializationAt F V v.proj)
          ⟨hv, mem_baseSet_trivializationAt F V v.proj⟩ v.2 u)).trans (neg_neg _)))))

section Christoffel

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] {n : ℕ∞ω}

/-- **The horizontal lift of a `C^n` base field is `C^n`, over any fibre and any `n`**, when `∇`
has a norm-`C^n` Christoffel form near every point `x₀`: a section `Γ` of `Hom(V, Hom(TM, V))`,
`C^n` at `x₀`, with `∇ = flat_e + Γ` on the parallel sections of the preferred trivializations near
`x₀`, `e` the preferred trivialization at `x₀`. -/
lemma contMDiff_horizontalLift_of_christoffel
    (hΓ : ∀ x₀ : M, ∃ Γ : Π x : M, V x →L[𝕜] TangentSpace I x →L[𝕜] V x,
      ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] E →L[𝕜] F)) n
        (fun x => TotalSpace.mk' (F →L[𝕜] E →L[𝕜] F)
          (E := fun x => V x →L[𝕜] TangentSpace I x →L[𝕜] V x) x (Γ x)) x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ w : V x,
        cov (fun y => (trivializationAt F V x).symmL 𝕜 y (trivializationAt F V x ⟨x, w⟩).2) x =
          (trivializationAt F V x₀).flatCovariantDerivative I
            (fun y => (trivializationAt F V x).symmL 𝕜 y (trivializationAt F V x ⟨x, w⟩).2) x +
            Γ x w)
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff (I.prod 𝓘(𝕜, F)) ((I.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, E × F)) n
      (fun v => TotalSpace.mk' (E × F) (E := TV) v (cov.horizontalLift v (X v.proj))) := by
  intro v₀
  obtain ⟨Γ, hΓs, hΓe⟩ := hΓ v₀.proj
  have hX := (X.contMDiff v₀.proj).comp v₀ (contMDiffAt_proj V)
  refine ((Bundle.contMDiffAt_mfderiv_symmL_trivializationAt (U := fun v ↦ X v.proj) v₀ hX
    ).sub_section (contMDiffAt_verticalAt_apply (U := fun v ↦ X v.proj) v₀ hΓs hX)
    ).congr_of_eventuallyEq ?_
  filter_upwards [(FiberBundle.continuous_proj F V).continuousAt.preimage_mem_nhds
    ((trivializationAt F V v₀.proj).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V v₀.proj)),
    Filter.Tendsto.eventually (FiberBundle.continuous_proj F V).continuousAt hΓe] with v hv hvΓ
  exact congrArg (TotalSpace.mk' (E × F) (E := TV) v) (eq_sub_of_add_eq
    (cov.horizontalLift_add_verticalAt_of_eq_add _ hv (Γ v.proj) (hvΓ v.2) (X v.proj)))

end Christoffel

section Regularity

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 F V I] {n : ℕ∞ω} [ContMDiffVectorBundle (n + 1) F V I]

/-- A field along the projection lifts to a field of the same regularity when the connection
has that regularity on the base sets of the preferred trivializations. -/
lemma contMDiff_horizontalLift_of_contMDiffOn
    (hcov : ∀ x : M,
      ContMDiffCovariantDerivativeOn F n cov.toFun (trivializationAt F V x).baseSet)
    {U : Π v : TotalSpace F V, TangentSpace I v.proj}
    (hU : ContMDiff (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, E)) n
      (fun v ↦ TotalSpace.mk' E v.proj (U v))) :
    ContMDiff (I.prod 𝓘(𝕜, F)) ((I.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, E × F)) n
      (fun v ↦ TotalSpace.mk' (E × F) (E := TV) v (cov.horizontalLift v (U v))) := by
  intro v
  have := hcov v.proj
  exact cov.contMDiffAt_horizontalLift v (hU v)

end Regularity

section Smooth

variable [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I] [CompleteSpace 𝕜]
  [FiniteDimensional 𝕜 F]

/-- **The horizontal field `X^h`** of a `C^∞` base field along a connection `C^∞` on the base set
of every preferred trivialization. -/
def horizontalField
    (hcov : ∀ x : M,
      ContMDiffCovariantDerivativeOn F ∞ cov.toFun (trivializationAt F V x).baseSet)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I.prod 𝓘(𝕜, F); E × F, TV⟯ :=
  ⟨fun v => cov.horizontalLift v (X v.proj), by
    have : ContMDiffVectorBundle (∞ + 1) F V I :=
      ContMDiffVectorBundle.of_le (n := ∞) ENat.coe_top_add_one.le
    exact cov.contMDiff_horizontalLift_of_contMDiffOn hcov (U := fun v ↦ X v.proj)
      (X.contMDiff.comp (contMDiff_proj V))⟩

/-- The horizontal field evaluates by lifting the base field at the projection. -/
@[simp] lemma horizontalField_apply
    (hcov : ∀ x : M,
      ContMDiffCovariantDerivativeOn F ∞ cov.toFun (trivializationAt F V x).baseSet)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TotalSpace F V) :
    cov.horizontalField hcov X v = cov.horizontalLift v (X v.proj) :=
  rfl

end Smooth

end CovariantDerivative

end Bundle

/-!
## B. The trivial connection
-/

namespace CovariantDerivative

local notation "TMF" => Bundle.Trivial M F

/-- The preferred flat derivative of a trivial bundle agrees with the trivial connection. -/
lemma flatCovariantDerivative_trivializationAt_trivial (σ : Π x, TMF x) (x : M) :
    (trivializationAt F TMF x).flatCovariantDerivative I σ x = trivial I M F σ x := by
  have he : trivializationAt F TMF x = Bundle.Trivial.trivialization M F := rfl
  simp only [Trivialization.flatCovariantDerivative, he, Bundle.Trivial.symmL_trivialization,
    Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_comp, trivial_apply]

/-- **The trivial connection lifts `u` to `(u, 0)`.** -/
lemma horizontalLift_trivial (v : TotalSpace F TMF) (u : TangentSpace I v.proj) :
    (trivial I M F).horizontalLift v u = (u, (0 : F)) :=
  Prod.ext rfl ((congrArg (fun L : TangentSpace I v.proj →L[𝕜] TMF v.proj =>
      -(trivializationAt F TMF v.proj).continuousLinearMapAt 𝕜 v.proj (L u))
    ((flatCovariantDerivative_trivializationAt_trivial (I := I) _ v.proj).symm.trans
      ((trivializationAt F TMF v.proj).flatCovariantDerivative_symmL_const _
        (mem_baseSet_trivializationAt F TMF v.proj)))).trans
    ((congrArg Neg.neg (map_zero ((trivializationAt F TMF v.proj
      ).continuousLinearMapAt 𝕜 v.proj))).trans neg_zero))

/-- **The trivial connection lifts a base field `X` to `(X, 0)`.** -/
lemma horizontalField_trivial [IsManifold I ∞ M] [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TotalSpace F TMF) :
    (trivial I M F).horizontalField contMDiffCovariantDerivativeOn_trivial X v =
      (X v.proj, (0 : F)) :=
  horizontalLift_trivial v (X v.proj)

end CovariantDerivative
