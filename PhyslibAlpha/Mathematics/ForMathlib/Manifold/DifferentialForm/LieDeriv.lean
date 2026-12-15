/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.DifferentialForm.Cartan
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.DifferentialForm.LieBracket
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.BracketRegularity
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.Pullback
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.ExtDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.InteriorProduct
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.ContMDiffSection.OfLE

/-!
# Lie derivative of differential forms

The Lie derivative $\theta_\xi$ of differential forms along a vector field `ξ` is defined by
Cartan's formula `θ_ξ = d ∘ i(ξ) + i(ξ) ∘ d` (Bourbaki, *Variétés* 8.4.7 (3)); in degree `0` the
first summand has no source and `θ_ξ = i(ξ) ∘ d`.

## i. Overview

This file proves its chart formula and the
identities of the Cartan calculus: $\theta_\xi$ commutes with `d`, `[θ_ξ, i(η)] = i([ξ, η])` and
`θ_{[ξ, η]} = [θ_ξ, θ_η]`.

* `DifferentialForm.lieDeriv`: $\theta_\xi$, from `C^n` forms to `C^m` forms, `m + 1 ≤ n`, on a
  manifold of class `minSmoothness 𝕜 2`.

**Implementation notes**

Cartan's formula is the definition, by pattern matching on the degree, and the chart formula is a
theorem; the flow characterization of $\theta_\xi$ is not proved here.
`θ_{[ξ, η]} = [θ_ξ, θ_η]` follows from `[θ_ξ, i(η)] = i([ξ, η])` and `[θ_ξ, d] = 0` with no chart
and no induction on the degree. At section level the bracket is `ContMDiffSection.mlieBracket`,
which is `C^m` under the hypotheses of $\theta_\xi$ and needs no complete model space.

## ii. Key results

* `DifferentialForm.lieDeriv_add_left`, `DifferentialForm.lieDeriv_smul_left`: linearity in the
  field.
* `DifferentialForm.lieDeriv_apply_eq_zero_of_forall_mem`: $\theta_\xi$ is local on open sets.
* `DifferentialForm.inCoordinates_lieDeriv`: the chart formula (Bourbaki 8.4.2 (1)); only first
  derivatives of the form and of the field enter.
* `DifferentialForm.lieDeriv_extDerivₗ`: `θ_ξ ∘ d = d ∘ θ_ξ` (Bourbaki 8.4.7 (4)).
* `DifferentialForm.lieDeriv_interiorProduct`: `θ_ξ ∘ i(η) - i(η) ∘ θ_ξ = i([ξ, η])`
  (Bourbaki 8.5.7 (10)), for Mathlib's `VectorField.mlieBracket`.
* `DifferentialForm.lieDeriv_mlieBracket`: `θ_{[ξ, η]} = θ_ξ ∘ θ_η - θ_η ∘ θ_ξ` in every degree
  (Bourbaki 8.5.3 (5)).

## iii. Table of contents

- A. Lie derivative of differential forms

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 8.4.2, 8.4.7,
  8.4.8, 8.5.3 and 8.5.7.
-/

/-!
## A. Lie derivative of differential forms
-/

@[expose] public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open ContinuousAlternatingMap

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {k : ℕ} {n : ℕ∞ω}

local notation "AF" => E [⋀^Fin k]→L[𝕜] F
local notation "AE" =>
  fun (y : M) ↦ TangentSpace I y [⋀^Fin k]→L[𝕜] (Trivial M F y)

/-- The *Lie derivative* of differential forms, defined by Cartan's formula
`θ_ξ = d ∘ i(ξ) + i(ξ) ∘ d` (Bourbaki, *Variétés* 8.4.7 (3)). In degree `0` the first summand has
no source and only `i(ξ) ∘ d` remains. -/
def DifferentialForm.lieDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω}
    [IsManifold I (minSmoothness 𝕜 2) M] {m : ℕ∞ω} (hmn : m + 1 ≤ n)
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ k : ℕ, DifferentialForm (M := M) I F k n →ₗ[𝕜] DifferentialForm (M := M) I F k m
  | 0 => DifferentialForm.interiorProduct I (ContMDiffSection.ofLe (le_self_add.trans hmn) X)
      ∘ₗ DifferentialForm.extDerivₗ I hmn
  | _ + 1 => DifferentialForm.extDerivₗ I hmn ∘ₗ DifferentialForm.interiorProduct I X +
      DifferentialForm.interiorProduct I (ContMDiffSection.ofLe (le_self_add.trans hmn) X)
        ∘ₗ DifferentialForm.extDerivₗ I hmn

@[simp] lemma DifferentialForm.lieDeriv_zero [IsManifold I (minSmoothness 𝕜 2) M]
    {m : ℕ∞ω} (hmn : m + 1 ≤ n)
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) :
    DifferentialForm.lieDeriv I (F := F) hmn X 0 =
      DifferentialForm.interiorProduct I (ContMDiffSection.ofLe (le_self_add.trans hmn) X)
        ∘ₗ DifferentialForm.extDerivₗ I hmn :=
  rfl

@[simp] lemma DifferentialForm.lieDeriv_succ [IsManifold I (minSmoothness 𝕜 2) M]
    {m : ℕ∞ω} (hmn : m + 1 ≤ n)
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    DifferentialForm.lieDeriv I (F := F) hmn X (k + 1) =
      DifferentialForm.extDerivₗ I hmn ∘ₗ DifferentialForm.interiorProduct I X +
        DifferentialForm.interiorProduct I (ContMDiffSection.ofLe (le_self_add.trans hmn) X)
          ∘ₗ DifferentialForm.extDerivₗ I hmn :=
  rfl

/-- The Lie derivative $\theta_X$ is additive in the field `X`. -/
lemma DifferentialForm.lieDeriv_add_left [IsManifold I (minSmoothness 𝕜 2) M] {m : ℕ∞ω}
    (hmn : m + 1 ≤ n) (X Y : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    DifferentialForm.lieDeriv I (F := F) hmn (X + Y) k =
      DifferentialForm.lieDeriv I hmn X k + DifferentialForm.lieDeriv I hmn Y k := by
  cases k <;> simp only [DifferentialForm.lieDeriv_zero, DifferentialForm.lieDeriv_succ,
    ← ContMDiffSection.ofLeₗ_apply (𝕜 := 𝕜), map_add, LinearMap.add_comp, LinearMap.comp_add]
  abel

/-- The Lie derivative $\theta_X$ is homogeneous in the field `X`. -/
lemma DifferentialForm.lieDeriv_smul_left [IsManifold I (minSmoothness 𝕜 2) M] {m : ℕ∞ω}
    (hmn : m + 1 ≤ n) (c : 𝕜) (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    DifferentialForm.lieDeriv I (F := F) hmn (c • X) k =
      c • DifferentialForm.lieDeriv I hmn X k := by
  cases k <;> simp only [DifferentialForm.lieDeriv_zero, DifferentialForm.lieDeriv_succ,
    ← ContMDiffSection.ofLeₗ_apply (𝕜 := 𝕜), map_smul, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_add]

variable {I} in
/-- In top degree `θ_X = d ∘ i(X)`: at rank `≤ d + 1` the `(d + 2)`-form `d α` vanishes
(`DifferentialForm.eq_zero_of_rank_lt`), at every regularity. -/
lemma DifferentialForm.lieDeriv_eq_extDerivₗ_interiorProduct_of_rank_le
    [IsManifold I (minSmoothness 𝕜 2) M] {d : ℕ} {m : ℕ∞ω} (hmn : m + 1 ≤ n)
    (hE : Module.rank 𝕜 E ≤ ((d + 1 : ℕ) : Cardinal))
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) (α : DifferentialForm (M := M) I F (d + 1) n) :
    DifferentialForm.lieDeriv I hmn X (d + 1) α =
      DifferentialForm.extDerivₗ I hmn (DifferentialForm.interiorProduct I X α) := by
  rw [DifferentialForm.lieDeriv_succ, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, (ContMDiffSection.ext fun x => congrFun
      (DifferentialForm.eq_zero_of_rank_lt _ (hE.trans_lt (Nat.cast_lt.mpr d.succ.lt_succ_self)))
        x : DifferentialForm.extDerivₗ I hmn α = 0), _root_.map_zero, add_zero]

/-- The Lie derivative is local on open sets: a form vanishing on an open `U` has $\theta_X$
vanishing on `U`. -/
lemma DifferentialForm.lieDeriv_apply_eq_zero_of_forall_mem
    [IsManifold I (minSmoothness 𝕜 2) M] {m : ℕ∞ω} (hmn : m + 1 ≤ n)
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) {U : Set M} (hU : IsOpen U)
    {σ : DifferentialForm (M := M) I F k n} (hσ : ∀ y ∈ U, σ y = 0) {y : M} (hy : y ∈ U) :
    DifferentialForm.lieDeriv I hmn X k σ y = 0 := by
  cases k with
  | zero =>
    exact DifferentialForm.interiorProduct_apply_eq_zero I _
      (DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem I hU hσ hy)
  | succ j =>
    rw [DifferentialForm.lieDeriv_succ, LinearMap.add_apply, ContMDiffSection.coe_add,
      Pi.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, DifferentialForm.extDerivₗ_apply,
      DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem I hU
        (fun z hz => DifferentialForm.interiorProduct_apply_eq_zero I X (hσ z hz)) hy,
      DifferentialForm.interiorProduct_apply_eq_zero I _
        (DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem I hU hσ hy), add_zero]

/-- A chain of Lie derivatives is local on open sets, at a regularity `n` with `n + 1 ≤ n`
(`∞` or `ω`), where $\theta_X$ maps `C^n` forms to `C^n` forms. -/
lemma DifferentialForm.foldr_lieDeriv_apply_eq_zero_of_forall_mem
    [IsManifold I (minSmoothness 𝕜 2) M] (hn : n + 1 ≤ n)
    (Xs : List Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) {U : Set M} (hU : IsOpen U)
    {σ : DifferentialForm (M := M) I F k n} (hσ : ∀ y ∈ U, σ y = 0) :
    ∀ y ∈ U, Xs.foldr (fun X τ => DifferentialForm.lieDeriv I hn X k τ) σ y = 0 := by
  induction Xs with
  | nil => exact hσ
  | cons X Xs ih =>
    exact fun y hy => DifferentialForm.lieDeriv_apply_eq_zero_of_forall_mem I hn X hU ih hy

/-- The chart representative of a contracted form is the contracted chart representative, near
the chart centre: the inserted vector is read through the same tangent trivialization. -/
lemma DifferentialForm.chartRepr_curryLeft_eventuallyEq (X : Π y : M, TangentSpace I y)
    (σ : Π y : M, TangentSpace I y [⋀^Fin (k + 1)]→L[𝕜] Trivial M F y) (x : M) :
    DifferentialForm.chartRepr I (fun y ↦ curryLeft (E := E) (F := F) (σ y) (X y)) x
      =ᶠ[𝓝[range I] (extChartAt I x x)] fun z ↦
        (DifferentialForm.chartRepr I σ x z).curryLeft
          (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm X (range I) z) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
  have hy : (extChartAt I x).symm z ∈ (chartAt H x).source := by
    simpa [extChartAt_source (I := I)] using (extChartAt I x).map_target hz
  have hyT : (extChartAt I x).symm z ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hy
  have hV := mpullbackWithin_extChartAt_symm_apply I X hy
  rw [(extChartAt I x).right_inv hz] at hV
  simp only [DifferentialForm.chartRepr, writtenInExtChartAt, Function.comp_apply,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  rw [hV]
  exact inCoordinates_tangent_trivial_curryLeft I hyT (σ _) (X _)

/-- If near the chart centre the chart representative of `σ` kills the constant direction `e`,
then `i(e) dσ` at `x` is the derivative of the representative along `e`: the other slots of `d`
differentiate `i(e) σ`, which vanishes. Only differentiability at the centre is asked. -/
lemma DifferentialForm.curryLeft_extDeriv_eq_fderivWithin
    (σ : Π x : M, TangentSpace I x [⋀^Fin (k + 1)]→L[𝕜] Trivial M F x) (x : M) (e : E)
    (hσ : DifferentiableWithinAt 𝕜 (DifferentialForm.chartRepr I σ x) (range I)
      (extChartAt I x x))
    (he : ∀ᶠ z in 𝓝[range I] extChartAt I x x,
      (DifferentialForm.chartRepr I σ x z).curryLeft e = 0) :
    curryLeft (E := E) (F := F) (DifferentialForm.extDeriv I σ x) e =
      fderivWithin 𝕜 (DifferentialForm.chartRepr I σ x) (range I) (extChartAt I x x) e := by
  have hz₀ : extChartAt I x x ∈ range I :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  rw [DifferentialForm.extDeriv_eq_alternatizeUncurryFin, curryLeft_alternatizeUncurryFin]
  exact sub_eq_self.mpr ((congrArg alternatizeUncurryFin ((I.uniqueDiffOn _ hz₀).eq
    (((ContinuousLinearMap.apply 𝕜 (E [⋀^Fin k]→L[𝕜] F) e).comp
      (curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) (n := k)).toContinuousLinearMap).hasFDerivAt
        |>.comp_hasFDerivWithinAt _ hσ.hasFDerivWithinAt)
    ((hasFDerivWithinAt_const (0 : E [⋀^Fin k]→L[𝕜] F) _ _).congr_of_eventuallyEq he
      (he.self_of_nhdsWithin hz₀)))).trans (map_zero (alternatizeUncurryFinCLM 𝕜 E F)))

/-- `d (i(X) σ)` vanishes at a point where the form and the field both vanish, the form
differentiable there and the chart representative of the field differentiable within the model
range (`extDerivWithin_curryLeft_eq_zero` in the chart at that point). -/
lemma DifferentialForm.extDeriv_curryLeft_apply_eq_zero
    {σ : Π y : M, TangentSpace I y [⋀^Fin (k + 1)]→L[𝕜] Trivial M F y}
    {X : Π y : M, TangentSpace I y} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, E [⋀^Fin (k + 1)]→L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[𝕜] F) y (σ y)) x)
    (hX : DifferentiableWithinAt 𝕜
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm X (range I)) (range I)
      (extChartAt I x x))
    (hσx : σ x = 0) (hXx : X x = 0) :
    DifferentialForm.extDeriv I (fun y ↦ curryLeft (E := E) (F := F) (σ y) (X y)) x = 0 := by
  have hz : extChartAt I x x ∈ range I :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hev := DifferentialForm.chartRepr_curryLeft_eventuallyEq I X σ x
  refine (DifferentialForm.extDeriv_eq_alternatizeUncurryFin I _ x).trans ?_
  rw [hev.fderivWithin_eq (hev.self_of_nhdsWithin hz)]
  exact extDerivWithin_curryLeft_eq_zero (I.uniqueDiffOn _ hz)
    (DifferentialForm.differentiableWithinAt_chartRepr I hσ) hX
    ((DifferentialForm.chartRepr_extChartAt I σ (mem_extChartAt_source x)).trans
      ((DifferentialForm.coord_self I σ x).trans hσx))
    ((mpullbackWithin_extChartAt_symm_apply I X (mem_chart_source H x)).trans
      ((congrArg _ hXx).trans (_root_.map_zero _)))

/-- Cartan's combination in preferred coordinates is the chartwise Cartan combination of the
chart representative, contracted against the chart representative of the field. -/
lemma DifferentialForm.inCoordinates_lieDeriv_succ [IsManifold I (minSmoothness 𝕜 2) M]
    {m : ℕ∞ω} (hmn : m + 1 ≤ n)
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯)
    (σ : DifferentialForm (M := M) I F (k + 1) n) (x : M) :
    inCoordinates E F x x x x (DifferentialForm.lieDeriv I hmn X (k + 1) σ x) =
      extDerivWithin (fun z ↦ (DifferentialForm.chartRepr I σ x z).curryLeft
          (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (X ·) (range I) z))
          (range I) (extChartAt I x x) +
        (extDerivWithin (DifferentialForm.chartRepr I σ x) (range I)
            (extChartAt I x x)).curryLeft
          (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (X ·) (range I)
            (extChartAt I x x)) := by
  have hxT : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  have hV := mpullbackWithin_extChartAt_symm_apply I (X ·) (mem_chart_source H x)
  have hcoe : ⇑(DifferentialForm.interiorProduct I X σ) =
      fun y ↦ curryLeft (E := E) (F := F) (σ y) (X y) := rfl
  have hadd : ∀ a b : TangentSpace I x [⋀^Fin (k + 1)]→L[𝕜] Trivial M F x,
      inCoordinates E F x x x x (a + b) =
        inCoordinates E F x x x x a + inCoordinates E F x x x x b := fun a b ↦ by
    ext v; simp [ContinuousAlternatingMap.inCoordinates]
  rw [DifferentialForm.lieDeriv_succ]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, ContMDiffSection.coe_add, Pi.add_apply,
    DifferentialForm.extDerivₗ_apply, DifferentialForm.interiorProduct_apply,
    ContMDiffSection.ofLe_apply]
  refine (hadd _ _).trans ?_
  rw [DifferentialForm.inCoordinates_extDeriv,
    inCoordinates_tangent_trivial_curryLeft I hxT (DifferentialForm.extDeriv I (σ ·) x) (X x),
    DifferentialForm.inCoordinates_extDeriv, ← hV, hcoe]
  simp only [DifferentialForm.extDerivChart]
  congr 1
  exact (DifferentialForm.chartRepr_curryLeft_eventuallyEq I (X ·) (σ ·) x).extDerivWithin_eq_of_mem
    (extChartAt_target_subset_range x (mem_extChartAt_target x))

/-- Chart formula for the Lie derivative (Bourbaki, *Variétés* 8.4.2 (1) for the functor
$\alpha_p$ of 8.4.7): in preferred coordinates at `x`, Cartan's combination is the derivative of
the form along the chart representative of `ξ`, plus the slot-sum derivation along the
differential of that representative. Bourbaki's (1) subtracts `τ'_E(d_x ξ̃)`; for $\alpha_p$ that
tangent map is minus the slot sum, since $\alpha_p$ transports along the inverse, so the sign here
is `+`. -/
lemma DifferentialForm.inCoordinates_lieDeriv [IsManifold I (minSmoothness 𝕜 2) M]
    {m : ℕ∞ω} (hmn : m + 1 ≤ n)
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) (σ : DifferentialForm (M := M) I F k n)
    (x : M) :
    inCoordinates E F x x x x (DifferentialForm.lieDeriv I hmn X k σ x) =
      fderivWithin 𝕜 (DifferentialForm.chartRepr I σ x) (range I) (extChartAt I x x)
          (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (X ·) (range I)
            (extChartAt I x x)) +
        (DifferentialForm.coord I σ x x).fderivCompContinuousLinearMap
          (ContinuousLinearMap.id 𝕜 E)
          (fderivWithin 𝕜
            (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (X ·) (range I))
            (range I) (extChartAt I x x)) := by
  have hn : n ≠ 0 := (zero_lt_one.trans_le (le_add_self.trans hmn)).ne'
  have hxT : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  have hV := mpullbackWithin_extChartAt_symm_apply I (X ·) (mem_chart_source H x)
  have hc := DifferentialForm.chartRepr_extChartAt I (σ ·) (mem_extChartAt_source x)
  have huniq : UniqueDiffWithinAt 𝕜 (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have hη : DifferentiableWithinAt 𝕜 (DifferentialForm.chartRepr I (σ ·) x) (range I)
      (extChartAt I x x) :=
    DifferentialForm.differentiableWithinAt_chartRepr I ((σ.contMDiff x).mdifferentiableAt hn)
  have hVd : DifferentiableWithinAt 𝕜
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (X ·) (range I)) (range I)
      (extChartAt I x x) :=
    (contDiffWithinAt_mpullbackWithin_extChartAt_symm I X x).differentiableWithinAt hn
  cases k with
  | zero =>
    have h0 : DifferentialForm.lieDeriv I hmn X 0 σ x =
        curryLeft (E := E) (F := F) (DifferentialForm.extDeriv I (σ ·) x) (X x) := rfl
    rw [h0, inCoordinates_tangent_trivial_curryLeft I hxT _ (X x),
      DifferentialForm.inCoordinates_extDeriv, ← hV]
    simp only [DifferentialForm.extDerivChart, extDerivWithin,
      ContinuousAlternatingMap.fderivCompContinuousLinearMap_of_isEmpty, Pi.zero_apply,
      zero_apply, add_zero]
    exact ContinuousAlternatingMap.curryLeft_alternatizeUncurryFin_fin_zero _ _
  | succ k =>
    rw [DifferentialForm.inCoordinates_lieDeriv_succ I hmn X σ x,
      extDerivWithin_curryLeft_add_curryLeft_extDerivWithin huniq hη hVd, hc]

/-- The Lie derivative commutes with `d` (Bourbaki, *Variétés* 8.4.7 (4)): both composites are
`d ∘ i(ξ) ∘ d`, since Cartan's formula defines $\theta_\xi$ and `d ∘ d = 0` kills the other terms.
Two orders of regularity are spent, one by each `d`. -/
lemma DifferentialForm.lieDeriv_extDerivₗ [IsManifold I (minSmoothness 𝕜 2) M]
    {m l : ℕ∞ω} (hmn : m + 1 ≤ n) (hlm : l + 1 ≤ m)
    (hn : minSmoothness 𝕜 2 ≤ n) (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯)
    (σ : DifferentialForm (M := M) I F k n) :
    DifferentialForm.lieDeriv I hlm (ContMDiffSection.ofLe (le_self_add.trans hmn) X)
        (k + 1) (DifferentialForm.extDerivₗ I hmn σ) =
      DifferentialForm.extDerivₗ I hlm (DifferentialForm.lieDeriv I hmn X k σ) := by
  have hdd : DifferentialForm.extDerivₗ I (k := k + 1) hlm
      (DifferentialForm.extDerivₗ I hmn σ) = 0 :=
    ContMDiffSection.ext fun x ↦ DifferentialForm.extDeriv_extDeriv_apply I (σ.contMDiff x) hn
  cases k with
  | zero =>
    rw [DifferentialForm.lieDeriv_succ, DifferentialForm.lieDeriv_zero]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hdd, _root_.map_zero, add_zero]
  | succ j =>
    have hdd2 : DifferentialForm.extDerivₗ I (k := j + 1) hlm
        (DifferentialForm.extDerivₗ I hmn (DifferentialForm.interiorProduct I X σ)) = 0 :=
      ContMDiffSection.ext fun x ↦ DifferentialForm.extDeriv_extDeriv_apply I
        ((DifferentialForm.interiorProduct I X σ).contMDiff x) hn
    rw [DifferentialForm.lieDeriv_succ, DifferentialForm.lieDeriv_succ]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hdd, _root_.map_zero, add_zero,
      map_add, hdd2, zero_add]

/-- Bourbaki, *Variétés* 8.5.7 (10) at a point: the commutator of $\theta_\xi$ with insertion of
`η` into the first slot is insertion of the Lie bracket. -/
lemma DifferentialForm.lieDeriv_interiorProduct_apply [IsManifold I (minSmoothness 𝕜 2) M]
    {m : ℕ∞ω} (hmn : m + 1 ≤ n)
    (X Y : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯)
    (σ : DifferentialForm (M := M) I F (k + 1) n) (x : M) :
    DifferentialForm.lieDeriv I hmn X k (DifferentialForm.interiorProduct I Y σ) x -
        DifferentialForm.interiorProduct I (ContMDiffSection.ofLe (le_self_add.trans hmn) Y)
          (DifferentialForm.lieDeriv I hmn X (k + 1) σ) x =
      (curryLeft (E := E) (F := F) (σ x) (VectorField.mlieBracket I (X ·) (Y ·) x) :
        TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) := by
  have hn : n ≠ 0 := (zero_lt_one.trans_le (le_add_self.trans hmn)).ne'
  have hxT : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  have hmem : extChartAt I x x ∈ range I :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have huniq : UniqueDiffWithinAt 𝕜 (range I) (extChartAt I x x) := I.uniqueDiffOn _ hmem
  have hVY := mpullbackWithin_extChartAt_symm_apply I (Y ·) (mem_chart_source H x)
  have hVB := mpullbackWithin_extChartAt_symm_apply I
    (VectorField.mlieBracket I (X ·) (Y ·)) (mem_chart_source H x)
  have hη : DifferentiableWithinAt 𝕜 (DifferentialForm.chartRepr I (σ ·) x) (range I)
      (extChartAt I x x) :=
    DifferentialForm.differentiableWithinAt_chartRepr I ((σ.contMDiff x).mdifferentiableAt hn)
  have hv : DifferentiableWithinAt 𝕜
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (Y ·) (range I)) (range I)
      (extChartAt I x x) :=
    (contDiffWithinAt_mpullbackWithin_extChartAt_symm I Y x).differentiableWithinAt hn
  have hfib := curryLeft_lieBracketWithin (s := range I) (x := extChartAt I x x)
    (u := VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (X ·) (range I))
    (η := DifferentialForm.chartRepr I (σ ·) x) huniq hη hv
  rw [DifferentialForm.chartRepr_extChartAt I (σ ·) (mem_extChartAt_source x)] at hfib
  have hcoe : ⇑(DifferentialForm.interiorProduct I Y σ) =
      fun y ↦ curryLeft (E := E) (F := F) (σ y) (Y y) := rfl
  have hcoordI : DifferentialForm.coord I (fun y ↦ curryLeft (E := E) (F := F) (σ y) (Y y)) x x =
      (DifferentialForm.coord I (σ ·) x x).curryLeft
        (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (Y ·) (range I)
          (extChartAt I x x)) := by
    rw [hVY]
    exact inCoordinates_tangent_trivial_curryLeft I hxT (σ x) (Y x)
  have hsub : ∀ A B : TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x,
      inCoordinates E F x x x x (A - B) =
        inCoordinates E F x x x x A - inCoordinates E F x x x x B := fun A B ↦ by
    ext w; simp [ContinuousAlternatingMap.inCoordinates]
  have key : inCoordinates E F x x x x
        (DifferentialForm.lieDeriv I hmn X k (DifferentialForm.interiorProduct I Y σ) x -
          DifferentialForm.interiorProduct I (ContMDiffSection.ofLe (le_self_add.trans hmn) Y)
            (DifferentialForm.lieDeriv I hmn X (k + 1) σ) x) =
      inCoordinates E F (E₁ := TangentSpace I) (E₂ := Trivial M F) x x x x
        (curryLeft (E := E) (F := F) (σ x) (VectorField.mlieBracket I (X ·) (Y ·) x)) := by
    rw [hsub, DifferentialForm.interiorProduct_apply, ContMDiffSection.ofLe_apply,
      DifferentialForm.inCoordinates_lieDeriv, hcoe,
      (DifferentialForm.chartRepr_curryLeft_eventuallyEq I (Y ·) (σ ·) x).fderivWithin_eq_of_mem
        hmem,
      hcoordI, inCoordinates_tangent_trivial_curryLeft I hxT _ (Y x), ← hVY,
      DifferentialForm.inCoordinates_lieDeriv,
      inCoordinates_tangent_trivial_curryLeft I hxT (σ x) _, ← hVB,
      VectorField.mpullbackWithin_extChartAt_symm_mlieBracket]
    exact hfib
  calc DifferentialForm.lieDeriv I hmn X k (DifferentialForm.interiorProduct I Y σ) x -
        DifferentialForm.interiorProduct I (ContMDiffSection.ofLe (le_self_add.trans hmn) Y)
          (DifferentialForm.lieDeriv I hmn X (k + 1) σ) x
      = (trivializationAt (E [⋀^Fin k]→L[𝕜] F)
          (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[𝕜] Trivial M F y) x).symm x
            (inCoordinates E F x x x x _) :=
        (ContinuousAlternatingMap.trivializationAt_symm_inCoordinates x _).symm
    _ = _ := by rw [key]; exact ContinuousAlternatingMap.trivializationAt_symm_inCoordinates x _

/-- Bourbaki, *Variétés* 8.5.7 (10): `θ_ξ ∘ i(η) - i(η) ∘ θ_ξ = i([ξ, η])`. The bracket is the
`C^m` section `ContMDiffSection.mlieBracket`, which exists at exactly the hypotheses of $\theta_\xi$
itself: a `C^n` pair of fields with `m + 1 ≤ n` on a manifold of class `minSmoothness 𝕜 2`. -/
lemma DifferentialForm.lieDeriv_interiorProduct [IsManifold I (minSmoothness 𝕜 2) M]
    {m : ℕ∞ω} (hmn : m + 1 ≤ n)
    (X Y : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯)
    (σ : DifferentialForm (M := M) I F (k + 1) n) :
    DifferentialForm.lieDeriv I hmn X k (DifferentialForm.interiorProduct I Y σ) -
        DifferentialForm.interiorProduct I (ContMDiffSection.ofLe (le_self_add.trans hmn) Y)
          (DifferentialForm.lieDeriv I hmn X (k + 1) σ) =
      DifferentialForm.interiorProduct I (ContMDiffSection.mlieBracket I hmn X Y)
        (ContMDiffSection.ofLe (le_self_add.trans hmn) σ) :=
  ContMDiffSection.ext fun x ↦ by
    rw [ContMDiffSection.coe_sub, Pi.sub_apply,
      DifferentialForm.lieDeriv_interiorProduct_apply I hmn X Y σ x,
      DifferentialForm.interiorProduct_apply, ContMDiffSection.ofLe_apply,
      ContMDiffSection.mlieBracket_apply]

/-- Bourbaki, *Variétés* 8.5.3 (5): `θ_{[ξ, η]} = θ_ξ ∘ θ_η - θ_η ∘ θ_ξ`, at every degree. The
regularity `n + 1 ≤ n` is the one at which $\theta_\xi$ and the bracket of fields both close, so
the two sides live on the same type; `minSmoothness 𝕜 2 ≤ n` is what `[θ_ξ, d] = 0` costs. -/
lemma DifferentialForm.lieDeriv_mlieBracket [IsManifold I (minSmoothness 𝕜 2) M]
    (hnn : n + 1 ≤ n) (hn : minSmoothness 𝕜 2 ≤ n)
    (X Y : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯)
    (σ : DifferentialForm (M := M) I F k n) :
    DifferentialForm.lieDeriv I hnn (ContMDiffSection.mlieBracket I hnn X Y) k σ =
      DifferentialForm.lieDeriv I hnn X k (DifferentialForm.lieDeriv I hnn Y k σ) -
        DifferentialForm.lieDeriv I hnn Y k (DifferentialForm.lieDeriv I hnn X k σ) := by
  have hcomm : ∀ (Z : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) (j : ℕ)
      (τ : DifferentialForm (M := M) I F j n),
      DifferentialForm.lieDeriv I hnn Z (j + 1) (DifferentialForm.extDerivₗ I hnn τ) =
        DifferentialForm.extDerivₗ I hnn (DifferentialForm.lieDeriv I hnn Z j τ) := fun Z j τ ↦ by
    have h := DifferentialForm.lieDeriv_extDerivₗ I (k := j) hnn hnn hn Z τ
    rwa [ContMDiffSection.ofLe_self] at h
  have key : ∀ (j : ℕ) (τ : DifferentialForm (M := M) I F (j + 1) n),
      DifferentialForm.interiorProduct I (ContMDiffSection.mlieBracket I hnn X Y) τ =
        DifferentialForm.lieDeriv I hnn X j (DifferentialForm.interiorProduct I Y τ) -
          DifferentialForm.interiorProduct I Y
            (DifferentialForm.lieDeriv I hnn X (j + 1) τ) := fun j τ ↦ by
    have h := DifferentialForm.lieDeriv_interiorProduct I (k := j) hnn X Y τ
    rw [ContMDiffSection.ofLe_self, ContMDiffSection.ofLe_self] at h
    exact h.symm
  have hcart : ∀ (Z : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) (j : ℕ)
      (τ : DifferentialForm (M := M) I F (j + 1) n),
      DifferentialForm.lieDeriv I hnn Z (j + 1) τ =
        DifferentialForm.extDerivₗ I hnn (DifferentialForm.interiorProduct I Z τ) +
          DifferentialForm.interiorProduct I Z
            (DifferentialForm.extDerivₗ I hnn τ) := fun Z j τ ↦ by
    rw [DifferentialForm.lieDeriv_succ]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, ContMDiffSection.ofLe_self]
  cases k with
  | zero =>
    have h := key 0 (DifferentialForm.extDerivₗ I hnn σ)
    rw [hcomm X 0 σ] at h
    have e0 : ∀ (Z : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯)
        (τ : DifferentialForm (M := M) I F 0 n),
        DifferentialForm.lieDeriv I hnn Z 0 τ =
          DifferentialForm.interiorProduct I Z (DifferentialForm.extDerivₗ I hnn τ) := fun Z τ ↦ by
      rw [DifferentialForm.lieDeriv_zero]
      simp only [LinearMap.comp_apply, ContMDiffSection.ofLe_self]
    rw [e0, e0 Y (DifferentialForm.lieDeriv I hnn X 0 σ), h, e0 X σ, e0 Y σ]
  | succ j =>
    rw [hcart _ j σ, key j σ, key (j + 1) (DifferentialForm.extDerivₗ I hnn σ),
      hcomm X (j + 1) σ, map_sub, ← hcomm X j (DifferentialForm.interiorProduct I Y σ),
      hcart Y j σ, map_add, hcart Y j (DifferentialForm.lieDeriv I hnn X (j + 1) σ)]
    abel

end
