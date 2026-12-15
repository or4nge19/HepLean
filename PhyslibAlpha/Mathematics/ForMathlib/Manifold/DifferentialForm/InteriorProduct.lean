/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Pullback

/-!
# Interior product of differential forms

The interior product `i(ξ)` of a `C^n` differential form with a `C^n` vector field inserts `ξ x`
into the first slot, fibrewise by Mathlib's `ContinuousAlternatingMap.curryLeft` (Bourbaki,
*Variétés* 8.3.2 (3)).

## i. Overview

This file proves that the result is again a `C^n` form, that `i(ξ)` squares
to zero, and that it is natural under pullback.

* `DifferentialForm.interiorProduct`: `i(ξ)` as a `𝕜`-bilinear map on `C^n` forms.

**Implementation notes**

No chart enters the definition; one enters only the proof of regularity, through the preferred
trivializations of `TM` and of the trivial value bundle
(`inCoordinates_tangent_trivial_curryLeft`). The fibrewise naturality
`DifferentialForm.pullback_curryLeft` asks only `mfderiv I I' f x (ξ x) = η (f x)` at the one
point `x`, with no smoothness of `f`, `ξ`, `η` or `σ`. The operator is called
`DifferentialForm.interiorProduct` rather than *interior*, so that it does not shadow the
topological `interior` inside the `DifferentialForm` namespace.

## ii. Key results

* `DifferentialForm.contMDiffAt_curryLeft`: inserting a field into a form is `C^n` at a point
  where both are, on fibrewise fields.
* `DifferentialForm.interiorProduct_interiorProduct`, `DifferentialForm.interiorProduct_comm`:
  `i(ξ) ∘ i(ξ) = 0`, and contractions with two fields anticommute (Bourbaki 7.8.4 (4)).
* `DifferentialForm.pullback_curryLeft`, `DifferentialForm.pullbackₗ_interiorProduct`:
  `f^* (i(η) σ) = i(ξ) (f^* σ)` for `f`-related fields (Bourbaki 8.3.1 (1) with 8.3.2 (3)).

## iii. Table of contents

- A. Interior product of differential forms

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 7.8.4, 8.3.1 and
  8.3.2.
-/

/-!
## A. Interior product of differential forms
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff Topology
open ContinuousAlternatingMap

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {k : ℕ} {n : ℕ∞ω}

/-- Insertion into slot `0` commutes with the preferred-coordinate readout, the inserted vector
being read through the tangent trivialization at the same centre. -/
lemma inCoordinates_tangent_trivial_curryLeft {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (ϕ : TangentSpace I x [⋀^Fin (k + 1)]→L[𝕜] Trivial M F x) (v : TangentSpace I x) :
    inCoordinates E F (E₁ := TangentSpace I) (E₂ := Trivial M F) x₀ x x₀ x
        (curryLeft (E := E) (F := F) ϕ v) =
      (inCoordinates E F (E₁ := TangentSpace I) (E₂ := Trivial M F) x₀ x x₀ x ϕ).curryLeft
        ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜 x v) := by
  ext w
  simp only [ContinuousAlternatingMap.inCoordinates,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  change (trivializationAt F (Trivial M F) x₀).continuousLinearMapAt 𝕜 x
      (ϕ (Matrix.vecCons v ((trivializationAt E (TangentSpace I) x₀).symmL 𝕜 x ∘ w))) = _
  congr 2
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact ((trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt hx v).symm
  · simp only [Function.comp_apply, Matrix.cons_val_succ]

/-- Inserting a vector field into the first slot of a form field is `C^n` at a point where both
are: the reading of `curryLeft (σ x) (X x)` in the preferred trivialization at `x₀` is
`ContinuousAlternatingMap.curryLeft` applied to the readings of `σ` and of `X`
(`inCoordinates_tangent_trivial_curryLeft`). -/
lemma DifferentialForm.contMDiffAt_curryLeft {X : Π x : M, TangentSpace I x}
    {σ : Π x : M, TangentSpace I x [⋀^Fin (k + 1)]→L[𝕜] Trivial M F x} {x₀ : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(𝕜, E [⋀^Fin (k + 1)]→L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[𝕜] F) x (σ x)) x₀)
    (hX : ContMDiffAt I (I.prod 𝓘(𝕜, E)) n (fun x ↦ TotalSpace.mk' E x (X x)) x₀) :
    ContMDiffAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[𝕜] Trivial M F y) x
        (curryLeft (E := E) (F := F) (σ x) (X x))) x₀ := by
  refine (contMDiffAt_section_iff (IB := I) (F := E [⋀^Fin k]→L[𝕜] F)
    (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[𝕜] (Trivial M F x))
    (s := fun y ↦ curryLeft (E := E) (F := F) (σ y) (X y)) x₀).mpr ?_
  have hσ' := (contMDiffAt_section_iff (IB := I) (F := E [⋀^Fin (k + 1)]→L[𝕜] F)
    (E := fun x : M ↦ TangentSpace I x [⋀^Fin (k + 1)]→L[𝕜] (Trivial M F x))
    (s := fun y ↦ σ y) x₀).mp hσ
  have hX' := (contMDiffAt_section_iff (IB := I) (F := E) (E := TangentSpace I)
    (s := fun y ↦ X y) x₀).mp hX
  have hcurry : ContDiff 𝕜 n (fun f : E [⋀^Fin (k + 1)]→L[𝕜] F ↦ f.curryLeft) :=
    have h : ContDiff 𝕜 n
        ⇑(curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) (n := k)).toContinuousLinearMap :=
      ContinuousLinearMap.contDiff _
    h
  refine ((hcurry.contDiffAt.comp_contMDiffAt hσ').clm_apply hX').congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x₀)] with y hy
  simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  rw [inCoordinates_tangent_trivial_curryLeft I hy (σ y) (X y)]
  change _ = ((inCoordinates E F (E₁ := TangentSpace I) (E₂ := Trivial M F)
    x₀ y x₀ y (σ y)).curryLeft ((trivializationAt E (TangentSpace I) x₀ ⟨y, X y⟩).2))
  congr 1
  exact congrFun (Trivialization.coe_linearMapAt_of_mem (R := 𝕜) _ hy) (X y)

/-- The *interior product* `i(ξ) σ`: the vector field inserted into the first slot of the form
(Bourbaki, *Variétés* 8.3.2 (3)). -/
def DifferentialForm.interiorProduct {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ} {n : ℕ∞ω} :
    Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[𝕜]
      DifferentialForm (M := M) I F (k + 1) n →ₗ[𝕜] DifferentialForm (M := M) I F k n :=
  LinearMap.mk₂ 𝕜
    (fun X σ ↦
      { toFun := fun x ↦ curryLeft (E := E) (F := F) (σ x) (X x)
        contMDiff_toFun := fun x₀ ↦
          (contMDiffAt_section_iff (IB := I) (F := E [⋀^Fin k]→L[𝕜] F)
            (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[𝕜] (Trivial M F x))
            (s := fun y ↦ curryLeft (E := E) (F := F) (σ y) (X y)) x₀).mpr <|
          (((ContinuousLinearMap.contDiff (n := n) (curryLeftLI (𝕜 := 𝕜) (E := E) (F := F)
              (n := k)).toContinuousLinearMap).contDiffAt.comp_contMDiffAt
            ((contMDiffAt_section_iff (IB := I) (F := E [⋀^Fin (k + 1)]→L[𝕜] F)
              (E := fun x : M ↦ TangentSpace I x [⋀^Fin (k + 1)]→L[𝕜] (Trivial M F x))
              (s := fun y ↦ σ y) x₀).mp (σ.contMDiff x₀))).clm_apply
            ((contMDiffAt_section_iff (IB := I) (F := E) (E := TangentSpace I)
              (s := fun y ↦ X y) x₀).mp (X.contMDiff x₀))).congr_of_eventuallyEq <|
          Filter.mem_of_superset ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
            (FiberBundle.mem_baseSet_trivializationAt' x₀)) fun y hy ↦
          (inCoordinates_tangent_trivial_curryLeft I hy (σ y) (X y)).trans
            (congrArg (fun w : E ↦ (inCoordinates E F (E₁ := TangentSpace I) (E₂ := Trivial M F)
              x₀ y x₀ y (σ y)).curryLeft w)
              (congrFun (Trivialization.coe_linearMapAt_of_mem (R := 𝕜) _ hy) (X y))) })
    (fun _ _ σ ↦ ContMDiffSection.ext fun x ↦ map_add (curryLeft (E := E) (F := F) (σ x)) _ _)
    (fun c _ σ ↦ ContMDiffSection.ext fun x ↦ map_smul (curryLeft (E := E) (F := F) (σ x)) c _)
    (fun _ _ _ ↦ ContMDiffSection.ext fun _ ↦ rfl)
    (fun _ _ _ ↦ ContMDiffSection.ext fun _ ↦ rfl)

@[simp] lemma DifferentialForm.interiorProduct_apply
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) (σ : DifferentialForm (M := M) I F (k + 1) n)
    (x : M) : DifferentialForm.interiorProduct I X σ x = curryLeft (E := E) (F := F) (σ x) (X x) :=
  rfl

/-- The interior product `i(X) σ` vanishes wherever `σ` does. -/
lemma DifferentialForm.interiorProduct_apply_eq_zero
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) {σ : DifferentialForm (M := M) I F (k + 1) n}
    {x : M} (hx : σ x = 0) : DifferentialForm.interiorProduct I X σ x = 0 :=
  (DifferentialForm.interiorProduct_apply I X σ x).trans
    ((congrArg (fun T : TangentSpace I x [⋀^Fin (k + 1)]→L[𝕜] Trivial M F x =>
      curryLeft (E := E) (F := F) T (X x)) hx).trans
      (DFunLike.congr_fun (curryLeft_zero (𝕜 := 𝕜) (E := E) (F := F) (n := k)) (X x)))

/-- Contracting twice with the same vector field kills the form (Bourbaki 7.8.4 (4)). -/
@[simp] lemma DifferentialForm.interiorProduct_interiorProduct
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) (σ : DifferentialForm (M := M) I F (k + 2) n) :
    DifferentialForm.interiorProduct I X (DifferentialForm.interiorProduct I X σ) = 0 :=
  ContMDiffSection.ext fun x ↦ curryLeft_same (E := E) (F := F) (σ x) (X x)

/-- Contractions with two vector fields anticommute. -/
lemma DifferentialForm.interiorProduct_comm (X Y : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯)
    (σ : DifferentialForm (M := M) I F (k + 2) n) :
    DifferentialForm.interiorProduct I X (DifferentialForm.interiorProduct I Y σ) =
      -DifferentialForm.interiorProduct I Y (DifferentialForm.interiorProduct I X σ) := by
  have h := DifferentialForm.interiorProduct_interiorProduct I (X + Y) σ
  simp only [map_add, LinearMap.add_apply, DifferentialForm.interiorProduct_interiorProduct,
    zero_add, add_zero] at h
  rw [add_comm] at h
  exact eq_neg_iff_add_eq_zero.mpr h

section Pullback

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

omit [IsManifold I 1 M] in
/-- Naturality of slot-`0` insertion under pullback, on fibrewise fields: where `ξ` and `η` are
`f`-related at `x`, `f^* (i(η) σ) = i(ξ) (f^* σ)` at `x`. Only that one relation is used: `f` is an
arbitrary map, `ξ`, `η`, `σ` arbitrary fields, and no smoothness enters. -/
lemma DifferentialForm.pullback_curryLeft (f : M → M') (X : Π x : M, TangentSpace I x)
    (Y : Π y : M', TangentSpace I' y)
    (σ : Π y : M', TangentSpace I' y [⋀^Fin (k + 1)]→L[𝕜] Trivial M' F y) {x : M}
    (hXY : mfderiv I I' f x (X x) = Y (f x)) :
    DifferentialForm.pullback I I' f (fun y ↦ curryLeft (E := E') (F := F) (σ y) (Y y)) x =
      curryLeft (E := E) (F := F) (DifferentialForm.pullback I I' f σ x) (X x) := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  show σ (f x) (Matrix.vecCons (Y (f x)) fun i ↦ mfderiv I I' f x (v i)) =
    σ (f x) fun i ↦ mfderiv I I' f x (Matrix.vecCons (X x) v i)
  rw [← hXY]
  exact congrArg (σ (f x)) (funext fun i ↦ by cases i using Fin.cases <;> simp)

variable [IsManifold I' 1 M']

/-- Naturality of the interior product under pullback (Bourbaki, *Variétés* 8.3.1 (1) with
8.3.2 (3)): for `f`-related vector fields, `f^* ∘ i(η) = i(ξ) ∘ f^*` on `C^m` forms. -/
lemma DifferentialForm.pullbackₗ_interiorProduct {m p : ℕ∞ω} (hm : m ≤ ∞) (hmp : m + 1 ≤ p)
    (f : C^p⟮I, M; I', M'⟯) (X : Cₛ^m⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : Cₛ^m⟮I'; E', (TangentSpace I' : M' → Type _)⟯)
    (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x))
    (σ : DifferentialForm (M := M') I' F (k + 1) m) :
    DifferentialForm.pullbackₗ hm hmp f (DifferentialForm.interiorProduct I' Y σ) =
      DifferentialForm.interiorProduct I X (DifferentialForm.pullbackₗ hm hmp f σ) :=
  ContMDiffSection.ext fun x ↦
    DifferentialForm.pullback_curryLeft I I' f (X ·) (Y ·) (σ ·) (hXY x)

end Pullback

end
