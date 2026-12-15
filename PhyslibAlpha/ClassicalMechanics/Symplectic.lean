/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Pullback
public import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-!
# Symplectic forms

A symplectic form is a closed nondegenerate `2`-form, and nondegeneracy is injectivity of
`v ↦ Ω(v, ·)` (McDuff–Salamon, §2.1 and §3.1).

## i. Overview

Surjectivity is strictly stronger and is a second
predicate, `DifferentialForm.IsStronglyNondegenerate`. Hamilton's equations along a curve,
`i(ċ) Ω = d f`, conserve `f`, using only that `Ω` is alternating, and they are transported along
maps.

* `DifferentialForm.IsNondegenerate Ω`: `Ω♭_x = Ω_x(v, ·)` is injective at every point.
* `DifferentialForm.IsSymplectic Ω`: `Ω` is closed and nondegenerate.
* `DifferentialForm.IsStronglyNondegenerate Ω`: `Ω♭_x` is invertible at every point.
* `DifferentialForm.IsHamiltonianCurve`: Hamilton's equations `i(ċ) Ω = d f` along a curve
  `c : 𝕜 → M`.

**Implementation notes**

`IsSymplectic` is a `Prop` on a form, not a class: the manifold does not determine the form, and
the form induces no instance on any fibre. The two nondegeneracies differ already on the model
`E × E^*` with `Ω((v, β), (w, γ)) = γ(v) - β(w)`, the model of `-dθ` on `T^*E`: `Ω♭` is injective
whenever `E^*` separates points and surjective exactly when `E` is reflexive. Strong
nondegeneracy asks `ContinuousLinearMap.IsInvertible` rather than bijectivity, since a bounded
bijection of normed spaces need not have a bounded inverse. No musical isomorphism is defined:
`Ω♭` at `x` is `ContinuousAlternatingMap.curryLeft (Ω x)`, from which
`DifferentialForm.interiorProduct` is built.

The closedness conjunct is an equation on the unbundled `DifferentialForm.extDeriv`, so the
predicate carries no second regularity index and no manifold class beyond `C¹`. The regularity
`minSmoothness 𝕜 2`, at which `d` is chart-independent, is asked only by the declarations whose
proofs use it.

McDuff and Salamon work with finite-dimensional real manifolds; here the field is any
nontrivially normed field, the model any normed space, and corners are allowed.

## ii. Key results

* `DifferentialForm.isNondegenerate_iff`: nondegeneracy as injectivity of `Ω♭`;
  `DifferentialForm.IsStronglyNondegenerate.isNondegenerate`: strong nondegeneracy implies it.
* `DifferentialForm.IsSymplectic.extDerivₗ_eq_zero`: closedness as an equation of bundled forms.
* `DifferentialForm.curryLeft_pullback_of_related`: McDuff–Salamon, Proposition 3.1.10 (ii), for
  `φ`-related fields, with no diffeomorphism and no nondegeneracy.
* `DifferentialForm.IsHamiltonianCurve.extDerivₗ_apply_eq_zero`: **conservation of energy**,
  `d f (ċ) = Ω(ċ, ċ) = 0`.
* `DifferentialForm.IsHamiltonianCurve.pullback`, `IsHamiltonianCurve.of_pullback`: Hamiltonian
  curves pull back along any `C^p` map, and push forward along a map whose tangent map is
  surjective on the curve.

## iii. Table of contents

- A. Symplectic forms

## iv. References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd edition, Oxford University
  Press (2017), §2.1, §3.1, (1.1.6) and Proposition 3.1.10.
-/

/-!
## A. Symplectic forms
-/

@[expose] public section

open Bundle Set
open scoped Manifold ContDiff
open ContinuousAlternatingMap

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners 𝕜 E HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I 1 M]
  {m n : ℕ∞ω}

namespace DifferentialForm

/-- Nondegeneracy of a `2`-form (McDuff–Salamon, §2.1): a tangent vector annihilated by `Ω_x` in
the first slot is zero. -/
def IsNondegenerate (Ω : DifferentialForm (M := M) I 𝕜 2 n) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), (∀ w : TangentSpace I x, Ω x ![v, w] = 0) → v = 0

/-- A symplectic form is a closed nondegenerate `2`-form (McDuff–Salamon, §3.1). -/
def IsSymplectic (Ω : DifferentialForm (M := M) I 𝕜 2 n) : Prop :=
  DifferentialForm.extDeriv I ⇑Ω = 0 ∧ IsNondegenerate I Ω

/-- Strong nondegeneracy: `Ω♭_x` is a bundle isomorphism, i.e. invertible as a continuous linear
map. Strictly stronger than `IsNondegenerate`, and what a Hamiltonian field costs. -/
def IsStronglyNondegenerate (Ω : DifferentialForm (M := M) I 𝕜 2 n) : Prop :=
  ∀ x : M, ContinuousLinearMap.IsInvertible (curryLeft (E := E) (F := 𝕜) (Ω x))

/-- Nondegeneracy is injectivity of `Ω♭`, in the fibre spelling the rest of the API uses. -/
lemma isNondegenerate_iff (Ω : DifferentialForm (M := M) I 𝕜 2 n) :
    IsNondegenerate I Ω ↔
      ∀ x : M, Function.Injective ⇑(curryLeft (E := E) (F := 𝕜) (Ω x)) := by
  refine forall_congr' fun x ↦ ?_
  rw [injective_iff_map_eq_zero]
  refine forall_congr' fun v ↦ imp_congr_left ?_
  constructor
  · intro h0
    refine ContinuousAlternatingMap.ext fun u ↦ ?_
    have hu : u = ![u 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hu]
    exact h0 (u 0)
  · intro h0 w
    exact congrArg (fun g : E [⋀^Fin 1]→L[𝕜] 𝕜 ↦ g ![w]) h0

/-- An invertible `Ω♭` is in particular injective. -/
lemma IsStronglyNondegenerate.isNondegenerate {Ω : DifferentialForm (M := M) I 𝕜 2 n}
    (hΩ : IsStronglyNondegenerate I Ω) : IsNondegenerate I Ω :=
  (isNondegenerate_iff I Ω).2 fun x ↦ (hΩ x).injective

/-- Closedness of a symplectic form, as an equation between bundled forms. -/
lemma IsSymplectic.extDerivₗ_eq_zero [IsManifold I (minSmoothness 𝕜 2) M]
    (hmn : m + 1 ≤ n) {Ω : DifferentialForm (M := M) I 𝕜 2 n} (hΩ : IsSymplectic I Ω) :
    DifferentialForm.extDerivₗ I hmn Ω = 0 :=
  ContMDiffSection.ext fun x ↦ congrFun hΩ.1 x

/-- _Hamilton's equations_ along a curve: `i(ċ) Ω = d f` at every point of `c`, with time
`t : 𝕜` and `ċ = T_t c (1)`; McDuff–Salamon (1.1.6) read on the pair `(Ω, f)`. No field, no
flow, no nondegeneracy, no closedness. -/
def IsHamiltonianCurve [IsManifold I (minSmoothness 𝕜 2) M] (hmn : m + 1 ≤ n)
    (Ω : DifferentialForm (M := M) I 𝕜 2 m) (f : DifferentialForm (M := M) I 𝕜 0 n)
    (c : 𝕜 → M) : Prop :=
  ∀ t, curryLeft (E := E) (F := 𝕜) (Ω (c t)) (mfderiv 𝓘(𝕜) I c t (1 : 𝕜)) =
    DifferentialForm.extDerivₗ I hmn f (c t)

variable {I} in
/-- **Conservation of energy** along a Hamiltonian curve: if `i(ċ) Ω = d f` along `c`, then
`d f (ċ) = Ω(ċ, ċ) = 0`. Only the alternation of `Ω` is used — no closedness, no nondegeneracy,
and no field of which `c` is an integral curve (`IsHamiltonian.isHamiltonianCurve` makes one a
Hamiltonian curve). -/
lemma IsHamiltonianCurve.extDerivₗ_apply_eq_zero [IsManifold I (minSmoothness 𝕜 2) M]
    {hmn : m + 1 ≤ n} {Ω : DifferentialForm (M := M) I 𝕜 2 m}
    {f : DifferentialForm (M := M) I 𝕜 0 n} {c : 𝕜 → M} (hc : IsHamiltonianCurve I hmn Ω f c)
    (t : 𝕜) :
    DifferentialForm.extDerivₗ I hmn f (c t) ![mfderiv 𝓘(𝕜) I c t (1 : 𝕜)] = 0 :=
  (congrArg (fun φ : TangentSpace I (c t) [⋀^Fin 1]→L[𝕜] 𝕜 => φ ![mfderiv 𝓘(𝕜) I c t (1 : 𝕜)])
    (hc t)).symm.trans ((Ω (c t)).map_eq_zero_of_eq
      (Fin.cons (mfderiv 𝓘(𝕜) I c t (1 : 𝕜)) ![mfderiv 𝓘(𝕜) I c t (1 : 𝕜)])
      (i := 0) (j := 1) rfl (by decide))

/-- McDuff–Salamon, Proposition 3.1.10 (ii), for `φ`-related fields: if `X'` solves `i(X')Ω' = dH'`
at `φ x` and `X` is `φ`-related to `X'` at `x`, then `X` solves the pulled-back equation at `x`. The
map `φ` is not assumed invertible and `Ω'` is not assumed nondegenerate; the symplectomorphism
statement is this together with uniqueness. -/
lemma curryLeft_pullback_of_related
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {r : ℕ∞ω} (hr : minSmoothness 𝕜 2 ≤ r) {φ : M → M'} {x : M}
    (hφ : ContMDiffAt I I' r φ x)
    (Ω' : Π y : M', TangentSpace I' y [⋀^Fin 2]→L[𝕜] Trivial M' 𝕜 y)
    (X : Π z : M, TangentSpace I z) (X' : Π y : M', TangentSpace I' y)
    (hrel : mfderiv I I' φ x (X x) = X' (φ x))
    (Hf : Π y : M', TangentSpace I' y [⋀^Fin 0]→L[𝕜] Trivial M' 𝕜 y)
    (hHf : MDifferentiableAt I' (I'.prod 𝓘(𝕜, E' [⋀^Fin 0]→L[𝕜] 𝕜))
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin 0]→L[𝕜] 𝕜) y (Hf y)) (φ x))
    (hX' : curryLeft (E := E') (F := 𝕜) (Ω' (φ x)) (X' (φ x)) =
      DifferentialForm.extDeriv I' Hf (φ x)) :
    curryLeft (E := E) (F := 𝕜) (DifferentialForm.pullback I I' φ Ω' x) (X x) =
      DifferentialForm.extDeriv I (DifferentialForm.pullback I I' φ Hf) x := by
  rw [DifferentialForm.extDeriv_pullback hr hφ hHf]
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  have hw : (fun i ↦ mfderiv I I' φ x (Matrix.vecCons (X x) w i)) =
      Matrix.vecCons (X' (φ x)) (fun i ↦ mfderiv I I' φ x (w i)) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hrel
    · rfl
  have h := congrArg (fun g : E' [⋀^Fin 1]→L[𝕜] 𝕜 ↦ g (fun i ↦ mfderiv I I' φ x (w i))) hX'
  show Ω' (φ x) (fun i ↦ mfderiv I I' φ x (Matrix.vecCons (X x) w i)) =
    DifferentialForm.extDeriv I' Hf (φ x) (fun i ↦ mfderiv I I' φ x (w i))
  rw [hw]
  exact h

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Hamiltonian curves pull back (McDuff–Salamon, Proposition 3.1.10 (ii), along a curve): if
`φ ∘ c` solves Hamilton's equations for `(Ω', f')`, then `c` solves them for `(φ^*Ω', φ^*f')`. The
map `φ` is not assumed invertible: `curryLeft_pullback_of_related` at the constant fields `ċ` and
`T φ (ċ)`. -/
lemma IsHamiltonianCurve.pullback [IsManifold I (minSmoothness 𝕜 2) M]
    [IsManifold I' (minSmoothness 𝕜 2) M'] {p : ℕ∞ω} (hp : minSmoothness 𝕜 2 ≤ p)
    (hmn : m + 1 ≤ n) (hm : m ≤ ∞) (hmp : m + 1 ≤ p) (hn : n ≤ ∞) (hnp : n + 1 ≤ p)
    (φ : C^p⟮I, M; I', M'⟯) {Ω' : DifferentialForm (M := M') I' 𝕜 2 m}
    {f' : DifferentialForm (M := M') I' 𝕜 0 n} {c : 𝕜 → M}
    (hc : ∀ t, MDifferentiableAt 𝓘(𝕜) I c t)
    (h : IsHamiltonianCurve I' hmn Ω' f' (φ ∘ c)) :
    IsHamiltonianCurve I hmn (DifferentialForm.pullbackₗ hm hmp φ Ω')
      (DifferentialForm.pullbackₗ hn hnp φ f') c := fun t ↦ by
  have hrel : mfderiv I I' φ (c t) (mfderiv 𝓘(𝕜) I c t (1 : 𝕜)) =
      mfderiv 𝓘(𝕜) I' (φ ∘ c) t (1 : 𝕜) :=
    (congrArg (fun T : TangentSpace 𝓘(𝕜) t →L[𝕜] TangentSpace I' (φ (c t)) ↦ T (1 : 𝕜))
      (mfderiv_comp t ((φ.contMDiff (c t)).mdifferentiableAt
        (zero_lt_one.trans_le (le_add_self.trans hmp)).ne') (hc t))).symm
  have hHf : MDifferentiableAt I' (I'.prod 𝓘(𝕜, E' [⋀^Fin 0]→L[𝕜] 𝕜))
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin 0]→L[𝕜] 𝕜) y (f' y)) (φ (c t)) :=
    (f'.contMDiff (φ (c t))).mdifferentiableAt
      (zero_lt_one.trans_le (le_add_self.trans hmn)).ne'
  exact curryLeft_pullback_of_related I hp (φ.contMDiff (c t)) ⇑Ω'
    (fun _ ↦ mfderiv 𝓘(𝕜) I c t (1 : 𝕜)) (fun _ ↦ mfderiv 𝓘(𝕜) I' (φ ∘ c) t (1 : 𝕜)) hrel ⇑f'
    hHf (h t)

/-- Hamiltonian curves push forward along a submersion of the curve: if `c` solves
Hamilton's equations for `(φ^*Ω', φ^*f')` and `T φ` is surjective along `c`, then `φ ∘ c` solves
them for `(Ω', f')`. Surjectivity is forced: the pulled-back equation tests `Ω'(T φ ċ, ·)` on
`range T φ` only. -/
lemma IsHamiltonianCurve.of_pullback [IsManifold I (minSmoothness 𝕜 2) M]
    [IsManifold I' (minSmoothness 𝕜 2) M'] {p : ℕ∞ω} (hp : minSmoothness 𝕜 2 ≤ p)
    (hmn : m + 1 ≤ n) (hm : m ≤ ∞) (hmp : m + 1 ≤ p) (hn : n ≤ ∞) (hnp : n + 1 ≤ p)
    (φ : C^p⟮I, M; I', M'⟯) {Ω' : DifferentialForm (M := M') I' 𝕜 2 m}
    {f' : DifferentialForm (M := M') I' 𝕜 0 n} {c : 𝕜 → M}
    (hc : ∀ t, MDifferentiableAt 𝓘(𝕜) I c t)
    (hsurj : ∀ t, Function.Surjective (mfderiv I I' φ (c t)))
    (h : IsHamiltonianCurve I hmn (DifferentialForm.pullbackₗ hm hmp φ Ω')
      (DifferentialForm.pullbackₗ hn hnp φ f') c) :
    IsHamiltonianCurve I' hmn Ω' f' (φ ∘ c) := fun t ↦ by
  have hrel : mfderiv I I' φ (c t) (mfderiv 𝓘(𝕜) I c t (1 : 𝕜)) =
      mfderiv 𝓘(𝕜) I' (φ ∘ c) t (1 : 𝕜) :=
    (congrArg (fun T : TangentSpace 𝓘(𝕜) t →L[𝕜] TangentSpace I' (φ (c t)) ↦ T (1 : 𝕜))
      (mfderiv_comp t ((φ.contMDiff (c t)).mdifferentiableAt
        (zero_lt_one.trans_le (le_add_self.trans hmp)).ne') (hc t))).symm
  have hd := LinearMap.congr_fun
    (DifferentialForm.extDerivₗ_comp_pullbackₗ (F := 𝕜) (k := 0) hmn hn hnp hp φ) f'
  refine ContinuousAlternatingMap.ext fun w' ↦ ?_
  obtain ⟨w, hw⟩ := hsurj t (w' 0)
  have hw' : w' = fun i ↦ mfderiv I I' φ (c t) (![w] i) := funext fun i ↦ by
    fin_cases i
    exact hw.symm
  have ht : (DifferentialForm.pullbackₗ hm hmp φ Ω') (c t)
      (Matrix.vecCons (mfderiv 𝓘(𝕜) I c t (1 : 𝕜)) ![w]) =
      DifferentialForm.extDerivₗ I hmn (DifferentialForm.pullbackₗ hn hnp φ f') (c t) ![w] :=
    congrArg (fun g : E [⋀^Fin 1]→L[𝕜] 𝕜 ↦ g ![w]) (h t)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hd
  rw [hd] at ht
  have hv : (fun i ↦ mfderiv I I' φ (c t) (Matrix.vecCons (mfderiv 𝓘(𝕜) I c t (1 : 𝕜)) ![w] i)) =
      Matrix.vecCons (mfderiv 𝓘(𝕜) I' (φ ∘ c) t (1 : 𝕜))
        (fun i ↦ mfderiv I I' φ (c t) (![w] i)) := funext fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hrel
    · rfl
  rw [hw']
  refine Eq.trans ?_ ht
  exact (congrArg (fun a ↦ Ω' (φ (c t)) a) hv).symm

end DifferentialForm

end
