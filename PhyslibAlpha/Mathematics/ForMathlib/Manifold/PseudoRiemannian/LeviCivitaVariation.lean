/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Difference
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricDivergence
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivita
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.HomSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tangent

/-!
# The first variation of the Levi-Civita connection and the Koszul tensor

For a family `gs` of `C¹` metrics on `TM`, given as data, `PseudoRiemannian.leviCivitaVariation gs`
is the derivative at `s = 0` of the Levi-Civita connections `∇ˢ = pseudoLeviCivitaConnection` of
`gs s`.

## i. Overview

Connections form an affine space over the tensors (`CovariantDerivative.difference`), so the
curve differentiated is the difference tensor `∇ˢ - ∇⁰` at `x`, a curve in the finite-dimensional
space `Hom(T_x M, Hom(T_x M, T_x M))`, and `deriv` applies, with its junk value `0` where the
family is not differentiable. The reference connection is immaterial
(`PseudoRiemannian.leviCivitaVariation_eq_deriv_difference`).

For a connection `∇` on `TM` and a field `h` of bilinear forms, the _Koszul tensor_ raises the
symmetrized derivative with the metric:

`δΓ(X, Y) = ½ ♯((∇_X h)(Y, ·) + (∇_Y h)(X, ·) - (∇_· h)(X, Y))`,

`CovariantDerivative.koszulTensor cov h`, in the slot order of
`CovariantDerivative.difference` (section first, direction second):
`cov.koszulTensor h x Y X = δΓ(X, Y)`. It has two readings.

* First variation. If `∇` is the Levi-Civita connection of the metric `g` and `gs s = g + s h`
  near `x` for `s` near `0`, then `leviCivitaVariation gs x = δΓ` (Besse, 1.174(a);
  `CovariantDerivative.IsPseudoLeviCivitaConnection.leviCivitaVariation_eq_koszulTensor`).
* Two metrics. If the metric of the bundle is `g'` with Levi-Civita connection `∇'`, and `∇`
  is any torsion-free connection (for instance the Levi-Civita connection of another metric `g`),
  then `∇' - ∇ = δΓ` for `h = g'`
  (`IsPseudoLeviCivitaConnection.difference_eq_koszulTensor`):
  `g'(D(X, Y), Z) = ½ ((∇_X g')(Y, Z) + (∇_Y g')(X, Z) - (∇_Z g')(X, Y))`, the Koszul formula of
  `CovariantDerivative.apply_difference_eq_koszul` with `B = g'`. The curvatures and Ricci tensors
  of the two connections then differ by exact formulas
  (`IsPseudoLeviCivitaConnection.curvatureTensor_eq_add_koszulTensor`,
  `IsPseudoLeviCivitaConnection.ricci_eq_add_koszulTensor`).

The trace of `δΓ` is half the differential of the metric trace of `h`:
`tr (u ↦ δΓ(u, w)) = ½ d(tr_g h)(w)` for a metric connection and `h` symmetric near the point
(`IsPseudoMetricCompatible.trace_koszulTensor`). Positivity is never used.

* `PseudoRiemannian.leviCivitaVariation`: the first variation `δΓ` of the Levi-Civita connection
  along a family of metrics.
* `CovariantDerivative.koszulTensor`: the Koszul tensor of a field of bilinear forms.

**Implementation notes**

The closed form `koszulTensor` is a definition of its own, not a reading of
`leviCivitaVariation`, for three reasons. It is defined for every connection and every field of
forms, and is the difference of two Levi-Civita connections at finite distance
(`IsPseudoLeviCivitaConnection.difference_eq_koszulTensor`), where nothing is differentiated. It
builds the Levi-Civita connections of `g + s h` (`CovariantDerivative.leviCivitaDifference`), which
need only be nondegenerate near a point: for `h` without compact support `g + s h` need not be a
metric for any `s ≠ 0` (`(1 + s f) g` with `f` unbounded above and below degenerates somewhere), so
no family of metrics exists, and the first variations along families of connections are stated
with `koszulTensor`. Its traces and
derivatives are computed fieldwise. Along a family of metrics the two agree
(`IsPseudoLeviCivitaConnection.leviCivitaVariation_eq_koszulTensor`).

## ii. Key results

* `PseudoRiemannian.leviCivitaVariation_eq_deriv_difference`,
  `leviCivitaVariation_eq_of_hasDerivAt`: the variation against any reference connection.
* `PseudoRiemannian.leviCivitaVariation_const`, `leviCivitaVariation_congr`: constant families and
  germs at `0`.
* `CovariantDerivative.pseudoInner_koszulTensor`: the defining Koszul pairing.
* `CovariantDerivative.homBundle_bilin_comm`, `koszulTensor_comm`: symmetry for `h`
  symmetric near the point.
* `CovariantDerivative.homBundle_bilin_eq_zero_of_koszul`: the converse of the **Koszul formula**,
  a difference satisfying it makes a symmetric field of forms parallel.
* `CovariantDerivative.IsPseudoMetricCompatible.koszulTensor_pseudoInnerSL`: the metric
  itself has `δΓ = 0` for a metric connection.
* `CovariantDerivative.IsPseudoMetricCompatible.trace_koszulTensor`:
  `tr δΓ(·, w) = ½ d(tr_g h)(w)`.
* `CovariantDerivative.contMDiffOn_koszulTensor`, `contMDiffAt_koszulTensor`: a
  `C²` symmetric tensor has a `C¹` Koszul tensor, for a `C¹` connection and metric.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.difference_eq_koszulTensor`: the
  difference of a Levi-Civita connection and a torsion-free connection.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.difference_eq_zero_of_eventuallyEq`,
  `IsPseudoLeviCivitaConnection.apply_eq_of_eventuallyEq`: locality, the Levi-Civita connections of
  two metrics agree where the metrics do.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.curvatureTensor_eq_add_koszulTensor`,
  `IsPseudoLeviCivitaConnection.ricci_eq_add_koszulTensor`: the exact curvature and Ricci
  tensors of a second metric.

## iii. Table of contents

- A. The first variation of the Levi-Civita connection and the Koszul tensor
- B. The first variation along a family of metrics

## iv. References

* Arthur L. Besse, *Einstein Manifolds*, Springer (1987), 1.174.
* Shlomo Sternberg, *Semi-Riemann Geometry and General Relativity*, lecture notes (2003).
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Theorem 3.11 (the Koszul formula).
-/

/-!
## A. The first variation of the Levi-Civita connection and the Koszul tensor
-/
public section

open Bundle FiberBundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

@[expose] public section

/-- The _Koszul tensor_ of a field of bilinear forms, raised with the metric:
`δΓ(X, Y) = ½ ♯((∇_X h)(Y, ·) + (∇_Y h)(X, ·) - (∇_· h)(X, Y))`, in the slot order of
`CovariantDerivative.difference`: `cov.koszulTensor h x Y X = δΓ(X, Y)`. For a
Levi-Civita connection `cov` it is the first variation of the Levi-Civita connection in the
direction `h` (Besse, 1.174(a); `IsPseudoLeviCivitaConnection.leviCivitaVariation_eq_koszulTensor`);
for `h` the metric of the bundle and `cov` torsion-free it is the difference of the Levi-Civita
connection from `cov`. -/
noncomputable def koszulTensor
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let Dh := cov.homBundle (cov.homBundle (trivial I M ℝ)) h x
  let τ : TangentSpace I x → TangentSpace I x → TangentSpace I x →L[ℝ] ℝ := fun X Y ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun Z ↦ Dh Z X Y
        map_add' := fun a b ↦ by simp
        map_smul' := fun c a ↦ by simp }
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ PseudoInnerProductSpace.sharpL (TangentSpace I x)
            ((2 : ℝ)⁻¹ • (Dh X Y + Dh Y X - τ X Y))
          map_add' := fun a b ↦ by
            rw [← map_add, ← smul_add]
            congr 2
            ext Z
            simp [τ]
            ring
          map_smul' := fun c a ↦ by
            rw [RingHom.id_apply, ← map_smul, smul_comm]
            congr 2
            ext Z
            simp [τ]
            ring }
      map_add' := fun a b ↦ by
        ext X
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply]
        rw [← map_add, ← smul_add]
        congr 2
        ext Z
        simp [τ]
        ring
      map_smul' := fun c a ↦ by
        ext X
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, smul_apply]
        rw [← map_smul, smul_comm]
        congr 2
        ext Z
        simp [τ]
        ring }

end

variable {cov}

/-- The Koszul pairing defining `δΓ`:
`⟪δΓ(X, Y), Z⟫ = ((∇_X h)(Y, Z) + (∇_Y h)(X, Z) - (∇_Z h)(X, Y)) / 2`. -/
lemma pseudoInner_koszulTensor (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (X Y Z : TangentSpace I x) :
    pseudoInner ℝ (cov.koszulTensor h x Y X) Z =
      (cov.homBundle (cov.homBundle (trivial I M ℝ)) h x X Y Z +
        cov.homBundle (cov.homBundle (trivial I M ℝ)) h x Y X Z -
        cov.homBundle (cov.homBundle (trivial I M ℝ)) h x Z X Y) / 2 := by
  simp only [koszulTensor, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, PseudoInnerProductSpace.pseudoInner_sharpL_left, smul_apply, add_apply,
      sub_apply,
    smul_eq_mul]
  ring

/-- `δΓ` is determined by its Koszul pairing, in every signature. -/
lemma koszulTensor_apply_eq_iff
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    {X Y V : TangentSpace I x} :
    cov.koszulTensor h x Y X = V ↔ ∀ Z, pseudoInner ℝ V Z =
      (cov.homBundle (cov.homBundle (trivial I M ℝ)) h x X Y Z +
        cov.homBundle (cov.homBundle (trivial I M ℝ)) h x Y X Z -
        cov.homBundle (cov.homBundle (trivial I M ℝ)) h x Z X Y) / 2 := by
  constructor
  · rintro rfl Z
    exact pseudoInner_koszulTensor h x X Y Z
  · intro hV
    refine (sub_eq_zero.mp (PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ)
      fun Z ↦ ?_))
    rw [pseudoInner_sub_left, pseudoInner_koszulTensor, hV, sub_self]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
variable (cov) in
/-- The derivative of a field of symmetric bilinear forms is symmetric: if `h` is symmetric
near `x` then `(∇_Z h)(a, b) = (∇_Z h)(b, a)`, for every connection. -/
lemma homBundle_bilin_comm {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x : M} (hh : MDiffAt (TB% h) x) (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a)
    (Z a b : TangentSpace I x) :
    cov.homBundle (cov.homBundle (trivial I M ℝ)) h x Z a b =
      cov.homBundle (cov.homBundle (trivial I M ℝ)) h x Z b a := by
  have ha := mdifferentiableAt_extend I E a
  have hb := mdifferentiableAt_extend I E b
  have h₁ := cov.homBundle_homBundle_apply cov (trivial I M ℝ) hh ha hb Z
  have h₂ := cov.homBundle_homBundle_apply cov (trivial I M ℝ) hh hb ha Z
  simp only [extend_apply_self] at h₁ h₂
  have hfun : trivial I M ℝ (fun y ↦ h y (extend E a y) (extend E b y)) x =
      trivial I M ℝ (fun y ↦ h y (extend E b y) (extend E a y)) x := by
    simp only [trivial_apply, mvfderiv]
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [hsymm] with y hy
    exact hy _ _
  have hx := hsymm.self_of_nhds
  rw [h₁, h₂, hfun, hx a, hx (cov (extend E a) x Z) b]
  abel

/-- `δΓ` is symmetric when `h` is symmetric near the point. -/
lemma koszulTensor_comm
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hh : MDiffAt (TB% h) x) (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a)
    (X Y : TangentSpace I x) :
    cov.koszulTensor h x Y X = cov.koszulTensor h x X Y := by
  rw [koszulTensor_apply_eq_iff]
  intro Z
  rw [pseudoInner_koszulTensor, cov.homBundle_bilin_comm hh hsymm Z X Y]
  ring

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
variable [IsManifold I 2 M] (cov) in
/-- The converse of the Koszul formula for the difference
(`CovariantDerivative.apply_difference_eq_koszul`): if `B` is symmetric near `x` and the
difference `D = ∇' - ∇` satisfies `B(D(u, v), w) = ½((∇_u B)(v, w) + (∇_v B)(u, w) - (∇_w B)(u, v))`
at `x`, then `∇'` makes `B` parallel at `x`. Neither nondegeneracy of `B` nor a torsion condition
is used: the two Koszul terms of `(∇'_u B)(v, w)` add up to `(∇_u B)(v, w)`. -/
lemma homBundle_bilin_eq_zero_of_koszul
    (cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hB : MDiffAt (TB% B) x) (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, B y a b = B y b a)
    (hK : ∀ u v w, B x (cov'.difference cov x v u) w =
      (cov.homBundle (cov.homBundle (trivial I M ℝ)) B x u v w +
        cov.homBundle (cov.homBundle (trivial I M ℝ)) B x v u w -
        cov.homBundle (cov.homBundle (trivial I M ℝ)) B x w u v) / 2) :
    cov'.homBundle (cov'.homBundle (trivial I M ℝ)) B x = 0 := by
  ext u v w
  have h1 := hK u v w
  have h2 := hK u w v
  have h3 := cov.homBundle_bilin_comm hB hsymm u w v
  have h4 := hsymm.self_of_nhds v (cov'.difference cov x w u)
  rw [cov.homBundle_bilin_eq_sub_difference cov' hB]
  simp only [zero_apply]
  linarith

section Metric

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- The metric has no Koszul tensor for a metric connection: `δΓ = 0` for `h = g`, since `g`
is parallel. -/
lemma IsPseudoMetricCompatible.koszulTensor_pseudoInnerSL
    (hcov : cov.IsPseudoMetricCompatible) (x : M) :
    cov.koszulTensor
      (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x = 0 := by
  ext Y X
  rw [zero_apply, zero_apply, koszulTensor_apply_eq_iff]
  intro Z
  simp [hcov.homBundle_pseudoInnerSL x]

/-- The trace of `δΓ` is half the differential of the metric trace:
`tr (u ↦ δΓ(u, w)) = ½ d(tr_g h)(w)`, for a metric connection and `h` symmetric near the point,
in every signature. -/
lemma IsPseudoMetricCompatible.trace_koszulTensor (hcov : cov.IsPseudoMetricCompatible)
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hh : MDiffAt (TB% h) x) (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a)
    (w : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (cov.koszulTensor h x w).toLinearMap =
      (2 : ℝ)⁻¹ * mvfderiv I (fun y ↦ PseudoInnerProductSpace.metricTrace (h y)) x w := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  set Dh := cov.homBundle (cov.homBundle (trivial I M ℝ)) h x with hDh
  let b := Module.finBasis ℝ (TangentSpace I x)
  let c : Fin (Module.finrank ℝ (TangentSpace I x)) → TangentSpace I x := fun i ↦
    PseudoInnerProductSpace.sharpL (TangentSpace I x) (LinearMap.toContinuousLinearMap (b.coord i))
  -- The trace in the basis `b` and its metric dual basis `c`.
  rw [PseudoInnerProductSpace.trace_eq_sum_inner b, hcov.mvfderiv_metricTrace hh w,
    PseudoInnerProductSpace.metricTrace_eq_sum b]
  simp only [ContinuousLinearMap.coe_coe]
  change ∑ i, pseudoInner ℝ (c i) (cov.koszulTensor h x w (b i)) = 2⁻¹ *
    ∑ i, Dh w (b i) (c i)
  simp only [real_pseudoInner_comm _ (c _), pseudoInner_koszulTensor, ← hDh]
  -- The first and third Koszul terms cancel in the trace: the metric trace of
  -- `(a, d) ↦ (∇_a h)(w, d)` equals that of its transpose, which is `(a, d) ↦ (∇_d h)(a, w)`
  -- by symmetry of `∇h`.
  have hswap : ∑ i, Dh (b i) w (c i) = ∑ i, Dh (c i) (b i) w := by
    let T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun a ↦ Dh a w
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
    let T' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun a ↦ LinearMap.toContinuousLinearMap
            { toFun := fun d ↦ Dh d a w
              map_add' := fun _ _ ↦ by simp
              map_smul' := fun _ _ ↦ by simp }
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp }
    have hT : PseudoInnerProductSpace.metricTrace T' = PseudoInnerProductSpace.metricTrace T :=
      PseudoInnerProductSpace.metricTrace_eq_of_apply_eq fun a d ↦ by
        simp only [T, T', LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        exact cov.homBundle_bilin_comm hh hsymm d a w
    rw [PseudoInnerProductSpace.metricTrace_eq_sum b, PseudoInnerProductSpace.metricTrace_eq_sum b]
      at hT
    simpa only [T, T', LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      using hT.symm
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap]
  ring

end Metric

section Regularity

variable [T2Space M] [IsManifold I 3 M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative cov 1]

/-- Local notation for a covector field, seen as a section of `Hom(TM, ℝ)`. -/
local notation "Tη% " η => fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (η y)

/-- A `C²` symmetric tensor has a `C¹` Koszul tensor on an open set, for a `C¹` connection and
metric on a `C³` manifold: on `C²` vector fields `δΓ(X, Y) = ½ ♯(α + β - γ)` with
`α = ∇_X(h(Y, ·)) - h(∇_X Y, ·)`, `β` the same with `X`, `Y` exchanged and
`γ = d(h(X, Y)) - h(Y, ∇_· X) - h(X, ∇_· Y)`, each a `C¹` covector field. -/
lemma contMDiffOn_koszulTensor
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {U : Set M} (hU : IsOpen U)
    (hh : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) U)
    (hsymm : ∀ y ∈ U, ∀ a b, h y a b = h y b a) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) 1
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) y
        (cov.koszulTensor h y)) U := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num; infer_instance
  have hcovOn {t : Set M} (ht : IsOpen t) : ContMDiffCovariantDerivativeOn E 1 cov t :=
    cov.isCovariantDerivativeOnUniv.contMDiff_mono ContMDiffCovariantDerivative.contMDiff
      (subset_univ t) ht (by norm_num)
  refine contMDiffOn_hom_hom_section_of_apply (m := 2) hU fun s' hs' ho a ha b hb ↦ ?_
  have hcov' : ContMDiffCovariantDerivativeOn E 1 cov s' := hcovOn ho
  have hcovh' : ContMDiffCovariantDerivativeOn (E →L[ℝ] ℝ) 1
      (cov.homBundle (trivial I M ℝ)).toFun s' :=
    cov.contMDiffCovariantDerivativeOn_homBundle (trivial I M ℝ) ho (by norm_num) hcov'
      (contMDiffCovariantDerivativeOn_trivial_of_isOpen ho)
  have hh' := hh.mono hs'
  have ha1 : CMDiff[s'] 1 (T% a) := ha.of_le (by norm_num)
  have hb1 : CMDiff[s'] 1 (T% b) := hb.of_le (by norm_num)
  have hh1 : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1 (TB% h) s' :=
    hh'.of_le (by norm_num)
  -- The three covector fields of the Koszul formula.
  have hα (a b : Π y : M, TangentSpace I y) (ha : CMDiff[s'] 2 (T% a))
      (hb : CMDiff[s'] 2 (T% b)) :
      ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (Tη% fun y ↦
        cov.homBundle (trivial I M ℝ) (fun z ↦ h z (a z)) y (b y) -
          h y (cov a y (b y))) s' := by
    have hha : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (1 + 1) (Tη% fun z ↦ h z (a z)) s' := by
      rw [one_add_one_eq_two]; exact hh'.clm_bundle_apply ha
    have ha2 : CMDiff[s'] (1 + 1) (T% a) := by rw [one_add_one_eq_two]; exact ha
    exact ContMDiffOn.sub_section ((hcovh'.contMDiff hha).clm_bundle_apply (hb.of_le
      (by norm_num))) (hh1.clm_bundle_apply ((hcov'.contMDiff ha2).clm_bundle_apply
        (hb.of_le (by norm_num))))
  have hγ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (Tη% fun y ↦
      trivial I M ℝ (fun z ↦ h z (b z) (a z)) y -
        (h y (a y)).comp (cov b y) - (h y (b y)).comp (cov a y)) s' := by
    have hf : ContMDiffOn I 𝓘(ℝ) 2 (fun z ↦ h z (b z) (a z)) s' := by
      intro y hy
      have := ((hh'.clm_bundle_apply₂ hb ha) y hy)
      exact (contMDiffWithinAt_section_iff).mp this |>.congr_of_mem (fun _ _ ↦ rfl) hy
    have h1 : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
        (Tη% fun y ↦ trivial I M ℝ (fun z ↦ h z (b z) (a z)) y) s' := fun y hy ↦
      (contMDiffAt_trivial (n := 1) ((hf y hy).contMDiffAt (ho.mem_nhds hy))).contMDiffWithinAt
    have hcomp (c d : Π y : M, TangentSpace I y) (hc : CMDiff[s'] 2 (T% c))
        (hd : CMDiff[s'] 2 (T% d)) : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
          (Tη% fun y ↦ (h y (c y)).comp (cov d y)) s' :=
      contMDiffOn_hom_section_of_apply (m := 2) ho fun s'' hs'' ho'' Z hZ ↦ by
        have hd1 : CMDiff[s''] (1 + 1) (T% d) := by
          rw [one_add_one_eq_two]; exact hd.mono hs''
        exact (hh1.mono hs'').clm_bundle_apply₂ ((hc.mono hs'').of_le (by norm_num))
          (((hcovOn ho'').contMDiff hd1).clm_bundle_apply (hZ.of_le (by norm_num)))
    exact (h1.sub_section (hcomp a b ha hb)).sub_section (hcomp b a hb ha)
  -- The Koszul formula on `C²` fields.
  have hδ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) 1 (T% fun y ↦ PseudoInnerProductSpace.sharpL
      (TangentSpace I y) ((2 : ℝ)⁻¹ • ((cov.homBundle (trivial I M ℝ) (fun z ↦ h z (a z)) y (b y) -
          h y (cov a y (b y))) + (cov.homBundle (trivial I M ℝ) (fun z ↦ h z (b z)) y (a y) -
          h y (cov b y (a y))) - (trivial I M ℝ (fun z ↦ h z (b z) (a z)) y -
          (h y (a y)).comp (cov b y) - (h y (b y)).comp (cov a y))))) s' :=
    ((((hα a b ha hb).add_section (hα b a hb ha)).sub_section hγ).const_smul_section).sharpL_bundle
  refine hδ.congr fun y hy ↦ ?_
  have hyU := hs' hy
  have hy' := ho.mem_nhds hy
  have hhy : MDiffAt (TB% h) y := ((hh y hyU).contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt
    (by norm_num)
  have hay : MDiffAt (T% a) y := ((ha y hy).contMDiffAt hy').mdifferentiableAt (by norm_num)
  have hby : MDiffAt (T% b) y := ((hb y hy).contMDiffAt hy').mdifferentiableAt (by norm_num)
  have e1 := cov.homBundle_apply (cov.homBundle (trivial I M ℝ)) hhy hay (b y)
  have e2 := cov.homBundle_apply (cov.homBundle (trivial I M ℝ)) hhy hby (a y)
  have e3 (Z : TangentSpace I y) := cov.homBundle_homBundle_apply cov (trivial I M ℝ) hhy hby hay Z
  simp only [koszulTensor, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  congr 2
  rw [e1, e2]
  congr 1
  ext Z
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, e3 Z,
    sub_apply, ContinuousLinearMap.comp_apply, trivial_apply, hsymm y hyU (cov b y Z) (a y)]

/-- A tensor that is `C²` and symmetric near a point has a `C¹` Koszul tensor there: the
germ form of `contMDiffOn_koszulTensor`. -/
lemma contMDiffAt_koszulTensor
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) 1
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) y
        (cov.koszulTensor h y)) x := by
  obtain ⟨U, hUp, hU, hxU⟩ := eventually_nhds_iff.mp (hh.and hsymm)
  exact (cov.contMDiffOn_koszulTensor hU (fun y hy ↦ (hUp y hy).1.contMDiffWithinAt)
    fun y hy ↦ (hUp y hy).2).contMDiffAt (hU.mem_nhds hxU)

end Regularity

section TwoMetrics

variable [IsManifold I 2 M] [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The difference of the Levi-Civita connection from a torsion-free connection: if `∇'` is a
Levi-Civita connection of the metric `g'` of the bundle and `∇` is torsion-free at `x`, then
`∇' - ∇ = δΓ` with `δΓ(X, Y) = ½ g'^{-1}((∇_X g')(Y, ·) + (∇_Y g')(X, ·) - (∇_· g')(X, Y))`, the
derivatives of `g'` taken with `∇`. For two metrics `g`, `g'`, take `∇` the Levi-Civita connection
of `g`. -/
lemma IsPseudoLeviCivitaConnection.difference_eq_koszulTensor
    (hcov' : cov'.IsPseudoLeviCivitaConnection) {x : M} (hT : cov.torsion x = 0) :
    cov'.difference cov x = cov.koszulTensor
      (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x := by
  ext v u
  symm
  rw [koszulTensor_apply_eq_iff]
  intro w
  have h := cov.apply_difference_eq_koszul cov' (mdifferentiableAt_pseudoInnerSL x)
    (fun a b ↦ by
      rw [PseudoInnerProductSpace.pseudoInnerSL_apply, PseudoInnerProductSpace.pseudoInnerSL_apply,
        real_pseudoInner_comm b a])
    (hcov'.isPseudoMetricCompatible.homBundle_pseudoInnerSL x)
    (by rw [hcov'.torsion, hT]; rfl) u v w
  rw [PseudoInnerProductSpace.pseudoInnerSL_apply] at h
  exact h

/-- Locality of the Levi-Civita connection: if `∇'` is a Levi-Civita connection of the metric
`g'` of the bundle, and `∇` is torsion-free at `x` and parallelizes at `x` a field of forms `B` that
agrees with `g'` near `x`, then `∇' = ∇` at `x`. The Koszul tensor of `g'` for `∇`
(`IsPseudoLeviCivitaConnection.difference_eq_koszulTensor`) is built from `∇g' = ∇B = 0` at
`x`. For `∇` a Levi-Civita connection of a metric `g` equal to `g'` near `x`, take `B = g`: the
Levi-Civita connections of two metrics agree where the metrics do. -/
lemma IsPseudoLeviCivitaConnection.difference_eq_zero_of_eventuallyEq
    (hcov' : cov'.IsPseudoLeviCivitaConnection) {x : M} (hT : cov.torsion x = 0)
    {B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hB : ∀ᶠ y in 𝓝 x, B y = PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
    (hpar : cov.homBundle (cov.homBundle (trivial I M ℝ)) B x = 0) :
    cov'.difference cov x = 0 := by
  have hg := mdifferentiableAt_pseudoInnerSL (I := I) x
  have hBd : MDiffAt (TB% B) x := hg.congr_of_eventuallyEq (hB.mono fun y hy ↦ by simp only [hy])
  have hD : cov.homBundle (cov.homBundle (trivial I M ℝ))
      (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x = 0 := by
    rw [← hpar]
    exact (cov.homBundle (cov.homBundle (trivial I M ℝ))).isCovariantDerivativeOnUniv
      |>.congr_of_eventuallyEq hg hBd univ_mem (hB.mono fun y hy ↦ hy.symm)
  rw [hcov'.difference_eq_koszulTensor hT]
  ext v u
  refine PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_
  rw [pseudoInner_koszulTensor, hD]
  simp

/-- Locality of the Levi-Civita connection, on differentiable fields: under the hypotheses of
`IsPseudoLeviCivitaConnection.difference_eq_zero_of_eventuallyEq`, `∇'σ = ∇σ` at `x`. -/
lemma IsPseudoLeviCivitaConnection.apply_eq_of_eventuallyEq
    (hcov' : cov'.IsPseudoLeviCivitaConnection) {x : M} (hT : cov.torsion x = 0)
    {B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hB : ∀ᶠ y in 𝓝 x, B y = PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
    (hpar : cov.homBundle (cov.homBundle (trivial I M ℝ)) B x = 0)
    {σ : Π x : M, TangentSpace I x} (hσ : MDiffAt (T% σ) x) :
    cov' σ x = cov σ x := by
  have h := cov'.difference_apply cov hσ
  rw [hcov'.difference_eq_zero_of_eventuallyEq hT hB hpar] at h
  exact (sub_eq_zero.mp (by simpa using h.symm))

variable [T2Space M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative cov' 1]

/-- The curvature of a second metric: if `∇'` is the Levi-Civita connection of the metric `g'`
of the bundle and `∇` is a torsion-free `C¹` connection (the Levi-Civita connection of another
metric), then with `δΓ` the Koszul tensor of `g'` for `∇`,
`R'(u, v)w = R(u, v)w + (∇_u δΓ)(v, w) - (∇_v δΓ)(u, w) + δΓ(u, δΓ(v, w)) - δΓ(v, δΓ(u, w))`. -/
lemma IsPseudoLeviCivitaConnection.curvatureTensor_eq_add_koszulTensor
    (hcov' : cov'.IsPseudoLeviCivitaConnection) (hT : cov.torsion = 0) (x : M)
    (u v w : TangentSpace I x) :
    letI δΓ := cov.koszulTensor
      (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
    cov'.curvatureTensor x u v w = cov.curvatureTensor x u v w +
      (cov.homBundle (cov.homBundle cov) δΓ x u w v -
        cov.homBundle (cov.homBundle cov) δΓ x v w u) +
      (δΓ x (δΓ x w v) u - δΓ x (δΓ x w u) v) := by
  have hD : cov'.difference cov = cov.koszulTensor
      (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) :=
    funext fun y ↦ hcov'.difference_eq_koszulTensor (congrFun hT y)
  rw [cov.curvatureTensor_eq_add_difference_of_torsion_eq_zero cov' hT x u v w, hD]

/-- The Ricci tensor of a second metric: with `δΓ` as in
`IsPseudoLeviCivitaConnection.curvatureTensor_eq_add_koszulTensor`,
`Ric'(v, w) = Ric(v, w) + tr (u ↦ (∇_u δΓ)(v, w) - (∇_v δΓ)(u, w))
  + tr (u ↦ δΓ(u, δΓ(v, w)) - δΓ(v, δΓ(u, w)))`. -/
lemma IsPseudoLeviCivitaConnection.ricci_eq_add_koszulTensor
    (hcov' : cov'.IsPseudoLeviCivitaConnection) (hT : cov.torsion = 0) (x : M)
    (v w : TangentSpace I x) :
    letI δΓ := cov.koszulTensor
      (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
    cov'.ricci x v w = cov.ricci x v w +
      LinearMap.trace ℝ (TangentSpace I x)
        ({ toFun := fun u ↦ cov.homBundle (cov.homBundle cov) δΓ x u w v -
              cov.homBundle (cov.homBundle cov) δΓ x v w u
           map_add' := fun a b ↦ by simp only [map_add, add_apply]; abel
           map_smul' := fun c a ↦ by simp [smul_sub] } : TangentSpace I x →ₗ[ℝ] _) +
      LinearMap.trace ℝ (TangentSpace I x)
        ({ toFun := fun u ↦ δΓ x (δΓ x w v) u - δΓ x (δΓ x w u) v
           map_add' := fun a b ↦ by simp only [map_add, add_apply]; abel
           map_smul' := fun c a ↦ by simp [smul_sub] } : TangentSpace I x →ₗ[ℝ] _) := by
  have hD : cov'.difference cov = cov.koszulTensor
      (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) :=
    funext fun y ↦ hcov'.difference_eq_koszulTensor (congrFun hT y)
  have h := cov.ricci_eq_add_difference cov' hT x v w
  simp only [hD] at h
  exact h

end TwoMetrics

end CovariantDerivative

/-!
## B. The first variation along a family of metrics
-/

namespace PseudoRiemannian

open CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  {gs gs' : ℝ → ContMDiffPseudoRiemannianMetric I 1 E (TangentSpace I : M → Type _)} {x : M}

@[expose] public section

/-- The _first variation of the Levi-Civita connection_ along a family `gs` of `C¹` metrics, given
as data: the derivative at `s = 0` of the difference `∇ˢ - ∇⁰` at `x` of the Levi-Civita
connections `pseudoLeviCivitaConnection` of `gs s` and `gs 0`, in the slot order of
`CovariantDerivative.difference`. Where `s ↦ ∇ˢ - ∇⁰` at `x` is differentiable at `s = 0`,
`leviCivitaVariation gs x Y X = d/ds (∇ˢ_X Y - ∇⁰_X Y)` there; otherwise it is `0`, as for
`deriv`, even if some components are differentiable. Along `g + s h` it is
the Koszul tensor of `h` (Besse, 1.174(a);
`CovariantDerivative.IsPseudoLeviCivitaConnection.leviCivitaVariation_eq_koszulTensor`). -/
noncomputable def leviCivitaVariation
    (gs : ℝ → ContMDiffPseudoRiemannianMetric I 1 E (TangentSpace I : M → Type _)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  deriv (fun s ↦
    (letI := (gs s).toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M).difference
      (letI := (gs 0).toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M) x) 0

end

/-- The first variation measured against any reference connection `c`: the derivative at `0` of
`s ↦ ∇ˢ - c` at `x`, since `∇ˢ - c` and `∇ˢ - ∇⁰` differ by the constant `∇⁰ - c`. -/
lemma leviCivitaVariation_eq_deriv_difference
    (c : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    leviCivitaVariation gs x = deriv (fun s ↦
      (letI := (gs s).toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M).difference c x)
      0 := by
  have h : (fun s ↦
      (letI := (gs s).toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M).difference
        (letI := (gs 0).toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M) x) =
      fun s ↦
        (letI := (gs s).toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M).difference c x +
          c.difference (letI := (gs 0).toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M)
            x :=
    funext fun s ↦ (difference_add_difference _ _ _ x).symm
  rw [leviCivitaVariation, h]
  by_cases hd : DifferentiableAt ℝ (fun s ↦
      (letI := (gs s).toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M).difference c x) 0
  · exact ((hasDerivAt_add_const_iff' _).2 (hasFDerivAt_iff_hasDerivAt.1 hd.hasFDerivAt)).deriv'
  · rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt]
    exact fun h' ↦ hd (hasDerivAt_iff_hasFDerivAt.1 ((hasDerivAt_add_const_iff' _).1
      (hasFDerivAt_iff_hasDerivAt.1 h'.hasFDerivAt))).differentiableAt

/-- The first variation is the derivative of `s ↦ ∇ˢ - c` at `x`, for any reference
connection `c`, wherever that derivative exists. -/
lemma leviCivitaVariation_eq_of_hasDerivAt
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {D : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hD : HasDerivAt (fun s ↦
      (letI := (gs s).toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M).difference c x)
      D 0) :
    leviCivitaVariation gs x = D :=
  (leviCivitaVariation_eq_deriv_difference c).trans hD.deriv'

/-- A constant family of metrics has no variation. -/
@[simp]
lemma leviCivitaVariation_const
    (g : ContMDiffPseudoRiemannianMetric I 1 E (TangentSpace I : M → Type _)) :
    leviCivitaVariation (fun _ ↦ g) x = 0 := by
  simp [leviCivitaVariation, deriv, fderiv_const_apply]

/-- The first variation depends only on the germ of the family at `s = 0`. -/
lemma leviCivitaVariation_congr (h : gs =ᶠ[𝓝 0] gs') :
    leviCivitaVariation gs x = leviCivitaVariation gs' x := by
  rw [leviCivitaVariation_eq_deriv_difference
      (letI := (gs 0).toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M),
    leviCivitaVariation_eq_deriv_difference
      (letI := (gs 0).toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M)]
  have heq : (fun s ↦
      (letI := (gs s).toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M).difference
        (letI := (gs 0).toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M) x) =ᶠ[𝓝 0]
      fun s ↦
        (letI := (gs' s).toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M).difference
          (letI := (gs 0).toPseudoInnerProductSpace; pseudoLeviCivitaConnection I M) x := by
    filter_upwards [h] with s hs
    rw [hs]
  exact congrArg (fun L ↦ L 1) (heq.fderiv_eq (𝕜 := ℝ))

end PseudoRiemannian
