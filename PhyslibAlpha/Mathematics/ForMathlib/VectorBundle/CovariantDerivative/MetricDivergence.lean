/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricDual
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Trivial
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricTrace
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Divergence
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Gradient
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.HomTrace

/-!
# The divergence of a bilinear-form field

For a nondegenerate metric of any signature, the divergence of a field `h` of bilinear forms is
the covector `(div h)(v) = tr (z ↦ (∇_z h)(v, ·)♯)`: the induced connection on
`Hom(TM, Hom(TM, ℝ))` differentiates `h`, the inverse metric raises the last slot, and the trace
contracts it with the direction of differentiation.

## i. Overview

For a symmetric field this is O'Neill's
contraction `C(∇h)`. It is defined for every connection and needs no regularity of the metric.
For a metric connection the metric is parallel, so `div (f g) = df`, and the divergence of `h`
is the metric-free divergence of the raised tensor, `div h = div (♯ ∘ h)`.

* `CovariantDerivative.divergenceBilin`: the divergence of a field of bilinear forms.

## ii. Key results

* `CovariantDerivative.divergenceBilin_apply`: the defining trace.
* `CovariantDerivative.divergenceBilin_congr_of_eventuallyEq`: the divergence is local.
* `CovariantDerivative.divergenceBilin_smul`, `CovariantDerivative.divergenceBilin_smulRight`:
  `div (f h)(v) = f div h (v) + h(v, grad f)` and
  `div (α ⊗ β)(v) = (∇_{β♯} α)(v) + α(v) tr (∇β)♯`.
* `CovariantDerivative.IsPseudoMetricCompatible.homBundle_pseudoInnerSL`: a metric connection makes
  the metric parallel.
* `CovariantDerivative.IsPseudoMetricCompatible.divergenceBilin_eq_divergenceHom`:
  `div h = div (♯ ∘ h)` for the divergence `CovariantDerivative.divergenceHom` of `Hom(TM, TM)`.
* `CovariantDerivative.IsPseudoMetricCompatible.mvfderiv_metricTrace`: `d (tr_g h) = tr_g (∇ h)`.
* `CovariantDerivative.IsPseudoMetricCompatible.divergenceBilin_smul_pseudoInnerSL`:
  `div (f g) = df`.
* `CovariantDerivative.IsPseudoMetricCompatible.divergence_sharpL`: the divergence of a current,
  `div ((T(V, ·))♯) = (div T)(V) + tr_g T(∇V, ·)`.
* `CovariantDerivative.IsPseudoMetricCompatible.contMDiffOn_divergenceBilin`: the divergence of a
  `C²` field is `C¹` for a `C¹` metric connection of a `C²` metric.

## iii. Table of contents

- A. The divergence of a bilinear-form field

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3, p. 86 (the divergence of a symmetric `(0, 2)` tensor, after
  Definition 3.47).
-/

/-!
## A. The divergence of a bilinear-form field
-/

public section

open Bundle (TotalSpace Trivial zeroSection mdifferentiableAt_zeroSection contMDiff_pseudoInnerSL
  contMDiff_sharpL contMDiffWithinAt_section_iff)
open FiberBundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

@[expose] public section

/-- The *divergence* of a field of bilinear forms: `(div h)(v) = tr (z ↦ ((∇_z h)(v, ·))♯)`,
with the induced connection on `Hom(TM, Hom(TM, ℝ))` and the inverse metric. -/
noncomputable def divergenceBilin
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  let dh := cov.homBundle (cov.homBundle (trivial I M ℝ)) h x
  let raised := dh.toLinearMap₁₂.compr₂
    (PseudoInnerProductSpace.sharpL (TangentSpace I x)).toLinearMap
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ (TangentSpace I x)).comp raised.flip)

end

variable {cov}

/-- The divergence is the trace of the raised covariant derivative, contracted with the
direction of differentiation. -/
lemma divergenceBilin_apply
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    (v : TangentSpace I x) :
    cov.divergenceBilin h x v = LinearMap.trace ℝ (TangentSpace I x)
      { toFun := fun z ↦ PseudoInnerProductSpace.sharpL (TangentSpace I x)
          (cov.homBundle (cov.homBundle (trivial I M ℝ)) h x z v)
        map_add' := fun z z' ↦ by simp
        map_smul' := fun c z ↦ by simp } :=
  rfl

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

variable {h h' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}

lemma divergenceBilin_add (hh : MDiffAt (TB% h) x) (hh' : MDiffAt (TB% h') x) :
    cov.divergenceBilin (h + h') x = cov.divergenceBilin h x + cov.divergenceBilin h' x := by
  ext v
  have hadd := (cov.homBundle (cov.homBundle (trivial I M ℝ))).isCovariantDerivativeOnUniv.add
    hh hh'
  simp only [divergenceBilin_apply, add_apply, hadd]
  rw [← map_add]
  congr 1
  ext z
  simp

lemma divergenceBilin_const_smul (c : ℝ) (hh : MDiffAt (TB% h) x) :
    cov.divergenceBilin (c • h) x = c • cov.divergenceBilin h x := by
  ext v
  have hsmul :=
    (cov.homBundle (cov.homBundle (trivial I M ℝ))).isCovariantDerivativeOnUniv.smul_const c hh
  simp only [divergenceBilin_apply, smul_apply, hsmul, smul_eq_mul]
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext z
  simp

lemma divergenceBilin_sub (hh : MDiffAt (TB% h) x) (hh' : MDiffAt (TB% h') x) :
    cov.divergenceBilin (h - h') x = cov.divergenceBilin h x - cov.divergenceBilin h' x := by
  have hn : MDiffAt (TB% ((-1 : ℝ) • h')) x := mdifferentiableAt_const.smul_section hh'
  have heq : h - h' = h + (-1 : ℝ) • h' := by
    funext y
    ext a b
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sub_apply, add_apply, smul_apply,
      smul_eq_mul]
    ring
  rw [heq, divergenceBilin_add hh hn, divergenceBilin_const_smul (-1) hh']
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

@[simp]
lemma divergenceBilin_zero (x : M) : cov.divergenceBilin 0 x = 0 := by
  ext v
  have h0 := (cov.homBundle (cov.homBundle (trivial I M ℝ))).isCovariantDerivativeOnUniv.zero
    (x := x)
  simp only [divergenceBilin_apply, h0, zero_apply, map_zero]
  exact LinearMap.map_zero _

/-- The divergence at `x` depends only on the germ at `x` of a field differentiable at `x`. -/
lemma divergenceBilin_congr_of_eventuallyEq (hh : MDiffAt (TB% h) x)
    (hh' : MDiffAt (TB% h') x) (hhh' : ∀ᶠ y in nhds x, h y = h' y) :
    cov.divergenceBilin h x = cov.divergenceBilin h' x := by
  have hc := (cov.homBundle (cov.homBundle (trivial I M ℝ))).isCovariantDerivativeOnUniv
    |>.congr_of_eventuallyEq hh hh' Filter.univ_mem hhh'
  ext v
  simp only [divergenceBilin_apply, hc]

/-- The divergence vanishes at `x` for a differentiable field vanishing near `x`. -/
lemma divergenceBilin_eq_zero_of_eventually (hh : MDiffAt (TB% h) x)
    (h0 : ∀ᶠ y in nhds x, h y = 0) : cov.divergenceBilin h x = 0 := by
  rw [divergenceBilin_congr_of_eventuallyEq hh (mdifferentiableAt_zeroSection ℝ _) h0]
  exact divergenceBilin_zero x

/-- Local notation for a covector field, seen as a section of `Hom(TM, ℝ)`. -/
local notation "Tη% " η => fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (η y)

/-- The divergence of a function times a bilinear form:
`div (f h)(v) = f div h (v) + h(v, grad f)`. -/
lemma divergenceBilin_smul {f : M → ℝ} (hf : MDiffAt f x) (hh : MDiffAt (TB% h) x)
    (v : TangentSpace I x) :
    cov.divergenceBilin (f • h) x v =
      f x * cov.divergenceBilin h x v + h x v (PseudoRiemannian.gradient I f x) := by
  have hl := (cov.homBundle (cov.homBundle (trivial I M ℝ))).isCovariantDerivativeOnUniv.leibniz
    hh hf
  have hg : h x v (PseudoRiemannian.gradient I f x) = LinearMap.trace ℝ (TangentSpace I x)
      ((mvfderiv I f x).toLinearMap.smulRight (PseudoInnerProductSpace.sharpL _ (h x v))) := by
    rw [LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe,
      ← PseudoInnerProductSpace.pseudoInner_sharpL_right, PseudoRiemannian.inner_gradient_left]
  rw [divergenceBilin_apply, divergenceBilin_apply, hg, ← smul_eq_mul, ← map_smul, ← map_add]
  congr 1
  ext z
  simp [hl]

/-- The divergence of a tensor product of covector fields:
`div (α ⊗ β)(v) = (∇_{β♯} α)(v) + α(v) tr (∇β)♯`. -/
lemma divergenceBilin_smulRight {α β : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hα : MDiffAt (Tη% α) x) (hβ : MDiffAt (Tη% β) x) (v : TangentSpace I x) :
    cov.divergenceBilin (fun y ↦ (α y).smulRight (β y)) x v =
      cov.homBundle (trivial I M ℝ) α x (PseudoInnerProductSpace.sharpL _ (β x)) v +
        α x v * LinearMap.trace ℝ (TangentSpace I x)
          ((PseudoInnerProductSpace.sharpL (TangentSpace I x)).comp
            (cov.homBundle (trivial I M ℝ) β x)).toLinearMap := by
  have hl := cov.homBundle_smulRight (cov.homBundle (trivial I M ℝ)) hα hβ
  let L : TangentSpace I x →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ cov.homBundle (trivial I M ℝ) α x z v
      map_add' := fun z z' ↦ by simp
      map_smul' := fun c z ↦ by simp }
  have h1 : cov.homBundle (trivial I M ℝ) α x (PseudoInnerProductSpace.sharpL _ (β x)) v =
      LinearMap.trace ℝ (TangentSpace I x)
        (L.smulRight (PseudoInnerProductSpace.sharpL _ (β x))) := by
    rw [LinearMap.trace_smulRight]
    rfl
  rw [divergenceBilin_apply, h1, ← smul_eq_mul, ← map_smul, ← map_add]
  congr 1
  ext z
  simp [hl z, L]

section Metric

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

omit [FiniteDimensional ℝ E] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
/-- The metric is a differentiable section of `Hom(TM, Hom(TM, ℝ))`. -/
lemma mdifferentiableAt_pseudoInnerSL (x : M) :
    MDiffAt (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y
      (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))) x :=
  (contMDiff_pseudoInnerSL I 1 E (TangentSpace I : M → Type _) x).mdifferentiableAt one_ne_zero

/-- A metric connection makes the metric parallel: the induced derivative of the metric, as a
section of `Hom(TM, Hom(TM, ℝ))`, vanishes. -/
lemma IsPseudoMetricCompatible.homBundle_pseudoInnerSL (hcov : cov.IsPseudoMetricCompatible)
    (x : M) :
    cov.homBundle (cov.homBundle (trivial I M ℝ))
      (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x = 0 := by
  ext u v w
  have hV := mdifferentiableAt_extend I E v
  have hg := mdifferentiableAt_pseudoInnerSL (I := I) x
  have h1 := cov.homBundle_apply (cov.homBundle (trivial I M ℝ)) hg hV u
  have hη : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y
      (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y) (extend E v y))) x :=
    hV.pseudoInnerSL_bundle
  have h2 := hcov.inner_cov_sharpL hη u w
  have hfun : (fun y ↦ PseudoInnerProductSpace.sharpL (TangentSpace I y)
      (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y) (extend E v y))) =
      extend E v :=
    funext fun y ↦ PseudoInnerProductSpace.sharpL_pseudoInnerSL _
  rw [hfun] at h2
  have h3 := congrArg (fun L ↦ L w) h1
  simp only [sub_apply, extend_apply_self] at h3
  rw [zero_apply, zero_apply, zero_apply, h3, ← h2, PseudoInnerProductSpace.pseudoInnerSL_apply,
    sub_self]

omit [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
/-- The raised tensor `♯ ∘ h` of a differentiable field of bilinear forms is a differentiable
section of `End(TM)`. -/
lemma mdifferentiableAt_sharpL_comp (hh : MDiffAt (TB% h) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
      ((PseudoInnerProductSpace.sharpL (TangentSpace I y)).comp (h y))) x :=
  ((contMDiff_sharpL I 1 E (TangentSpace I : M → Type _) x).mdifferentiableAt
    one_ne_zero).clm_comp_bundle hh

/-- Raising an index commutes with a metric connection: `∇_z (♯ ∘ h) = ♯ ∘ ∇_z h`. -/
lemma IsPseudoMetricCompatible.homBundle_sharpL_comp (hcov : cov.IsPseudoMetricCompatible)
    (hh : MDiffAt (TB% h) x) (z v : TangentSpace I x) :
    cov.homBundle cov (fun y ↦ (PseudoInnerProductSpace.sharpL (TangentSpace I y)).comp (h y)) x
        z v =
      PseudoInnerProductSpace.sharpL (TangentSpace I x)
        (cov.homBundle (cov.homBundle (trivial I M ℝ)) h x z v) := by
  have hV := mdifferentiableAt_extend I E v
  have hη := hh.clm_bundle_apply hV
  have h1 := cov.homBundle_apply cov (mdifferentiableAt_sharpL_comp hh) hV z
  have h2 := cov.homBundle_apply (cov.homBundle (trivial I M ℝ)) hh hV z
  have h3 := hcov.cov_sharpL_apply hη z
  simp only [extend_apply_self] at h1 h2 h3
  rw [h1, h2]
  simp only [ContinuousLinearMap.comp_apply]
  rw [h3, map_sub]

/-- The metric trace commutes with a metric connection: `d (tr_g h)(u) = tr_g (∇_u h)` for a
field of bilinear forms differentiable at the point. -/
lemma IsPseudoMetricCompatible.mvfderiv_metricTrace (hcov : cov.IsPseudoMetricCompatible)
    (hh : MDiffAt (TB% h) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ PseudoInnerProductSpace.metricTrace (h y)) x u =
      PseudoInnerProductSpace.metricTrace
        (cov.homBundle (cov.homBundle (trivial I M ℝ)) h x u) := by
  have key := cov.mvfderiv_trace (mdifferentiableAt_sharpL_comp hh) u
  refine key.trans ?_
  rw [PseudoInnerProductSpace.metricTrace_eq_trace_sharpL]
  congr 1
  ext v
  exact hcov.homBundle_sharpL_comp hh u v

/-- For a metric connection, the divergence of a field of bilinear forms is the divergence
`divergenceHom` of the raised tensor: `div h = div (♯ ∘ h)`. -/
lemma IsPseudoMetricCompatible.divergenceBilin_eq_divergenceHom
    (hcov : cov.IsPseudoMetricCompatible)
    (hh : MDiffAt (TB% h) x) :
    cov.divergenceBilin h x = cov.divergenceHom cov
      (fun y ↦ (PseudoInnerProductSpace.sharpL (TangentSpace I y)).comp (h y)) x := by
  ext v
  rw [divergenceBilin_apply, divergenceHom_apply]
  congr 1
  ext z
  simp [hcov.homBundle_sharpL_comp hh z v]

/-- For a metric connection, the divergence of a function times the metric is its
differential. -/
lemma IsPseudoMetricCompatible.divergenceBilin_smul_pseudoInnerSL
    (hcov : cov.IsPseudoMetricCompatible)
    {f : M → ℝ} {x : M} (hf : MDiffAt f x) :
    cov.divergenceBilin
      (fun y ↦ f y • PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x =
      mvfderiv I f x := by
  have hl := (cov.homBundle (cov.homBundle (trivial I M ℝ))).isCovariantDerivativeOnUniv.leibniz
    (mdifferentiableAt_pseudoInnerSL (I := I) x) hf
  rw [hcov.homBundle_pseudoInnerSL x] at hl
  have hfun : (fun y ↦ f y • PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
    TangentSpace I y)) =
      f • fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y) := rfl
  ext v
  rw [hfun, divergenceBilin_apply]
  calc _ = LinearMap.trace ℝ (TangentSpace I x) ((mvfderiv I f x).toLinearMap.smulRight v) := by
        congr 1
        ext z
        simp only [hl]
        simp only [add_apply, smul_apply, zero_apply, smul_zero, zero_add,
          ContinuousLinearMap.smulRight_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, map_smul]
        exact congrArg (mvfderiv I f x z • ·) (PseudoInnerProductSpace.sharpL_pseudoInnerSL v)
    _ = mvfderiv I f x v := LinearMap.trace_smulRight _ _

/-- The divergence of a tensor product of lowered vector fields:
`div (X♭ ⊗ Y♭)(v) = ⟪∇_Y X, v⟫ + ⟪X, v⟫ div Y`, for a metric connection. -/
lemma IsPseudoMetricCompatible.divergenceBilin_flat_smulRight_flat
    (hcov : cov.IsPseudoMetricCompatible)
    {X Y : Π x : M, TangentSpace I x} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    cov.divergenceBilin (fun y ↦ (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (X y)).smulRight
      (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (Y y))) x v =
      pseudoInner ℝ (cov X x (Y x)) v + pseudoInner ℝ (X x) v * cov.divergence Y x := by
  have hY' : (PseudoInnerProductSpace.sharpL (TangentSpace I x)).comp
      (cov.homBundle (trivial I M ℝ) (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 :=
        ℝ) (Y y)) x) =
      cov Y x := by
    ext z
    simp [hcov.homBundle_flat hY z]
  rw [divergenceBilin_smulRight hX.pseudoInnerSL_bundle hY.pseudoInnerSL_bundle,
    hcov.homBundle_flat hX,
    PseudoInnerProductSpace.sharpL_pseudoInnerSL, PseudoInnerProductSpace.pseudoInnerSL_apply,
    PseudoInnerProductSpace.pseudoInnerSL_apply, hY']
  rfl

/-- The divergence of a current: for a metric connection, a field `T` of bilinear forms and a
vector field `V`, `div ((T(V, ·))♯) = (div T)(V) + tr_g T(∇V, ·)`, the metric trace of
`(z, w) ↦ T(∇_z V, w)`. For symmetric `T` the last term is `⟨T, ∇V♭⟩_g` with
`(∇V♭)(z, w) = ⟪∇_z V, w⟫` (`PseudoInnerProductSpace.metricInner_eq_trace_sharpL_of_symm_left`),
and it vanishes for a Killing field (`PseudoRiemannian.IsKilling.divergence_sharpL`). -/
lemma IsPseudoMetricCompatible.divergence_sharpL (hcov : cov.IsPseudoMetricCompatible)
    {V : Π x : M, TangentSpace I x} (hh : MDiffAt (TB% h) x) (hV : MDiffAt (T% V) x) :
    cov.divergence (fun y ↦ PseudoInnerProductSpace.sharpL (TangentSpace I y) (h y (V y))) x =
      cov.divergenceBilin h x (V x) +
        PseudoInnerProductSpace.metricTrace ((h x).comp (cov V x)) := by
  have hη : MDiffAt (Tη% fun y ↦ h y (V y)) x := hh.clm_bundle_apply hV
  have hl (z : TangentSpace I x) : cov.homBundle (trivial I M ℝ) (fun y ↦ h y (V y)) x z =
      cov.homBundle (cov.homBundle (trivial I M ℝ)) h x z (V x) + h x (cov V x z) := by
    rw [cov.homBundle_apply (cov.homBundle (trivial I M ℝ)) hh hV z, sub_add_cancel]
  rw [divergence_apply, hcov.cov_sharpL hη, divergenceBilin_apply,
    PseudoInnerProductSpace.metricTrace_eq_trace_sharpL, ← ContinuousLinearMap.comp_assoc,
    ← map_add]
  congr 1
  ext z
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
    LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe, hl, map_add]

/-- Conservation tested by currents. Testing the product rule on all differentiable fields
recovers every component of the divergence by extending an arbitrary tangent vector. -/
lemma IsPseudoMetricCompatible.divergenceBilin_eq_zero_iff
    (hcov : cov.IsPseudoMetricCompatible) (hh : MDiffAt (TB% h) x) :
    cov.divergenceBilin h x = 0 ↔
      ∀ V : Π y : M, TangentSpace I y, MDiffAt (T% V) x →
        cov.divergence (fun y ↦ PseudoInnerProductSpace.sharpL (TangentSpace I y) (h y (V y))) x =
          PseudoInnerProductSpace.metricTrace ((h x).comp (cov V x)) := by
  constructor
  · intro hd V hV
    rw [hcov.divergence_sharpL hh hV, hd, zero_apply, zero_add]
  · intro ht
    ext v
    have hv := mdifferentiableAt_extend I E v
    have he := ht (extend E v) hv
    rw [hcov.divergence_sharpL hh hv, extend_apply_self, add_eq_right] at he
    exact he

end Metric

section Regularity

omit [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
/-- The metric trace of a field of bilinear forms `C^n` on an open set is `C^n` there, for a
`C^n` metric. -/
lemma contMDiffOn_metricTrace {n : ℕ∞ω}
    [ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I]
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] {U : Set M}
    (hU : IsOpen U) (hh : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (TB% h) U) :
    ContMDiffOn I 𝓘(ℝ) n (fun y ↦ PseudoInnerProductSpace.metricTrace (h y)) U := by
  have hA : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
      ((PseudoInnerProductSpace.sharpL (TangentSpace I y)).comp (h y))) U :=
    contMDiffOn_hom_section_of_apply (m := n) hU fun s' hs' _ σ hσ ↦
      ((hh.mono hs').clm_bundle_apply hσ).sharpL_bundle
  exact hA.trace_bundle

variable [T2Space M] [IsManifold I 3 M]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative cov 1]

/-- The divergence of a field of bilinear forms `C²` on an open set is `C¹` there, for a `C¹`
metric connection of a `C²` metric. -/
lemma IsPseudoMetricCompatible.contMDiffOn_divergenceBilin (hcov : cov.IsPseudoMetricCompatible)
    {U : Set M} (hU : IsOpen U)
    (hh : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (Tη% cov.divergenceBilin h) U := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (1 + 1) E (TangentSpace I : M → Type _) := by
    norm_num; infer_instance
  refine contMDiffOn_hom_section_of_apply (m := 2) hU fun s' hs' ho Z hZ ↦ ?_
  have hcov' : ContMDiffCovariantDerivativeOn E 1 cov s' :=
    cov.isCovariantDerivativeOnUniv.contMDiff_mono ContMDiffCovariantDerivative.contMDiff
      (Set.subset_univ s') ho (by norm_num)
  have hZ2 : CMDiff[s'] (1 + 1) (T% Z) := by rw [one_add_one_eq_two]; exact hZ
  -- The divergence of the current `(h(Z, ·))♯`.
  have hJ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (1 + 1)
      (T% fun y ↦ PseudoInnerProductSpace.sharpL (TangentSpace I y) (h y (Z y))) s' := by
    rw [one_add_one_eq_two]; exact ((hh.mono hs').clm_bundle_apply hZ).sharpL_bundle
  have h1 : ContMDiffOn I 𝓘(ℝ) 1 (cov.divergence fun y ↦
      PseudoInnerProductSpace.sharpL (TangentSpace I y) (h y (Z y))) s' := fun y hy ↦
    (cov.contMDiffAt_divergence (n := 1) ((hJ y hy).contMDiffAt (ho.mem_nhds hy))
      (by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))).contMDiffWithinAt
  -- The term `tr_g h(∇Z, ·)` is the trace of `♯ ∘ h ∘ ∇Z`.
  have hB : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1 (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
      ((PseudoInnerProductSpace.sharpL (TangentSpace I y)).comp ((h y).comp (cov Z y)))) s' := by
    refine contMDiffOn_hom_section_of_apply (m := 2) ho fun s'' hs'' ho'' a ha ↦ ?_
    have hca : ContMDiffOn I (I.prod 𝓘(ℝ, E)) 1 (T% fun y ↦ cov Z y (a y)) s'' :=
      ((hcov'.contMDiff hZ2).mono hs'').clm_bundle_apply (ha.of_le (by norm_num))
    exact (((hh.mono (hs''.trans hs')).of_le (by norm_num)).clm_bundle_apply
      hca).sharpL_bundle
  have h2 := hB.trace_bundle
  have hfun : ContMDiffOn I 𝓘(ℝ) 1 (fun y ↦ cov.divergenceBilin h y (Z y)) s' := by
    refine (h1.sub h2).congr fun y hy ↦ ?_
    have hy' := ho.mem_nhds hy
    have hhy : MDiffAt (TB% h) y :=
      ((hh y (hs' hy)).contMDiffAt (hU.mem_nhds (hs' hy))).mdifferentiableAt (by norm_num)
    have hZy : MDiffAt (T% Z) y := ((hZ y hy).contMDiffAt hy').mdifferentiableAt (by norm_num)
    rw [hcov.divergence_sharpL hhy hZy, PseudoInnerProductSpace.metricTrace_eq_trace_sharpL]
    simp
  exact fun y hy ↦ contMDiffWithinAt_section_iff.mpr ((hfun y hy).congr_of_mem (fun _ _ ↦ rfl) hy)

end Regularity

end CovariantDerivative
