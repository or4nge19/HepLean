/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Local
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Trace
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hom

/-!
# Divergence

The divergence of a tensor with a `TM` slot contracts the derivative slot of its covariant
derivative with that slot; no metric, orientation, volume form or torsion condition enters.

## i. Overview

For a vector field `X` it is the trace of `∇X`. For a section `A` of `Hom(V, TM)`, given a
connection on `V`, it is the covector `(div A)(v) = tr (z ↦ (∇_z A) v)` on `V`, for the induced
connection on `Hom(V, TM)`; endomorphism fields and raised bilinear forms
(`CovariantDerivative.IsPseudoMetricCompatible.divergenceBilin_eq_divergenceHom`) are cases. A
vector field is the case `V = 𝕜`, and evaluation obeys `div (A σ) = (div A)(σ) + tr (A ∘ ∇σ)`.

* `CovariantDerivative.divergence`: `div X = tr (∇X)`.
* `CovariantDerivative.divergenceHom`: `(div A)(v) = tr (z ↦ (∇_z A) v)` for `A : Hom(V, TM)`.

**Implementation notes**

The trace is `LinearMap.trace`, which is `0` on an infinite-dimensional space; the Leibniz rule
`CovariantDerivative.divergence_smul` assumes `[FiniteDimensional 𝕜 E]`.

## ii. Key results

* `CovariantDerivative.divergence_add`, `CovariantDerivative.divergence_smul`: linearity and the
  Leibniz rule.
* `CovariantDerivative.divergenceHom_add`, `CovariantDerivative.divergenceHom_smul`: the same for
  `CovariantDerivative.divergenceHom`.
* `CovariantDerivative.divergence_clm_apply`: `div (A σ) = (div A)(σ) + tr (A ∘ ∇σ)`.
* `CovariantDerivative.divergenceHom_toSpanSingleton`: a vector field is the case `V = 𝕜`.
* `CovariantDerivative.contMDiff_divergence`: a `C^{n+1}` vector field has a `C^n` divergence.

## iii. Table of contents

- A. Divergence
- B. The divergence of a `TM`-valued tensor

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3, p. 86 (the divergence, after Definition 3.47).
-/

/-!
## A. Divergence
-/

open Bundle NormedSpace Filter
open scoped Manifold ContDiff Topology

public noncomputable section

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The trace of the covariant derivative of a vector field. -/
@[expose] def divergence (X : (x : M) → TangentSpace I x) (x : M) : 𝕜 :=
  LinearMap.trace 𝕜 (TangentSpace I x) (cov X x).toLinearMap

lemma divergence_apply (X : (x : M) → TangentSpace I x) (x : M) :
    cov.divergence X x = LinearMap.trace 𝕜 (TangentSpace I x) (cov X x).toLinearMap :=
  rfl

variable {X Y : (x : M) → TangentSpace I x} {x : M}

lemma divergence_add (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.divergence (X + Y) x = cov.divergence X x + cov.divergence Y x := by
  simp only [divergence, cov.isCovariantDerivativeOnUniv.add hX hY,
    ContinuousLinearMap.toLinearMap_add, map_add]

lemma divergence_const_smul (c : 𝕜) (hX : MDiffAt (T% X) x) :
    cov.divergence (c • X) x = c • cov.divergence X x := by
  simp only [divergence, cov.isCovariantDerivativeOnUniv.smul_const c hX,
    ContinuousLinearMap.toLinearMap_smul, map_smul]

lemma divergence_neg (hX : MDiffAt (T% X) x) :
    cov.divergence (-X) x = -cov.divergence X x := by
  simpa using cov.divergence_const_smul (-1) hX

lemma divergence_sub (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.divergence (X - Y) x = cov.divergence X x - cov.divergence Y x := by
  rw [sub_eq_add_neg, cov.divergence_add hX (mdifferentiableAt_neg_section hY),
    cov.divergence_neg hY, sub_eq_add_neg]


@[simp] lemma divergence_zero : cov.divergence 0 = 0 := by
  funext x
  simp [divergence]

/-- The divergence at `x` depends only on the germ at `x` of a vector field differentiable
at `x`. -/
lemma divergence_congr_of_eventuallyEq (hX : MDiffAt (T% X) x)
    (hY : MDiffAt (T% Y) x) (hXY : X =ᶠ[𝓝 x] Y) :
    cov.divergence X x = cov.divergence Y x := by
  unfold divergence
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hX hY Filter.univ_mem hXY]

/-- A field that vanishes near a point has zero divergence there. Differentiability
at that point follows from agreement with the zero section. -/
lemma divergence_eq_zero_of_eventuallyEq_zero (h : X =ᶠ[𝓝 x] 0) : cov.divergence X x = 0 := by
  have hd : MDiffAt (T% X) x := by
    refine (mdifferentiableAt_zeroSection 𝕜 (TangentSpace I : M → Type _)).congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy
    rw [hy]
    rfl
  rw [cov.divergence_congr_of_eventuallyEq hd (mdifferentiableAt_zeroSection 𝕜 _) h]
  exact congrFun cov.divergence_zero x

variable [FiniteDimensional 𝕜 E]

/-- The Leibniz rule `div (f X) = f div X + df (X)`. -/
lemma divergence_smul (hX : MDiffAt (T% X) x) {f : M → 𝕜}
    (hf : MDiffAt f x) :
    cov.divergence (f • X) x = f x * cov.divergence X x + mvfderiv I f x (X x) := by
  simp only [divergence, cov.isCovariantDerivativeOnUniv.leibniz hX hf,
    ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul, map_smul,
    smul_eq_mul]
  congr 1
  exact LinearMap.trace_smulRight (mvfderiv I f x).toLinearMap (X x)

variable [CompleteSpace 𝕜] {n : ℕ∞ω}

/-- A vector field `C^{n+1}` on `s` has a `C^n` divergence on `s` for a connection `C^n` on `s`. -/
lemma contMDiffOn_divergence {s : Set M}
    (hcov : ContMDiffCovariantDerivativeOn E n cov.toFun s)
    (hX : CMDiff[s] (n + 1) (T% X)) :
    ContMDiffOn I 𝓘(𝕜) n (cov.divergence X) s :=
  (hcov.contMDiff hX).trace_bundle

/-- A `C^(n+1)` vector field has `C^n` divergence for a `C^n` connection. -/
lemma contMDiff_divergence [hcov : ContMDiffCovariantDerivative cov n]
    (hX : CMDiff (n + 1) (T% X)) : ContMDiff I 𝓘(𝕜) n (cov.divergence X) := by
  rw [← contMDiffOn_univ]
  exact cov.contMDiffOn_divergence hcov.contMDiff hX.contMDiffOn

/-!
## B. The divergence of a `TM`-valued tensor
-/

section Hom

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
  (covV : CovariantDerivative I F V)

/-- The *divergence* of a section `A` of `Hom(V, TM)`: the covector
`(div A)(v) = tr (z ↦ (∇_z A) v)` on `V`, for the connection induced on `Hom(V, TM)` by `covV` on
`V` and `cov` on `TM`. -/
@[expose] def divergenceHom (A : Π x : M, V x →L[𝕜] TangentSpace I x) (x : M) :
    V x →L[𝕜] 𝕜 :=
  haveI : FiniteDimensional 𝕜 (V x) := VectorBundle.finiteDimensional 𝕜 F V x
  haveI : T2Space (V x) := ((trivializationAt F V x).continuousLinearEquivAt 𝕜 x
    (FiberBundle.mem_baseSet_trivializationAt F V x)).toHomeomorph.isEmbedding.t2Space
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.trace 𝕜 (TangentSpace I x)
        { toFun := fun z ↦ (covV.homBundle cov) A x z v
          map_add' := fun z z' ↦ by simp
          map_smul' := fun c z ↦ by simp }
      map_add' := fun v v' ↦ by
        rw [← map_add]
        congr 1
        ext z
        simp
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← smul_eq_mul, ← map_smul]
        congr 1
        ext z
        simp }

omit [FiniteDimensional 𝕜 E] in
lemma divergenceHom_apply (A : Π x : M, V x →L[𝕜] TangentSpace I x) (x : M) (v : V x) :
    cov.divergenceHom covV A x v = LinearMap.trace 𝕜 (TangentSpace I x)
      { toFun := fun z ↦ (covV.homBundle cov) A x z v
        map_add' := fun z z' ↦ by simp
        map_smul' := fun c z ↦ by simp } :=
  rfl

variable {cov covV} {A B : Π x : M, V x →L[𝕜] TangentSpace I x} {x : M}

/-- Local notation for a section of `Hom(V, TM)`. -/
local notation "TA% " A => fun y ↦ TotalSpace.mk' (F →L[𝕜] E)
  (E := fun y ↦ V y →L[𝕜] TangentSpace I y) y (A y)

omit [FiniteDimensional 𝕜 E] in
lemma divergenceHom_add (hA : MDiffAt (TA% A) x) (hB : MDiffAt (TA% B) x) :
    cov.divergenceHom covV (A + B) x = cov.divergenceHom covV A x + cov.divergenceHom covV B x := by
  ext v
  rw [add_apply, divergenceHom_apply, divergenceHom_apply, divergenceHom_apply, ← map_add]
  congr 1
  ext z
  simp [(covV.homBundle cov).isCovariantDerivativeOnUniv.add hA hB]

omit [FiniteDimensional 𝕜 E] in
lemma divergenceHom_const_smul (c : 𝕜) (hA : MDiffAt (TA% A) x) :
    cov.divergenceHom covV (c • A) x = c • cov.divergenceHom covV A x := by
  ext v
  rw [smul_apply, divergenceHom_apply, divergenceHom_apply, ← map_smul]
  congr 1
  ext z
  simp [(covV.homBundle cov).isCovariantDerivativeOnUniv.smul_const c hA]

omit [FiniteDimensional 𝕜 E] in
lemma divergenceHom_neg (hA : MDiffAt (TA% A) x) :
    cov.divergenceHom covV (-A) x = -cov.divergenceHom covV A x := by
  ext v
  have h := DFunLike.congr_fun (cov.divergenceHom_const_smul (covV := covV) (-1) hA) v
  rw [smul_apply] at h
  simpa using h

omit [FiniteDimensional 𝕜 E] in
lemma divergenceHom_sub (hA : MDiffAt (TA% A) x) (hB : MDiffAt (TA% B) x) :
    cov.divergenceHom covV (A - B) x = cov.divergenceHom covV A x - cov.divergenceHom covV B x := by
  rw [sub_eq_add_neg, divergenceHom_add hA (mdifferentiableAt_neg_section hB),
    divergenceHom_neg hB, sub_eq_add_neg]

/-- The Leibniz rule `div (f A)(v) = f div A (v) + df (A v)`. -/
lemma divergenceHom_smul {f : M → 𝕜} (hf : MDiffAt f x) (hA : MDiffAt (TA% A) x) (v : V x) :
    cov.divergenceHom covV (f • A) x v =
      f x * cov.divergenceHom covV A x v + mvfderiv I f x (A x v) := by
  have hl := (covV.homBundle cov).isCovariantDerivativeOnUniv.leibniz hA hf
  have hg : mvfderiv I f x (A x v) = LinearMap.trace 𝕜 (TangentSpace I x)
      ((mvfderiv I f x).toLinearMap.smulRight (A x v)) :=
    (LinearMap.trace_smulRight _ _).symm
  rw [divergenceHom_apply, divergenceHom_apply, hg, ← smul_eq_mul, ← map_smul, ← map_add]
  congr 1
  ext z
  simp [hl]

omit [FiniteDimensional 𝕜 E] in
/-- The Leibniz rule for evaluation, `div (A σ) = (div A)(σ) + tr (A ∘ ∇σ)`, for sections `A` of
`Hom(V, TM)` and `σ` of `V` differentiable at the point. -/
lemma divergence_clm_apply (hA : MDiffAt (TA% A) x) {σ : Π x : M, V x}
    (hσ : MDiffAt (T% σ) x) :
    cov.divergence (fun y ↦ A y (σ y)) x = cov.divergenceHom covV A x (σ x) +
      LinearMap.trace 𝕜 (TangentSpace I x) ((A x).comp (covV σ x)).toLinearMap := by
  rw [divergence_apply, divergenceHom_apply, ← map_add]
  congr 1
  ext z
  simp [covV.homBundle_apply cov hA hσ z]

omit [FiniteDimensional 𝕜 E] in
/-- A vector field `X` is the section `c ↦ c • X` of `Hom(𝕜, TM)`, whose divergence at `1` is
`div X`. -/
lemma divergenceHom_toSpanSingleton {X : Π x : M, TangentSpace I x} (hX : MDiffAt (T% X) x) :
    cov.divergenceHom (trivial I M 𝕜) (fun y ↦ ContinuousLinearMap.toSpanSingleton 𝕜 (X y)) x 1 =
      cov.divergence X x := by
  have hid : MDifferentiableAt I (I.prod 𝓘(𝕜, 𝕜 →L[𝕜] 𝕜)) (fun y ↦ TotalSpace.mk' (𝕜 →L[𝕜] 𝕜)
      (E := fun y ↦ Bundle.Trivial M 𝕜 y →L[𝕜] 𝕜) y (ContinuousLinearMap.id 𝕜 𝕜)) x :=
    Bundle.mdifferentiableAt_id_section I 𝕜 (Bundle.Trivial M 𝕜) x
  have hA := MDifferentiableAt.smulRight_bundle (V₁ := Bundle.Trivial M 𝕜) hid hX
  simp only [ContinuousLinearMap.smulRight_id] at hA
  have key := divergence_clm_apply (cov := cov) (covV := trivial I M 𝕜) hA
    (σ := fun _ ↦ (1 : 𝕜)) ((mdifferentiableAt_section I _).2 mdifferentiableAt_const)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, trivial_const] at key
  rw [key]
  simp

end Hom

end CovariantDerivative

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  {n : ℕ∞ω} [IsManifold I (n + 1) M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [hcov : ContMDiffCovariantDerivative cov n] {X : (x : M) → TangentSpace I x}

/-- A vector field `C^{n+1}` on an open set has a `C^n` divergence there, for a `C^n`
connection. -/
lemma contMDiffOn_divergence_of_isOpen {s : Set M} (hs : IsOpen s)
    (hX : CMDiff[s] (n + 1) (T% X)) (hn : n + 1 ≤ ∞) :
    ContMDiffOn I 𝓘(ℝ) n (cov.divergence X) s :=
  cov.contMDiffOn_divergence
    (cov.isCovariantDerivativeOnUniv.contMDiff_mono hcov.contMDiff
      (Set.subset_univ s) hs hn) hX

/-- A vector field `C^{n+1}` at `x`, with `n` finite, has a divergence `C^n` at `x`, for a `C^n`
connection. -/
lemma contMDiffAt_divergence [ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I]
    {x : M} (hX : CMDiffAt (n + 1) (T% X) x) (hn : n + 1 < ∞) :
    ContMDiffAt I 𝓘(ℝ) n (cov.divergence X) x :=
  (cov.contMDiffAt hX hn).trace_bundle

end CovariantDerivative
