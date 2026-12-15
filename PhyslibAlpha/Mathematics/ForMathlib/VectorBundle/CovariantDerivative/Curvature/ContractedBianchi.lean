/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.SecondBianchi
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Scalar
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Metric
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.HomTrace
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricDivergence
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IsManifold.Basic

/-!
# The contracted Bianchi identities

The second Bianchi identity is contracted twice.

## i. Overview

The first contraction needs no metric: the
trace commutes with the induced connection on `End(TM)`, so `∇Ric` is the contraction of `∇R`,
and a torsion-free connection satisfies `tr (z ↦ (∇_z R)(v, u) w) = (∇_v Ric)(u, w) -
(∇_u Ric)(v, w)`. The second contraction uses the inverse metric of a metric connection, for
which `∇R` is skew. The result is `d scal = 2 div Ric`, so `Ric - (scal / 2) g` is
divergence-free. Every signature is allowed.

The objects are `CovariantDerivative.curvatureTensor`, `CovariantDerivative.ricci`,
`CovariantDerivative.scalarCurvature`, the induced Hom connections and
`CovariantDerivative.divergenceBilin`. The traces are evaluated in a basis paired with its metric
dual basis, so the double contraction is a swap of finite sums.

**Implementation notes**

The base is a `C⁴` manifold, so that the tangent frames are `C³` and the curvature of a `C²`
connection is a `C¹` section; the `C³` tangent bundle and the `C¹` class of the connection are
instances (`TangentBundle.instContMDiffVectorBundleThree`,
`CovariantDerivative.ContMDiffCovariantDerivative.instOfTwo`). The metric statements use a `C²`
metric, for the skewness of curvature. O'Neill proves `dS = 2 div Ric` for the Levi-Civita
connection of a smooth metric; here any torsion-free metric connection of class `C²` on a `C⁴`
manifold with corners, with a `C²` metric of any signature, suffices.

## ii. Key results

* `CovariantDerivative.contMDiffOn_curvatureTensor_flip`: the endomorphism `z ↦ R(z, σ)τ` is
  `C¹` for `C²` fields.
* `CovariantDerivative.contMDiff_ricci`: Ricci of a `C²` connection is a `C¹` section.
* `CovariantDerivative.homBundle_ricci_apply_of_contMDiffOn`,
  `CovariantDerivative.homBundle_ricci_apply`: `(∇_a Ric)(c, d) = tr (z ↦ (∇_a R)(z, c) d)`.
* `CovariantDerivative.trace_homBundle_curvatureTensor`: the once-contracted second Bianchi
  identity, without a metric.
* `CovariantDerivative.IsPseudoMetricCompatible.inner_homBundle_curvatureTensor`: `∇R` is skew.
* `CovariantDerivative.mdifferentiableAt_sharpL_comp_ricci`,
  `CovariantDerivative.IsPseudoMetricCompatible.homBundle_sharpL_comp_ricci`: raising an index of
  Ricci commutes with `∇`.
* `CovariantDerivative.IsPseudoMetricCompatible.mvfderiv_scalarCurvature`: `d scal = 2 div Ric`.
* `CovariantDerivative.mdifferentiableAt_scalarCurvature`: scalar curvature is differentiable.
* `CovariantDerivative.IsPseudoMetricCompatible.divergenceBilin_ricci_sub_scalarCurvature_smul`:
  `div (Ric - (scal / 2) g) = 0`.

## iii. Table of contents

- A. The contracted Bianchi identities

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983): Proposition 3.37 and Corollary 3.54 (`dS = 2 div Ric`), Lemma 12.2 (the
  divergence of the Einstein tensor).
-/

/-!
## A. The contracted Bianchi identities
-/

public section

open Bundle FiberBundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 2]

/-- An endomorphism field `A` with `A y z = R(z, σ y) τ y` is `C¹` on an open set where the two
sections are `C²`. -/
lemma contMDiffOn_curvatureTensor_flip {s : Set M} (hs : IsOpen s)
    {σ τ : Π x : M, TangentSpace I x} (hσ : CMDiff[s] 2 (T% σ)) (hτ : CMDiff[s] 2 (T% τ))
    {A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : ∀ y z, A y z = cov.curvatureTensor y z (σ y) (τ y)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y (A y)) s := by
  refine contMDiffOn_hom_section_of_apply (m := 2) hs fun s' hs's hs' ρ hρ ↦ ?_
  have h := ((cov.contMDiffOn_curvatureTensor_apply hs' hρ).clm_bundle_apply
      ((hσ.mono hs's).of_le (by norm_num))).clm_bundle_apply
        ((hτ.mono hs's).of_le (by norm_num))
  refine h.congr fun y _ ↦ ?_
  simp only [hA]

/-- Ricci curvature of a `C²` connection is a `C¹` section of `Hom(TM, Hom(TM, ℝ))`. -/
lemma contMDiff_ricci :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (cov.ricci x)) := by
  rw [← contMDiffOn_univ]
  refine contMDiffOn_hom_section_of_apply (m := 2) isOpen_univ fun s _ hs σ hσ ↦ ?_
  refine contMDiffOn_hom_section_of_apply (m := 2) hs fun s' hs's hs' τ hτ ↦ ?_
  have hflip := cov.contMDiffOn_curvatureTensor_flip hs' (hσ.mono hs's) hτ
    (A := fun y ↦ LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ cov.curvatureTensor y z (σ y) (τ y)
        map_add' := fun a b ↦ by simp
        map_smul' := fun a b ↦ by simp }) fun _ _ ↦ rfl
  have htr := hflip.trace_bundle
  have hf : ContMDiffOn I 𝓘(ℝ) 1 (fun y ↦ cov.ricci y (σ y) (τ y)) s' :=
    htr.congr fun y _ ↦ ricci_apply ..
  intro y hy
  exact contMDiffWithinAt_section_iff.2 (hf y hy)

/-- The contraction formula for `∇Ric` on vector fields that are `C²` near the point, read
through any endomorphism field `A y z = R(z, C y) D y`. -/
lemma homBundle_ricci_apply_of_contMDiffOn {C D : Π x : M, TangentSpace I x} {t : Set M}
    (ht : IsOpen t) {x : M} (hxt : x ∈ t) (hC : CMDiff[t] 2 (T% C)) (hD : CMDiff[t] 2 (T% D))
    {A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hAdef : ∀ y z, A y z = cov.curvatureTensor y z (C y) (D y)) (a : TangentSpace I x) :
    cov.homBundle (cov.homBundle (trivial I M ℝ)) cov.ricci x a (C x) (D x) =
      LinearMap.trace ℝ (TangentSpace I x)
        { toFun := fun z ↦
            cov.homBundle (cov.homBundle (cov.homBundle cov)) cov.curvatureTensor x a z (C x)
              (D x)
          map_add' := fun z z' ↦ by simp
          map_smul' := fun r z ↦ by simp } := by
  have hCx : MDiffAt (T% C) x :=
    (hC.contMDiffAt (ht.mem_nhds hxt)).mdifferentiableAt two_ne_zero
  have hDx : MDiffAt (T% D) x :=
    (hD.contMDiffAt (ht.mem_nhds hxt)).mdifferentiableAt two_ne_zero
  have hA := ((cov.contMDiffOn_curvatureTensor_flip ht hC hD hAdef).contMDiffAt
    (ht.mem_nhds hxt)).mdifferentiableAt one_ne_zero
  have hRic := (cov.contMDiff_ricci x).mdifferentiableAt one_ne_zero
  have h1 := cov.homBundle_apply (cov.homBundle (trivial I M ℝ)) hRic hCx a
  have h2 := cov.homBundle_apply (trivial I M ℝ) (hRic.clm_bundle_apply hCx) hDx a
  have h3 := cov.mvfderiv_trace hA a
  have h4 : ((cov.homBundle cov) A x a).toLinearMap =
      { toFun := fun z ↦
          cov.homBundle (cov.homBundle (cov.homBundle cov)) cov.curvatureTensor x a z (C x) (D x)
        map_add' := fun z z' ↦ by simp
        map_smul' := fun r z ↦ by simp } +
      (({ toFun := fun z ↦ cov.curvatureTensor x z (cov C x a) (D x)
          map_add' := fun z z' ↦ by simp
          map_smul' := fun r z ↦ by simp } : TangentSpace I x →ₗ[ℝ] TangentSpace I x) +
        { toFun := fun z ↦ cov.curvatureTensor x z (C x) (cov D x a)
          map_add' := fun z z' ↦ by simp
          map_smul' := fun r z ↦ by simp }) := by
    ext z
    have hZ := mdifferentiableAt_extend I E z
    have e1 := cov.homBundle_apply cov hA hZ a
    have e2 := homBundle_curvatureTensor_apply cov cov hZ hCx hDx a
    simp only [extend_apply_self, hAdef] at e1 e2
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe]
    rw [e1, e2]
    abel
  have hfun : (fun y ↦ cov.ricci y (C y) (D y)) =
      fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap := by
    funext y
    rw [ricci_apply]
    exact congrArg _ (LinearMap.ext fun z ↦ (hAdef y z).symm)
  have hadd (P Q R : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
      LinearMap.trace ℝ (TangentSpace I x) (P + (Q + R)) =
        LinearMap.trace ℝ (TangentSpace I x) P + (LinearMap.trace ℝ (TangentSpace I x) Q +
          LinearMap.trace ℝ (TangentSpace I x) R) := by
    rw [map_add, map_add]
  have hr1 := cov.ricci_apply x (cov C x a) (D x)
  have hr2 := cov.ricci_apply x (C x) (cov D x a)
  rw [h1, sub_apply, h2, trivial_apply, hfun, h3, h4, hadd]
  have key (t₀ t₁ t₂ r₁ r₂ : ℝ) (e₁ : r₁ = t₁) (e₂ : r₂ = t₂) :
      t₀ + (t₁ + t₂) - r₂ - r₁ = t₀ := by
    subst e₁ e₂
    ring
  exact key _ _ _ _ _ hr1 hr2

/-- The derivative of Ricci is the contraction of the derivative of curvature:
`(∇_a Ric)(c, d) = tr (z ↦ (∇_a R)(z, c) d)`. The trace commutes with the induced
connection, so no metric is needed. -/
lemma homBundle_ricci_apply (x : M) (a c d : TangentSpace I x) :
    cov.homBundle (cov.homBundle (trivial I M ℝ)) cov.ricci x a c d =
      LinearMap.trace ℝ (TangentSpace I x)
        { toFun := fun z ↦
            cov.homBundle (cov.homBundle (cov.homBundle cov)) cov.curvatureTensor x a z c d
          map_add' := fun z z' ↦ by simp
          map_smul' := fun r z ↦ by simp } := by
  obtain ⟨sc, hsc, hC⟩ := exists_contMDiffOn_extend (k := 2) I E c
  obtain ⟨sd, hsd, hD⟩ := exists_contMDiffOn_extend (k := 2) I E d
  have key := cov.homBundle_ricci_apply_of_contMDiffOn isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem hsc hsd))
    (hC.mono (interior_subset.trans inter_subset_left))
    (hD.mono (interior_subset.trans inter_subset_right))
    (A := fun y ↦ LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ cov.curvatureTensor y z (extend E c y) (extend E d y)
        map_add' := fun a b ↦ by simp
        map_smul' := fun a b ↦ by simp })
    (fun _ _ ↦ by simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk]) a
  simpa only [extend_apply_self] using key

/-- **The once-contracted second Bianchi identity**, for any torsion-free connection:
`tr (z ↦ (∇_z R)(v, u) w) = (∇_v Ric)(u, w) - (∇_u Ric)(v, w)`. No metric is involved. -/
lemma trace_homBundle_curvatureTensor (ht : cov.torsion = 0) (x : M)
    (u v w : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x)
        { toFun := fun z ↦
            cov.homBundle (cov.homBundle (cov.homBundle cov)) cov.curvatureTensor x z v u w
          map_add' := fun z z' ↦ by simp
          map_smul' := fun r z ↦ by simp } =
      cov.homBundle (cov.homBundle (trivial I M ℝ)) cov.ricci x v u w -
        cov.homBundle (cov.homBundle (trivial I M ℝ)) cov.ricci x u v w := by
  rw [homBundle_ricci_apply, homBundle_ricci_apply]
  have hsum (P Q R : TangentSpace I x →ₗ[ℝ] TangentSpace I x) (h : P - Q + R = 0) :
      LinearMap.trace ℝ (TangentSpace I x) P =
        LinearMap.trace ℝ (TangentSpace I x) Q - LinearMap.trace ℝ (TangentSpace I x) R := by
    have := congrArg (LinearMap.trace ℝ (TangentSpace I x)) h
    rw [map_add, map_sub, map_zero] at this
    linarith
  apply hsum
  ext z
  have hB := congrArg (fun L ↦ L w) (curvatureTensor_secondBianchi cov cov ht x z v u)
  have hS := congrArg (fun L ↦ L w) (homBundle_curvatureTensor_swap cov cov x v u z)
  simp only [add_apply, zero_apply, neg_apply] at hB hS
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.zero_apply]
  rw [hS] at hB
  rw [← hB]
  abel

section Metric

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

variable {cov}

/-- `∇R` is skew for the metric in its endomorphism slot, for a metric connection: the
skewness of `R` is differentiated with the parallel metric. Every signature is allowed. -/
lemma IsPseudoMetricCompatible.inner_homBundle_curvatureTensor
    (hcov : cov.IsPseudoMetricCompatible)
    (x : M) (z a b c d : TangentSpace I x) :
    pseudoInner ℝ (cov.homBundle (cov.homBundle (cov.homBundle cov)) cov.curvatureTensor x z a b c)
      d =
      -pseudoInner ℝ c
        (cov.homBundle (cov.homBundle (cov.homBundle cov)) cov.curvatureTensor x z a b d) := by
  have hA := mdifferentiableAt_extend I E a
  have hB := mdifferentiableAt_extend I E b
  have hC := mdifferentiableAt_extend I E c
  have hD := mdifferentiableAt_extend I E d
  have hP := cov.mdifferentiableAt_curvatureTensor_apply hA hB hC
  have hQ := cov.mdifferentiableAt_curvatureTensor_apply hA hB hD
  have e₁ := homBundle_curvatureTensor_apply cov cov hA hB hC z
  have e₂ := homBundle_curvatureTensor_apply cov cov hA hB hD z
  have d₁ := hcov.mvfderiv_inner_eq (extend E z) hP hD
  have d₂ := hcov.mvfderiv_inner_eq (extend E z) hC hQ
  have hneg : (fun y ↦ pseudoInner ℝ (cov.curvatureTensor y (extend E a y) (extend E b y)
      (extend E c y)) (extend E d y)) = -fun y ↦ pseudoInner ℝ (extend E c y)
        (cov.curvatureTensor y (extend E a y) (extend E b y) (extend E d y)) := by
    funext y
    exact hcov.inner_curvatureTensor y _ _ _ _
  rw [hneg, mvfderiv_neg] at d₁
  simp only [extend_apply_self] at e₁ e₂ d₁ d₂
  have s₁ := hcov.inner_curvatureTensor x (cov (extend E a) x z) b c d
  have s₂ := hcov.inner_curvatureTensor x a (cov (extend E b) x z) c d
  have s₃ := hcov.inner_curvatureTensor x a b (cov (extend E c) x z) d
  have s₄ := hcov.inner_curvatureTensor x a b c (cov (extend E d) x z)
  rw [e₁, e₂]
  simp only [pseudoInner_sub_left, pseudoInner_sub_right]
  simp only [neg_apply] at d₁
  linarith

/-- The Ricci endomorphism `Ric♯ = ♯ ∘ Ric` is a differentiable section of `End(TM)`. -/
lemma mdifferentiableAt_sharpL_comp_ricci (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
      ((PseudoInnerProductSpace.sharpL (TangentSpace I y)).comp (cov.ricci y))) x :=
  mdifferentiableAt_sharpL_comp ((cov.contMDiff_ricci x).mdifferentiableAt one_ne_zero)

/-- Raising an index commutes with differentiating Ricci, for a metric connection. -/
lemma IsPseudoMetricCompatible.homBundle_sharpL_comp_ricci
    (hcov : cov.IsPseudoMetricCompatible) (x : M)
    (u v : TangentSpace I x) :
    (cov.homBundle cov) (fun y ↦ (PseudoInnerProductSpace.sharpL (TangentSpace I y)).comp
      (cov.ricci y)) x u v =
      PseudoInnerProductSpace.sharpL (TangentSpace I x)
        (cov.homBundle (cov.homBundle (trivial I M ℝ)) cov.ricci x u v) :=
  hcov.homBundle_sharpL_comp ((cov.contMDiff_ricci x).mdifferentiableAt one_ne_zero) u v

/-- **The contracted Bianchi identity** `d scal = 2 div Ric`, for a torsion-free metric
connection in every signature. The second Bianchi identity is traced twice: once through the
contraction rule for `∇Ric`, once with the inverse metric, where the skewness of `∇R` turns
the remaining term into `div Ric`. -/
lemma IsPseudoMetricCompatible.mvfderiv_scalarCurvature (hcov : cov.IsPseudoMetricCompatible)
    (ht : cov.torsion = 0) (x : M) :
    mvfderiv I cov.scalarCurvature x = (2 : ℝ) • cov.divergenceBilin cov.ricci x := by
  ext u
  have hscal : cov.scalarCurvature = fun y ↦ LinearMap.trace ℝ (TangentSpace I y)
      ((PseudoInnerProductSpace.sharpL (TangentSpace I y)).comp (cov.ricci y)).toLinearMap :=
    rfl
  rw [hscal, cov.mvfderiv_trace (cov.mdifferentiableAt_sharpL_comp_ricci x) u,
    smul_apply, divergenceBilin_apply]
  set b := Module.finBasis ℝ (TangentSpace I x) with hb
  rw [PseudoInnerProductSpace.trace_eq_sum_inner b, PseudoInnerProductSpace.trace_eq_sum_inner b]
  set d : Fin (Module.finrank ℝ (TangentSpace I x)) → TangentSpace I x := fun i ↦
    PseudoInnerProductSpace.sharpL (TangentSpace I x)
      (LinearMap.toContinuousLinearMap (b.coord i)) with hd
  set S := cov.homBundle (cov.homBundle (cov.homBundle cov)) cov.curvatureTensor x with hS
  have hL (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      pseudoInner ℝ (d i) (((cov.homBundle cov) (fun y ↦
        (PseudoInnerProductSpace.sharpL (TangentSpace I y)).comp (cov.ricci y)) x u).toLinearMap
          (b i)) = ∑ j, pseudoInner ℝ (d j) (S u (b j) (b i) (d i)) := by
    rw [ContinuousLinearMap.coe_coe, hcov.homBundle_sharpL_comp_ricci,
      PseudoInnerProductSpace.pseudoInner_sharpL_right, homBundle_ricci_apply,
      PseudoInnerProductSpace.trace_eq_sum_inner b]
    rfl
  have hR (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      pseudoInner ℝ (d i) (PseudoInnerProductSpace.sharpL (TangentSpace I x)
        (cov.homBundle (cov.homBundle (trivial I M ℝ)) cov.ricci x (b i) u)) =
        ∑ j, pseudoInner ℝ (d j) (S (b i) (b j) u (d i)) := by
    rw [PseudoInnerProductSpace.pseudoInner_sharpL_right,
      homBundle_ricci_apply, PseudoInnerProductSpace.trace_eq_sum_inner b]
    rfl
  have hP (i j : Fin (Module.finrank ℝ (TangentSpace I x))) :
      pseudoInner ℝ (d j) (S u (b j) (b i) (d i)) =
        pseudoInner ℝ (d i) (S (b j) (b i) u (d j)) +
          pseudoInner ℝ (d j) (S (b i) (b j) u (d i)) := by
    have hB := congrArg (fun L ↦ L (d i))
      (curvatureTensor_secondBianchi cov cov ht x u (b j) (b i))
    have hS' := congrArg (fun L ↦ L (d i)) (homBundle_curvatureTensor_swap cov cov x (b i) u (b j))
    have hK := hcov.inner_homBundle_curvatureTensor x (b j) (b i) u (d i) (d j)
    simp only [add_apply, zero_apply, neg_apply] at hB hS'
    rw [← hS] at hB hS' hK
    have e : S u (b j) (b i) (d i) =
        -S (b j) (b i) u (d i) - S (b i) u (b j) (d i) := by
      rw [← sub_eq_zero, ← hB]
      abel
    rw [e, hS', pseudoInner_sub_right, pseudoInner_neg_right,
      pseudoInner_neg_right, real_pseudoInner_comm (S (b j) (b i) u (d i)) (d j), hK]
    ring
  refine (Finset.sum_congr rfl fun i _ ↦ hL i).trans ?_
  refine Eq.trans ?_ (congrArg ((2 : ℝ) • ·) (Finset.sum_congr rfl fun i _ ↦ (hR i).symm))
  simp only [hP, Finset.sum_add_distrib, smul_eq_mul]
  rw [Finset.sum_comm (f := fun i j ↦ pseudoInner ℝ (d i) (S (b j) (b i) u (d j)))]
  ring

/-- Scalar curvature of a `C²` connection is differentiable. -/
lemma mdifferentiableAt_scalarCurvature (x : M) :
    MDifferentiableAt I 𝓘(ℝ) cov.scalarCurvature x :=
  (cov.mdifferentiableAt_sharpL_comp_ricci x).trace_bundle

/-- **The contracted Bianchi identity** `div (Ric - (scal / 2) g) = 0`, for a torsion-free metric
connection in every signature. -/
lemma IsPseudoMetricCompatible.divergenceBilin_ricci_sub_scalarCurvature_smul
    (hcov : cov.IsPseudoMetricCompatible) (ht : cov.torsion = 0) (x : M) :
    cov.divergenceBilin (fun y ↦ cov.ricci y - ((cov.scalarCurvature y / 2) •
      PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x =
        0 := by
  have hRic := (cov.contMDiff_ricci x).mdifferentiableAt one_ne_zero
  have he : (fun y ↦ cov.scalarCurvature y / 2) = (2 : ℝ)⁻¹ • cov.scalarCurvature := by
    funext y
    simp [div_eq_inv_mul]
  have hs : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ cov.scalarCurvature y / 2) x := by
    rw [he]
    exact (cov.mdifferentiableAt_scalarCurvature x).const_smul _
  have hF := hs.smul_section (mdifferentiableAt_pseudoInnerSL (I := I) x)
  have hfun : (fun y ↦ cov.ricci y - ((cov.scalarCurvature y / 2) •
      PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) =
      cov.ricci - (fun y ↦ cov.scalarCurvature y / 2) • fun y ↦
        (PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :=
    rfl
  have hsm := hcov.divergenceBilin_smul_pseudoInnerSL hs
  rw [hfun, divergenceBilin_sub hRic hF]
  have hd : mvfderiv I (fun y ↦ cov.scalarCurvature y / 2) x =
      (2 : ℝ)⁻¹ • mvfderiv I cov.scalarCurvature x := by
    rw [he]
    exact const_smul_mfderiv (cov.mdifferentiableAt_scalarCurvature x) (2 : ℝ)⁻¹
  have hmain := hcov.mvfderiv_scalarCurvature ht x
  have key (a b c : TangentSpace I x →L[ℝ] ℝ) (e₁ : b = (2 : ℝ)⁻¹ • c) (e₂ : c = (2 : ℝ) • a) :
      a - b = 0 := by
    rw [e₁, e₂, smul_smul]
    norm_num
  exact key _ _ _ (hsm.trans hd) hmain

end Metric

end CovariantDerivative
