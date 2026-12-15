/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.ContMDiffMFDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.VectorValued
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Gradient
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Divergence
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricDual
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivita

/-!
# The pseudo-Riemannian Laplacian

The Laplacian of the metric is the divergence of its gradient for the Levi-Civita connection.

## i. Overview

The algebra and regularity proofs work for the divergence of the gradient for *any*
connection. The trace formula only needs metric compatibility. Uniqueness identifies the
divergences of all Levi-Civita connections wherever the gradient is differentiable.

* `PseudoRiemannian.laplacian` is the Laplace–Beltrami operator in positive signature and
  the d'Alembertian in Lorentzian signature.

**Conventions**

The Laplacian is `Δf = div (grad f)`, as in O'Neill (Definition 3.50); on `ℝⁿ` it is
`Σ ∂²f/∂xᵢ²`. The positive Laplacian `-div grad` of spectral geometry is its negative. In
Lorentzian signature `Δ` is the d'Alembertian, `∂²f/∂t² - Σ ∂²f/∂xᵢ²` on Minkowski spacetime
`dt² - Σ dxᵢ²`.

## ii. Key results

* `CovariantDerivative.IsPseudoLeviCivitaConnection.divergence_gradient_eq_laplacian`
  transports formulas between a supplied Levi-Civita connection and the metric operator.
* `CovariantDerivative.divergence_gradient_mul` and `divergence_gradient_comp` are the product
  and chain rules on twice differentiable germs.
* `CovariantDerivative.contMDiff_divergence_gradient` gives the regularity of the result.

## iii. Table of contents

- A. The pseudo-Riemannian Laplacian

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definitions 3.47 and 3.50, Exercise 3.9.
-/

/-!
## A. The pseudo-Riemannian Laplacian
-/

open Bundle NormedSpace Filter PseudoRiemannian
open scoped Manifold ContDiff Topology

public noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The divergence of a constant function's gradient is zero for every connection. -/
lemma divergence_gradient_const (c : ℝ) :
    cov.divergence (gradient I (fun _ : M ↦ c)) = 0 := by
  rw [gradient_const, divergence_zero]

/-- Every connection kills the gradient of the zero function. -/
lemma divergence_gradient_zero : cov.divergence (gradient I (0 : M → ℝ)) = 0 :=
  cov.divergence_gradient_const 0

section Algebra

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {f g : M → ℝ} {x : M}

/-- Divergence of the gradient respects negation. -/
lemma divergence_gradient_neg (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    cov.divergence (gradient I (-f)) x = -cov.divergence (gradient I f) x := by
  rw [gradient_neg, cov.divergence_neg hf.mdifferentiableAt_gradient]

/-- Divergence of the gradient respects constant scalar multiplication. -/
lemma divergence_gradient_const_smul (c : ℝ) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    cov.divergence (gradient I (c • f)) x = c • cov.divergence (gradient I f) x := by
  have hgrad : gradient I (c • f) = c • gradient I f :=
    funext fun _ ↦ gradient_smul c
  rw [hgrad, cov.divergence_const_smul c hf.mdifferentiableAt_gradient]

/-- The second-order sum rule is local: only `C²` germs at the evaluation point are needed. -/
lemma divergence_gradient_add (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    cov.divergence (gradient I (f + g)) x =
      cov.divergence (gradient I f) x + cov.divergence (gradient I g) x := by
  have heq : gradient I (f + g) =ᶠ[𝓝 x] gradient I f + gradient I g := by
    filter_upwards [hf.eventually_mdifferentiableAt one_le_two,
      hg.eventually_mdifferentiableAt one_le_two] with y hfy hgy
    exact gradient_add hfy hgy
  rw [cov.divergence_congr_of_eventuallyEq
    (hf.add hg).mdifferentiableAt_gradient
    (mdifferentiableAt_add_section hf.mdifferentiableAt_gradient
      hg.mdifferentiableAt_gradient) heq,
    cov.divergence_add hf.mdifferentiableAt_gradient hg.mdifferentiableAt_gradient]

/-- Divergence of the gradient respects subtraction. -/
lemma divergence_gradient_sub (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    cov.divergence (gradient I (f - g)) x =
      cov.divergence (gradient I f) x - cov.divergence (gradient I g) x := by
  have hng : ContMDiffAt I 𝓘(ℝ) 2 (-g) x := hg.neg
  rw [sub_eq_add_neg, cov.divergence_gradient_add hf hng, cov.divergence_gradient_neg hg,
    sub_eq_add_neg]

/-- The principal symbol is the inverse metric: the cross term pairs the two gradients. -/
lemma divergence_gradient_mul (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    cov.divergence (gradient I (f * g)) x =
      f x * cov.divergence (gradient I g) x + g x * cov.divergence (gradient I f) x +
      2 * pseudoInner ℝ (gradient I f x) (gradient I g x) := by
  have heq : gradient I (f * g) =ᶠ[𝓝 x] f • gradient I g + g • gradient I f := by
    filter_upwards [hf.eventually_mdifferentiableAt one_le_two,
      hg.eventually_mdifferentiableAt one_le_two] with y hfy hgy
    exact gradient_mul hfy hgy
  have hdf := hf.mdifferentiableAt two_ne_zero
  have hdg := hg.mdifferentiableAt two_ne_zero
  have hgf := hf.mdifferentiableAt_gradient
  have hgg := hg.mdifferentiableAt_gradient
  have hfg : ContMDiffAt I 𝓘(ℝ) 2 (f * g) x := hf.smul hg
  rw [cov.divergence_congr_of_eventuallyEq
    hfg.mdifferentiableAt_gradient
    (mdifferentiableAt_add_section (hdf.smul_section hgg) (hdg.smul_section hgf)) heq,
    cov.divergence_add (hdf.smul_section hgg) (hdg.smul_section hgf),
    cov.divergence_smul hgg hdf, cov.divergence_smul hgf hdg]
  rw [← inner_gradient_left f x (gradient I g x),
    ← inner_gradient_left g x (gradient I f x),
    real_pseudoInner_comm (gradient I f x) (gradient I g x)]
  ring

/-- Chain rule for the divergence of a gradient. The correction is the squared
gradient in the given signature. The connection need not preserve the metric. -/
lemma divergence_gradient_comp {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g (f x))
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    cov.divergence (gradient I (g ∘ f)) x =
      deriv g (f x) * cov.divergence (gradient I f) x +
        deriv (deriv g) (f x) * pseudoInner ℝ (gradient I f x) (gradient I f x) := by
  have hf' := hf.mdifferentiableAt two_ne_zero
  have he : gradient I (g ∘ f) =ᶠ[𝓝 x] (deriv g ∘ f) • gradient I f := by
    filter_upwards [hf.eventually_mdifferentiableAt one_le_two, hf.continuousAt.eventually
      (hg.eventually (by simp))] with y hy hy'
    exact gradient_comp (hy'.differentiableAt (by norm_num)).hasDerivAt
      hy
  have hd := (hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdf := hd.comp_mdifferentiableAt hf'
  have hgrad := hf.mdifferentiableAt_gradient
  rw [cov.divergence_congr_of_eventuallyEq
    (hg.comp_contMDiffAt hf).mdifferentiableAt_gradient (hdf.smul_section hgrad) he,
    cov.divergence_smul hgrad hdf, ← inner_gradient_left (deriv g ∘ f) x,
    gradient_comp hd.hasDerivAt hf', real_pseudoInner_smul_left, Function.comp_apply]

/-- Divergence of the gradient distributes over finite sums of twice differentiable germs. -/
lemma divergence_gradient_sum {ι : Type*} {a : Finset ι} {φ : ι → M → ℝ}
    (hφ : ∀ i ∈ a, ContMDiffAt I 𝓘(ℝ) 2 (φ i) x) :
    cov.divergence (gradient I (∑ i ∈ a, φ i)) x =
      ∑ i ∈ a, cov.divergence (gradient I (φ i)) x := by
  classical
  suffices ContMDiffAt I 𝓘(ℝ) 2 (∑ i ∈ a, φ i) x ∧
      cov.divergence (gradient I (∑ i ∈ a, φ i)) x =
        ∑ i ∈ a, cov.divergence (gradient I (φ i)) x from this.2
  induction a using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, divergence_gradient_zero]
    exact ⟨contMDiffAt_const, rfl⟩
  | insert i a hi ih =>
    obtain ⟨ha, he⟩ := ih fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
    have h := hφ i (Finset.mem_insert_self ..)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, cov.divergence_gradient_add h ha, he]
    exact ⟨h.add ha, rfl⟩

variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

/-- Metric compatibility identifies the Laplacian with the trace of the raised
covariant differential. No symmetry of the covariant differential is required. -/
lemma IsPseudoMetricCompatible.divergence_gradient_eq_trace (hcov : cov.IsPseudoMetricCompatible)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    cov.divergence (gradient I f) x = LinearMap.trace ℝ (TangentSpace I x)
      ((PseudoInnerProductSpace.sharpL (TangentSpace I x)).comp
        (cov.homBundle (trivial I M ℝ) (mvfderiv I f) x)).toLinearMap := by
  have hdf : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (mvfderiv I f y)) x :=
    (contMDiffAt_trivial (n := 1) hf).mdifferentiableAt one_ne_zero
  exact congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x ↦
    LinearMap.trace ℝ _ A.toLinearMap) (hcov.cov_sharpL hdf)

end Algebra

section Regularity

variable {n : ℕ∞ω}
  [IsContMDiffPseudoRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _)]
  {f : M → ℝ}

/-- Two derivatives of the function and one derivative of the metric are lost in the operator. -/
lemma contMDiffOn_divergence_gradient {s : Set M}
    (hcov : ContMDiffCovariantDerivativeOn E n cov s)
    (hf : ContMDiffOn I 𝓘(ℝ) ((n + 1) + 1) f s) (hs : IsOpen s) :
    ContMDiffOn I 𝓘(ℝ) n (cov.divergence (gradient I f)) s :=
  cov.contMDiffOn_divergence hcov (hf.gradient hs)

/-- The Laplacian preserves the expected regularity, including smooth and analytic orders. -/
lemma contMDiff_divergence_gradient [ContMDiffCovariantDerivative cov n]
    (hf : ContMDiff I 𝓘(ℝ) ((n + 1) + 1) f) :
    ContMDiff I 𝓘(ℝ) n (cov.divergence (gradient I f)) :=
  cov.contMDiff_divergence hf.gradient

variable [T2Space M] [IsManifold I (n + 1) M] [ContMDiffCovariantDerivative cov n]

/-- By locality of the connection, the regularity theorem holds on open sets. -/
lemma contMDiffOn_divergence_gradient_of_isOpen {s : Set M} (hs : IsOpen s)
    (hf : ContMDiffOn I 𝓘(ℝ) ((n + 1) + 1) f s) (hn : n + 1 ≤ ∞) :
    ContMDiffOn I 𝓘(ℝ) n (cov.divergence (gradient I f)) s :=
  cov.contMDiffOn_divergence_of_isOpen hs (hf.gradient hs) hn

/-- Finite-order germs suffice for local regularity of the Laplacian. -/
lemma contMDiffAt_divergence_gradient
    [ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I]
    {x : M} (hf : ContMDiffAt I 𝓘(ℝ) ((n + 1) + 1) f x) (hn : n + 1 < ∞) :
    ContMDiffAt I 𝓘(ℝ) n (cov.divergence (gradient I f)) x :=
  cov.contMDiffAt_divergence hf.gradient hn

end Regularity

end CovariantDerivative

open CovariantDerivative

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {f g : M → ℝ} {x : M}

variable (I) in
/-- The metric Laplacian, the divergence of the gradient for the Levi-Civita connection. -/
@[expose] def laplacian (f : M → ℝ) : M → ℝ :=
  (pseudoLeviCivitaConnection I M).divergence (gradient I f)

/-- At a point the Laplacian is the trace of the derivative of the gradient. -/
lemma laplacian_apply (f : M → ℝ) (x : M) :
    laplacian I f x = LinearMap.trace ℝ (TangentSpace I x)
      (pseudoLeviCivitaConnection I M (gradient I f) x).toLinearMap :=
  rfl

/-- Levi-Civita connections agree on the divergence of any differentiable field at the point. -/
lemma _root_.CovariantDerivative.IsPseudoLeviCivitaConnection.divergence_eq
    {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) (hcov' : cov'.IsPseudoLeviCivitaConnection)
    {X : Π y, TangentSpace I y} (hX : MDiffAt (T% X) x) :
    cov.divergence X x = cov'.divergence X x := by
  rw [divergence_apply, divergence_apply, ContinuousLinearMap.ext (hcov.uniqueness I hcov' hX)]

/-- Levi-Civita uniqueness identifies the divergence of a differentiable gradient. -/
lemma _root_.CovariantDerivative.IsPseudoLeviCivitaConnection.divergence_gradient_eq_laplacian
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) (hf : MDiffAt (T% (gradient I f)) x) :
    cov.divergence (gradient I f) x = laplacian I f x :=
  hcov.divergence_eq (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) hf

/-- The selected connection returns zero on nondifferentiable fields. -/
lemma laplacian_eq_zero_of_not_mdifferentiableAt_gradient
    (hf : ¬ MDiffAt (T% (gradient I f)) x) : laplacian I f x = 0 := by
  simp [laplacian_apply, pseudoLeviCivitaConnection, leviCivitaAux, hf]

/-- Equality of germs propagates to the total metric Laplacian, including at a point
where neither gradient is differentiable. -/
lemma laplacian_congr_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) :
    laplacian I f x = laplacian I g x := by
  have he : gradient I f =ᶠ[𝓝 x] gradient I g := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact congrArg (PseudoInnerProductSpace.sharpL (TangentSpace I y)) hy.mvfderiv_eq
  have hd : (T% (gradient I f)) =ᶠ[𝓝 x] (T% (gradient I g)) := by
    filter_upwards [he] with y hy
    rw [hy]
  by_cases hf : MDiffAt (T% (gradient I f)) x
  · exact (pseudoLeviCivitaConnection I M).divergence_congr_of_eventuallyEq hf
      (hf.congr_of_eventuallyEq hd.symm) he
  have hg : ¬ MDiffAt (T% (gradient I g)) x := fun hg ↦ hf (hg.congr_of_eventuallyEq hd)
  rw [laplacian_eq_zero_of_not_mdifferentiableAt_gradient hf,
    laplacian_eq_zero_of_not_mdifferentiableAt_gradient hg]

variable (I) in
/-- The Laplacian kills constants. -/
@[simp] lemma laplacian_const (c : ℝ) : laplacian I (fun _ : M ↦ c) = 0 :=
  (pseudoLeviCivitaConnection I M).divergence_gradient_const c

variable (I) in
/-- The Laplacian of the zero function. -/
@[simp] lemma laplacian_zero : laplacian I (0 : M → ℝ) = 0 :=
  laplacian_const I 0

/-- Additivity on `C²` germs. -/
lemma laplacian_add (hf : CMDiffAt 2 f x) (hg : CMDiffAt 2 g x) :
    laplacian I (f + g) x = laplacian I f x + laplacian I g x :=
  (pseudoLeviCivitaConnection I M).divergence_gradient_add hf hg

/-- Negation on `C²` germs. -/
lemma laplacian_neg (hf : CMDiffAt 2 f x) : laplacian I (-f) x = -laplacian I f x :=
  (pseudoLeviCivitaConnection I M).divergence_gradient_neg hf

/-- Subtraction on `C²` germs. -/
lemma laplacian_sub (hf : CMDiffAt 2 f x) (hg : CMDiffAt 2 g x) :
    laplacian I (f - g) x = laplacian I f x - laplacian I g x :=
  (pseudoLeviCivitaConnection I M).divergence_gradient_sub hf hg

/-- Homogeneity under constant real scalars. -/
lemma laplacian_const_smul (c : ℝ) (hf : CMDiffAt 2 f x) :
    laplacian I (c • f) x = c • laplacian I f x :=
  (pseudoLeviCivitaConnection I M).divergence_gradient_const_smul c hf

/-- The product rule identifies the inverse metric in the mixed term. -/
lemma laplacian_mul (hf : CMDiffAt 2 f x) (hg : CMDiffAt 2 g x) :
    laplacian I (f * g) x = f x * laplacian I g x + g x * laplacian I f x +
      2 * pseudoInner ℝ (gradient I f x) (gradient I g x) :=
  (pseudoLeviCivitaConnection I M).divergence_gradient_mul hf hg

/-- The Laplacian commutes with finite sums of `C²` germs. -/
lemma laplacian_sum {ι : Type*} {a : Finset ι} {φ : ι → M → ℝ}
    (hφ : ∀ i ∈ a, CMDiffAt 2 (φ i) x) :
    laplacian I (∑ i ∈ a, φ i) x = ∑ i ∈ a, laplacian I (φ i) x :=
  (pseudoLeviCivitaConnection I M).divergence_gradient_sum hφ

end PseudoRiemannian
