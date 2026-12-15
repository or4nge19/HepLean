/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullCongruence
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoSum
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Causal
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.OrthogonalQuotient
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Trace.Subquotient

/-!
# The optical endomorphism on the intrinsic null screen

The screen of a vector `l` of a pseudo-inner product space is the quotient of its orthogonal
hyperplane `lᗮ` by the generator line, with the quotient metric.

## i. Overview

For a nonzero null `l` it has
dimension `dim V - 2`; its metric is nondegenerate, and negative definite in coindex one. For a null
field `X` of a metric connection with `∇_X X ∈ ℝ X`, the map `v ↦ ∇_v X` descends to an
endomorphism of the screen of `X x`, the optical endomorphism, with no frame, auxiliary null
direction or choice of complement. When `X` is geodesic, its trace is the expansion and the trace
of its square is the quadratic term of the null Raychaudhuri equation.

* `PseudoInnerProductSpace.orthogonalHyperplane l`: the hyperplane `lᗮ`.
* `PseudoInnerProductSpace.screenLine l`: the generator line `ℝ l ∩ lᗮ`, as a submodule of `lᗮ`.
* `PseudoInnerProductSpace.NullScreen l`: the screen `lᗮ / (ℝ l ∩ lᗮ)`.
* `PseudoInnerProductSpace.screenMetric l`: the quotient metric on the screen.
* `CovariantDerivative.opticalEndomorphism`: the class of `v` goes to the class of `∇_v X`.

## ii. Key results

* `PseudoInnerProductSpace.finrank_nullScreen`: the screen of a nonzero null vector has dimension
  `dim V - 2`.
* `PseudoInnerProductSpace.nondegenerate_screenMetric`,
  `PseudoInnerProductSpace.posDef_neg_screenMetric`: the screen metric is nondegenerate, and
  negative definite for a nonzero null vector in coindex one.
* `CovariantDerivative.isSelfAdjoint_opticalEndomorphism_iff`: the optical endomorphism is
  self-adjoint iff `∇X` is symmetric on `Xᗮ`, that is, iff the congruence is twist-free.
* `CovariantDerivative.trace_pow_opticalEndomorphism`: the traces of the positive powers of `∇X`
  are those of the optical endomorphism.
* `CovariantDerivative.raychaudhuri_nullScreen`: the **null Raychaudhuri equation** on the screen.

## iii. Table of contents

- A. The optical endomorphism on the intrinsic null screen

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullCongruence`
* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoSum`
* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Causal`
-/

/-!
## A. The optical endomorphism on the intrinsic null screen
-/

public section

open Bundle FiberBundle Filter Module Submodule PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [PseudoInnerProductSpace ℝ V]

/-- The hyperplane `lᗮ` orthogonal to a generator `l`. -/
noncomputable abbrev orthogonalHyperplane (l : V) : Submodule ℝ V :=
  (pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm.orthogonal (ℝ ∙ l)

/-- The part of the generator line lying in its orthogonal hyperplane. For a null
generator it is the whole line. -/
noncomputable abbrev screenLine (l : V) : Submodule ℝ (orthogonalHyperplane l) :=
  (ℝ ∙ l).comap (orthogonalHyperplane l).subtype

/-- The _null screen_ of a generator `l`: the quotient of `lᗮ` by the generator line. -/
abbrev NullScreen (l : V) := orthogonalHyperplane l ⧸ screenLine l

/-- A nonzero null generator removes two dimensions, one by orthogonality and one by
quotienting the generator line. -/
lemma finrank_nullScreen [FiniteDimensional ℝ V] {l : V} (hl : IsNull l) :
    Module.finrank ℝ (NullScreen l) = Module.finrank ℝ V - 2 := by
  have hle : ℝ ∙ l ≤ orthogonalHyperplane l :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (mem_orthogonal_span_singleton.mpr hl.1)
  have h₁ : Module.finrank ℝ (screenLine l) = 1 :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq.trans (finrank_span_singleton hl.2)
  have h₂ := LinearMap.BilinForm.finrank_orthogonal (toBilinForm_nondegenerate (E := V)) (ℝ ∙ l)
  rw [finrank_span_singleton hl.2] at h₂
  change Module.finrank ℝ (orthogonalHyperplane l) = _ at h₂
  have h₃ := (screenLine l).finrank_quotient_add_finrank
  change Module.finrank ℝ (NullScreen l) + Module.finrank ℝ (screenLine l) = _ at h₃
  omega

/-- The quotient metric on the null screen. -/
noncomputable abbrev screenMetric (l : V) : LinearMap.BilinForm ℝ (NullScreen l) :=
  (pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm.orthogonalQuotient (ℝ ∙ l) toBilinForm_isSymm.isRefl

/-- The screen metric is nondegenerate. -/
lemma nondegenerate_screenMetric [FiniteDimensional ℝ V] (l : V) :
    (screenMetric l).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_orthogonalQuotient _ _ toBilinForm_nondegenerate _

/-- The screen of a nonzero null vector in coindex one is negative definite: a vector orthogonal
to `l` with positive square would be timelike and orthogonal to a causal vector. -/
lemma posDef_neg_screenMetric [FiniteDimensional ℝ V] (hind : coindex V = 1) {l : V}
    (hl : IsNull l) : (-screenMetric l).toQuadraticMap.PosDef := by
  have hd := nondegenerate_screenMetric l
  have hs := ((toBilinForm_isSymm (E := V)).orthogonalQuotient (ℝ ∙ l)).neg
  apply hs.posDef_of_nondegenerate_of_nonneg ⟨fun x hx ↦ hd.1 x fun y ↦ neg_eq_zero.mp (hx y),
    fun y hy ↦ hd.2 y fun x ↦ neg_eq_zero.mp (hy x)⟩
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    change 0 ≤ -(pseudoInnerSL (𝕜 := ℝ) (x : V)) x
    rw [pseudoInnerSL_apply, neg_nonneg]
    apply le_of_not_gt
    intro hx
    exact (IsTimelike.inner_ne_zero hind hx hl.isCausal)
      ((real_pseudoInner_comm l (x : V)).trans (mem_orthogonal_span_singleton.mp x.property))

end PseudoInnerProductSpace

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] {X : Π x : M, TangentSpace I x} {x : M}

omit [T2Space M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [ContMDiffCovariantDerivative cov 1] in
/-- The optical derivative takes its values in the orthogonal hyperplane. -/
lemma IsPseudoMetricCompatible.cov_mem_orthogonal (hm : cov.IsPseudoMetricCompatible)
    (hX : MDiffAt (T% X) x) (hn : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (X y) (X y) = 0)
    (v : TangentSpace I x) : cov X x v ∈ orthogonalHyperplane (X x) := by
  rw [mem_orthogonal_span_singleton]
  exact hm.inner_cov_eq_zero_of_null hX hn v

/-- The optical endomorphism of the null screen, acting on the quotient class of `v`
by the class of `∇ᵥ X`. The acceleration may be any multiple of the generator. -/
@[expose] noncomputable def opticalEndomorphism (hm : cov.IsPseudoMetricCompatible)
    (hX : MDiffAt (T% X) x) (hn : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (X y) (X y) = 0)
    (ha : cov X x (X x) ∈ ℝ ∙ X x) : Module.End ℝ (NullScreen (X x)) :=
  let P := orthogonalHyperplane (X x)
  let L₀ := screenLine (X x)
  let B := (cov X x).toLinearMap.codRestrict P (hm.cov_mem_orthogonal hX hn)
  L₀.mapQ L₀ (B.comp P.subtype) fun _ hv ↦
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ha :
      ℝ ∙ X x ≤ (ℝ ∙ X x).comap (cov X x).toLinearMap) hv

omit [T2Space M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [ContMDiffCovariantDerivative cov 1] in
/-- Symmetry of the null second fundamental form on the orthogonal hyperplane is equivalent
to self-adjointness of the induced endomorphism on the quotient. -/
lemma isSelfAdjoint_opticalEndomorphism_iff (hm : cov.IsPseudoMetricCompatible)
    (hX : MDiffAt (T% X) x) (hn : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (X y) (X y) = 0)
    (ha : cov X x (X x) ∈ ℝ ∙ X x) :
    (screenMetric (X x)).IsSelfAdjoint (opticalEndomorphism hm hX hn ha) ↔
      ∀ v w : orthogonalHyperplane (X x), pseudoInner ℝ (cov X x v) (w : TangentSpace I x) =
        pseudoInner ℝ (v : TangentSpace I x) (cov X x w) := by
  constructor
  · intro h v w
    simpa [opticalEndomorphism, screenMetric,
      PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ)] using
      h (Submodule.Quotient.mk v) (Submodule.Quotient.mk w)
  · intro h v w
    induction v using Submodule.Quotient.induction_on with
    | _ v =>
      induction w using Submodule.Quotient.induction_on with
      | _ w => simpa [opticalEndomorphism, screenMetric, PseudoInnerProductSpace.pseudoInnerSL_apply
                 (𝕜 := ℝ)] using h v w

omit [T2Space M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [ContMDiffCovariantDerivative cov 1] in
/-- All positive trace moments of the deformation are intrinsic to the screen. -/
lemma trace_pow_opticalEndomorphism (hm : cov.IsPseudoMetricCompatible)
    (hX : MDiffAt (T% X) x) (hn : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (X y) (X y) = 0)
    (ha : cov X x (X x) = 0) (n : ℕ) :
    LinearMap.trace ℝ _ ((cov X x).toLinearMap ^ (n + 1)) =
      LinearMap.trace ℝ _
          ((opticalEndomorphism hm hX hn (ha ▸ Submodule.zero_mem _)) ^ (n + 1)) := by
  let P := orthogonalHyperplane (X x)
  let L := screenLine (X x)
  let B := (cov X x).toLinearMap.codRestrict P (hm.cov_mem_orthogonal hX hn)
  have hL : L ≤ LinearMap.ker (B.comp P.subtype) := fun _ hv ↦
    Subtype.ext <| ((Submodule.span_singleton_le_iff_mem _ _).mpr ha :
      ℝ ∙ X x ≤ LinearMap.ker (cov X x).toLinearMap) hv
  rw [LinearMap.trace_pow_succ_eq_trace_subquotient P L _ (hm.cov_mem_orthogonal hX hn) hL n]
  congr 2
  ext z
  rfl

/-- The frame-free **null Raychaudhuri equation** on the screen `Xᗮ / ℝ X`: the expansion is the
trace of the optical endomorphism `B`, and `X θ = -tr B² - Ric(X, X)`. -/
lemma raychaudhuri_nullScreen (hm : cov.IsPseudoMetricCompatible) (ht : cov.torsion x = 0)
    (hX : CMDiffAt 2 (T% X) x) (hg : ∀ᶠ y in 𝓝 x, cov X y (X y) = 0)
    (hn : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (X y) (X y) = 0) :
    let B := opticalEndomorphism hm (hX.mdifferentiableAt two_ne_zero) hn
      (hg.self_of_nhds ▸ Submodule.zero_mem _)
    cov.divergence X x = LinearMap.trace ℝ _ B ∧
      mvfderiv I (cov.divergence X) x (X x) =
        -LinearMap.trace ℝ _ (B ^ 2) - cov.ricci x (X x) (X x) := by
  have h := trace_pow_opticalEndomorphism hm (hX.mdifferentiableAt two_ne_zero) hn hg.self_of_nhds
  exact ⟨by simpa [divergence_apply] using h 0, by
    rw [cov.mvfderiv_divergence_self_of_geodesic ht hX hg, h 1]⟩

end CovariantDerivative
