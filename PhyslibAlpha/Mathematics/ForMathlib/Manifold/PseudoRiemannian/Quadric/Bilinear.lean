/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricDivergence
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.ContMDiffMFDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricTraceHyperplane

/-!
# Restrictions of ambient bilinear forms to a quadric

A field `B : M → (W →L W →L ℝ)` of bilinear forms of a vector space `W`, given along a map
`ι : M → W`, pulls back to the field `ι^* B = B (dι ·, dι ·)` of bilinear forms of `M`
(`PseudoRiemannian.pullbackBilin`); the pullback of the constant metric is
`PseudoRiemannian.pullbackForm`. A `C^m` field along a `C^(m+1)` map pulls back to a `C^m` field.

## i. Overview

On an isometric quadric immersion `⟪ι, ι⟫ = c ≠ 0`, with Levi-Civita connection `∇`, the
covariant derivative of `ι^* B` is the ambient derivative of `B` corrected by the second
fundamental form `-(g / c) ι` in each slot (**the Gauss formula for bilinear forms**):
`(∇_z ι^* B)(u, v) = (D_z B)(dι u, dι v) - (⟪z, u⟫ / c) B(ι, dι v) - (⟪z, v⟫ / c) B(dι u, ι)`.
The case of one slot is `PseudoRiemannian.IsQuadricImmersion.hessian_inner_apply`. Tracing the
derivative slot against the second slot gives the divergence, and the metric trace of `ι^* B` is
the ambient metric trace minus the normal term `B(ι, ι) / c`
(`PseudoInnerProductSpace.metricTrace_eq_sub_of_isometry`). Nothing depends on the signature of
`W` or the sign of `c`.

* `PseudoRiemannian.pullbackBilin I ι B`: the pullback `B (dι ·, dι ·)`.

## ii. Key results

* `PseudoRiemannian.contMDiff_pullbackBilin`: a `C^m` field along a `C^(m+1)` map pulls back to a
  `C^m` field.
* `CovariantDerivative.divergenceBilin_eq_metricTrace`: the divergence is the metric trace of the
  derivative slot against the second slot.

In `PseudoRiemannian.IsQuadricImmersion`:
* `metricTrace_pullbackBilin`: `tr_g ι^* B = tr B - B(ι, ι) / c`.
* `homBundle_pullbackBilin`: **the Gauss formula for bilinear forms**.
* `divergenceBilin_pullbackBilin`: the divergence of a restricted bilinear form,
  `(div ι^* B)(v) = tr_g ((D_· B)(dι v, dι ·)) - (B(ι, dι v) + n B(dι v, ι)) / c`.

## iii. Table of contents

- A. Restrictions of ambient bilinear forms to a quadric
- B. The divergence as a metric trace
- C. Quadrics

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 4 (Gauss formula, Lemma 4.27 for hyperquadrics).
-/

/-!
## A. Restrictions of ambient bilinear forms to a quadric
-/

open Bundle NormedSpace PseudoInnerProductSpace CovariantDerivative
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

@[expose] public section

/-- The pullback of a field of bilinear forms of `W` along a map `ι : M → W`,
`(ι^* B)_x (u, v) = B x (dι u, dι v)`. For the constant metric of a pseudo-inner product space it is
`pullbackForm`. -/
noncomputable def pullbackBilin (ι : M → W) (B : M → W →L[ℝ] W →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ContinuousLinearMap.precomp ℝ (mvfderiv I ι x) ∘L (B x ∘L mvfderiv I ι x)

end

public section

variable {I}

@[simp]
lemma pullbackBilin_apply (ι : M → W) (B : M → W →L[ℝ] W →L[ℝ] ℝ) (x : M)
    (u v : TangentSpace I x) :
    pullbackBilin I ι B x u v = B x (mvfderiv I ι x u) (mvfderiv I ι x v) :=
  rfl

variable [FiniteDimensional ℝ E]

/-- Pullbacks of bilinear forms are smooth: a `C^m` field along a `C^(m+1)` map pulls back
to a `C^m` field of bilinear forms. On `C^m` vector fields it is `B(dι σ, dι τ)`, and pushing a
`C^m` field forward by a `C^(m+1)` map gives a `C^m` map into `W`. -/
lemma contMDiff_pullbackBilin {m : ℕ∞ω} [IsManifold I 1 M] [IsManifold I (m + 1) M]
    {ι : M → W} (hι : ContMDiff I 𝓘(ℝ, W) (m + 1) ι) {B : M → W →L[ℝ] W →L[ℝ] ℝ}
    (hB : ContMDiff I 𝓘(ℝ, W →L[ℝ] W →L[ℝ] ℝ) m B) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) m
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (pullbackBilin I ι B x)) := by
  have : ContMDiffVectorBundle m E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rw [← contMDiffOn_univ]
  refine contMDiffOn_hom_hom_section_of_apply (m := m) isOpen_univ
    fun s _ hs σ hσ τ hτ y hy ↦ ?_
  have hσy := (hσ y hy).contMDiffAt (hs.mem_nhds hy)
  have hτy := (hτ y hy).contMDiffAt (hs.mem_nhds hy)
  have hf : ContMDiffAt I 𝓘(ℝ) m
      (fun x ↦ B x (mvfderiv I ι x (σ x)) (mvfderiv I ι x (τ x))) y :=
    ((hB y).clm_apply ((hι y).mvfderiv hσy le_rfl)).clm_apply ((hι y).mvfderiv hτy le_rfl)
  exact (contMDiffAt_section_iff y).mpr hf |>.contMDiffWithinAt

end

end PseudoRiemannian

/-!
## B. The divergence as a metric trace
-/

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

public section

/-- The divergence is a metric trace: `(div h)(v) = tr_g k` for the bilinear form
`k(z, w) = (∇_z h)(v, w)` that pairs the derivative slot with the last slot. -/
lemma divergenceBilin_eq_metricTrace
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (v : TangentSpace I x) {k : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hk : ∀ z w, k z w = cov.homBundle (cov.homBundle (trivial I M ℝ)) h x z v w) :
    cov.divergenceBilin h x v = metricTrace k := by
  rw [divergenceBilin_apply, metricTrace_eq_trace_sharpL]
  congr 1
  ext z
  simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply]
  congr 1
  ext w
  exact (hk z w).symm

end

end CovariantDerivative

/-!
## C. Quadrics
-/

namespace PseudoRiemannian.IsQuadricImmersion

attribute [local instance] tangentPseudoInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {n : ℕ∞ω} {c : ℝ} [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯}

public section

/-- The metric trace of a restricted bilinear form is the ambient trace minus the normal term,
`tr_g ι^* B = tr B - B(ι, ι) / c`. -/
lemma metricTrace_pullbackBilin [FiniteDimensional ℝ W] (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c) (B : M → W →L[ℝ] W →L[ℝ] ℝ) (x : M) :
    metricTrace (pullbackBilin I ι B x) = metricTrace (B x) - B x (ι x) (ι x) / c := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  rw [metricTrace_eq_sub_of_isometry (hι.inner_mvfderiv x) (h.inner_mvfderiv x)
    (h.inner_self_ne_zero x) h.finrank_eq (fun u v ↦ pullbackBilin_apply ι B x u v),
    h.inner_self]

variable [IsManifold I 2 M] [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- **The Gauss formula for bilinear forms on a quadric**: for a field `B` differentiable at `x`
whose pullback is differentiable there,
`(∇_z ι^* B)(u, v) = (D_z B)(dι u, dι v) - (⟪z, u⟫ / c) B(ι, dι v) - (⟪z, v⟫ / c) B(dι u, ι)`.
The Leibniz rule (`CovariantDerivative.homBundle_homBundle_apply`) and the Gauss formula
`D_z (dι Y) = dι (∇_z Y) - (⟪z, Y⟫ / c) ι` (`IsQuadricImmersion.mvfderiv_cov`) leave only the
normal terms. -/
lemma homBundle_pullbackBilin (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) {B : M → W →L[ℝ] W →L[ℝ] ℝ} {x : M} (hB : MDiffAt B x)
    (hBs : MDiffAt (TB% pullbackBilin I ι B) x) (z u v : TangentSpace I x) :
    cov.homBundle (cov.homBundle (trivial I M ℝ)) (pullbackBilin I ι B) x z u v =
      mvfderiv I B x z (mvfderiv I ι x u) (mvfderiv I ι x v) -
        pseudoInner ℝ z u / c * B x (ι x) (mvfderiv I ι x v) -
        pseudoInner ℝ z v / c * B x (mvfderiv I ι x u) (ι x) := by
  set σ : Π y, TangentSpace I y := FiberBundle.extend E u
  set τ : Π y, TangentSpace I y := FiberBundle.extend E v
  have hσ : MDiffAt (T% σ) x := FiberBundle.mdifferentiableAt_extend I E u
  have hτ : MDiffAt (T% τ) x := FiberBundle.mdifferentiableAt_extend I E v
  have hι2 : CMDiffAt 2 ι x := hι.contMDiffAt x (by simp)
  have hS : MDiffAt (fun y ↦ mvfderiv I ι y (σ y)) x := hι2.mdifferentiableAt_mvfderiv hσ
  have hT : MDiffAt (fun y ↦ mvfderiv I ι y (τ y)) x := hι2.mdifferentiableAt_mvfderiv hτ
  have hBS : MDiffAt (fun y ↦ B y (mvfderiv I ι y (σ y))) x := hB.clm_apply hS
  have key := cov.homBundle_homBundle_apply cov (trivial I M ℝ) hBs hσ hτ z
  simp only [σ, τ, FiberBundle.extend_apply_self] at key
  rw [key, trivial_apply]
  simp only [pullbackBilin_apply]
  rw [mvfderiv_clm_apply hBS hT z, mvfderiv_clm_apply hB hS z,
    h.mvfderiv_cov hι hcov hσ z, h.mvfderiv_cov hι hcov hτ z]
  simp only [σ, τ, FiberBundle.extend_apply_self, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  ring

/-- The divergence of a restricted bilinear form on a quadric: for a `C¹` field `B` and any
form `D` with `D(z, w) = (D_z B)(dι v, dι w)`,
`(div ι^* B)(v) = tr_g D - (B(ι, dι v) + n B(dι v, ι)) / c` in dimension `n`. It is the metric
trace (`CovariantDerivative.divergenceBilin_eq_metricTrace`) of the Gauss formula
`homBundle_pullbackBilin`: the two normal terms trace to `B(ι, dι v)` and `n B(dι v, ι)`. -/
lemma divergenceBilin_pullbackBilin (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c) (hcov : cov.IsPseudoLeviCivitaConnection)
    {B : M → W →L[ℝ] W →L[ℝ] ℝ} (hB : ContMDiff I 𝓘(ℝ, W →L[ℝ] W →L[ℝ] ℝ) 1 B) {x : M}
    (v : TangentSpace I x) {D : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hD : ∀ z w, D z w = mvfderiv I B x z (mvfderiv I ι x v) (mvfderiv I ι x w)) :
    cov.divergenceBilin (pullbackBilin I ι B) x v = metricTrace D -
      (B x (ι x) (mvfderiv I ι x v) +
        Module.finrank ℝ E * B x (mvfderiv I ι x v) (ι x)) / c := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hBs : MDiffAt (TB% pullbackBilin I ι B) x :=
    ((contMDiff_pullbackBilin (m := 1) (hι.contMDiff.of_le (by simp)) hB) x).mdifferentiableAt
      one_ne_zero
  set α : TangentSpace I x →L[ℝ] ℝ := B x (ι x) ∘L mvfderiv I ι x
  set g : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := pseudoInnerSL
  set k : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    D - c⁻¹ • (g v).smulRight α - (c⁻¹ * B x (mvfderiv I ι x v) (ι x)) • g
  have hg (a b : TangentSpace I x) : g a b = pseudoInner ℝ a b := pseudoInnerSL_apply (𝕜 := ℝ) a b
  have hk (z w : TangentSpace I x) :
      k z w = cov.homBundle (cov.homBundle (trivial I M ℝ)) (pullbackBilin I ι B) x z v w := by
    rw [h.homBundle_pullbackBilin hι hcov (hB x |>.mdifferentiableAt one_ne_zero) hBs]
    simp only [k, α, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, hg, real_pseudoInner_comm z v, hD]
    ring
  rw [divergenceBilin_eq_metricTrace v hk]
  simp only [k, metricTrace_sub, metricTrace_smul, metricTrace_smulRight, g,
    metricTrace_pseudoInnerSL]
  rw [PseudoInnerProductSpace.pseudoInnerSL_apply, pseudoInner_sharpL_right]
  change metricTrace D - c⁻¹ * B x (ι x) (mvfderiv I ι x v) -
    c⁻¹ * B x (mvfderiv I ι x v) (ι x) * (Module.finrank ℝ E : ℝ) = _
  ring

end

end PseudoRiemannian.IsQuadricImmersion
