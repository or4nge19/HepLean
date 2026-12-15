/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Cosmology.FLRW.TransverseTraceless
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.MetricFamily
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Constraints
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Add

/-!
# Deformed closed-FLRW constraint data with positive timelike dust

On the round three-sphere `γ̄ = a² h_{S³}` of the closed FLRW slice (`FLRW/InitialData.lean`),
take smooth seeds `ψ₁, …, ψ_k` with transverse-traceless deformations `Uᵢ = axialTT a ψᵢ`
(`FLRW/TransverseTraceless.lean`) and parameters `(q, p) ∈ ℝᵏ × ℝᵏ`.

## i. Overview

The deformed data are
* the metric `γ(q) = γ̄ + Σ qᵢ Uᵢ` (`deformedMetric`): positive definite for small `q`, since on
  the compact `S³` each `|Uᵢ(v, v)| ≤ Cᵢ γ̄(v, v)` (`eventually_isDeformationPos`), and set to `γ̄`
  where not, so that it is a metric for every `q`;
* the extrinsic curvature `K = -H₀ γ(q) + S(q, p)`, `K₀ = -3H₀`, with the trace-free shear
  `S(q, p) = TF_{γ(q)} (Σ pᵢ Uᵢ)` (`deformedShear`);
* the dust densities `ρ = (scal_{γ(q)} - 2Λ + 2K₀² / 3 - |S|²) / (16πG)` and
  `j = div_{γ(q)} S / (8πG)` (`deformedDensity`, `deformedCurrent`), for the Levi-Civita
  connection of `γ(q)`: the densities that the Hamiltonian and momentum constraints assign to
  `(γ(q), K)`, since `tr K = K₀` is constant and `|K|² = K₀² / 3 + |S|²`.

They satisfy the Einstein constraint equations exactly for every `(q, p)`
(`satisfiesConstraints_deformed`, the constraint completion
`PseudoRiemannian.satisfiesConstraints_smul_pseudoInnerSL_add_smul`). At
`(q, p) = 0` they are the FLRW data, with `ρ = ρ₀` by `H₀² = Λ / 3 - a⁻² + 8πG ρ₀ / 3` and
`j = 0`. The scalar curvature, `|S|²` and `|div S|²` are continuous in `((q, p), x)`
(`PseudoRiemannian.continuousAt_perturbation`), so by the tube lemma on the compact `S³`, for
`(q, p)` near `0` the dust is strictly positive and timelike everywhere: `ρ > 0` and
`⟪♯ j, ♯ j⟫ < ρ²`, that is `ρ > |j|_γ` (`eventually_deformedDensity_pos`). Wherever no seed's band
of heights reaches, the data are the FLRW data for every `(q, p)`: `γ(q) = γ̄`, `S = 0`, `ρ = ρ₀`,
`j = 0` (`deformedData_eq_of_notMem`), by locality of the scalar curvature and of the divergence.

With seeds in the band of an annulus `χ₀ < χ < χ₁` (`exists_seed_subannuli`) these are
deformed constraint data supported in the annulus (`exists_deformedData_annulus`): for `k = 1` a
two-parameter family of exact constraint data with strictly positive timelike dust, equal to the
FLRW data outside the annulus, and for any `k` as many independent pairs in disjoint subannuli.
The family is affine in `q` (`deformedMetric_metric`); in every chart its readout is
`γ̄_c + Σ qᵢ (Uᵢ)_c` (`PseudoRiemannian.formInChart_add_sum_smul`). Smoothness of the data in
`(q, p)` is not stated separately. The dust velocity `v = j / ρ` and rest density
`μ = ρ - |j|² / ρ > 0` follow algebraically from `ρ > |j|` and are not restated.

The nonzero pullback of the gravitational symplectic form to the family, and the fact that the
deformation is not a spatial diffeomorphism, are `FLRW/SymplecticForm.lean`, where
`exists_deformedData_annulus_admPotential` adds them to `exists_deformedData_annulus`. That the
causal past of the central observer meets the initial slice only where these data are the FLRW
data is `FLRW/Spacetime.lean`.

* `PseudoRiemannian.FLRW.roundMetric ha`: the round metric `γ̄` of radius `a`.
* `PseudoRiemannian.FLRW.axialSum a ψ q`: the deformation `Σ qᵢ Uᵢ`.
* `PseudoRiemannian.FLRW.deformedMetric ha hψ q`: the metric `γ(q) = γ̄ + Σ qᵢ Uᵢ`.
* `PseudoRiemannian.FLRW.deformedShear ha hψ q p`: `S(q, p) = TF_{γ(q)} (Σ pᵢ Uᵢ)`.
* `PseudoRiemannian.FLRW.deformedDensity`, `deformedCurrent`: the dust densities `ρ`, `j`.

## ii. Key results

* `PseudoRiemannian.FLRW.eventually_isDeformationPos`, `deformedMetric_metric`: `γ(q)` is the
  Riemannian metric `γ̄ + Σ qᵢ Uᵢ` for small `q`.
* `PseudoRiemannian.FLRW.satisfiesConstraints_deformed`: exact constraint data for every
  `(q, p)`.
* `PseudoRiemannian.FLRW.eventually_deformedDensity_pos`: strictly positive timelike dust,
  `0 < ρ` and `|j|² < ρ²` on all of `S³`, for `(q, p)` near `0`.
* `PseudoRiemannian.FLRW.deformedData_eq_of_notMem`: FLRW data off the seeds' supports.
* `PseudoRiemannian.FLRW.eventually_deformedData`: the three together.
* `PseudoRiemannian.FLRW.exists_deformedData_annulus`: deformed constraint data with strictly
  positive timelike dust, equal to the FLRW data outside an annulus.

## iii. Table of contents

- A. The deformed metrics
- B. Constraint completion
- C. Locality: FLRW data off the seeds
- D. Positive timelike dust
- E. The deformed data in an annulus

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press (1984).
-/

public section

open Bundle Set Filter PseudoRiemannian
open scoped Manifold ContDiff Topology EuclideanSpace Real

namespace PseudoRiemannian.FLRW

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-!
## A. The deformed metrics
-/

@[expose] public section

/-- The _round metric_ `γ̄ = a² h_{S³}` of the closed FLRW slice: the metric induced on the unit
sphere by `p ↦ a p`. -/
noncomputable abbrev roundMetric {a : ℝ} (ha : a ≠ 0) : PseudoRiemannianMetric (𝓡 3) ∞ S³ :=
  (isQuadricImmersion_smul_coe_sphere (V := ℝ⁴) (n := 3) ha).metric

end

/-- `γ̄(v, v) = ‖dι v‖²`, `ι = a •`. -/
lemma roundMetric_apply_self {a : ℝ} (ha : a ≠ 0) (p : S³) (v : TangentSpace (𝓡 3) p) :
    (roundMetric ha).pseudoInner p v v = ‖mvfderiv (𝓡 3) (fun p : S³ ↦ a • (p : ℝ⁴)) p v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  exact (isQuadricImmersion_smul_coe_sphere (V := ℝ⁴) (n := 3) ha).inner_metric p v v

/-- The round metric is Riemannian. -/
lemma roundMetric_pos {a : ℝ} (ha : a ≠ 0) (p : S³) {v : TangentSpace (𝓡 3) p} (hv : v ≠ 0) :
    0 < (roundMetric ha).pseudoInner p v v := by
  rw [roundMetric_apply_self ha]
  refine pow_pos (norm_pos_iff.mpr fun h0 ↦ hv ?_) 2
  refine (isQuadricImmersion_smul_coe_sphere (V := ℝ⁴) (n := 3) ha).eq_zero_of_inner_mvfderiv
    fun w ↦ ?_
  rw [h0, pseudoInner_zero_left]

/-- The deformations are bounded by the round metric: on the compact `S³`,
`|U(v, v)| ≤ C γ̄(v, v)` for a `C¹` seed. -/
lemma exists_abs_axialTT_le {a : ℝ} (ha : a ≠ 0) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∃ C, 0 ≤ C ∧ ∀ (p : S³) (v : TangentSpace (𝓡 3) p),
      |axialTT a ψ p v v| ≤ C * (roundMetric ha).pseudoInner p v v := by
  have hψ' : ContDiff ℝ (0 + 1) ψ := by simpa using hψ
  have hT : Continuous fun p : S³ ↦ axialForm (EuclideanSpace.single 0 1 : ℝ⁴) axialGenerators
      (axialRadial (a ^ 2) 1 3 ψ) (axialAngular (a ^ 2) 1 3 ψ) (a • (p : ℝ⁴)) :=
    (contDiff_axialForm (contDiff_axialRadial hψ') (contDiff_axialAngular hψ')).continuous.comp
      (continuous_subtype_val.const_smul a)
  obtain ⟨C, hC0, hC⟩ := ContinuousLinearMap.exists_abs_apply_self_le hT
  exact ⟨C, hC0, fun p v ↦ by rw [roundMetric_apply_self ha]; exact hC p _⟩

variable {k : ℕ}

@[expose] public section

/-- The deformation `Σ qᵢ Uᵢ` of seeds `ψᵢ` with parameters `qᵢ`. -/
noncomputable def axialSum (a : ℝ) (ψ : Fin k → ℝ → ℝ) (q : Fin k → ℝ) (p : S³) :
    TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] ℝ :=
  ∑ i, q i • axialTT a (ψ i) p

/-- `γ̄ + Σ qᵢ Uᵢ` is positive definite. -/
def IsDeformationPos {a : ℝ} (ha : a ≠ 0) (ψ : Fin k → ℝ → ℝ) (q : Fin k → ℝ) : Prop :=
  ∀ (p : S³) (v : TangentSpace (𝓡 3) p), v ≠ 0 →
    0 < (roundMetric ha).pseudoInner p v v + axialSum a ψ q p v v

end

/-- The deformation on vectors. -/
lemma axialSum_apply (a : ℝ) (ψ : Fin k → ℝ → ℝ) (q : Fin k → ℝ) (p : S³)
    (v w : TangentSpace (𝓡 3) p) : axialSum a ψ q p v w = ∑ i, q i * axialTT a (ψ i) p v w := by
  simp [axialSum]

/-- The deformation with zero parameters vanishes. -/
lemma axialSum_zero_left {a : ℝ} (ψ : Fin k → ℝ → ℝ) (x : S³) : axialSum a ψ 0 x = 0 := by
  ext v w
  rw [axialSum_apply]
  simp

/-- The deformation is symmetric. -/
lemma axialSum_comm (a : ℝ) (ψ : Fin k → ℝ → ℝ) (q : Fin k → ℝ) (p : S³)
    (v w : TangentSpace (𝓡 3) p) : axialSum a ψ q p v w = axialSum a ψ q p w v := by
  simp only [axialSum_apply, axialTT_comm a _ p v w]

/-- The deformation is smooth for smooth seeds. -/
lemma contMDiff_axialSum (a : ℝ) {ψ : Fin k → ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (q : Fin k → ℝ) :
    ContMDiff (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (E := fun p : S³ ↦ TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] ℝ) p
        (axialSum a ψ q p)) :=
  ContMDiff.sum_section fun i _ ↦ (contMDiff_axialTT a (hψ i)).const_smul_section

/-- The deformed metrics are Riemannian for small parameters: on the compact `S³`,
`|Uᵢ(v, v)| ≤ Cᵢ γ̄(v, v)`, so `γ̄ + Σ qᵢ Uᵢ` is positive definite for `Σ |qᵢ| Cᵢ < 1`. -/
lemma eventually_isDeformationPos {a : ℝ} (ha : a ≠ 0) {ψ : Fin k → ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ 1 (ψ i)) : ∀ᶠ q in 𝓝 (0 : Fin k → ℝ), IsDeformationPos ha ψ q := by
  choose C hC0 hC using fun i ↦ exists_abs_axialTT_le ha (hψ i)
  have hcont : Continuous fun q : Fin k → ℝ ↦ ∑ i, |q i| * C i := by fun_prop
  have h0 : (fun q : Fin k → ℝ ↦ ∑ i, |q i| * C i) 0 < 1 := by simp
  filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const h0] with q hq p v hv
  have hg := roundMetric_pos ha p hv
  have hb : |axialSum a ψ q p v v| ≤ (∑ i, |q i| * C i) * (roundMetric ha).pseudoInner p v v := by
    rw [axialSum_apply, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC i p v) (abs_nonneg _)
  have h1 : (∑ i, |q i| * C i) * (roundMetric ha).pseudoInner p v v <
    (roundMetric ha).pseudoInner p v v :=
    by nlinarith
  linarith [neg_abs_le (axialSum a ψ q p v v)]

@[expose] public section

open Classical in
/-- The _deformed metrics_ `γ(q) = γ̄ + Σ qᵢ Uᵢ` of the closed FLRW slice, where positive definite
(for small `q`, `eventually_isDeformationPos`), and `γ̄` otherwise. -/
noncomputable def deformedMetric {a : ℝ} (ha : a ≠ 0) {ψ : Fin k → ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (q : Fin k → ℝ) : PseudoRiemannianMetric (𝓡 3) ∞ S³ :=
  if hq : IsDeformationPos ha ψ q then
    (roundMetric ha).add (axialSum a ψ q) (axialSum_comm a ψ q) (contMDiff_axialSum a hψ q)
      fun p v hv ↦ by
        by_contra h0
        exact (hq p v h0).ne' (hv v)
  else roundMetric ha

end

/-- The deformed metric is `γ̄ + Σ qᵢ Uᵢ` where positive definite. -/
lemma deformedMetric_metric {a : ℝ} (ha : a ≠ 0) {ψ : Fin k → ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) {q : Fin k → ℝ} (hq : IsDeformationPos ha ψ q) (p : S³) :
    (deformedMetric ha hψ q).pseudoInner p = (roundMetric ha).pseudoInner p + axialSum a ψ q p := by
  simp only [deformedMetric, hq, ↓reduceDIte]
  rfl

/-- The deformed metric is round where the deformation vanishes. -/
lemma deformedMetric_metric_of_axialSum_eq_zero {a : ℝ} (ha : a ≠ 0) {ψ : Fin k → ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) {q : Fin k → ℝ} {x : S³}
    (hx : axialSum a ψ q x = 0) :
    (deformedMetric ha hψ q).pseudoInner x = (roundMetric ha).pseudoInner x := by
  unfold deformedMetric
  split_ifs with hq
  · ext v w
    have h := DFunLike.congr_fun (DFunLike.congr_fun hx v) w
    change (roundMetric ha).pseudoInner x v w + axialSum a ψ q x v w =
      (roundMetric ha).pseudoInner x v w
    rw [h]
    exact add_zero _
  · rfl

@[expose] public section

/-- The trace-free _shear_ `S(q, p) = TF_{γ(q)} (Σ pᵢ Uᵢ) = Σ pᵢ TF_{γ(q)} Uᵢ`, with
`TF_γ U = U - (tr_γ U / 3) γ`. -/
noncomputable def deformedShear {a : ℝ} (ha : a ≠ 0) {ψ : Fin k → ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (q p : Fin k → ℝ) (x : S³) :
    TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
  letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  axialSum a ψ p x -
    ((PseudoInnerProductSpace.metricTrace (axialSum a ψ p x) / 3) •
      PseudoInnerProductSpace.pseudoInnerSL : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ]
        ℝ)

end

variable {a : ℝ} (ha : a ≠ 0) {ψ : Fin k → ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))

/-- The shear is trace-free for `γ(q)`. -/
lemma metricTrace_deformedShear (q p : Fin k → ℝ) (x : S³) :
    letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace
    PseudoInnerProductSpace.metricTrace (deformedShear ha hψ q p x) = 0 := by
  let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  have h3 : (Module.finrank ℝ (TangentSpace (𝓡 3) x) : ℝ) = 3 := by
    rw [show Module.finrank ℝ (TangentSpace (𝓡 3) x) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) from rfl, finrank_euclideanSpace_fin]
    norm_num
  rw [deformedShear, PseudoInnerProductSpace.metricTrace_sub,
    PseudoInnerProductSpace.metricTrace_smul_pseudoInnerSL, h3]
  ring

/-- The shear is smooth. -/
lemma contMDiff_deformedShear (q p : Fin k → ℝ) :
    letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace
    ContMDiff (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (E := fun x : S³ ↦ TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) x
        (deformedShear ha hψ q p x)) := by
  let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  exact contMDiff_sub_metricTrace_div_smul_pseudoInnerSL 3
    (contMDiff_axialSum a hψ p)

/-- The shear vanishes where the deformation `Σ pᵢ Uᵢ` does. -/
lemma deformedShear_of_axialSum_eq_zero (q : Fin k → ℝ) {p : Fin k → ℝ} {x : S³}
    (hx : axialSum a ψ p x = 0) : deformedShear ha hψ q p x = 0 := by
  let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  have htr : PseudoInnerProductSpace.metricTrace (axialSum a ψ p x) = 0 := by
    rw [hx, PseudoInnerProductSpace.metricTrace_zero]
  ext v w
  have h := DFunLike.congr_fun (DFunLike.congr_fun hx v) w
  change axialSum a ψ p x v w - PseudoInnerProductSpace.metricTrace (axialSum a ψ p x) / 3 *
    PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) v w = 0
  rw [h, htr]
  simp

/-!
## B. Constraint completion
-/

@[expose] public section

/-- The dust energy density `ρ = (scal_{γ(q)} - 2Λ + 2K₀² / 3 - |S(q, p)|²) / (16πG)` with
`K₀ = -3H₀`: the energy density for which `(γ(q), -H₀ γ(q) + S(q, p))` satisfies the
Hamiltonian constraint. -/
noncomputable def deformedDensity (Λ G H₀ : ℝ) (q p : Fin k → ℝ) (x : S³) : ℝ :=
  letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  ((CovariantDerivative.pseudoLeviCivitaConnection (𝓡 3) S³).scalarCurvature x + 6 * H₀ ^ 2 -
    PseudoInnerProductSpace.metricNormSq (deformedShear ha hψ q p x) - 2 * Λ) / (16 * π * G)

/-- The dust momentum density `j = div_{γ(q)} S(q, p) / (8πG)`: the momentum density for which
`(γ(q), -H₀ γ(q) + S(q, p))` satisfies the momentum constraint. -/
noncomputable def deformedCurrent (G : ℝ) (q p : Fin k → ℝ) (x : S³) :
    TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
  letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  (8 * π * G)⁻¹ •
    (CovariantDerivative.pseudoLeviCivitaConnection (𝓡 3) S³).divergenceBilin
      (deformedShear ha hψ q p) x

end

/-- The deformed data are exact constraint data: for every `(q, p)`,
`(γ(q), -H₀ γ(q) + S(q, p))` satisfies the Einstein constraint equations with cosmological
constant `Λ`, coupling `8πG` and the dust densities `ρ`, `j`. -/
lemma satisfiesConstraints_deformed {G : ℝ} (hG : G ≠ 0) (Λ H₀ : ℝ) (q p : Fin k → ℝ) :
    letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace
    SatisfiesConstraints (𝓡 3) S³
      (fun x ↦ ((-H₀) • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) + deformedShear ha hψ q p x)
      Λ (8 * π * G) (deformedDensity ha hψ Λ G H₀ q p) (deformedCurrent ha hψ G q p) := by
  let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  have hκ : 8 * π * G ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG
  have h := satisfiesConstraints_smul_pseudoInnerSL_add_smul (I := 𝓡 3) (M := S³) hκ (-H₀) 1 Λ
    (S := deformedShear ha hψ q p) (metricTrace_deformedShear ha hψ q p)
    (fun x ↦ (contMDiff_deformedShear ha hψ q p x).mdifferentiableAt (by simp))
  simp only [one_smul, finrank_euclideanSpace_fin, one_pow, one_mul, one_div] at h
  convert h using 2 with x x
  · simp only [deformedDensity]
    push_cast
    ring
  · rfl

/-!
## C. Locality: FLRW data off the seeds
-/

/-- The scalar curvature of `γ(q)` is the round one, `6 / a²`, where the deformation vanishes
near `x`. -/
lemma scalarCurvature_deformedMetric {q : Fin k → ℝ} {x : S³}
    (hx : ∀ᶠ y in 𝓝 x, axialSum a ψ q y = 0) :
    (letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace;
      (CovariantDerivative.pseudoLeviCivitaConnection (𝓡 3) S³).scalarCurvature x) = 6 / a ^ 2 := by
  refine (scalarCurvature_congr_of_eventuallyEq (g₂ := roundMetric ha)
    (hx.mono fun y hy ↦ deformedMetric_metric_of_axialSum_eq_zero ha hψ hy)).trans ?_
  let _ := (roundMetric ha).toPseudoInnerProductSpace
  have := scalarCurvature_smul_coe_sphere (V := ℝ⁴) (n := 3) ha
    (CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (𝓡 3)) x
  rw [this]
  norm_num

/-- The density is `ρ₀` where `γ(q)` is round near `x` and the shear vanishes at `x`. -/
lemma deformedDensity_of_eventually {Λ G H₀ ρ₀ : ℝ} (hG : G ≠ 0)
    (hH₀ : H₀ ^ 2 = Λ / 3 - (a ^ 2)⁻¹ + 8 * π * G * ρ₀ / 3) {q p : Fin k → ℝ} {x : S³}
    (hq : ∀ᶠ y in 𝓝 x, axialSum a ψ q y = 0) (hp : axialSum a ψ p x = 0) :
    deformedDensity ha hψ Λ G H₀ q p x = ρ₀ := by
  have hs := scalarCurvature_deformedMetric ha hψ hq
  let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  simp only [deformedDensity] at hs ⊢
  rw [hs, deformedShear_of_axialSum_eq_zero ha hψ q hp]
  rw [PseudoInnerProductSpace.metricNormSq_zero]
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hκ : 16 * π * G ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG
  field_simp
  rw [hH₀]
  field_simp
  ring

/-- The current vanishes where the shear vanishes near `x`. -/
lemma deformedCurrent_of_eventually (G : ℝ) (q : Fin k → ℝ) {p : Fin k → ℝ} {x : S³}
    (hp : ∀ᶠ y in 𝓝 x, axialSum a ψ p y = 0) : deformedCurrent ha hψ G q p x = 0 := by
  let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  have hS := (contMDiff_deformedShear ha hψ q p x).mdifferentiableAt (by simp)
  have h0 := CovariantDerivative.divergenceBilin_eq_zero_of_eventually
    (cov := CovariantDerivative.pseudoLeviCivitaConnection (𝓡 3) S³) hS
    (hp.mono fun y hy ↦ deformedShear_of_axialSum_eq_zero ha hψ q hy)
  simp only [deformedCurrent]
  rw [h0, smul_zero]

/-- The deformations vanish near every point outside the bands of the seeds. -/
lemma eventually_axialSum_eq_zero {x : S³} (hx : ∀ i, a * (x : ℝ⁴) 0 ∉ tsupport (ψ i))
    (q : Fin k → ℝ) : ∀ᶠ y in 𝓝 x, axialSum a ψ q y = 0 := by
  have hc : Continuous fun y : S³ ↦ a * (y : ℝ⁴) 0 :=
    continuous_const.mul ((EuclideanSpace.proj (0 : Fin 4)).continuous.comp continuous_subtype_val)
  have hopen : IsOpen {y : S³ | ∀ i, a * (y : ℝ⁴) 0 ∉ tsupport (ψ i)} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ (isClosed_tsupport (ψ i)).isOpen_compl.preimage hc
  filter_upwards [hopen.mem_nhds hx] with y hy
  ext v w
  rw [axialSum_apply]
  simp [axialTT_eq_zero (hy _)]

/-- The deformed data are the FLRW data off the supports of the seeds: where no seed's band
reaches, `γ(q) = γ̄`, `S(q, p) = 0` (so `K = -H₀ γ̄`), `ρ = ρ₀` and `j = 0`, for every `(q, p)`. -/
lemma deformedData_eq_of_notMem {Λ G H₀ ρ₀ : ℝ} (hG : G ≠ 0)
    (hH₀ : H₀ ^ 2 = Λ / 3 - (a ^ 2)⁻¹ + 8 * π * G * ρ₀ / 3) (q p : Fin k → ℝ) {x : S³}
    (hx : ∀ i, a * (x : ℝ⁴) 0 ∉ tsupport (ψ i)) :
    (deformedMetric ha hψ q).pseudoInner x = (roundMetric ha).pseudoInner x ∧
      deformedShear ha hψ q p x = 0 ∧ deformedDensity ha hψ Λ G H₀ q p x = ρ₀ ∧
      deformedCurrent ha hψ G q p x = 0 :=
  ⟨deformedMetric_metric_of_axialSum_eq_zero ha hψ (eventually_axialSum_eq_zero hx q).self_of_nhds,
    deformedShear_of_axialSum_eq_zero ha hψ q (eventually_axialSum_eq_zero hx p).self_of_nhds,
    deformedDensity_of_eventually ha hψ hG hH₀ (eventually_axialSum_eq_zero hx q)
      (eventually_axialSum_eq_zero hx p).self_of_nhds,
    deformedCurrent_of_eventually ha hψ G q (eventually_axialSum_eq_zero hx p)⟩

/-!
## D. Positive timelike dust
-/

/-- The square `⟪♯ j, ♯ j⟫` of the dust momentum density is `|div S|² / (8πG)²`. -/
lemma inner_sharpL_deformedCurrent (G : ℝ) (q p : Fin k → ℝ) (x : S³) :
    (letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace;
      pseudoInner ℝ (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) x)
          (deformedCurrent ha hψ G q p x))
        (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) x) (deformedCurrent ha hψ G q p x))) =
      (8 * π * G)⁻¹ ^ 2 * (letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace;
        pseudoInner ℝ (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) x)
            ((CovariantDerivative.pseudoLeviCivitaConnection (𝓡 3) S³).divergenceBilin
              (deformedShear ha hψ q p) x))
          (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) x)
            ((CovariantDerivative.pseudoLeviCivitaConnection (𝓡 3) S³).divergenceBilin
              (deformedShear ha hψ q p) x))) := by
  let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  simp only [deformedCurrent, map_smul, pseudoInner_smul_left,
    pseudoInner_smul_right]
  simp only [conj_trivial]
  ring

/-- Strictly positive timelike dust for small parameters: for
`(q, p)` near `0`, `0 < ρ` and `⟪♯ j, ♯ j⟫_{γ(q)} < ρ²` on all of `S³`. At `(q, p) = 0` the data
are the FLRW data, with `ρ = ρ₀ > 0` and `j = 0`; `ρ` and `|j|²` are continuous in `((q, p), x)`
(`PseudoRiemannian.continuousAt_perturbation`), and `S³` is compact. -/
lemma eventually_deformedDensity_pos {Λ G H₀ ρ₀ : ℝ} (hG : G ≠ 0) (hρ₀ : 0 < ρ₀)
    (hH₀ : H₀ ^ 2 = Λ / 3 - (a ^ 2)⁻¹ + 8 * π * G * ρ₀ / 3) :
    ∀ᶠ qp : (Fin k → ℝ) × (Fin k → ℝ) in 𝓝 0, ∀ x : S³,
      0 < deformedDensity ha hψ Λ G H₀ qp.1 qp.2 x ∧
      (letI := (deformedMetric ha hψ qp.1).toPseudoInnerProductSpace;
        pseudoInner ℝ (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) x)
            (deformedCurrent ha hψ G qp.1 qp.2 x))
          (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) x)
            (deformedCurrent ha hψ G qp.1 qp.2 x))) <
        deformedDensity ha hψ Λ G H₀ qp.1 qp.2 x ^ 2 := by
  have hg : ∀ᶠ q in 𝓝 (0 : Fin k → ℝ), ∀ x, (deformedMetric ha hψ q).pseudoInner x =
      (roundMetric ha).pseudoInner x + ∑ i, q i • axialTT a (ψ i) x :=
    (eventually_isDeformationPos ha fun i ↦ (hψ i).of_le (by simp)).mono fun q hq x ↦
      deformedMetric_metric ha hψ hq x
  have hcont (x₀ : S³) := continuousAt_perturbation (roundMetric ha)
    (fun i ↦ axialTT a (ψ i)) (fun i ↦ contMDiff_axialTT a (hψ i)) (deformedMetric ha hψ) hg
    (fun qp ↦ deformedShear ha hψ qp.1 qp.2) 3 (fun _ _ ↦ rfl)
    (fun qp x ↦ (contMDiff_deformedShear ha hψ qp.1 qp.2 x).mdifferentiableAt (by simp)) 0 x₀
  have hF (x₀ : S³) : ContinuousAt (fun y : ((Fin k → ℝ) × (Fin k → ℝ)) × S³ ↦
      deformedDensity ha hψ Λ G H₀ y.1.1 y.1.2 y.2) ((0, 0), x₀) :=
    ((((hcont x₀).1.add continuousAt_const).sub (hcont x₀).2.1).sub continuousAt_const).div_const _
  have hJ (x₀ : S³) : ContinuousAt (fun y : ((Fin k → ℝ) × (Fin k → ℝ)) × S³ ↦
      (letI := (deformedMetric ha hψ y.1.1).toPseudoInnerProductSpace;
        pseudoInner ℝ (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) y.2)
            (deformedCurrent ha hψ G y.1.1 y.1.2 y.2))
          (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) y.2)
            (deformedCurrent ha hψ G y.1.1 y.1.2 y.2)))) ((0, 0), x₀) := by
    refine ((hcont x₀).2.2.const_mul ((8 * π * G)⁻¹ ^ 2)).congr (Eventually.of_forall fun y ↦ ?_)
    exact (inner_sharpL_deformedCurrent ha hψ G y.1.1 y.1.2 y.2).symm
  have hF0 (x : S³) : deformedDensity ha hψ Λ G H₀ 0 0 x = ρ₀ :=
    deformedDensity_of_eventually ha hψ hG hH₀
      (Eventually.of_forall fun y ↦ axialSum_zero_left ψ y) (axialSum_zero_left ψ x)
  have hJ0 (x : S³) : deformedCurrent ha hψ G 0 0 x = 0 :=
    deformedCurrent_of_eventually ha hψ G 0 (Eventually.of_forall fun y ↦ axialSum_zero_left ψ y)
  have key : ∀ x₀ ∈ (univ : Set S³), ∀ᶠ y : ((Fin k → ℝ) × (Fin k → ℝ)) × S³ in 𝓝 (0, x₀),
      0 < deformedDensity ha hψ Λ G H₀ y.1.1 y.1.2 y.2 ∧
      (letI := (deformedMetric ha hψ y.1.1).toPseudoInnerProductSpace;
        pseudoInner ℝ (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) y.2)
            (deformedCurrent ha hψ G y.1.1 y.1.2 y.2))
          (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) y.2)
            (deformedCurrent ha hψ G y.1.1 y.1.2 y.2))) <
        deformedDensity ha hψ Λ G H₀ y.1.1 y.1.2 y.2 ^ 2 := by
    intro x₀ _
    have h1 := continuousAt_const.eventually_lt (hF x₀) (by
      show (0 : ℝ) < deformedDensity ha hψ Λ G H₀ 0 0 x₀
      rw [hF0]
      exact hρ₀)
    have h2 := (hJ x₀).eventually_lt ((hF x₀).pow 2) (by
      show (letI := (deformedMetric ha hψ 0).toPseudoInnerProductSpace;
        pseudoInner ℝ (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) x₀)
            (deformedCurrent ha hψ G 0 0 x₀))
          (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) x₀)
            (deformedCurrent ha hψ G 0 0 x₀))) < deformedDensity ha hψ Λ G H₀ 0 0 x₀ ^ 2
      let _ := (deformedMetric ha hψ 0).toPseudoInnerProductSpace
      rw [hJ0, hF0, map_zero, pseudoInner_zero_left]
      positivity)
    exact h1.and h2
  exact (isCompact_univ.eventually_forall_of_forall_eventually key).mono fun qp h x ↦
    h x (mem_univ x)

/-!
## E. The deformed data in an annulus
-/

/-- Exact constraint data with strictly positive timelike dust: for `(q, p)` near `0`, the
deformed metric is `γ̄ + Σ qᵢ Uᵢ`, the data `(γ(q), -H₀ γ(q) + S(q, p), ρ, j)` satisfy the
Einstein constraint equations, and `0 < ρ`, `|j|² < ρ²` on all of `S³`. Off the seeds' supports
they are the FLRW data for every `(q, p)` (`deformedData_eq_of_notMem`). -/
lemma eventually_deformedData {Λ G H₀ ρ₀ : ℝ} (hG : G ≠ 0) (hρ₀ : 0 < ρ₀)
    (hH₀ : H₀ ^ 2 = Λ / 3 - (a ^ 2)⁻¹ + 8 * π * G * ρ₀ / 3) :
    ∀ᶠ qp : (Fin k → ℝ) × (Fin k → ℝ) in 𝓝 0,
      letI := (deformedMetric ha hψ qp.1).toPseudoInnerProductSpace
      (∀ x, (deformedMetric ha hψ qp.1).pseudoInner x =
        (roundMetric ha).pseudoInner x + axialSum a ψ qp.1 x) ∧
      SatisfiesConstraints (𝓡 3) S³
        (fun x ↦ ((-H₀) • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) +
            deformedShear ha hψ qp.1 qp.2 x)
        Λ (8 * π * G) (deformedDensity ha hψ Λ G H₀ qp.1 qp.2) (deformedCurrent ha hψ G qp.1 qp.2) ∧
      ∀ x : S³, 0 < deformedDensity ha hψ Λ G H₀ qp.1 qp.2 x ∧
        pseudoInner ℝ (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) x)
            (deformedCurrent ha hψ G qp.1 qp.2 x))
          (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) x)
            (deformedCurrent ha hψ G qp.1 qp.2 x)) <
          deformedDensity ha hψ Λ G H₀ qp.1 qp.2 x ^ 2 := by
  have hpos : ∀ᶠ qp : (Fin k → ℝ) × (Fin k → ℝ) in 𝓝 ((0 : Fin k → ℝ), (0 : Fin k → ℝ)),
      IsDeformationPos ha ψ qp.1 :=
    continuousAt_fst.eventually (eventually_isDeformationPos ha fun i ↦ (hψ i).of_le (by simp))
  filter_upwards [hpos, eventually_deformedDensity_pos ha hψ hG hρ₀ hH₀] with qp hq hd
  exact ⟨deformedMetric_metric ha hψ hq, satisfiesConstraints_deformed ha hψ hG Λ H₀ qp.1 qp.2,
    hd⟩

/-- Deformed closed-FLRW constraint data supported in an annulus: let the closed FLRW slice have
radius `a > 0`, density `ρ₀ > 0` and `H₀² = Λ / 3 - a⁻² + 8πG ρ₀ / 3`, and let
`0 ≤ χ₀ < χ₁ ≤ π`. For every `k` there are smooth seeds `ψ₁, …, ψ_k` whose deformations `Uᵢ` are
nonzero transverse-traceless tensors of `γ̄` with pairwise disjoint supports in disjoint
subannuli of `χ₀ < χ < χ₁`, such that
* for `(q, p) ∈ ℝᵏ × ℝᵏ` near `0`, the deformed data `γ(q) = γ̄ + Σ qᵢ Uᵢ`, `K = -H₀ γ(q) + S`,
  `S = TF_{γ(q)} (Σ pᵢ Uᵢ)`, with the densities `ρ = (scal_{γ(q)} - 2Λ + 6H₀² - |S|²) / (16πG)`
  and `j = div_{γ(q)} S / (8πG)`, are exact constraint data with strictly positive timelike
  dust, `0 < ρ` and `|j|² < ρ²`;
* for every `(q, p)`, outside the annulus the data are the FLRW data: `γ(q) = γ̄`, `K = -H₀ γ̄`,
  `ρ = ρ₀`, `j = 0`.
For `k = 1` this is a two-parameter family; for any `k`, `k` independent pairs `(qᵢ, pᵢ)` in
disjoint subannuli. The gravitational symplectic form is added in
`exists_deformedData_annulus_admPotential`. -/
lemma exists_deformedData_annulus {a : ℝ} (ha : 0 < a) {χ₀ χ₁ : ℝ} (h₀ : 0 ≤ χ₀)
    (h₀₁ : χ₀ < χ₁) (h₁ : χ₁ ≤ π) {Λ G H₀ ρ₀ : ℝ} (hG : G ≠ 0) (hρ₀ : 0 < ρ₀)
    (hH₀ : H₀ ^ 2 = Λ / 3 - (a ^ 2)⁻¹ + 8 * π * G * ρ₀ / 3) (k : ℕ) :
    ∃ ψ : Fin k → ℝ → ℝ, ∃ hψ : ∀ i, ContDiff ℝ ∞ (ψ i),
      (∀ i, ∃ p : S³, axialTT a (ψ i) p ≠ 0) ∧
      (letI := (roundMetric ha.ne').toPseudoInnerProductSpace
        ∀ i, IsTransverseTraceless (𝓡 3) S³ (axialTT a (ψ i))) ∧
      (∀ i j (p : S³), i ≠ j → axialTT a (ψ i) p = 0 ∨ axialTT a (ψ j) p = 0) ∧
      (∀ᶠ qp : (Fin k → ℝ) × (Fin k → ℝ) in 𝓝 0,
        letI := (deformedMetric ha.ne' hψ qp.1).toPseudoInnerProductSpace
        (∀ x, (deformedMetric ha.ne' hψ qp.1).pseudoInner x =
          (roundMetric ha.ne').pseudoInner x + axialSum a ψ qp.1 x) ∧
        SatisfiesConstraints (𝓡 3) S³
          (fun x ↦ ((-H₀) • PseudoInnerProductSpace.pseudoInnerSL :
            TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) +
              deformedShear ha.ne' hψ qp.1 qp.2 x)
          Λ (8 * π * G) (deformedDensity ha.ne' hψ Λ G H₀ qp.1 qp.2)
          (deformedCurrent ha.ne' hψ G qp.1 qp.2) ∧
        ∀ x : S³, 0 < deformedDensity ha.ne' hψ Λ G H₀ qp.1 qp.2 x ∧
          pseudoInner ℝ (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) x)
              (deformedCurrent ha.ne' hψ G qp.1 qp.2 x))
            (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) x)
              (deformedCurrent ha.ne' hψ G qp.1 qp.2 x)) <
            deformedDensity ha.ne' hψ Λ G H₀ qp.1 qp.2 x ^ 2) ∧
      ∀ (q p : Fin k → ℝ) (x : S³),
        ¬(χ₀ < Real.arccos ((x : ℝ⁴) 0) ∧ Real.arccos ((x : ℝ⁴) 0) < χ₁) →
        (deformedMetric ha.ne' hψ q).pseudoInner x = (roundMetric ha.ne').pseudoInner x ∧
          deformedShear ha.ne' hψ q p x = 0 ∧ deformedDensity ha.ne' hψ Λ G H₀ q p x = ρ₀ ∧
          deformedCurrent ha.ne' hψ G q p x = 0 := by
  obtain ⟨ψ, hψ, hne, hsupp, hdisj⟩ := exists_seed_subannuli ha h₀ h₀₁ h₁ k
  have hmem (i : Fin k) (p : S³) (hp : axialTT a (ψ i) p ≠ 0) :
      a * (p : ℝ⁴) 0 ∈ tsupport (ψ i) := by
    by_contra h
    exact hp (axialTT_eq_zero h)
  refine ⟨ψ, hψ, hne, ?_, fun i j p hij ↦ ?_, eventually_deformedData ha.ne' hψ hG hρ₀ hH₀,
    fun q p x hx ↦ deformedData_eq_of_notMem ha.ne' hψ hG hH₀ q p fun i hi ↦
      hx (arccos_mem_Ioo_of_mul_mem_Ioo ha h₀ h₀₁ h₁ (hsupp i hi))⟩
  · let _ := (roundMetric ha.ne').toPseudoInnerProductSpace
    exact fun i ↦ isTransverseTraceless_axialTT ha.ne' ((hψ i).of_le (by simp))
  · by_contra hcon
    obtain ⟨hpi, hpj⟩ := not_or.mp hcon
    exact Set.disjoint_left.mp (hdisj i j hij) (hmem i p hpi) (hmem j p hpj)

end PseudoRiemannian.FLRW
