/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Wick
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EnergyCondition
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Killing
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Laplacian
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.StressEnergy

/-!
# Scalar wave currents and the dominant energy condition

`divergence_waveCurrent_sub_torsion` accounts for torsion in both the Hessian and the
  deformation tensor.

## i. Overview

`divergence_waveCurrent` specializes to the metric wave operator.

## ii. Key results

* `dominantEnergyCondition_scalarFieldStress` uses positive timelike square. In this convention
  the nonnegative potential energy is `-V` since the stress contains `-V g`.
* `wickForm_le_scalarFieldStress` bounds all first derivatives in the normal frame.
  The estimate is uniform on compact sets of co-oriented timelike pairs.

## iii. Table of contents

- A. Scalar wave currents and the dominant energy condition

## iv. References

* E. Minguzzi, *Lorentzian causality theory* (2019), Theorem 1.2 (opposite metric sign).
* C. Bär, N. Ginoux and F. Pfäffle, *Wave Equations on Lorentzian Manifolds and
  Quantization*, §3.2 (Cauchy problem).
-/

/-!
## A. Scalar wave currents and the dominant energy condition
-/

public section

open Bundle PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {φ : M → ℝ} {V : ℝ → ℝ} {X : Π x : M, TangentSpace I x} {x : M}

variable (I) in
/-- The energy current obtained by raising the free index of the scalar stress. -/
@[expose] noncomputable def waveCurrent (φ : M → ℝ) (V : ℝ → ℝ) (X : Π x : M, TangentSpace I x)
    (x : M) : TangentSpace I x :=
  sharpL _ (scalarFieldStress I φ V x (X x))

/-- The normal component of the current is the mixed stress. -/
@[simp] lemma inner_waveCurrent_left (v : TangentSpace I x) :
    pseudoInner ℝ (waveCurrent I φ V X x) v = scalarFieldStress I φ V x (X x) v :=
  pseudoInner_sharpL_left _ _

section Divergence

variable [IsManifold I 2 M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- Pointwise differentiability of the stress only needs differentiability of the potential
at the field value. -/
lemma mdifferentiableAt_scalarFieldStress (hφ : CMDiffAt 2 φ x)
    (hV : DifferentiableAt ℝ V (φ x)) :
    MDiffAt (TB% scalarFieldStress I φ V) x := by
  have hd := (CovariantDerivative.contMDiffAt_trivial (n := 1) hφ).mdifferentiableAt one_ne_zero
  have hg := hφ.mdifferentiableAt_gradient
  have hq : MDiffAt (fun y ↦ pseudoInner ℝ (gradient I φ y) (gradient I φ y) / 2) x :=
    DifferentiableAt.comp_mdifferentiableAt (g := fun t : ℝ ↦ t / 2)
      (f := fun y ↦ pseudoInner ℝ (gradient I φ y) (gradient I φ y))
      (differentiableAt_id.div_const 2) (hg.pseudoInner_bundle hg)
  have hv := hV.comp_mdifferentiableAt (hφ.mdifferentiableAt two_ne_zero)
  exact mdifferentiableAt_sub_section (hd.smulRight_bundle hd)
    ((hq.add hv).smul_section (CovariantDerivative.mdifferentiableAt_pseudoInnerSL x))

/-- A `C²` field, `C¹` potential along it and `C¹` multiplier give a `C¹` current. -/
lemma contMDiffAt_waveCurrent (hφ : CMDiffAt 2 φ x)
    (hV : CMDiffAt 1 (fun y ↦ V (φ y)) x) (hX : CMDiffAt 1 (T% X) x) :
    CMDiffAt 1 (T% (waveCurrent I φ V X)) x := by
  have hd := CovariantDerivative.contMDiffAt_trivial (n := 1) hφ
  have hg := hφ.gradient (n := 1)
  have hq : CMDiffAt 1 (fun y ↦ pseudoInner ℝ (gradient I φ y) (gradient I φ y) / 2) x := by
    simp only [div_eq_mul_inv]
    exact (hg.pseudoInner_bundle hg).mul contMDiffAt_const
  have hT : CMDiffAt 1 (TB% scalarFieldStress I φ V) x :=
    (hd.smulRight_bundle hd).sub_section ((hq.add hV).smul_section
      (contMDiff_pseudoInnerSL I 1 E (TangentSpace I : M → Type _) x))
  exact (hT.clm_bundle_apply hX).sharpL_bundle

/-- The multiplier identity for a metric connection. Besides the skew Hessian term there is
a contraction with `g(Tor(X, ·), ·)` when the deformation is written as a Lie derivative. -/
lemma divergence_waveCurrent_sub_torsion (hcov : cov.IsPseudoMetricCompatible)
    (hφ : CMDiffAt 2 φ x) (hV : DifferentiableAt ℝ V (φ x)) (hX : MDiffAt (T% X) x) :
    cov.divergence (waveCurrent I φ V X) x =
      (cov.divergence (gradient I φ) x - deriv V (φ x)) * mvfderiv I φ x (X x) -
        mvfderiv I φ x (cov.torsion x (gradient I φ x) (X x)) +
        2⁻¹ * metricInner (scalarFieldStress I φ V x) (lieDerivativeMetric I X x) -
        metricInner (scalarFieldStress I φ V x)
          ((pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) ∘L
            cov.torsion x (X x)) := by
  let g : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := pseudoInnerSL
  let A := g ∘L cov X x
  let B := g ∘L cov.torsion x (X x)
  have hs : (scalarFieldStress I φ V x).toBilinForm.IsSymm :=
    ⟨scalarFieldStress_apply_comm⟩
  have hz := metricInner_eq_zero_of_symm_of_antisymm hs
    (k := (2 : ℝ) • (A + B) - lieDerivativeMetric I X x) fun u w ↦ by
      simp only [sub_apply, smul_apply, add_apply, smul_eq_mul, A, B, g,
        ContinuousLinearMap.comp_apply,
        lieDerivativeMetric_eq_cov_add_torsion hcov hX,
        real_pseudoInner_comm (cov X x w) u, real_pseudoInner_comm (cov X x u) w,
        real_pseudoInner_comm (cov.torsion x (X x) w) u,
        real_pseudoInner_comm (cov.torsion x (X x) u) w]
      rw [pseudoInnerSL_apply, pseudoInnerSL_apply, pseudoInnerSL_apply, pseudoInnerSL_apply]
      ring
  rw [metricInner_sub_right, metricInner_smul_right, metricInner_add_right] at hz
  unfold waveCurrent
  rw [hcov.divergence_sharpL (mdifferentiableAt_scalarFieldStress hφ hV) hX,
    hcov.divergenceBilin_scalarFieldStress_sub_torsion hφ hV, sub_apply, smul_apply,
    smul_eq_mul, ContinuousLinearMap.comp_apply,
    ← metricInner_pseudoInnerSL_comp_of_symm_left hs]
  dsimp only [A, B, g] at hz
  linarith only [hz]

/-- The wave multiplier identity in any signature for any Levi-Civita connection. -/
lemma divergence_waveCurrent (hcov : cov.IsPseudoLeviCivitaConnection)
    (hφ : CMDiffAt 2 φ x) (hV : DifferentiableAt ℝ V (φ x)) (hX : MDiffAt (T% X) x) :
    cov.divergence (waveCurrent I φ V X) x =
      (laplacian I φ x - deriv V (φ x)) * mvfderiv I φ x (X x) +
        2⁻¹ * metricInner (scalarFieldStress I φ V x) (lieDerivativeMetric I X x) := by
  simp only [divergence_waveCurrent_sub_torsion hcov.isPseudoMetricCompatible hφ hV hX,
    hcov.divergence_gradient_eq_laplacian hφ.mdifferentiableAt_gradient, hcov.torsion,
    Pi.zero_apply, zero_apply, map_zero, sub_zero, ContinuousLinearMap.comp_zero,
    metricInner_zero_right]

end Divergence

section Positivity

variable [IsLorentzian I M] {u v : TangentSpace I x}

/-- Pointwise dominance. The kinetic current has square `g(p,p)² g(u,u) / 4`, where
`p = grad φ`, and pairs nonnegatively with `u` by reverse Cauchy-Schwarz. -/
lemma nonnegOnTimelikePairs_scalarFieldStress (hV : V (φ x) ≤ 0) :
    NonnegOnTimelikePairs (scalarFieldStress I φ V x) := by
  intro u v hu hv huv
  let p := gradient I φ x
  let J := pseudoInner ℝ p u • p - (pseudoInner ℝ p p / 2) • u
  have hJ : 0 ≤ pseudoInner ℝ J J := by
    have e : pseudoInner ℝ J J = (pseudoInner ℝ p p / 2) ^ 2 * pseudoInner ℝ u u := by
      simp only [J, pseudoInner_sub_left, pseudoInner_sub_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right, real_pseudoInner_comm u p]
      ring
    rw [e]
    exact mul_nonneg (sq_nonneg _) hu.le
  have huJ : 0 ≤ pseudoInner ℝ J u := by
    have h := inner_self_mul_inner_self_le (coindex_eq_one x) hu p
    rw [real_pseudoInner_comm p u] at h
    simp only [J, pseudoInner_sub_left, real_pseudoInner_smul_left]
    nlinarith [sq_nonneg (pseudoInner ℝ p u)]
  have hv' : IsFutureCausal u v := ⟨hv.isCausal, by rwa [real_pseudoInner_comm]⟩
  have hJv : 0 ≤ pseudoInner ℝ J v := by
    rcases eq_zero_or_isFutureCausal (coindex_eq_one x) hu hJ huJ with h | h
    · rw [h, pseudoInner_zero_left]
    exact h.inner_nonneg (coindex_eq_one x) hu hv'
  simp only [J, p, pseudoInner_sub_left, real_pseudoInner_smul_left, inner_gradient_left] at hJv
  rw [scalarFieldStress_apply, inner_gradient_left]
  linarith only [hJv, mul_nonpos_of_nonpos_of_nonneg hV huv.le]

/-- The dominant energy condition for a scalar field of nonnegative potential energy
`U`. The library's potential parameter is `-U` in positive-time signature. -/
lemma dominantEnergyCondition_scalarFieldStress {U : ℝ → ℝ} (hU : ∀ x, 0 ≤ U (φ x)) :
    DominantEnergyCondition (scalarFieldStress I φ (-U)) :=
  fun x ↦ nonnegOnTimelikePairs_scalarFieldStress (neg_nonpos.mpr (hU x))

/-- Positivity extends to the null boundary in both slots. -/
lemma scalarFieldStress_nonneg {t : TangentSpace I x} (ht : IsTimelike t)
    (hu : IsFutureCausal t u) (hv : IsFutureCausal t v) (hV : V (φ x) ≤ 0) :
    0 ≤ scalarFieldStress I φ V x u v :=
  (nonnegOnTimelikePairs_iff_forall_mem_closedFutureCone (coindex_eq_one x) ht).mp
    (nonnegOnTimelikePairs_scalarFieldStress hV) u
    (futureCausalCone_subset_closedFutureCone _ _ hu) v
    (futureCausalCone_subset_closedFutureCone _ _ hv)

/-- Coercivity for any two co-oriented timelike vectors, without normalization.
For unit `v` its Wick form is the sum of squares in a `v`-adapted orthonormal frame. -/
lemma wickForm_le_scalarFieldStress (hu : IsTimelike u) (hv : IsTimelike v)
    (huv : 0 < pseudoInner ℝ u v) (hV : V (φ x) ≤ 0) :
    pseudoInner ℝ u u / (4 * pseudoInner ℝ u v) *
      wickForm (pseudoInnerSL (𝕜 := ℝ) v) (gradient I φ x) (gradient I φ x) ≤
      scalarFieldStress I φ V x u v := by
  let c := pseudoInner ℝ u u / (2 * pseudoInner ℝ u v)
  have hc : 0 < c := div_pos hu (by positivity)
  have he : c * (2 * pseudoInner ℝ u v) = pseudoInner ℝ u u :=
    div_mul_cancel₀ _ (by positivity)
  have hcs := inner_self_mul_inner_self_le (coindex_eq_one x) hu v
  have hw : IsTimelike (u - c • v) := by
    rw [isTimelike_def, pseudoInner_sub_left, pseudoInner_sub_right, pseudoInner_sub_right,
      pseudoInner_smul_right, real_pseudoInner_smul_left, pseudoInner_smul_right,
      real_pseudoInner_comm u v, real_pseudoInner_smul_left]
    linarith only [he, mul_pos (sq_pos_of_pos hc) hv]
  have hwv : 0 < pseudoInner ℝ (u - c • v) v := by
    rw [pseudoInner_sub_left, real_pseudoInner_smul_left]
    apply pos_of_mul_pos_right _ huv.le
    linarith only [hcs, congrArg (· * pseudoInner ℝ v v) he, sq_pos_of_pos huv]
  have h := nonnegOnTimelikePairs_scalarFieldStress hV _ _ hw hv hwv
  rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h
  have he' : pseudoInner ℝ u u / (4 * pseudoInner ℝ u v) = c / 2 := by
    unfold c
    ring
  rw [he', wickForm_apply, sharpL_pseudoInnerSL, pseudoInnerSL_apply, pseudoInnerSL_apply,
    inner_gradient_right φ x v]
  rw [scalarFieldStress_apply v v] at h
  linarith only [h, mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc.le hv.le) hV]

/-- The compact coercivity constant is the minimum of the explicit pointwise coefficient.
It works simultaneously for every field and every potential of the indicated sign. -/
lemma exists_wickForm_le_scalarFieldStress [IsManifold I 1 M]
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    {K : Set M} (hK : IsCompact K) (hne : K.Nonempty) {N : Π x : M, TangentSpace I x}
    (hX : ContinuousOn (T% X) K) (hN : ContinuousOn (T% N) K)
    (ht : ∀ y ∈ K, IsFutureTimelike (N y) (X y)) (hn : ∀ y ∈ K, IsTimelike (N y)) :
    ∃ z ∈ K, ∀ y ∈ K, ∀ (ψ : M → ℝ) (W : ℝ → ℝ), W (ψ y) ≤ 0 →
      pseudoInner ℝ (X z) (X z) / (4 * pseudoInner ℝ (X z) (N z)) *
        wickForm (pseudoInnerSL (𝕜 := ℝ) (N y)) (gradient I ψ y) (gradient I ψ y) ≤
        scalarFieldStress I ψ W y (X y) (N y) := by
  have hc := (continuousOn_pseudoInner_field hX hX).div
    ((continuousOn_const (c := (4 : ℝ))).mul (continuousOn_pseudoInner_field hN hX))
    (fun y hy ↦ mul_ne_zero (by norm_num) (ht y hy).2.ne')
  obtain ⟨z, hz, hm⟩ := hK.exists_isMinOn hne hc
  refine ⟨z, hz, fun y hy ψ W hW ↦ le_trans (mul_le_mul_of_nonneg_right (hm hy) ?_)
    (wickForm_le_scalarFieldStress (ht y hy).1 (hn y hy) (ht y hy).2 hW)⟩
  exact (sq_nonneg _).trans (sq_le_wickForm (coindex_eq_one y)
    (by rw [sharpL_pseudoInnerSL]; exact hn y hy) _)

end Positivity

end PseudoRiemannian
