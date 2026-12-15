/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Physlib.Cosmology.FLRW.Distances
public import PhyslibAlpha.Mathematics.ForMathlib.DataStructures.Matrix.QuadraticForm
public import PhyslibAlpha.Relativity.General.CoordinateMetric.PseudoRiemannian

/-!
# The Robertson–Walker metric in comoving polar coordinates

An FLRW model defines a Lorentzian metric on its regular comoving chart, and its
comoving-distance curve has null tangent in that metric.

## i. Overview

In cosmic time and comoving polar coordinates `(t, χ, θ, φ)`, the orthonormal coframe has
scale factors `c`, `a`, `a S(χ)`, and `a S(χ) sin θ`. Pulling Physlib's Minkowski matrix
back by this diagonal matrix gives the metric at times in the model interval for each of
the three spatial geometries. At polar coordinate singularities only the matrix formula extends.

## ii. Key results

- `polarMetric` gives the coordinate metric used for covariant derivatives and curvature.
- `metricMatrix_nondegenerate_iff` characterizes the regular polar locus at a model time.
- `isLorentzian_polar` identifies the signature of the tangent form with Minkowski signature.
- `isContMDiffPseudoRiemannianBundle_polar` gives the metric section the regularity supplied
  by the model. The regularity increases with that of the scale factor.
- `pseudoInner_comovingDistance_null` identifies the incoming light tangent for the same metric.

## iii. Table of contents

- A. The comoving coframe and its metric
- B. Radial light rays
- C. Lorentzian signature on the regular polar chart

## iv. References

- S. Weinberg, *Cosmology*, Chapter 1. [ref: weinberg_2008_cosmology]

-/

@[expose] public section

namespace Cosmology.FLRW

open Matrix Time GeneralRelativity

variable (U : FLRW)

/-!
## A. The comoving coframe and its metric
-/

/-- The components of the comoving orthonormal coframe on the regular polar chart, in the
order `(t, χ, θ, φ)`. Here `χ` is comoving radial distance and `θ` is colatitude. -/
noncomputable def polarCoframe (c : SpeedOfLight) (t : Time) (χ θ : ℝ) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  diagonal (Sum.elim (fun _ => (c : ℝ))
    ![U.a t, U.a t * U.geometry.S χ, U.a t * U.geometry.S χ * Real.sin θ])

/-- The Robertson–Walker metric matrix in comoving polar coordinates, with positive time sign. -/
noncomputable def metricMatrix (c : SpeedOfLight) (t : Time) (χ θ : ℝ) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  (U.polarCoframe c t χ θ)ᵀ * minkowskiMatrix * U.polarCoframe c t χ θ

/-- The diagonal entries give the coefficients of `dt²`, `dχ²`, `dθ²` and `dφ²`. -/
lemma metricMatrix_eq_diagonal (c : SpeedOfLight) (t : Time) (χ θ : ℝ) :
    U.metricMatrix c t χ θ = diagonal (Sum.elim (fun _ => (c : ℝ) ^ 2)
      ![-(U.a t) ^ 2, -(U.a t * U.geometry.S χ) ^ 2,
        -(U.a t * U.geometry.S χ * Real.sin θ) ^ 2]) := by
  rw [metricMatrix, polarCoframe, minkowskiMatrix.as_diagonal, diagonal_transpose,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  rcases i with i | i
  · simp [sq]
  · fin_cases i <;> simp [sq]

lemma metricMatrix_isSymm (c : SpeedOfLight) (t : Time) (χ θ : ℝ) :
    (U.metricMatrix c t χ θ).IsSymm := by
  rw [U.metricMatrix_eq_diagonal]
  exact isSymm_diagonal _

/-- The determinant records both angular coordinate singularities. -/
lemma det_metricMatrix (c : SpeedOfLight) (t : Time) (χ θ : ℝ) :
    (U.metricMatrix c t χ θ).det =
      -(c : ℝ) ^ 2 * U.a t ^ 6 * U.geometry.S χ ^ 4 * Real.sin θ ^ 2 := by
  rw [U.metricMatrix_eq_diagonal, det_diagonal, Fintype.prod_sum_type]
  simp [Fin.prod_univ_succ]
  ring

/-- On the time interval of the model the matrix is nondegenerate exactly where both
angular scale factors are nonzero. -/
lemma metricMatrix_nondegenerate_iff (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I) (χ θ : ℝ) :
    (U.metricMatrix c t χ θ).Nondegenerate ↔ U.geometry.S χ ≠ 0 ∧ Real.sin θ ≠ 0 := by
  rw [Matrix.nondegenerate_iff_det_ne_zero, U.det_metricMatrix]
  simp [c.val_pos.ne', (U.a_pos t ht).ne']

/-!
## B. Radial light rays
-/

/-- A coordinate tangent with radial velocity `v` and cosmic-time component `τ`. -/
def radialTangent (τ v : ℝ) : (Fin 1 ⊕ Fin 3) → ℝ :=
  Sum.elim (fun _ => τ) ![v, 0, 0]

lemma metricMatrix_radial (c : SpeedOfLight) (t : Time) (χ θ τ v : ℝ) :
    (U.metricMatrix c t χ θ).toBilin' (radialTangent τ v) (radialTangent τ v) =
      ((c : ℝ) * τ) ^ 2 - (U.a t * v) ^ 2 := by
  rw [U.metricMatrix_eq_diagonal, Matrix.toBilin'_apply']
  simp [radialTangent, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ]
  ring

/-- A radial tangent lies on the null cone exactly when its comoving components satisfy
`|v| = c |τ| / a(t)`. The formula also holds for the zero tangent. -/
lemma metricMatrix_radial_null_iff (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I) (χ θ τ v : ℝ) :
    (U.metricMatrix c t χ θ).toBilin' (radialTangent τ v) (radialTangent τ v) = 0 ↔
      |v| = (c : ℝ) * |τ| / U.a t := by
  rw [U.metricMatrix_radial, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs, abs_mul, abs_mul,
    abs_of_pos c.val_pos, abs_of_pos (U.a_pos t ht), eq_div_iff (U.a_pos t ht).ne']
  rw [mul_comm (U.a t) |v|]
  exact eq_comm

/-- The tangent to the comoving-distance curve has zero metric square. On a regular polar patch
this is the incoming light ray parametrized by cosmic time. The identity extends to its endpoint
at zero comoving distance. -/
lemma comovingDistance_null (c : SpeedOfLight) {t₀ t : Time} (ht₀ : t₀ ∈ U.I)
    (ht : t ∈ U.I) (θ : ℝ) :
    (U.metricMatrix c t (U.comovingDistance c t t₀) θ).toBilin'
      (radialTangent 1 (∂ₜ (fun s => U.comovingDistance c s t₀) t))
      (radialTangent 1 (∂ₜ (fun s => U.comovingDistance c s t₀) t)) = 0 := by
  rw [U.metricMatrix_radial_null_iff c ht, abs_one, mul_one, U.deriv_comovingDistance ht₀ ht,
    abs_div, abs_neg, abs_of_pos c.val_pos, abs_of_pos (U.a_pos t ht)]

/-!
## C. Lorentzian signature on the regular polar chart
-/

open scoped Manifold ContDiff
open Bundle

/-- On the regular polar patch the coframe is an isometry of the metric quadratic form with
the Minkowski quadratic form. -/
lemma metricMatrix_equivalent_minkowski (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I)
    {χ θ : ℝ} (hχ : U.geometry.S χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    (U.metricMatrix c t χ θ).toBilin'.toQuadraticMap.Equivalent
      (@minkowskiMatrix 3).toBilin'.toQuadraticMap := by
  apply Matrix.quadraticForm_equivalent_of_congruence
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, polarCoframe, det_diagonal,
    Fintype.prod_sum_type]
  simp [Fin.prod_univ_succ, c.val_pos.ne', U.a_ne_zero ht, hχ, hθ]

/-- The spatial scale function is smooth for all three constant-curvature geometries. -/
@[fun_prop]
lemma _root_.Cosmology.SpatialGeometry.contDiff_S (s : SpatialGeometry) {n : ℕ∞ω} :
    ContDiff ℝ n s.S := by
  cases s <;> unfold SpatialGeometry.S <;> fun_prop

open Lorentz.Vector (coordCLM equivPi)

/-- The regular comoving chart in the coordinate order `(t, χ, θ, φ)`.
Here the first coordinate is cosmic time, so the coframe includes the factor `c`. -/
def regularPolarDomain : TopologicalSpace.Opens (SpaceTime 3) where
  carrier := {x | Time.toRealCLE.symm (x (.inl 0)) ∈ U.I ∧
    U.geometry.S (x (.inr 0)) ≠ 0 ∧ Real.sin (x (.inr 1)) ≠ 0}
  is_open' := by
    have hc (i : Fin 1 ⊕ Fin 3) : Continuous (fun x : SpaceTime 3 => x i) :=
      (coordCLM i).continuous
    exact (U.isOpen_I.preimage (Time.toRealCLE.symm.continuous.comp (hc _))).inter
      ((isOpen_ne.preimage ((U.geometry.contDiff_S (n := 0)).continuous.comp (hc _))).inter
        (isOpen_ne.preimage (Real.continuous_sin.comp (hc _))))

/-- The Robertson–Walker metric as a coordinate metric on its regular polar chart. -/
noncomputable def polarMetric (c : SpeedOfLight) : CoordinateMetric 3 :=
  CoordinateMetric.ofMatrix
    (fun x => U.metricMatrix c (Time.toRealCLE.symm (x (.inl 0))) (x (.inr 0)) (x (.inr 1)))
    U.regularPolarDomain (fun _ => U.metricMatrix_isSymm c _ _ _)
    (fun _ hx => (U.metricMatrix_nondegenerate_iff c hx.1 _ _).mpr hx.2)

@[simp]
lemma polarMetric_domain (c : SpeedOfLight) :
    (U.polarMetric c).domain = U.regularPolarDomain := rfl

/-- The coordinate metric has the prescribed covariant components, even at a polar singularity. -/
lemma polarMetric_gMatrix (c : SpeedOfLight) (x : SpaceTime 3) :
    (U.polarMetric c).gMatrix x =
      U.metricMatrix c (Time.toRealCLE.symm (x (.inl 0))) (x (.inr 0)) (x (.inr 1)) :=
  CoordinateMetric.gMatrix_ofMatrix _ _ _ _ _

/-- The polar coefficients in the spacetime basis. -/
lemma polarMetric_gComp (c : SpeedOfLight) (x : SpaceTime 3) (i j : Fin 1 ⊕ Fin 3) :
    (U.polarMetric c).gComp x i j =
      U.metricMatrix c (Time.toRealCLE.symm (x (.inl 0))) (x (.inr 0)) (x (.inr 1)) i j := by
  rw [← U.polarMetric_gMatrix c x, CoordinateMetric.gMatrix, Matrix.of_apply]

/-- The coindex and index of every regular FLRW tangent fibre are one and three. -/
lemma polarMetric_signature (c : SpeedOfLight) (x : U.regularPolarDomain) :
    letI := (U.polarMetric c).tangentPseudoInner (U := U.regularPolarDomain) Set.Subset.rfl
    PseudoRiemannian.coindex 𝓘(ℝ, SpaceTime 3) x = 1 ∧
      PseudoRiemannian.index 𝓘(ℝ, SpaceTime 3) x = 3 := by
  let _ := (U.polarMetric c).tangentPseudoInner (U := U.regularPolarDomain) Set.Subset.rfl
  have he : (PseudoInnerProductSpace.toQuadraticForm (TangentSpace 𝓘(ℝ, SpaceTime 3) x)).Equivalent
      ((U.polarMetric c).gMatrix x).toBilin'.toQuadraticMap := by
    refine ⟨⟨(equivPi 3).toLinearEquiv, fun v ↦ ?_⟩⟩
    exact ((U.polarMetric c).metricForm_eq_toBilin' x v v).symm
  rw [U.polarMetric_gMatrix] at he
  have hm := he.trans (U.metricMatrix_equivalent_minkowski c x.2.1 x.2.2.1 x.2.2.2)
  rw [PseudoRiemannian.coindex, PseudoRiemannian.index, PseudoInnerProductSpace.coindex,
    PseudoInnerProductSpace.index, hm.sigPos_eq, hm.sigNeg_eq]
  exact minkowskiMatrix.signature 3

/-- The Robertson–Walker metric on the regular comoving chart is Lorentzian. -/
lemma isLorentzian_polar (c : SpeedOfLight) :
    letI := (U.polarMetric c).tangentPseudoInner (U := U.regularPolarDomain) Set.Subset.rfl
    PseudoRiemannian.IsLorentzian 𝓘(ℝ, SpaceTime 3) U.regularPolarDomain :=
  letI := (U.polarMetric c).tangentPseudoInner (U := U.regularPolarDomain) Set.Subset.rfl
  ⟨fun x => (U.polarMetric_signature c x).1⟩

/-- At each regular point of the incoming light ray the radial tangent is null. -/
lemma pseudoInner_comovingDistance_null (c : SpeedOfLight) {t₀ : Time} (ht₀ : t₀ ∈ U.I)
    (x : U.regularPolarDomain)
    (hχ : x.val (.inr 0) = U.comovingDistance c (Time.toRealCLE.symm (x.val (.inl 0))) t₀) :
    letI := (U.polarMetric c).tangentPseudoInner (U := U.regularPolarDomain) Set.Subset.rfl
    let t := Time.toRealCLE.symm (x.val (.inl 0))
    let v : TangentSpace 𝓘(ℝ, SpaceTime 3) x := (equivPi 3).symm
      (radialTangent 1 (∂ₜ (fun s => U.comovingDistance c s t₀) t))
    pseudoInner ℝ v v = 0 := by
  let t := Time.toRealCLE.symm (x.val (.inl 0))
  let v := (equivPi 3).symm (radialTangent 1 (∂ₜ (fun s => U.comovingDistance c s t₀) t))
  refine ((U.polarMetric c).metricForm_eq_toBilin' x v v).trans ?_
  rw [U.polarMetric_gMatrix, hχ]
  simp only [v, ContinuousLinearEquiv.apply_symm_apply]
  exact U.comovingDistance_null c ht₀ x.2.1 _

/-- The scale factor in real cosmic time is continuously differentiable throughout the interval
of the model. Its time derivative is differentiable there by the FLRW hypotheses. -/
lemma contDiffOn_scaleFactor_real :
    ContDiffOn ℝ 1 (fun τ : ℝ => U.a (Time.toRealCLE.symm τ)) (Time.toRealCLE.symm ⁻¹' U.I) := by
  refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0)
    (U.isOpen_I.preimage Time.toRealCLE.symm.continuous)).mpr
    ⟨U.differentiableOn_a.comp Time.toRealCLE.symm.differentiable.differentiableOn
      (fun _ h => h), by simp, contDiffOn_zero.mpr ?_⟩
  apply (U.differentiableOn_deriv_a.continuousOn.comp Time.toRealCLE.symm.continuous.continuousOn
    (fun _ h => h)).congr
  intro τ hτ
  exact (Time.hasDerivAt_comp_toRealCLE_symm U.a τ
    (U.differentiableOn_a.differentiableAt (U.isOpen_I.mem_nhds hτ))).deriv

/-- The diagonal entries vary as smoothly as the three scale functions. -/
private lemma contDiffAt_polarDiagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {x : E} {a s t : E → ℝ} (ha : ContDiffAt ℝ n a x)
    (hs : ContDiffAt ℝ n s x) (ht : ContDiffAt ℝ n t x) (c : ℝ) (i j : Fin 1 ⊕ Fin 3) :
    ContDiffAt ℝ n (fun y => diagonal (Sum.elim (fun _ => c ^ 2)
      ![-(a y) ^ 2, -(a y * s y) ^ 2, -(a y * s y * t y) ^ 2]) i j) x := by
  by_cases h : i = j
  · subst j
    simp only [diagonal_apply_eq]
    rcases i with u | k
    · exact contDiffAt_const
    · fin_cases k
      · exact (ha.pow 2).neg
      · exact ((ha.mul hs).pow 2).neg
      · exact (((ha.mul hs).mul ht).pow 2).neg
  · simp only [diagonal_apply_ne _ h]
    exact contDiffAt_const

/-- Component regularity on the entire regular chart follows from the scale factor alone. -/
lemma contDiffOn_polarMetric_gComp (c : SpeedOfLight) {n : ℕ∞ω}
    (ha : ContDiffOn ℝ n (fun τ : ℝ => U.a (Time.toRealCLE.symm τ)) (Time.toRealCLE.symm ⁻¹' U.I))
    (i j : Fin 1 ⊕ Fin 3) :
    ContDiffOn ℝ n (fun x => (U.polarMetric c).gComp x i j) U.regularPolarDomain := by
  simp only [U.polarMetric_gComp, U.metricMatrix_eq_diagonal]
  intro x hx
  have ht := ha.contDiffAt ((U.isOpen_I.preimage Time.toRealCLE.symm.continuous).mem_nhds hx.1)
  have he (k : Fin 1 ⊕ Fin 3) : ContDiffAt ℝ n (fun y : SpaceTime 3 => y k) x :=
    (coordCLM k).contDiff.contDiffAt
  have hA := ht.comp x (he (.inl 0))
  have hs := (U.geometry.contDiff_S (n := n)).contDiffAt.comp x (he (.inr 0))
  exact (contDiffAt_polarDiagonal hA hs (he (.inr 1)).sin c i j).contDiffWithinAt

/-- Every FLRW model supplies a `C¹` pseudo-Riemannian metric on its regular polar chart. -/
lemma isContMDiffPseudoRiemannianBundle_polar (c : SpeedOfLight) :
    letI := (U.polarMetric c).tangentPseudoInner (U := U.regularPolarDomain) Set.Subset.rfl
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, SpaceTime 3) 1 (SpaceTime 3)
      (TangentSpace 𝓘(ℝ, SpaceTime 3) : U.regularPolarDomain → Type _) :=
  ((U.polarMetric c).isContMDiffPseudoRiemannianBundle_iff
    (U := U.regularPolarDomain) Set.Subset.rfl).mpr
      (U.contDiffOn_polarMetric_gComp c U.contDiffOn_scaleFactor_real)

end Cosmology.FLRW
