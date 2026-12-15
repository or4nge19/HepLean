/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Great circles joining two points of a sphere

For orthonormal vectors `e`, `n` of a real inner product space, `θ ↦ cos θ • e + sin θ • n` is a
unit speed great circle of the unit sphere.

## i. Overview

In dimension at least `2` it joins any two unit vectors
`x` and `y`, equal or antipodal endpoints included, and reaches `y` at the angle between them.
Conversely, `e`, `n` are orthonormal as soon as `cos θ • e + sin θ • n` is a unit vector for three
angles pairwise distinct mod `π`. On the unit sphere the chord distance is at most the angle, and
two closed balls for the angle meet exactly at the triangle-inequality threshold.

**Implementation notes**

Two angles do not suffice in
`InnerProductGeometry.orthonormal_of_norm_cos_smul_add_sin_smul_eq_one`: for a unit vector `e`,
the point `cos θ • e + sin θ • e` is a unit vector at `θ = 0` and at `θ = π / 2`, yet `![e, e]` is
not orthonormal.

## ii. Key results

* `InnerProductGeometry.cos_smul_add_sin_smul_mem_sphere`: great circles lie on the unit sphere.
* `InnerProductGeometry.orthonormal_of_norm_cos_smul_add_sin_smul_eq_one`: three unit points of
  `θ ↦ cos θ • e + sin θ • n`, at angles pairwise distinct mod `π`, make `e`, `n` orthonormal;
  `InnerProductGeometry.orthonormal_of_eventually_norm_cos_smul_add_sin_smul_eq_one` is the
  version for a curve whose angle is continuous and not locally constant.
* `InnerProductGeometry.exists_unitSpeed_greatCircle`: a smooth unit speed great circle through
  two points of the unit sphere.
* `InnerProductGeometry.dist_le_angle_sphere`: the chord distance is at most the angle.
* `InnerProductGeometry.angle_image_closedBall`,
  `InnerProductGeometry.isGreatest_angle_closedBall`,
  `InnerProductGeometry.exists_angle_le_and_angle_le_iff`: the angles from a point attained on a
  closed ball for the angle, and when two such balls meet.

## iii. Table of contents

- A. Great circles joining two points of a sphere

## iv. References

* `Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality`
* `Mathlib.Geometry.Euclidean.Triangle`
* `Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds`
-/

/-!
## A. Great circles joining two points of a sphere
-/

public section

open Real Submodule Filter
open scoped InnerProductSpace RealInnerProductSpace Manifold ContDiff Topology

namespace InnerProductGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For `e`, `n` orthonormal, every point `cos θ • e + sin θ • n` of the great circle they span
lies on the unit sphere. -/
lemma cos_smul_add_sin_smul_mem_sphere {e n : V} (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (hen : ⟪e, n⟫_ℝ = 0) (θ : ℝ) : cos θ • e + sin θ • n ∈ Metric.sphere (0 : V) 1 := by
  have hsq := norm_add_sq_real (cos θ • e) (sin θ • n)
  simp only [real_inner_smul_left, real_inner_smul_right, hen, mul_zero, norm_smul,
    Real.norm_eq_abs, he, hn, mul_one, sq_abs, add_zero] at hsq
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (cos θ • e + sin θ • n), cos_sq_add_sin_sq θ]

/-- For an orthonormal family `v` and `i ≠ j`, the point `cos θ • v i + sin θ • v j` has height
`cos θ` above `v i`, `sin θ` above `v j`, and `0` above every other `v k`. -/
lemma inner_cos_smul_add_sin_smul_of_orthonormal {ι : Type*} [DecidableEq ι] {v : ι → V}
    (hv : Orthonormal ℝ v) {i j : ι} (hij : i ≠ j) (θ : ℝ) (k : ι) :
    ⟪v k, cos θ • v i + sin θ • v j⟫_ℝ =
      if k = i then cos θ else if k = j then sin θ else 0 := by
  have hvv := orthonormal_iff_ite.mp hv
  simp only [inner_add_right, real_inner_smul_right, hvv]
  by_cases hki : k = i
  · subst hki
    simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hki]
    · simp [hki, hkj]

/-- Where `sin θ ≠ 0`, the great circle through a unit vector `e` in a direction `n` orthogonal
to `e` stays off the poles `±e`: its height `⟪e, cos θ • e + sin θ • n⟫ = cos θ` has square
`< 1`. -/
lemma inner_cos_smul_add_sin_smul_sq_lt_one {e n : V} (he : ‖e‖ = 1) (hen : ⟪e, n⟫_ℝ = 0)
    {θ : ℝ} (hθ : sin θ ≠ 0) : ⟪e, cos θ • e + sin θ • n⟫_ℝ ^ 2 < 1 := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    he, hen]
  nlinarith [sin_sq_add_cos_sq θ, pow_pos (sq_pos_of_ne_zero hθ) 1]

/-- If `‖cos θᵢ • e + sin θᵢ • n‖ = 1` at three angles pairwise distinct mod `π`, then `e`, `n` are
orthonormal. The binary quadratic form `(⟪e, e⟫ - 1) x² + 2 ⟪e, n⟫ x y + (⟪n, n⟫ - 1) y²`
vanishes at the three vectors `(cos θᵢ, sin θᵢ)`, which are pairwise independent
(`cos θᵢ sin θⱼ - sin θᵢ cos θⱼ = sin (θⱼ - θᵢ) ≠ 0`); by Lagrange interpolation it is zero. -/
lemma orthonormal_of_norm_cos_smul_add_sin_smul_eq_one {e n : V} {θ₁ θ₂ θ₃ : ℝ}
    (h₁₂ : sin (θ₁ - θ₂) ≠ 0) (h₁₃ : sin (θ₁ - θ₃) ≠ 0) (h₂₃ : sin (θ₂ - θ₃) ≠ 0)
    (h₁ : ‖cos θ₁ • e + sin θ₁ • n‖ = 1) (h₂ : ‖cos θ₂ • e + sin θ₂ • n‖ = 1)
    (h₃ : ‖cos θ₃ • e + sin θ₃ • n‖ = 1) : Orthonormal ℝ ![e, n] := by
  have key (θ : ℝ) (h : ‖cos θ • e + sin θ • n‖ = 1) :
      cos θ ^ 2 * ⟪e, e⟫_ℝ + 2 * (cos θ * sin θ) * ⟪e, n⟫_ℝ + sin θ ^ 2 * ⟪n, n⟫_ℝ = 1 := by
    have h2 : ⟪cos θ • e + sin θ • n, cos θ • e + sin θ • n⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, h, one_pow]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm e n] at h2
    linear_combination h2
  have E₁ := key θ₁ h₁
  have E₂ := key θ₂ h₂
  have E₃ := key θ₃ h₃
  have P₁ := sin_sq_add_cos_sq θ₁
  have P₂ := sin_sq_add_cos_sq θ₂
  have P₃ := sin_sq_add_cos_sq θ₃
  -- the three vectors `(cos θᵢ, sin θᵢ)` are pairwise independent
  have hD : (cos θ₁ * sin θ₂ - sin θ₁ * cos θ₂) * (cos θ₁ * sin θ₃ - sin θ₁ * cos θ₃) *
      (cos θ₂ * sin θ₃ - sin θ₂ * cos θ₃) ≠ 0 := by
    have d₁₂ : cos θ₁ * sin θ₂ - sin θ₁ * cos θ₂ = -sin (θ₁ - θ₂) := by rw [sin_sub]; ring
    have d₁₃ : cos θ₁ * sin θ₃ - sin θ₁ * cos θ₃ = -sin (θ₁ - θ₃) := by rw [sin_sub]; ring
    have d₂₃ : cos θ₂ * sin θ₃ - sin θ₂ * cos θ₃ = -sin (θ₂ - θ₃) := by rw [sin_sub]; ring
    rw [d₁₂, d₁₃, d₂₃]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₁₂) (neg_ne_zero.mpr h₁₃))
      (neg_ne_zero.mpr h₂₃)
  generalize cos θ₁ = x₁ at E₁ P₁ hD
  generalize sin θ₁ = y₁ at E₁ P₁ hD
  generalize cos θ₂ = x₂ at E₂ P₂ hD
  generalize sin θ₂ = y₂ at E₂ P₂ hD
  generalize cos θ₃ = x₃ at E₃ P₃ hD
  generalize sin θ₃ = y₃ at E₃ P₃ hD
  -- Lagrange interpolation of the quadratic form at the three vectors
  have hA : (⟪e, e⟫_ℝ - 1) * ((x₁ * y₂ - y₁ * x₂) * (x₁ * y₃ - y₁ * x₃) *
      (x₂ * y₃ - y₂ * x₃)) = 0 := by
    linear_combination (y₂ * y₃ * (x₂ * y₃ - y₂ * x₃)) * (E₁ - P₁) -
      (y₁ * y₃ * (x₁ * y₃ - y₁ * x₃)) * (E₂ - P₂) + (y₁ * y₂ * (x₁ * y₂ - y₁ * x₂)) * (E₃ - P₃)
  have hC : (⟪n, n⟫_ℝ - 1) * ((x₁ * y₂ - y₁ * x₂) * (x₁ * y₃ - y₁ * x₃) *
      (x₂ * y₃ - y₂ * x₃)) = 0 := by
    linear_combination (x₂ * x₃ * (x₂ * y₃ - y₂ * x₃)) * (E₁ - P₁) -
      (x₁ * x₃ * (x₁ * y₃ - y₁ * x₃)) * (E₂ - P₂) + (x₁ * x₂ * (x₁ * y₂ - y₁ * x₂)) * (E₃ - P₃)
  have hB : ⟪e, n⟫_ℝ * ((x₁ * y₂ - y₁ * x₂) * (x₁ * y₃ - y₁ * x₃) * (x₂ * y₃ - y₂ * x₃)) = 0 := by
    linear_combination (-(x₂ * y₃ + y₂ * x₃) * (x₂ * y₃ - y₂ * x₃) / 2) * (E₁ - P₁) +
      ((x₁ * y₃ + y₁ * x₃) * (x₁ * y₃ - y₁ * x₃) / 2) * (E₂ - P₂) -
      ((x₁ * y₂ + y₁ * x₂) * (x₁ * y₂ - y₁ * x₂) / 2) * (E₃ - P₃)
  have hA' : ⟪e, e⟫_ℝ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hA).resolve_right hD)
  have hC' : ⟪n, n⟫_ℝ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hC).resolve_right hD)
  have hB' : ⟪e, n⟫_ℝ = 0 := (mul_eq_zero.mp hB).resolve_right hD
  have hnorm1 (w : V) (hw : ⟪w, w⟫_ℝ = 1) : ‖w‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hw
    nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - 1)]
  simp [orthonormal_vecCons_iff, hnorm1 e hA', hnorm1 n hC', hB']

/-- If `‖cos (χ s) • e + sin (χ s) • n‖ = 1` near `s₀`, `χ` is continuous at `s₀` and not eventually
equal to `χ s₀`, then `e`, `n` are orthonormal. Near `s₀` the angle takes two values `χ s₁`,
`χ s₂` distinct from `χ s₀` and from each other, all within `π / 2` of `χ s₀`, and
`orthonormal_of_norm_cos_smul_add_sin_smul_eq_one` applies to the three. -/
lemma orthonormal_of_eventually_norm_cos_smul_add_sin_smul_eq_one {e n : V} {χ : ℝ → ℝ}
    {s₀ : ℝ} (hc : ContinuousAt χ s₀) (hne : ∃ᶠ s in 𝓝 s₀, χ s ≠ χ s₀)
    (h : ∀ᶠ s in 𝓝 s₀, ‖cos (χ s) • e + sin (χ s) • n‖ = 1) : Orthonormal ℝ ![e, n] := by
  have hsin {x : ℝ} (hx : x ≠ 0) (hπ : |x| < π) : sin x ≠ 0 := fun h0 ↦
    hx ((sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp hπ).1 (abs_lt.mp hπ).2).mp h0)
  have hnear {d : ℝ} (hd : 0 < d) : ∀ᶠ s in 𝓝 s₀, |χ s - χ s₀| < d := by
    filter_upwards [hc.eventually (Metric.ball_mem_nhds (χ s₀) hd)] with s hs
    rwa [Real.dist_eq] at hs
  have hπ2 : (0 : ℝ) < π / 2 := by positivity
  obtain ⟨s₁, hs₁, hb₁, h₁⟩ := (hne.and_eventually ((hnear hπ2).and h)).exists
  have hd : 0 < |χ s₁ - χ s₀| := abs_pos.mpr (sub_ne_zero.mpr hs₁)
  obtain ⟨s₂, hs₂, hb₂, h₂⟩ := (hne.and_eventually ((hnear hd).and h)).exists
  have hb₂' : |χ s₂ - χ s₀| < π / 2 := hb₂.trans hb₁
  have h₁₂ : χ s₁ ≠ χ s₂ := fun h12 ↦ by rw [h12] at hb₂; exact lt_irrefl _ hb₂
  refine orthonormal_of_norm_cos_smul_add_sin_smul_eq_one (θ₁ := χ s₀) (θ₂ := χ s₁)
    (θ₃ := χ s₂) (hsin (sub_ne_zero.mpr hs₁.symm) ?_) (hsin (sub_ne_zero.mpr hs₂.symm) ?_)
    (hsin (sub_ne_zero.mpr h₁₂) ?_) h.self_of_nhds h₁ h₂
  · rw [abs_sub_comm]
    linarith
  · rw [abs_sub_comm]
    linarith
  · calc |χ s₁ - χ s₂| = |(χ s₁ - χ s₀) - (χ s₂ - χ s₀)| := by ring_nf
      _ ≤ |χ s₁ - χ s₀| + |χ s₂ - χ s₀| := abs_sub _ _
      _ < π := by linarith

/-- Chord distance on the unit sphere is bounded by angular distance. -/
lemma dist_le_angle_sphere (x y : Metric.sphere (0 : V) 1) :
    dist x y ≤ angle (x : V) y := by
  change dist (x : V) y ≤ _
  rw [dist_eq_norm]
  have he := norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle (x : V) (y :
      V)
  simp only [norm_eq_of_mem_sphere, mul_one] at he
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := angle (x : V) y), angle_nonneg (x : V) y,
    norm_nonneg ((x : V) - y)]

/-- Polar coordinates of a second unit vector in a plane containing the first.
The rank condition supplies a plane also at either pole. -/
lemma exists_orthogonal_polar_decomposition (hr : 1 < Module.rank ℝ V)
    {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ n : V, ‖n‖ = 1 ∧ ⟪x, n⟫_ℝ = 0 ∧
      cos (arccos ⟪y, x⟫_ℝ) • x + sin (arccos ⟪y, x⟫_ℝ) • n = y := by
  let c := ⟪y, x⟫_ℝ
  let z := y - c • x
  have hc : cos (arccos c) = c := cos_arccos
    (neg_one_le_real_inner_of_norm_eq_one hy hx) (real_inner_le_one_of_norm_eq_one hy hx)
  have hxy : ⟪x, y⟫_ℝ = c := real_inner_comm _ _
  have hxz : ⟪x, z⟫_ℝ = 0 := by
    simp [z, inner_sub_right, real_inner_smul_right, hx, hxy]
  have hnorm : ‖z‖ = sin (arccos c) := by
    have h1 : ‖z‖ ^ 2 = 1 - c ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [z, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, hx, hy, hxy, mul_one, sq_abs]
      change 1 ^ 2 - c * c - (c * c - c ^ 2) = 1 - c ^ 2
      ring
    have h2 := sin_sq_add_cos_sq (arccos c)
    rw [hc] at h2
    have hpos : 0 ≤ sin (arccos c) := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg c) (arccos_le_pi
        c)
    nlinarith [norm_nonneg z]
  change ∃ n : V, ‖n‖ = 1 ∧ ⟪x, n⟫_ℝ = 0 ∧ cos (arccos c) • x + sin (arccos c) • n = y
  rw [hc, ← hnorm]
  by_cases hz : z = 0
  · have hn : (ℝ ∙ x)ᗮ ≠ ⊥ := by
      intro h
      have ht := orthogonal_eq_bot_iff.mp h
      apply hr.not_ge
      refine rank_le_one_iff.mpr ⟨x, fun v ↦ mem_span_singleton.mp ?_⟩
      rw [ht]
      trivial
    obtain ⟨v, hv, hv0⟩ := exists_mem_ne_zero_of_ne_bot hn
    refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv0], ?_, ?_⟩
    · simp [real_inner_smul_right, mem_orthogonal_singleton_iff_inner_right.mp hv]
    · simpa [hz] using (sub_eq_zero.mp hz).symm
  · refine ⟨‖z‖⁻¹ • z, by simp [norm_smul, hz], by simp [real_inner_smul_right, hxz], ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
    exact add_sub_cancel _ _

/-- The standard parametrization in an orthonormal plane is a smooth unit-speed arc
through both given points, on the entire real parameter line. -/
lemma exists_unitSpeed_greatCircle {m : ℕ} [Fact (Module.finrank ℝ V = m + 1)]
    (hr : 1 < Module.rank ℝ V) (x y : Metric.sphere (0 : V) 1) :
    ∃ γ : ℝ → Metric.sphere (0 : V) 1, ContMDiff 𝓘(ℝ) (𝓡 m) ∞ γ ∧
      γ 0 = x ∧ γ (arccos ⟪(y : V), (x : V)⟫_ℝ) = y ∧
      ∀ t, ‖deriv (fun u ↦ (γ u : V)) t‖ = 1 := by
  have hx := norm_eq_of_mem_sphere x
  obtain ⟨n, hn, hp, hy⟩ := exists_orthogonal_polar_decomposition hr hx (norm_eq_of_mem_sphere y)
  have hunit (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : ‖a • (x : V) + b • n‖ = 1 := by
    have hsq := norm_add_sq_real (a • (x : V)) (b • n)
    simp only [real_inner_smul_left, real_inner_smul_right, hp, mul_zero, norm_smul,
      Real.norm_eq_abs, hx, hn, mul_one, sq_abs, add_zero] at hsq
    nlinarith [norm_nonneg (a • (x : V) + b • n)]
  let f (u : ℝ) := cos u • (x : V) + sin u • n
  have hf : ContDiff ℝ ∞ f := (contDiff_cos.smul contDiff_const).add (contDiff_sin.smul
      contDiff_const)
  have hf' (u) : f u ∈ Metric.sphere (0 : V) 1 := by
    simpa [f, Metric.mem_sphere] using hunit (cos u) (sin u) (cos_sq_add_sin_sq u)
  refine ⟨Set.codRestrict f _ hf', hf.contMDiff.codRestrict_sphere hf',
    Subtype.ext (by change f 0 = _; simp [f]), Subtype.ext hy, fun t ↦ ?_⟩
  have hd : HasDerivAt f ((-sin t) • (x : V) + cos t • n) t :=
    ((hasDerivAt_cos t).smul_const _).add ((hasDerivAt_sin t).smul_const _)
  change ‖deriv f t‖ = 1
  rw [hd.deriv]
  exact hunit _ _ (by simp)

/-- The angular distances from one pole attained on a closed angular ball about
another pole form the entire truncated interval. This includes both cut loci, the
circle, and empty balls of negative radius. -/
lemma angle_image_closedBall (hrank : 1 < Module.rank ℝ V)
    (e x : Metric.sphere (0 : V) 1) (r : ℝ) :
    {a : ℝ | ∃ y : Metric.sphere (0 : V) 1, angle (x : V) y ≤ r ∧ angle (e : V) y = a} =
      Set.Icc (max 0 (angle (e : V) x - r)) (min π (angle (e : V) x + r)) := by
  let α := angle (e : V) x
  ext θ
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨max_le (angle_nonneg ..) ?_, le_min (angle_le_pi ..) ?_⟩
    · have h := angle_le_angle_add_angle (e : V) y x
      rw [angle_comm (y : V) (x : V)] at h
      linarith
    · exact (angle_le_angle_add_angle (e : V) x y).trans (add_le_add_right hy _)
  intro hθ
  have hθ0 := (le_max_left ..).trans hθ.1
  have hθπ := hθ.2.trans (min_le_left ..)
  have hdist : |θ - α| ≤ r := abs_le.mpr ⟨by linarith [(le_max_right ..).trans hθ.1],
    by linarith [hθ.2.trans (min_le_right ..)]⟩
  obtain ⟨n, hn, hp, hx⟩ := exists_orthogonal_polar_decomposition hrank
    (norm_eq_of_mem_sphere e) (norm_eq_of_mem_sphere x)
  have ha : α = arccos ⟪(x : V), (e : V)⟫_ℝ := by simp [α, angle, real_inner_comm (e : V)]
  rw [← ha] at hx
  let p (t : ℝ) := cos t • (e : V) + sin t • n
  have pp (u v : ℝ) : ⟪p u, p v⟫_ℝ = cos (u-v) := by
    have hp' : ⟪n, (e : V)⟫_ℝ = 0 := by rw [real_inner_comm, hp]
    simp only [p, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hp, hp', real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, hn, one_pow, mul_one,
      mul_zero, add_zero, zero_add, cos_sub]
    ring
  have hpunit (t) : ‖p t‖ = 1 := by
    have h := pp t t
    rw [real_inner_self_eq_norm_sq, sub_self, cos_zero] at h
    nlinarith [norm_nonneg (p t)]
  have dist (u v : ℝ) (hu : u ∈ Set.Icc 0 π) (hv : v ∈ Set.Icc 0 π) :
      angle (p u) (p v) = |u-v| := by
    have he := arccos_cos (abs_nonneg (u-v)) (abs_le.mpr ⟨by linarith [hu.1, hv.2],
      by linarith [hu.2, hv.1]⟩)
    simpa only [angle, hpunit, one_mul, div_one, pp, cos_abs] using he
  refine ⟨⟨p θ, by simpa [Metric.mem_sphere] using hpunit θ⟩, ?_, ?_⟩
  · change angle (x : V) (p θ) ≤ r
    rw [angle_comm, ← hx, dist θ α ⟨hθ0,hθπ⟩ ⟨angle_nonneg .., angle_le_pi ..⟩]
    exact hdist
  · have he : p 0 = (e : V) := by simp [p]
    change angle (e : V) (p θ) = θ
    rw [angle_comm, ← he, dist θ 0 ⟨hθ0,hθπ⟩ ⟨le_rfl, pi_pos.le⟩, sub_zero, abs_of_nonneg hθ0]

/-- The greatest angular distance from a pole on a closed angular ball about a second
pole is attained, including when the ball contains the antipode. -/
lemma isGreatest_angle_closedBall (hrank : 1 < Module.rank ℝ V)
    (e x : Metric.sphere (0 : V) 1) {r : ℝ} (hr : 0 ≤ r) :
    IsGreatest {a : ℝ | ∃ y : Metric.sphere (0 : V) 1, angle (x : V) y ≤ r ∧ angle (e : V) y = a}
      (min π (angle (e : V) x + r)) := by
  rw [angle_image_closedBall hrank e x r]
  exact isGreatest_Icc (max_le (le_min pi_pos.le (add_nonneg (angle_nonneg ..) hr))
    (le_min (by linarith [angle_le_pi (e : V) (x : V)]) (by linarith)))

/-- Two closed angular balls meet precisely at the triangle-inequality threshold. -/
lemma exists_angle_le_and_angle_le_iff (hrank : 1 < Module.rank ℝ V)
    (x y : Metric.sphere (0 : V) 1) (r s : ℝ) :
    (∃ z : Metric.sphere (0 : V) 1, angle (x : V) z ≤ r ∧ angle (y : V) z ≤ s) ↔
      0 ≤ r ∧ 0 ≤ s ∧ angle (x : V) y ≤ r+s := by
  constructor
  · rintro ⟨z,hx,hy⟩
    refine ⟨(angle_nonneg ..).trans hx, (angle_nonneg ..).trans hy, ?_⟩
    exact (angle_le_angle_add_angle (x : V) z y).trans (add_le_add hx
      (by rwa [angle_comm (z : V) (y : V)]))
  · rintro ⟨hr,hs,hxy⟩
    let a := angle (y : V) x
    have ha : a = angle (x : V) y := angle_comm ..
    have hm : max 0 (a-r) ∈ Set.Icc (max 0 (a-r)) (min π (a+r)) :=
      ⟨le_rfl, max_le (le_min pi_pos.le (add_nonneg (angle_nonneg ..) hr))
        (le_min (by linarith [show a ≤ π from angle_le_pi ..]) (by linarith))⟩
    obtain ⟨z,hz,he⟩ := (Set.ext_iff.mp (angle_image_closedBall hrank y x r) _).mpr hm
    exact ⟨z,hz,he.trans_le (max_le hs (by linarith))⟩

end InnerProductGeometry
