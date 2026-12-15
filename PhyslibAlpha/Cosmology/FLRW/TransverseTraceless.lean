/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Cosmology.FLRW.InitialData
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric.TransverseTraceless

/-!
# A compactly supported TT deformation of the closed FLRW slice

This file constructs nonzero transverse-traceless (TT) tensors of the round three-sphere
`γ̄ = a² h_{S³}` supported in an annulus `χ₀ < χ < χ₁` around a pole `e₀`, where
`cos χ = ⟪e₀, p⟫` on the unit sphere, and any finite number of them with disjoint supports in
disjoint subannuli. They deform the closed-FLRW constraint data in `FLRW/DeformedData.lean`.

## i. Overview

The three-sphere is Mathlib's unit sphere of `ℝ⁴ = EuclideanSpace ℝ (Fin 4)` with the metric induced
by `p ↦ a • p`, as in `PseudoRiemannian.FLRW.closedFLRW_initialData_iff`. The tensor is the
axial form of `PseudoRiemannian/Quadric/TransverseTraceless.lean` with axis `e₀`, the
rotation generators `axialGenerators` (`ξ = x × ∇(x₁ x₂)`) and a seed `ψ` of the height
`u = ⟪e₀, a p⟫ = a cos χ`; it is TT for every `C²` seed, and a bump seed localizes it.

In polar coordinates `h_{S³} = dχ² + sin²χ q`, a degree-two harmonic `Y` of `S²` gives TT
tensors: `X_A = ε_A^B D_B Y`, `X_AB = D_(A X_B)`, and `T_χχ = 0`, `T_χA = f X_A`, `T_AB = h X_AB`
with `h = ½ sin²χ (f' + 2 cot χ f)`, `U = a² T`. Here the construction is coordinate-free: on the
tangential part `e^⊤` of the axis, which is the polar direction `∂_χ` up to the factor
`-a / sin χ`, the tensor has `U(e^⊤, e^⊤) = 0` and `U(e^⊤, w) = s ψ(u) ⟪ξ, dι w⟫`, `s = a² - u²`
(`PseudoRiemannian.IsAxialFamily.axialForm_apply_tangential_tangential`,
`IsAxialFamily.axialForm_apply_tangential`). In the polar chart this reads `T_χχ = 0` and
`T_χA = f X_A` for `Y = x₁ x₂` and `f = -a⁴ sin⁴χ ψ(a cos χ)`, and `T_AB = h X_AB` is then forced
by the divergence; `f` and `ψ` determine each other on functions supported in the open annulus.

* `PseudoRiemannian.FLRW.axialGenerators`: the generators `(a Z) ∧ e₃` of `ξ = x × ∇(x₁ x₂)`.
* `PseudoRiemannian.FLRW.axialTT a ψ`: the deformation of seed `ψ` on the sphere of radius `a`.

## ii. Key results

* `PseudoRiemannian.FLRW.isTransverseTraceless_axialTT`: TT for every `C²` seed.
* `PseudoRiemannian.FLRW.contMDiff_axialTT`, `axialTT_comm`, `axialTT_eq_zero`,
  `exists_axialTT_ne_zero`: smoothness, symmetry, support in the band of the seed, nonvanishing.
* `PseudoRiemannian.FLRW.exists_axialTT_annulus`: a smooth nonzero TT tensor supported in the
  annulus `χ₀ < χ < χ₁`.
* `PseudoRiemannian.FLRW.exists_axialTT_subannuli`: `k` of them with disjoint supports.
* `PseudoRiemannian.FLRW.exists_seed_annulus`, `exists_seed_subannuli`: the seeds, supported in
  the open band of heights of the annulus (and of the subannuli), so that the deformations vanish
  near every point outside the annulus.

## iii. Table of contents

- A. A compactly supported TT deformation of the closed FLRW slice

## iv. References

* `PhyslibAlpha.Cosmology.FLRW.InitialData`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric.TransverseTraceless`
-/

/-!
## A. A compactly supported TT deformation of the closed FLRW slice
-/

public section

open Bundle CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold EuclideanSpace Real ContDiff

namespace PseudoRiemannian.FLRW

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

@[expose] public section

/-- The rotation generators `𝒜 Z = (a Z) ∧ e₃` with `a Z = ⟪e₁, Z⟫ e₁ - ⟪e₂, Z⟫ e₂`. Their field
`ξ(p) = 𝒜 p p` is `(p₁² - p₂²) e₃ - p₃ (p₁ e₁ - p₂ e₂) = x × ∇(x₁ x₂)` for `x = (p₁, p₂, p₃)`: on
each sphere `χ = const` of `S³` it is the field `X_A = ε_A^B D_B Y` of the module docstring for
the degree-two harmonic `Y = x₁ x₂` of `S²`. -/
noncomputable def axialGenerators : ℝ⁴ →L[ℝ] ℝ⁴ →L[ℝ] ℝ⁴ :=
  axialWedge ((PseudoInnerProductSpace.pseudoInnerSL (𝕜 :=
    ℝ) (EuclideanSpace.single 1 1 : ℝ⁴)).smulRight
      (EuclideanSpace.single 1 1 : ℝ⁴) -
    (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (EuclideanSpace.single 2 1 : ℝ⁴)).smulRight
      (EuclideanSpace.single 2 1))
    (EuclideanSpace.single 3 1)

/-- The axial TT deformation of the closed FLRW slice with seed `ψ`: on the round
three-sphere of radius `a`, the restriction of the axial form of `axialGenerators` with axis `e₀`
and the seed coefficients of `ψ` for `c = a²`, `ε = 1`, `n = 3`. It is the polar tensor
`U = a² T` with `f = -a⁴ sin⁴χ ψ(a cos χ)` (see the module docstring). -/
noncomputable def axialTT (a : ℝ) (ψ : ℝ → ℝ) (p : S³) :
    TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] ℝ :=
  pullbackBilin (𝓡 3) (fun p : S³ ↦ a • (p : ℝ⁴))
    (axialForm (EuclideanSpace.single 0 1) axialGenerators (axialRadial (a ^ 2) 1 3 ψ)
      (axialAngular (a ^ 2) 1 3 ψ) ∘ fun p : S³ ↦ a • (p : ℝ⁴)) p

end

/-- The rotation generators are an axial family for the observer's axis `e₀`
(`PseudoRiemannian.isAxialFamily_axialWedge`): `a e₃ = 0`, `tr a = 1 - 1 = 0`, and `a`, `e₃` are
orthogonal to `e₀`. -/
lemma isAxialFamily_axialGenerators :
    IsAxialFamily (EuclideanSpace.single 0 1 : ℝ⁴) axialGenerators := by
  refine isAxialFamily_axialWedge ?_ ?_ ?_ ?_ ?_
  · ext i
    simp [EuclideanSpace.inner_single_left]
  · rw [ContinuousLinearMap.toLinearMap_sub, map_sub]
    simp [LinearMap.trace_smulRight]
  · ext i
    simp [EuclideanSpace.inner_single_left]
  · intro Z
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  · simp [EuclideanSpace.inner_single_left]

/-- For every `C²` seed, `axialTT a ψ` is transverse-traceless (symmetric, trace-free,
divergence-free) for the round metric `γ̄ = a² h_{S³}`: the case
`W = ℝ⁴`, `c = a²`, `n = 3` of
`PseudoRiemannian.IsQuadricImmersion.isTransverseTraceless_axialForm`. -/
lemma isTransverseTraceless_axialTT {a : ℝ} (ha : a ≠ 0) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    letI := (isQuadricImmersion_smul_coe_sphere (V := ℝ⁴) (n := 3) ha)
      |>.metric |>.toPseudoInnerProductSpace
    IsTransverseTraceless (𝓡 3) S³ (axialTT a ψ) := by
  let h := isQuadricImmersion_smul_coe_sphere (V := ℝ⁴) (n := 3) ha
  let _ := h.metric.toPseudoInnerProductSpace
  have he : pseudoInner ℝ (EuclideanSpace.single 0 1 : ℝ⁴) (EuclideanSpace.single 0 1) = 1 := by
    simp
  have key := h.isTransverseTraceless_axialForm h.isIsometricImmersion_metric
    isAxialFamily_axialGenerators (by rw [he]; exact one_ne_zero) hψ
  rw [he, finrank_euclideanSpace_fin] at key
  exact key

/-- The deformation is smooth for a smooth seed. -/
lemma contMDiff_axialTT (a : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContMDiff (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (E := fun p : S³ ↦ TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] ℝ) p
        (axialTT a ψ p)) :=
  contMDiff_pullbackBilin_axialForm
    ((a • ContinuousLinearMap.id ℝ ℝ⁴).contMDiff.comp contMDiff_coe_sphere) hψ

/-- The deformation is symmetric, for every seed. -/
lemma axialTT_comm (a : ℝ) (ψ : ℝ → ℝ) (p : S³) (v w : TangentSpace (𝓡 3) p) :
    axialTT a ψ p v w = axialTT a ψ p w v :=
  axialForm_comm (EuclideanSpace.single 0 1 : ℝ⁴) axialGenerators (axialRadial (a ^ 2) 1 3 ψ)
    (axialAngular (a ^ 2) 1 3 ψ) (a • (p : ℝ⁴))
    (mvfderiv (𝓡 3) (fun p : S³ ↦ a • (p : ℝ⁴)) p v)
    (mvfderiv (𝓡 3) (fun p : S³ ↦ a • (p : ℝ⁴)) p w)

/-- The deformation vanishes outside the band of the seed: if the height `a p₀ = a cos χ` is
outside `tsupport ψ`, then `axialTT a ψ p = 0`. -/
lemma axialTT_eq_zero {a : ℝ} {ψ : ℝ → ℝ} {p : S³} (hp : a * (p : ℝ⁴) 0 ∉ tsupport ψ) :
    axialTT a ψ p = 0 := by
  have inner_single_zero_smul (a : ℝ) (p : ℝ⁴) :
      pseudoInner ℝ (EuclideanSpace.single 0 1 : ℝ⁴) (a • p) = a * p 0 := by
    simp [EuclideanSpace.inner_single_left]
  have h0 : ψ (a * (p : ℝ⁴) 0) = 0 := image_eq_zero_of_notMem_tsupport hp
  have h1 : deriv ψ (a * (p : ℝ⁴) 0) = 0 :=
    Function.notMem_support.mp fun h ↦ hp (support_deriv_subset h)
  exact pullbackBilin_axialForm_eq_zero (ι := fun p : S³ ↦ a • (p : ℝ⁴))
    (by rw [inner_single_zero_smul]; exact h0) (by rw [inner_single_zero_smul]; exact h1)

/-- The deformation is nonzero where the seed is: if `ψ(a t) ≠ 0` with `t² < 1`, it is nonzero
at the point `t e₀ + √(1 - t²) e₁`, where `ξ ≠ 0`
(`PseudoRiemannian.IsQuadricImmersion.pullbackBilin_axialForm_ne_zero`). -/
lemma exists_axialTT_ne_zero {a : ℝ} (ha : a ≠ 0) {ψ : ℝ → ℝ} {t : ℝ} (ht : t ^ 2 < 1)
    (hψ : ψ (a * t) ≠ 0) : ∃ p : S³, (p : ℝ⁴) 0 = t ∧ axialTT a ψ p ≠ 0 := by
  have inner_single_zero_smul (a : ℝ) (p : ℝ⁴) :
      pseudoInner ℝ (EuclideanSpace.single 0 1 : ℝ⁴) (a • p) = a * p 0 := by
    simp [EuclideanSpace.inner_single_left]
  set v : ℝ⁴ := t • EuclideanSpace.single 0 1 + √(1 - t ^ 2) • EuclideanSpace.single 1 1 with hv
  have hs : 0 < 1 - t ^ 2 := by linarith
  have hv0 : v 0 = t := by simp [hv]
  have hv1 : v 1 = √(1 - t ^ 2) := by simp [hv]
  have hv2 : v 2 = 0 := by simp [hv]
  have hv3 : v 3 = 0 := by simp [hv]
  have hvn : v ∈ Metric.sphere (0 : ℝ⁴) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs.le]
    norm_num
  refine ⟨⟨v, hvn⟩, hv0, ?_⟩
  have h := isQuadricImmersion_smul_coe_sphere (V := ℝ⁴) (n := 3) ha
  have he : pseudoInner ℝ (EuclideanSpace.single 0 1 : ℝ⁴) (EuclideanSpace.single 0 1) = 1 := by
    simp
  have hQ : axialGenerators (a • v) (a • v) =
      (a ^ 2 * (1 - t ^ 2)) • (EuclideanSpace.single 3 1 : ℝ⁴) := by
    simp only [map_smul, smul_apply, axialGenerators, axialWedge_apply,
      sub_apply, ContinuousLinearMap.smulRight_apply, pseudoInnerSL_apply, pseudoInner_eq_inner,
      EuclideanSpace.inner_single_left, inner_sub_left, real_inner_smul_left, hv1, hv2, hv3,
      smul_smul]
    simp only [map_one, one_mul, mul_zero, zero_smul, sub_zero,
      Real.mul_self_sqrt hs.le, zero_mul, smul_smul]
    congr 1
    ring
  have key := h.pullbackBilin_axialForm_ne_zero
    (ι := ⟨fun p : S³ ↦ a • (p : ℝ⁴), h.contMDiff.of_le (by simp)⟩) (x := ⟨v, hvn⟩) (m := 3)
    (ψ := ψ) isAxialFamily_axialGenerators (by rw [he]; exact one_ne_zero) ?_ ?_ ?_
  · rw [he] at key
    exact key
  · change ψ (pseudoInner ℝ (EuclideanSpace.single 0 1 : ℝ⁴) (a • v)) ≠ 0
    rwa [inner_single_zero_smul, hv0]
  · change a ^ 2 * pseudoInner ℝ (EuclideanSpace.single 0 1 : ℝ⁴) (EuclideanSpace.single 0 1) -
      pseudoInner ℝ (EuclideanSpace.single 0 1 : ℝ⁴) (a • v) ^ 2 ≠ 0
    rw [he, inner_single_zero_smul, hv0]
    have : a ^ 2 * 1 - (a * t) ^ 2 = a ^ 2 * (1 - t ^ 2) := by ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero 2 ha) hs.ne'
  · change pseudoInner ℝ (axialGenerators (a • v) (a • v)) (axialGenerators (a • v) (a • v)) ≠ 0
    rw [hQ, real_pseudoInner_smul_left, pseudoInner_smul_right]
    simp only [pseudoInner_eq_inner, EuclideanSpace.inner_single_left, map_one, one_mul,
      PiLp.single_apply, ite_true]
    have h2 : a ^ 2 * (1 - t ^ 2) ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) hs.ne'
    simpa using mul_ne_zero h2 h2

/-- Heights in the band of an annulus: on the unit sphere, if the height `a ⟪e₀, p⟫ = a cos χ`
lies strictly between `a cos χ₁` and `a cos χ₀`, `0 ≤ χ₀ < χ₁ ≤ π`, then `χ₀ < χ < χ₁`. -/
lemma arccos_mem_Ioo_of_mul_mem_Ioo {a : ℝ} (ha : 0 < a) {χ₀ χ₁ : ℝ} (h₀ : 0 ≤ χ₀)
    (h₀₁ : χ₀ < χ₁) (h₁ : χ₁ ≤ π) {p : S³}
    (hp : a * (p : ℝ⁴) 0 ∈ Set.Ioo (a * Real.cos χ₁) (a * Real.cos χ₀)) :
    χ₀ < Real.arccos ((p : ℝ⁴) 0) ∧ Real.arccos ((p : ℝ⁴) 0) < χ₁ := by
  have hlo : Real.cos χ₁ < (p : ℝ⁴) 0 := lt_of_mul_lt_mul_left hp.1 ha.le
  have hhi : (p : ℝ⁴) 0 < Real.cos χ₀ := lt_of_mul_lt_mul_left hp.2 ha.le
  have hp0 : (p : ℝ⁴) 0 ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : ‖(p : ℝ⁴) 0‖ ≤ ‖(p : ℝ⁴)‖ := PiLp.norm_apply_le (p : ℝ⁴) 0
    rw [norm_eq_of_mem_sphere p, Real.norm_eq_abs] at h1
    exact abs_le.mp h1
  have hc₀' : Real.cos χ₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos χ₀, Real.cos_le_one χ₀⟩
  have hc₁' : Real.cos χ₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos χ₁, Real.cos_le_one χ₁⟩
  constructor
  · rw [← Real.arccos_cos h₀ (h₀₁.le.trans h₁)]
    exact Real.strictAntiOn_arccos hp0 hc₀' hhi
  · rw [← Real.arccos_cos (h₀.trans h₀₁.le) h₁]
    exact Real.strictAntiOn_arccos hc₁' hp0 hlo

/-- A bump seed in the band of an annulus: for `0 ≤ χ₀ < χ₁ ≤ π` there is a smooth seed
supported in the open band `a cos χ₁ < u < a cos χ₀` of heights of the annulus `χ₀ < χ < χ₁`,
whose deformation is nonzero. -/
lemma exists_seed_annulus {a : ℝ} (ha : 0 < a) {χ₀ χ₁ : ℝ} (h₀ : 0 ≤ χ₀) (h₀₁ : χ₀ < χ₁)
    (h₁ : χ₁ ≤ π) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      tsupport ψ ⊆ Set.Ioo (a * Real.cos χ₁) (a * Real.cos χ₀) ∧ ∃ p : S³, axialTT a ψ p ≠ 0 := by
  set c₀ := Real.cos χ₀
  set c₁ := Real.cos χ₁
  have hc : c₁ < c₀ := Real.cos_lt_cos_of_nonneg_of_le_pi h₀ h₁ h₀₁
  have hc₀ : c₀ ≤ 1 := Real.cos_le_one χ₀
  have hc₁ : -1 ≤ c₁ := Real.neg_one_le_cos χ₁
  set m := a * (c₀ + c₁) / 2
  set r := a * (c₀ - c₁) / 4
  have hr : 0 < r := by positivity
  let f : ContDiffBump m := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨f, f.contDiff, fun u hu ↦ ?_, ?_⟩
  · rw [f.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hu
    simp only [f, m, r] at hu
    constructor <;> nlinarith [hu.1, hu.2]
  · have ht : ((c₀ + c₁) / 2) ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, abs_lt]
      constructor <;> linarith
    obtain ⟨p, -, hp⟩ := exists_axialTT_ne_zero ha.ne' ht (ψ := f) (by
      rw [show a * ((c₀ + c₁) / 2) = m by ring]
      rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
      exact one_ne_zero)
    exact ⟨p, hp⟩

/-- A compactly supported TT tensor: for `0 ≤ χ₀ < χ₁ ≤ π` there is a
smooth seed (a bump function in the height `a cos χ`) whose deformation is nonzero and vanishes
outside the annulus `χ₀ < χ < χ₁`, `χ = arccos ⟪e₀, p⟫` the polar angle from the pole. With
`isTransverseTraceless_axialTT` and `contMDiff_axialTT` it is a smooth nonzero TT tensor of `γ̄`
supported in the annulus. -/
lemma exists_axialTT_annulus {a : ℝ} (ha : 0 < a) {χ₀ χ₁ : ℝ} (h₀ : 0 ≤ χ₀) (h₀₁ : χ₀ < χ₁)
    (h₁ : χ₁ ≤ π) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ p : S³, axialTT a ψ p ≠ 0 →
        χ₀ < Real.arccos ((p : ℝ⁴) 0) ∧ Real.arccos ((p : ℝ⁴) 0) < χ₁) ∧
      ∃ p : S³, axialTT a ψ p ≠ 0 := by
  obtain ⟨ψ, hψ, hsupp, hne⟩ := exists_seed_annulus ha h₀ h₀₁ h₁
  refine ⟨ψ, hψ, fun p hp ↦ arccos_mem_Ioo_of_mul_mem_Ioo ha h₀ h₀₁ h₁ (hsupp ?_), hne⟩
  by_contra h
  exact hp (axialTT_eq_zero h)

/-- Bump seeds in disjoint subbands: for every `k` there are `k` smooth seeds, each with a
nonzero deformation, supported in the band of the annulus `χ₀ < χ < χ₁`, with pairwise disjoint
supports, one in the band of each of `k` consecutive subannuli of equal width. -/
lemma exists_seed_subannuli {a : ℝ} (ha : 0 < a) {χ₀ χ₁ : ℝ} (h₀ : 0 ≤ χ₀)
    (h₀₁ : χ₀ < χ₁) (h₁ : χ₁ ≤ π) (k : ℕ) :
    ∃ ψ : Fin k → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (ψ i)) ∧ (∀ i, ∃ p : S³, axialTT a (ψ i) p ≠ 0) ∧
      (∀ i, tsupport (ψ i) ⊆ Set.Ioo (a * Real.cos χ₁) (a * Real.cos χ₀)) ∧
      ∀ i j, i ≠ j → Disjoint (tsupport (ψ i)) (tsupport (ψ j)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  set δ := (χ₁ - χ₀) / k
  have hδ : 0 < δ := div_pos (by linarith) (by exact_mod_cast hk)
  have hkδ : (k : ℝ) * δ = χ₁ - χ₀ := by
    simp only [δ]
    field_simp
  -- the endpoints `χ₀ + j δ` of the subannuli lie in `[χ₀, χ₁]`
  have hend (j : ℕ) (hj : j ≤ k) : 0 ≤ χ₀ + j * δ ∧ χ₀ + j * δ ≤ π := by
    have : (j : ℝ) ≤ k := by exact_mod_cast hj
    have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    constructor <;> nlinarith
  have hcos {j j' : ℕ} (hj' : j' ≤ k) (hjj' : j ≤ j') :
      Real.cos (χ₀ + j' * δ) ≤ Real.cos (χ₀ + j * δ) := by
    have : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
    exact Real.cos_le_cos_of_nonneg_of_le_pi (hend j (hjj'.trans hj')).1 (hend j' hj').2
      (by nlinarith)
  have hsub (i : Fin k) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      tsupport ψ ⊆ Set.Ioo (a * Real.cos (χ₀ + (i + 1 : ℕ) * δ)) (a * Real.cos (χ₀ + i * δ)) ∧
      ∃ p : S³, axialTT a ψ p ≠ 0 :=
    exists_seed_annulus ha (hend i i.isLt.le).1 (by push_cast; nlinarith)
      (hend (i + 1) i.isLt).2
  choose ψ hψ hsupp hne using hsub
  refine ⟨ψ, hψ, hne, fun i u hu ↦ ?_, fun i j hij ↦ ?_⟩
  · have hlo := hcos (j := (i : ℕ) + 1) (j' := k) le_rfl i.isLt
    have hhi := hcos (j := 0) (j' := i) i.isLt.le (Nat.zero_le _)
    rw [hkδ, add_sub_cancel] at hlo
    simp only [Nat.cast_zero, zero_mul, add_zero] at hhi
    have := hsupp i hu
    exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlo ha.le) this.1,
      lt_of_lt_of_le this.2 (mul_le_mul_of_nonneg_left hhi ha.le)⟩
  · -- the band of `i` lies above the band of `j` when `i < j`, and conversely
    have key (i j : Fin k) (hlt : i < j) : Disjoint (tsupport (ψ i)) (tsupport (ψ j)) := by
      refine Set.disjoint_left.mpr fun u hui huj ↦ ?_
      have h1 := hsupp i hui
      have h2 := hsupp j huj
      have hc := hcos (j := (i : ℕ) + 1) (j' := j) j.isLt.le hlt
      have := mul_le_mul_of_nonneg_left hc ha.le
      linarith [h1.1, h2.2]
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact key i j hlt
    · exact (key j i hlt).symm

/-- TT tensors in disjoint subannuli: for every
`k` there are `k` smooth seeds whose deformations are nonzero, supported in the annulus, and have
pairwise disjoint supports, one in each of `k` consecutive subannuli of equal width. -/
lemma exists_axialTT_subannuli {a : ℝ} (ha : 0 < a) {χ₀ χ₁ : ℝ} (h₀ : 0 ≤ χ₀)
    (h₀₁ : χ₀ < χ₁) (h₁ : χ₁ ≤ π) (k : ℕ) :
    ∃ ψ : Fin k → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (ψ i)) ∧ (∀ i, ∃ p : S³, axialTT a (ψ i) p ≠ 0) ∧
      (∀ i (p : S³), axialTT a (ψ i) p ≠ 0 →
        χ₀ < Real.arccos ((p : ℝ⁴) 0) ∧ Real.arccos ((p : ℝ⁴) 0) < χ₁) ∧
      ∀ i j (p : S³), i ≠ j → axialTT a (ψ i) p = 0 ∨ axialTT a (ψ j) p = 0 := by
  obtain ⟨ψ, hψ, hne, hsupp, hdisj⟩ := exists_seed_subannuli ha h₀ h₀₁ h₁ k
  have hmem (i : Fin k) (p : S³) (hp : axialTT a (ψ i) p ≠ 0) :
      a * (p : ℝ⁴) 0 ∈ tsupport (ψ i) := by
    by_contra h
    exact hp (axialTT_eq_zero h)
  refine ⟨ψ, hψ, hne, fun i p hp ↦ arccos_mem_Ioo_of_mul_mem_Ioo ha h₀ h₀₁ h₁
    (hsupp i (hmem i p hp)), fun i j p hij ↦ ?_⟩
  by_contra hcon
  obtain ⟨hpi, hpj⟩ := not_or.mp hcon
  exact Set.disjoint_left.mp (hdisj i j hij) (hmem i p hpi) (hmem j p hpj)

end PseudoRiemannian.FLRW
