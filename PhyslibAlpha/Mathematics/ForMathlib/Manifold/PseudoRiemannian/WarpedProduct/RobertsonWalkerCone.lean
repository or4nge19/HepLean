/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.RobertsonWalkerNull
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.CausalCut
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric.Rotation
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullFocusing
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.NullFrame
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Deriv.Inverse
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PiL2
public import PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# The light cones of a closed Robertson–Walker spacetime

On the warped product `J ×_a S^m` of the time axis `(J, -dt²)` and the round unit sphere of an
inner product space `V`, the radial null field from a pole `e` is the null lift
`k = a⁻¹ ∂̃_t + a⁻² P̃` of the polar field `P = grad arccos ⟪e, ·⟫`.

## i. Overview

Off the poles `±e` it is null
and geodesic in the affine parameter `dλ = a dt`, it commutes with the lifted rotations fixing
`e`, and on them `∇_K̃ k = a⁻² (cot χ + ȧ) K̃`, `χ` the polar angle. The generators of the light
cone of an event `(u, e)`, at cosmic time `t` at polar angle `χ = ∫_u^t a⁻¹` on a great circle
through `e`, are integral curves of `k` up to the first antipode.

On `J ×_a S^{m+1}` the lifted rotations of the planes `(n, vᵢ)`, for an orthonormal family
`e, n, v₁, …, vₘ`, are Lie-transported connecting fields along the generator in the direction
`n`, with Gram matrix `(a sin χ)²` times the identity. So the areal radius of the cone is
`r = a sin χ`, the cone is shear- and twist-free, and every hypothesis of
`CovariantDerivative.hasDerivAt_arealRadius_velocity` and
`CovariantDerivative.clock_comparison_arealRadius` holds along a generator. This gives the per-ray
Jacobi equation `d²r/dλ² = -r Ric(k, k) / m` and, under null convergence, the clock inequality
`r(l₁) - r(l₀) ≤ r'(l₀) (l₁ - l₀)`, with equality iff the null Ricci curvature vanishes on the
segment. On the cone of an event `(u, e)` it reads `a(T) sin χ(T) ≤ (∫_u^T a) / a(u)` whenever
`χ(T) ≤ 2π`.

* `PseudoRiemannian.RobertsonWalker.radialNull J m a e`: the radial null field from the pole `e`.
* `PseudoRiemannian.RobertsonWalker.coneTime J a u`: cosmic time along the generators, as a
  function of the affine parameter.
* `PseudoRiemannian.RobertsonWalker.coneGenerator J a x₀ n`: the generator of the light cone of
  `x₀` in the direction `n`.
* `PseudoRiemannian.RobertsonWalker.radialCutField J v`: the `m` connecting fields.

**Implementation notes**

Nothing is asked of the scale beyond positivity: a `C¹` warped metric whose Levi-Civita connection
is `C¹` has a `C²` scale (`contDiffOn_two_of_contMDiffCovariantDerivative_sphere`). At the poles
`radialNull` is the junk value `a⁻¹ ∂̃_t`, since the gradient of `arccos ⟪e, ·⟫` vanishes there;
`clock_comparison_coneGenerator` asks null convergence only before the first antipode, where the
generator is off the poles. Up to the first antipode (`χ(T) ≤ π`) it is the clock inequality of
the cone; for `π < χ(T) ≤ 2π` its left side is nonpositive.

## ii. Key results

* `PseudoRiemannian.RobertsonWalker.inner_radialNull`,
  `PseudoRiemannian.RobertsonWalker.cov_radialNull_self`: `k` is null and geodesic off the poles.
* `PseudoRiemannian.RobertsonWalker.mlieBracket_radialNull_liftF_rotationField`,
  `PseudoRiemannian.RobertsonWalker.cov_radialNull_liftF_rotationField`: `k` commutes with the
  lifted rotations fixing the pole, and its cuts are umbilic.
* `PseudoRiemannian.RobertsonWalker.velocity_coneGenerator`: the generators are integral curves of
  `k`.
* `PseudoRiemannian.RobertsonWalker.arealRadius_radialCutField`: the areal radius of the cone is
  `a sin χ`.
* `PseudoRiemannian.RobertsonWalker.exists_frames_radialNull`: along a generator, the cone is a
  regular, shear- and twist-free null geodesic congruence with adapted frames.
* `PseudoRiemannian.RobertsonWalker.hasDerivAt_deriv_mul_sin_radialNull_sphere`: the **per-ray
  Jacobi equation** on the cone.
* `PseudoRiemannian.RobertsonWalker.clock_comparison_radialNull_sphere`,
  `PseudoRiemannian.RobertsonWalker.clock_comparison_coneGenerator`: the clock inequality on the
  cone, and on the cone of an event.
* `PseudoRiemannian.RobertsonWalker.sqrt_sqrt_det_gram_radialCutField`,
  `PseudoRiemannian.RobertsonWalker.hasDerivAt_deriv_mul_sin_radialNull`,
  `PseudoRiemannian.RobertsonWalker.clock_comparison_radialNull`: the same in dimension four.

## iii. Table of contents

- A. The light cones of a closed Robertson–Walker spacetime
- B. The generators of the light cone of an event
- C. The light cone of `J ×_a S^{m+1}`
- D. The cone of an event
- E. Dimension four

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 7.35 (warped products) and Definition 12.7 (Robertson–Walker spacetimes).
-/

/-!
## A. The light cones of a closed Robertson–Walker spacetime
-/

public section

open Bundle NormedSpace VectorField FiberBundle TopologicalSpace CovariantDerivative Real Filter Set
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian.RobertsonWalker

section General

variable {J : Opens ℝ}

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

@[expose] public section

/-- The _radial null field_ of a Robertson–Walker spacetime `J ×_a S^m` from the pole `e`: the
null lift `a⁻¹ ∂̃_t + a⁻² P̃` of the polar field `P = grad arccos ⟪e, ·⟫` of the round sphere. Off
the poles `±e` it is an affinely parametrized null geodesic field (`inner_radialNull`,
`cov_radialNull_self`), whose integral curves include the generators of the future light cones of
the worldline `t ↦ (t, e)` (`velocity_coneGenerator`). At the poles it is the junk value
`a⁻¹ ∂̃_t`. -/
noncomputable def radialNull (J : Opens ℝ) (m : ℕ) [Fact (Module.finrank ℝ V = m + 1)]
    (a : ℝ → ℝ) (e : V) :
    Π x : ↥J × Metric.sphere (0 : V) 1, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) x :=
  nullLift 𝓘(ℝ, ℝ) (𝓡 m) (a ∘ Subtype.val) (unitTime J)
    (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V))))

end

variable {m : ℕ} [Fact (Module.finrank ℝ V = m + 1)]

/-- The radial null field is `C^n` off the poles, for a `C^n` scale factor, `n ≤ ∞`. -/
lemma contMDiffAt_radialNull {n : ℕ∞ω} (hn : n ≤ ∞) {a : ℝ → ℝ} {e : V}
    {x : ↥J × Metric.sphere (0 : V) 1} (ha : ContDiffAt ℝ n a x.1) (ha0 : a x.1 ≠ 0)
    (hx : inner ℝ e (x.2 : V) ^ 2 < 1) : CMDiffAt n (T% (radialNull J m a e)) x :=
  contMDiffAt_nullLift (f := a ∘ Subtype.val)
    (contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr ha)) ha0
    (((contMDiff_unitTime J) x.1).of_le hn)
    ((contMDiffAt_gradient_arccos_inner_sphere e hx).of_le hn)

/-- The radial null field commutes with the lifted rotations fixing the pole, off the
poles: `[k, K̃_{u v}] = 0` for `⟪e, u⟫ = ⟪e, v⟫ = 0`. -/
lemma mlieBracket_radialNull_liftF_rotationField {a : ℝ → ℝ} {e u v : V}
    {x : ↥J × Metric.sphere (0 : V) 1} (hu : inner ℝ e u = 0) (hv : inner ℝ e v = 0)
    (ha : DifferentiableAt ℝ a x.1) (ha0 : a x.1 ≠ 0) (hx : inner ℝ e (x.2 : V) ^ 2 < 1) :
    mlieBracket (𝓘(ℝ, ℝ).prod (𝓡 m)) (radialNull J m a e)
      (liftF 𝓘(ℝ, ℝ) (𝓡 m)
        (rotationField (𝓡 m) ((↑) : Metric.sphere (0 : V) 1 → V) u v)) x = 0 := by
  have hf : MDiffAt (a ∘ (Subtype.val : J → ℝ)) x.1 :=
    ha.mdifferentiableAt.comp x.1 ((contMDiff_subtype_val (n := 1) x.1).mdifferentiableAt
      one_ne_zero)
  have hU : MDiffAt (T% (unitTime J)) x.1 :=
    ((contMDiff_unitTime J) x.1).mdifferentiableAt (by simp)
  have hP := (contMDiffAt_gradient_arccos_inner_sphere (m := m) e hx).mdifferentiableAt
    (by simp)
  have hK := ((contMDiff_rotationField_sphere (m := m) u v) x.2).mdifferentiableAt (by simp)
  rw [radialNull, mlieBracket_nullLift_liftF hf ha0 hU hP hK, liftF_apply,
    mlieBracket_gradient_arccos_inner_sphere_rotationField
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (𝓡 m)
        (M := Metric.sphere (0 : V) 1)) hu hv hx,
    map_zero, smul_zero]

/-- The generators of the cone: a curve of `J × S^m` whose sphere component near `t` is
`cos (χ s) • e + sin (χ s) • n`, with `e`, `n` orthonormal and `sin (χ t) > 0`, and whose
components have `dt/dλ = 1 / a`, `dχ/dλ = 1 / a²`, is differentiable at `t` with velocity the
radial null field. -/
lemma velocity_eq_radialNull {a : ℝ → ℝ} {e n : V} (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (hen : inner ℝ e n = 0) {γ : ℝ → ↥J × Metric.sphere (0 : V) 1} {χ : ℝ → ℝ} {t : ℝ}
    (hγ : ∀ᶠ s in 𝓝 t, ((γ s).2 : V) = cos (χ s) • e + sin (χ s) • n)
    (hτ : HasDerivAt (fun s ↦ ((γ s).1 : ℝ)) (a (γ t).1)⁻¹ t)
    (hχ : HasDerivAt χ (a (γ t).1 ^ 2)⁻¹ t) (hsin : 0 < sin (χ t)) :
    MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) γ t ∧
      (velocity (𝓘(ℝ, ℝ).prod (𝓡 m)) γ t).2 = radialNull J m a e (γ t) := by
  have h1 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ) (Prod.fst ∘ γ) t :=
    (mdifferentiableAt_subtypeVal_comp_iff J _ t).mp
      (mdifferentiableAt_iff_differentiableAt.mpr hτ.differentiableAt)
  obtain ⟨h2, hv2⟩ := velocity_eq_smul_gradient_arccos_inner_sphere (m := m)
    (c := Prod.snd ∘ γ) he hn hen hγ hχ hsin
  have hm := (mdifferentiableAt_prod_iff γ).mpr ⟨h1, h2⟩
  exact ⟨hm, velocity_eq_nullLift hm (velocity_eq_smul_unitTime (τ := Prod.fst ∘ γ) hτ) hv2⟩

variable [∀ b : J, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ) b)]
  (hg : ∀ (b : J) (u v : TangentSpace 𝓘(ℝ, ℝ) b), pseudoInner ℝ u v =
    timeForm b (tangentSpaceCastModel 𝓘(ℝ, ℝ) b u) (tangentSpaceCastModel 𝓘(ℝ, ℝ) b v))
  [∀ x : ↥J × Metric.sphere (0 : V) 1,
    PseudoInnerProductSpace ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) x)]
  {a : ℝ → ℝ}
  (hW : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 m) (Metric.sphere (0 : V) 1) (a ∘ (Subtype.val : J → ℝ)))
  {e : V} {x : ↥J × Metric.sphere (0 : V) 1}

include hW

/-- The pairing of the radial null field with a vertical lift is the pairing on the sphere. -/
lemma inner_radialNull_liftF (K : Π p : Metric.sphere (0 : V) 1, TangentSpace (𝓡 m) p) :
    pseudoInner ℝ (radialNull J m a e x) (liftF 𝓘(ℝ, ℝ) (𝓡 m) K x) =
      pseudoInner ℝ (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V)))
        x.2)
        (K x.2) := by
  have hf0 := hW.ne_zero x.1
  rw [radialNull, nullLift_apply, liftF_apply, pseudoInner_add_left,
    hW.inner_inlT_inrT, hW.inner_inrT_inrT, real_pseudoInner_smul_left]
  field_simp
  ring

include hg

/-- The radial field is null off the poles. -/
lemma inner_radialNull (he : ‖e‖ = 1) (hx : inner ℝ e (x.2 : V) ^ 2 < 1) :
    pseudoInner ℝ (radialNull J m a e x) (radialNull J m a e x) = 0 :=
  inner_nullLift hg hW (inner_gradient_arccos_inner_sphere (m := m) he hx)

/-- The pairing of the radial null field with `∂̃_t` is `⟪∂̃_t, k⟫ = -1 / a`. -/
lemma inner_liftB_unitTime_radialNull :
    pseudoInner ℝ (liftB 𝓘(ℝ, ℝ) (𝓡 m) (F := Metric.sphere (0 : V) 1) (unitTime J) x)
      (radialNull J m a e x) = -(a x.1)⁻¹ := by
  rw [radialNull, nullLift_apply, liftB_apply, pseudoInner_add_right,
    hW.inner_inlT_inlT, hW.inner_inlT_inrT, pseudoInner_smul_right,
    inner_unitTime_self hg, add_zero, Function.comp_apply]
  ring

variable [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _)]
  [IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 m)) 1 (ℝ × EuclideanSpace ℝ (Fin m))
    (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) : ↥J × Metric.sphere (0 : V) 1 → Type _)]
  {cov : CovariantDerivative (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × EuclideanSpace ℝ (Fin m))
    (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) : ↥J × Metric.sphere (0 : V) 1 → Type _)}
  (hcov : cov.IsPseudoLeviCivitaConnection)
include hcov

/-- The radial null field is geodesic off the poles: `∇_k k = 0`, in the affine
parametrization `dλ = a dt`. -/
lemma cov_radialNull_self (he : ‖e‖ = 1) (ha : DifferentiableAt ℝ a x.1)
    (hx : inner ℝ e (x.2 : V) ^ 2 < 1) :
    cov (radialNull J m a e) x (radialNull J m a e x) = 0 := by
  have hP := (contMDiffAt_gradient_arccos_inner_sphere (m := m) e hx).mdifferentiableAt
    (by simp)
  have hcovF := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (𝓡 m)
    (M := Metric.sphere (0 : V) 1)
  rw [radialNull, cov_nullLift_self hg hW hcov
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, ℝ) (M := J)) hcovF ha hP
    (inner_gradient_arccos_inner_sphere he hx),
    cov_gradient_arccos_inner_sphere_self hcovF he hx, smul_zero, map_zero]

omit hg in
/-- The optical deformation on the lifted rotations: off the poles,
`∇_K̃ k = a⁻² (cot χ + ȧ) K̃` for a rotation `K = K_{u v}` fixing the pole, with
`cot χ = ⟪e, x⟫ / √(1 - ⟪e, x⟫²)`. The cuts are umbilic, so the cone is shear-free. -/
lemma cov_radialNull_liftF_rotationField {u v : V} (hu : inner ℝ e u = 0)
    (hv : inner ℝ e v = 0) (ha : DifferentiableAt ℝ a x.1)
    (hx : inner ℝ e (x.2 : V) ^ 2 < 1) :
    cov (radialNull J m a e) x (liftF 𝓘(ℝ, ℝ) (𝓡 m)
        (rotationField (𝓡 m) ((↑) : Metric.sphere (0 : V) 1 → V) u v) x) =
      ((a x.1 ^ 2)⁻¹ * (inner ℝ e (x.2 : V) / √(1 - inner ℝ e (x.2 : V) ^ 2) + deriv a x.1)) •
        liftF 𝓘(ℝ, ℝ) (𝓡 m)
          (rotationField (𝓡 m) ((↑) : Metric.sphere (0 : V) 1 → V) u v) x := by
  have hP := (contMDiffAt_gradient_arccos_inner_sphere (m := m) e hx).mdifferentiableAt
    (by simp)
  have hcovF := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (𝓡 m)
    (M := Metric.sphere (0 : V) 1)
  rw [liftF_apply, radialNull, cov_nullLift_inrT_of_inner_eq_zero hW hcov
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, ℝ) (M := J)) hcovF ha hP _
    (inner_rotationField_gradient_arccos_inner_sphere hu hv hx),
    cov_gradient_arccos_inner_sphere_rotationField hcovF hu hv hx, ← add_smul, smul_smul,
    map_smul]

end General

/-!
## B. The generators of the light cone of an event
-/

section Generator

variable {J : Opens ℝ} {a : ℝ → ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

@[expose] public section

/-- Cosmic time along the radial null generators of `J ×_a S^m` from a vertex at cosmic time
`u`, as a function of the affine parameter `λ = ∫_u^t a` (`dλ = a dt`): the inverse of
`t ↦ ∫_u^t a` on `J` (`coneTime_integral`). Outside the range of the affine parameter it is the
junk value of `Function.invFunOn`. -/
noncomputable def coneTime (J : Opens ℝ) (a : ℝ → ℝ) (u : ℝ) : ℝ → ℝ :=
  Function.invFunOn (fun t ↦ ∫ z in u..t, a z) J

open scoped Classical in
/-- The generator of the future light cone of the event `x₀ = (u, e)` in the direction `n`, in
its affine parameter `λ`: at cosmic time `t = coneTime J a u λ` it is at polar angle
`χ = ∫_u^t a⁻¹` (the conformal time elapsed since `u`) on the great circle
`cos χ • e + sin χ • n`. Junk values: where `coneTime` leaves `J` the time component is `u`;
unless `n` is a unit vector orthogonal to `e` the sphere component is `e`. -/
noncomputable def coneGenerator (J : Opens ℝ) (a : ℝ → ℝ) (x₀ : ↥J × Metric.sphere (0 : V) 1)
    (n : V) (l : ℝ) : ↥J × Metric.sphere (0 : V) 1 :=
  (if hl : coneTime J a x₀.1 l ∈ J then ⟨_, hl⟩ else x₀.1,
    if hn : ‖n‖ = 1 ∧ inner ℝ (x₀.2 : V) n = 0 then
      ⟨cos (∫ z in (x₀.1 : ℝ)..coneTime J a x₀.1 l, (a z)⁻¹) • (x₀.2 : V) +
          sin (∫ z in (x₀.1 : ℝ)..coneTime J a x₀.1 l, (a z)⁻¹) • n,
        InnerProductGeometry.cos_smul_add_sin_smul_mem_sphere (norm_eq_of_mem_sphere x₀.2) hn.1
          hn.2 _⟩
    else x₀.2)

end

variable (hJ : Convex ℝ (J : Set ℝ)) (ha : ContinuousOn a J)
include hJ ha

/-- The affine parameter `λ(t) = ∫_u^t a` of the radial null generators: `dλ = a dt`. -/
lemma hasDerivAt_affineParameter {u t : ℝ} (hu : u ∈ J) (ht : t ∈ J) :
    HasDerivAt (fun t ↦ ∫ z in u..t, a z) (a t) t :=
  ha.hasDerivAt_primitive_of_isOpen J.isOpen hJ.ordConnected hu ht

variable (ha0 : ∀ t ∈ J, 0 < a t)
include ha0

/-- The polar angle of the generators is the conformal time `χ(t) = ∫_u^t a⁻¹` elapsed since the
vertex: `dχ/dt = 1 / a`. -/
lemma hasDerivAt_conformalAngle {u t : ℝ} (hu : u ∈ J) (ht : t ∈ J) :
    HasDerivAt (fun t ↦ ∫ z in u..t, (a z)⁻¹) (a t)⁻¹ t :=
  (ha.inv₀ fun z hz ↦ (ha0 z hz).ne').hasDerivAt_primitive_of_isOpen J.isOpen hJ.ordConnected hu
    ht

/-- Kinematics of the areal radius in cosmic time: for `χ(t) = ∫_u^t a⁻¹`, the radius
`r = a sin χ` has `dr/dt = ȧ sin χ + cos χ = a p`, with `p = (ȧ sin χ + cos χ) / a` its slope in the
affine parameter `dλ = a dt`. No field equation is used. -/
lemma hasDerivAt_mul_sin_conformalAngle {u t : ℝ} (hu : u ∈ J) (ht : t ∈ J)
    (hd : DifferentiableAt ℝ a t) :
    HasDerivAt (fun t ↦ a t * sin (∫ z in u..t, (a z)⁻¹))
      (deriv a t * sin (∫ z in u..t, (a z)⁻¹) + cos (∫ z in u..t, (a z)⁻¹)) t := by
  have hχ := hasDerivAt_conformalAngle hJ ha ha0 hu ht
  refine (hd.hasDerivAt.mul hχ.sin).congr_deriv ?_
  have := (ha0 t ht).ne'
  field_simp

/-- The conformal angle from a vertex is strictly increasing on the time axis: it is a conformal
parameter (`strictMonoOn_conformalParameter`). -/
lemma strictMonoOn_conformalAngle {u : ℝ} (hu : u ∈ J) :
    StrictMonoOn (fun t ↦ ∫ z in u..t, (a z)⁻¹) J :=
  strictMonoOn_conformalParameter (f := a ∘ Subtype.val) (fun b ↦ ha0 b b.2)
    (fun b ↦ hasDerivAt_conformalAngle hJ ha ha0 hu b.2) hJ

/-- Before the first antipode the polar angle of the cone is in `(0, π)`. -/
lemma sin_conformalAngle_pos {u v t : ℝ} (hu : u ∈ J) (hv : v ∈ J)
    (hπ : ∫ z in u..v, (a z)⁻¹ ≤ π) (ht : t ∈ Ioo u v) : 0 < sin (∫ z in u..t, (a z)⁻¹) := by
  have hmono := strictMonoOn_conformalAngle hJ ha ha0 hu
  have htJ : t ∈ J := hJ.ordConnected.out hu hv (Ioo_subset_Icc_self ht)
  have h0 := hmono hu htJ ht.1
  simp only [intervalIntegral.integral_same] at h0
  exact Real.sin_pos_of_pos_of_lt_pi h0 ((hmono htJ hv ht.2).trans_le hπ)

/-- Up to the first antipode the polar angle of the cone is in `[0, π]`. -/
lemma sin_conformalAngle_nonneg {u v t : ℝ} (hu : u ∈ J) (hv : v ∈ J)
    (hπ : ∫ z in u..v, (a z)⁻¹ ≤ π) (ht : t ∈ Icc u v) : 0 ≤ sin (∫ z in u..t, (a z)⁻¹) := by
  have hmono := (strictMonoOn_conformalAngle hJ ha ha0 hu).monotoneOn
  have htJ : t ∈ J := hJ.ordConnected.out hu hv ht
  have h0 := hmono hu htJ ht.1
  simp only [intervalIntegral.integral_same] at h0
  exact Real.sin_nonneg_of_nonneg_of_le_pi h0 ((hmono htJ hv ht.2).trans hπ)

/-- `coneTime` inverts the affine parameter on the time axis. -/
lemma coneTime_integral {u t : ℝ} (hu : u ∈ J) (ht : t ∈ J) :
    coneTime J a u (∫ z in u..t, a z) = t :=
  (hasDerivAt_invFunOn_of_hasDerivAt_ne_zero J.isOpen hJ
    (fun _ hx ↦ hasDerivAt_affineParameter hJ ha hu hx) fun x hx ↦ (ha0 x hx).ne').1 t ht

/-- The generator in its affine parameter: on the segment `[0, ∫_u^v a]` the cosmic time
`coneTime` lies in `[u, v]`, inverts the affine parameter, and has `dt/dλ = 1 / a`. -/
lemma coneTime_mem_Icc {u v l : ℝ} (hu : u ∈ J) (hv : v ∈ J) (huv : u ≤ v)
    (hl : l ∈ Icc 0 (∫ z in u..v, a z)) :
    coneTime J a u l ∈ Icc u v ∧ ∫ z in u..coneTime J a u l, a z = l ∧
      HasDerivAt (coneTime J a u) (a (coneTime J a u l))⁻¹ l := by
  have hinv := hasDerivAt_invFunOn_of_hasDerivAt_ne_zero J.isOpen hJ
    (fun _ hx ↦ hasDerivAt_affineParameter hJ ha hu hx) fun x hx ↦ (ha0 x hx).ne'
  have hsub : Icc u v ⊆ J := hJ.ordConnected.out hu hv
  have hcont : ContinuousOn (fun t ↦ ∫ z in u..t, a z) (Icc u v) := fun t ht ↦
    (hasDerivAt_affineParameter hJ ha hu (hsub ht)).continuousAt.continuousWithinAt
  have hIVT := intermediate_value_Icc huv hcont
  simp only [intervalIntegral.integral_same] at hIVT
  obtain ⟨t, ht, rfl⟩ := hIVT hl
  have htJ := hsub ht
  have hmem : (∫ z in u..t, a z) ∈ (fun t ↦ ∫ z in u..t, a z) '' J := ⟨t, htJ, rfl⟩
  have h3 := (hinv.2 _ hmem).2.2
  have he : coneTime J a u (∫ z in u..t, a z) = t := coneTime_integral hJ ha ha0 hu htJ
  rw [he]
  refine ⟨ht, rfl, ?_⟩
  rwa [show Function.invFunOn (fun t ↦ ∫ z in u..t, a z) J (∫ z in u..t, a z) = t from he] at h3

/-- In the interior of the segment the generator is strictly between its endpoints. -/
lemma coneTime_mem_Ioo {u v l : ℝ} (hu : u ∈ J) (hv : v ∈ J) (huv : u ≤ v)
    (hl : l ∈ Ioo 0 (∫ z in u..v, a z)) : coneTime J a u l ∈ Ioo u v := by
  obtain ⟨ht, he, -⟩ := coneTime_mem_Icc hJ ha ha0 hu hv huv (Ioo_subset_Icc_self hl)
  refine ⟨lt_of_le_of_ne ht.1 fun h0 ↦ ?_, lt_of_le_of_ne ht.2 fun h0 ↦ ?_⟩
  · rw [← h0, intervalIntegral.integral_same] at he
    exact hl.1.ne he
  · rw [h0] at he
    exact hl.2.ne he.symm

/-- The polar angle along the generator in its affine parameter: `dχ/dλ = 1 / a²`. -/
lemma hasDerivAt_conformalAngle_coneTime {u v l : ℝ} (hu : u ∈ J) (hv : v ∈ J) (huv : u ≤ v)
    (hl : l ∈ Icc 0 (∫ z in u..v, a z)) :
    HasDerivAt (fun l ↦ ∫ z in u..coneTime J a u l, (a z)⁻¹) (a (coneTime J a u l) ^ 2)⁻¹ l := by
  obtain ⟨ht, -, hτ⟩ := coneTime_mem_Icc hJ ha ha0 hu hv huv hl
  exact ((hasDerivAt_conformalAngle hJ ha ha0 hu (hJ.ordConnected.out hu hv ht)).comp l
    hτ).congr_deriv (by rw [pow_two, mul_inv])

/-- The cone starts at the vertex: the generator at `λ = 0` is `x₀`. -/
lemma coneGenerator_zero (x₀ : ↥J × Metric.sphere (0 : V) 1) (n : V) :
    coneGenerator J a x₀ n 0 = x₀ := by
  have h0 : coneTime J a x₀.1 0 = x₀.1 := by
    simpa using coneTime_integral hJ ha ha0 x₀.1.2 x₀.1.2
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp [coneGenerator, h0]
  · by_cases hn : ‖n‖ = 1 ∧ inner ℝ (x₀.2 : V) n = 0 <;> simp [coneGenerator, h0, hn]

/-- The components of the generator on the segment `[0, ∫_u^v a]`, for a unit direction `n`
orthogonal to the pole: cosmic time `coneTime` and the point `cos χ • e + sin χ • n` of the great
circle at the conformal angle `χ = ∫_u^t a⁻¹`. -/
lemma coneGenerator_apply {x₀ : ↥J × Metric.sphere (0 : V) 1} {n : V} (hn : ‖n‖ = 1)
    (hen : inner ℝ (x₀.2 : V) n = 0) {v l : ℝ} (hv : v ∈ J) (huv : (x₀.1 : ℝ) ≤ v)
    (hl : l ∈ Icc 0 (∫ z in (x₀.1 : ℝ)..v, a z)) :
    ((coneGenerator J a x₀ n l).1 : ℝ) = coneTime J a x₀.1 l ∧
      ((coneGenerator J a x₀ n l).2 : V) =
        cos (∫ z in (x₀.1 : ℝ)..coneTime J a x₀.1 l, (a z)⁻¹) • (x₀.2 : V) +
          sin (∫ z in (x₀.1 : ℝ)..coneTime J a x₀.1 l, (a z)⁻¹) • n := by
  have ht := (coneTime_mem_Icc hJ ha ha0 x₀.1.2 hv huv hl).1
  have htJ : coneTime J a x₀.1 l ∈ J := hJ.ordConnected.out x₀.1.2 hv ht
  exact ⟨by simp [coneGenerator, htJ], by simp [coneGenerator, hn, hen]⟩

variable {m : ℕ} [Fact (Module.finrank ℝ V = m + 1)]

/-- The generators are integral curves of the radial null field: inside the segment, before
the first antipode, the velocity of `coneGenerator` in its affine parameter is `radialNull` from
the pole. -/
lemma velocity_coneGenerator {x₀ : ↥J × Metric.sphere (0 : V) 1} {n : V} (hn : ‖n‖ = 1)
    (hen : inner ℝ (x₀.2 : V) n = 0) {v l : ℝ} (hv : v ∈ J) (huv : (x₀.1 : ℝ) ≤ v)
    (hπ : ∫ z in (x₀.1 : ℝ)..v, (a z)⁻¹ ≤ π) (hl : l ∈ Ioo 0 (∫ z in (x₀.1 : ℝ)..v, a z)) :
    MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) (coneGenerator J a x₀ n) l ∧
      (velocity (𝓘(ℝ, ℝ).prod (𝓡 m)) (coneGenerator J a x₀ n) l).2 =
        radialNull J m a (x₀.2 : V) (coneGenerator J a x₀ n l) := by
  have hev : ∀ᶠ r in 𝓝 l, r ∈ Ioo 0 (∫ z in (x₀.1 : ℝ)..v, a z) := Ioo_mem_nhds hl.1 hl.2
  have hl' := Ioo_subset_Icc_self hl
  obtain ⟨-, -, hτ⟩ := coneTime_mem_Icc hJ ha ha0 x₀.1.2 hv huv hl'
  have h1 := (coneGenerator_apply hJ ha ha0 hn hen hv huv hl').1
  refine velocity_eq_radialNull (m := m) (a := a) (norm_eq_of_mem_sphere x₀.2) hn hen
    (χ := fun r ↦ ∫ z in (x₀.1 : ℝ)..coneTime J a x₀.1 r, (a z)⁻¹)
    (Filter.Eventually.of_forall fun r ↦ by simp [coneGenerator, hn, hen]) ?_ ?_
    (sin_conformalAngle_pos hJ ha ha0 x₀.1.2 hv hπ
      (coneTime_mem_Ioo hJ ha ha0 x₀.1.2 hv huv hl))
  · rw [h1]
    refine hτ.congr_of_eventuallyEq ?_
    filter_upwards [hev] with r hr using
      (coneGenerator_apply hJ ha ha0 hn hen hv huv (Ioo_subset_Icc_self hr)).1
  · rw [h1]
    exact hasDerivAt_conformalAngle_coneTime hJ ha ha0 x₀.1.2 hv huv hl'

end Generator

/-!
## C. The light cone of `J ×_a S^{m+1}`
-/

section Cone

variable {J : Opens ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}
  [Fact (Module.finrank ℝ V = m + 1 + 1)]

local notation "Iₘ" => ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 (m + 1))

@[expose] public section

/-- The connecting fields of the light cone of `J ×_a S^{m+1}` from the pole `v 0`, along the
generator in the direction `v 1`: the vertical lifts of the `m` rotations of the planes
`(v 1, v (i + 2))`, which fix the pole. -/
noncomputable def radialCutField (J : Opens ℝ) (v : Fin (m + 2) → V) (i : Fin m) :
    Π x : ↥J × Metric.sphere (0 : V) 1, TangentSpace Iₘ x :=
  liftF 𝓘(ℝ, ℝ) (𝓡 (m + 1))
    (rotationField (𝓡 (m + 1)) ((↑) : Metric.sphere (0 : V) 1 → V) (v 1) (v i.succ.succ))

end

variable [∀ b : J, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ) b)]
  (hg : ∀ (b : J) (u v : TangentSpace 𝓘(ℝ, ℝ) b), pseudoInner ℝ u v =
    timeForm b (tangentSpaceCastModel 𝓘(ℝ, ℝ) b u) (tangentSpaceCastModel 𝓘(ℝ, ℝ) b v))
  [∀ x : ↥J × Metric.sphere (0 : V) 1,
    PseudoInnerProductSpace ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 (m + 1))) x)]
  {a : ℝ → ℝ} (hW : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (Metric.sphere (0 : V) 1)
    (a ∘ (Subtype.val : J → ℝ)))
  {v : Fin (m + 2) → V} (hv : Orthonormal ℝ v) {x : ↥J × Metric.sphere (0 : V) 1} {θ : ℝ}

include hW hv

/-- The Gram matrix of the connecting fields along a generator is `(a sin χ)²` times the
identity. -/
lemma gram_radialCutField (hx : (x.2 : V) = cos θ • v 0 + sin θ • v 1) :
    (Matrix.of fun i j ↦ pseudoInner ℝ
        (radialCutField J v i x)
        (radialCutField J v j x)) = ((a x.1 * sin θ) ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have hh := InnerProductGeometry.inner_cos_smul_add_sin_smul_of_orthonormal hv h01 θ
  have h1 : inner ℝ (v 1) (x.2 : V) = sin θ := by
    rw [hx, hh 1]
    simp [h01.symm]
  have h2 (i : Fin m) : inner ℝ (v i.succ.succ) (x.2 : V) = 0 := by
    rw [hx, hh i.succ.succ]
    simp [Fin.succ_ne_zero, Fin.succ_succ_ne_one]
  have hvv := orthonormal_iff_ite.mp hv
  ext i j
  simp only [Matrix.of_apply, radialCutField, liftF_apply, hW.inner_inrT_inrT,
    inner_rotationField_rotationField_sphere, h1, h2, zero_smul, sub_zero,
    _root_.real_inner_smul_left, _root_.real_inner_smul_right, hvv, Function.comp_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.succ_inj]
  split_ifs <;> ring

/-- The areal radius of the light cone of `J ×_a S^{m+1}` is `a sin χ`: the `2m`-th root
(`CovariantDerivative.arealRadius`) of the Gram determinant of the `m` connecting fields at the
point `cos χ • v 0 + sin χ • v 1` of the generator, `0 ≤ sin χ`. -/
lemma arealRadius_radialCutField (hm : m ≠ 0) (hx : (x.2 : V) = cos θ • v 0 + sin θ • v 1)
    (hθ : 0 ≤ sin θ) : arealRadius (radialCutField J v) x = a x.1 * sin θ := by
  have hr : 0 ≤ a x.1 * sin θ := mul_nonneg (hW.pos x.1).le hθ
  rw [arealRadius, gram_radialCutField hW hv hx, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hr]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [show ((2 * m : ℕ) : ℝ) * (1 / (2 * m : ℝ)) = 1 by push_cast; field_simp, Real.rpow_one]

/-!
## D. The cone of an event
-/

/-- The areal radius along the generator of the cone of an event `x₀ = (u, v 0)` of
`J ×_a S^{m+1}`, `m ≠ 0`, in the direction `v 1`: up to the first antipode, at the affine
parameter `λ`, it is `a sin χ` at the cosmic time `coneTime` of `λ`. -/
lemma arealRadius_coneGenerator (hm : m ≠ 0) (hJ : Convex ℝ (J : Set ℝ))
    (ha : ContinuousOn a J)
    {x₀ : ↥J × Metric.sphere (0 : V) 1} (hx₀ : (x₀.2 : V) = v 0) {T l : ℝ} (hT : T ∈ J)
    (huT : (x₀.1 : ℝ) ≤ T) (hπ : ∫ z in (x₀.1 : ℝ)..T, (a z)⁻¹ ≤ π)
    (hl : l ∈ Icc 0 (∫ z in (x₀.1 : ℝ)..T, a z)) :
    arealRadius (radialCutField J v) (coneGenerator J a x₀ (v 1) l) =
      a (coneTime J a x₀.1 l) * sin (∫ z in (x₀.1 : ℝ)..coneTime J a x₀.1 l, (a z)⁻¹) := by
  have ha0 (t : ℝ) (ht : t ∈ J) : 0 < a t := hW.pos ⟨t, ht⟩
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have hen : inner ℝ (x₀.2 : V) (v 1) = 0 := by rw [hx₀]; exact hv.2 h01
  obtain ⟨h1, h2⟩ := coneGenerator_apply hJ ha ha0 (hv.1 1) hen hT huT hl
  rw [hx₀] at h2
  rw [arealRadius_radialCutField hW hv hm h2 (sin_conformalAngle_nonneg hJ ha ha0 x₀.1.2 hT hπ
    (coneTime_mem_Icc hJ ha ha0 x₀.1.2 hT huT hl).1), h1]

omit hv in
/-- The pole and the direction of a generator extend to an orthonormal frame: if on
`(l₀, l₁)` a curve has time component `τ`, sphere component `cos χ • e + sin χ • n` and
`dχ/dλ = 1 / a(τ)²`, then `e`, `n` are orthonormal, since the angle is continuous and not
locally constant
(`InnerProductGeometry.orthonormal_of_eventually_norm_cos_smul_add_sin_smul_eq_one`), and they
are the first two vectors of an orthonormal family `Fin (m + 2) → V`
(`Orthonormal.exists_orthonormal_fin_extension`). -/
lemma exists_orthonormal_of_generator {e n : V} {γ : ℝ → ↥J × Metric.sphere (0 : V) 1}
    {τ χ : ℝ → ℝ} {l₀ l₁ : ℝ}
    (hγ : ∀ s ∈ Ioo l₀ l₁, ((γ s).1 : ℝ) = τ s ∧
      ((γ s).2 : V) = cos (χ s) • e + sin (χ s) • n)
    (hχ : ∀ s ∈ Ioo l₀ l₁, HasDerivAt χ (a (τ s) ^ 2)⁻¹ s) {t : ℝ} (ht : t ∈ Ioo l₀ l₁) :
    ∃ v : Fin (m + 2) → V, Orthonormal ℝ v ∧ v 0 = e ∧ v 1 = n := by
  have hev : ∀ᶠ s in 𝓝 t, s ∈ Ioo l₀ l₁ := Ioo_mem_nhds ht.1 ht.2
  have ha : (a (τ t) ^ 2)⁻¹ ≠ 0 := by
    refine inv_ne_zero (pow_ne_zero 2 ?_)
    rw [← (hγ t ht).1]
    exact (hW.pos (γ t).1).ne'
  have hen := InnerProductGeometry.orthonormal_of_eventually_norm_cos_smul_add_sin_smul_eq_one
    (e := e) (n := n) (χ := χ) (s₀ := t) (hχ t ht).continuousAt
    (((hχ t ht).eventually_ne ha).frequently.filter_mono nhdsWithin_le_nhds)
    (by
      filter_upwards [hev] with s hs
      rw [← (hγ s hs).2]
      exact norm_eq_of_mem_sphere (γ s).2)
  have hdim : Module.finrank ℝ V = m + 2 := Fact.out
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have h2 : 2 ≤ m + 2 := by omega
  obtain ⟨v, hv, hv'⟩ := hen.exists_orthonormal_fin_extension h2
    (by rw [← hdim, Module.finrank_eq_rank])
  have h0 : Fin.castLE h2 (0 : Fin 2) = 0 := Fin.ext (by simp)
  have h1 : Fin.castLE h2 (1 : Fin 2) = 1 := Fin.ext (by simp)
  refine ⟨v, hv, ?_, ?_⟩
  · simpa [h0] using hv' 0
  · simpa [h1] using hv' 1

omit hv in
/-- The scale of `J ×_a S^{m+1}` is `C²` when the metric is `C¹` and its Levi-Civita
connection is regular: `contDiffOn_two_of_contMDiffCovariantDerivative` with the rotation field
of a plane `(e, n)` at the pole `e`, where it is the unit vector `n`. -/
lemma contDiffOn_two_of_contMDiffCovariantDerivative_sphere
    [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _)]
    [IsContMDiffPseudoRiemannianBundle Iₘ 1 (ℝ × EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace Iₘ : ↥J × Metric.sphere (0 : V) 1 → Type _)]
    {cov : CovariantDerivative Iₘ (ℝ × EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace Iₘ : ↥J × Metric.sphere (0 : V) 1 → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection) :
    ContDiffOn ℝ 2 a J := by
  have hdim : Module.finrank ℝ V = m + 2 := Fact.out
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨v, hv, -⟩ := (Orthonormal.of_isEmpty (𝕜 := ℝ) (fun _ : Fin 0 ↦ (0 : V))
    ).exists_orthonormal_fin_extension (by omega : 0 ≤ m + 2)
    (by rw [← hdim, Module.finrank_eq_rank])
  have hvv := orthonormal_iff_ite.mp hv
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  let p : Metric.sphere (0 : V) 1 := ⟨v 0, mem_sphere_zero_iff_norm.mpr (hv.1 0)⟩
  refine contDiffOn_two_of_contMDiffCovariantDerivative hW hcov
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, ℝ) (M := J))
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (𝓡 (m + 1))
      (M := Metric.sphere (0 : V) 1))
    (V := rotationField (𝓡 (m + 1)) ((↑) : Metric.sphere (0 : V) 1 → V) (v 0) (v 1)) (p := p)
    (((contMDiff_rotationField_sphere (m := m + 1) (v 0) (v 1)) p).of_le (by simp)) ?_
  rw [inner_rotationField_rotationField_sphere]
  simp [p, hvv, h01.symm, hv.ne_zero]

include hg

/-- Adapted frames along a generator of the light cone: at the point `cos χ • v 0 +
sin χ • v 1` with `sin χ > 0`, the radial null field `k`, the transverse vector `a ∂̃_t` and the
connecting fields form a frame `c`, and with the normalized connecting fields `(a sin χ)⁻¹ K̃ᵢ`
an orthonormal screen frame `o`. Their transverse coordinate is `-⟪k, ·⟫`, and the screen
coordinates of `o` are the pairings with its screen vectors. -/
lemma exists_basis_radialNull (hx : (x.2 : V) = cos θ • v 0 + sin θ • v 1) (hθ : 0 < sin θ) :
    ∃ c o : Module.Basis (Option (Option (Fin m))) ℝ (TangentSpace Iₘ x),
      (c none = radialNull J (m + 1) a (v 0) x ∧
        (∀ u, c.repr u (some none) = -pseudoInner ℝ (radialNull J (m + 1) a (v 0) x) u) ∧
        ∀ i, c (some (some i)) = radialCutField J v i x) ∧
      (o none = radialNull J (m + 1) a (v 0) x ∧
        (∀ u, o.repr u (some none) = -pseudoInner ℝ (radialNull J (m + 1) a (v 0) x) u) ∧
        (∀ i u, o.repr u (some (some i)) = pseudoInner ℝ (o (some (some i))) u) ∧
        ∀ i, o (some (some i)) = (a x.1 * sin θ)⁻¹ • radialCutField J v i x) := by
  have hvv := orthonormal_iff_ite.mp hv
  have he : ‖v 0‖ = 1 := hv.1 0
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have hx' : inner ℝ (v 0) (x.2 : V) ^ 2 < 1 := by
    rw [hx]
    exact InnerProductGeometry.inner_cos_smul_add_sin_smul_sq_lt_one he (hv.2 h01) hθ.ne'
  have ha : 0 < a x.1 := hW.pos x.1
  have hr : a x.1 * sin θ ≠ 0 := (mul_pos ha hθ).ne'
  set k := radialNull J (m + 1) a (v 0) x with hk
  set n : TangentSpace Iₘ x := a x.1 • liftB 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (unitTime J) x with hn
  have hkk : pseudoInner ℝ k k = 0 := inner_radialNull hg hW he hx'
  have hkn : pseudoInner ℝ k n = -1 := by
    rw [hn, pseudoInner_smul_right, real_pseudoInner_comm,
      inner_liftB_unitTime_radialNull hg hW]
    field_simp
  have hkw (i : Fin m) : pseudoInner ℝ k (radialCutField J v i x) = 0 := by
    rw [hk, radialCutField, inner_radialNull_liftF hW, real_pseudoInner_comm]
    exact inner_rotationField_gradient_arccos_inner_sphere (by simp [hvv])
      (by simp [hvv, (Fin.succ_ne_zero i.succ).symm]) hx'
  have hnw (i : Fin m) : pseudoInner ℝ (radialCutField J v i x) n = 0 := by
    rw [hn, radialCutField, liftF_apply, liftB_apply, pseudoInner_smul_right,
      hW.inner_inrT_inlT, mul_zero]
  have hG := gram_radialCutField hW hv hx
  have hdim : Module.finrank ℝ (TangentSpace Iₘ x) = Fintype.card (Fin m) + 2 := by
    change Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (m + 1))) = _
    simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      Fintype.card_fin]
    omega
  obtain ⟨c, hc0, hc1, hc2⟩ := PseudoInnerProductSpace.exists_basis_of_null_cut hkk
    (by rw [hkn]; norm_num) hkw
    (by
      rw [hG, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (pow_ne_zero 2 hr)) hdim
  have hkw' (i : Fin m) : pseudoInner ℝ k ((a x.1 * sin θ)⁻¹ • radialCutField J v i x) = 0 := by
    rw [pseudoInner_smul_right, hkw, mul_zero]
  have hww (i j : Fin m) : pseudoInner ℝ ((a x.1 * sin θ)⁻¹ • radialCutField J v i x)
      ((a x.1 * sin θ)⁻¹ • radialCutField J v j x) = if i = j then 1 else 0 := by
    have h := congrFun (congrFun hG i) j
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
    rw [real_pseudoInner_smul_left, pseudoInner_smul_right, h]
    split_ifs <;> field_simp
  obtain ⟨o, ho0, ho1, ho2⟩ := PseudoInnerProductSpace.exists_basis_of_null_cut hkk
    (by rw [hkn]; norm_num) hkw'
    (by
      have : (Matrix.of fun i j : Fin m ↦ pseudoInner ℝ ((a x.1 * sin θ)⁻¹ • radialCutField J v i x)
          ((a x.1 * sin θ)⁻¹ • radialCutField J v j x)) = 1 := by
        ext i j
        rw [Matrix.of_apply, hww, Matrix.one_apply]
      rw [this, Matrix.det_one]
      exact one_ne_zero) hdim
  refine ⟨c, o, ⟨hc0, fun u ↦ ?_, hc2⟩, ho0, fun u ↦ ?_, fun i u ↦ ?_, ho2⟩
  · rw [← hc0]
    exact PseudoInnerProductSpace.repr_some_none_eq_neg_inner c (by rw [hc0]; exact hkk)
      (by rw [hc0, hc1]; exact hkn) (fun i ↦ by rw [hc0, hc2]; exact hkw i) u
  · rw [← ho0]
    exact PseudoInnerProductSpace.repr_some_none_eq_neg_inner o (by rw [ho0]; exact hkk)
      (by rw [ho0, ho1]; exact hkn) (fun i ↦ by rw [ho0, ho2]; exact hkw' i) u
  · refine PseudoInnerProductSpace.repr_some_some_eq_inner o (fun i ↦ ?_) (fun i ↦ ?_)
      (fun i j ↦ ?_) u i
    · rw [ho0, ho2, real_pseudoInner_comm]
      exact hkw' i
    · rw [ho1, ho2, real_pseudoInner_smul_left, hnw, mul_zero]
    · rw [ho2, ho2]
      exact hww i j

omit hg in
/-- The optical deformation on the screen of the light cone is the scalar
`a⁻² (cot χ + ȧ)`: on every multiple of a connecting field at the point
`cos χ • v 0 + sin χ • v 1` of the generator, `sin χ > 0`. So the cone is shear- and
twist-free. -/
lemma cov_radialNull_smul_radialCutField
    [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _)]
    [IsContMDiffPseudoRiemannianBundle Iₘ 1 (ℝ × EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace Iₘ : ↥J × Metric.sphere (0 : V) 1 → Type _)]
    {cov : CovariantDerivative Iₘ (ℝ × EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace Iₘ : ↥J × Metric.sphere (0 : V) 1 → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) (hx : (x.2 : V) = cos θ • v 0 + sin θ • v 1)
    (hθ : 0 < sin θ) (ha : DifferentiableAt ℝ a x.1) (i : Fin m) (r : ℝ) :
    cov (radialNull J (m + 1) a (v 0)) x (r • radialCutField J v i x) =
      ((a x.1 ^ 2)⁻¹ * (cos θ / sin θ + deriv a x.1)) • (r • radialCutField J v i x) := by
  have hvv := orthonormal_iff_ite.mp hv
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have hx' : inner ℝ (v 0) (x.2 : V) ^ 2 < 1 := by
    rw [hx]
    exact InnerProductGeometry.inner_cos_smul_add_sin_smul_sq_lt_one (hv.1 0) (hv.2 h01) hθ.ne'
  have h0 : inner ℝ (v 0) (x.2 : V) = cos θ := by
    rw [hx, InnerProductGeometry.inner_cos_smul_add_sin_smul_of_orthonormal hv h01 θ 0]
    simp
  have hsq : √(1 - cos θ ^ 2) = sin θ := by
    rw [show 1 - cos θ ^ 2 = sin θ ^ 2 by linarith [sin_sq_add_cos_sq θ], Real.sqrt_sq hθ.le]
  rw [map_smul, radialCutField, cov_radialNull_liftF_rotationField hW hcov (by simp [hvv])
    (by simp [hvv, (Fin.succ_ne_zero i.succ).symm]) ha hx', h0, hsq, smul_comm]

/-- The light cone as a regular null geodesic congruence along a generator. Let `γ` be a
curve of `J × S^{m+1}` which on `(l₀, l₁)` has time component `τ` and sphere component
`cos χ • v 0 + sin χ • v 1`, with `dτ/dλ = 1 / a`, `dχ/dλ = 1 / a²` and `sin χ > 0` inside. At
every interior parameter: the radial null field `k` is a `C²` null geodesic field near `γ s`
with `γ` as integral curve; the frame `c s` is adapted to `k` and to the Lie-transported
connecting fields `radialCutField J v`; the frame `o s` is adapted with an orthonormal screen;
on that screen the optical deformation is symmetric (no twist) and pure trace (no shear). These
are the hypotheses of `CovariantDerivative.hasDerivAt_arealRadius`,
`hasDerivAt_arealRadius_velocity` and `clock_comparison_arealRadius`. -/
lemma exists_frames_radialNull
    [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _)]
    [IsContMDiffPseudoRiemannianBundle Iₘ 1 (ℝ × EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace Iₘ : ↥J × Metric.sphere (0 : V) 1 → Type _)]
    {cov : CovariantDerivative Iₘ (ℝ × EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace Iₘ : ↥J × Metric.sphere (0 : V) 1 → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {γ : ℝ → ↥J × Metric.sphere (0 : V) 1} {τ χ : ℝ → ℝ} {l₀ l₁ : ℝ}
    (hγ : ∀ s ∈ Ioo l₀ l₁, ((γ s).1 : ℝ) = τ s ∧
      ((γ s).2 : V) = cos (χ s) • v 0 + sin (χ s) • v 1)
    (ha : ∀ s ∈ Ioo l₀ l₁, ContDiffAt ℝ 2 a (τ s))
    (hτ : ∀ s ∈ Ioo l₀ l₁, HasDerivAt τ (a (τ s))⁻¹ s)
    (hχ : ∀ s ∈ Ioo l₀ l₁, HasDerivAt χ (a (τ s) ^ 2)⁻¹ s)
    (hsin : ∀ s ∈ Ioo l₀ l₁, 0 < sin (χ s)) :
    ∃ c o : ∀ s : ℝ, Module.Basis (Option (Option (Fin m))) ℝ (TangentSpace Iₘ (γ s)),
      ∀ s ∈ Ioo l₀ l₁,
        (CMDiffAt 2 (T% (radialNull J (m + 1) a (v 0))) (γ s) ∧ MDifferentiableAt 𝓘(ℝ) Iₘ γ s ∧
          (velocity Iₘ γ s).2 = radialNull J (m + 1) a (v 0) (γ s) ∧ cov.torsion (γ s) = 0 ∧
          (∀ᶠ y in 𝓝 (γ s),
            cov (radialNull J (m + 1) a (v 0)) y (radialNull J (m + 1) a (v 0) y) = 0) ∧
          (∀ᶠ y in 𝓝 (γ s),
            pseudoInner ℝ (radialNull J (m + 1) a (v 0) y) (radialNull J (m + 1) a (v 0) y) = 0)) ∧
        ((c s) none = radialNull J (m + 1) a (v 0) (γ s) ∧
          (∀ u, (c s).repr u (some none) = -pseudoInner ℝ (radialNull J (m + 1) a (v 0) (γ s)) u) ∧
          ∀ i, (c s) (some (some i)) = radialCutField J v i (γ s) ∧
            MDiffAt (T% (radialCutField J v i)) (γ s) ∧
            mlieBracket Iₘ (radialNull J (m + 1) a (v 0)) (radialCutField J v i) (γ s) = 0) ∧
        ((o s) none = radialNull J (m + 1) a (v 0) (γ s) ∧
          (∀ u, (o s).repr u (some none) = -pseudoInner ℝ (radialNull J (m + 1) a (v 0) (γ s)) u) ∧
          ∀ i u, (o s).repr u (some (some i)) = pseudoInner ℝ ((o s) (some (some i))) u) ∧
        (∀ i j : Fin m, pseudoInner ℝ (o s (some (some i)))
            (cov (radialNull J (m + 1) a (v 0)) (γ s) (o s (some (some j)))) =
          pseudoInner ℝ (o s (some (some j)))
            (cov (radialNull J (m + 1) a (v 0)) (γ s) (o s (some (some i))))) ∧
        Matrix.traceFreePart (Matrix.screenBlock (LinearMap.toMatrix (o s) (o s)
          (cov (radialNull J (m + 1) a (v 0)) (γ s)).toLinearMap)) = 0 := by
  have hvv := orthonormal_iff_ite.mp hv
  have he : ‖v 0‖ = 1 := hv.1 0
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  -- pointwise data on the open segment
  have hx (s : ℝ) (hs : s ∈ Ioo l₀ l₁) := (hγ s hs).2
  have hx' (s : ℝ) (hs : s ∈ Ioo l₀ l₁) : inner ℝ (v 0) ((γ s).2 : V) ^ 2 < 1 := by
    rw [hx s hs]
    exact InnerProductGeometry.inner_cos_smul_add_sin_smul_sq_lt_one he (hv.2 h01) (hsin s hs).ne'
  have ha' (s : ℝ) (hs : s ∈ Ioo l₀ l₁) : ContDiffAt ℝ 2 a (γ s).1 := by
    rw [(hγ s hs).1]
    exact ha s hs
  have ha0 (y : ↥J × Metric.sphere (0 : V) 1) : a y.1 ≠ 0 := (hW.pos y.1).ne'
  -- frames
  have hfr : ∀ s, ∃ c o : Module.Basis (Option (Option (Fin m))) ℝ (TangentSpace Iₘ (γ s)),
      s ∈ Ioo l₀ l₁ →
      (c none = radialNull J (m + 1) a (v 0) (γ s) ∧
        (∀ u, c.repr u (some none) = -pseudoInner ℝ (radialNull J (m + 1) a (v 0) (γ s)) u) ∧
        ∀ i, c (some (some i)) = radialCutField J v i (γ s)) ∧
      (o none = radialNull J (m + 1) a (v 0) (γ s) ∧
        (∀ u, o.repr u (some none) = -pseudoInner ℝ (radialNull J (m + 1) a (v 0) (γ s)) u) ∧
        (∀ i u, o.repr u (some (some i)) = pseudoInner ℝ (o (some (some i))) u) ∧
        ∀ i, o (some (some i)) = (a (γ s).1 * sin (χ s))⁻¹ • radialCutField J v i (γ s)) :=
    fun s ↦ by
      by_cases hs : s ∈ Ioo l₀ l₁
      · obtain ⟨c, o, h⟩ := exists_basis_radialNull hg hW hv (hx s hs) (hsin s hs)
        exact ⟨c, o, fun _ ↦ h⟩
      · have hdim : Module.finrank ℝ (TangentSpace Iₘ (γ s)) = m + 2 := by
          change Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (m + 1))) = _
          simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
          omega
        have : FiniteDimensional ℝ (TangentSpace Iₘ (γ s)) :=
          Module.finite_of_finrank_pos (by omega)
        let b := (Module.finBasisOfFinrankEq ℝ (TangentSpace Iₘ (γ s)) hdim).reindex
          (Fintype.equivFinOfCardEq (α := Option (Option (Fin m))) (by simp)).symm
        exact ⟨b, b, fun h ↦ absurd h hs⟩
  choose c o hco using hfr
  -- the optical deformation on the orthonormal screen frame
  have hκ (s : ℝ) (hs : s ∈ Ioo l₀ l₁) (j : Fin m) :
      cov (radialNull J (m + 1) a (v 0)) (γ s) (o s (some (some j))) =
        ((a (γ s).1 ^ 2)⁻¹ * (cos (χ s) / sin (χ s) + deriv a (γ s).1)) • o s (some (some j)) := by
    rw [(hco s hs).2.2.2.2 j]
    exact cov_radialNull_smul_radialCutField hW hv hcov (hx s hs) (hsin s hs)
      ((ha' s hs).differentiableAt two_ne_zero) j _
  have hoo (s : ℝ) (hs : s ∈ Ioo l₀ l₁) (i j : Fin m) :
      pseudoInner ℝ (o s (some (some i))) (o s (some (some j))) = if i = j then 1 else 0 := by
    have h := (hco s hs).2.2.2.1 i (o s (some (some j)))
    rw [← h]
    simp [Finsupp.single_apply, eq_comm]
  refine ⟨c, o, fun s hs ↦ ⟨?_, ?_, ⟨(hco s hs).2.1, (hco s hs).2.2.1, (hco s hs).2.2.2.1⟩,
    fun i j ↦ ?_, ?_⟩⟩
  · have hev : ∀ᶠ u in 𝓝 s, u ∈ Ioo l₀ l₁ := Ioo_mem_nhds hs.1 hs.2
    have hγ₂ : ∀ᶠ u in 𝓝 s, ((γ u).2 : V) = cos (χ u) • v 0 + sin (χ u) • v 1 := by
      filter_upwards [hev] with u hu using hx u hu
    have hτ' : HasDerivAt (fun u ↦ ((γ u).1 : ℝ)) (a (γ s).1)⁻¹ s := by
      rw [(hγ s hs).1]
      refine (hτ s hs).congr_of_eventuallyEq ?_
      filter_upwards [hev] with u hu using (hγ u hu).1
    have hχ' : HasDerivAt χ (a (γ s).1 ^ 2)⁻¹ s := by
      rw [(hγ s hs).1]
      exact hχ s hs
    obtain ⟨hmd, hvel⟩ := velocity_eq_radialNull (m := m + 1) (a := a) he (hv.1 1)
      (by simp [hvv]) hγ₂ hτ' hχ' (hsin s hs)
    have hopen : ∀ᶠ y in 𝓝 (γ s),
        inner ℝ (v 0) ((y.2 : Metric.sphere (0 : V) 1) : V) ^ 2 < 1 := by
      have hc : Continuous fun y : ↥J × Metric.sphere (0 : V) 1 ↦
          inner ℝ (v 0) ((y.2 : Metric.sphere (0 : V) 1) : V) ^ 2 :=
        ((continuous_const.inner (continuous_subtype_val.comp continuous_snd))).pow 2
      exact hc.continuousAt.eventually (gt_mem_nhds (hx' s hs))
    have hopen' : ∀ᶠ y in 𝓝 (γ s), DifferentiableAt ℝ a (y.1 : ℝ) := by
      have hc : Continuous fun y : ↥J × Metric.sphere (0 : V) 1 ↦ ((y.1 : J) : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      filter_upwards [hc.continuousAt.eventually ((ha' s hs).eventually (by simp))] with y hy
        using hy.differentiableAt two_ne_zero
    refine ⟨contMDiffAt_radialNull (by simp) (ha' s hs) (ha0 _) (hx' s hs), hmd, hvel,
      by rw [hcov.torsion]; rfl, ?_, ?_⟩
    · filter_upwards [hopen, hopen'] with y h1 h2 using cov_radialNull_self hg hW hcov he h2 h1
    · filter_upwards [hopen] with y h1 using inner_radialNull hg hW he h1
  · exact ⟨(hco s hs).1.1, (hco s hs).1.2.1, fun i ↦ ⟨(hco s hs).1.2.2 i,
      mdifferentiableAt_liftF
        (((contMDiff_rotationField_sphere (m := m + 1) (v 1) (v i.succ.succ))
          (γ s).2).mdifferentiableAt
          (by simp)),
      mlieBracket_radialNull_liftF_rotationField (by simp [hvv])
        (by simp [hvv, (Fin.succ_ne_zero i.succ).symm])
        ((ha' s hs).differentiableAt two_ne_zero) (ha0 _) (hx' s hs)⟩⟩
  · rw [hκ s hs j, hκ s hs i, pseudoInner_smul_right,
      pseudoInner_smul_right, real_pseudoInner_comm]
  · have : Matrix.screenBlock (LinearMap.toMatrix (o s) (o s)
        (cov (radialNull J (m + 1) a (v 0)) (γ s)).toLinearMap) =
        ((a (γ s).1 ^ 2)⁻¹ * (cos (χ s) / sin (χ s) + deriv a (γ s).1)) •
          (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j
      simp only [Matrix.screenBlock, Matrix.submatrix_apply, LinearMap.toMatrix_apply,
        ContinuousLinearMap.coe_coe, (hco s hs).2.2.2.1, hκ s hs j,
        pseudoInner_smul_right, hoo s hs, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
    rw [this, Matrix.traceFreePart_smul_one]

omit hv in
/-- The **per-ray Jacobi equation** on the light cone of `J ×_a S^{m+1}`, `m ≠ 0`: along a
generator `cos χ • e + sin χ • n` the affine slope `p = dr/dλ` of the areal radius `r = a sin χ`
has `dp/dλ = -r Ric(k, k) / m`. This is `CovariantDerivative.hasDerivAt_arealRadius_velocity` on
the shear-free cone, with `CovariantDerivative.hasDerivAt_arealRadius` identifying `p` with
`r θ / m`. There is no curvature hypothesis, and none on `e`, `n`: they are orthonormal by
`exists_orthonormal_of_generator`. -/
lemma hasDerivAt_deriv_mul_sin_radialNull_sphere (hm : m ≠ 0)
    [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _)]
    [IsContMDiffPseudoRiemannianBundle Iₘ 1 (ℝ × EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace Iₘ : ↥J × Metric.sphere (0 : V) 1 → Type _)]
    {cov : CovariantDerivative Iₘ (ℝ × EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace Iₘ : ↥J × Metric.sphere (0 : V) 1 → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection) {e n : V}
    {γ : ℝ → ↥J × Metric.sphere (0 : V) 1} {τ χ : ℝ → ℝ} {l₀ l₁ : ℝ}
    (hγ : ∀ s ∈ Ioo l₀ l₁, ((γ s).1 : ℝ) = τ s ∧
      ((γ s).2 : V) = cos (χ s) • e + sin (χ s) • n)
    (hτ : ∀ s ∈ Ioo l₀ l₁, HasDerivAt τ (a (τ s))⁻¹ s)
    (hχ : ∀ s ∈ Ioo l₀ l₁, HasDerivAt χ (a (τ s) ^ 2)⁻¹ s)
    (hsin : ∀ s ∈ Ioo l₀ l₁, 0 < sin (χ s)) {t : ℝ} (ht : t ∈ Ioo l₀ l₁) :
    HasDerivAt (deriv fun s ↦ a (τ s) * sin (χ s))
      (-(a (τ t) * sin (χ t)) * cov.ricci (γ t) (radialNull J (m + 1) a e (γ t))
        (radialNull J (m + 1) a e (γ t)) / m) t := by
  have ha (s : ℝ) (hs : s ∈ Ioo l₀ l₁) : ContDiffAt ℝ 2 a (τ s) := by
    rw [← (hγ s hs).1]
    exact (contDiffOn_two_of_contMDiffCovariantDerivative_sphere hW hcov).contDiffAt
      (J.isOpen.mem_nhds (γ s).1.2)
  obtain ⟨v, hv, rfl, rfl⟩ := exists_orthonormal_of_generator hW hγ hχ ht
  obtain ⟨c, o, H⟩ := exists_frames_radialNull hg hW hv hcov hγ ha hτ hχ hsin
  have hρ : ∀ s ∈ Ioo l₀ l₁,
      arealRadius (radialCutField J v) (γ s) = a (τ s) * sin (χ s) := fun s hs ↦ by
    rw [arealRadius_radialCutField hW hv hm (hγ s hs).2 (hsin s hs).le, (hγ s hs).1]
  have hm' := hcov.isPseudoMetricCompatible
  have h1 := hasDerivAt_arealRadius_velocity hm' (radialCutField J v) (c t) (o t) (H t ht).1
    (H t ht).2.1 ⟨(H t ht).2.2.1.1, (H t ht).2.2.1.2.1⟩
  simp only [(H t ht).2.2.2.2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Matrix.trace_zero, zero_add, hρ t ht, Fintype.card_fin] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  have h2 := hasDerivAt_arealRadius hm' (radialCutField J v) (c s) (H s hs).1 (H s hs).2.1
  have h3 : (fun s ↦ a (τ s) * sin (χ s)) =ᶠ[𝓝 s]
      fun s ↦ arealRadius (radialCutField J v) (γ s) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu using (hρ u hu).symm
  rw [h3.deriv_eq, h2.deriv, Fintype.card_fin]

omit hv in
/-- The clock inequality on the light cone of `J ×_a S^{m+1}`, `m ≠ 0`. Let `γ` be a curve
which on `(l₀, l₁)` has time component `τ` and sphere component `cos χ • e + sin χ • n`, with
`dτ/dλ = 1 / a`, `dχ/dλ = 1 / a²` and `sin χ > 0`. Then `e`, `n` are orthonormal
(`exists_orthonormal_of_generator`), `γ` is a generator of the radial null geodesic congruence
`radialNull J (m + 1) a e`, the lifted rotations `radialCutField J v` of an orthonormal frame
`v` with `v 0 = e`, `v 1 = n` are Lie-transported connecting fields with areal radius
`r = a sin χ` (`arealRadius_radialCutField`), the congruence is shear- and twist-free
(`exists_frames_radialNull`), and `CovariantDerivative.clock_comparison_arealRadius` gives, under
null convergence along `γ`: `r(l₁) - r(l₀) ≤ p(l₀) (l₁ - l₀)` for any continuous slope
`p = dr/dλ`, with equality iff the null Ricci curvature vanishes on the segment. The values at the
endpoints are those of `τ` and `χ`, which only enter through continuity of `r`. -/
lemma clock_comparison_radialNull_sphere (hm : m ≠ 0)
    [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _)]
    [IsContMDiffPseudoRiemannianBundle Iₘ 1 (ℝ × EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace Iₘ : ↥J × Metric.sphere (0 : V) 1 → Type _)]
    {cov : CovariantDerivative Iₘ (ℝ × EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace Iₘ : ↥J × Metric.sphere (0 : V) 1 → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection) {e n : V}
    {γ : ℝ → ↥J × Metric.sphere (0 : V) 1} {τ χ : ℝ → ℝ} {l₀ l₁ : ℝ} (hl : l₀ ≤ l₁)
    (hγ : ∀ s ∈ Ioo l₀ l₁, ((γ s).1 : ℝ) = τ s ∧
      ((γ s).2 : V) = cos (χ s) • e + sin (χ s) • n)
    (hτ : ∀ s ∈ Ioo l₀ l₁, HasDerivAt τ (a (τ s))⁻¹ s)
    (hχ : ∀ s ∈ Ioo l₀ l₁, HasDerivAt χ (a (τ s) ^ 2)⁻¹ s)
    (hsin : ∀ s ∈ Ioo l₀ l₁, 0 < sin (χ s))
    (hRic : ∀ s ∈ Ioo l₀ l₁, 0 ≤ cov.ricci (γ s) (radialNull J (m + 1) a e (γ s))
      (radialNull J (m + 1) a e (γ s)))
    (p : ℝ → ℝ) (hrc : ContinuousOn (fun s ↦ a (τ s) * sin (χ s)) (Icc l₀ l₁))
    (hpc : ContinuousOn p (Icc l₀ l₁))
    (hp : ∀ s ∈ Ioo l₀ l₁, p s = deriv (fun s ↦ a (τ s) * sin (χ s)) s) :
    a (τ l₁) * sin (χ l₁) - a (τ l₀) * sin (χ l₀) ≤ p l₀ * (l₁ - l₀) ∧
      (a (τ l₁) * sin (χ l₁) - a (τ l₀) * sin (χ l₀) = p l₀ * (l₁ - l₀) ↔
        ∀ s ∈ Ioo l₀ l₁, cov.ricci (γ s) (radialNull J (m + 1) a e (γ s))
          (radialNull J (m + 1) a e (γ s)) = 0) := by
  rcases hl.eq_or_lt with rfl | hlt
  · simp
  have ha (s : ℝ) (hs : s ∈ Ioo l₀ l₁) : ContDiffAt ℝ 2 a (τ s) := by
    rw [← (hγ s hs).1]
    exact (contDiffOn_two_of_contMDiffCovariantDerivative_sphere hW hcov).contDiffAt
      (J.isOpen.mem_nhds (γ s).1.2)
  obtain ⟨v, hv, rfl, rfl⟩ := exists_orthonormal_of_generator hW hγ hχ
    (t := (l₀ + l₁) / 2) ⟨by linarith, by linarith⟩
  obtain ⟨c, o, H⟩ := exists_frames_radialNull hg hW hv hcov hγ ha hτ hχ hsin
  have hρ : ∀ s ∈ Ioo l₀ l₁,
      a (τ s) * sin (χ s) = arealRadius (radialCutField J v) (γ s) := fun s hs ↦ by
    rw [arealRadius_radialCutField hW hv hm (hγ s hs).2 (hsin s hs).le, (hγ s hs).1]
  have h := clock_comparison_arealRadius (cov := cov) (X := radialNull J (m + 1) a (v 0))
    (γ := γ) hl hcov.isPseudoMetricCompatible (radialCutField J v) c o (fun s hs ↦ (H s hs).1)
    (fun s hs ↦ (H s hs).2.1) (fun s hs ↦ (H s hs).2.2.1) (fun s hs ↦ (H s hs).2.2.2.1) hRic
    (fun s ↦ a (τ s) * sin (χ s)) p hρ hrc hpc hp
  exact ⟨h.1, h.2.trans ⟨fun H' s hs ↦ (H' s hs).2, fun H' s hs ↦ ⟨(H s hs).2.2.2.2, H' s hs⟩⟩⟩

omit hv in
/-- The clock inequality on the light cone of an event of `J ×_a S^{m+1}`, `m ≠ 0`, `J`
convex (the scale is then `C²`, `contDiffOn_two_of_contMDiffCovariantDerivative_sphere`): for the
future light cone of `x₀ = (u, e)` and its generator in a unit direction `n ⊥ e`, at a time
`T ≥ u` with `χ(T) ≤ 2π`, null convergence along the generator before the first antipode
(where `χ < π` and the generator is off the poles) gives `a(T) sin χ(T) ≤ L / a(u)`,
`L = ∫_u^T a` the affine length, with equality iff the null Ricci curvature vanishes there. Up to
the first antipode (`χ(T) ≤ π`) it is `clock_comparison_radialNull_sphere` on `coneGenerator`,
where the areal radius vanishes at the vertex and its affine slope there is `1 / a(u)`. For
`π < χ(T) ≤ 2π` the left side is `≤ 0 < L / a(u)`, and the null Ricci curvature cannot vanish
before the antipode: on the segment up to the first antipode, where `χ = π`, equality would give
`a sin π = L_π / a(u) > 0`, with `L_π` the affine length up to the antipode. Nothing is asked at
the poles `-e` (`χ = π`) and `e` (`χ = 2π`), where `radialNull` is the junk value `a⁻¹ ∂̃_t`. -/
lemma clock_comparison_coneGenerator (hm : m ≠ 0)
    [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _)]
    [IsContMDiffPseudoRiemannianBundle Iₘ 1 (ℝ × EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace Iₘ : ↥J × Metric.sphere (0 : V) 1 → Type _)]
    {cov : CovariantDerivative Iₘ (ℝ × EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace Iₘ : ↥J × Metric.sphere (0 : V) 1 → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection)
    (hJ : Convex ℝ (J : Set ℝ))
    {x₀ : ↥J × Metric.sphere (0 : V) 1} {n : V} (hn : ‖n‖ = 1) (hen : inner ℝ (x₀.2 : V) n = 0)
    {T : ℝ} (hT : T ∈ J) (huT : (x₀.1 : ℝ) ≤ T) (hπ : ∫ z in (x₀.1 : ℝ)..T, (a z)⁻¹ ≤ 2 * π)
    (hRic : ∀ l ∈ Ioo 0 (∫ z in (x₀.1 : ℝ)..T, a z),
      ∫ z in (x₀.1 : ℝ)..coneTime J a x₀.1 l, (a z)⁻¹ < π →
      0 ≤ cov.ricci (coneGenerator J a x₀ n l)
        (radialNull J (m + 1) a (x₀.2 : V) (coneGenerator J a x₀ n l))
        (radialNull J (m + 1) a (x₀.2 : V) (coneGenerator J a x₀ n l))) :
    a T * sin (∫ z in (x₀.1 : ℝ)..T, (a z)⁻¹) ≤ (∫ z in (x₀.1 : ℝ)..T, a z) / a x₀.1 ∧
      (a T * sin (∫ z in (x₀.1 : ℝ)..T, (a z)⁻¹) = (∫ z in (x₀.1 : ℝ)..T, a z) / a x₀.1 ↔
        ∀ l ∈ Ioo 0 (∫ z in (x₀.1 : ℝ)..T, a z),
          ∫ z in (x₀.1 : ℝ)..coneTime J a x₀.1 l, (a z)⁻¹ < π →
          cov.ricci (coneGenerator J a x₀ n l)
            (radialNull J (m + 1) a (x₀.2 : V) (coneGenerator J a x₀ n l))
            (radialNull J (m + 1) a (x₀.2 : V) (coneGenerator J a x₀ n l)) = 0) := by
  have ha : ContDiffOn ℝ 2 a J := contDiffOn_two_of_contMDiffCovariantDerivative_sphere hW hcov
  set u : ℝ := (x₀.1 : ℝ) with hu_def
  have hu : u ∈ J := x₀.1.2
  have hac : ContinuousOn a J := ha.continuousOn
  have ha0 (t : ℝ) (ht : t ∈ J) : 0 < a t := hW.pos ⟨t, ht⟩
  have hdiff (t : ℝ) (ht : t ∈ J) : DifferentiableAt ℝ a t :=
    ((ha.contDiffAt (J.isOpen.mem_nhds ht)).differentiableAt (by norm_num))
  have hdc (t : ℝ) (ht : t ∈ J) : ContinuousAt (deriv a) t :=
    ((ha.deriv_of_isOpen J.isOpen (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).contDiffAt
      (J.isOpen.mem_nhds ht)).continuousAt
  have hint (T' : ℝ) (hT' : T' ∈ J) : IntervalIntegrable a MeasureTheory.volume u T' :=
    (hac.mono (hJ.ordConnected.uIcc_subset hu hT')).intervalIntegrable
  -- up to the first antipode: the clock inequality of the cone
  have key (T' : ℝ) (hT' : T' ∈ J) (huT' : u ≤ T') (hπ' : ∫ z in u..T', (a z)⁻¹ ≤ π)
      (hRic' : ∀ l ∈ Ioo 0 (∫ z in u..T', a z), 0 ≤ cov.ricci (coneGenerator J a x₀ n l)
        (radialNull J (m + 1) a (x₀.2 : V) (coneGenerator J a x₀ n l))
        (radialNull J (m + 1) a (x₀.2 : V) (coneGenerator J a x₀ n l))) :
      a T' * sin (∫ z in u..T', (a z)⁻¹) ≤ (∫ z in u..T', a z) / a u ∧
        (a T' * sin (∫ z in u..T', (a z)⁻¹) = (∫ z in u..T', a z) / a u ↔
          ∀ l ∈ Ioo 0 (∫ z in u..T', a z), cov.ricci (coneGenerator J a x₀ n l)
            (radialNull J (m + 1) a (x₀.2 : V) (coneGenerator J a x₀ n l))
            (radialNull J (m + 1) a (x₀.2 : V) (coneGenerator J a x₀ n l)) = 0) := by
    set χ : ℝ → ℝ := fun t ↦ ∫ z in u..t, (a z)⁻¹ with hχ_def
    set L := ∫ z in u..T', a z with hL
    have hLnn : 0 ≤ L := intervalIntegral.integral_nonneg huT' fun z hz ↦
      (ha0 z (hJ.ordConnected.out hu hT' hz)).le
    set τ := coneTime J a u with hτ_def
    have hτ (l : ℝ) (hl : l ∈ Icc 0 L) := coneTime_mem_Icc hJ hac ha0 hu hT' huT' hl
    have hτJ (l : ℝ) (hl : l ∈ Icc 0 L) : τ l ∈ J := hJ.ordConnected.out hu hT' (hτ l hl).1
    -- the radius and its slope in the affine parameter
    let p : ℝ → ℝ := fun l ↦ (deriv a (τ l) * sin (χ (τ l)) + cos (χ (τ l))) / a (τ l)
    have hr (l : ℝ) (hl : l ∈ Icc 0 L) :
        HasDerivAt (fun l ↦ a (τ l) * sin (χ (τ l))) (p l) l := by
      have h := (hasDerivAt_mul_sin_conformalAngle hJ hac ha0 hu (hτJ l hl)
        (hdiff _ (hτJ l hl))).comp l (hτ l hl).2.2
      have h0 := (ha0 _ (hτJ l hl)).ne'
      refine h.congr_deriv ?_
      simp only [p, hχ_def, hτ_def] at h0 ⊢
      rw [div_eq_mul_inv]
    have hpc : ContinuousOn p (Icc 0 L) := fun l hl ↦ by
      have hτc := (hτ l hl).2.2.continuousAt
      have hχ := (hasDerivAt_conformalAngle hJ hac ha0 hu (hτJ l hl)).continuousAt
      exact ((((hdc _ (hτJ l hl)).comp hτc).mul
        ((continuous_sin.continuousAt.comp hχ).comp hτc)).add
        ((continuous_cos.continuousAt.comp hχ).comp hτc)).div
        ((hac.continuousAt (J.isOpen.mem_nhds (hτJ l hl))).comp hτc)
        (ha0 _ (hτJ l hl)).ne' |>.continuousWithinAt
    have key := clock_comparison_radialNull_sphere hg hW hm hcov (e := (x₀.2 : V)) (n := n)
      (γ := coneGenerator J a x₀ n) (τ := τ) (χ := fun l ↦ χ (τ l)) hLnn
      (fun l hl ↦ coneGenerator_apply hJ hac ha0 hn hen hT' huT' (Ioo_subset_Icc_self hl))
      (fun l hl ↦ (hτ l (Ioo_subset_Icc_self hl)).2.2)
      (fun l hl ↦ hasDerivAt_conformalAngle_coneTime hJ hac ha0 hu hT' huT'
        (Ioo_subset_Icc_self hl))
      (fun l hl ↦ sin_conformalAngle_pos hJ hac ha0 hu hT' hπ'
        (coneTime_mem_Ioo hJ hac ha0 hu hT' huT' hl))
      hRic' p (fun l hl ↦ (hr l hl).continuousAt.continuousWithinAt) hpc
      (fun l hl ↦ ((hr l (Ioo_subset_Icc_self hl)).deriv).symm)
    have h0 : τ 0 = u := by simpa using coneTime_integral hJ hac ha0 hu hu
    have h1 : τ L = T' := coneTime_integral hJ hac ha0 hu hT'
    simp only [h0, h1, χ, intervalIntegral.integral_same, sin_zero, mul_zero, sub_zero, p,
      cos_zero, zero_add, sub_zero] at key
    rwa [show (1 : ℝ) / a u * L = L / a u by ring] at key
  -- inside the segment the angle is below its value at the end
  have hχlt (T' : ℝ) (hT' : T' ∈ J) (huT' : u ≤ T') (l : ℝ) (hl : l ∈ Ioo 0 (∫ z in u..T', a z)) :
      ∫ z in u..coneTime J a u l, (a z)⁻¹ < ∫ z in u..T', (a z)⁻¹ := by
    have h := coneTime_mem_Ioo hJ hac ha0 hu hT' huT' hl
    exact strictMonoOn_conformalAngle hJ hac ha0 hu
      (hJ.ordConnected.out hu hT' (Ioo_subset_Icc_self h)) hT' h.2
  rcases le_or_gt (∫ z in u..T, (a z)⁻¹) π with hle | hgt
  · have h := key T hT huT hle fun l hl ↦ hRic l hl ((hχlt T hT huT l hl).trans_le hle)
    exact ⟨h.1, h.2.trans ⟨fun H l hl _ ↦ H l hl,
      fun H l hl ↦ H l hl ((hχlt T hT huT l hl).trans_le hle)⟩⟩
  -- past the first antipode: `sin χ(T) ≤ 0 < L / a(u)`
  have hχu : ∫ z in u..u, (a z)⁻¹ = 0 := intervalIntegral.integral_same
  have huT' : u < T := lt_of_le_of_ne huT fun h ↦ by
    rw [← h, hχu] at hgt
    exact (lt_irrefl 0 (pi_pos.trans hgt))
  have hau := ha0 u hu
  have hLpos : 0 < ∫ z in u..T, a z := intervalIntegral.intervalIntegral_pos_of_pos_on (hint T hT)
    (fun z hz ↦ ha0 z (hJ.ordConnected.out hu hT (Ioo_subset_Icc_self hz))) huT'
  have hsin : sin (∫ z in u..T, (a z)⁻¹) ≤ 0 := by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  have hlt : a T * sin (∫ z in u..T, (a z)⁻¹) < (∫ z in u..T, a z) / a u :=
    (mul_nonpos_of_nonneg_of_nonpos (ha0 T hT).le hsin).trans_lt (div_pos hLpos hau)
  refine ⟨hlt.le, iff_of_false hlt.ne fun H ↦ ?_⟩
  -- the first antipode `T_π`: `χ(T_π) = π`, `u < T_π ≤ T`
  have hcont : ContinuousOn (fun t ↦ ∫ z in u..t, (a z)⁻¹) (Icc u T) := fun t ht ↦
    (hasDerivAt_conformalAngle hJ hac ha0 hu (hJ.ordConnected.out hu hT ht)).continuousAt
      |>.continuousWithinAt
  obtain ⟨Tπ, hTπ, hχπ⟩ := intermediate_value_Icc huT hcont
    ⟨by rw [hχu]; exact pi_pos.le, hgt.le⟩
  beta_reduce at hχπ
  have hTπJ : Tπ ∈ J := hJ.ordConnected.out hu hT hTπ
  have huTπ : u < Tπ := lt_of_le_of_ne hTπ.1 fun h ↦ by
    rw [← h, hχu] at hχπ
    exact pi_ne_zero hχπ.symm
  have hLπ : 0 < ∫ z in u..Tπ, a z := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hint Tπ hTπJ) (fun z hz ↦ ha0 z (hJ.ordConnected.out hu hTπJ (Ioo_subset_Icc_self hz))) huTπ
  have hLle : ∫ z in u..Tπ, a z ≤ ∫ z in u..T, a z := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint Tπ hTπJ)
      ((hac.mono (hJ.ordConnected.uIcc_subset hTπJ hT)).intervalIntegrable)
    have hnn : 0 ≤ ∫ z in Tπ..T, a z := intervalIntegral.integral_nonneg hTπ.2 fun z hz ↦
      (ha0 z (hJ.ordConnected.out hTπJ hT hz)).le
    linarith
  have h := (key Tπ hTπJ hTπ.1 hχπ.le fun l hl ↦ hRic l ⟨hl.1, hl.2.trans_le hLle⟩
    ((hχlt Tπ hTπJ hTπ.1 l hl).trans_eq hχπ)).2.mpr
    fun l hl ↦ H l ⟨hl.1, hl.2.trans_le hLle⟩ ((hχlt Tπ hTπJ hTπ.1 l hl).trans_eq hχπ)
  rw [hχπ, sin_pi, mul_zero] at h
  exact (div_pos hLπ hau).ne' h.symm

end Cone

/-!
## E. Dimension four
-/

section DimensionFour

variable {J : Opens ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 3 + 1)]

local notation "I₄" => ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)

variable [∀ b : J, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ) b)]
  (hg : ∀ (b : J) (u v : TangentSpace 𝓘(ℝ, ℝ) b), pseudoInner ℝ u v =
    timeForm b (tangentSpaceCastModel 𝓘(ℝ, ℝ) b u) (tangentSpaceCastModel 𝓘(ℝ, ℝ) b v))
  [∀ x : ↥J × Metric.sphere (0 : V) 1, PseudoInnerProductSpace ℝ (TangentSpace I₄ x)]
  {a : ℝ → ℝ} (hW : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 3) (Metric.sphere (0 : V) 1)
    (a ∘ (Subtype.val : J → ℝ)))
  {v : Fin 4 → V} (hv : Orthonormal ℝ v) {x : ↥J × Metric.sphere (0 : V) 1} {θ : ℝ}

include hW hv

/-- The areal radius of the light cone in dimension four is `a sin χ`: the fourth root of the
Gram determinant of the two connecting fields at the point `cos χ • v 0 + sin χ • v 1` of the
generator, `0 ≤ sin χ`. It is `arealRadius_radialCutField` for `m = 2`. -/
lemma sqrt_sqrt_det_gram_radialCutField (hx : (x.2 : V) = cos θ • v 0 + sin θ • v 1)
    (hθ : 0 ≤ sin θ) :
    √(√((Matrix.of fun i j ↦ pseudoInner ℝ
        (radialCutField J v i x) (radialCutField J v j x)).det)) = a x.1 * sin θ := by
  have h := arealRadius_radialCutField (m := 2) hW hv two_ne_zero hx hθ
  rwa [arealRadius_eq_sqrt_sqrt (Fintype.card_fin 2) (by
    rw [gram_radialCutField (m := 2) hW hv hx, Matrix.det_smul, Matrix.det_one, mul_one]
    positivity)] at h

include hg

omit hv in
/-- The **per-ray Jacobi equation** on the light cone in dimension four: for `r = a sin χ`,
`dp/dλ = -r Ric(k, k) / 2`. It is `hasDerivAt_deriv_mul_sin_radialNull_sphere` for `m = 2`. -/
lemma hasDerivAt_deriv_mul_sin_radialNull
    [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _)]
    [IsContMDiffPseudoRiemannianBundle I₄ 1 (ℝ × EuclideanSpace ℝ (Fin 3))
      (TangentSpace I₄ : ↥J × Metric.sphere (0 : V) 1 → Type _)]
    {cov : CovariantDerivative I₄ (ℝ × EuclideanSpace ℝ (Fin 3))
      (TangentSpace I₄ : ↥J × Metric.sphere (0 : V) 1 → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection) {e n : V}
    {γ : ℝ → ↥J × Metric.sphere (0 : V) 1} {τ χ : ℝ → ℝ} {l₀ l₁ : ℝ}
    (hγ : ∀ s ∈ Ioo l₀ l₁, ((γ s).1 : ℝ) = τ s ∧
      ((γ s).2 : V) = cos (χ s) • e + sin (χ s) • n)
    (hτ : ∀ s ∈ Ioo l₀ l₁, HasDerivAt τ (a (τ s))⁻¹ s)
    (hχ : ∀ s ∈ Ioo l₀ l₁, HasDerivAt χ (a (τ s) ^ 2)⁻¹ s)
    (hsin : ∀ s ∈ Ioo l₀ l₁, 0 < sin (χ s)) {t : ℝ} (ht : t ∈ Ioo l₀ l₁) :
    HasDerivAt (deriv fun s ↦ a (τ s) * sin (χ s))
      (-(a (τ t) * sin (χ t)) * cov.ricci (γ t) (radialNull J 3 a e (γ t))
        (radialNull J 3 a e (γ t)) / 2) t := by
  have h := hasDerivAt_deriv_mul_sin_radialNull_sphere (m := 2) hg hW two_ne_zero hcov hγ hτ hχ
    hsin ht
  rwa [Nat.cast_ofNat] at h

omit hv in
/-- The clock inequality on the light cone in dimension four: `r(l₁) - r(l₀) ≤ p(l₀) (l₁ - l₀)`
for `r = a sin χ` under null convergence along the generator, with equality iff the null Ricci
curvature vanishes on the segment. It is `clock_comparison_radialNull_sphere` for `m = 2`. -/
lemma clock_comparison_radialNull
    [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _)]
    [IsContMDiffPseudoRiemannianBundle I₄ 1 (ℝ × EuclideanSpace ℝ (Fin 3))
      (TangentSpace I₄ : ↥J × Metric.sphere (0 : V) 1 → Type _)]
    {cov : CovariantDerivative I₄ (ℝ × EuclideanSpace ℝ (Fin 3))
      (TangentSpace I₄ : ↥J × Metric.sphere (0 : V) 1 → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection) {e n : V}
    {γ : ℝ → ↥J × Metric.sphere (0 : V) 1} {τ χ : ℝ → ℝ} {l₀ l₁ : ℝ} (hl : l₀ ≤ l₁)
    (hγ : ∀ s ∈ Ioo l₀ l₁, ((γ s).1 : ℝ) = τ s ∧
      ((γ s).2 : V) = cos (χ s) • e + sin (χ s) • n)
    (hτ : ∀ s ∈ Ioo l₀ l₁, HasDerivAt τ (a (τ s))⁻¹ s)
    (hχ : ∀ s ∈ Ioo l₀ l₁, HasDerivAt χ (a (τ s) ^ 2)⁻¹ s)
    (hsin : ∀ s ∈ Ioo l₀ l₁, 0 < sin (χ s))
    (hRic : ∀ s ∈ Ioo l₀ l₁, 0 ≤ cov.ricci (γ s) (radialNull J 3 a e (γ s))
      (radialNull J 3 a e (γ s)))
    (p : ℝ → ℝ) (hrc : ContinuousOn (fun s ↦ a (τ s) * sin (χ s)) (Icc l₀ l₁))
    (hpc : ContinuousOn p (Icc l₀ l₁))
    (hp : ∀ s ∈ Ioo l₀ l₁, p s = deriv (fun s ↦ a (τ s) * sin (χ s)) s) :
    a (τ l₁) * sin (χ l₁) - a (τ l₀) * sin (χ l₀) ≤ p l₀ * (l₁ - l₀) ∧
      (a (τ l₁) * sin (χ l₁) - a (τ l₀) * sin (χ l₀) = p l₀ * (l₁ - l₀) ↔
        ∀ s ∈ Ioo l₀ l₁, cov.ricci (γ s) (radialNull J 3 a e (γ s))
          (radialNull J 3 a e (γ s)) = 0) :=
  clock_comparison_radialNull_sphere (m := 2) hg hW two_ne_zero hcov hl hγ hτ hχ hsin hRic p
    hrc hpc hp

end DimensionFour

end PseudoRiemannian.RobertsonWalker
