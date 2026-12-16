/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.ClassicalMechanics.Momentum.Noether

/-!
# The complete lift and Noether's theorem on `TQ`

A vector field `ξ` on `Q` lifts to a vector field `ξ^T = κ ∘ Tξ` on `TQ`, its complete lift: in
the chart at `π v` its base block is `ξ` and its fibre block is that of `Tξ`.

## i. Overview

It is smooth, over
any nontrivially normed field and with corners, because the fibre block of the chart transition
of `TQ` is symmetric in its two fibre arguments. The tangent-lifted curves `t ↦ T φ_t v` of a
flow of `ξ` have velocity `ξ^T`; over `ℝ` they are integral curves of `ξ^T`.

A vector field `ξ` is an infinitesimal symmetry of a Lagrangian `L : TQ → 𝕜` up to the
divergence of `f` if `ξ^T L = (f ∘ π)˙`, chart-free `T L (ξ^T v) = d f (v)`; strict symmetry is
`f = 0`. Under such a symmetry the complete lift preserves the energy and solves Hamilton's
equation `i(ξ^T) Ω_L = d (J_ξ - f ∘ π)` for the Lagrangian two-form and the Noether current
`J_ξ = ⟨𝔽L, ξ ∘ π⟩ = i(ξ^T) θ_L`. Hence **Noether's theorem**: `J_ξ - f ∘ π` is a first integral
of every Lagrangian field and is constant along every Hamiltonian curve of `(Ω_L, E_L)`, with no
nondegeneracy of `Ω_L`; on the model `Q = F` it is constant along every solution of the
Euler–Lagrange equation. For the kinetic Lagrangian `|w|² / 2` on `T ℝ²`, the rotation is a strict
symmetry whose current is the angular momentum `q₁ w₂ - q₂ w₁`, and the dilation is a symmetry up
to no divergence.

* `tangentLiftFun ξ`, `tangentLift ξ`: the complete lift `ξ^T`, pointwise and as a smooth vector
  field on `TQ`.
* `IsInfinitesimalSymmetry L ξ f`: `ξ` is a symmetry of `L` up to the divergence of `f`.
* `ContMDiffSection.flatSpray`: the free-particle field `(q, w) ↦ (w, 0)` on the model.
* `planeKinetic`: the kinetic Lagrangian `|w|² / 2` on `T ℝ²`.

**Implementation notes**

The three statements about `θ_{ξ^T} θ_L` ask `hp : minSmoothness 𝕜 2 ≤ ∞`, that is
`IsRCLikeNormedField 𝕜`, through `dθ_L = -Ω_L`; every other statement holds over any nontrivially
normed field, and the law on the model asks no symmetry of second derivatives. The hypotheses are
necessary, with counterexamples in this file: the null Lagrangian `q w` on the line and the
dilation of the plane refute the statements without the symmetry or without the divergence
(`not_forall_hasDerivAt_momentum_sub_eulerLagrange`,
`not_isHamiltonian_tangentLift_momentum_planeKinetic_dilation`), and the Lagrangian
`q w + w |w| / 2` shows that `C¹` does not suffice
(`not_forall_snd_mfderiv_fiberDerivMap_tangentLiftFun_one`).

Arnold states Noether's theorem for a strict symmetry given by a one-parameter group of
diffeomorphisms of a real manifold; here the symmetry is infinitesimal and up to a divergence, the
field is any nontrivially normed field, and the flow relation assumes neither `φ₀ = id` nor the
group law.

## ii. Key results

* `contMDiff_tangentLiftFun`: the complete lift is `C^∞`.
* `hasMFDerivAt_tangentMap_flow`, `isMIntegralCurve_tangentMap_flow`: tangent-lifted flow curves
  are integral curves of `ξ^T`.
* `isInfinitesimalSymmetry_of_tangentMap_flow`: invariance of `L` under the lifted flow is a
  strict symmetry.
* `snd_mfderiv_fiberDerivMap_tangentLiftFun`: under a symmetry, the fibre block of
  `T𝔽L (ξ^T v)` is `-𝔽L v ∘ (Tξ)_fib + d f`.
* `mfderiv_energyFun_tangentLiftFun`: a symmetry preserves the energy, `ξ^T E_L = 0`.
* `isHamiltonian_tangentLift_momentum`: `i(ξ^T) Ω_L = d (J_ξ - f ∘ π)`.
* `lieDeriv_tangentLift_lagrangianOneForm`: `θ_{ξ^T} θ_L = d (f ∘ π)`, over `ℝ` or `ℂ`.
* `lieDeriv_momentum_sub_eq_zero`, `extDerivₗ_momentum_sub_apply_eq_zero_of_isHamiltonianCurve`:
  **Noether's theorem** on `TQ`; `lieDeriv_momentum_eq_zero` for a strict symmetry.
* `hasDerivAt_momentum_sub_eulerLagrange_model_space`: Noether's theorem along solutions of the
  Euler–Lagrange equation, on the model.
* `momentum_planeKinetic_rotation_apply`, `hasDerivAt_angularMomentum_eulerLagrange`: conservation
  of angular momentum in the plane.

## iii. Table of contents

- A. Momentum in a model space
- B. Counterexamples
- C. Rotation and dilation of the plane

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer (1989), §20.
* Y. Kosmann-Schwarzbach, *The Noether Theorems*, Springer (2011), §2.2.
* D. J. Saunders, *The Geometry of Jet Bundles*, Cambridge University Press (1989),
  Example 4.4.10.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd edition, Oxford University
  Press (2017), Exercise 3.1.21.
* S. Lang, *Differential and Riemannian Manifolds*, Springer (1995), V §7.
-/

@[expose] public section

open Bundle Set
open scoped Manifold ContDiff Topology
open ContinuousAlternatingMap

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H]

/-!
## A. Momentum in a model space
-/

section Model

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- `ξ^T (q, w) = (ξ q, D ξ q w)` on the model. -/
lemma tangentLiftFun_model_space
    (ξ : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯) (v : TangentBundle 𝓘(𝕜, F) F) :
    tangentLiftFun 𝓘(𝕜, F) F ξ v =
      (((ξ v.proj : F), fderiv 𝕜 (fun q ↦ (ξ q : F)) v.proj v.2) : F × F) :=
  congrArg (fun y : F × F ↦ ((ξ v.proj : F), y.2))
    (DFunLike.congr_fun (hasMFDerivAt_section_model_space ξ v.proj).mfderiv v.2)

namespace ContMDiffSection

/-- The _free-particle field_ `(q, w) ↦ (w, 0)` on `TF`, the flat spray. -/
def flatSpray : Cₛ^∞⟮𝓘(𝕜, F).prod 𝓘(𝕜, F); F × F,
    (TangentSpace (𝓘(𝕜, F).prod 𝓘(𝕜, F)) : TangentBundle 𝓘(𝕜, F) F → Type _)⟯ :=
  ⟨fun v ↦ ((v.2 : F), (0 : F)), fun p₀ ↦
    (contMDiffAt_section_iff (F := F × F)
      (E := (TangentSpace (𝓘(𝕜, F).prod 𝓘(𝕜, F)) : TangentBundle 𝓘(𝕜, F) F → Type _)) p₀).2
      ((contMDiff_tangentBundle_model_space_of_contDiff (G := F × F)
        (f := fun v : TangentBundle 𝓘(𝕜, F) F ↦ ((v.2 : F), (0 : F)))
        (contDiff_snd.prodMk contDiff_const) p₀).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦
          snd_trivializationAt_tangentBundle_model_space_apply p₀ p _))⟩

@[simp] lemma flatSpray_apply (v : TangentBundle 𝓘(𝕜, F) F) :
    (flatSpray : Cₛ^∞⟮𝓘(𝕜, F).prod 𝓘(𝕜, F); F × F,
      (TangentSpace (𝓘(𝕜, F).prod 𝓘(𝕜, F)) : TangentBundle 𝓘(𝕜, F) F → Type _)⟯) v =
      ((v.2 : F), (0 : F)) :=
  rfl

end ContMDiffSection

open ContMDiffSection (flatSpray flatSpray_apply)

variable {L : TangentBundle 𝓘(𝕜, F) F → 𝕜}

/-- `ξ^T L (q, w) = D L̃ (q, w) (ξ q, D ξ q w)` on the model, for `L` of class `C^n`, `n ≠ 0`. -/
lemma mfderiv_tangentLiftFun_model_space {n : ℕ∞ω}
    (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) n L) (hn : n ≠ 0)
    (ξ : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯) (v : TangentBundle 𝓘(𝕜, F) F) :
    mfderiv (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) L v (tangentLiftFun 𝓘(𝕜, F) F ξ v) =
      fderiv 𝕜 (fun p : F × F ↦ L ⟨p.1, p.2⟩) (v.proj, v.2)
        ((ξ v.proj : F), fderiv 𝕜 (fun q ↦ (ξ q : F)) v.proj v.2) :=
  (mfderiv_model_space_apply L hL hn v _).trans
    (congrArg (fderiv 𝕜 (fun p : F × F ↦ L ⟨p.1, p.2⟩) (v.proj, v.2))
      (tangentLiftFun_model_space ξ v))

/-- A symmetry up to a divergence on the model: `D L̃ (q, w) (ξ q, D ξ q w) = D f q w`. -/
lemma isInfinitesimalSymmetry_model_space_iff {n : ℕ∞ω}
    (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) n L) (hn : n ≠ 0)
    {ξ : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯} {f : F → 𝕜} :
    IsInfinitesimalSymmetry 𝓘(𝕜, F) F L ξ f ↔ ∀ q w : F,
      fderiv 𝕜 (fun p : F × F ↦ L ⟨p.1, p.2⟩) (q, w)
        ((ξ q : F), fderiv 𝕜 (fun q ↦ (ξ q : F)) q w) = fderiv 𝕜 f q w :=
  ⟨fun h q w ↦ (mfderiv_tangentLiftFun_model_space hL hn ξ ⟨q, w⟩).symm.trans
      ((h ⟨q, w⟩).trans (DFunLike.congr_fun (mfderiv_eq_fderiv (f := f) (x := q)) w)),
    fun h v ↦ (mfderiv_tangentLiftFun_model_space hL hn ξ v).trans ((h v.proj v.2).trans
      (DFunLike.congr_fun (mfderiv_eq_fderiv (f := f) (x := v.proj)) v.2).symm)⟩

/-- **Noether's theorem** up to a divergence, on the model: along a solution `γ` of the
Euler–Lagrange equation at `t`, `J_ξ - f ∘ γ` has derivative `0` at `t` (Arnold, §20 B, with the
divergence of Kosmann-Schwarzbach, §2.2), for `L` of class `C^n`, `2 ≤ n`, over any nontrivially
normed field. No Schwarz, so no `hp`; `2 ≤ n` is necessary
(`not_forall_hasDerivAt_momentum_sub_eulerLagrange_one`). -/
lemma hasDerivAt_momentum_sub_eulerLagrange_model_space {n : ℕ∞ω}
    (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) n L) (hn : 2 ≤ n)
    {ξ : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯} {f : F → 𝕜}
    (hsym : IsInfinitesimalSymmetry 𝓘(𝕜, F) F L ξ f) {γ : 𝕜 → F} (hγ : ContDiff 𝕜 2 γ)
    {t : 𝕜} (hf : DifferentiableAt 𝕜 f (γ t))
    (hEL : deriv (fun s ↦ fderiv 𝕜 (fun w : F ↦ L ⟨γ s, w⟩) (deriv γ s)) t =
      fderiv 𝕜 (fun q : F ↦ L ⟨q, deriv γ t⟩) (γ t)) :
    HasDerivAt (fun s ↦ fderiv 𝕜 (fun w : F ↦ L ⟨γ s, w⟩) (deriv γ s) (ξ (γ s)) - f (γ s))
      0 t := by
  refine (((DifferentiableAt.comp (g := fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2)
    (f := fun s ↦ (γ s, deriv γ s)) t
    ((contDiff_fiberDeriv_model_space (m := 1) L hL ((by norm_num : (1 : ℕ∞ω) + 1 = 2).le.trans
      hn)).differentiable one_ne_zero (γ t, deriv γ t))
    ((hγ.differentiable two_ne_zero t).prodMk
      (ContDiff.differentiable_deriv_two hγ t))).hasDerivAt.clm_apply
    (((contDiff_section_model_space ξ).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt
      t (hγ.differentiable two_ne_zero t).hasDerivAt)).sub
    (hf.hasFDerivAt.comp_hasDerivAt t (hγ.differentiable two_ne_zero t).hasDerivAt)).congr_deriv ?_
  simp only [Function.comp_def]
  rw [hEL]
  exact sub_eq_zero.2 ((fderiv_model_space_apply L
    ((contDiff_tangentBundle_model_space_of_contMDiff hL).differentiable
      (lt_of_lt_of_le (by norm_num) hn).ne' (γ t, deriv γ t))
    ((ξ (γ t) : F), fderiv 𝕜 (fun q ↦ (ξ q : F)) (γ t) (deriv γ t))).symm.trans
    ((isInfinitesimalSymmetry_model_space_iff hL (lt_of_lt_of_le (by norm_num) hn).ne').1 hsym
      (γ t) (deriv γ t)))

/-- **Noether's theorem** for a strict symmetry, on the model: `J_ξ` has derivative `0` along a
solution of the Euler–Lagrange equation (Arnold, §20 A). -/
lemma hasDerivAt_momentum_eulerLagrange_model_space {n : ℕ∞ω}
    (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) n L) (hn : 2 ≤ n)
    {ξ : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯}
    (hsym : IsInfinitesimalSymmetry 𝓘(𝕜, F) F L ξ 0) {γ : 𝕜 → F} (hγ : ContDiff 𝕜 2 γ) {t : 𝕜}
    (hEL : deriv (fun s ↦ fderiv 𝕜 (fun w : F ↦ L ⟨γ s, w⟩) (deriv γ s)) t =
      fderiv 𝕜 (fun q : F ↦ L ⟨q, deriv γ t⟩) (γ t)) :
    HasDerivAt (fun s ↦ fderiv 𝕜 (fun w : F ↦ L ⟨γ s, w⟩) (deriv γ s) (ξ (γ s))) 0 t :=
  (hasDerivAt_momentum_sub_eulerLagrange_model_space hL hn hsym hγ (differentiableAt_const 0)
    hEL).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ (sub_zero _).symm)

/-- The defect on the model: `θ_{ξ^T} θ_L (x) = D𝔽L̃ (v) (ξ q, D ξ q w) (x_base) +
∂_w L (v) (D ξ q x_base)` (`lieDeriv_tangentLift_lagrangianOneForm_apply` through the model
charts). Over `ℝ` or `ℂ` only: `hp`, which `dθ_L = -Ω_L` consumes, is `IsRCLikeNormedField 𝕜`
(`minSmoothness_infty_le_iff`, `minSmoothness_eq_infty`). -/
lemma lieDeriv_tangentLift_lagrangianOneForm_model_space_apply
    (hL : ContMDiff (𝓘(𝕜, F).prod 𝓘(𝕜, F)) 𝓘(𝕜) ∞ L) (hp : minSmoothness 𝕜 2 ≤ ∞)
    (ξ : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯)
    (v : TangentBundle 𝓘(𝕜, F) F) (x : F × F) :
    DifferentialForm.lieDeriv (𝓘(𝕜, F).prod 𝓘(𝕜, F)) ENat.coe_top_add_one.le
        (tangentLift 𝓘(𝕜, F) F ξ) 1
        (lagrangianOneForm 𝓘(𝕜, F) F L hL) v ![x] =
      fderiv 𝕜 (fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2) (v.proj, v.2)
          ((ξ v.proj : F), fderiv 𝕜 (fun q ↦ (ξ q : F)) v.proj v.2) x.1 +
        fderiv 𝕜 (fun w : F ↦ L ⟨v.proj, w⟩) v.2 (fderiv 𝕜 (fun q ↦ (ξ q : F)) v.proj x.1) :=
  (lieDeriv_tangentLift_lagrangianOneForm_apply 𝓘(𝕜, F) F hp hL ξ v x).trans
    (congrArg₂ HAdd.hAdd ((congrArg (fun φ : F →L[𝕜] 𝕜 ↦ φ x.1)
      (snd_mfderiv_fiberDerivMap_model_space_apply L hL v _)).trans
      (congrArg (fun y : F × F ↦ fderiv 𝕜 (fun p : F × F ↦ fderiv 𝕜 (fun w : F ↦ L ⟨p.1, w⟩) p.2)
        (v.proj, v.2) y x.1) (tangentLiftFun_model_space ξ v)))
      ((congrArg (fun φ : F →L[𝕜] 𝕜 ↦ φ _) (Bundle.fiberDeriv_tangentBundle L v)).trans
        (congrArg (fderiv 𝕜 (fun w : F ↦ L ⟨v.proj, w⟩) v.2) (congrArg Prod.snd
          (DFunLike.congr_fun (hasMFDerivAt_section_model_space ξ v.proj).mfderiv x.1)))))

end Model

/-!
## B. Counterexamples
-/

section Falsifier

namespace ContMDiffSection

/-- The constant vector field `1` on the line. -/
def unitField : Cₛ^∞⟮𝓘(𝕜, 𝕜); 𝕜, (TangentSpace 𝓘(𝕜, 𝕜) : 𝕜 → Type _)⟯ :=
  ⟨fun _ ↦ (1 : 𝕜), fun q₀ ↦
    (contMDiffAt_section_iff (F := 𝕜) (E := (TangentSpace 𝓘(𝕜, 𝕜) : 𝕜 → Type _)) q₀).2
      ((contMDiffAt_const (c := (1 : 𝕜))).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun q ↦ congrArg (Prod.snd : 𝕜 × 𝕜 → 𝕜) (trivializationAt_model_space_apply
          (I := 𝓘(𝕜, 𝕜)) (⟨q, (1 : 𝕜)⟩ : TangentBundle 𝓘(𝕜, 𝕜) 𝕜) q₀)))⟩

@[simp] lemma unitField_apply (q : 𝕜) :
    (unitField : Cₛ^∞⟮𝓘(𝕜, 𝕜); 𝕜, (TangentSpace 𝓘(𝕜, 𝕜) : 𝕜 → Type _)⟯) q = (1 : 𝕜) :=
  rfl

end ContMDiffSection

open ContMDiffSection (unitField unitField_apply)

/-- The null Lagrangian `L (q, w) = q w` is `C^∞`. -/
lemma contMDiff_nullLagrangian :
    ContMDiff (𝓘(𝕜, 𝕜).prod 𝓘(𝕜, 𝕜)) 𝓘(𝕜) ∞
      (fun v : TangentBundle 𝓘(𝕜, 𝕜) 𝕜 ↦ v.proj * @id 𝕜 v.2) :=
  contMDiff_tangentBundle_model_space_of_contDiff (contDiff_fst.mul contDiff_snd)

/-- Every curve solves the Euler–Lagrange equation of `L = q w`; along `γ = id` the momentum
`∂_w L · 1 = q` has derivative `1`. -/
lemma eulerLagrange_nullLagrangian_id :
    (∀ t, deriv (fun s ↦ fderiv 𝕜 (fun w : 𝕜 ↦ id s * w) (deriv id s)) t =
      fderiv 𝕜 (fun q : 𝕜 ↦ q * deriv id t) (id t)) ∧
    deriv (fun s ↦ fderiv 𝕜 (fun w : 𝕜 ↦ id s * w) (deriv id s) (1 : 𝕜)) 0 = 1 :=
  ⟨fun t ↦ (congrArg (fun f ↦ deriv f t) (funext fun s ↦
      ((hasFDerivAt_id (deriv id s)).const_mul (id s)).fderiv :
        (fun s ↦ fderiv 𝕜 (fun w : 𝕜 ↦ id s * w) (deriv id s)) =
          fun s ↦ id s • ContinuousLinearMap.id 𝕜 𝕜)).trans
      (((hasDerivAt_id t).smul_const (ContinuousLinearMap.id 𝕜 𝕜)).deriv.trans
        (((by rw [deriv_id]) : (1 : 𝕜) • ContinuousLinearMap.id 𝕜 𝕜 =
          deriv id t • ContinuousLinearMap.id 𝕜 𝕜).trans
          ((hasFDerivAt_id (id t)).mul_const (deriv id t)).fderiv.symm)),
    (congrArg (fun f ↦ deriv f 0) (funext fun s ↦ (congrArg (fun T : 𝕜 →L[𝕜] 𝕜 ↦ T 1)
      ((hasFDerivAt_id (deriv id s)).const_mul (id s)).fderiv).trans (by simp) :
        (fun s ↦ fderiv 𝕜 (fun w : 𝕜 ↦ id s * w) (deriv id s) (1 : 𝕜)) = id)).trans
      (deriv_id 0)⟩

/-- `ξ = 1` is a symmetry of `L = q w` up to the divergence of `f = q`: `ξ^T L = w = (q)˙`. -/
lemma isInfinitesimalSymmetry_nullLagrangian :
    IsInfinitesimalSymmetry 𝓘(𝕜, 𝕜) 𝕜 (fun v : TangentBundle 𝓘(𝕜, 𝕜) 𝕜 ↦ v.proj * @id 𝕜 v.2)
      unitField id :=
  (isInfinitesimalSymmetry_model_space_iff contMDiff_nullLagrangian (by simp)).2 fun q w ↦
    (DFunLike.congr_fun (HasFDerivAt.fderiv (hasFDerivAt_fst.mul hasFDerivAt_snd :
      HasFDerivAt (fun p : 𝕜 × 𝕜 ↦ p.1 * p.2) _ (q, w))) _).trans (by simp)

/-- `ξ = 1` is not a strict symmetry of `L = q w`. -/
lemma not_isInfinitesimalSymmetry_nullLagrangian_zero :
    ¬ IsInfinitesimalSymmetry 𝓘(𝕜, 𝕜) 𝕜 (fun v : TangentBundle 𝓘(𝕜, 𝕜) 𝕜 ↦ v.proj * @id 𝕜 v.2)
      unitField 0 := fun h ↦
  one_ne_zero ((eulerLagrange_nullLagrangian_id (𝕜 := 𝕜)).2.symm.trans
    (hasDerivAt_momentum_eulerLagrange_model_space contMDiff_nullLagrangian
      (WithTop.coe_le_coe.2 le_top) h contDiff_id
      ((eulerLagrange_nullLagrangian_id (𝕜 := 𝕜)).1 0)).deriv)

/-- The symmetry hypothesis is necessary in `hasDerivAt_momentum_sub_eulerLagrange_model_space`:
`L = q w`, `ξ = 1`, `f = 0`, `γ = id`. -/
lemma not_forall_hasDerivAt_momentum_sub_eulerLagrange :
    ¬ ∀ (L : TangentBundle 𝓘(𝕜, 𝕜) 𝕜 → 𝕜) (_ : ContMDiff (𝓘(𝕜, 𝕜).prod 𝓘(𝕜, 𝕜)) 𝓘(𝕜) ∞ L)
      (ξ : Cₛ^∞⟮𝓘(𝕜, 𝕜); 𝕜, (TangentSpace 𝓘(𝕜, 𝕜) : 𝕜 → Type _)⟯) (f : 𝕜 → 𝕜) (γ : 𝕜 → 𝕜)
      (_ : ContDiff 𝕜 2 γ) (t : 𝕜) (_ : DifferentiableAt 𝕜 f (γ t))
      (_ : deriv (fun s ↦ fderiv 𝕜 (fun w : 𝕜 ↦ L ⟨γ s, w⟩) (deriv γ s)) t =
        fderiv 𝕜 (fun q : 𝕜 ↦ L ⟨q, deriv γ t⟩) (γ t)),
      HasDerivAt (fun s ↦ fderiv 𝕜 (fun w : 𝕜 ↦ L ⟨γ s, w⟩) (deriv γ s) (ξ (γ s)) - f (γ s))
        0 t := fun h ↦
  one_ne_zero ((eulerLagrange_nullLagrangian_id (𝕜 := 𝕜)).2.symm.trans
    ((h _ contMDiff_nullLagrangian unitField 0 id contDiff_id 0 (differentiableAt_const 0)
      ((eulerLagrange_nullLagrangian_id (𝕜 := 𝕜)).1 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (sub_zero _).symm)).deriv)

/-- The divergence term is necessary: under a symmetry up to a divergence, `J_ξ` alone is not
conserved (`L = q w`, `ξ = 1`, `f = q`, `γ = id`). -/
lemma not_forall_isInfinitesimalSymmetry_hasDerivAt_momentum :
    ¬ ∀ (L : TangentBundle 𝓘(𝕜, 𝕜) 𝕜 → 𝕜) (_ : ContMDiff (𝓘(𝕜, 𝕜).prod 𝓘(𝕜, 𝕜)) 𝓘(𝕜) ∞ L)
      (ξ : Cₛ^∞⟮𝓘(𝕜, 𝕜); 𝕜, (TangentSpace 𝓘(𝕜, 𝕜) : 𝕜 → Type _)⟯) (f : 𝕜 → 𝕜)
      (_ : IsInfinitesimalSymmetry 𝓘(𝕜, 𝕜) 𝕜 L ξ f) (γ : 𝕜 → 𝕜) (_ : ContDiff 𝕜 2 γ) (t : 𝕜)
      (_ : DifferentiableAt 𝕜 f (γ t))
      (_ : deriv (fun s ↦ fderiv 𝕜 (fun w : 𝕜 ↦ L ⟨γ s, w⟩) (deriv γ s)) t =
        fderiv 𝕜 (fun q : 𝕜 ↦ L ⟨q, deriv γ t⟩) (γ t)),
      HasDerivAt (fun s ↦ fderiv 𝕜 (fun w : 𝕜 ↦ L ⟨γ s, w⟩) (deriv γ s) (ξ (γ s))) 0 t :=
  fun h ↦ one_ne_zero ((eulerLagrange_nullLagrangian_id (𝕜 := 𝕜)).2.symm.trans
    (h _ contMDiff_nullLagrangian unitField id isInfinitesimalSymmetry_nullLagrangian id
      contDiff_id 0 differentiableAt_id ((eulerLagrange_nullLagrangian_id (𝕜 := 𝕜)).1 0)).deriv)

/-- The jump `1_{0}` is not continuous at `0`. -/
lemma not_continuousAt_indicator_singleton_zero :
    ¬ ContinuousAt (Set.indicator {(0 : 𝕜)} (1 : 𝕜 → 𝕜)) 0 := fun h ↦
  (NormedField.nhdsNE_neBot (0 : 𝕜)).ne (Filter.empty_mem_iff_bot.1
    (Filter.mem_of_superset (Filter.inter_mem (self_mem_nhdsWithin)
      (mem_nhdsWithin_of_mem_nhds (h.preimage_mem_nhds (isOpen_ne.mem_nhds
        (by simp : Set.indicator {(0 : 𝕜)} (1 : 𝕜 → 𝕜) 0 ≠ 0)))))
      fun x hx ↦ hx.1 (by simpa using hx.2)))

/-- `fderiv 1_{0} = 0` everywhere: `1_{0}` is locally constant off `0` and not differentiable at
`0`. -/
lemma fderiv_indicator_singleton_zero (q : 𝕜) :
    fderiv 𝕜 (Set.indicator {(0 : 𝕜)} (1 : 𝕜 → 𝕜)) q = 0 := by
  by_cases hq : q = 0
  · subst hq
    exact fderiv_zero_of_not_differentiableAt fun hd ↦
      not_continuousAt_indicator_singleton_zero hd.continuousAt
  · exact (Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (isOpen_ne.mem_nhds hq)
      fun x (hx : x ≠ 0) ↦ Set.indicator_of_notMem hx (1 : 𝕜 → 𝕜) :
        Set.indicator {(0 : 𝕜)} (1 : 𝕜 → 𝕜) =ᶠ[𝓝 q] fun _ ↦ (0 : 𝕜))).trans
      (fderiv_const_apply 0)

/-- Differentiability of `f` is necessary: `L = 0` is a symmetry up to the divergence of the jump
`f = 1_{0}` (its `mfderiv` vanishes), and `J_ξ - f` is not differentiable at `0`. -/
lemma not_forall_isInfinitesimalSymmetry_hasDerivAt_momentum_sub :
    ¬ ∀ (L : TangentBundle 𝓘(𝕜, 𝕜) 𝕜 → 𝕜) (_ : ContMDiff (𝓘(𝕜, 𝕜).prod 𝓘(𝕜, 𝕜)) 𝓘(𝕜) ∞ L)
      (ξ : Cₛ^∞⟮𝓘(𝕜, 𝕜); 𝕜, (TangentSpace 𝓘(𝕜, 𝕜) : 𝕜 → Type _)⟯) (f : 𝕜 → 𝕜)
      (_ : IsInfinitesimalSymmetry 𝓘(𝕜, 𝕜) 𝕜 L ξ f) (γ : 𝕜 → 𝕜) (_ : ContDiff 𝕜 2 γ) (t : 𝕜)
      (_ : deriv (fun s ↦ fderiv 𝕜 (fun w : 𝕜 ↦ L ⟨γ s, w⟩) (deriv γ s)) t =
        fderiv 𝕜 (fun q : 𝕜 ↦ L ⟨q, deriv γ t⟩) (γ t)),
      HasDerivAt (fun s ↦ fderiv 𝕜 (fun w : 𝕜 ↦ L ⟨γ s, w⟩) (deriv γ s) (ξ (γ s)) - f (γ s))
        0 t := fun h ↦
  not_continuousAt_indicator_singleton_zero ((by
    simpa using (h (fun _ ↦ 0) contMDiff_const unitField (Set.indicator {(0 : 𝕜)} 1)
      (fun v ↦ by simp [mfderiv_eq_fderiv, fderiv_indicator_singleton_zero]; rfl) id
      contDiff_id 0 (by simp)).continuousAt :
    ContinuousAt (fun s ↦ -Set.indicator {(0 : 𝕜)} (1 : 𝕜 → 𝕜) s) 0).neg.congr
      (Filter.Eventually.of_forall fun _ ↦ neg_neg _))

/-- The `C¹` Lagrangian `L (q, w) = q w + w |w| / 2` on `T ℝ` has `D L̃ (q, w) = (w, q + |w|)`. -/
lemma hasFDerivAt_mulAbsLagrangian (q w : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * p.2 + p.2 * |p.2| / 2)
      (w • ContinuousLinearMap.fst ℝ ℝ ℝ + (q + |w|) • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, w) :=
  (HasFDerivAt.add (f := fun p : ℝ × ℝ ↦ p.1 * p.2) (g := fun p : ℝ × ℝ ↦ p.2 * |p.2| / 2)
    (hasFDerivAt_fst.mul hasFDerivAt_snd)
    (HasDerivAt.comp_hasFDerivAt (f := Prod.snd) (q, w) ((hasDerivAt_mul_abs w).div_const 2)
      hasFDerivAt_snd)).congr_fderiv (ContinuousLinearMap.ext fun x ↦ by simp; ring)

/-- `∂_w L (q, w) = q + |w|`: not differentiable in `w` at `0`. -/
lemma hasDerivAt_fiber_mulAbsLagrangian (q w : ℝ) :
    HasDerivAt (fun w : ℝ ↦ q * w + w * |w| / 2) (q + |w|) w :=
  (((hasDerivAt_id w).const_mul q).add ((hasDerivAt_mul_abs w).div_const 2)).congr_deriv
    (by simp only [mul_one]; ring)

/-- `L (q, w) = q w + w |w| / 2` is `C¹` (`contDiff_one_mul_abs`). -/
lemma contMDiff_one_mulAbsLagrangian :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1
      (fun v : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦ v.proj * @id ℝ v.2 + @id ℝ v.2 * |@id ℝ v.2| / 2) :=
  contMDiff_tangentBundle_model_space_of_contDiff
    ((contDiff_fst.mul contDiff_snd).add ((contDiff_one_mul_abs.comp contDiff_snd).div_const 2))

/-- `ξ = 1` is a symmetry of `L = q w + w |w| / 2` up to the divergence of `f = q`. -/
lemma isInfinitesimalSymmetry_mulAbsLagrangian :
    IsInfinitesimalSymmetry 𝓘(ℝ, ℝ) ℝ
      (fun v : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦ v.proj * @id ℝ v.2 + @id ℝ v.2 * |@id ℝ v.2| / 2)
      unitField id := fun v ↦ by
  rw [tangentLiftFun_model_space, (hasMFDerivAt_tangentBundle_model_space_iff_hasFDerivAt.2
    (hasFDerivAt_mulAbsLagrangian v.proj v.2)).mfderiv, mfderiv_id]
  simp
  exact (rfl : _ = (@id ℝ v.2) * 1 + (v.proj + |@id ℝ v.2|) * (0 : ℝ)).trans
    (by simp : (@id ℝ v.2) * 1 + (v.proj + |@id ℝ v.2|) * (0 : ℝ) = @id ℝ v.2)

/-- `𝔽L (q, w) a = a (q + |w|)` for `L = q w + w |w| / 2`. -/
lemma fiberDeriv_mulAbsLagrangian_apply (q w a : ℝ) :
    Bundle.fiberDeriv
      (fun v : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦ v.proj * @id ℝ v.2 + @id ℝ v.2 * |@id ℝ v.2| / 2)
      (⟨q, w⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) a = a * (q + |w|) :=
  (congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T a) (Bundle.fiberDeriv_tangentBundle _ _)).trans
    ((DFunLike.congr_fun (hasDerivAt_fiber_mulAbsLagrangian q w).hasFDerivAt.fderiv a).trans
      (by simp))

/-- The Legendre map of a `C¹` Lagrangian need not be differentiable: `𝔽L = q + |w|` for
`L = q w + w |w| / 2`, so `T𝔽L` does not exist at `w = 0`. -/
lemma not_mdifferentiableAt_fiberDerivMap_mulAbsLagrangian (q : ℝ) :
    ¬ MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
      (Bundle.fiberDerivMap
        (fun v : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦ v.proj * @id ℝ v.2 + @id ℝ v.2 * |@id ℝ v.2| / 2))
      (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := fun h ↦ by
  have h1 := (hasMFDerivAt_tangentBundle_model_space_iff.1 h.hasMFDerivAt).2
  simp only [extChartAt_cotangentBundle_model_space_apply, Bundle.fiberDerivMap,
    Bundle.fiberDeriv_tangentBundle] at h1
  exact not_differentiableAt_abs_zero ((((h1.differentiableAt.snd.clm_apply
    (differentiableAt_const (1 : ℝ))).comp (0 : ℝ) ((differentiableAt_const q).prodMk
      differentiableAt_id)).const_add (-q)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ (neg_add_cancel_left q |w|).symm.trans
      (congrArg (-q + ·) (hasDerivAt_fiber_mulAbsLagrangian q w).deriv.symm)))

/-- `hn` is necessary in the defect formula (`snd_mfderiv_fiberDerivMap_tangentLiftFun`): at
`n = 1` it fails. `L = q w + w |w| / 2` is `C¹` with the symmetry `ξ = 1` up to the divergence of
`f = q`, and at `v = (0, 0)` the fibre block of `T𝔽L (ξ^T v)` reads `0` (`T𝔽L` does not exist)
while `-𝔽L v ∘ (Tξ)_fib + d f` is the identity. Over `ℝ`, `minSmoothness ℝ 2 ≤ n` is `2 ≤ n`. -/
lemma not_forall_snd_mfderiv_fiberDerivMap_tangentLiftFun_one :
    ¬ ∀ (L : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ) (_ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 L)
      (ξ : Π q : ℝ, TangentSpace 𝓘(ℝ, ℝ) q) (f : ℝ → ℝ)
      (_ : IsInfinitesimalSymmetry 𝓘(ℝ, ℝ) ℝ L ξ f) (v : TangentBundle 𝓘(ℝ, ℝ) ℝ),
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (Bundle.fiberDerivMap L) v
        (tangentLiftFun 𝓘(ℝ, ℝ) ℝ ξ v) : ℝ × (ℝ →L[ℝ] ℝ)).2 =
        -(Bundle.fiberDeriv L v).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
            (fun q ↦ (⟨q, ξ q⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) v.proj)) +
          @id (TangentSpace 𝓘(ℝ, ℝ) v.proj →L[ℝ] ℝ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) f v.proj) := fun h ↦ by
  have e := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) (h _ contMDiff_one_mulAbsLagrangian unitField id
    isInfinitesimalSymmetry_mulAbsLagrangian ⟨0, 0⟩)
  simp only [mfderiv_zero_of_not_mdifferentiableAt
    (not_mdifferentiableAt_fiberDerivMap_mulAbsLagrangian 0), mfderiv_id] at e
  exact absurd ((rfl : (0 : ℝ) = _).trans (e.trans (congrArg (fun a : ℝ ↦ -a + 1)
    ((fiberDeriv_mulAbsLagrangian_apply 0 0 _).trans
      (mul_eq_zero_of_right _ (by simp : (0 : ℝ) + |0| = 0)))))) (by norm_num)

/-- Along `γ = s² / 2`, for `L = q w + w |w| / 2`, `ξ = 1` and `f = q`: `J_ξ - f ∘ γ = |γ̇|`. -/
lemma fderiv_fiber_mulAbsLagrangian_halfSq_sub (s : ℝ) :
    fderiv ℝ (fun w : ℝ ↦ s * s / 2 * @id ℝ w + @id ℝ w * |@id ℝ w| / 2)
      (deriv (fun s : ℝ ↦ s * s / 2) s) 1 - s * s / 2 = |s| := by
  rw [fderiv_apply_one_eq_deriv, HasDerivAt.deriv (f := fun y : ℝ ↦ y * y / 2)
    (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).div_const 2),
    HasDerivAt.deriv (f := fun w : ℝ ↦ s * s / 2 * @id ℝ w + @id ℝ w * |@id ℝ w| / 2)
      (hasDerivAt_fiber_mulAbsLagrangian _ _), one_mul, mul_one, add_sub_cancel_left, ← two_mul,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- `2 ≤ n` is necessary in `hasDerivAt_momentum_sub_eulerLagrange_model_space`: at `n = 1` it
fails. For the `C¹` Lagrangian `L = q w + w |w| / 2`, `ξ = 1`, `f = q` and `γ = s² / 2`, the
Euler–Lagrange equation holds at `t = 0` (both sides `0`: `∂_w L (γ, γ̇) = γ + |γ̇|` is not
differentiable there), while `J_ξ - f ∘ γ = |γ̇|` has no derivative at `0`. -/
lemma not_forall_hasDerivAt_momentum_sub_eulerLagrange_one :
    ¬ ∀ (L : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ) (_ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 L)
      (ξ : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯) (f : ℝ → ℝ)
      (_ : IsInfinitesimalSymmetry 𝓘(ℝ, ℝ) ℝ L ξ f) (γ : ℝ → ℝ) (_ : ContDiff ℝ 2 γ) (t : ℝ)
      (_ : DifferentiableAt ℝ f (γ t))
      (_ : deriv (fun s ↦ fderiv ℝ (fun w : ℝ ↦ L ⟨γ s, w⟩) (deriv γ s)) t =
        fderiv ℝ (fun q : ℝ ↦ L ⟨q, deriv γ t⟩) (γ t)),
      HasDerivAt (fun s ↦ fderiv ℝ (fun w : ℝ ↦ L ⟨γ s, w⟩) (deriv γ s) (ξ (γ s)) - f (γ s))
        0 t := fun h ↦
  not_differentiableAt_abs_zero ((h _ contMDiff_one_mulAbsLagrangian unitField id
    isInfinitesimalSymmetry_mulAbsLagrangian (fun s : ℝ ↦ s * s / 2) (by fun_prop) 0
    differentiableAt_id (by
      rw [deriv_zero_of_not_differentiableAt fun hd ↦ not_differentiableAt_abs_zero
        (((hd.clm_apply (differentiableAt_const (1 : ℝ))).sub
          (by fun_prop : DifferentiableAt ℝ (fun s : ℝ ↦ s * s / 2) 0)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦
            (fderiv_fiber_mulAbsLagrangian_halfSq_sub s).symm))]
      exact ((congrArg (fun c : ℝ ↦ fderiv ℝ (fun q : ℝ ↦ q * c + c * |c| / 2) (0 * 0 / 2))
        ((((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))).div_const 2).deriv.trans
          (by simp) : deriv (fun s : ℝ ↦ s * s / 2) 0 = 0)).trans (by simp)).symm)
    ).differentiableAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (fderiv_fiber_mulAbsLagrangian_halfSq_sub s).symm))

/-- The neighbourhood in the flow relation is necessary: tangency of `t ↦ φ_t (π v)` alone does
not suffice. On the line, `ξ = 0` and `φ_t x = (1 + t) x` fix `0`, while `T φ_t (0, 1) = (0, 1 + t)`
moves at unit speed and `ξ^T = 0`. -/
lemma not_forall_hasMFDerivAt_tangentMap_flow_of_proj :
    ¬ ∀ (φ : ℝ → ℝ → ℝ) (ξ : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x) (v : TangentBundle 𝓘(ℝ, ℝ) ℝ),
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 (Function.uncurry φ) (0, v.proj) →
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t ↦ φ t v.proj) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ (φ 0 v.proj))) →
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (fun x ↦ (⟨x, ξ x⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) (φ 0 v.proj) →
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (fun t ↦ tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (φ t) v) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight
          (tangentLiftFun 𝓘(ℝ, ℝ) ℝ ξ (tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (φ 0) v))) := fun h ↦ by
  have h2 := ((fun X : ℝ × ℝ ↦ (by simp : ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight X)) (1 : ℝ) = X.2)) _).symm.trans (DFunLike.congr_fun
    ((HasMFDerivAt.mfderiv (((hasMFDerivAt_tangentBundle_model_space_iff_hasFDerivAt (G := ℝ)
      (f := fun p : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦ p.2) (f' := ContinuousLinearMap.snd ℝ ℝ ℝ)).2
        hasFDerivAt_snd).comp (0 : ℝ) (h (fun t x ↦ (1 + t) * x)
          (0 : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯) ⟨0, (1 : ℝ)⟩
          (((contMDiff_const.add contMDiff_fst).mul contMDiff_snd).contMDiffAt)
          (hasMFDerivAt_iff_hasFDerivAt.2 ((((hasDerivAt_id' (0 : ℝ)).const_add 1).mul_const
            (0 : ℝ)).congr_deriv (mul_zero 1)).hasFDerivAt)
          ((contMDiff_zeroSection (n := 1) ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt
            one_ne_zero)) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall
              (fun t ↦ ((DFunLike.congr_fun mfderiv_eq_fderiv (1 : ℝ)).trans
                ((DFunLike.congr_fun ((hasFDerivAt_id (0 : ℝ)).const_mul (1 + t)).fderiv
                  (1 : ℝ)).trans (by simp))).symm : ∀ t : ℝ,
                    1 + t = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x ↦ (1 + t) * x) 0
                      (1 : ℝ))))).symm.trans
      (HasMFDerivAt.mfderiv (hasMFDerivAt_iff_hasFDerivAt.2
        ((hasDerivAt_id' (0 : ℝ)).const_add 1).hasFDerivAt))) (1 : ℝ))
  rw [tangentLiftFun_model_space] at h2
  simp only [ContMDiffSection.coe_zero, Pi.zero_apply] at h2
  exact one_ne_zero (((one_smul ℝ (1 : ℝ)).symm.trans h2.symm).trans
    ((DFunLike.congr_fun (hasFDerivAt_const (0 : ℝ) _).fderiv _).trans (zero_apply _)))

/-- Differentiability of `ξ` in the flow relation is necessary: on the plane, `φ_t x =
((1 + t) x₁ + t, 0)` has velocity `ξ (φ_0 x)` for every `x`, where `ξ y = (1 + y₁ + |y₂|, 0)`,
since `φ_0` lands on `y₂ = 0`; `T φ_t (0, e₁) = ((t, 0), (1 + t, 0))` has fibre velocity `e₁`,
while `ξ` is not differentiable at `0`, so the fibre block of `ξ^T` reads `0` there. -/
lemma not_forall_hasMFDerivAt_tangentMap_flow_of_not_mdifferentiableAt :
    ¬ ∀ (φ : ℝ → ℝ × ℝ → ℝ × ℝ) (ξ : Π x : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) x)
      (v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)),
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) 2 (Function.uncurry φ) (0, v.proj) →
      (∀ᶠ x in 𝓝 v.proj, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t ↦ φ t x) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ (φ 0 x)))) →
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
        (fun t ↦ tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (φ t) v) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight
          (tangentLiftFun 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ξ
            (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (φ 0) v))) := fun h ↦ by
  have hsnd : ∀ p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), HasMFDerivAt
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun p ↦ p.2) p
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)) := fun p ↦
    hasMFDerivAt_tangentBundle_model_space_iff_hasFDerivAt.2 hasFDerivAt_snd
  have hcurve := hasMFDerivAt_iff_hasFDerivAt.1 ((hsnd _).comp (0 : ℝ)
    (h (fun t x ↦ ((1 + t) * x.1 + t, (0 : ℝ))) (fun y ↦ (1 + y.1 + |y.2|, (0 : ℝ)))
      ⟨0, ((1 : ℝ), (0 : ℝ))⟩
      ((((contMDiff_const.add contMDiff_fst).mul
        ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.comp contMDiff_snd)).add
          contMDiff_fst).prodMk_space contMDiff_const).contMDiffAt
      (Filter.Eventually.of_forall fun x ↦ hasMFDerivAt_iff_hasFDerivAt.2
        ((((((hasDerivAt_id' (0 : ℝ)).const_add 1).mul_const x.1).add
          (hasDerivAt_id' (0 : ℝ))).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).congr_deriv
            (by simp [add_comm] : ((1 * x.1 + 1, 0) : ℝ × ℝ) =
              (1 + ((1 + 0) * x.1 + 0) + |(0 : ℝ)|, (0 : ℝ)))).hasFDerivAt)))
  have hline : HasFDerivAt (fun t : ℝ ↦ (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun x : ℝ × ℝ ↦ ((1 + t) * x.1 + t, (0 : ℝ))) ⟨0, ((1 : ℝ), (0 : ℝ))⟩).2)
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), (0 : ℝ))) 0 := by
    refine (((((hasDerivAt_id' (0 : ℝ)).const_add 1).mul_const
      (1 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).congr_deriv
        (by simp)).hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [tangentMap, mfderiv_eq_fderiv,
      ((((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).const_mul (1 + t)).add_const t).prodMk
        (hasFDerivAt_const (0 : ℝ) (0 : ℝ × ℝ))).fderiv]
    rfl
  have hmf : ∀ p : ℝ × ℝ, p = 0 → mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
      (fun x ↦ (⟨x, (1 + x.1 + |x.2|, (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) p = 0 := by
    rintro p rfl
    refine mfderiv_zero_of_not_mdifferentiableAt fun hs ↦ not_differentiableAt_abs_zero ?_
    exact (((mdifferentiableAt_iff_differentiableAt.1 ((hsnd _).mdifferentiableAt.comp _ hs)).comp
      (0 : ℝ) ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)).fst.sub_const
        1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
          (by simp : |s| = 1 + (0 : ℝ) + |s| - 1))
  have huniq := congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ ↦ L 1)
    (HasFDerivAt.unique (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) hcurve hline)
  simp only [tangentLiftFun] at huniq
  rw [hmf _ (by simp [tangentMap])] at huniq
  exact one_ne_zero ((by simp : (1 : ℝ) =
    ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), (0 : ℝ)) 1).1).trans (congrArg Prod.fst
      ((huniq.symm.trans (rfl : _ = (1 : ℝ) • (0 : ℝ × ℝ))).trans (smul_zero (1 : ℝ)))))

end Falsifier

/-!
## C. Rotation and dilation of the plane
-/

section Plane

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace ContMDiffSection

/-- The linear vector field `q ↦ A q` on the model. -/
def linearField (A : F →L[𝕜] F) : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯ :=
  ⟨fun q ↦ A q, fun q₀ ↦
    (contMDiffAt_section_iff (F := F) (E := (TangentSpace 𝓘(𝕜, F) : F → Type _)) q₀).2
      ((A.contDiff.contMDiff q₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦
        congrArg (Prod.snd : F × F → F)
          (trivializationAt_model_space_apply (I := 𝓘(𝕜, F))
            (⟨q, A q⟩ : TangentBundle 𝓘(𝕜, F) F) q₀)))⟩

@[simp] lemma linearField_apply (A : F →L[𝕜] F) (q : F) :
    (linearField A : Cₛ^∞⟮𝓘(𝕜, F); F, (TangentSpace 𝓘(𝕜, F) : F → Type _)⟯) q = A q :=
  rfl

lemma fderiv_linearField (A : F →L[𝕜] F) (q : F) :
    fderiv 𝕜 (fun q ↦ (linearField A q : F)) q = A :=
  A.fderiv

end ContMDiffSection

open ContMDiffSection (flatSpray flatSpray_apply linearField linearField_apply fderiv_linearField)

/-- The kinetic Lagrangian `L (q, w) = |w|² / 2` on `T ℝ²`. -/
def planeKinetic (v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ((@id (ℝ × ℝ) v.2).1 * (@id (ℝ × ℝ) v.2).1 +
    (@id (ℝ × ℝ) v.2).2 * (@id (ℝ × ℝ) v.2).2)

lemma hasFDerivAt_planeKinetic (q w : ℝ × ℝ) :
    HasFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ planeKinetic ⟨p.1, p.2⟩)
      (w.1 • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) +
        w.2 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))) (q, w) :=
  ((((hasFDerivAt_snd (p := (q, w))).fst.mul (hasFDerivAt_snd (p := (q, w))).fst).add
    ((hasFDerivAt_snd (p := (q, w))).snd.mul (hasFDerivAt_snd (p := (q, w))).snd)).const_mul
      (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun x ↦ by
        simp only [_root_.add_apply, _root_.smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, id_eq]
        ring)

lemma contMDiff_planeKinetic :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ) ∞ planeKinetic :=
  contMDiff_tangentBundle_model_space_of_contDiff
    (by fun_prop : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (1 / 2 : ℝ) * (p.2.1 * p.2.1 + p.2.2 * p.2.2))

lemma fderiv_planeKinetic_apply (q w : ℝ × ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    fderiv ℝ (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ planeKinetic ⟨p.1, p.2⟩) (q, w) x =
      w.1 * x.2.1 + w.2 * x.2.2 :=
  (DFunLike.congr_fun (hasFDerivAt_planeKinetic q w).fderiv x).trans (by
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul])

/-- `𝔽L (q, w) a = ⟨w, a⟩` for `L = |w|² / 2`. -/
lemma fderiv_fiber_planeKinetic_apply (q w a : ℝ × ℝ) :
    fderiv ℝ (fun w' : ℝ × ℝ ↦ planeKinetic ⟨q, w'⟩) w a = w.1 * a.1 + w.2 * a.2 :=
  (DFunLike.congr_fun (fderiv_fiber_model_space_eq_comp_inr planeKinetic
    (hasFDerivAt_planeKinetic q w).differentiableAt) a).trans
    ((fderiv_planeKinetic_apply q w _).trans (by simp))

/-- `D𝔽L̃ (q, w) y a = ⟨y_fib, a⟩` for `L = |w|² / 2`. -/
lemma fderiv_fiberDeriv_planeKinetic_apply (q w : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ))
    (a : ℝ × ℝ) :
    fderiv ℝ (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ planeKinetic ⟨p.1, w⟩) p.2)
      (q, w) y a = y.2.1 * a.1 + y.2.2 * a.2 :=
  (congrArg (fun g : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ ↦ fderiv ℝ g (q, w) y a)
    (funext fun p ↦ ContinuousLinearMap.ext fun b ↦
      (fderiv_fiber_planeKinetic_apply p.1 p.2 b).trans (by simp) :
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ planeKinetic ⟨p.1, w⟩) p.2) =
        ⇑(((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))))).trans (by
    rw [ContinuousLinearMap.fderiv]
    simp)

namespace ContinuousLinearMap

/-- The rotation `(a, b) ↦ (-b, a)` of the plane. -/
def planeRotation : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

end ContinuousLinearMap

open ContinuousLinearMap (planeRotation)

/-- The rotation is a strict symmetry of `|w|² / 2`: `⟨w, R w⟩ = 0`. -/
lemma isInfinitesimalSymmetry_planeKinetic_rotation :
    IsInfinitesimalSymmetry 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic (linearField planeRotation) 0 :=
  (isInfinitesimalSymmetry_model_space_iff contMDiff_planeKinetic (by simp)).2 fun q w ↦
    (fderiv_planeKinetic_apply q w _).trans (by
      rw [fderiv_linearField]
      simp [planeRotation]
      ring)

/-- Its current is the angular momentum `q₁ w₂ - q₂ w₁`. -/
lemma momentum_planeKinetic_rotation_apply (v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    momentum 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic (linearField planeRotation)
      v ![] = v.proj.1 * (@id (ℝ × ℝ) v.2).2 - v.proj.2 * (@id (ℝ × ℝ) v.2).1 :=
  (congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦ T (planeRotation v.proj))
    (Bundle.fiberDeriv_tangentBundle planeKinetic v)).trans
    ((fderiv_fiber_planeKinetic_apply v.proj (@id (ℝ × ℝ) v.2) _).trans
      (by simp [planeRotation]; ring))

/-- The angular momentum is conserved by every Lagrangian field of `|w|² / 2`. -/
lemma lieDeriv_momentum_planeKinetic_rotation_eq_zero
    {X : Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ); (ℝ × ℝ) × (ℝ × ℝ),
      (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) →
        Type _)⟯}
    (hX : IsLagrangianField 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic X) :
    DifferentialForm.lieDeriv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ENat.coe_top_add_one.le X 0
      (momentum 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic
        (linearField planeRotation)) = 0 :=
  lieDeriv_momentum_eq_zero _ _
    (contMDiff_planeKinetic.of_le minSmoothness_of_isRCLikeNormedField.le) _
    isInfinitesimalSymmetry_planeKinetic_rotation hX

/-- The angular momentum is conserved along Euler–Lagrange solutions of `|w|² / 2`:
`hasDerivAt_momentum_eulerLagrange_model_space` read through `fderiv_fiber_planeKinetic_apply`. -/
lemma hasDerivAt_angularMomentum_eulerLagrange {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 2 γ) {t : ℝ}
    (hEL : deriv (fun s ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ planeKinetic ⟨γ s, w⟩) (deriv γ s)) t =
      fderiv ℝ (fun q : ℝ × ℝ ↦ planeKinetic ⟨q, deriv γ t⟩) (γ t)) :
    HasDerivAt (fun s ↦ (γ s).1 * (deriv γ s).2 - (γ s).2 * (deriv γ s).1) 0 t :=
  (hasDerivAt_momentum_eulerLagrange_model_space contMDiff_planeKinetic
    (WithTop.coe_le_coe.2 le_top) isInfinitesimalSymmetry_planeKinetic_rotation hγ
    hEL).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ((fderiv_fiber_planeKinetic_apply _ _ _).trans
      (by simp [planeRotation]; ring)).symm)

/-- A strict symmetry preserves `θ_L`: `θ_{R^T} θ_L = 0` for the rotation. -/
lemma lieDeriv_tangentLift_lagrangianOneForm_planeKinetic_rotation :
    DifferentialForm.lieDeriv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ENat.coe_top_add_one.le
      (tangentLift 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (linearField planeRotation)) 1
      (lagrangianOneForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic) = 0 :=
  lieDeriv_tangentLift_lagrangianOneForm_eq_zero _ _ (minSmoothness_natCast_le_infty ℝ 2)
    contMDiff_planeKinetic _ isInfinitesimalSymmetry_planeKinetic_rotation

/-- The dilation is a symmetry of `|w|² / 2` up to no divergence: `ξ^T L = |w|²` is even in
`w`, `d f (w)` is odd. -/
lemma not_isInfinitesimalSymmetry_planeKinetic_dilation (f : ℝ × ℝ → ℝ) :
    ¬ IsInfinitesimalSymmetry 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic
      (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ))) f := fun h ↦ by
  have h' := (isInfinitesimalSymmetry_model_space_iff contMDiff_planeKinetic (by simp)).1 h
  simp only [fderiv_planeKinetic_apply, fderiv_linearField, ContinuousLinearMap.id_apply] at h'
  linarith [h' 0 (1, 0), h' 0 (-1, 0), (by simpa using map_neg (fderiv ℝ f 0) ((1 : ℝ), (0 : ℝ)) :
    fderiv ℝ f 0 (-1, 0) = -fderiv ℝ f 0 (1, 0))]

/-- The defect of the dilation: `θ_{ξ^T} θ_L = 2 ⟨w, d q⟩`. -/
lemma lieDeriv_tangentLift_lagrangianOneForm_planeKinetic_dilation_apply
    (v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    DifferentialForm.lieDeriv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ENat.coe_top_add_one.le
      (tangentLift 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ)))) 1
      (lagrangianOneForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic) v ![x] =
      2 * ((@id (ℝ × ℝ) v.2).1 * x.1.1 + (@id (ℝ × ℝ) v.2).2 * x.1.2) :=
  (lieDeriv_tangentLift_lagrangianOneForm_model_space_apply contMDiff_planeKinetic
    (minSmoothness_natCast_le_infty ℝ 2) _ v x).trans ((congrArg₂ HAdd.hAdd
      (fderiv_fiberDeriv_planeKinetic_apply v.proj (@id (ℝ × ℝ) v.2) _ x.1)
      (fderiv_fiber_planeKinetic_apply v.proj (@id (ℝ × ℝ) v.2) _)).trans (by
        rw [fderiv_linearField]
        simp only [ContinuousLinearMap.coe_id', id_eq]
        ring))

/-- The symmetry hypothesis is necessary in `lieDeriv_tangentLift_lagrangianOneForm_eq_zero`: for
the dilation of the plane `θ_{ξ^T} θ_L ≠ 0`. -/
lemma lieDeriv_tangentLift_lagrangianOneForm_planeKinetic_dilation_ne_zero :
    DifferentialForm.lieDeriv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ENat.coe_top_add_one.le
      (tangentLift 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ)))) 1
      (lagrangianOneForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic) ≠ 0 := fun h ↦
  absurd ((lieDeriv_tangentLift_lagrangianOneForm_planeKinetic_dilation_apply
    ⟨0, ((1 : ℝ), (0 : ℝ))⟩ (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)))).symm.trans
      (congrArg (fun σ : DifferentialForm (M := TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ℝ 1 ∞ ↦
          σ ⟨0, ((1 : ℝ), (0 : ℝ))⟩ ![(((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)))]) h)) (by norm_num)

/-- The flat spray is the Lagrangian field of `|w|² / 2`: `i(X) Ω_L = d E_L` for
`X (q, w) = (w, 0)`, since `D𝔽L̃ (v) (w, 0) = 0 = ∂_q L`. -/
lemma isLagrangianField_planeKinetic_flatSpray :
    IsLagrangianField 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic flatSpray :=
  ContMDiffSection.ext fun v ↦ ContinuousAlternatingMap.ext fun w ↦ by
    refine Fin.consCases (fun x₀ x ↦ ?_) w
    obtain rfl := Subsingleton.elim x ![]
    exact (lagrangianTwoForm_model_space_eq_extDerivₗ_energy_iff planeKinetic
      contMDiff_planeKinetic v 0 x₀).2
      ((fderiv_fiberDeriv_planeKinetic_apply _ _ _ _).trans
        ((by simp : (0 : ℝ) * x₀.1.1 + 0 * x₀.1.2 = 0).trans
          (congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦ T x₀.1)
            (fderiv_const_apply (planeKinetic ⟨0, v.2⟩)).symm)))

/-- The current of the dilation is the radial momentum `⟨w, q⟩`. -/
lemma momentum_planeKinetic_dilation_apply (v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    momentum 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic
      (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ))) v ![] =
      (@id (ℝ × ℝ) v.2).1 * v.proj.1 + (@id (ℝ × ℝ) v.2).2 * v.proj.2 :=
  (congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦ T v.proj)
    (Bundle.fiberDeriv_tangentBundle planeKinetic v)).trans
    (fderiv_fiber_planeKinetic_apply v.proj (@id (ℝ × ℝ) v.2) v.proj)

/-- `d ⟨w, q⟩ (x) = ⟨w, x_base⟩ + ⟨q, x_fib⟩`. -/
lemma mfderiv_momentum_planeKinetic_dilation_apply (v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ)
      (fun v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ momentum 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic
        contMDiff_planeKinetic (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ))) v ![]) v x =
      (@id (ℝ × ℝ) v.2).1 * x.1.1 + v.proj.1 * x.2.1 +
        ((@id (ℝ × ℝ) v.2).2 * x.1.2 + v.proj.2 * x.2.2) :=
  (congrArg (fun g : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) → ℝ ↦
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ) g v x)
    (funext momentum_planeKinetic_dilation_apply)).trans
    (DFunLike.congr_fun ((hasMFDerivAt_tangentBundle_model_space_iff_hasFDerivAt
      (f := fun v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦
        (@id (ℝ × ℝ) v.2).1 * v.proj.1 + (@id (ℝ × ℝ) v.2).2 * v.proj.2)).2
      (((hasFDerivAt_snd (p := (v.proj, @id (ℝ × ℝ) v.2))).fst.mul
        (hasFDerivAt_fst (p := (v.proj, @id (ℝ × ℝ) v.2))).fst).add
        ((hasFDerivAt_snd (p := (v.proj, @id (ℝ × ℝ) v.2))).snd.mul
        (hasFDerivAt_fst (p := (v.proj, @id (ℝ × ℝ) v.2))).snd))).mfderiv x)

/-- The free particle moves the radial momentum: `X ⟨w, q⟩ = |w|²` along the flat spray. -/
lemma lieDeriv_flatSpray_momentum_planeKinetic_dilation_apply
    (v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    DifferentialForm.lieDeriv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ENat.coe_top_add_one.le flatSpray 0
      (momentum 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic
        (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ)))) v ![] =
      (@id (ℝ × ℝ) v.2).1 * (@id (ℝ × ℝ) v.2).1 + v.proj.1 * 0 +
        ((@id (ℝ × ℝ) v.2).2 * (@id (ℝ × ℝ) v.2).2 + v.proj.2 * 0) :=
  (DifferentialForm.lieDeriv_zeroForm_apply _ ℝ ENat.coe_top_add_one.le flatSpray _ v).trans
    (mfderiv_momentum_planeKinetic_dilation_apply v (flatSpray v))

/-- The symmetry hypothesis is necessary in `lieDeriv_tangentLift_lagrangianOneForm`: for the
dilation `θ_{ξ^T} θ_L = 2 ⟨w, dq⟩` is `d (f ∘ π)` for no `C^∞` `f`. A fibre argument, neither
closedness nor a period: `d (f ∘ π)` on `(e₁, 0)` reads `d f (0) e₁` at every point of the fibre
over `0`, while `2 ⟨w, dq⟩` reads `0` at `w = 0` and `2` at `w = e₁`. -/
lemma lieDeriv_tangentLift_lagrangianOneForm_planeKinetic_dilation_ne_extDerivₗ {f : ℝ × ℝ → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ f) :
    DifferentialForm.lieDeriv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ENat.coe_top_add_one.le
      (tangentLift 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ)))) 1
      (lagrangianOneForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic) ≠
      DifferentialForm.extDerivₗ (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ENat.coe_top_add_one.le
        ((DifferentialForm.zeroFormEquiv (M := TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
          (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ℝ (n := ∞)).symm
          ⟨fun v ↦ f v.proj, hf.comp (Bundle.contMDiff_proj _)⟩) := fun h ↦ by
  have key : ∀ w : ℝ × ℝ, 2 * (w.1 * 1 + w.2 * 0) = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f 0 (1, 0) :=
    fun w ↦ (lieDeriv_tangentLift_lagrangianOneForm_planeKinetic_dilation_apply ⟨0, w⟩
      ((1, 0), (0, 0))).symm.trans ((congrArg (fun σ : DifferentialForm
        (M := TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ℝ 1 ∞ ↦
          σ ⟨0, w⟩ ![((1, 0), (0, 0))]) h).trans
        (extDerivₗ_zeroForm_comp_proj_apply 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) hf ⟨0, w⟩ _))
  exact absurd ((key 0).trans (key (1, 0)).symm) (by norm_num)

/-- The symmetry hypothesis is necessary in `isHamiltonian_tangentLift_momentum`: for the dilation
`i(ξ^T) Ω_L = d (J_ξ - f ∘ π)` holds for no `C^∞` `f` (Cartan would make
`θ_{ξ^T} θ_L = d (f ∘ π)`). -/
lemma not_isHamiltonian_tangentLift_momentum_planeKinetic_dilation {f : ℝ × ℝ → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ f) :
    ¬ DifferentialForm.IsHamiltonian (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ENat.coe_top_add_one.le
      (lagrangianTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic)
      (tangentLift 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ))))
      (momentum 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic
        (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ))) -
        (DifferentialForm.zeroFormEquiv (M := TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
          (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ℝ (n := ∞)).symm
          ⟨fun v ↦ f v.proj, hf.comp (Bundle.contMDiff_proj _)⟩) := fun h ↦
  lieDeriv_tangentLift_lagrangianOneForm_planeKinetic_dilation_ne_extDerivₗ hf (by
    rw [h.lieDeriv_eq_extDerivₗ_sub _ ENat.coe_top_add_one.le
        (extDerivₗ_lagrangianOneForm_of_minSmoothness_le _ _
      (minSmoothness_natCast_le_infty ℝ 2) _ _),
      interiorProduct_tangentLift_lagrangianOneForm, sub_sub_cancel])

/-- The symmetry hypothesis is necessary in `lieDeriv_momentum_sub_eq_zero`: the free particle
(`isLagrangianField_planeKinetic_flatSpray`) does not conserve `⟨w, q⟩ - f (q)` for any `C^∞` `f`;
at `q = 0` the derivative `|w|² - d f (0) w` is even in `|w|²` and odd in `d f (0) w`. -/
lemma lieDeriv_flatSpray_momentum_planeKinetic_dilation_sub_ne_zero {f : ℝ × ℝ → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ f) :
    DifferentialForm.lieDeriv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ENat.coe_top_add_one.le flatSpray 0
      (momentum 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic
        (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ))) -
        (DifferentialForm.zeroFormEquiv (M := TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
          (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ℝ (n := ∞)).symm
          ⟨fun v ↦ f v.proj, hf.comp (Bundle.contMDiff_proj _)⟩) ≠ 0 := fun h ↦ by
  rw [map_sub, sub_eq_zero] at h
  have key : ∀ a b : ℝ, a * a + 0 * 0 + (b * b + 0 * 0) = fderiv ℝ f 0 (a, b) := fun a b ↦
    (((lieDeriv_flatSpray_momentum_planeKinetic_dilation_apply ⟨0, (a, b)⟩).symm.trans
      (congrArg (fun σ : DifferentialForm (M := TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ℝ 0 ∞ ↦ σ ⟨0, (a, b)⟩ ![]) h)).trans
      (lieDeriv_zeroForm_comp_proj_apply _ _ hf flatSpray ⟨0, (a, b)⟩)).trans
      (DFunLike.congr_fun mfderiv_eq_fderiv _)
  linarith [key 1 0, key (-1) 0, (by simpa using map_neg (fderiv ℝ f 0) ((1 : ℝ), (0 : ℝ)) :
    fderiv ℝ f 0 (-1, 0) = -fderiv ℝ f 0 (1, 0))]

/-- `E_L = L` for `L = |w|² / 2`. -/
lemma energyFun_planeKinetic :
    energyFun 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic = planeKinetic :=
  funext fun v ↦ (congrArg (· - planeKinetic v) ((congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦
    T (@id (ℝ × ℝ) v.2)) (Bundle.fiberDeriv_tangentBundle planeKinetic v)).trans
    (fderiv_fiber_planeKinetic_apply v.proj (@id (ℝ × ℝ) v.2) (@id (ℝ × ℝ) v.2)))).trans (by
      simp only [planeKinetic]
      ring)

/-- `d E_L (x) = ⟨w, x_fib⟩` for `L = |w|² / 2`. -/
lemma mfderiv_energyFun_planeKinetic_apply (v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ) (energyFun 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic)
      v x = (@id (ℝ × ℝ) v.2).1 * x.2.1 + (@id (ℝ × ℝ) v.2).2 * x.2.2 :=
  (congrArg (fun g : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) → ℝ ↦
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ) g v x) energyFun_planeKinetic).trans
    ((DFunLike.congr_fun (hasMFDerivAt_tangentBundle_model_space_iff_hasFDerivAt.2
      (hasFDerivAt_planeKinetic v.proj (@id (ℝ × ℝ) v.2)).differentiableAt.hasFDerivAt).mfderiv
        x).trans (fderiv_planeKinetic_apply v.proj (@id (ℝ × ℝ) v.2) x))

/-- `(T𝔽L (ξ^T v))_fib = ⟨w, ·⟩` for the dilation of `|w|² / 2`. -/
lemma snd_mfderiv_fiberDerivMap_planeKinetic_dilation_apply
    (v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (a : ℝ × ℝ) :
    (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ))
      (Bundle.fiberDerivMap planeKinetic) v (tangentLiftFun 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
        (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ))) v) : (ℝ × ℝ) × ((ℝ × ℝ) →L[ℝ] ℝ)).2 a =
      (@id (ℝ × ℝ) v.2).1 * a.1 + (@id (ℝ × ℝ) v.2).2 * a.2 :=
  (congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦ T a)
    (snd_mfderiv_fiberDerivMap_model_space_apply planeKinetic contMDiff_planeKinetic v _)).trans
    ((fderiv_fiberDeriv_planeKinetic_apply v.proj (@id (ℝ × ℝ) v.2) _ a).trans (by
      rw [tangentLiftFun_model_space, fderiv_linearField]
      rfl))

/-- The right side of the defect formula for the dilation of the plane: `-⟨w, a⟩ + d f (q) a`. -/
lemma defect_planeKinetic_dilation_apply (f : ℝ × ℝ → ℝ)
    (v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (a : ℝ × ℝ) :
    (-(Bundle.fiberDeriv planeKinetic v).comp ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
        (fun q ↦ (⟨q, linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) v.proj)) +
      @id (TangentSpace 𝓘(ℝ, ℝ × ℝ) v.proj →L[ℝ] ℝ) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f v.proj)) a =
      -((@id (ℝ × ℝ) v.2).1 * a.1 + (@id (ℝ × ℝ) v.2).2 * a.2) + fderiv ℝ f v.proj a := by
  simp only [Bundle.fiberDeriv_tangentBundle, (hasMFDerivAt_section_model_space _ v.proj).mfderiv,
    mfderiv_eq_fderiv, fderiv_linearField]
  exact congrArg₂ (fun x y : ℝ ↦ -x + y)
    (fderiv_fiber_planeKinetic_apply v.proj (@id (ℝ × ℝ) v.2) a) rfl

/-- The symmetry hypothesis is necessary in the defect formula
(`snd_mfderiv_fiberDerivMap_tangentLiftFun`), for every `f`, no regularity asked: at `q = 0` it
would read `⟨w, a⟩ = -⟨w, a⟩ + d f (0) a` for every `w`. -/
lemma not_forall_snd_mfderiv_fiberDerivMap_tangentLiftFun_planeKinetic_dilation
    (f : ℝ × ℝ → ℝ) :
    ¬ ∀ v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ))
        (Bundle.fiberDerivMap planeKinetic) v (tangentLiftFun 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
          (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ))) v) :
          (ℝ × ℝ) × ((ℝ × ℝ) →L[ℝ] ℝ)).2 =
        -(Bundle.fiberDeriv planeKinetic v).comp ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
            (fun q ↦ (⟨q, linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q⟩ :
              TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) v.proj)) +
          @id (TangentSpace 𝓘(ℝ, ℝ × ℝ) v.proj →L[ℝ] ℝ) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f v.proj) :=
  fun h ↦ by
  have key : ∀ a b : ℝ, a * 1 + b * 0 = -(a * 1 + b * 0) + fderiv ℝ f 0 (1, 0) := fun a b ↦
    (snd_mfderiv_fiberDerivMap_planeKinetic_dilation_apply ⟨0, (a, b)⟩ (1, 0)).symm.trans
      ((congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦ T (1, 0)) (h ⟨0, (a, b)⟩)).trans
        (defect_planeKinetic_dilation_apply f ⟨0, (a, b)⟩ (1, 0)))
  linarith [key 0 0, key 1 0]

/-- The symmetry hypothesis is necessary in `mfderiv_energyFun_tangentLiftFun`: the dilation
moves the energy, `ξ^T E_L = |w|²`, which is `1` at `(0, e₁)`; it is a symmetry up to no
divergence (`not_isInfinitesimalSymmetry_planeKinetic_dilation`). -/
lemma not_forall_mfderiv_energyFun_tangentLiftFun_planeKinetic_dilation :
    ¬ ∀ v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ) (energyFun 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic) v
        (tangentLiftFun 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ))) v) =
        0 := fun h ↦
  absurd ((mfderiv_energyFun_planeKinetic_apply ⟨0, ((1 : ℝ), (0 : ℝ))⟩ _).symm.trans (h _)) (by
    norm_num [tangentLiftFun_model_space]
    exact (one_ne_zero : (1 : ℝ) ≠ 0))

/-- The symmetry hypothesis is necessary in `interiorProduct_tangentLift_extDerivₗ_energy`: read
pointwise (`extDerivₗ_energy_apply`) it is the conclusion refuted in
`not_forall_mfderiv_energyFun_tangentLiftFun_planeKinetic_dilation`. -/
lemma interiorProduct_tangentLift_extDerivₗ_energy_planeKinetic_dilation_ne_zero :
    DifferentialForm.interiorProduct (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
      (tangentLift 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ))))
      (DifferentialForm.extDerivₗ (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ENat.coe_top_add_one.le
        (energy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic)) ≠ 0 := fun h ↦
  not_forall_mfderiv_energyFun_tangentLiftFun_planeKinetic_dilation fun v ↦
    (extDerivₗ_energy_apply _ _ planeKinetic contMDiff_planeKinetic v _).symm.trans
      (congrArg (fun σ : DifferentialForm (M := TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ℝ 0 ∞ ↦ σ v ![]) h)

/-- Straight lines are Hamiltonian curves of `(Ω_L, E_L)` for `L = |w|² / 2`: the canonical
lift `s ↦ (s w, d (s w) / ds)` of `s ↦ s w` is an integral curve of the flat spray
(`isLagrangianField_planeKinetic_flatSpray`, `IsHamiltonian.isHamiltonianCurve`). -/
lemma isHamiltonianCurve_planeKinetic_line (w : ℝ × ℝ) :
    DifferentialForm.IsHamiltonianCurve (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ENat.coe_top_add_one.le
      (lagrangianTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic)
      (energy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic)
      (fun s : ℝ ↦ (⟨s • w, deriv (fun s : ℝ ↦ s • w) s⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
  DifferentialForm.IsHamiltonian.isHamiltonianCurve _ isLagrangianField_planeKinetic_flatSpray
    fun t ↦ (mfderiv_curve_tangentBundle_model_space_one _
      ((contDiff_id.smul contDiff_const).differentiable two_ne_zero t)
      (ContDiff.differentiable_deriv_two (contDiff_id.smul contDiff_const) t)).trans
      (congrArg (Prod.mk _) ((congrArg (deriv · t) (funext fun s ↦
        ((hasDerivAt_id' s).smul_const w).deriv)).trans (deriv_const t _)))

/-- `d (⟨w, q⟩ - f (q)) (x) = ⟨w, x_base⟩ + ⟨q, x_fib⟩ - d f (q) (x_base)`. -/
lemma extDerivₗ_momentum_planeKinetic_dilation_sub_apply
    {f : ℝ × ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ f)
    (v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    DifferentialForm.extDerivₗ (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ENat.coe_top_add_one.le
      (momentum 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic
        (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ))) -
        (DifferentialForm.zeroFormEquiv (M := TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
          (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ℝ (n := ∞)).symm
          ⟨fun v ↦ f v.proj, hf.comp (Bundle.contMDiff_proj _)⟩) v ![x] =
      (@id (ℝ × ℝ) v.2).1 * x.1.1 + v.proj.1 * x.2.1 +
        ((@id (ℝ × ℝ) v.2).2 * x.1.2 + v.proj.2 * x.2.2) - fderiv ℝ f v.proj x.1 := by
  rw [map_sub]
  exact congrArg₂ HSub.hSub
      ((DifferentialForm.extDerivₗ_zeroForm_apply _ ℝ ENat.coe_top_add_one.le _ v x).trans
    (mfderiv_momentum_planeKinetic_dilation_apply v x))
    ((extDerivₗ_zeroForm_comp_proj_apply _ _ hf v x).trans
      (DFunLike.congr_fun mfderiv_eq_fderiv _))

/-- Along the line `s ↦ s (a, b)`, at `s = 0`:
`d (⟨w, q⟩ - f (q)) (ċ) = a² + b² - d f (0) (a, b)`. -/
lemma extDerivₗ_momentum_planeKinetic_dilation_sub_line_apply
    {f : ℝ × ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ f) (a b : ℝ) :
    DifferentialForm.extDerivₗ (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ENat.coe_top_add_one.le
      (momentum 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic
        (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ))) -
        (DifferentialForm.zeroFormEquiv (M := TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
          (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ℝ (n := ∞)).symm
          ⟨fun v ↦ f v.proj, hf.comp (Bundle.contMDiff_proj _)⟩)
      ⟨(0 : ℝ) • (a, b), deriv (fun s : ℝ ↦ s • (a, b)) 0⟩
      ![mfderiv 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
        (fun s : ℝ ↦ (⟨s • (a, b), deriv (fun s : ℝ ↦ s • (a, b)) s⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) 0 (1 : ℝ)] =
      a * a + b * b - fderiv ℝ f 0 (a, b) := by
  rw [mfderiv_curve_tangentBundle_model_space_one _
      ((contDiff_id.smul contDiff_const).differentiable two_ne_zero 0)
      (ContDiff.differentiable_deriv_two (contDiff_id.smul contDiff_const) 0),
    extDerivₗ_momentum_planeKinetic_dilation_sub_apply hf]
  simp only [zero_smul, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
  exact congrArg (fun p : ℝ × ℝ ↦ p.1 * p.1 + p.2 * p.2 - fderiv ℝ f 0 p)
    (((hasDerivAt_id' (0 : ℝ)).smul_const ((a, b) : ℝ × ℝ)).deriv.trans (one_smul ℝ (a, b)))

/-- The symmetry hypothesis is necessary in
`extDerivₗ_momentum_sub_apply_eq_zero_of_isHamiltonianCurve` (`f = 0`: in
`extDerivₗ_momentum_apply_eq_zero_of_isHamiltonianCurve`): for the dilation, `⟨w, q⟩ - f (q)` is
moved along a Hamiltonian curve of `(Ω_L, E_L)` for every `C^∞` `f` — along `s ↦ ±s e₁` at
`s = 0` its derivative is `1 ∓ d f (0) e₁`. -/
lemma not_forall_isHamiltonianCurve_extDerivₗ_momentum_planeKinetic_dilation_sub {f : ℝ × ℝ → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ f) :
    ¬ ∀ c : ℝ → TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      DifferentialForm.IsHamiltonianCurve (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ENat.coe_top_add_one.le
        (lagrangianTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic)
        (energy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic) c → ∀ t,
      DifferentialForm.extDerivₗ (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ENat.coe_top_add_one.le
        (momentum 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeKinetic contMDiff_planeKinetic
          (linearField (ContinuousLinearMap.id ℝ (ℝ × ℝ))) -
          (DifferentialForm.zeroFormEquiv (M := TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
            (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ℝ (n := ∞)).symm
            ⟨fun v ↦ f v.proj, hf.comp (Bundle.contMDiff_proj _)⟩) (c t)
        ![mfderiv 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) c t (1 : ℝ)] = 0 := fun h ↦ by
  linarith [(extDerivₗ_momentum_planeKinetic_dilation_sub_line_apply hf 1 0).symm.trans
    (h _ (isHamiltonianCurve_planeKinetic_line (1, 0)) 0),
    (extDerivₗ_momentum_planeKinetic_dilation_sub_line_apply hf (-1) 0).symm.trans
    (h _ (isHamiltonianCurve_planeKinetic_line (-1, 0)) 0),
    (by simpa using map_neg (fderiv ℝ f 0) ((1 : ℝ), (0 : ℝ)) :
      fderiv ℝ f 0 (-1, 0) = -fderiv ℝ f 0 (1, 0))]

end Plane
