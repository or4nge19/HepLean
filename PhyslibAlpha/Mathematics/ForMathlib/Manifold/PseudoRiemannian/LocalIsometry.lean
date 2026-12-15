/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Submanifold
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hessian
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.OpenSubset
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian.Function
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricTrace

/-!
# Hessians under isometric immersions and local isometries

For a map `f : M → N` and a function `φ` on `N`, the covariant Hessian of `φ ∘ f` is the pullback
of the Hessian of `φ`, corrected by `dφ` of the second covariant derivative of `f`:
`Hess (φ ∘ f)(a, Y) = Hess φ (df a, df Y) + dφ (D̄_a (df Y) - df (∇_a Y))`, with `D̄ = f^* ∇̄` the
pullback connection. The correction is tensorial because
`Hess φ (df a, σ x) = a (dφ σ) - dφ (D̄_a σ)` for every section `σ` of `f^* TN`: both sides are
`C^∞(M)`-linear in `σ`, and on pullbacks of fields of `N` they agree by the chain rule of the
pullback connection. No metric is used.

## i. Overview

For an isometric immersion and Levi-Civita connections, the Gauss formula identifies the correction
with the shape tensor (O'Neill, Lemma 4.4):
`Hess (φ ∘ f)(a, b) = Hess φ (df a, df b) + dφ (II(a, b))`.
When `dim M = dim N` (a local isometry) the shape tensor vanishes, so the Hessian pulls back and
the Laplacian commutes with `f`, `Δ (φ ∘ f) = (Δ φ) ∘ f`, in every signature. The same holds for
maps that are only isometric near a point, such as partial diffeomorphisms: the Levi-Civita
connection is natural under them, read through the Koszul formula, whose pairings, derivatives and
brackets of related fields are natural (`VectorField.mfderiv_apply_mlieBracket_of_related`); the
test fields are pullbacks `mpullback f Z'` of fields of `N`. Read in the inclusion
chart of an open subset of a vector space
(`CovariantDerivative.IsPseudoLeviCivitaConnection.hessian_coord_opens`), this computes the Hessian
of `N` in a local isometric chart by the Christoffel symbols of the pulled-back metric.

## ii. Key results

* `ContMDiffAt.mdifferentiableAt_mvfderiv_section`: `y ↦ dφ (σ y)` is differentiable for a `C²`
  function `φ` and a differentiable section `σ` along a map.
* `CovariantDerivative.hessian_trivial_apply_pullback`: the Hessian along a map,
  `Hess φ (df a, σ x) = a (dφ σ) - dφ (D̄_a σ)`.
* `CovariantDerivative.hessian_trivial_comp_apply`: the Hessian of a composite.
* `PseudoRiemannian.IsIsometricImmersion.hessian_comp`: the Hessian under an isometric
  immersion, `Hess (φ ∘ f)(a, b) = Hess φ (df a, df b) + dφ (II(a, b))`.
* `PseudoRiemannian.IsIsometricImmersion.shapeTensor_eq_zero_of_finrank_eq`,
  `hessian_comp_of_finrank_eq`, `divergence_gradient_comp_of_finrank_eq`: a local isometry has no
  shape tensor, pulls back the Hessian and commutes with the Laplacian.
* `PseudoRiemannian.IsIsometricImmersion.hessian_coord_opens`: the Hessian in a local isometric
  chart, `Hess φ (df u, df w) = D²Φ(u, w) - DΦ(Γ(u, w))` for `φ ∘ f = Φ`.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.mfderiv_apply_eq_of_related`,
  `PseudoRiemannian.IsLocalIsometryAt.mfderiv_cov_apply`: Levi-Civita connections are natural
  under local isometries, `df (∇_X Y) = ∇'_{X'} Y'` for related fields (O'Neill,
  Proposition 3.59, local form), through the Koszul formula.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.hessian_comp_of_isometry`,
  `divergence_gradient_comp_of_isometry`: a local isometry at `x` pulls back the Hessian and
  commutes with the Laplacian at `x`. The corresponding identities on the source of an isometric
  partial diffeomorphism are `hessian_comp_partialDiffeomorph` and
  `divergence_gradient_comp_partialDiffeomorph`.

## iii. Table of contents

- A. Hessians along a map
- B. Isometric immersions
- C. Local isometric charts
- D. Local isometries

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Proposition 3.59 and Lemma 4.4.
* James Eells, Joseph H. Sampson, *Harmonic mappings of Riemannian manifolds*, Amer. J. Math. 86
  (1964), 109–160: the composition formula for the second fundamental form of a map.
-/

public section

open Bundle FiberBundle Filter Set PseudoInnerProductSpace Module
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {φ : N → F}

/-!
## A. Hessians along a map
-/

section Regularity

variable [IsManifold J 1 N]

/-- The differential of a `C²` function along a differentiable section of `f^* TN` is
differentiable: `y ↦ dφ_{f y} (σ y)` is the fibre part of the tangent map of `φ` along the lift
of `σ` into `TN` (`ContMDiffAt.mdifferentiableAt_mvfderiv_comp`). -/
lemma ContMDiffAt.mdifferentiableAt_mvfderiv_section {K : Type*} [FunLike K M N]
    [ContinuousMapClass K M N] {f : K} {x : M} (hφ : CMDiffAt 2 φ (f x))
    (hf : MDifferentiableAt I J f x) {σ : Π y, ((f : M → N) *ᵖ (TangentSpace J)) y}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ (⟨y, σ y⟩ : TotalSpace E' ((f : M → N) *ᵖ (TangentSpace J)))) x) :
    MDiffAt (fun y ↦ d% φ (f y) (σ y)) x :=
  hφ.mdifferentiableAt_mvfderiv_comp ((mdifferentiableAt_section_pullback_iff hf).mp hσ)

end Regularity

namespace CovariantDerivative

variable [FiniteDimensional ℝ E'] [IsManifold J 2 N] {x : M}

section AlongMap

variable (covN : CovariantDerivative J E' (TangentSpace J : N → Type _))

/-- The Hessian along a map: for a section `σ` of `f^* TN` differentiable at `x`,
`Hess φ (df a, σ x) = a (dφ σ) - dφ (D̄_a σ)`, with `D̄ = f^* ∇` the pullback connection. The right
side is tensorial in `σ`; on a pullback `V ∘ f` of a field of `N` it is `hessian_trivial_apply` at
`df a`, by the chain rules of `mvfderiv` and of the pullback connection (`pullback_apply_section`).
-/
lemma hessian_trivial_apply_pullback (f : C^1⟮I, M; J, N⟯) (hφ : CMDiffAt 2 φ (f x))
    {σ : Π y, ((f : M → N) *ᵖ (TangentSpace J)) y}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ (⟨y, σ y⟩ : TotalSpace E' ((f : M → N) *ᵖ (TangentSpace J)))) x)
    (a : TangentSpace I x) :
    covN.hessian (trivial J N F) φ (f x) (mfderiv I J f x a) (σ x) =
      mvfderiv I (fun y ↦ mvfderiv J φ (f y) (σ y)) x a -
        mvfderiv J φ (f x) (covN.pullback f σ x a) := by
  have hf : MDifferentiableAt I J f x := f.contMDiff.mdifferentiable (by simp) x
  -- `dφ` is linear on the fibre `(f^* TN)_x`, whose operations are those of `T_{f x} N`
  have hadd (p q : ((f : M → N) *ᵖ (TangentSpace J)) x) :
      mvfderiv J φ (f x) (p + q) = mvfderiv J φ (f x) p + mvfderiv J φ (f x) q :=
    map_add (mvfderiv J φ (f x)) p q
  have hsmul (c : ℝ) (p : ((f : M → N) *ᵖ (TangentSpace J)) x) :
      mvfderiv J φ (f x) (c • p) = c • mvfderiv J φ (f x) p :=
    map_smul (mvfderiv J φ (f x)) c p
  have hΦ : TensorialAt I E' (fun τ : Π y, ((f : M → N) *ᵖ (TangentSpace J)) y ↦
      mvfderiv I (fun y ↦ mvfderiv J φ (f y) (τ y)) x a -
        mvfderiv J φ (f x) (covN.pullback f τ x a)) x := by
    refine ⟨fun {g τ} hg hτ ↦ ?_, fun {τ τ'} hτ hτ' ↦ ?_⟩
    · have hfun : (fun y ↦ mvfderiv J φ (f y) ((g • τ) y)) =
          g • fun y ↦ mvfderiv J φ (f y) (τ y) :=
        funext fun y ↦ map_smul (mvfderiv J φ (f y)) (g y) (τ y)
      rw [hfun, mvfderiv_smul hg (hφ.mdifferentiableAt_mvfderiv_section hf hτ),
        (covN.pullback f).isCovariantDerivativeOnUniv.leibniz hτ hg]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      rw [hadd, hsmul, hsmul, smul_sub]
      abel
    · have hfun : (fun y ↦ mvfderiv J φ (f y) ((τ + τ') y)) =
          (fun y ↦ mvfderiv J φ (f y) (τ y)) + fun y ↦ mvfderiv J φ (f y) (τ' y) :=
        funext fun y ↦ map_add (mvfderiv J φ (f y)) (τ y) (τ' y)
      rw [hfun, mvfderiv_add (hφ.mdifferentiableAt_mvfderiv_section hf hτ)
          (hφ.mdifferentiableAt_mvfderiv_section hf hτ'),
        (covN.pullback f).isCovariantDerivativeOnUniv.add hτ hτ']
      rw [add_apply, add_apply, hadd]
      abel
  set V : Π z, TangentSpace J z := extend E' (show TangentSpace J (f x) from σ x)
  have hV : MDiffAt (T% V) (f x) := mdifferentiableAt_extend J E' _
  have hVx : V (f x) = σ x := extend_apply_self E' (show TangentSpace J (f x) from σ x)
  have key := hΦ.pointwise (hV.pullback_section hf) hσ hVx
  beta_reduce at key
  have hc : mvfderiv I (fun y ↦ mvfderiv J φ (f y) (V (f y))) x a =
      mvfderiv J (fun z ↦ mvfderiv J φ z (V z)) (f x) (mfderiv I J f x a) :=
    mvfderiv_comp_apply (g := fun z ↦ mvfderiv J φ z (V z)) (f := f) x
      (hφ.mdifferentiableAt_mvfderiv hV) hf a
  rw [← key, hc, covN.pullback_apply_section f hV, ← hVx, covN.hessian_trivial_apply hφ hV]
  rfl

end AlongMap

section Comp

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  (covN : CovariantDerivative J E' (TangentSpace J : N → Type _))

/-- The Hessian of a composite (Eells–Sampson): for a map `f`, `C²` at `x`, and a field `Y`,
`Hess (φ ∘ f)(a, Y x) = Hess φ (df a, df (Y x)) + dφ (D̄_a (df Y) - df (∇_a Y))`, with
`D̄ = f^* ∇̄`. The correction is `dφ` of the second covariant derivative `∇df` of `f`. -/
lemma hessian_trivial_comp_apply (f : C^1⟮I, M; J, N⟯) (hf : ContMDiffAt I J 2 f x)
    (hφ : CMDiffAt 2 φ (f x)) {Y : Π y, TangentSpace I y} (hY : MDiffAt (T% Y) x)
    (a : TangentSpace I x) :
    cov.hessian (trivial I M F) (φ ∘ f) x a (Y x) =
      covN.hessian (trivial J N F) φ (f x) (mfderiv I J f x a) (mfderiv I J f x (Y x)) +
        mvfderiv J φ (f x) (covN.pullback f (fun y ↦ mfderivAlong I J f y (Y y)) x a -
          mfderivAlong I J f x (cov Y x a)) := by
  have hφx : MDiffAt φ (f x) := hφ.mdifferentiableAt two_ne_zero
  have hfx : MDifferentiableAt I J f x := hf.mdifferentiableAt two_ne_zero
  have hsub (p q : ((f : M → N) *ᵖ (TangentSpace J)) x) :
      mvfderiv J φ (f x) (p - q) = mvfderiv J φ (f x) p - mvfderiv J φ (f x) q :=
    map_sub (mvfderiv J φ (f x)) p q
  have hev : (fun y ↦ mvfderiv I (φ ∘ f) y (Y y)) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv J φ (f y) (mfderivAlong I J f y (Y y)) := by
    have hφev : ∀ᶠ z in 𝓝 (f x), MDiffAt φ z :=
      ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hφ).mono
        fun z hz ↦ hz.mdifferentiableAt two_ne_zero
    filter_upwards [hf.continuousAt.tendsto.eventually hφev] with y hy
    exact mvfderiv_comp_apply y hy (f.contMDiff.mdifferentiable (by simp) y) (Y y)
  have hB : covN.hessian (trivial J N F) φ (f x) (mfderiv I J f x a) (mfderiv I J f x (Y x)) =
      mvfderiv I (fun y ↦ mvfderiv J φ (f y) (mfderivAlong I J f y (Y y))) x a -
        mvfderiv J φ (f x) (covN.pullback f (fun y ↦ mfderivAlong I J f y (Y y)) x a) :=
    covN.hessian_trivial_apply_pullback f hφ (hf.mdifferentiableAt_mfderiv_section hY) a
  rw [cov.hessian_trivial_apply (hφ.comp x hf) hY a, hev.mvfderiv_eq,
    mvfderiv_comp_apply x hφx hfx, hB, hsub, mfderivAlong_apply]
  abel

end Comp

end CovariantDerivative

/-!
## B. Isometric immersions
-/

namespace PseudoRiemannian.IsIsometricImmersion

open CovariantDerivative

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I 2 M] [IsManifold J 2 N]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {covN : CovariantDerivative J E' (TangentSpace J : N → Type _)}
  {ι : C^1⟮I, M; J, N⟯} {x : M}

/-- The Hessian under an isometric immersion: `Hess (φ ∘ ι)(a, b) = Hess φ (dι a, dι b) +
dφ (II(a, b))`. The Gauss formula (`pullback_mfderivAlong`) identifies the second covariant
derivative of `ι` with the shape tensor. -/
lemma hessian_comp (h : IsIsometricImmersion I J 2 ι)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hcov : cov.IsPseudoLeviCivitaConnection)
    (hφ : CMDiffAt 2 φ (ι x)) (a b : TangentSpace I x) :
    cov.hessian (trivial I M F) (φ ∘ ι) x a b =
      covN.hessian (trivial J N F) φ (ι x) (mfderiv I J ι x a) (mfderiv I J ι x b) +
        mvfderiv J φ (ι x) (h.shapeTensor covN x a b) := by
  have hY := mdifferentiableAt_extend I E b
  have hc := cov.hessian_trivial_comp_apply covN ι (h.contMDiffAt x (by simp)) hφ hY a
  have hG : covN.pullback ι (fun y ↦ mfderivAlong I J ι y (extend E b y)) x a =
      mfderivAlong I J ι x (cov (extend E b) x a) + h.shapeTensor covN x a (extend E b x) :=
    h.pullback_mfderivAlong hcovN hcov hY a
  rw [hG, add_sub_cancel_left, extend_apply_self] at hc
  exact hc

omit [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)] in
/-- A local isometry has no shape tensor: when `dim M = dim N` the differential is onto, so the
normal space `(dι T_x M)^⊥` is zero. -/
lemma shapeTensor_eq_zero_of_finrank_eq (h : IsIsometricImmersion I J 2 ι)
    (hdim : finrank ℝ E = finrank ℝ E')
    (covN : CovariantDerivative J E' (TangentSpace J : N → Type _)) (x : M) :
    h.shapeTensor covN x = 0 := by
  have hs : Function.Surjective (mfderiv I J ι x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (mfderiv I J ι x).toLinearMap)).mp (h.injective x)
  ext u v
  rw [zero_apply, zero_apply]
  refine eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_
  obtain ⟨w', rfl⟩ := hs w
  exact h.inner_shapeTensor_mfderivAlong covN x u v w'

/-- A local isometry pulls back the Hessian: `Hess (φ ∘ ι)(a, b) = Hess φ (dι a, dι b)` when
`dim M = dim N`. -/
lemma hessian_comp_of_finrank_eq (h : IsIsometricImmersion I J 2 ι)
    (hdim : finrank ℝ E = finrank ℝ E') (hcovN : covN.IsPseudoLeviCivitaConnection)
    (hcov : cov.IsPseudoLeviCivitaConnection) (hφ : CMDiffAt 2 φ (ι x)) (a b : TangentSpace I x) :
    cov.hessian (trivial I M F) (φ ∘ ι) x a b =
      covN.hessian (trivial J N F) φ (ι x) (mfderiv I J ι x a) (mfderiv I J ι x b) := by
  rw [h.hessian_comp hcovN hcov hφ, h.shapeTensor_eq_zero_of_finrank_eq hdim,
    zero_apply, zero_apply,
    show mvfderiv J φ (ι x) (0 : ((ι : M → N) *ᵖ (TangentSpace J)) x) = 0 from map_zero _,
    add_zero]

/-- A local isometry commutes with the Laplacian: `Δ (φ ∘ ι) = (Δ φ) ∘ ι` when
`dim M = dim N`, in every signature (the d'Alembertian `□` in Lorentzian signature): the metric
traces of `Hess (φ ∘ ι) = ι^* Hess φ` and `Hess φ` agree (`metricTrace_eq_of_isometry`). -/
lemma divergence_gradient_comp_of_finrank_eq (h : IsIsometricImmersion I J 2 ι)
    (hdim : finrank ℝ E = finrank ℝ E') (hcovN : covN.IsPseudoLeviCivitaConnection)
    (hcov : cov.IsPseudoLeviCivitaConnection) {φ : N → ℝ} (hφ : CMDiffAt 2 φ (ι x)) :
    cov.divergence (gradient I (φ ∘ ι)) x = covN.divergence (gradient J φ) (ι x) := by
  rw [hcov.isPseudoMetricCompatible.divergence_gradient_eq_trace_hessian
    (hφ.comp x (h.contMDiffAt x (by simp))),
    hcovN.isPseudoMetricCompatible.divergence_gradient_eq_trace_hessian hφ]
  exact metricTrace_eq_of_isometry (mfderiv I J ι x).toLinearMap (h.inner_mfderiv x)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (mfderiv I J ι x).toLinearMap)).mp (h.injective x))
    (h := covN.hessian (trivial J N ℝ) φ (ι x))
    (k := cov.hessian (trivial I M ℝ) (φ ∘ ι) x) (h.hessian_comp_of_finrank_eq hdim hcovN hcov hφ)

/-- The intrinsic Laplacian commutes with an isometric immersion of equal dimension. -/
lemma laplacian_comp_of_finrank_eq (h : IsIsometricImmersion I J 2 ι)
    (hdim : finrank ℝ E = finrank ℝ E') {φ : N → ℝ} (hφ : CMDiffAt 2 φ (ι x)) :
    laplacian I (φ ∘ ι) x = laplacian J φ (ι x) :=
  h.divergence_gradient_comp_of_finrank_eq hdim
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection J)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) hφ

end PseudoRiemannian.IsIsometricImmersion

/-!
## C. Local isometric charts
-/

namespace PseudoRiemannian.IsIsometricImmersion

open TopologicalSpace TopologicalSpace.Opens CovariantDerivative

variable [FiniteDimensional ℝ E'] [IsManifold J 2 N]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]
  {covN : CovariantDerivative J E' (TangentSpace J : N → Type _)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Opens V} [∀ x : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x)]
  [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) 1 V (TangentSpace 𝓘(ℝ, V) : U → Type _)]
  {cov : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : U → Type _)}
  {g : V → V →L[ℝ] V →L[ℝ] ℝ} {ι : C^1⟮𝓘(ℝ, V), U; J, N⟯}

/-- The Hessian in a local isometric chart: if `ι : U → N` is a local isometry from an open
subset of a vector space whose metric reads `g` in the inclusion chart, and `φ ∘ ι = Φ` on `U`, then
`Hess φ (dι u, dι w) = D²Φ(u, w) - DΦ(Γ(u, w))` with the Christoffel symbols `Γ` of `g`. -/
lemma hessian_coord_opens
    (hg : ∀ (x : U) (u v : TangentSpace 𝓘(ℝ, V) x),
      pseudoInner ℝ u v = g x (tangentSpaceCastModel 𝓘(ℝ, V) x u) (tangentSpaceCastModel 𝓘(ℝ,
        V) x v))
    (h : IsIsometricImmersion 𝓘(ℝ, V) J ∞ ι) (hdim : finrank ℝ V = finrank ℝ E')
    (hcovN : covN.IsPseudoLeviCivitaConnection)
    (hcov : cov.IsPseudoLeviCivitaConnection) {Φ : V → F}
    (hΦ : φ ∘ ι = Φ ∘ Subtype.val) {x : U} (hφ : CMDiffAt 2 φ (ι x)) (u w : V) :
    covN.hessian (trivial J N F) φ (ι x)
        (mfderiv 𝓘(ℝ, V) J ι x ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u))
        (mfderiv 𝓘(ℝ, V) J ι x ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm w)) =
      fderiv ℝ (fderiv ℝ Φ) x u w - fderiv ℝ Φ x (christoffel g x u w) := by
  have hΦx : ContDiffAt ℝ 2 Φ x := by
    have hc : CMDiffAt 2 (Φ ∘ (Subtype.val : U → V)) x := by
      rw [← hΦ]
      exact hφ.comp x (h.contMDiffAt x (by simp))
    exact contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp hc)
  rw [← (h.of_le (by simp)).hessian_comp_of_finrank_eq hdim hcovN hcov hφ, hΦ]
  exact hcov.hessian_coord_opens hg hΦx u w

end PseudoRiemannian.IsIsometricImmersion

/-!
## D. Local isometries
-/

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

open VectorField PseudoRiemannian

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I 2 M] [IsManifold J 2 N]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {covN : CovariantDerivative J E' (TangentSpace J : N → Type _)}
  {f : M → N} {x : M} {n : ℕ∞ω}

omit [IsManifold I 2 M] [IsManifold J 2 N]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)] in
/-- A map whose differential preserves the metric near `x`, between manifolds of the same
dimension, has invertible differential near `x`. -/
lemma eventually_isInvertible_mfderiv (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, IsIsometricAt I J f y) :
    ∀ᶠ y in 𝓝 x, (mfderiv I J f y).IsInvertible :=
  hiso.mono fun _ hy ↦ hy.isInvertible_mfderiv hdim

/-- Levi-Civita connections are natural under local isometries (O'Neill, Proposition 3.59 and
its local form): for a `C²` local isometry `f` at `x`, and fields `X`, `Y` near `x` that are
`f`-related to fields `X'`, `Y'` near `f x`,
`df (∇_X Y) = ∇'_{X'} Y'` at `x`. Both sides are read through the Koszul formula, whose terms are
natural: the pairings by the isometry, their derivatives by the chain rule, and the brackets by
the bracket of related fields
(`VectorField.mfderiv_apply_mlieBracket_of_related_of_mdifferentiableAt`); the third field is the
pullback `mpullback f Z'` of an arbitrary field of `N`. -/
lemma mfderiv_apply_eq_of_related (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hf : IsLocalIsometryAt I J n f x) (hn : 2 ≤ n)
    {X Y : Π y : M, TangentSpace I y} {X' Y' : Π z : N, TangentSpace J z}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hX' : MDiffAt (T% X') (f x))
    (hY' : MDiffAt (T% Y') (f x)) (hXX' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (X y) = X' (f y))
    (hYY' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (Y y) = Y' (f y)) :
    mfderiv I J f x (cov Y x (X x)) = covN Y' (f x) (X' (f x)) := by
  have hn1 : n ≠ 0 := (lt_of_lt_of_le (by norm_num) hn).ne'
  have hfd : MDiffAt f x := hf.mdifferentiableAt hn1
  have hiso := hf.eventually_isIsometricAt
  have hinv := hf.eventually_isInvertible_mfderiv
  have hn2 : minSmoothness ℝ 2 ≤ n := by simpa using hn
  -- the pairing of a related triple, its derivative, and its brackets are natural
  have hpair {A B : Π y : M, TangentSpace I y} {A' B' : Π z : N, TangentSpace J z}
      (hAA' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (A y) = A' (f y))
      (hBB' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (B y) = B' (f y)) :
      (fun y ↦ pseudoInner ℝ (A y) (B y)) =ᶠ[𝓝 x] (fun z ↦ pseudoInner ℝ (A' z) (B' z)) ∘ f := by
    filter_upwards [hiso, hAA', hBB'] with y h1 h2 h3
    rw [Function.comp_apply, ← h2, ← h3, h1 _ _]
  have hderiv {A B C : Π y : M, TangentSpace I y} {A' B' C' : Π z : N, TangentSpace J z}
      (hA' : MDiffAt (T% A') (f x)) (hB' : MDiffAt (T% B') (f x))
      (hAA' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (A y) = A' (f y))
      (hBB' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (B y) = B' (f y))
      (hCC' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (C y) = C' (f y)) :
      mvfderiv I (fun y ↦ pseudoInner ℝ (A y) (B y)) x (C x) =
        mvfderiv J (fun z ↦ pseudoInner ℝ (A' z) (B' z)) (f x) (C' (f x)) := by
    rw [(hpair hAA' hBB').mvfderiv_eq,
      mvfderiv_comp_apply x (MDifferentiableAt.pseudoInner_bundle hA' hB') hfd, hCC'.self_of_nhds]
  have hbracket {A B C : Π y : M, TangentSpace I y} {A' B' C' : Π z : N, TangentSpace J z}
      (hB : MDiffAt (T% B) x) (hC : MDiffAt (T% C) x) (hB' : MDiffAt (T% B') (f x))
      (hC' : MDiffAt (T% C') (f x))
      (hAA' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (A y) = A' (f y))
      (hBB' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (B y) = B' (f y))
      (hCC' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (C y) = C' (f y)) :
      pseudoInner ℝ (A x) (mlieBracket I B C x) =
        pseudoInner ℝ (A' (f x)) (mlieBracket J B' C' (f x)) := by
    rw [← hiso.self_of_nhds _ _, hAA'.self_of_nhds,
      mfderiv_apply_mlieBracket_of_related_of_mdifferentiableAt hf.contMDiffAt hn2 hB hC hB' hC'
        hBB' hCC']
  -- test against an arbitrary vector `z'`, the value of a field `Z'` related to `mpullback f Z'`
  refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun z' ↦ ?_)
  set Z' : Π z : N, TangentSpace J z := extend E' z' with hZ'def
  have hZ' : MDiffAt (T% Z') (f x) := mdifferentiableAt_extend J E' z'
  set Z : Π y : M, TangentSpace I y := mpullback I J f Z' with hZdef
  have hZ : MDiffAt (T% Z) x := hZ'.mpullback_vectorField hf.contMDiffAt hinv.self_of_nhds hn
  have hZZ' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (Z y) = Z' (f y) :=
    hinv.mono fun y hy ↦ by rw [hZdef, mpullback_apply, hy.self_apply_inverse]
  have hz' : Z' (f x) = z' := extend_apply_self E' z'
  have h1 := hcov.apply_eq (I := I) hX hY hZ
  have h2 := hcovN.apply_eq (I := J) hX' hY' hZ'
  beta_reduce at h1 h2
  have e1 : pseudoInner ℝ (mfderiv I J f x (cov Y x (X x))) (Z' (f x)) =
      pseudoInner ℝ (cov Y x (X x)) (Z x) := by
    rw [← hZZ'.self_of_nhds, hiso.self_of_nhds _ _]
  rw [pseudoInner_sub_left, ← hz', e1, h2, h1, hderiv hY' hZ' hYY' hZZ' hXX',
    hderiv hZ' hX' hZZ' hXX' hYY', hderiv hX' hY' hXX' hYY' hZZ',
    hbracket hX hZ hX' hZ' hYY' hXX' hZZ', hbracket hY hX hY' hX' hZZ' hYY' hXX',
    hbracket hZ hY hZ' hY' hXX' hZZ' hYY', sub_self]

/-- **Naturality of the Levi-Civita connection** (O'Neill, Proposition 3.59, local form): for a
`C^n` local isometry `f` at `x`, `2 ≤ n`, and a field `Y` that is `f`-related near `x` to a field
`Y'` differentiable at `f x`, `df (∇_v Y) = ∇'_{df v} Y'`. No differentiability of `Y` is assumed:
near `x`, `Y` is the pullback `mpullback f Y'`, which is differentiable. -/
lemma _root_.PseudoRiemannian.IsLocalIsometryAt.mfderiv_cov_apply
    (hcov : cov.IsPseudoLeviCivitaConnection) (hcovN : covN.IsPseudoLeviCivitaConnection)
    (hf : IsLocalIsometryAt I J n f x) (hn : 2 ≤ n)
    {Y : Π y : M, TangentSpace I y} {Y' : Π z : N, TangentSpace J z}
    (hY' : MDiffAt (T% Y') (f x)) (hYY' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (Y y) = Y' (f y))
    (v : TangentSpace I x) :
    mfderiv I J f x (cov Y x v) = covN Y' (f x) (mfderiv I J f x v) := by
  have hinv := hf.eventually_isInvertible_mfderiv
  have hYeq : ∀ᶠ y in 𝓝 x, Y y = mpullback I J f Y' y := by
    filter_upwards [hinv, hYY'] with y h1 h2
    rw [mpullback_apply, ← h2, h1.inverse_apply_self]
  have hY : MDiffAt (T% Y) x :=
    (hY'.mpullback_vectorField hf.contMDiffAt hinv.self_of_nhds hn).congr_of_eventuallyEq
      (hYeq.mono fun y hy ↦ by simp only [hy])
  set X' : Π z : N, TangentSpace J z :=
    extend E' (mfderiv I J f x v : TangentSpace J (f x)) with hX'def
  have hX' : MDiffAt (T% X') (f x) := mdifferentiableAt_extend J E' _
  have hXX' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (mpullback I J f X' y) = X' (f y) :=
    hinv.mono fun y hy ↦ by rw [mpullback_apply, hy.self_apply_inverse]
  have h := mfderiv_apply_eq_of_related hcov hcovN hf hn
    (hX'.mpullback_vectorField hf.contMDiffAt hinv.self_of_nhds hn) hY hX' hY' hXX' hYY'
  rwa [mpullback_apply, hX'def, extend_apply_self, hinv.self_of_nhds.inverse_apply_self] at h

/-- A local isometry pulls back the Hessian: for a `C²` local isometry `f` at `x`,
`Hess (φ ∘ f)(a, b) = Hess φ (df a, df b)` at `x`, in every signature. This is the local form of
`PseudoRiemannian.IsIsometricImmersion.hessian_comp_of_finrank_eq`: `b` is the value of the
pullback `mpullback f Y'` of a field `Y'` of `N`, and the connections are natural
(`mfderiv_apply_eq_of_related`). -/
lemma hessian_comp_of_isometry (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hf : IsLocalIsometryAt I J n f x) (hn : 2 ≤ n)
    (hφ : CMDiffAt 2 φ (f x)) (a b : TangentSpace I x) :
    cov.hessian (trivial I M F) (φ ∘ f) x a b =
      covN.hessian (trivial J N F) φ (f x) (mfderiv I J f x a) (mfderiv I J f x b) := by
  have hn1 : n ≠ 0 := (lt_of_lt_of_le (by norm_num) hn).ne'
  have hf2 : ContMDiffAt I J 2 f x := hf.contMDiffAt.of_le hn
  have hfd : MDiffAt f x := hf.mdifferentiableAt hn1
  have hinv := hf.eventually_isInvertible_mfderiv
  -- `a` and `b` as values of pullbacks of fields of `N`
  set X' : Π z : N, TangentSpace J z := extend E' (show TangentSpace J (f x) from
    mfderiv I J f x a) with hX'def
  set Y' : Π z : N, TangentSpace J z := extend E' (show TangentSpace J (f x) from
    mfderiv I J f x b) with hY'def
  have hX' : MDiffAt (T% X') (f x) := mdifferentiableAt_extend J E' _
  have hY' : MDiffAt (T% Y') (f x) := mdifferentiableAt_extend J E' _
  set X : Π y : M, TangentSpace I y := mpullback I J f X' with hXdef
  set Y : Π y : M, TangentSpace I y := mpullback I J f Y' with hYdef
  have hX : MDiffAt (T% X) x := hX'.mpullback_vectorField hf.contMDiffAt hinv.self_of_nhds hn
  have hY : MDiffAt (T% Y) x := hY'.mpullback_vectorField hf.contMDiffAt hinv.self_of_nhds hn
  have hXX' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (X y) = X' (f y) :=
    hinv.mono fun y hy ↦ by rw [hXdef, mpullback_apply, hy.self_apply_inverse]
  have hYY' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (Y y) = Y' (f y) :=
    hinv.mono fun y hy ↦ by rw [hYdef, mpullback_apply, hy.self_apply_inverse]
  have hXx : X x = a := by
    rw [hXdef, mpullback_apply, hX'def, extend_apply_self, hinv.self_of_nhds.inverse_apply_self]
  have hYx : Y x = b := by
    rw [hYdef, mpullback_apply, hY'def, extend_apply_self, hinv.self_of_nhds.inverse_apply_self]
  have hX'x : X' (f x) = mfderiv I J f x a := extend_apply_self E' _
  have hY'x : Y' (f x) = mfderiv I J f x b := extend_apply_self E' _
  -- the derivative of `y ↦ d(φ ∘ f)(Y y)` is that of `z ↦ dφ(Y' z)` along `df`
  have hφev : ∀ᶠ z in 𝓝 (f x), MDiffAt φ z :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hφ).mono
      fun z hz ↦ hz.mdifferentiableAt two_ne_zero
  have hfev : ∀ᶠ y in 𝓝 x, MDiffAt f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hf2).mono
      fun y hy ↦ hy.mdifferentiableAt two_ne_zero
  have hev : (fun y ↦ mvfderiv I (φ ∘ f) y (Y y)) =ᶠ[𝓝 x]
      (fun z ↦ mvfderiv J φ z (Y' z)) ∘ f := by
    filter_upwards [hf.continuousAt.tendsto.eventually hφev, hfev, hYY'] with y h1 h2 h3
    rw [Function.comp_apply, mvfderiv_comp_apply y h1 h2, h3]
  have h1 := cov.hessian_trivial_apply (hφ.comp x hf2) hY a
  have h2 := covN.hessian_trivial_apply hφ hY' (mfderiv I J f x a)
  rw [hYx] at h1
  rw [hY'x] at h2
  rw [h1, h2, hev.mvfderiv_eq, mvfderiv_comp_apply x (hφ.mdifferentiableAt_mvfderiv hY') hfd,
    mvfderiv_comp_apply x (hφ.mdifferentiableAt two_ne_zero) hfd, ← hXx,
    mfderiv_apply_eq_of_related hcov hcovN hf hn hX hY hX' hY' hXX' hYY', hX'x,
    hXx]

/-- A local isometry commutes with the Laplacian: for a `C²` local isometry `f` at `x`,
`Δ (φ ∘ f) = (Δ φ) ∘ f` at `x`, in every signature (`□` in Lorentzian signature): the metric traces
of `Hess (φ ∘ f) = f^* Hess φ` (`hessian_comp_of_isometry`) and `Hess φ` agree. -/
lemma divergence_gradient_comp_of_isometry (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hf : IsLocalIsometryAt I J n f x) (hn : 2 ≤ n)
    {φ : N → ℝ} (hφ : CMDiffAt 2 φ (f x)) :
    cov.divergence (gradient I (φ ∘ f)) x = covN.divergence (gradient J φ) (f x) := by
  rw [hcov.isPseudoMetricCompatible.divergence_gradient_eq_trace_hessian
      (hφ.comp x (hf.contMDiffAt.of_le hn)),
    hcovN.isPseudoMetricCompatible.divergence_gradient_eq_trace_hessian hφ]
  exact metricTrace_eq_of_isometry (mfderiv I J f x).toLinearMap hf.isIsometricAt
    hf.isInvertible_mfderiv.surjective
    (h := covN.hessian (trivial J N ℝ) φ (f x)) (k := cov.hessian (trivial I M ℝ) (φ ∘ f) x)
    (hessian_comp_of_isometry hcov hcovN hf hn hφ)

/-- An isometric partial diffeomorphism pulls back the Hessian: for a `C^n` partial
diffeomorphism `Ψ`, `2 ≤ n`, whose differential preserves the metric on its source,
`Hess (φ ∘ Ψ)(a, b) = Hess φ (dΨ a, dΨ b)` at every point of the source
(`hessian_comp_of_isometry`). -/
lemma hessian_comp_partialDiffeomorph (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection) {Ψ : PartialDiffeomorph I J M N n} (hn : 2 ≤ n)
    (hΨ : ∀ y ∈ Ψ.source, IsIsometricAt I J Ψ y)
    (hx : x ∈ Ψ.source) (hφ : CMDiffAt 2 φ (Ψ x)) (a b : TangentSpace I x) :
    cov.hessian (trivial I M F) (φ ∘ Ψ) x a b =
      covN.hessian (trivial J N F) φ (Ψ x) (mfderiv I J Ψ x a) (mfderiv I J Ψ x b) :=
  hessian_comp_of_isometry hcov hcovN
    (Ψ.isLocalIsometryAt (lt_of_lt_of_le (by norm_num) hn).ne' hΨ hx) hn hφ a b

/-- An isometric partial diffeomorphism commutes with the Laplacian on its source
(`divergence_gradient_comp_of_isometry`). -/
lemma divergence_gradient_comp_partialDiffeomorph (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection) {Ψ : PartialDiffeomorph I J M N n} (hn : 2 ≤ n)
    (hΨ : ∀ y ∈ Ψ.source, IsIsometricAt I J Ψ y)
    (hx : x ∈ Ψ.source) {φ : N → ℝ} (hφ : CMDiffAt 2 φ (Ψ x)) :
    cov.divergence (gradient I (φ ∘ Ψ)) x = covN.divergence (gradient J φ) (Ψ x) :=
  divergence_gradient_comp_of_isometry hcov hcovN
    (Ψ.isLocalIsometryAt (lt_of_lt_of_le (by norm_num) hn).ne' hΨ hx) hn hφ

end CovariantDerivative.IsPseudoLeviCivitaConnection

namespace PseudoRiemannian

open CovariantDerivative

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I 2 M] [IsManifold J 2 N]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]
  {f : M → N} {x : M} {n : ℕ∞ω}

/-- A local isometry commutes with the intrinsic Laplacian on twice differentiable germs. -/
lemma IsLocalIsometryAt.laplacian_comp (hf : IsLocalIsometryAt I J n f x) (hn : 2 ≤ n)
    {φ : N → ℝ} (hφ : CMDiffAt 2 φ (f x)) :
    laplacian I (φ ∘ f) x = laplacian J φ (f x) :=
  (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I
    ).divergence_gradient_comp_of_isometry
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection J) hf hn hφ

/-- On its source, an isometric partial diffeomorphism intertwines the metric Laplacians. -/
lemma laplacian_comp_partialDiffeomorph {Ψ : PartialDiffeomorph I J M N n} (hn : 2 ≤ n)
    (hΨ : ∀ y ∈ Ψ.source, IsIsometricAt I J Ψ y)
    (hx : x ∈ Ψ.source) {φ : N → ℝ} (hφ : CMDiffAt 2 φ (Ψ x)) :
    laplacian I (φ ∘ Ψ) x = laplacian J φ (Ψ x) :=
  (Ψ.isLocalIsometryAt (lt_of_lt_of_le (by norm_num) hn).ne' hΨ hx).laplacian_comp hn hφ

end PseudoRiemannian
