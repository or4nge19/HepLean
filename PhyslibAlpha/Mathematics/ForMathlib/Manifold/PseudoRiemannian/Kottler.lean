/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.OpenSubset
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.Mass

/-!
# Static vacua: Schwarzschild, Kottler, Tangherlini and topological black holes

Let `U ⊆ {r > 0}` be an open set of the `(t, r)`-plane carrying the static metric
`-f(r) dt² + dr² / f(r)`, and `F` an Einstein manifold of dimension `n + 1` with
`Ric^F = n k g_F`.

## i. Overview

We prove that every warped product of `U` and `F` with warping function `r`
solves the vacuum equation `G + Λ g = 0` when `f` is the Tangherlini lapse
`f(r) = k - 2m / rⁿ - 2Λ r² / ((n + 1)(n + 2))`. In dimension four (`n = 1`) this is the Kottler
lapse `f(r) = k - 2m / r - Λ r² / 3`: Schwarzschild–de Sitter for `Λ > 0`, Schwarzschild for
`Λ = 0` and Schwarzschild–anti-de Sitter for `Λ < 0`, with spherical, planar or hyperbolic
fibre for `k = 1, 0, -1`. For `n = 0`, a circular spacelike fibre and `Λ < 0` give the
nonrotating BTZ form. Conversely, on a connected base in reciprocal diagonal gauge,
the vacuum equation forces the Einstein condition of the fibre and the displayed profile,
even when the coefficient initially depends on time.
We assume the gauge and do not construct coordinates.

**Implementation notes**

The proof evaluates the reduction of the vacuum equation over a two-dimensional base
(`IsWarpedProduct.einsteinTensor_add_smul_eq_zero_iff_of_finrank_eq_two`) on the static base,
where the radial coordinate is concircular and `scal = -f''`
(`IsPseudoLeviCivitaConnection.scalarCurvature_of_static_opens`). The hypotheses force `f ≠ 0` on
`U` (`ne_zero_of_static_opens`), so for a lapse that vanishes identically only `U = ∅` qualifies.

## ii. Key results

* `PseudoRiemannian.gradient_snd_of_static_opens`, `inner_gradient_snd_of_static_opens`: on the
  static base the radial coordinate has gradient `f ∂_r`, of square `f`.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.hessian_snd_of_static_opens`:
  `H^r = (f' / 2) g`; `divergence_gradient_snd_of_static_opens`: `Δr = f'`.
* `PseudoRiemannian.IsWarpedProduct.satisfiesEinstein_of_tangherlini`: the static black hole with
  an Einstein horizon solves the vacuum equation with cosmological constant `Λ`, in every
  dimension `n + 3 ≥ 3`.
* `PseudoRiemannian.IsWarpedProduct.satisfiesEinstein_iff_existsUnique_tangherlini` classifies
  vacuum metrics in reciprocal diagonal gauge using the intrinsic mass first integral.
* `PseudoRiemannian.IsWarpedProduct.satisfiesEinstein_of_kottler`: the four-dimensional case.
* `PseudoRiemannian.exists_kottler_ne_zero_iff`: the Kottler lapse vanishes identically on
  `r > 0` only for `k = m = Λ = 0`.

## iii. Table of contents

- A. The radial coordinate of the static base
- B. The Kottler lapse
- C. The Kottler spacetime

## iv. References

* Friedrich Kottler, *Über die physikalischen Grundlagen der Einsteinschen Gravitationstheorie*,
  Annalen der Physik 361 (1918) 401–462.
* Frank R. Tangherlini, *Schwarzschild field in n dimensions and the dimensionality of space
  problem*, Il Nuovo Cimento 27 (1963) 636–651.
* Danny Birmingham, *Topological black holes in anti-de Sitter space*, Classical and Quantum
  Gravity 16 (1999) 1197–1205.
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definition 13.2 (Schwarzschild spacetime as a warped product).
-/

open NormedSpace PseudoInnerProductSpace ContinuousLinearMap CovariantDerivative PseudoRiemannian
  TopologicalSpace TopologicalSpace.Opens Module
open scoped Manifold ContDiff Topology

/-!
## A. The radial coordinate of the static base
-/

section StaticBase

variable {U : Opens (ℝ × ℝ)} [∀ p : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)]
  {g : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} {f : ℝ → ℝ}
  (hg : ∀ (p : U) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p), pseudoInner ℝ u v =
    g p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v))
  (hgs : ∀ p ∈ U, ∀ u v : ℝ × ℝ, g p u v = -(f p.2 * (u.1 * v.1)) + u.2 * v.2 / f p.2)

include hg hgs

namespace PseudoRiemannian

public section

omit hgs in
/-- Reading the radial gradient uses only the reciprocal diagonal form at one point.
The coefficient may depend on both coordinates. -/
lemma gradient_snd_of_reciprocal (p : U) {a : ℝ}
    (ha : ∀ u v : ℝ × ℝ, g p u v = -(a * (u.1 * v.1)) + u.2 * v.2 / a) :
    gradient 𝓘(ℝ, ℝ × ℝ) (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) p =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p).symm (0, a) := by
  have h0 := ne_zero_of_reciprocal hg p ha
  rw [gradient_eq_iff]
  intro w
  rw [hg, mvfderiv_comp_val, ContinuousLinearEquiv.apply_symm_apply, ha, fderiv_snd]
  simp only [mul_zero, zero_mul, neg_zero, zero_add, coe_snd']
  field_simp

/-- The gradient of the radial coordinate of `-f(r) dt² + dr² / f(r)` is `f ∂_r`. -/
lemma gradient_snd_of_static_opens (p : U) :
    gradient 𝓘(ℝ, ℝ × ℝ) (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) p =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p).symm (0, f p.1.2) :=
  gradient_snd_of_reciprocal hg p (hgs p p.2)

/-- The radial coordinate has gradient square `f`: `⟪grad r, grad r⟫ = f(r)`. -/
lemma inner_gradient_snd_of_static_opens (p : U) :
    pseudoInner ℝ (gradient 𝓘(ℝ, ℝ × ℝ) (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) p)
        (gradient 𝓘(ℝ, ℝ × ℝ) (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) p) = f p.1.2 := by
  rw [inner_gradient_left, gradient_snd_of_static_opens hg hgs, mvfderiv_comp_val,
    ContinuousLinearEquiv.apply_symm_apply, fderiv_snd]
  rfl

end

end PseudoRiemannian

variable (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f p.2)
  [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
    (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)]
  {cov : CovariantDerivative 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)}

include hf

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

public section

/-- The radial coordinate of `-f(r) dt² + dr² / f(r)` is concircular: `H^r = (f' / 2) g`. -/
lemma hessian_snd_of_static_opens (hcov : cov.IsPseudoLeviCivitaConnection) (p : U) :
    (cov.hessian (trivial 𝓘(ℝ, ℝ × ℝ) U ℝ) (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) p :
        TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ) =
      (deriv f p.1.2 / 2) • PseudoInnerProductSpace.pseudoInnerSL := by
  have h0 (q : ℝ × ℝ) (hq : q ∈ U) : f q.2 ≠ 0 := ne_zero_of_static_opens hg hgs ⟨q, hq⟩
  have hd : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) = fun _ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun _ ↦ fderiv_snd
  ext u w
  have h := hcov.hessian_coord_opens hg (φ := Prod.snd) (x := p) contDiffAt_snd
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p w)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  have hi : (PseudoInnerProductSpace.pseudoInnerSL : TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ) u w = pseudoInner ℝ u w := pseudoInnerSL_apply u w
  simp only [smul_apply, smul_eq_mul, hi]
  rw [h, christoffel_of_static hgs U.isOpen hf h0 p.2, hd, fderiv_const_apply, hg, hgs p p.2]
  simp only [zero_apply, coe_snd', zero_sub]
  field_simp
  ring

/-- The Laplacian of the radial coordinate of `-f(r) dt² + dr² / f(r)` is `Δr = f'`. -/
lemma divergence_gradient_snd_of_static_opens (hcov : cov.IsPseudoLeviCivitaConnection) (p : U) :
    cov.divergence (gradient 𝓘(ℝ, ℝ × ℝ) (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ))) p
      = deriv f p.1.2 := by
  have hr : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 2 (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) p :=
    contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)
  rw [hcov.isPseudoMetricCompatible.divergence_gradient_eq_trace_hessian hr]
  change PseudoInnerProductSpace.metricTrace (cov.hessian (trivial 𝓘(ℝ, ℝ × ℝ) U ℝ)
    (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ) = _
  rw [hcov.hessian_snd_of_static_opens hg hgs hf p, PseudoInnerProductSpace.metricTrace_smul,
    PseudoInnerProductSpace.metricTrace_pseudoInnerSL,
    show finrank ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p) = 2 from
      (by simp [Module.finrank_prod] : finrank ℝ (ℝ × ℝ) = 2)]
  push_cast
  ring

end

end CovariantDerivative.IsPseudoLeviCivitaConnection

end StaticBase

/-!
## B. The Kottler lapse
-/

namespace PseudoRiemannian

public section

/-- The Kottler lapse `F(r) = k - 2m / r - Λ r² / 3` vanishes on all of `r > 0` only for
`k = m = Λ = 0`: its values at `r = 1, 2, 3` are three independent linear forms in `(k, m, Λ)`.
So the region `{r > 0, F(r) ≠ 0}` of `IsWarpedProduct.satisfiesEinstein_of_kottler` is nonempty
for all other parameters. -/
lemma exists_kottler_ne_zero_iff {k m Λ : ℝ} :
    (∃ r, 0 < r ∧ k - 2 * m / r - Λ * r ^ 2 / 3 ≠ 0) ↔ ¬(k = 0 ∧ m = 0 ∧ Λ = 0) := by
  refine ⟨fun ⟨r, _, hr⟩ ⟨hk, hm, hΛ⟩ ↦ hr (by simp [hk, hm, hΛ]), fun h ↦ ?_⟩
  by_contra! hF
  have h1 := hF 1 (by norm_num)
  have h2 := hF 2 (by norm_num)
  have h3 := hF 3 (by norm_num)
  norm_num at h1 h2 h3
  exact h ⟨by linarith, by linarith, by linarith⟩

end

end PseudoRiemannian

/-!
## C. The Kottler spacetime
-/

section Kottler

variable {U : Opens (ℝ × ℝ)} [∀ p : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)]
  [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
    (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [T2Space F] [IsManifold IF 2 F]
  [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffVectorBundle 2 ((ℝ × ℝ) × EF)
    (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod IF) : U × F → Type _) (𝓘(ℝ, ℝ × ℝ).prod IF)]
  [∀ q : F, PseudoInnerProductSpace ℝ (TangentSpace IF q)]
  [∀ x : U × F, PseudoInnerProductSpace ℝ (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod IF) x)]
  [IsContMDiffPseudoRiemannianBundle IF 1 EF (TangentSpace IF : F → Type _)]
  [IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ × ℝ).prod IF) 1 ((ℝ × ℝ) × EF)
    (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod IF) : U × F → Type _)]
  [ContMDiffCovariantDerivative (CovariantDerivative.pseudoLeviCivitaConnection
    (𝓘(ℝ, ℝ × ℝ).prod IF) (U × F)) 1]
  {covB : CovariantDerivative 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)}
  [ContMDiffCovariantDerivative covB 1]
  {g : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} {κ : ℝ}

namespace PseudoRiemannian.IsWarpedProduct

public section

/-- The static black holes of general relativity are vacua with cosmological constant `Λ`, in
every spacetime dimension `n + 3 ≥ 3`: every warped product, warped by `r`, of an open
`U ⊆ {r > 0}` carrying the static metric `-f(r) dt² + dr² / f(r)` with an Einstein manifold `F`
of dimension `n + 1`, `Ric^F = n k g_F`, where `f(r) = k - 2m / rⁿ - 2Λ r² / ((n + 1)(n + 2))`,
solves Einstein's vacuum equation `G + Λ g = 0` (`PseudoRiemannian.SatisfiesEinstein`). For the
unit sphere (`k = 1`) this gives the Schwarzschild–Tangherlini metric with cosmological constant.
Flat and hyperbolic Einstein fibres are allowed. For `n = 0` the fibre is one-dimensional and
Ricci-flat for every `k`. The lapse `f(r) = (k - 2m) - Λ r²` gives the nonrotating BTZ form for
`Λ < 0` and a circular spacelike fibre. The hypotheses force `f ≠ 0` on `U`
(`ne_zero_of_static_opens`), so an identically zero lapse requires `U = ∅`. -/
lemma satisfiesEinstein_of_tangherlini {n : ℕ} {m k Λ : ℝ}
    (hg : ∀ (p : U) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p), pseudoInner ℝ u v =
      g p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v))
    (hgs : ∀ p ∈ U, ∀ u v : ℝ × ℝ, g p u v =
      -((k - 2 * m / p.2 ^ n - 2 * Λ * p.2 ^ 2 / ((n + 1) * (n + 2))) * (u.1 * v.1)) +
        u.2 * v.2 / (k - 2 * m / p.2 ^ n - 2 * Λ * p.2 ^ 2 / ((n + 1) * (n + 2))))
    (hW : IsWarpedProduct 𝓘(ℝ, ℝ × ℝ) IF F (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)))
    (hd : finrank ℝ EF = n + 1)
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) U) 1]
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IF F) 1]
    (hF : IsEinstein IF F (n * k)) :
    SatisfiesEinstein (𝓘(ℝ, ℝ × ℝ).prod IF) (U × F) Λ κ 0 := by
  have hcovB :=
    CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := U) 𝓘(ℝ, ℝ × ℝ)
  have hcovF :=
    CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := F) IF
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  let L : ℝ → ℝ := fun r ↦ k - 2 * m / r ^ n - 2 * Λ * r ^ 2 / ((n + 1) * (n + 2))
  have hgs' : ∀ p ∈ U, ∀ u v : ℝ × ℝ, g p u v = -(L p.2 * (u.1 * v.1)) + u.2 * v.2 / L p.2 :=
    hgs
  have hpos (q : ℝ × ℝ) (hq : q ∈ U) : 0 < q.2 := hW.pos ⟨q, hq⟩
  have hc (r : ℝ) (hr : r ≠ 0) : ContDiffAt ℝ 2 L r := by
    have hp (j : ℕ) : ContDiffAt ℝ 2 (fun r : ℝ ↦ r ^ j) r := contDiffAt_id.pow j
    exact (contDiffAt_const.sub (contDiffAt_const.div (hp n) (pow_ne_zero n hr))).sub
      ((contDiffAt_const.mul (hp 2)).div_const _)
  have he (r : ℝ) (hr : r ≠ 0) :
      r * deriv L r + n * L r = n * k - 2 * Λ / (n + 1) * r ^ 2 := by
    have hm : (fun s ↦ tangherliniMass n k Λ s (L s)) =ᶠ[𝓝 r] fun _ ↦ m := by
      filter_upwards [isOpen_ne.mem_nhds hr] with s hs
      exact (tangherliniMass_eq_iff hs).mpr rfl
    exact (radial_eq_iff_deriv_tangherliniMass hr ((hc r hr).differentiableAt two_ne_zero)
      n k Λ).mpr (hm.deriv_eq.trans (deriv_const r m))
  have hL1 (r : ℝ) (hr : r ≠ 0) :
      deriv L r = (n * k - 2 * Λ / (n + 1) * r ^ 2 - n * L r) / r :=
    (eq_div_iff hr).mpr (by linarith only [he r hr])
  have hL2 (r : ℝ) (hr : r ≠ 0) :
      deriv (deriv L) r = (-(2 * (2 * Λ / (n + 1)) * r) - (n + 1) * deriv L r) / r := by
    have hd := angular_eq_of_radial ((hc r hr).differentiableAt two_ne_zero)
      ((hc r hr).derivWithin (m := 1) (by norm_num)).differentiableAt_one
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hr) he)
    exact (eq_div_iff hr).mpr (by linarith only [hd])
  have hLC (q : ℝ × ℝ) (hq : q ∈ U) : ContDiffAt ℝ 2 L q.2 := hc _ (hpos q hq).ne'
  have h0 (q : ℝ × ℝ) (hq : q ∈ U) : L q.2 ≠ 0 := ne_zero_of_static_opens hg hgs' ⟨q, hq⟩
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 2 (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) :=
    (isContMDiffPseudoRiemannianBundle_iff_contDiffOn hg).mpr (contDiffOn_of_static hgs' hLC h0)
  have : Nontrivial EF := Module.nontrivial_of_finrank_eq_succ hd
  refine satisfiesEinstein_zero_iff.2 fun x ↦ ?_
  have hr : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 2 (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)) x.1 :=
    contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)
  have hx0 := (hpos x.1.1 x.1.2).ne'
  rw [hW.einsteinTensor_add_smul_eq_zero_iff_of_finrank_eq_two
    (CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) hcovB hcovF
    (by simp [Module.finrank_prod]) (hF x.2) hr Λ, IsReducedEinsteinAt,
    hcovB.hessian_snd_of_static_opens hg hgs' hLC x.1,
    ← hcovB.divergence_gradient_eq_laplacian hr.mdifferentiableAt_gradient,
    hcovB.divergence_gradient_snd_of_static_opens hg hgs' hLC x.1,
    inner_gradient_snd_of_static_opens hg hgs' x.1,
    hcovB.scalarCurvature_of_static_opens hg hgs' hLC x.1, hL2 _ hx0, hL1 _ hx0, hd]
  refine ⟨rfl, ?_, ?_⟩ <;> simp only [Function.comp_apply] <;> push_cast <;> field_simp <;> ring

/-- Classification in reciprocal diagonal gauge. The coefficient `a` is an arbitrary function
of the point of the base. The vacuum equation forces the fibre to be Einstein and `a` to
be a single Tangherlini lapse, in particular independent of time. The fibre scalar curvature
fixes the normalization, with `k = 0` for one-dimensional fibres. -/
lemma satisfiesEinstein_iff_existsUnique_tangherlini [ConnectedSpace U]
    [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 2 (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)]
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IF F) 1]
    {n : ℕ} {Λ : ℝ} {a : U → ℝ}
    (ha : ∀ (p : U) (u v : ℝ × ℝ),
      pseudoInner ℝ ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p).symm u)
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p).symm v) =
          -(a p * (u.1 * v.1)) + u.2 * v.2 / a p)
    (hW : IsWarpedProduct 𝓘(ℝ, ℝ × ℝ) IF F (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)))
    (hd : finrank ℝ EF = n + 1) (q : F) :
    let k := (pseudoLeviCivitaConnection IF F).scalarCurvature q / (n * (n + 1) : ℝ)
    SatisfiesEinstein (𝓘(ℝ, ℝ × ℝ).prod IF) (U × F) Λ κ 0 ↔
      IsEinstein IF F (n * k) ∧ ∃! m : ℝ, ∀ p : U,
        a p = k - 2 * m / p.1.2 ^ n - 2 * Λ * p.1.2 ^ 2 / ((n + 1) * (n + 2)) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty U)
  have hg := Opens.inner_metricInChart z
  have hga (p : U) (u v : ℝ × ℝ) :
      metricInChart 𝓘(ℝ, ℝ × ℝ) z p u v = -(a p * (u.1 * v.1)) + u.2 * v.2 / a p := by
    have e := ha p u v
    rw [hg, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at e
    exact e
  constructor
  · intro h
    let r := Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)
    have hr : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 2 r := fun _ ↦
      contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)
    have hsq (p : U) : pseudoInner ℝ (gradient 𝓘(ℝ, ℝ × ℝ) r p)
        (gradient 𝓘(ℝ, ℝ × ℝ) r p) = a p := by
      unfold r
      rw [inner_gradient_left, gradient_snd_of_reciprocal hg p (hga p), mvfderiv_comp_val,
        ContinuousLinearEquiv.apply_symm_apply, fderiv_snd]
      rfl
    have ht := hW.isEinstein_and_existsUnique_tangherlini_of_vacuum
      (by simp [Module.finrank_prod]) hd hr q h
    rw [← funext hsq]
    exact ht
  · rintro ⟨hF, m, hm, _⟩
    refine satisfiesEinstein_of_tangherlini (m := m) hg ?_ hW hd hF
    intro p hp u v
    rw [hga ⟨p, hp⟩, hm]

/-- The Kottler spacetime is a vacuum with cosmological constant `Λ`: every warped product,
warped by `r`, of an open `U ⊆ {r > 0}` carrying the static metric `-f(r) dt² + dr² / f(r)` with
a surface `F` satisfying `Ric^F = k g_F`, where `f(r) = k - 2m / r - Λ r² / 3`, solves
Einstein's vacuum equation `G + Λ g = 0` (`PseudoRiemannian.SatisfiesEinstein`). For `k = 1` and
the unit sphere this is
Schwarzschild–de Sitter (`Λ > 0`), Schwarzschild (`Λ = 0`) and Schwarzschild–anti-de Sitter
(`Λ < 0`); `k = 0, -1` give the planar and hyperbolic black holes. At `k = m = Λ = 0` the lapse
vanishes identically and only `U = ∅` qualifies (`ne_zero_of_static_opens`); for all other
parameters the region `{r > 0, f(r) ≠ 0}` is nonempty (`exists_kottler_ne_zero_iff`). -/
lemma satisfiesEinstein_of_kottler {m k Λ : ℝ}
    (hg : ∀ (p : U) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p), pseudoInner ℝ u v =
      g p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v))
    (hgs : ∀ p ∈ U, ∀ u v : ℝ × ℝ, g p u v =
      -((k - 2 * m / p.2 - Λ * p.2 ^ 2 / 3) * (u.1 * v.1)) +
        u.2 * v.2 / (k - 2 * m / p.2 - Λ * p.2 ^ 2 / 3))
    (hW : IsWarpedProduct 𝓘(ℝ, ℝ × ℝ) IF F (Prod.snd ∘ (Subtype.val : U → ℝ × ℝ)))
    (hd : finrank ℝ EF = 2)
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) U) 1]
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IF F) 1]
    (hF : IsEinstein IF F k) :
    SatisfiesEinstein (𝓘(ℝ, ℝ × ℝ).prod IF) (U × F) Λ κ 0 := by
  have e (r : ℝ) : k - 2 * m / r - Λ * r ^ 2 / 3 =
      k - 2 * m / r ^ 1 - 2 * Λ * r ^ 2 / ((((1 : ℕ) : ℝ) + 1) * (((1 : ℕ) : ℝ) + 2)) := by
    push_cast
    ring
  refine satisfiesEinstein_of_tangherlini (n := 1) hg (fun p hp u v ↦ by rw [hgs p hp, e]) hW
    hd (isEinstein_iff.2 fun q ↦ ?_)
  rw [hF q, Nat.cast_one, one_mul]

end

end PseudoRiemannian.IsWarpedProduct

end Kottler
