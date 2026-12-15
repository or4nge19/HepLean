/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Geodesic
public import PhyslibAlpha.Mathematics.ForMathlib.Algebra.Order.Interval.Set.OrdConnected
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.Spray
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.ParameterDependence
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.FiberDerivative

/-!
# The exponential map of a connection

The maximal geodesic `γ_v` with initial velocity `v` of a connection `∇` on the tangent bundle is
the projection of the maximal integral curve of the geodesic spray through `v`
(`CovariantDerivative.maximalGeodesic`, O'Neill, Proposition 3.24).

## i. Overview

Its interval
`CovariantDerivative.geodesicDomain v` may have closed ends, where `γ_v` meets the boundary of
`M`. The exponential map sends `v` to `γ_v(1)` on `CovariantDerivative.expDomain`, the vectors
whose maximal geodesic is defined at `1` (O'Neill, Definition 3.29), and to the foot point of `v`
elsewhere. No metric enters.

Every geodesic on a preconnected parameter set containing `0` is a restriction of the maximal
geodesic of its initial velocity, and `γ_v(t) = exp (t v)` (O'Neill, Proposition 3.24 and Lemma
3.26). The domain of `exp_p` is star-shaped about `0` with no hypothesis at all, it contains every
vector at which `d exp_p` is invertible, and the domain of `exp` is open when `M` has no boundary
(O'Neill, Corollary 5.4). For a `C^n` connection on a `C^{n+2}` manifold with corners,
`1 ≤ n ≤ ∞`, `exp` is `C^n` within its whole domain, and `C^n` on a neighbourhood of every vector
of its domain whose geodesic stays in the interior of `M` on `[0, 1]`; at an interior point `p` the
map `exp_p` is a `C^n` diffeomorphism from a ball around `0` onto a neighbourhood of `p` (O'Neill,
Proposition 3.30).

* `CovariantDerivative.geodesicDomain`, `CovariantDerivative.maximalGeodesic`: the maximal geodesic
  with a given initial velocity, and its interval.
* `CovariantDerivative.expDomain`, `CovariantDerivative.exp`: the exponential map and its domain.
* `CovariantDerivative.expDomainAt`, `CovariantDerivative.expAt`: their restrictions to the tangent
  space at `p`.

**Implementation notes**

The maximal geodesic is read off `maximalIntegralCurve`, the one maximal-flow carrier, so no curve
is chosen here and the theory of maximal integral curves (uniqueness with corners, the flow domain,
its regularity) applies to it as it stands. Beats O'Neill (Levi-Civita connections of smooth
metrics on manifolds without boundary) by being the exponential map of any connection on the
tangent bundle, with maximal geodesics that may end on the boundary, `C^n` regularity and a
star-shaped domain with no hypothesis.

The fibre of `TM` over `p` is the model space `E`, so $\exp_p$ is the map
`fun w : E ↦ cov.exp ⟨p, w⟩`, and `exp ⟨p, w⟩` is the simp normal form of `expAt p w`
(`CovariantDerivative.expAt_eq_exp`). Its smoothness near `0` and its differential at `0` are
read in the chart at `p`, through the flow of the spray of the connection coefficients
(`ContDiffOn.exists_contDiffOn_spray_flow`), whose solutions are geodesics
(`CovariantDerivative.exists_acceleration_eq_zero_of_hasDerivAt`).

## ii. Key results

* `CovariantDerivative.isGeodesicOn_maximalGeodesic`,
  `CovariantDerivative.IsGeodesicOn.subset_geodesicDomain`,
  `CovariantDerivative.IsGeodesicOn.eqOn_maximalGeodesic`: maximal geodesics (O'Neill,
  Proposition 3.24).
* `CovariantDerivative.maximalGeodesic_eq_expAt`, `CovariantDerivative.maximalGeodesic_smul`:
  `γ_v(t) = exp (t v)` and `γ_{a v}(u) = γ_v(a u)`.
* `CovariantDerivative.starConvex_expDomainAt`, `CovariantDerivative.isOpen_expDomain`,
  `CovariantDerivative.isOpen_expDomain_of_isTangentToBoundary`: the domain of `exp` (O'Neill,
  Corollary 5.4).
* `CovariantDerivative.mem_expDomainAt_of_isInvertible_mfderiv`: `d exp_p` is singular off the
  domain of `exp_p`.
* `CovariantDerivative.contMDiffOn_exp`, `CovariantDerivative.mdifferentiableOn_expAt`: `exp` is
  `C^n` and `exp_p` differentiable within their domains, boundary and corners included.
* `CovariantDerivative.eventually_contMDiffAt_exp`: `exp` is `C^n` on a neighbourhood of the
  vectors whose geodesic is interior on `[0, 1]`.
* `CovariantDerivative.exp_eq`, `CovariantDerivative.exp_smul_velocity`: `exp` along `C²` curves
  on `ℝ` of zero acceleration.
* `CovariantDerivative.exists_exp_smul_eq_extChartAt_symm`: the rays of `exp` near the zero
  vector at an interior point, read through the flow of the spray in the chart.
* `CovariantDerivative.exists_contMDiffOn_exp`, `CovariantDerivative.hasMFDerivAt_exp_zero`,
  `CovariantDerivative.exists_partialDiffeomorph_exp`: normal neighbourhoods at interior points
  (O'Neill, Proposition 3.30).
* `CovariantDerivative.symm_exp_smul`: radial geodesics are straight lines in normal coordinates.

## iii. Table of contents

- A. Intervals of the line
- B. The maximal geodesic and the exponential map
- C. Geodesics among `C²` curves on `ℝ`
- D. Regularity of `exp` on its domain, and openness without boundary
- E. The exponential map in a chart
- F. The differential at the origin
- G. Normal neighbourhoods

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Proposition 3.24, Lemmas 3.26 and 3.27, Definition 3.29, Propositions
  3.30 and 3.31) and Chapter 5 (Corollary 5.4).
-/

open Bundle Set Filter Metric NormedSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology

/-!
## A. Intervals of the line
-/

public section

/-- An order-connected set of reals with two points has unique derivatives. -/
lemma Set.OrdConnected.uniqueDiffOn {s : Set ℝ} (hs : s.OrdConnected) (hn : s.Nontrivial) :
    UniqueDiffOn ℝ s := fun t ht ↦ by
  obtain ⟨u, hu, hut⟩ := hn.exists_ne t
  exact ((uniqueDiffOn_Icc (inf_lt_sup.2 hut.symm)) t left_mem_uIcc).mono
    (hs.uIcc_subset ht hu)

end

namespace CovariantDerivative

/-!
## B. The maximal geodesic and the exponential map
-/

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

@[expose] public noncomputable section

/-- The interval of the maximal geodesic with initial velocity `v` (O'Neill, Proposition 3.24):
the interval of the maximal integral curve of the geodesic spray through `v`. -/
def geodesicDomain (v : TangentBundle I M) : Set ℝ :=
  maximalIntegralCurveDomain cov.geodesicSpray v

/-- The *maximal geodesic* `γ_v` with initial velocity `v` (O'Neill, Proposition 3.24): the
projection of the maximal integral curve of the geodesic spray through `v`, and the foot point of
`v` off `geodesicDomain v`. -/
def maximalGeodesic (v : TangentBundle I M) (t : ℝ) : M :=
  (maximalIntegralCurve cov.geodesicSpray v t).proj

/-- The domain of the exponential map (O'Neill, Definition 3.29): the tangent vectors whose
maximal geodesic is defined at `1`, hence on `[0, 1]`. -/
def expDomain : Set (TangentBundle I M) :=
  {v | (1 : ℝ) ∈ cov.geodesicDomain v}

/-- The *exponential map* of a connection on the tangent bundle (O'Neill, Definition 3.29):
$\exp v = \gamma_v(1)$, and the foot point of `v` off `expDomain`. -/
def exp (v : TangentBundle I M) : M :=
  cov.maximalGeodesic v 1

/-- $\exp_p$, the exponential map on the tangent space at `p`. -/
def expAt (p : M) (w : TangentSpace I p) : M :=
  cov.exp ⟨p, w⟩

/-- The domain of $\exp_p$. -/
def expDomainAt (p : M) : Set (TangentSpace I p) :=
  {w | (⟨p, w⟩ : TangentBundle I M) ∈ cov.expDomain}

end

public section

lemma mem_geodesicDomain {v : TangentBundle I M} {t : ℝ} :
    t ∈ cov.geodesicDomain v ↔ ∃ (c : ℝ → TangentBundle I M) (s : Set ℝ), IsPreconnected s ∧
      0 ∈ s ∧ t ∈ s ∧ c 0 = v ∧ IsMIntegralCurveOn c cov.geodesicSpray s :=
  Iff.rfl

/-- A vector is in the domain of `exp` when its maximal geodesic reaches time `1`. -/
lemma mem_expDomain {v : TangentBundle I M} :
    v ∈ cov.expDomain ↔ (1 : ℝ) ∈ cov.geodesicDomain v :=
  Iff.rfl

/-- The maximal geodesic of `v` is the projection of the maximal integral curve of the spray. -/
lemma maximalGeodesic_apply (v : TangentBundle I M) (t : ℝ) :
    cov.maximalGeodesic v t = (maximalIntegralCurve cov.geodesicSpray v t).proj :=
  rfl

/-- `exp v` is the time-one value of the maximal geodesic of `v`. -/
lemma exp_eq_maximalGeodesic (v : TangentBundle I M) : cov.exp v = cov.maximalGeodesic v 1 :=
  rfl

/-- `exp_p w` is written `exp ⟨p, w⟩`. -/
@[simp] lemma expAt_eq_exp (p : M) (w : TangentSpace I p) : cov.expAt p w = cov.exp ⟨p, w⟩ :=
  rfl

lemma mem_expDomainAt {p : M} {w : TangentSpace I p} :
    w ∈ cov.expDomainAt p ↔ (1 : ℝ) ∈ cov.geodesicDomain ⟨p, w⟩ :=
  Iff.rfl

lemma zero_mem_geodesicDomain (v : TangentBundle I M) : (0 : ℝ) ∈ cov.geodesicDomain v :=
  zero_mem_maximalIntegralCurveDomain _ v

lemma ordConnected_geodesicDomain (v : TangentBundle I M) :
    (cov.geodesicDomain v).OrdConnected :=
  ordConnected_maximalIntegralCurveDomain _ v

lemma isPreconnected_geodesicDomain (v : TangentBundle I M) :
    IsPreconnected (cov.geodesicDomain v) :=
  isPreconnected_maximalIntegralCurveDomain _ v

@[simp] lemma maximalGeodesic_zero (v : TangentBundle I M) : cov.maximalGeodesic v 0 = v.proj :=
  congrArg TotalSpace.proj (maximalIntegralCurve_zero _ v)

/-- Outside its domain the maximal geodesic of `v` takes the junk value `π v`. -/
lemma maximalGeodesic_of_notMem {v : TangentBundle I M} {t : ℝ}
    (ht : t ∉ cov.geodesicDomain v) : cov.maximalGeodesic v t = v.proj :=
  congrArg TotalSpace.proj (maximalIntegralCurve_of_notMem ht)

lemma exp_of_notMem {v : TangentBundle I M} (hv : v ∉ cov.expDomain) : cov.exp v = v.proj :=
  cov.maximalGeodesic_of_notMem hv

/-- The zero vector at `p` has the constant geodesic, defined for all time. -/
@[simp] lemma geodesicDomain_zero (p : M) : cov.geodesicDomain ⟨p, 0⟩ = univ :=
  eq_univ_of_forall fun t ↦ ⟨fun _ ↦ ⟨p, 0⟩, univ, isPreconnected_univ, mem_univ 0, mem_univ t, rfl,
    (isMIntegralCurve_const (cov.geodesicSpray_zero p)).isMIntegralCurveOn _⟩

lemma zero_mem_expDomainAt (p : M) : (0 : TangentSpace I p) ∈ cov.expDomainAt p := by
  rw [mem_expDomainAt, geodesicDomain_zero]
  exact mem_univ _

/-- Every zero vector is in the domain of `exp`. -/
lemma mk_zero_mem_expDomain (p : M) : (⟨p, 0⟩ : TangentBundle I M) ∈ cov.expDomain :=
  cov.zero_mem_expDomainAt p

/-- The maximal geodesic of a vector of the domain of `exp` is defined on `[0, 1]`. -/
lemma Icc_subset_geodesicDomain {v : TangentBundle I M} (hv : v ∈ cov.expDomain) :
    Icc 0 1 ⊆ cov.geodesicDomain v :=
  (cov.ordConnected_geodesicDomain v).out (cov.zero_mem_geodesicDomain v) hv

variable {cov} in
/-- The parameters of a geodesic on a preconnected set containing `0` are parameters of the maximal
geodesic of its initial velocity (O'Neill, Proposition 3.24 (2)), with no hypothesis on the
connection. -/
lemma IsGeodesicOn.subset_geodesicDomain {γ : ℝ → M} {s : Set ℝ} (h : cov.IsGeodesicOn γ s)
    (hs : IsPreconnected s) (h0 : (0 : ℝ) ∈ s) : s ⊆ cov.geodesicDomain (velocityWithin I γ s 0) :=
  fun _ ht ↦ ⟨velocityWithin I γ s, s, hs, h0, ht, rfl, h⟩

/-- **The domain of `exp_p` is star-shaped** about `0` (O'Neill, Corollary 5.4), with no
hypothesis on the connection or on `M`: rescaling an integral curve of the spray gives one
(`IsMIntegralCurveOn.smul_comp_mul_add`). Beats O'Neill (smooth metrics, no boundary) by needing
nothing: corners, non-Hausdorff manifolds and every regularity are allowed. -/
lemma starConvex_expDomainAt (p : M) : StarConvex ℝ 0 (cov.expDomainAt p) := by
  intro w hw a b ha hb hab
  rw [mem_expDomainAt, mem_geodesicDomain] at hw
  obtain ⟨c, s, hs, h0, h1, hc0, hc⟩ := hw
  have hso := isPreconnected_iff_ordConnected.mp hs
  rw [smul_zero, zero_add, mem_expDomainAt, mem_geodesicDomain]
  refine ⟨fun u ↦ ⟨(c (b * u + 0)).proj, b • (c (b * u + 0)).2⟩, (fun u ↦ b * u + 0) ⁻¹' s,
    isPreconnected_iff_ordConnected.mpr (hso.preimage_mul_add b 0), by simpa using h0,
    by simpa using hso.out h0 h1 ⟨hb, by linarith⟩, ?_, hc.smul_comp_mul_add b 0⟩
  dsimp only
  rw [mul_zero, add_zero, hc0]

/-- **A nonsingular differential forces the domain**: if `d exp_p` is invertible at `w`, then `w`
is in the domain of `exp_p`. Off that star-shaped domain `exp_p` is constant, equal to `p`, along
the outward ray `c ↦ c w`, `c ≥ 1`, so its differential kills `w`. No hypothesis on the connection
or on `M`. -/
lemma mem_expDomainAt_of_isInvertible_mfderiv {p : M} {w : E}
    (h : (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) w).IsInvertible) :
    (w : TangentSpace I p) ∈ cov.expDomainAt p := by
  by_contra hw
  have hout (c : ℝ) (hc : c ∈ Ici (1 : ℝ)) : cov.exp ⟨p, c • w⟩ = p := by
    refine cov.exp_of_notMem fun hcw ↦ hw ?_
    have hc0 : 0 < c := zero_lt_one.trans_le hc
    have hS : StarConvex ℝ (0 : E) (cov.expDomainAt p) := cov.starConvex_expDomainAt p
    have h1 := hS.smul_mem (hcw : c • w ∈ cov.expDomainAt p) (inv_nonneg.2 hc0.le)
      (inv_le_one_of_one_le₀ hc)
    rwa [inv_smul_smul₀ hc0.ne'] at h1
  have hd : HasMFDerivAt 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) ((1 : ℝ) • w)
      (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) w) := by
    rw [one_smul]
    exact (mdifferentiableAt_of_isInvertible_mfderiv h).hasMFDerivAt
  have hg : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) (fun c : ℝ ↦ c • w) 1 ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (1 : ℝ)).smul_const w)
  have hc : HasMFDerivWithinAt 𝓘(ℝ) I (fun c : ℝ ↦ cov.exp ⟨p, c • w⟩) (Ici 1) 1 0 :=
    (hasMFDerivWithinAt_const p (Ici (1 : ℝ)) 1).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall hout) (hout 1 (mem_Ici.2 le_rfl))
  have heq := (uniqueDiffWithinAt_Ici (1 : ℝ)).uniqueMDiffWithinAt.eq
    (hd.comp 1 hg).hasMFDerivWithinAt hc
  have h1 : mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) w ((1 : ℝ) • w) = 0 :=
    DFunLike.congr_fun heq (1 : ℝ)
  have hw0 : mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) w w = 0 :=
    (congrArg (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) w) (one_smul ℝ w)).symm.trans h1
  exact hw (h.injective (hw0.trans (map_zero _).symm) ▸ cov.zero_mem_expDomainAt p)

end

end Definition

section Maximal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative cov 1]

public section

variable {cov} in
/-- **Maximality** (O'Neill, Proposition 3.24 (2)): every geodesic on a preconnected parameter set
containing `0` is a restriction of the maximal geodesic of its initial velocity, boundary and
corners included. -/
lemma IsGeodesicOn.eqOn_maximalGeodesic {γ : ℝ → M} {s : Set ℝ} (h : cov.IsGeodesicOn γ s)
    (hs : IsPreconnected s) (h0 : (0 : ℝ) ∈ s) :
    EqOn γ (cov.maximalGeodesic (velocityWithin I γ s 0)) s := by
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  exact fun _ ht ↦ congrArg TotalSpace.proj
    ((eqOn_maximalIntegralCurve cov.contMDiff_geodesicSpray_one hs h0 rfl h).2 ht).symm

/-- **The maximal geodesic** is a geodesic on its whole interval with initial velocity `v`
(O'Neill, Proposition 3.24 (1)), when that interval has two points; the hypothesis excludes the
degenerate interval `{0}`. -/
lemma isGeodesicOn_maximalGeodesic (v : TangentBundle I M)
    (hv : (cov.geodesicDomain v).Nontrivial) :
    cov.IsGeodesicOn (cov.maximalGeodesic v) (cov.geodesicDomain v) ∧
      velocityWithin I (cov.maximalGeodesic v) (cov.geodesicDomain v) 0 = v := by
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  have hc := isMIntegralCurveOn_maximalIntegralCurve cov.contMDiff_geodesicSpray_one v
  have hU : UniqueDiffOn ℝ (cov.geodesicDomain v) :=
    (cov.ordConnected_geodesicDomain v).uniqueDiffOn hv
  exact ⟨hc.isGeodesicOn_proj hU,
    (hc.velocityWithin_proj_eq (cov.zero_mem_geodesicDomain v)
      (hU _ (cov.zero_mem_geodesicDomain v))).trans (maximalIntegralCurve_zero _ v)⟩

/-- The maximal geodesic of the zero vector at `p` is constant. -/
@[simp] lemma maximalGeodesic_mk_zero (p : M) (t : ℝ) : cov.maximalGeodesic ⟨p, 0⟩ t = p := by
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  exact congrArg TotalSpace.proj ((eqOn_maximalIntegralCurve cov.contMDiff_geodesicSpray_one
    isPreconnected_univ (mem_univ 0) rfl
      ((isMIntegralCurve_const (cov.geodesicSpray_zero p)).isMIntegralCurveOn univ)).2
    (mem_univ t))

/-- The exponential map sends the zero vector at `p` to `p`. -/
@[simp] lemma exp_zero (p : M) : cov.exp ⟨p, 0⟩ = p :=
  cov.maximalGeodesic_mk_zero p 1

/-- **Rescaling** (O'Neill, Proposition 3.24 with Lemma 3.26): when `a u` is a parameter of `γ_v`,
`u` is a parameter of `γ_{a v}` and `γ_{a v}(u) = γ_v(a u)`, for every `a`, `a = 0` included. -/
lemma maximalGeodesic_smul {v : TangentBundle I M} {a u : ℝ}
    (h : a * u ∈ cov.geodesicDomain v) :
    u ∈ cov.geodesicDomain ⟨v.proj, a • v.2⟩ ∧
      cov.maximalGeodesic ⟨v.proj, a • v.2⟩ u = cov.maximalGeodesic v (a * u) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul, zero_mul, cov.geodesicDomain_zero, cov.maximalGeodesic_mk_zero,
      cov.maximalGeodesic_zero]
    exact ⟨mem_univ u, rfl⟩
  rcases eq_or_ne u 0 with rfl | hu
  · rw [mul_zero, cov.maximalGeodesic_zero, cov.maximalGeodesic_zero]
    exact ⟨cov.zero_mem_geodesicDomain _, rfl⟩
  have hD : (cov.geodesicDomain v).Nontrivial :=
    ⟨0, cov.zero_mem_geodesicDomain v, a * u, h, (mul_ne_zero ha hu).symm⟩
  obtain ⟨hg, hg0⟩ := cov.isGeodesicOn_maximalGeodesic v hD
  have hP : IsPreconnected ((fun w ↦ a * w + 0) ⁻¹' cov.geodesicDomain v) :=
    isPreconnected_iff_ordConnected.mpr ((cov.ordConnected_geodesicDomain v).preimage_mul_add a 0)
  have hP0 : (0 : ℝ) ∈ (fun w ↦ a * w + 0) ⁻¹' cov.geodesicDomain v := by
    simpa using cov.zero_mem_geodesicDomain v
  have hPu : u ∈ (fun w ↦ a * w + 0) ⁻¹' cov.geodesicDomain v := by simpa using h
  have hvel : velocityWithin I (fun w ↦ cov.maximalGeodesic v (a * w + 0))
      ((fun w ↦ a * w + 0) ⁻¹' cov.geodesicDomain v) 0 = ⟨v.proj, a • v.2⟩ := by
    rw [hg.velocityWithin_comp_mul_add a 0 hP0, mul_zero, add_zero, hg0, maximalGeodesic_zero]
  have hr := hg.comp_mul_add a 0
  have hsub := hr.subset_geodesicDomain hP hP0
  have heq := hr.eqOn_maximalGeodesic hP hP0
  rw [hvel] at hsub heq
  have h1 : cov.maximalGeodesic v (a * u) = cov.maximalGeodesic ⟨v.proj, a • v.2⟩ u := by
    simpa using heq hPu
  exact ⟨hsub hPu, h1.symm⟩

/-- The parameters of `γ_{a v}` are those of `γ_v` divided by `a`, for every `a`; for `a = 0` both
sides hold for every `u`. -/
lemma mem_geodesicDomain_smul {v : TangentBundle I M} {a u : ℝ} :
    u ∈ cov.geodesicDomain ⟨v.proj, a • v.2⟩ ↔ a * u ∈ cov.geodesicDomain v := by
  refine ⟨fun h ↦ ?_, fun h ↦ (cov.maximalGeodesic_smul h).1⟩
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_mul]
    exact cov.zero_mem_geodesicDomain v
  have h' : a⁻¹ * (a * u) ∈ cov.geodesicDomain ⟨v.proj, a • v.2⟩ := by
    rwa [inv_mul_cancel_left₀ ha]
  have h'' := (cov.maximalGeodesic_smul (v := ⟨v.proj, a • v.2⟩) h').1
  dsimp only at h''
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at h''
  exact h''

/-- `γ_{a v}(u) = γ_v(a u)` for every `a` and every `u`: both sides are the junk value `π v` when
`a u` is not a parameter of `γ_v`. -/
lemma maximalGeodesic_smul_apply {v : TangentBundle I M} (a u : ℝ) :
    cov.maximalGeodesic ⟨v.proj, a • v.2⟩ u = cov.maximalGeodesic v (a * u) := by
  by_cases h : a * u ∈ cov.geodesicDomain v
  · exact (cov.maximalGeodesic_smul h).2
  · rw [cov.maximalGeodesic_of_notMem h,
      cov.maximalGeodesic_of_notMem (by rwa [cov.mem_geodesicDomain_smul])]

/-- **`γ_v(t) = exp (t v)`** (O'Neill, Proposition 3.24 with Lemma 3.26): the parameter `t` of the
maximal geodesic of `v` is reached along the ray of `v`, which lies in the domain of `exp`. -/
lemma maximalGeodesic_eq_expAt {v : TangentBundle I M} {t : ℝ}
    (ht : t ∈ cov.geodesicDomain v) :
    (⟨v.proj, t • v.2⟩ : TangentBundle I M) ∈ cov.expDomain ∧
      cov.maximalGeodesic v t = cov.expAt v.proj (t • v.2) := by
  have h := cov.maximalGeodesic_smul (a := t) (u := 1) (by rwa [mul_one])
  rw [mul_one] at h
  exact ⟨h.1, h.2.symm⟩

variable {cov} in
/-- Along a geodesic on a preconnected parameter set containing `0`, `γ(t) = exp (t γ'(0))`
(O'Neill, Lemma 3.26 with Proposition 3.24), boundary and corners included. -/
lemma IsGeodesicOn.eq_expAt {γ : ℝ → M} {s : Set ℝ} (h : cov.IsGeodesicOn γ s)
    (hs : IsPreconnected s) (h0 : (0 : ℝ) ∈ s) {t : ℝ} (ht : t ∈ s) :
    γ t = cov.expAt (γ 0) (t • (velocityWithin I γ s 0).2) :=
  (h.eqOn_maximalGeodesic hs h0 ht).trans
    (cov.maximalGeodesic_eq_expAt (h.subset_geodesicDomain hs h0 ht)).2

end

end Maximal

/-!
## C. Geodesics among `C²` curves on `ℝ`
-/

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {γ : ℝ → M} {s : Set ℝ}

public section

/-- A curve on `ℝ` that is `C²` with zero acceleration on an open set is a geodesic there. -/
lemma isGeodesicOn_of_acceleration_eq_zero (hs : IsOpen s)
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 γ t) (hγa : ∀ t ∈ s, cov.acceleration γ t = 0) :
    cov.IsGeodesicOn γ s :=
  (cov.isGeodesicOn_iff_acceleration_eq_zero γ hs fun t ht ↦
    ((hγ t ht).velocity (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero).mpr hγa

/-- A geodesic with velocity `v` at `0` on an open interval `s ∋ 0` has `s ⊆ geodesicDomain v`. -/
lemma subset_geodesicDomain (hs : IsOpen s) (hsc : IsPreconnected s) (h0 : (0 : ℝ) ∈ s)
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 γ t) (hγa : ∀ t ∈ s, cov.acceleration γ t = 0) :
    s ⊆ cov.geodesicDomain (velocity I γ 0) := by
  have h := (cov.isGeodesicOn_of_acceleration_eq_zero hs hγ hγa).subset_geodesicDomain hsc h0
  rwa [velocityWithin_of_mem_nhds (hs.mem_nhds h0)] at h

lemma velocity_mem_expDomain (hs : IsOpen s) (hsc : IsPreconnected s) (hs01 : Icc 0 1 ⊆ s)
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 γ t) (hγa : ∀ t ∈ s, cov.acceleration γ t = 0) :
    velocity I γ 0 ∈ cov.expDomain :=
  cov.subset_geodesicDomain hs hsc (hs01 ⟨le_rfl, zero_le_one⟩) hγ hγa
    (hs01 ⟨zero_le_one, le_rfl⟩)

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M] [ContMDiffCovariantDerivative cov 1]

/-- The exponential map is the time-one value of every geodesic: if `γ` is a geodesic on an open
interval containing `[0, 1]`, then `exp (γ'(0)) = γ(1)`. -/
lemma exp_eq (hs : IsOpen s) (hsc : IsPreconnected s) (hs01 : Icc 0 1 ⊆ s)
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 γ t) (hγa : ∀ t ∈ s, cov.acceleration γ t = 0) :
    cov.exp (velocity I γ 0) = γ 1 := by
  have h0 : (0 : ℝ) ∈ s := hs01 ⟨le_rfl, zero_le_one⟩
  have h := (cov.isGeodesicOn_of_acceleration_eq_zero hs hγ hγa).eqOn_maximalGeodesic hsc h0
    (hs01 ⟨zero_le_one, le_rfl⟩)
  rw [velocityWithin_of_mem_nhds (hs.mem_nhds h0)] at h
  exact h.symm

/-- Homogeneity of the exponential map (O'Neill, after Definition 3.29): along a geodesic `γ` on
an open interval `s ∋ 0`, `γ(t) = exp (t γ'(0))` for every `t ∈ s`. -/
lemma exp_smul_velocity (hs : IsOpen s) (hsc : IsPreconnected s) (h0 : (0 : ℝ) ∈ s)
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 γ t) (hγa : ∀ t ∈ s, cov.acceleration γ t = 0) {t : ℝ}
    (ht : t ∈ s) : cov.exp ⟨γ 0, t • (velocity I γ 0).2⟩ = γ t := by
  have h := (cov.isGeodesicOn_of_acceleration_eq_zero hs hγ hγa).eq_expAt hsc h0 ht
  rw [velocityWithin_of_mem_nhds (hs.mem_nhds h0)] at h
  exact h.symm

/-- Every geodesic `γ` on an open interval `s ∋ 0` is `t ↦ exp (t γ'(0))` on `s`. -/
lemma eqOn_exp_smul (hs : IsOpen s) (hsc : IsPreconnected s) (h0 : (0 : ℝ) ∈ s)
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 γ t) (hγa : ∀ t ∈ s, cov.acceleration γ t = 0) :
    EqOn γ (fun t ↦ cov.exp ⟨γ 0, t • (velocity I γ 0).2⟩) s :=
  fun _ ht ↦ (cov.exp_smul_velocity hs hsc h0 hγ hγa ht).symm

end

end Curve

/-!
## D. Regularity of `exp` on its domain, and openness without boundary
-/

section Open

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative cov 1]

public section

/-- The domain of `exp` is open when the spray is tangent to the boundary of `TM`, as it is on a
manifold without boundary: it is a slice of the open domain of the flow of the spray. -/
lemma isOpen_expDomain_of_isTangentToBoundary
    (htan : Manifold.IsTangentToBoundary cov.geodesicSpray) : IsOpen cov.expDomain := by
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  exact (isOpen_maximalIntegralCurveDomain cov.contMDiff_geodesicSpray_one htan).preimage
    ((continuous_const : Continuous fun _ : TangentBundle I M ↦ (1 : ℝ)).prodMk continuous_id)

omit [ContMDiffCovariantDerivative cov 1] in
/-- **`exp` is `C^n` within its whole domain**, boundary and corners included, for a `C^n`
connection on a `C^{n+2}` manifold, `1 ≤ n ≤ ∞`: it is the time-one value of the maximal integral
curve of the spray, `C^n` in the initial vector wherever the curve reaches time `1`
(`ContMDiffOn.maximalIntegralCurve`). The spray need not be tangent to the boundary, and the
domain need not be open. -/
lemma contMDiffOn_exp {n : ℕ∞} [IsManifold I (n + 2) M] [ContMDiffCovariantDerivative cov n]
    (hn : 1 ≤ n) : ContMDiffOn I.tangent I n cov.exp cov.expDomain := by
  have hle : (n : ℕ∞ω) + 1 ≤ n + 2 := by gcongr; norm_num
  have : IsManifold I (n + 1) M := IsManifold.of_le hle
  have : IsManifold I n M := IsManifold.of_le (le_self_add.trans hle)
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  exact (Bundle.contMDiff_proj (TangentSpace I : M → Type _)).comp_contMDiffOn
    (ContMDiffOn.maximalIntegralCurve (I := I.tangent) (J := I.tangent) hn
      (cov.contMDiff_geodesicSpray (n := n) (by simp)) contMDiffOn_id (t := 1) fun _ hw ↦ hw)

omit [ContMDiffCovariantDerivative cov 1] in
/-- `exp` is `C^n` at every vector whose neighbourhood lies in its domain. -/
lemma contMDiffAt_exp {n : ℕ∞} [IsManifold I (n + 2) M] [ContMDiffCovariantDerivative cov n]
    (hn : 1 ≤ n) {v : TangentBundle I M} (hv : cov.expDomain ∈ 𝓝 v) :
    ContMDiffAt I.tangent I n cov.exp v :=
  (cov.contMDiffOn_exp hn).contMDiffAt hv

/-- `exp` is differentiable within its domain. -/
lemma mdifferentiableOn_exp : MDifferentiableOn I.tangent I cov.exp cov.expDomain := by
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := by norm_num; infer_instance
  have : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) := ‹ContMDiffCovariantDerivative cov 1›
  exact (cov.contMDiffOn_exp (n := 1) le_rfl).mdifferentiableOn one_ne_zero

/-- `exp_p` is differentiable within its domain. -/
lemma mdifferentiableOn_expAt (p : M) :
    MDifferentiableOn 𝓘(ℝ, E) I (fun w : E ↦ cov.exp ⟨p, w⟩) (cov.expDomainAt p) :=
  cov.mdifferentiableOn_exp.comp (fun w _ ↦
    ((Bundle.contMDiffAt_fiberInclusion_tangentBundle (n := 1) p w).mdifferentiableAt
      one_ne_zero).mdifferentiableWithinAt) fun _ hw ↦ hw

/-- `exp` is continuous on its domain, boundary and corners included. -/
lemma continuousOn_exp : ContinuousOn cov.exp cov.expDomain :=
  cov.mdifferentiableOn_exp.continuousOn

omit [ContMDiffCovariantDerivative cov 1] in
/-- `exp` is `C^n` near every vector `v` of its domain whose geodesic stays in the interior of `M`
on `[0, 1]`, for a `C^n` connection on a `C^{n+2}` manifold with corners, `1 ≤ n ≤ ∞`; in
particular the domain of `exp` is a neighbourhood of `v`. Within the domain no interiority is
needed (`CovariantDerivative.contMDiffOn_exp`). -/
lemma eventually_contMDiffAt_exp {n : ℕ∞} [IsManifold I (n + 2) M]
    [ContMDiffCovariantDerivative cov n] (hn : 1 ≤ n) {v : TangentBundle I M}
    (hv : v ∈ cov.expDomain)
    (hint : ∀ t ∈ Icc (0 : ℝ) 1, I.IsInteriorPoint (cov.maximalGeodesic v t)) :
    ∀ᶠ w in 𝓝 v, w ∈ cov.expDomain ∧ ContMDiffAt I.tangent I n cov.exp w := by
  have hle : (n : ℕ∞ω) + 1 ≤ n + 2 := by gcongr; norm_num
  have : IsManifold I (n + 1) M := IsManifold.of_le hle
  have : IsManifold I n M := IsManifold.of_le (le_self_add.trans hle)
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  have hflow := eventually_contMDiffAt_maximalIntegralCurve (I := I.tangent)
    (M := TangentBundle I M) (p := ((1 : ℝ), v)) hn
    (cov.contMDiff_geodesicSpray (n := n) (by simp)) hv fun t ht ↦
      (Bundle.isInteriorPoint_totalSpace_iff _).mpr
        (hint t (by rwa [uIcc_of_le zero_le_one] at ht))
  have hc : Continuous fun w : TangentBundle I M ↦ ((1 : ℝ), w) :=
    continuous_const.prodMk continuous_id
  filter_upwards [hc.continuousAt.eventually hflow] with w hw
  exact ⟨hw.1, (Bundle.contMDiff_proj (TangentSpace I : M → Type _)).contMDiffAt.comp w
    (hw.2.comp w (contMDiffAt_const.prodMk contMDiffAt_id))⟩

variable [BoundarylessManifold I M]

/-- **The domain of `exp` is open** (O'Neill, Corollary 5.4), for a `C¹` connection on a Hausdorff
`C³` manifold without boundary. The boundary has to be excluded: on the flat closed half-line a
vector of the domain of `exp_p` need not be interior to it
(`Counterexample.GaussHalfLine.gauss_fails`). -/
lemma isOpen_expDomain : IsOpen cov.expDomain :=
  cov.isOpen_expDomain_of_isTangentToBoundary (Manifold.isTangentToBoundary_of_boundaryless _)

lemma isOpen_expDomainAt (p : M) : IsOpen (cov.expDomainAt p) :=
  cov.isOpen_expDomain.preimage (FiberBundle.continuous_totalSpaceMk E _ p)

/-- The interval of every maximal geodesic is open, on a manifold without boundary. -/
lemma isOpen_geodesicDomain (v : TangentBundle I M) : IsOpen (cov.geodesicDomain v) := by
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  exact (isOpen_maximalIntegralCurveDomain cov.contMDiff_geodesicSpray_one
    (Manifold.isTangentToBoundary_of_boundaryless _)).preimage
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ v))

end

end Open

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-!
## E. The exponential map in a chart
-/

section Chart

variable [T2Space M] [IsManifold I 3 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  {n : ℕ∞} [IsManifold I (n + 2) M] [ContMDiffCovariantDerivative cov n]

public section

/-- The exponential map near the zero vector at an interior point `p`, in the chart at `p`: there
are an open `V ∋ (φ p, 0)` and a `C^n` map `X` on `V` with values in the chart image such that every
tangent
vector `v` whose chart and frame readout `(φ v.proj, eT v)` lies in `V` is the initial velocity of a
`C²` curve on `ℝ` of zero acceleration on an open interval containing `[0, 1]` (so it lies in
`expDomain`, `CovariantDerivative.velocity_mem_expDomain`), with
`exp v = φ⁻¹ (X (φ v.proj, eT v))`. `X (z, w)` is the time-one position of the flow of the
quadratic spray `(z, w) ↦ (w, -Γ(z)(w, w))` of the connection coefficients, run on `(-3, 3)`
(`ContDiffOn.exists_contDiffOn_spray_flow`); its solutions are geodesics
(`exists_acceleration_eq_zero_of_hasDerivAt`). -/
lemma exists_exp_eq_extChartAt_symm (hn : 1 ≤ n) {p : M} (hp : I.IsInteriorPoint p) :
    ∃ V : Set (E × E), IsOpen V ∧ (extChartAt I p p, 0) ∈ V ∧ ∃ X : E × E → E,
      ContDiffOn ℝ n X V ∧ MapsTo X V (extChartAt I p).target ∧
      ∀ v : TangentBundle I M, v.proj ∈ (chartAt H p).source →
        (extChartAt I p v.proj, (trivializationAt E (TangentSpace I) p v).2) ∈ V →
          (∃ γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯, velocity I γ 0 = v ∧ ∃ s : Set ℝ, IsOpen s ∧
            IsPreconnected s ∧ Icc 0 1 ⊆ s ∧
              ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 γ t ∧ cov.acceleration γ t = 0) ∧
          cov.exp v = (extChartAt I p).symm
            (X (extChartAt I p v.proj, (trivializationAt E (TangentSpace I) p v).2)) := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hn2 : (n : ℕ∞ω) + 1 ≤ n + 2 := add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) _
  have : IsManifold I (n + 1) M := IsManifold.of_le (n := n + 2) hn2
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hninf : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have : ContMDiffCovariantDerivative cov 1 := ContMDiffCovariantDerivative.of_le cov hn1 hninf
  have hΓ : ContDiffOn ℝ n (cov.connectionCoeff p) (interior (extChartAt I p).target) :=
    (cov.contDiffOn_connectionCoeff (n := n) hninf p).mono fun z hz ↦
      ⟨interior_subset hz, by simpa using (extChartAt I p).map_target (interior_subset hz)⟩
  set φ := extChartAt I p with hφ
  set eT := trivializationAt E (TangentSpace I) p with heT
  obtain ⟨V, hV, hV0, Φ, hΦ, hΦU, hΦ0, hΦd⟩ :=
    hΓ.exists_contDiffOn_spray_flow hn isOpen_interior (I.isInteriorPoint_iff.mp hp)
      (T := 3) (by norm_num)
  have h1 : (1 : ℝ) ∈ Ioo (-3) 3 := ⟨by norm_num, by norm_num⟩
  refine ⟨V, hV, hV0, fun q ↦ (Φ (1, q)).1, ?_, fun q hq ↦ interior_subset (hΦU (1, q) ⟨h1, hq⟩),
    ?_⟩
  · have hm : MapsTo (fun q : E × E ↦ ((1 : ℝ), q)) V (Ioo (-3) 3 ×ˢ V) := fun q hq ↦ ⟨h1, hq⟩
    exact contDiff_fst.contDiffOn.comp
      (hΦ.comp (contDiff_const.prodMk contDiff_id).contDiffOn hm) (mapsTo_univ _ _)
  intro v hvs hvV
  set q : E × E := (φ v.proj, (eT v).2) with hq
  obtain ⟨γ, hγ2, hγs, hread⟩ := cov.exists_acceleration_eq_zero_of_hasDerivAt (x := p)
    (z := fun t ↦ (Φ (t, q)).1) (w := fun t ↦ (Φ (t, q)).2) (δ := 3) (by norm_num)
    (fun t ht ↦ interior_subset (hΦU (t, q) ⟨ht, hvV⟩))
    (fun t ht ↦ (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hΦd q hvV t ht))
    (fun t ht ↦ (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hΦd q hvV t ht))
  have hK0 : (0 : ℝ) ∈ Ioo (-(3 / 2)) (3 / 2) := ⟨by norm_num, by norm_num⟩
  have hK1 : (1 : ℝ) ∈ Ioo (-(3 / 2)) (3 / 2) := ⟨by norm_num, by norm_num⟩
  obtain ⟨-, hz0, hv0⟩ := hread 0 hK0
  rw [hΦ0 q hvV] at hz0 hv0
  have hγ0 : γ 0 = v.proj :=
    φ.injOn (by rw [extChartAt_source]; exact hγs 0) (by rw [extChartAt_source]; exact hvs) hz0
  have hvel : velocity I γ 0 = v := by
    rw [hv0, hγ0]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    change eT.symmL ℝ v.proj (eT v).2 = v.2
    rw [Trivialization.symmL_apply _ (by simpa [heT] using hvs)]
    exact eT.symm_proj_apply v (by simpa [heT] using hvs)
  have hs01 : Icc (0 : ℝ) 1 ⊆ Ioo (-(3 / 2)) (3 / 2) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgeo (t : ℝ) (ht : t ∈ Ioo (-(3 / 2)) (3 / 2)) : cov.acceleration γ t = 0 :=
    (hread t ht).1
  refine ⟨⟨γ, hvel, _, isOpen_Ioo, isPreconnected_Ioo, hs01, fun t ht ↦ ⟨hγ2 t, hgeo t ht⟩⟩, ?_⟩
  rw [← hvel, cov.exp_eq isOpen_Ioo isPreconnected_Ioo hs01 (fun t _ ↦ hγ2 t) hgeo]
  change γ 1 = (extChartAt I p).symm (Φ (1, q)).1
  rw [← (hread 1 hK1).2.1, (extChartAt I p).left_inv (by rw [extChartAt_source]; exact hγs 1)]

/-- The exponential map along rays near the zero vector at an interior point `p`, in the chart at
`p`: the flow `Φ` of the quadratic spray `(z, w) ↦ (w, -Γ(z)(w, w))` of the connection
coefficients, `C^n` on `(-3, 3) × V` for an open `V ∋ (φ p, 0)` and with positions in the
interior of the chart image, reads `t ↦ exp (t v)` for `|t| < 3 / 2` and every tangent vector `v`
whose chart and frame readout `(φ v.proj, eT v)` lies in `V`. -/
lemma exists_exp_smul_eq_extChartAt_symm (hn : 1 ≤ n) {p : M} (hp : I.IsInteriorPoint p) :
    ∃ V : Set (E × E), IsOpen V ∧ (extChartAt I p p, 0) ∈ V ∧ ∃ Φ : ℝ × (E × E) → E × E,
      ContDiffOn ℝ n Φ (Ioo (-3) 3 ×ˢ V) ∧
      (∀ q ∈ Ioo (-3) 3 ×ˢ V, (Φ q).1 ∈ interior (extChartAt I p).target) ∧
      (∀ q ∈ V, Φ (0, q) = q) ∧
      (∀ q ∈ V, ∀ t ∈ Ioo (-3) 3, HasDerivAt (fun t ↦ Φ (t, q))
        ((Φ (t, q)).2, -cov.connectionCoeff p (Φ (t, q)).1 (Φ (t, q)).2 (Φ (t, q)).2) t) ∧
      ∀ v : TangentBundle I M, v.proj ∈ (chartAt H p).source →
        (extChartAt I p v.proj, (trivializationAt E (TangentSpace I) p v).2) ∈ V →
          ∀ t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2),
            (⟨v.proj, t • v.2⟩ : TangentBundle I M) ∈ cov.expDomain ∧
            cov.exp ⟨v.proj, t • v.2⟩ = (extChartAt I p).symm
              (Φ (t, (extChartAt I p v.proj, (trivializationAt E (TangentSpace I) p v).2))).1 := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hn2 : (n : ℕ∞ω) + 1 ≤ n + 2 := add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) _
  have : IsManifold I (n + 1) M := IsManifold.of_le (n := n + 2) hn2
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hninf : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have : ContMDiffCovariantDerivative cov 1 := ContMDiffCovariantDerivative.of_le cov hn1 hninf
  have hΓ : ContDiffOn ℝ n (cov.connectionCoeff p) (interior (extChartAt I p).target) :=
    (cov.contDiffOn_connectionCoeff (n := n) hninf p).mono fun z hz ↦
      ⟨interior_subset hz, by simpa using (extChartAt I p).map_target (interior_subset hz)⟩
  obtain ⟨V, hV, hV0, Φ, hΦ, hΦU, hΦ0, hΦd⟩ :=
    hΓ.exists_contDiffOn_spray_flow hn isOpen_interior (I.isInteriorPoint_iff.mp hp)
      (T := 3) (by norm_num)
  refine ⟨V, hV, hV0, Φ, hΦ, hΦU, hΦ0, hΦd, fun v hvs hvV t ht ↦ ?_⟩
  set eT := trivializationAt E (TangentSpace I) p with heT
  set q : E × E := (extChartAt I p v.proj, (eT v).2) with hq
  obtain ⟨γ, hγ2, hγs, hread⟩ := cov.exists_acceleration_eq_zero_of_hasDerivAt (x := p)
    (z := fun t ↦ (Φ (t, q)).1) (w := fun t ↦ (Φ (t, q)).2) (δ := 3) (by norm_num)
    (fun t ht ↦ interior_subset (hΦU (t, q) ⟨ht, hvV⟩))
    (fun t ht ↦ (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hΦd q hvV t ht))
    (fun t ht ↦ (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hΦd q hvV t ht))
  have hK0 : (0 : ℝ) ∈ Ioo (-(3 / 2)) (3 / 2) := ⟨by norm_num, by norm_num⟩
  obtain ⟨-, hz0, hv0⟩ := hread 0 hK0
  rw [hΦ0 q hvV] at hz0 hv0
  have hγ0 : γ 0 = v.proj :=
    (extChartAt I p).injOn (by rw [extChartAt_source]; exact hγs 0)
      (by rw [extChartAt_source]; exact hvs) hz0
  have hvs' : v.proj ∈ eT.baseSet := by simpa [heT] using hvs
  have hvel : velocity I γ 0 = v := by
    rw [hv0, hγ0]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    rw [Trivialization.symmL_apply _ hvs']
    exact eT.symm_proj_apply v hvs'
  have hgeo (t : ℝ) (ht : t ∈ Ioo (-(3 / 2)) (3 / 2)) : cov.acceleration γ t = 0 :=
    (hread t ht).1
  have hD := cov.subset_geodesicDomain isOpen_Ioo isPreconnected_Ioo hK0 (fun t _ ↦ hγ2 t) hgeo
  rw [hvel] at hD
  have hexp := cov.exp_smul_velocity isOpen_Ioo isPreconnected_Ioo hK0 (fun t _ ↦ hγ2 t) hgeo ht
  have hpt : (⟨γ 0, t • (velocity I γ 0).2⟩ : TangentBundle I M) = ⟨v.proj, t • v.2⟩ := by
    rw [hvel, hγ0]
  rw [hpt] at hexp
  refine ⟨(cov.maximalGeodesic_eq_expAt (hD ht)).1, hexp.trans ?_⟩
  rw [← (hread t ht).2.1, (extChartAt I p).left_inv (by rw [extChartAt_source]; exact hγs t)]

/-- The exponential map is `C^n` near the zero section over the interior (compare O'Neill, Lemma
3.27): for a `C^n` connection on a `C^(n+2)` manifold (`1 ≤ n`) and an interior point `p`, there
is an open neighbourhood of the zero vector `0_p` in `TM`, contained in `expDomain`, on which `exp`
is `C^n` jointly in the foot point and the vector. -/
lemma exists_contMDiffOn_exp (hn : 1 ≤ n) {p : M} (hp : I.IsInteriorPoint p) :
    ∃ W : Set (TangentBundle I M), IsOpen W ∧ (⟨p, 0⟩ : TangentBundle I M) ∈ W ∧
      W ⊆ cov.expDomain ∧ ContMDiffOn I.tangent I n cov.exp W := by
  obtain ⟨V, hV, hV0, X, hX, hXT, hexp⟩ := cov.exists_exp_eq_extChartAt_symm hn hp
  have : IsManifold I n M := IsManifold.of_le (n := n + 2) le_self_add
  have : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := n + 2) (add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) _)
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  set φ := extChartAt I p with hφ
  set eT := trivializationAt E (TangentSpace I) p with heT
  set g : TangentBundle I M → E × E := fun v ↦ (φ v.proj, (eT v).2) with hg
  have hsrc (v : TangentBundle I M) : v ∈ eT.source ↔ v.proj ∈ (chartAt H p).source := by
    simp [heT]
  have hgs : ContMDiffOn I.tangent 𝓘(ℝ, E × E) n g eT.source := by
    refine ContMDiffOn.prodMk_space ?_ ?_
    · exact (contMDiffOn_extChartAt (n := n)).comp
        ((Bundle.contMDiff_proj (TangentSpace I : M → Type _)).contMDiffOn)
        fun v hv ↦ (hsrc v).mp hv
    · exact contMDiff_snd.comp_contMDiffOn eT.contMDiffOn
  set W := eT.source ∩ g ⁻¹' V with hW
  have hpW : (⟨p, 0⟩ : TangentBundle I M) ∈ W := by
    refine ⟨(hsrc _).mpr (mem_chart_source H p), ?_⟩
    have h0 : (eT ⟨p, 0⟩).2 = 0 := by
      rw [← eT.continuousLinearMapAt_apply_of_mem (R := ℝ) (by simp [heT]), map_zero]
    simpa [hg, h0] using hV0
  refine ⟨W, hgs.continuousOn.isOpen_inter_preimage eT.open_source hV, hpW, fun v hv ↦ ?_, ?_⟩
  · obtain ⟨γ, hvel, s, hs, hsc, hs01, hgeo⟩ := (hexp v ((hsrc v).mp hv.1) hv.2).1
    exact hvel ▸ cov.velocity_mem_expDomain hs hsc hs01 (fun t ht ↦ (hgeo t ht).1)
      fun t ht ↦ (hgeo t ht).2
  refine ((contMDiffOn_extChartAt_symm (n := n) p).comp
    (hX.contMDiffOn.comp (hgs.mono inter_subset_left) fun v hv ↦ hv.2) fun v hv ↦ hXT hv.2).congr
    fun v hv ↦ (hexp v ((hsrc v).mp hv.1) hv.2).2

end

end Chart

/-!
## F. The differential at the origin
-/

section Differential

variable [T2Space M] [IsManifold I 3 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative cov 1]

public section

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M] in
/-- The frame at `p` reads the tangent vectors at `p` identically. -/
lemma _root_.TangentBundle.trivializationAt_mk_self_snd [IsManifold I 1 M] (p : M)
    (w : TangentSpace I p) :
    (trivializationAt E (TangentSpace I) p ⟨p, w⟩).2 = w := by
  change tangentCoordChange I p p p w = w
  exact tangentCoordChange_self (mem_extChartAt_source p)

/-- The differential of $\exp_p$ at `0`, for an interior point `p`, is the identity, read in the
chart at `p`, whose frame reads the tangent space at `p` identically
(`TangentBundle.trivializationAt_mk_self_snd`). -/
lemma hasFDerivAt_extChartAt_exp {p : M} (hp : I.IsInteriorPoint p) :
    HasFDerivAt (fun w : E ↦ extChartAt I p (cov.exp ⟨p, w⟩)) (ContinuousLinearMap.id ℝ E) 0 := by
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := by
    rw [(by norm_num : (((1 : ℕ∞) : ℕ∞ω) + 2) = 3)]; infer_instance
  have : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) := ‹ContMDiffCovariantDerivative cov 1›
  obtain ⟨V, hV, hV0, Φ, hΦ, hΦU, hΦ0, hΦd, hexp⟩ :=
    cov.exists_exp_smul_eq_extChartAt_symm (n := 1) le_rfl hp
  set z₀ := extChartAt I p p with hz₀
  set G : E → E := fun w ↦ (Φ (1, (z₀, w))).1 with hGdef
  have hpw (w : E) := TangentBundle.trivializationAt_mk_self_snd (I := I) p w
  have h1 : (1 : ℝ) ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) := ⟨by norm_num, by norm_num⟩
  -- along the ray of `w`, `exp_p` is the flow read in the chart
  have hline (w : E) (hw : (z₀, w) ∈ V) (t : ℝ) (ht : t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2)) :
      extChartAt I p (cov.exp ⟨p, t • w⟩) = (Φ (t, (z₀, w))).1 := by
    have h : cov.exp ⟨p, t • w⟩ = (extChartAt I p).symm (Φ (t, (z₀, w))).1 := by
      have h' := (hexp ⟨p, w⟩ (mem_chart_source H p) (by rw [hpw]; exact hw) t ht).2
      rwa [hpw] at h'
    rw [h]
    exact (extChartAt I p).right_inv
      (interior_subset (hΦU _ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hw⟩))
  have hfib : ∀ᶠ w : E in 𝓝 0, (z₀, w) ∈ V :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hV.mem_nhds hV0)
  have hrep : ∀ᶠ w : E in 𝓝 0, extChartAt I p (cov.exp ⟨p, w⟩) = G w := by
    filter_upwards [hfib] with w hw
    simpa using hline w hw 1 h1
  have hΦ1 : DifferentiableAt ℝ Φ (1, (z₀, 0)) :=
    (hΦ.contDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨⟨by norm_num, by norm_num⟩, hV0⟩))
      |>.differentiableAt one_ne_zero
  have hG : DifferentiableAt ℝ G 0 :=
    (hΦ1.comp (0 : E) ((differentiableAt_const _).prodMk
      ((differentiableAt_const z₀).prodMk differentiableAt_id))).fst
  -- the derivative in the direction of `w`, for `(φ p, w) ∈ V`
  have hdir (w : E) (hw : (z₀, w) ∈ V) : fderiv ℝ G 0 w = w := by
    have ht : Tendsto (fun t : ℝ ↦ t • w) (𝓝 0) (𝓝 0) :=
      (continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • w).tendsto' 0 0
        (zero_smul ℝ w)
    have hcomp : HasDerivAt (fun t : ℝ ↦ G (t • w)) (fderiv ℝ G 0 w) 0 := by
      have h := hG.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) (f := fun t : ℝ ↦ t • w)
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w) (zero_smul ℝ w).symm
      simpa [Function.comp_def] using h
    have hflow : HasDerivAt (fun t : ℝ ↦ (Φ (t, (z₀, w))).1) w 0 := by
      have h := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hΦd _ hw 0 ⟨by norm_num, by norm_num⟩)
      simpa [Function.comp_def, hΦ0 _ hw] using h
    have heq : (fun t : ℝ ↦ G (t • w)) =ᶠ[𝓝 0] fun t ↦ (Φ (t, (z₀, w))).1 := by
      filter_upwards [ht.eventually hrep,
        Ioo_mem_nhds (by norm_num : (-(3 / 2) : ℝ) < 0) (by norm_num : (0 : ℝ) < 3 / 2)]
        with t h2 ht'
      rw [← h2, hline w hw t ht']
    exact hcomp.unique (hflow.congr_of_eventuallyEq heq)
  have hD : fderiv ℝ G 0 = ContinuousLinearMap.id ℝ E := by
    ext w
    obtain ⟨c, hcV, hc0⟩ : ∃ c : ℝ, (z₀, c • w) ∈ V ∧ c ≠ 0 := by
      have hc : Continuous fun c : ℝ ↦ (z₀, c • w) :=
        continuous_const.prodMk (continuous_id.smul continuous_const)
      have h : ∀ᶠ c : ℝ in 𝓝[≠] 0, (z₀, c • w) ∈ V :=
        nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hV0))
      exact (h.and self_mem_nhdsWithin).exists
    have h := hdir (c • w) hcV
    rw [map_smul] at h
    simpa using smul_right_injective E hc0 h
  exact ((hG.hasFDerivAt).congr_of_eventuallyEq hrep).congr_fderiv hD

/-- Near the origin of the tangent space at `p`, $\exp_p$ stays in the chart at `p`, boundary
points included: within its domain $\exp_p$ is continuous at `0`
(`CovariantDerivative.mdifferentiableOn_expAt`), and off it it takes the value `p`. -/
lemma eventually_exp_mem_chart_source (p : M) :
    ∀ᶠ w : E in 𝓝 0, cov.exp ⟨p, w⟩ ∈ (chartAt H p).source := by
  have hc : ContinuousWithinAt (fun w : E ↦ cov.exp ⟨p, w⟩) (cov.expDomainAt p) 0 :=
    ((cov.mdifferentiableOn_expAt p).continuousOn) 0 (cov.zero_mem_expDomainAt p)
  have h0 : cov.exp ⟨p, (0 : E)⟩ = p := cov.exp_zero p
  have hs : (chartAt H p).source ∈ 𝓝 (cov.exp ⟨p, (0 : E)⟩) := by
    rw [h0]
    exact (chartAt H p).open_source.mem_nhds (mem_chart_source H p)
  filter_upwards [eventually_nhdsWithin_iff.1 (hc hs)] with w hw
  by_cases hd : (w : TangentSpace I p) ∈ cov.expDomainAt p
  · exact hw hd
  · rw [cov.exp_of_notMem hd]
    exact mem_chart_source H p

/-- The differential of $\exp_p$ at the origin, for an interior point `p`, is the identity of the
model space `E` (from the proof of O'Neill, Proposition 3.30). -/
lemma hasMFDerivAt_exp_zero {p : M} (hp : I.IsInteriorPoint p) :
    HasMFDerivAt 𝓘(ℝ, E) I (fun w : E ↦ cov.exp ⟨p, w⟩) 0 (ContinuousLinearMap.id ℝ E) := by
  have hφ := cov.hasFDerivAt_extChartAt_exp hp
  have h0 : cov.exp ⟨p, (0 : E)⟩ = p := cov.exp_zero p
  refine ⟨?_, ?_⟩
  · have hc : ContinuousAt ((extChartAt I p).symm ∘ fun w : E ↦ extChartAt I p (cov.exp ⟨p, w⟩))
        0 := by
      refine ContinuousAt.comp_of_eq ?_ hφ.continuousAt (by rw [h0])
      exact continuousAt_extChartAt_symm p
    refine hc.congr ?_
    filter_upwards [cov.eventually_exp_mem_chart_source p] with w hw
    exact (extChartAt I p).left_inv (by rwa [extChartAt_source])
  · simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id_eq]
    rw [h0, hasFDerivWithinAt_univ]
    exact hφ

end

end Differential

/-!
## G. Normal neighbourhoods
-/

section Normal

variable [T2Space M] [IsManifold I 3 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  {n : ℕ∞} [IsManifold I (n + 2) M] [ContMDiffCovariantDerivative cov n]

public section

/-- Normal neighbourhoods (O'Neill, Proposition 3.30): for a `C^n` connection on a `C^{n+2}`
manifold, `1 ≤ n`, and an interior point `p`, $\exp_p$ restricts to a `C^n` diffeomorphism from a
ball around the origin of the model space `E`, a star-shaped neighbourhood of `0`, onto an open
neighbourhood of `p`. -/
lemma exists_partialDiffeomorph_exp (hn : 1 ≤ n) {p : M} (hp : I.IsInteriorPoint p) :
    ∃ r > (0 : ℝ), ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M n, Φ.source = ball 0 r ∧
      (Φ : E → M) = fun w : E ↦ cov.exp ⟨p, w⟩ := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hninf : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have : IsManifold I n M := IsManifold.of_le (n := n + 2) le_self_add
  have : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := n + 2) (add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) _)
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivative cov 1 := ContMDiffCovariantDerivative.of_le cov hn1 hninf
  obtain ⟨V, hV, hV0, X, hX, hXT, hexp⟩ := cov.exists_exp_eq_extChartAt_symm hn hp
  set φ := extChartAt I p with hφ
  set z₀ := φ p with hz₀
  set G : E → E := fun w ↦ X (z₀, w) with hGdef
  set Vf : Set E := (fun w : E ↦ (z₀, w)) ⁻¹' V with hVf
  have hVfo : IsOpen Vf := hV.preimage (continuous_const.prodMk continuous_id)
  have h0Vf : (0 : E) ∈ Vf := hV0
  have hGd : ContDiffOn ℝ n G Vf :=
    hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun w hw ↦ hw
  have hGT (w : E) (hw : w ∈ Vf) : G w ∈ φ.target := hXT hw
  have hrep (w : E) (hw : w ∈ Vf) : cov.exp ⟨p, w⟩ = φ.symm (G w) := by
    have hpw := TangentBundle.trivializationAt_mk_self_snd (I := I) p w
    rw [(hexp ⟨p, w⟩ (mem_chart_source H p) (by rw [hpw]; exact hw)).2, hpw]
  -- the differential of `G` at `0` is the identity
  have hGid : HasFDerivAt G ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0 := by
    refine (cov.hasFDerivAt_extChartAt_exp hp).congr_of_eventuallyEq ?_
    filter_upwards [hVfo.mem_nhds h0Vf] with w hw
    rw [hrep w hw]
    exact (φ.right_inv (hGT w hw)).symm
  have hG0 : ContDiffAt ℝ n G 0 := hGd.contDiffAt (hVfo.mem_nhds h0Vf)
  have hn0 : (n : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one hn1).ne'
  set e := hG0.toOpenPartialHomeomorph G hGid hn0 with he
  have hecoe : (e : E → E) = G := rfl
  -- the differential of `G` stays invertible near `0`
  have hinv : ∀ᶠ w in 𝓝 (0 : E), (fderiv ℝ G w).IsInvertible := by
    have hc := (hGd.continuousOn_fderiv_of_isOpen hVfo hn1).continuousAt (hVfo.mem_nhds h0Vf)
    have h0 : (fderiv ℝ G 0).IsInvertible := by
      rw [hGid.fderiv]
      exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
    exact hc.eventually h0.eventually_nhds
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp (inter_mem (hVfo.mem_nhds h0Vf)
    (inter_mem (e.open_source.mem_nhds (hG0.mem_toOpenPartialHomeomorph_source hGid hn0)) hinv))
  set B := ball (0 : E) r with hB
  have hBVf (w : E) (hw : w ∈ B) : w ∈ Vf := (hrB hw).1
  have hBe (w : E) (hw : w ∈ B) : w ∈ e.source := (hrB hw).2.1
  -- the inverse is `C^n` on the image of `B`
  have hes : ContDiffOn ℝ n e.symm (e.target ∩ e.symm ⁻¹' B) := by
    intro y hy
    obtain ⟨f₀, hf₀⟩ := (hrB hy.2).2.2
    have hGx : ContDiffAt ℝ n G (e.symm y) := hGd.contDiffAt (hVfo.mem_nhds (hBVf _ hy.2))
    have hd : HasFDerivAt e (f₀ : E →L[ℝ] E) (e.symm y) := by
      rw [hecoe, hf₀]
      exact (hGx.differentiableAt (by exact_mod_cast hn0)).hasFDerivAt
    exact (e.contDiffAt_symm hy.1 hd hGx).contDiffWithinAt
  refine ⟨r, hr, {
    toFun := fun w ↦ cov.exp ⟨p, w⟩
    invFun := fun y ↦ e.symm (φ y)
    source := B
    target := φ.source ∩ φ ⁻¹' (e.target ∩ e.symm ⁻¹' B)
    map_source' := fun w hw ↦ by
      rw [hrep w (hBVf w hw)]
      refine ⟨φ.map_target (hGT w (hBVf w hw)), ?_, ?_⟩
      · rw [φ.right_inv (hGT w (hBVf w hw))]
        exact e.map_source (hBe w hw)
      · rw [Set.mem_preimage, φ.right_inv (hGT w (hBVf w hw))]
        change e.symm (e w) ∈ B
        rw [e.left_inv (hBe w hw)]
        exact hw
    map_target' := fun y hy ↦ hy.2.2
    left_inv' := fun w hw ↦ by
      rw [hrep w (hBVf w hw), φ.right_inv (hGT w (hBVf w hw))]
      exact e.left_inv (hBe w hw)
    right_inv' := fun y hy ↦ by
      rw [hrep _ (hBVf _ hy.2.2)]
      change φ.symm (e (e.symm (φ y))) = y
      rw [e.right_inv hy.2.1, φ.left_inv hy.1]
    open_source := isOpen_ball
    open_target := (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      (e.isOpen_inter_preimage_symm isOpen_ball)
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ }, rfl, rfl⟩
  · refine ((contMDiffOn_extChartAt_symm (n := n) p).comp (hGd.mono hBVf).contMDiffOn
      fun w hw ↦ hGT w (hBVf w hw)).congr fun w hw ↦ hrep w (hBVf w hw)
  · exact hes.contMDiffOn.comp (contMDiffOn_extChartAt.mono fun y hy ↦ by
      rw [← extChartAt_source (I := I)]; exact hy.1) fun y hy ↦ hy.2

/-- $\exp_p$ is a local diffeomorphism at the origin of the model space `E`, for a `C^n`
connection on a `C^{n+2}` manifold, `1 ≤ n`, and an interior point `p`. -/
lemma isLocalDiffeomorphAt_exp (hn : 1 ≤ n) {p : M} (hp : I.IsInteriorPoint p) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I n (fun w : E ↦ cov.exp ⟨p, w⟩) 0 := by
  obtain ⟨r, hr, Φ, hΦs, hΦ⟩ := cov.exists_partialDiffeomorph_exp hn hp
  have hx : (0 : E) ∈ Φ.source := by rw [hΦs]; exact mem_ball_self hr
  exact hΦ ▸ PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ, E) I n Φ hx

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I (n + 2) M]
  [ContMDiffCovariantDerivative cov n] in
/-- Radial geodesics are straight lines in normal coordinates (the radial geodesics of O'Neill,
Proposition 3.31): if $\exp_p$ agrees on `ball 0 r` with a partial diffeomorphism `Φ` of source
`ball 0 r` (as in `exists_partialDiffeomorph_exp`), then `Φ⁻¹` sends $\exp_p(t v)$ to `t • v`
for `v ∈ ball 0 r` and `|t| ≤ 1`. -/
lemma symm_exp_smul {p : M} {r : ℝ} {Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M n}
    (hΦs : Φ.source = ball 0 r) (hΦ : EqOn (fun w : E ↦ cov.exp ⟨p, w⟩) Φ (ball 0 r)) {v : E}
    (hv : v ∈ ball (0 : E) r) {t : ℝ} (ht : |t| ≤ 1) :
    Φ.symm (cov.exp ⟨p, t • v⟩) = t • v := by
  have htv : t • v ∈ ball (0 : E) r := by
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_eq_abs]
    calc |t| * ‖v‖ ≤ 1 * ‖v‖ := by gcongr
      _ < r := by rwa [one_mul]
  have h1 : cov.exp ⟨p, t • v⟩ = Φ (t • v) := hΦ htv
  rw [h1]
  exact Φ.left_inv (by rw [hΦs]; exact htv)

end

end Normal

end CovariantDerivative
