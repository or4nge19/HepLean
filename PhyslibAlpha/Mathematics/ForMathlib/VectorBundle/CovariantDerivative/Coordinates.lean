/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LocalConnectionFormSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackTorsion
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackWithin
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Tensor
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.VectorValued

/-!
# Connections and their curvature in a chart

Let `∇` be a connection on a vector bundle `V → M`.

## i. Overview

In the chart `φ = extChartAt I x₀` of `M` and
the frame `e = trivializationAt F V x₀` of `V`, both centred at `x₀`, the local connection form
$\Gamma_e$ of `∇` (`CovariantDerivative.localConnectionForm`) is read as a function of the chart
coordinate `z = φ x`: its *connection coefficients* `Γ(z)(u, w) ∈ F` are the frame readout of
$\nabla_{\partial_u} \sigma_w$ at `φ⁻¹ z`, for the coordinate field $\partial_u$ and the frame
section $\sigma_w$. On the tangent bundle these are the Christoffel symbols of `∇` in the chart
(O'Neill, Definition 3.12, here for any connection); for a Levi-Civita connection they are given by
the Koszul formula
(`CovariantDerivative.IsPseudoLeviCivitaConnection.connectionCoeff_eq_christoffel`).

The covariant derivative is the coordinate derivative plus the coefficients (O'Neill,
Proposition 3.13(1)), and the curvature tensor is
`R(∂_u, ∂_v)σ_w = ∂_u Γ(v, w) - ∂_v Γ(u, w) + Γ(u, Γ(v, w)) - Γ(v, Γ(u, w))`
(O'Neill, Lemma 3.38, with the sign `R = -R^{O'Neill}` of `CovariantDerivative.curvature`).
The coordinate fields commute (`Bundle.Trivialization.flatCovariantDerivative_sub`), so no
bracket term appears.

* `CovariantDerivative.connectionCoeff`: the connection coefficients of a connection in the chart
  and frame at `x₀`, as a function of the chart coordinate.

**Implementation notes**

O'Neill states Proposition 3.13(1) and Lemma 3.38 for the Levi-Civita connection of a
semi-Riemannian manifold; here they hold for every connection on every finite-rank bundle, with
no metric or torsion condition. The derivative formula uses boundarylessness of the manifold.
The curvature formula uses a boundaryless model. The pullback formulas use derivatives within
a set and need no such assumption.

## ii. Key results

* `Bundle.Trivialization.contDiffOn_continuousLinearMapAt_extChartAt_symm`: frame readouts of
  `C^n` sections are `C^n` functions of the chart coordinate.
* `CovariantDerivative.connectionCoeff_apply`, `CovariantDerivative.connectionCoeff_apply_eq_cov`:
  the coefficients read the local connection form, equivalently `∇_{∂_u} σ_w`.
* `CovariantDerivative.contDiffOn_connectionCoeff`: a `C^n` connection has `C^n` coefficients.
* `CovariantDerivative.continuousLinearMapAt_apply_eq_connectionCoeff`: the covariant
  derivative in coordinates (O'Neill, Proposition 3.13(1)).
* `CovariantDerivative.continuousLinearMapAt_pullbackWithin_eq_connectionCoeff` and
  `CovariantDerivative.continuousLinearMapAt_pullbackWithin_self` give the pullback formulas
  within a parameter set, including at corners of either manifold.
* `CovariantDerivative.continuousLinearMapAt_curvatureTensor`: the curvature tensor in
  coordinates, for any connection (O'Neill, Lemma 3.38).

## iii. Table of contents

- A. Connections and their curvature in a chart
- B. Readouts in a chart
- C. Connection coefficients
- D. Regularity
- E. The covariant derivative and the curvature in coordinates

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Definition 3.12, Proposition 3.13, Lemma 3.38).
-/

/-!
## A. Connections and their curvature in a chart
-/

open Bundle (TotalSpace Trivialization)
open FiberBundle Set Filter NormedSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

public section

/-- On a boundaryless manifold every extended chart has open target. The assertion follows
from chart independence of interior points, even for a model with corners. -/
lemma BoundarylessManifold.isOpen_extChartAt_target {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {D : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    {J : ModelWithCorners 𝕜 D H} [IsManifold J 1 M] [BoundarylessManifold J M] (p : M) :
    IsOpen (extChartAt J p).target := by
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ mem_interior_iff_mem_nhds.mp ?_
  have hx : (extChartAt J p).symm z ∈ (chartAt H p).source := by
    simpa using (extChartAt J p).map_target hz
  have he : extChartAt J p ((extChartAt J p).symm z) ∈ interior (extChartAt J p).target :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := J) (n := 1) one_ne_zero
      (chart_mem_atlas H p) hx).1 BoundarylessManifold.isInteriorPoint
  rwa [(extChartAt J p).right_inv hz] at he

end

/-!
## B. Readouts in a chart
-/

namespace Bundle.Trivialization

public section

/-- A section that is `C^n` on an open subset `t` of the base set of `e` has `C^n` coordinates in
`e`, as a function of the chart coordinate on the chart image of `t`. -/
lemma contDiffOn_continuousLinearMapAt_extChartAt_symm {n : ℕ∞ω} [IsManifold I n M]
    [ContMDiffVectorBundle n F V I] (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    {t : Set M} (ht : IsOpen t) (hte : t ⊆ e.baseSet) (x₀ : M) {σ : Π x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n (T% σ) t) :
    ContDiffOn ℝ n (fun z ↦ e.continuousLinearMapAt ℝ ((extChartAt I x₀).symm z)
        (σ ((extChartAt I x₀).symm z)))
      ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' t) := by
  have hr : ContMDiffOn I 𝓘(ℝ, F) n (fun x ↦ e.continuousLinearMapAt ℝ x (σ x)) t :=
    ((e.contMDiffOn_section_iff ht hte).mp hσ).congr fun x hx ↦
      e.continuousLinearMapAt_apply_of_mem ℝ (hte hx) (σ x)
  rw [← contMDiffOn_iff_contDiffOn]
  exact hr.comp ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left) fun _ hz ↦ hz.2

end

end Bundle.Trivialization

public section

/-- The derivative of `g ∘ extChartAt I x₀` along `v` is the derivative of `g` along the chart
coordinates of `v`, for `g` differentiable at the chart point. -/
lemma mvfderiv_comp_extChartAt [IsManifold I 1 M] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : E → G} {x₀ x : M} (hx : x ∈ (chartAt H x₀).source)
    (hg : DifferentiableAt ℝ g (extChartAt I x₀ x)) (v : TangentSpace I x) :
    mvfderiv I (g ∘ extChartAt I x₀) x v =
      fderiv ℝ g (extChartAt I x₀ x)
        ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v) := by
  rw [mvfderiv_comp_apply x hg.mdifferentiableAt (mdifferentiableAt_extChartAt hx),
    mvfderiv_eq_fderiv, VectorField.mfderiv_extChartAt_apply_eq_trivializationAt hx]
  rfl

/-- Differentiating a vector-valued function in the inverse chart, including
at boundary points, recovers its intrinsic derivative on coordinate vectors. -/
lemma fderivWithin_comp_extChartAt_symm [IsManifold I 1 M] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : M → G} {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target) (hg : MDiffAt g ((extChartAt I x₀).symm z))
    (v : TangentSpace I ((extChartAt I x₀).symm z)) :
    fderivWithin ℝ (g ∘ (extChartAt I x₀).symm) (range I) z
        ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ
          ((extChartAt I x₀).symm z) v) = mvfderiv I g ((extChartAt I x₀).symm z) v := by
  have hx : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa using (extChartAt I x₀).map_target hz
  rw [← VectorField.mfderiv_extChartAt_apply_eq_trivializationAt hx]
  refine (DFunLike.congr_fun (mfderivWithin_eq_fderivWithin
    (f := g ∘ (extChartAt I x₀).symm) (s := range I) (x := z)) _).symm.trans ?_
  rw [mfderiv_comp_mfderivWithin z hg (mdifferentiableWithinAt_extChartAt_symm hz)
    (I.uniqueMDiffOn z (extChartAt_target_subset_range x₀ hz))]
  exact congrArg (mfderiv I 𝓘(ℝ, G) g ((extChartAt I x₀).symm z))
    (DFunLike.congr_fun (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz) v)

end

/-!
## C. Connection coefficients
-/

namespace CovariantDerivative

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiniteDimensional ℝ F]

section Basic

variable [ContMDiffVectorBundle 1 F V I] [IsManifold I 1 M]

@[expose] public section

/-- The *connection coefficients* of `cov` in the chart and frame at `x₀`, as a function of the
chart coordinate `z`: `Γ(z)(u, w)` is the readout in `trivializationAt F V x₀` of the local
connection form at `φ⁻¹ z` (`φ = extChartAt I x₀`) evaluated on the frame vector of `w` and the
coordinate vector of `u`, that is of `∇_{∂_u} σ_w`. On the tangent bundle these are the
Christoffel symbols `Γ^k_{ij}` of O'Neill's Definition 3.12, for any connection. -/
noncomputable def connectionCoeff (cov : CovariantDerivative I F V) (x₀ : M) (z : E) :
    E →L[ℝ] F →L[ℝ] F :=
  (inCoordinates F V (E →L[ℝ] F) (fun x ↦ TangentSpace I x →L[ℝ] V x) x₀
    ((extChartAt I x₀).symm z) x₀ ((extChartAt I x₀).symm z)
    (localConnectionForm I (trivializationAt F V x₀) cov.isCovariantDerivativeOn
      ((extChartAt I x₀).symm z))).flip

end

public section

variable (cov : CovariantDerivative I F V) {x₀ x : M}

/-- The coefficients read the local connection form on the frame and coordinate vectors. -/
lemma connectionCoeff_apply (hx : x ∈ (chartAt H x₀).source)
    (hxV : x ∈ (trivializationAt F V x₀).baseSet) (u : E) (w : F) :
    cov.connectionCoeff x₀ (extChartAt I x₀ x) u w =
      (trivializationAt F V x₀).continuousLinearMapAt ℝ x
        (localConnectionForm I (trivializationAt F V x₀) cov.isCovariantDerivativeOn x
          ((trivializationAt F V x₀).symmL ℝ x w)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x u)) := by
  have hx' : (extChartAt I x₀).symm (extChartAt I x₀ x) = x :=
    (extChartAt I x₀).left_inv (by rwa [extChartAt_source])
  have hxT : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  rw [connectionCoeff, hx', flip_apply, inCoordinates_apply_eq₂ hxV hxT hxV]
  simp only [Bundle.Trivialization.continuousLinearMapAt_apply,
    Bundle.Trivialization.symmL_apply _ hxV, Bundle.Trivialization.symmL_apply _ hxT]

/-- The connection coefficients are the covariant derivatives of the frame sections along the
coordinate fields: `Γ(u, w)` reads `∇_{∂_u} σ_w`. -/
lemma connectionCoeff_apply_eq_cov (hx : x ∈ (chartAt H x₀).source)
    (hxV : x ∈ (trivializationAt F V x₀).baseSet) (u : E) (w : F) :
    cov.connectionCoeff x₀ (extChartAt I x₀ x) u w =
      (trivializationAt F V x₀).continuousLinearMapAt ℝ x
        (cov (fun y ↦ (trivializationAt F V x₀).symmL ℝ y w) x
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x u)) := by
  rw [connectionCoeff_apply cov hx hxV, localConnectionForm_symmL I _ _ hxV]

/-- The covariant derivative of the frame section $\sigma_w$ along any `u` reads `Γ(u, w)`. -/
lemma continuousLinearMapAt_apply_symmL (hx : x ∈ (chartAt H x₀).source)
    (hxV : x ∈ (trivializationAt F V x₀).baseSet) (w : F) (u : TangentSpace I x) :
    (trivializationAt F V x₀).continuousLinearMapAt ℝ x
        (cov (fun y ↦ (trivializationAt F V x₀).symmL ℝ y w) x u) =
      cov.connectionCoeff x₀ (extChartAt I x₀ x)
        ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x u) w := by
  rw [connectionCoeff_apply_eq_cov cov hx hxV,
    Bundle.Trivialization.symmL_continuousLinearMapAt _ (by simpa using hx)]

end

/-!
## D. Regularity
-/

public section

variable [FiniteDimensional ℝ E] [T2Space M]

/-- A `C^n` connection, `n + 1 ≤ ∞`, has `C^n` coefficients on the chart image of the frame
domain. -/
lemma contDiffOn_connectionCoeff {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [ContMDiffVectorBundle (n + 1) F V I] (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov n] (hn : n + 1 ≤ ∞) (x₀ : M) :
    ContDiffOn ℝ n (cov.connectionCoeff x₀)
      ((extChartAt I x₀).target ∩
        (extChartAt I x₀).symm ⁻¹' (trivializationAt F V x₀).baseSet) := by
  have : IsManifold I n M := .of_le (n := n + 1) le_self_add
  have : ContMDiffVectorBundle n F V I := .of_le (n := n + 1) le_self_add
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  set eV := trivializationAt F V x₀
  set eT := trivializationAt E (TangentSpace I) x₀
  set t := (chartAt H x₀).source ∩ eV.baseSet
  have ht : IsOpen t := (chartAt H x₀).open_source.inter eV.open_baseSet
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro w
  have hτ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F y (localConnectionForm I eV cov.isCovariantDerivativeOn y
        (eV.symmL ℝ y w) (eT.symmL ℝ y u))) t :=
    ((cov.contMDiffOn_localConnectionForm_of_contMDiff eV hn).mono
      inter_subset_right).clm_bundle_apply₂ ((eV.contMDiffOn_symmL_const w).mono inter_subset_right)
      ((eT.contMDiffOn_symmL_const u).mono (by simp [eT]))
  refine (eV.contDiffOn_continuousLinearMapAt_extChartAt_symm ht inter_subset_right x₀
    hτ).congr_mono (fun z hz ↦ ?_) fun z hz ↦ ⟨hz.1, ?_, hz.2⟩
  · have hzs : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
      simpa using (extChartAt I x₀).map_target hz.1
    have h := cov.connectionCoeff_apply hzs hz.2 u w
    rwa [(extChartAt I x₀).right_inv hz.1] at h
  · simpa using (extChartAt I x₀).map_target hz.1

end

/-!
## E. The covariant derivative and the curvature in coordinates
-/

public section

variable [BoundarylessManifold I M] (cov : CovariantDerivative I F V) {x₀ x : M}

omit [BoundarylessManifold I M] in
/-- The coordinate formula for a covariant derivative within the model range. -/
lemma continuousLinearMapAt_apply_eq_connectionCoeffWithin
    (hx : x ∈ (chartAt H x₀).source)
    (hxV : x ∈ (trivializationAt F V x₀).baseSet) {σ : Π x, V x} (hσ : MDiffAt (T% σ) x)
    (u : TangentSpace I x) :
    (trivializationAt F V x₀).continuousLinearMapAt ℝ x (cov σ x u) =
      fderivWithin ℝ (fun z ↦ (trivializationAt F V x₀).continuousLinearMapAt ℝ
          ((extChartAt I x₀).symm z) (σ ((extChartAt I x₀).symm z))) (range I) (extChartAt I x₀ x)
          ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x u) +
        cov.connectionCoeff x₀ (extChartAt I x₀ x)
          ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x u)
          ((trivializationAt F V x₀).continuousLinearMapAt ℝ x (σ x)) := by
  set eV := trivializationAt F V x₀
  set eT := trivializationAt E (TangentSpace I) x₀
  set φ := extChartAt I x₀
  have hxs : x ∈ φ.source := by rwa [extChartAt_source]
  have hxT : x ∈ eT.baseSet := by simpa [eT] using hx
  have hd := eV.mdifferentiableAt_continuousLinearMapAt_section hxV hσ
  have hg (z : E) (hz : z ∈ φ.target)
      (hg' : MDiffAt (fun y ↦ eV.continuousLinearMapAt ℝ y (σ y)) (φ.symm z))
      (v : TangentSpace I (φ.symm z)) :=
    fderivWithin_comp_extChartAt_symm hz hg' v
  have he := hg (φ x) (φ.map_source hxs)
  rw [φ.left_inv hxs] at he
  rw [eq_flatCovariantDerivative_add_localConnectionForm eV cov.isCovariantDerivativeOn hxV hσ,
    add_apply, map_add]
  congr 1
  · simp only [Bundle.Trivialization.flatCovariantDerivative, comp_apply]
    rw [eV.continuousLinearMapAt_symmL hxV, ← he hd u]
    rfl
  · rw [connectionCoeff_apply cov hx hxV, eV.symmL_continuousLinearMapAt hxV,
      eT.symmL_continuousLinearMapAt hxT]

/-- The covariant derivative in coordinates (O'Neill, Proposition 3.13(1)): the readout of
`∇_u σ` is the derivative of the readout of `σ`, as a function of the chart coordinate, along the
readout of `u`, plus `Γ(u, σ)`. -/
lemma continuousLinearMapAt_apply_eq_connectionCoeff (hx : x ∈ (chartAt H x₀).source)
    (hxV : x ∈ (trivializationAt F V x₀).baseSet) {σ : Π x, V x} (hσ : MDiffAt (T% σ) x)
    (u : TangentSpace I x) :
    (trivializationAt F V x₀).continuousLinearMapAt ℝ x (cov σ x u) =
      fderiv ℝ (fun z ↦ (trivializationAt F V x₀).continuousLinearMapAt ℝ
          ((extChartAt I x₀).symm z) (σ ((extChartAt I x₀).symm z))) (extChartAt I x₀ x)
          ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x u) +
        cov.connectionCoeff x₀ (extChartAt I x₀ x)
          ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x u)
          ((trivializationAt F V x₀).continuousLinearMapAt ℝ x (σ x)) := by
  have hs : x ∈ (extChartAt I x₀).source := by simpa using hx
  have hr : range I ∈ 𝓝 (extChartAt I x₀ x) :=
    mem_of_superset ((BoundarylessManifold.isOpen_extChartAt_target (J := I) x₀).mem_nhds
      ((extChartAt I x₀).map_source hs)) (extChartAt_target_subset_range _)
  rw [cov.continuousLinearMapAt_apply_eq_connectionCoeffWithin hx hxV hσ,
    fderivWithin_of_mem_nhds hr]

end

end Basic

public section

section Readout

variable (cov : CovariantDerivative I F V) [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : N → M} {u : Set N} {x : N}

/-- **The pullback connection within a set in coordinates.** Read in the chart and frame at `p`,
the covariant derivative within `u` is the derivative within `u` of the readout of the section,
plus the connection coefficients on the readouts of `df_u w` and of the section (O'Neill,
Proposition 3.13 (1), within `u`, along `f`). -/
lemma continuousLinearMapAt_pullbackWithin_eq_connectionCoeff {p : M}
    (hx : f x ∈ (chartAt H p).source) (hxV : f x ∈ (trivializationAt F V p).baseSet)
    {σ : Π y, V (f y)} (hu : UniqueMDiffWithinAt J u x)
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(ℝ, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x) (w : TangentSpace J x) :
    (trivializationAt F V p).continuousLinearMapAt ℝ (f x) (cov.pullbackWithin J f u σ x w) =
      mvfderivWithin J (fun y ↦ (trivializationAt F V p).continuousLinearMapAt ℝ (f y) (σ y)) u x
          w +
        cov.connectionCoeff p (extChartAt I p (f x))
          ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (f x)
            (mfderivWithin J I f u x w))
          ((trivializationAt F V p).continuousLinearMapAt ℝ (f x) (σ x)) := by
  rw [cov.pullbackWithin_eq_of_mem_baseSet _ hxV hu hσ]
  simp only [add_apply, map_add, ContinuousLinearMap.comp_apply,
    (trivializationAt F V p).continuousLinearMapAt_symmL hxV,
    cov.continuousLinearMapAt_apply_symmL hx hxV]

/-- At the centre of the chart and frame, the readout of the covariant derivative within `u`
needs no hypothesis. -/
lemma continuousLinearMapAt_pullbackWithin_self (σ : Π y, V (f y)) (w : TangentSpace J x) :
    (trivializationAt F V (f x)).continuousLinearMapAt ℝ (f x) (cov.pullbackWithin J f u σ x w) =
      mvfderivWithin J (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt ℝ (f y) (σ y))
          u x w +
        cov.connectionCoeff (f x) (extChartAt I (f x) (f x))
          ((trivializationAt E (TangentSpace I) (f x)).continuousLinearMapAt ℝ (f x)
            (mfderivWithin J I f u x w))
          ((trivializationAt F V (f x)).continuousLinearMapAt ℝ (f x) (σ x)) := by
  have hxV := FiberBundle.mem_baseSet_trivializationAt F V (f x)
  unfold pullbackWithin
  simp only [add_apply, map_add, ContinuousLinearMap.comp_apply,
    (trivializationAt F V (f x)).continuousLinearMapAt_symmL hxV,
    cov.continuousLinearMapAt_apply_symmL (mem_chart_source H (f x)) hxV]

end Readout

end

section Curvature

variable [I.Boundaryless] (cov : CovariantDerivative I F V) {x₀ x : M} [FiniteDimensional ℝ E]
  [T2Space M] [IsManifold I 2 M] [ContMDiffVectorBundle 2 F V I]
  [ContMDiffCovariantDerivative cov 1]

public section

/-- The curvature tensor in coordinates, for any connection on any finite-rank bundle
(O'Neill, Lemma 3.38, with the sign `R = -R^{O'Neill}`):
`R(∂_u, ∂_v)σ_w = ∂_u Γ(v, w) - ∂_v Γ(u, w) + Γ(u, Γ(v, w)) - Γ(v, Γ(u, w))`, read in the frame. -/
lemma continuousLinearMapAt_curvatureTensor (hx : x ∈ (chartAt H x₀).source)
    (hxV : x ∈ (trivializationAt F V x₀).baseSet) (u v : E) (w : F) :
    (trivializationAt F V x₀).continuousLinearMapAt ℝ x
        (cov.curvatureTensor x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x u)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v)
          ((trivializationAt F V x₀).symmL ℝ x w)) =
      fderiv ℝ (cov.connectionCoeff x₀) (extChartAt I x₀ x) u v w -
          fderiv ℝ (cov.connectionCoeff x₀) (extChartAt I x₀ x) v u w +
        cov.connectionCoeff x₀ (extChartAt I x₀ x) u
          (cov.connectionCoeff x₀ (extChartAt I x₀ x) v w) -
        cov.connectionCoeff x₀ (extChartAt I x₀ x) v
          (cov.connectionCoeff x₀ (extChartAt I x₀ x) u w) := by
  set eV := trivializationAt F V x₀
  set eT := trivializationAt E (TangentSpace I) x₀
  set φ := extChartAt I x₀
  set Γ := cov.connectionCoeff x₀
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) F V I := by norm_num; infer_instance
  have hxs : x ∈ φ.source := by rwa [extChartAt_source]
  have hxT : x ∈ eT.baseSet := by simpa [eT] using hx
  have hc (a : E) : MDiffAt (T% (fun y ↦ eT.symmL ℝ y a)) x :=
    ((eT.contMDiffOn_symmL_const (n := 1) a).contMDiffAt
      (eT.open_baseSet.mem_nhds hxT)).mdifferentiableAt one_ne_zero
  have hf : CMDiffAt 2 (T% (fun y ↦ eV.symmL ℝ y w)) x :=
    (eV.contMDiffOn_symmL_const (n := 2) w).contMDiffAt (eV.open_baseSet.mem_nhds hxV)
  set s := φ.target ∩ φ.symm ⁻¹' eV.baseSet
  have hs : IsOpen s := (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target x₀) eV.open_baseSet
  have hxs' : φ x ∈ s := ⟨φ.map_source hxs, by rw [Set.mem_preimage, φ.left_inv hxs]; exact hxV⟩
  have hsrc : φ.source = (chartAt H x₀).source := extChartAt_source I x₀
  have hΓ : DifferentiableAt ℝ Γ (φ x) :=
    ((cov.contDiffOn_connectionCoeff (n := 1) (by norm_num) x₀).differentiableOn
      one_ne_zero).differentiableAt (hs.mem_nhds hxs')
  -- coordinate fields commute
  have hbr : VectorField.mlieBracket I (fun y ↦ eT.symmL ℝ y u) (fun y ↦ eT.symmL ℝ y v) x =
      0 := by
    have h := Bundle.Trivialization.flatCovariantDerivative_sub (p := x₀) hx (hc u) (hc v)
    rw [eT.flatCovariantDerivative_symmL_const v hxT,
      eT.flatCovariantDerivative_symmL_const u hxT] at h
    simpa using h.symm
  -- `∇_{∂_b} σ_w` is the section with readout `Γ(b, w)`
  have hin (b : E) {y : M} (hy : y ∈ (chartAt H x₀).source) (hyV : y ∈ eV.baseSet) :
      cov (fun y ↦ eV.symmL ℝ y w) y (eT.symmL ℝ y b) = eV.symmL ℝ y (Γ (φ y) b w) := by
    rw [connectionCoeff_apply_eq_cov cov hy hyV, eV.symmL_continuousLinearMapAt hyV]
  have hout (a b : E) :
      eV.continuousLinearMapAt ℝ x (cov (fun y ↦ cov (fun y ↦ eV.symmL ℝ y w) y (eT.symmL ℝ y b))
        x (eT.symmL ℝ x a)) = fderiv ℝ Γ (φ x) a b w + Γ (φ x) a (Γ (φ x) b w) := by
    have hτ := cov.mdifferentiableAt_apply hf (hc b)
    rw [continuousLinearMapAt_apply_eq_connectionCoeff cov hx hxV hτ,
      eT.continuousLinearMapAt_symmL hxT, hin b hx hxV, eV.continuousLinearMapAt_symmL hxV]
    congr 1
    have hev : (fun z ↦ eV.continuousLinearMapAt ℝ (φ.symm z)
        (cov (fun y ↦ eV.symmL ℝ y w) (φ.symm z) (eT.symmL ℝ (φ.symm z) b))) =ᶠ[𝓝 (φ x)]
          fun z ↦ Γ z b w := by
      filter_upwards [hs.mem_nhds hxs'] with z hz
      rw [hin b (hsrc ▸ φ.map_target hz.1) hz.2, eV.continuousLinearMapAt_symmL hz.2,
        φ.right_inv hz.1]
    rw [hev.fderiv_eq, fderiv_clm_apply (hΓ.clm_apply (differentiableAt_const b))
      (differentiableAt_const w), fderiv_clm_apply hΓ (differentiableAt_const b)]
    simp
  rw [curvatureTensor_apply cov (hc u) (hc v) hf, curvature_apply, hbr, map_zero, sub_zero,
    map_sub, hout, hout]
  abel

end

end Curvature

end CovariantDerivative
