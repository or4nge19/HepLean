/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Exponential
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Gradient
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.LocalDiffeomorph
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Induced
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Normal

/-!
# The metric and radial geometry in normal coordinates

The *metric in normal coordinates* at `p` (`CovariantDerivative.normalMetric`) is the pullback
`exp_p^* g` of the metric along `exp_p`, a field of bilinear forms on the model space of `T_pM`,
basis-free: read in an orthonormal basis it is the usual matrix `g_{ij}` of normal coordinates. At
the centre it is the metric of `T_pM` (O'Neill, Proposition 3.33 (1),
`CovariantDerivative.normalMetric_zero`); it is symmetric, nondegenerate on every normal domain,
and pairs the position vector with itself as the metric pairs the local position vector field. The
*local quadric* `q = ⟪log_p, log_p⟫` of a normal domain is `CovariantDerivative.radialQuadric`
(O'Neill, Chapter 5, item (1) after Lemma 5.1): its nonzero level sets in the normal neighbourhood
are the local hyperquadrics, and its zero set there, less `p`, the local null cone (O'Neill,
p. 128).

## i. Overview

Let `Φ` be `exp_p` restricted to a normal domain at `p`, where it is a partial
diffeomorphism, and `Q = ⟪Φ⁻¹ ·, Φ⁻¹ ·⟫` the signed squared radius on its image. In every
signature, null directions included, the gradient of `Q` is twice the radial vector field,
`grad Q (Φ v) = 2 dΦ_v v` (O'Neill, Corollary 5.3), its square is `⟪grad Q, grad Q⟫ = 4 Q`, and
the gradient vanishes only at `p`. Off the null cone on a ball, the radius `ρ = √|Q|` is as
regular as `exp_p` and satisfies the signed **eikonal equation** `⟪grad ρ, grad ρ⟫ = sign Q`.

* `CovariantDerivative.normalMetric`: the metric in normal coordinates.
* `CovariantDerivative.radialQuadric`: `q = ⟪log_p, log_p⟫` on a normal neighbourhood.

**Implementation notes**

`IsNormalDomain.gradient_radialQuadric` applies on every normal neighbourhood.
The gradient formula, its squared norm and its zero set require only a `C¹` connection.
For the ball statements we choose a normal ball and use the inverse `logAt` on its image.

## ii. Key results

* `CovariantDerivative.normalMetric_zero`, `CovariantDerivative.hasFDerivAt_normalMetric_zero`: the
  metric in normal coordinates at the centre, and its first derivatives and Christoffel symbols
  there, for a `C¹` Levi-Civita connection on a `C³` manifold (O'Neill, Proposition 3.33).
* `CovariantDerivative.normalMetric_comm`,
  `CovariantDerivative.IsNormalDomain.normalMetric_nondegenerate`,
  `CovariantDerivative.IsNormalDomain.normalMetric_apply_self`: symmetry, nondegeneracy, and the
  radial pullback identity `exp_p^* g (w, w) = ⟪P, P⟫ (exp_p w)`.
* `CovariantDerivative.IsNormalDomain.radialQuadric_self`: the local quadric vanishes at the vertex,
  which O'Neill removes from the local null cone.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.exists_partialDiffeomorph_exp_gradient`:
  `grad Q = 2 P` for the radial field `P` (O'Neill, Corollary 5.3), `⟪grad Q, grad Q⟫ = 4 Q`, and
  `grad Q` vanishes only at `p`.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.exists_partialDiffeomorph_exp_radius`: the
  radial eikonal equation off the null cone.

## iii. Table of contents

- A. The metric in normal coordinates

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Proposition 3.33, Lemma 5.1 and Corollary 5.3.
-/

open Set Filter Metric ContinuousLinearMap NormedSpace PseudoRiemannian
open scoped Manifold ContDiff Topology

/-!
## A. The metric in normal coordinates
-/

namespace CovariantDerivative

section NormalMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

@[expose] public noncomputable section

/-- The **metric in normal coordinates** at `p`: the pullback `exp_p^* g` of the metric along
`exp_p`, a field of bilinear forms on the model space of `T_pM` and the input of
`PseudoRiemannian.christoffel`. It is basis-free: in an orthonormal basis of `T_pM` it is the
matrix `g_{ij}` of normal coordinates. -/
def normalMetric (p : M) : E → E →L[ℝ] E →L[ℝ] ℝ :=
  pullbackForm 𝓘(ℝ, E) I (fun w : E ↦ cov.exp ⟨p, w⟩)

end

/-- The local quadric `q = ⟪log_p, log_p⟫` of a normal domain `Ũ` at `p` (O'Neill, Chapter 5,
item (1) after Lemma 5.1): in the normal neighbourhood `exp_p '' Ũ` its level sets `q = c`,
`c ≠ 0`, are the local hyperquadrics at `p`, and its zero set less `p` is the local null cone
(O'Neill, p. 128). Only the metric of `T_pM` enters. -/
@[expose] public noncomputable def radialQuadric (p : M)
    [PseudoInnerProductSpace ℝ (TangentSpace I p)] (U : Set (TangentSpace I p)) (q : M) : ℝ :=
  pseudoInner ℝ (cov.logAt p U q) (cov.logAt p U q)

public section

variable {cov}

/-- The metric in normal coordinates pairs the images of two vectors under `d exp_p`. -/
@[simp]
lemma normalMetric_apply (p : M) (w a b : E) :
    cov.normalMetric p w a b =
      pseudoInner ℝ (mfderiv 𝓘(ℝ, E) I (fun w : E ↦ cov.exp ⟨p, w⟩) w a)
        (mfderiv 𝓘(ℝ, E) I (fun w : E ↦ cov.exp ⟨p, w⟩) w b) :=
  pullbackForm_apply _ _ _ _ _ _

/-- The metric in normal coordinates is `exp_p^* g`, the pullback of the bilinear form field of
the metric (`PseudoRiemannian.mpullbackBilin`). -/
lemma normalMetric_eq_pullbackForm (p : M) :
    cov.normalMetric p = pullbackForm 𝓘(ℝ, E) I (fun w : E ↦ cov.exp ⟨p, w⟩) :=
  rfl

lemma radialQuadric_def (p : M) (U : Set (TangentSpace I p)) (q : M) :
    cov.radialQuadric p U q = pseudoInner ℝ (cov.logAt p U q) (cov.logAt p U q) :=
  rfl

/-- The local quadric at `exp_p v` is `⟪v, v⟫`, for `v` in a normal domain. -/
lemma IsNormalDomain.radialQuadric_expAt {p : M} {U : Set (TangentSpace I p)}
    (hU : cov.IsNormalDomain p U) {v : TangentSpace I p} (hv : v ∈ U) :
    cov.radialQuadric p U (cov.expAt p v) = pseudoInner ℝ v v := by
  rw [radialQuadric_def, hU.logAt_expAt hv]

/-- The metric in normal coordinates is symmetric. -/
lemma normalMetric_comm (p : M) (w a b : E) :
    cov.normalMetric p w a b = cov.normalMetric p w b a := by
  rw [normalMetric_apply, normalMetric_apply, real_pseudoInner_comm]

/-- **The metric in normal coordinates is nondegenerate on a normal domain**: there `d exp_p` is
invertible. -/
lemma IsNormalDomain.normalMetric_nondegenerate {p : M} {U : Set (TangentSpace I p)}
    (hU : cov.IsNormalDomain p U) {w : E} (hw : (w : TangentSpace I p) ∈ U) {a : E}
    (ha : ∀ b, cov.normalMetric p w a b = 0) : a = 0 := by
  have h := hU.isInvertible_mfderiv w hw
  refine h.injective ((PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ)
    fun c ↦ ?_).trans (map_zero _).symm)
  obtain ⟨b, rfl⟩ := h.surjective c
  exact (normalMetric_apply p w a b).symm.trans (ha b)

/-- **The radial pullback identity**: on a normal domain, `exp_p^* g` pairs the position vector `w`
with itself as `g` pairs the local position vector field at `exp_p w`. -/
lemma IsNormalDomain.normalMetric_apply_self {p : M} {U : Set (TangentSpace I p)}
    (hU : cov.IsNormalDomain p U) {w : E} (hw : (w : TangentSpace I p) ∈ U) :
    cov.normalMetric p w w w = pseudoInner ℝ (cov.radialField p U (cov.expAt p w))
      (cov.radialField p U (cov.expAt p w)) := by
  rw [hU.radialField_expAt hw, normalMetric_apply]
  rfl

/-- The local quadric vanishes at the vertex `p`. -/
lemma IsNormalDomain.radialQuadric_self {p : M} {U : Set (TangentSpace I p)}
    (hU : cov.IsNormalDomain p U) [T2Space M] [FiniteDimensional ℝ E] [IsManifold I 3 M]
    [ContMDiffCovariantDerivative cov 1] : cov.radialQuadric p U p = 0 := by
  rw [radialQuadric_def, hU.logAt_self, pseudoInner_zero_left]

/-- **O'Neill, Proposition 3.33 (1)**, basis-free: at the centre of normal coordinates the metric
is the metric of `T_pM`; read in an orthonormal basis it is `diag(ε)`. For a `C¹` connection on a
`C³` manifold with corners, at an interior point. -/
lemma normalMetric_zero [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
    [ContMDiffCovariantDerivative cov 1] (p : M) (hp : I.IsInteriorPoint p)
    (a b : TangentSpace I p) : cov.normalMetric p 0 a b = pseudoInner ℝ a b := by
  have h0 : cov.exp ⟨p, (0 : E)⟩ = p := cov.exp_zero p
  rw [normalMetric_apply (cov := cov) p 0 a b, (cov.hasMFDerivAt_exp_zero hp).mfderiv, h0]
  rfl

/-- **O'Neill, Proposition 3.33 (2)**, junk-free: the first derivatives of the metric vanish at the
centre of normal coordinates, so the Christoffel symbols vanish there; for a `C¹` Levi-Civita
connection of a `C¹` metric of any signature on a `C³` manifold with corners, at an interior point.
In the chart at `p`, `exp_p` is a `C¹` map `G` with `dG(0) = id` whose rays solve the geodesic
equations; `dG` is differentiable at `0` (`ODE.differentiableAt_fderiv_spray_flow`, the variational
equation along the constant geodesic), so `d²G(0) = -Γ`; and
`∂_u g(a, b) = g(Γ(u, a), b) + g(a, Γ(u, b))`. Beats O'Neill (smooth metrics, no boundary) by a
`C¹` connection on a `C³` manifold and interior points of a manifold with corners (finite
dimension, Hausdorff). -/
lemma hasFDerivAt_normalMetric_zero [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection) (p : M)
    (hp : I.IsInteriorPoint p) :
    DifferentiableAt ℝ (cov.normalMetric p) 0 ∧ fderiv ℝ (cov.normalMetric p) 0 = 0 ∧
      christoffel (cov.normalMetric p) 0 = 0 := by
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := by
    rw [(by norm_num : (((1 : ℕ∞) : ℕ∞ω) + 2) = 3)]; infer_instance
  have : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) := ‹ContMDiffCovariantDerivative cov 1›
  have : IsManifold I 2 M := IsManifold.of_le (n := 3) (by norm_num)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  have : IsManifold I (1 + 1 + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨V, hV, hV0, Φ, hΦ, hΦU, hΦ0, hΦd, hexp⟩ :=
    cov.exists_exp_smul_eq_extChartAt_symm (n := 1) le_rfl hp
  have hΓc : ContDiffOn ℝ 1 (cov.connectionCoeff p) (interior (extChartAt I p).target) :=
    (cov.contDiffOn_connectionCoeff (n := 1) (by norm_num) p).mono fun z hz ↦
      ⟨interior_subset hz, by simpa using (extChartAt I p).map_target (interior_subset hz)⟩
  set φ := extChartAt I p with hφ
  set z₀ := φ p with hz₀
  set eT := trivializationAt E (TangentSpace I) p with heT
  set gc := metricInChart I p with hgc
  set N := cov.normalMetric p with hN
  set G : E → E := fun w ↦ (Φ (1, (z₀, w))).1 with hG
  set Vf : Set E := {w | (z₀, w) ∈ V} with hVf
  have hVfo : IsOpen Vf := hV.preimage (continuous_const.prodMk continuous_id)
  have h0Vf : (0 : E) ∈ Vf := hV0
  have hpw (w : E) : (eT ⟨p, w⟩).2 = w := TangentBundle.trivializationAt_mk_self_snd p w
  have hI1 : (1 : ℝ) ∈ Ioo (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have hGc : ContDiffOn ℝ 1 G Vf :=
    contDiff_fst.comp_contDiffOn (hΦ.comp ((contDiff_const.prodMk
      (contDiff_const.prodMk contDiff_id)).contDiffOn) fun w hw ↦ ⟨hI1, hw⟩)
  have hGT (w : E) (hw : w ∈ Vf) : G w ∈ interior φ.target := hΦU _ ⟨hI1, hw⟩
  have hGt (w : E) (hw : w ∈ Vf) : G w ∈ φ.target := interior_subset (hGT w hw)
  have hrep (w : E) (hw : w ∈ Vf) (t : ℝ) (ht : t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2)) :
      cov.exp ⟨p, t • w⟩ = φ.symm (Φ (t, (z₀, w))).1 := by
    have h := (hexp ⟨p, w⟩ (mem_chart_source H p) (by rw [hpw]; exact hw) t ht).2
    rwa [hpw] at h
  have hexpG (w : E) (hw : w ∈ Vf) : cov.exp ⟨p, w⟩ = φ.symm (G w) := by
    have h := hrep w hw 1 ⟨by norm_num, by norm_num⟩
    rwa [one_smul] at h
  have hφG (w : E) (hw : w ∈ Vf) : φ (cov.exp ⟨p, w⟩) = G w := by
    rw [hexpG w hw, φ.right_inv (hGt w hw)]
  have hGd (w : E) (hw : w ∈ Vf) : DifferentiableAt ℝ G w :=
    (hGc.differentiableOn (by norm_num) w hw).differentiableAt (hVfo.mem_nhds hw)
  -- `dG(0) = id`
  have hG0 : G 0 = z₀ := by
    have h0 : cov.exp ⟨p, (0 : E)⟩ = p := cov.exp_zero p
    rw [← hφG 0 h0Vf, h0]
  have hDG0 : fderiv ℝ G 0 = ContinuousLinearMap.id ℝ E := by
    refine ((cov.hasFDerivAt_extChartAt_exp hp).congr_of_eventuallyEq ?_).fderiv
    filter_upwards [hVfo.mem_nhds h0Vf] with w hw using (hφG w hw).symm
  -- the chart readout of `d exp_p (w)` is `dG(w)`
  have hread (w : E) (hw : w ∈ Vf) (a : E) :
      eT.continuousLinearMapAt ℝ (cov.exp ⟨p, w⟩)
        (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) w a) = fderiv ℝ G w a := by
    have hxs : cov.exp ⟨p, w⟩ ∈ (chartAt H p).source := by
      rw [hexpG w hw, ← extChartAt_source (I := I)]
      exact φ.map_target (hGt w hw)
    have hfeq : (fun u : E ↦ cov.exp ⟨p, u⟩) =ᶠ[𝓝 w] φ.symm ∘ G := by
      filter_upwards [hVfo.mem_nhds hw] with u hu using hexpG u hu
    have hφf : φ ∘ (fun u : E ↦ cov.exp ⟨p, u⟩) =ᶠ[𝓝 w] G := by
      filter_upwards [hVfo.mem_nhds hw] with u hu using hφG u hu
    have hfm : MDifferentiableAt 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) w := by
      have hs : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (G w) :=
        (mdifferentiableOn_extChartAt_symm (I := I) (x := p) (G w) (hGt w hw)).mdifferentiableAt
          (mem_of_superset (isOpen_interior.mem_nhds (hGT w hw)) interior_subset)
      exact (hs.comp w (hGd w hw).mdifferentiableAt).congr_of_eventuallyEq hfeq
    have hc := mfderiv_comp w (mdifferentiableAt_extChartAt (I := I) hxs) hfm
    rw [hφf.mfderiv_eq, mfderiv_eq_fderiv] at hc
    rw [← VectorField.mfderiv_extChartAt_apply_eq_trivializationAt hxs]
    exact (ContinuousLinearMap.ext_iff.mp hc a).symm
  -- the metric in normal coordinates, read in the chart
  have hNG (w : E) (hw : w ∈ Vf) (a b : E) :
      N w a b = gc (G w) (fderiv ℝ G w a) (fderiv ℝ G w b) := by
    have hxs : cov.exp ⟨p, w⟩ ∈ (chartAt H p).source := by
      rw [hexpG w hw, ← extChartAt_source (I := I)]
      exact φ.map_target (hGt w hw)
    rw [hN, normalMetric_apply, inner_eq_metricInChart hxs, hread w hw, hread w hw, hφG w hw]
  -- regularity of the metric in the chart
  have hgcd : ContDiffOn ℝ 1 gc φ.target := contDiffOn_metricInChart (n := 1) p
  have hgz : DifferentiableAt ℝ gc z₀ :=
    (hgcd.differentiableOn one_ne_zero).differentiableAt
      (mem_of_superset (isOpen_interior.mem_nhds (I.isInteriorPoint_iff.mp hp)) interior_subset)
  have hgs : ∀ᶠ y in 𝓝 z₀, ∀ u v, gc y u v = gc y v u := by
    filter_upwards [isOpen_interior.mem_nhds (I.isInteriorPoint_iff.mp hp)] with y hy
      using metricInChart_comm (interior_subset hy)
  have hgi : (gc z₀).IsInvertible := isInvertible_metricInChart (mem_extChartAt_target p)
  -- `dG` is differentiable at `0`: the variational equation along the constant geodesic
  have hDGd : DifferentiableAt ℝ (fderiv ℝ G) 0 :=
    ODE.differentiableAt_fderiv_spray_flow isOpen_interior hΓc hV hV0 (by norm_num) hΦU hΦ0 hΦd
  have hgG : DifferentiableAt ℝ (fun w ↦ gc (G w)) 0 := by
    have hgz' : DifferentiableAt ℝ gc (G 0) := by rw [hG0]; exact hgz
    exact hgz'.comp 0 (hGd 0 h0Vf)
  have hfd (a b : E) :
      DifferentiableAt ℝ (fun w ↦ gc (G w) (fderiv ℝ G w a) (fderiv ℝ G w b)) 0 :=
    (hgG.clm_apply (hDGd.clm_apply (differentiableAt_const a))).clm_apply
      (hDGd.clm_apply (differentiableAt_const b))
  have hNe : N =ᶠ[𝓝 0] fun w ↦
      ((ContinuousLinearMap.compL ℝ E E ℝ).flip (fderiv ℝ G w)).comp
        ((gc (G w)).comp (fderiv ℝ G w)) := by
    filter_upwards [hVfo.mem_nhds h0Vf] with w hw
    ext a b
    exact hNG w hw a b
  have hNd : DifferentiableAt ℝ N 0 :=
    (((differentiableAt_const _).clm_apply hDGd).clm_comp (hgG.clm_comp hDGd)).congr_of_eventuallyEq
      hNe
  -- `d²G(0) = -Γ(z₀)` on the diagonal, for small vectors: the rays of `G` are geodesics
  set B := fderiv ℝ (fderiv ℝ G) 0 with hB
  have hΓ0 : cov.connectionCoeff p z₀ = christoffel gc z₀ :=
    hcov.connectionCoeff_eq_christoffel_of_mem_interior (I.isInteriorPoint_iff.mp hp)
  have hdiag_small (v : E) (hv : v ∈ Vf) : B v v = -christoffel gc z₀ v v := by
    -- near `t = 0`, `G (t v)` is the flow
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t • v ∈ Vf ∧ t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) :=
      Filter.Eventually.and ((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using hVfo.mem_nhds h0Vf)) (Ioo_mem_nhds (by norm_num) (by norm_num))
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hline (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) ε) : G (t • v) = (Φ (t, (z₀, v))).1 := by
      have h1 := hrep v hv t (hεs t ht).2
      rw [hexpG _ (hεs t ht).1] at h1
      have hmem : (Φ (t, (z₀, v))).1 ∈ φ.target :=
        interior_subset (hΦU _ ⟨⟨by linarith [(hεs t ht).2.1], by linarith [(hεs t ht).2.2]⟩, hv⟩)
      exact φ.symm.injOn (hGt _ (hεs t ht).1) hmem h1
    have hcurve (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) ε) :
        HasDerivAt (fun t : ℝ ↦ G (t • v)) (fderiv ℝ G (t • v) v) t :=
      HasFDerivAt.comp_hasDerivAt (l := G) (l' := fderiv ℝ G (t • v)) t
        (hGd _ (hεs t ht).1).hasFDerivAt (by simpa using (hasDerivAt_id t).smul_const v)
    have hflow (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) ε) :
        HasDerivAt (fun t : ℝ ↦ (Φ (t, (z₀, v))).1) (Φ (t, (z₀, v))).2 t := by
      have ht3 : t ∈ Ioo (-3 : ℝ) 3 :=
        ⟨by linarith [(hεs t ht).2.1], by linarith [(hεs t ht).2.2]⟩
      simpa [Function.comp_def] using
        (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hΦd _ hv t ht3)
    have hDv : (fun t : ℝ ↦ fderiv ℝ G (t • v) v) =ᶠ[𝓝 0] fun t ↦ (Φ (t, (z₀, v))).2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
      have heq : (fun t : ℝ ↦ G (t • v)) =ᶠ[𝓝 t] fun t ↦ (Φ (t, (z₀, v))).1 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs using hline s hs
      exact (hcurve t ht).unique ((hflow t ht).congr_of_eventuallyEq heq)
    have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball_self hε
    have hB1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (t • v) v) (B v v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (t • v)) (B v) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq (l := fderiv ℝ G) (l' := B) (x := (0 : ℝ))
          hDGd.hasFDerivAt (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v)
          (zero_smul ℝ v).symm
      simpa using h1.clm_apply (hasDerivAt_const (0 : ℝ) v)
    have hB2 : HasDerivAt (fun t : ℝ ↦ (Φ (t, (z₀, v))).2)
        (-cov.connectionCoeff p z₀ v v) 0 := by
      have h := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hΦd _ hv 0 ⟨by norm_num, by norm_num⟩)
      simpa [Function.comp_def, hΦ0 _ hv] using h
    rw [hB2.unique (hB1.congr_of_eventuallyEq hDv.symm) |>.symm, hΓ0]
  have hBs : ∀ u w, B u w = B w u :=
    second_derivative_symmetric_of_eventually_of_real (f := G) (f' := fderiv ℝ G)
      (Filter.eventually_of_mem (hVfo.mem_nhds h0Vf) fun w hw ↦ (hGd w hw).hasFDerivAt)
      hDGd.hasFDerivAt
  have hΓs : ∀ u w, christoffel gc z₀ u w = christoffel gc z₀ w u := christoffel_comm hgs
  have hdiag (v : E) : B v v = -christoffel gc z₀ v v := by
    obtain ⟨c, hcV, hc0⟩ : ∃ c : ℝ, c • v ∈ Vf ∧ c ≠ 0 := by
      have hc : Continuous fun c : ℝ ↦ c • v := continuous_id.smul continuous_const
      have h : ∀ᶠ c : ℝ in 𝓝[≠] 0, c • v ∈ Vf :=
        nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (by simpa using hVfo.mem_nhds h0Vf))
      exact (h.and self_mem_nhdsWithin).exists
    have h := hdiag_small (c • v) hcV
    simp only [map_smul, smul_apply] at h
    have hc2 : c * c ≠ 0 := mul_ne_zero hc0 hc0
    have h' : (c * c) • B v v = (c * c) • -christoffel gc z₀ v v := by
      rw [mul_smul, mul_smul, h]
      simp only [smul_neg]
    exact smul_right_injective E hc2 h'
  have hpol (u w : E) : B u w = -christoffel gc z₀ u w := by
    have h := hdiag (u + w)
    simp only [map_add, add_apply] at h
    rw [hdiag u, hdiag w, hBs w u, hΓs w u] at h
    have h3 : B u w + B u w = -christoffel gc z₀ u w + -christoffel gc z₀ u w := by
      have key : B u w + B u w - (-christoffel gc z₀ u w + -christoffel gc z₀ u w) =
          -christoffel gc z₀ u u + B u w + (B u w + -christoffel gc z₀ w w) -
            -(christoffel gc z₀ u u + christoffel gc z₀ u w +
              (christoffel gc z₀ u w + christoffel gc z₀ w w)) := by
        abel
      rw [h, sub_self] at key
      exact sub_eq_zero.mp key
    have h2 : (2 : ℝ) • B u w = (2 : ℝ) • -christoffel gc z₀ u w := by
      rw [two_smul, two_smul]
      exact h3
    exact smul_right_injective E two_ne_zero h2
  -- the derivative of the metric in normal coordinates at `0` vanishes
  have hD0 : fderiv ℝ N 0 = 0 := by
    ext u a b
    rw [fderiv_apply₂ hNd, zero_apply, zero_apply,
      zero_apply]
    have hev : (fun y ↦ N y a b) =ᶠ[𝓝 0]
        fun w ↦ gc (G w) (fderiv ℝ G w a) (fderiv ℝ G w b) := by
      filter_upwards [hVfo.mem_nhds h0Vf] with w hw using hNG w hw a b
    rw [hev.fderiv_eq]
    have hl : HasDerivAt (fun t : ℝ ↦ gc (G (t • u)) (fderiv ℝ G (t • u) a)
        (fderiv ℝ G (t • u) b))
        (fderiv ℝ (fun w ↦ gc (G w) (fderiv ℝ G w a) (fderiv ℝ G w b)) 0 u) 0 := by
      have h := (hfd a b).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) (f := fun t : ℝ ↦ t • u)
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const u) (zero_smul ℝ u).symm
      simpa [Function.comp_def] using h
    have hsm : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    have hc : HasDerivAt (fun t : ℝ ↦ G (t • u)) u 0 := by
      have h := (hGd 0 h0Vf).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ))
        (f := fun t : ℝ ↦ t • u) hsm (zero_smul ℝ u).symm
      simpa [Function.comp_def, hDG0] using h
    have hU (c : E) : HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (t • u) c) (B u c) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (t • u)) (B u) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq (l := fderiv ℝ G) (l' := B) (x := (0 : ℝ))
          hDGd.hasFDerivAt hsm (zero_smul ℝ u).symm
      simpa using h1.clm_apply (hasDerivAt_const (0 : ℝ) c)
    have h2 := hasDerivAt_apply_apply (g := gc) (c := fun t : ℝ ↦ G (t • u))
      (u := fun t : ℝ ↦ fderiv ℝ G (t • u) a) (w := fun t : ℝ ↦ fderiv ℝ G (t • u) b) (t := 0)
      (by simpa [hG0] using hgz) hc (hU a) (hU b)
    rw [hl.unique h2]
    simp only [zero_smul, hG0, hDG0, ContinuousLinearMap.id_apply]
    rw [fderiv_apply_eq_apply_christoffel_add hgs hgi, hpol, hpol]
    simp only [map_neg, neg_apply]
    ring
  exact ⟨hNd, hD0, christoffel_eq_zero_of_fderiv_eq_zero hD0⟩

end

end NormalMetric

public section

open Bundle PseudoInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section RadialVelocity
variable [IsManifold I 1 M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {p q : M} {U : Set (TangentSpace I p)}

/-- The terminal velocity of the unit-interval radial segment is the position vector. -/
lemma IsNormalDomain.velocityWithin_one_radial (hU : cov.IsNormalDomain p U)
    (hq : q ∈ cov.expAt p '' U) :
    velocityWithin I (fun t ↦ cov.expAt p (t • cov.logAt p U q)) (Icc 0 1) 1 =
      ⟨q, cov.radialField p U q⟩ := by
  obtain ⟨v, hv, rfl⟩ := hq
  rw [hU.logAt_expAt hv, hU.radialField_expAt hv]
  let z : E := v
  let F : E → M := fun w ↦ cov.expAt p w
  have hd := (hasDerivAt_id (1 : ℝ)).smul_const z
  have he : MDifferentiableAt 𝓘(ℝ, E) I F (id (1 : ℝ) • z) :=
    hU.mdifferentiableAt (by rw [id_eq, one_smul]; exact hv)
  have hc := hd.differentiableAt.mdifferentiableAt
  have h := velocity_comp_left he hc
  rw [velocity_model_space, hd.deriv] at h
  have hs := (he.comp (f := fun t : ℝ ↦ id t • z) 1 hc).velocityWithin_eq
    (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))
  refine hs.trans ((TotalSpace.mk_inj.mpr h).trans ?_)
  simp only [id_eq, one_smul]
  exact congrArg (fun w : E ↦ (⟨F w, mfderiv 𝓘(ℝ, E) I F w z⟩ : TangentBundle I M))
    (one_smul ℝ z)

end RadialVelocity

section Radial
variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {p : M} {U : Set (TangentSpace I p)} {q : M}

/-- The order of the local quadric comes entirely from the exponential map.
Only the form at the centre enters. -/
lemma IsNormalDomain.contMDiffOn_radialQuadric [PseudoInnerProductSpace ℝ (TangentSpace I p)]
    {n : ℕ∞} [IsManifold I (n + 2) M]
    [ContMDiffCovariantDerivative cov n] (hU : cov.IsNormalDomain p U) (hn : 1 ≤ n) :
    ContMDiffOn I 𝓘(ℝ) n (cov.radialQuadric p U) (cov.expAt p '' U) := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I p)
  have hB : ContDiff ℝ n (fun v : E ↦ B v v) := B.contDiff.clm_apply contDiff_id
  exact hB.contMDiff.comp_contMDiffOn (hU.contMDiffOn_logAt hn)

variable [ContMDiffCovariantDerivative cov 1]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- On the full normal neighbourhood the gradient of the local quadric is twice
the local position vector. This includes the centre and the null cone. -/
lemma IsNormalDomain.gradient_radialQuadric (hU : cov.IsNormalDomain p U)
    (hcov : cov.IsPseudoLeviCivitaConnection) (hq : q ∈ cov.expAt p '' U) :
    gradient I (cov.radialQuadric p U) q = (2 : ℝ) • cov.radialField p U q := by
  obtain ⟨v, hv, rfl⟩ := hq
  let z : E := v
  let F : E → M := fun w ↦ cov.expAt p w
  let B : E →L[ℝ] E →L[ℝ] ℝ := pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I p)
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := IsManifold.of_le (n := 3) (by norm_num)
  have : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) := ‹ContMDiffCovariantDerivative cov 1›
  have hQ := ((hU.contMDiffOn_radialQuadric (n := 1) le_rfl).contMDiffAt
    (hU.isOpen_image.mem_nhds (mem_image_of_mem _ hv))).mdifferentiableAt (by simp)
  have he : cov.radialQuadric p U ∘ F =ᶠ[𝓝 z] fun w ↦ B w w :=
    eventually_of_mem (hU.isOpen.mem_nhds hv) fun _ hw ↦ hU.radialQuadric_expAt hw
  have hd : fderiv ℝ (fun w : E ↦ B w w) z = B z + B.flip z := by
    convert (B.hasFDerivAt_of_bilinear (hasFDerivAt_id z) (hasFDerivAt_id z)).fderiv using 1 <;>
      ext w <;> simp
  rw [hU.radialField_expAt hv, gradient_eq_iff]
  intro w
  obtain ⟨u, rfl⟩ := (hU.isInvertible_mfderiv z hv).surjective w
  have hv' : v ∈ interior (cov.expDomainAt p) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (hU.isOpen.mem_nhds hv) hU.subset_expDomainAt)
  rw [real_pseudoInner_smul_left]
  refine Eq.trans (congrArg (2 * ·) (hcov.inner_mfderiv_expAt_radial hv' u)) ?_
  have hc := mvfderiv_comp_apply (f := F) z hQ (hU.mdifferentiableAt hv) u
  rw [mvfderiv_eq_fderiv, he.fderiv_eq, hd] at hc
  refine Eq.trans ?_ hc
  have heq : B v u = B u v := real_pseudoInner_comm (F := TangentSpace I p) u v
  exact (two_mul (B v u)).trans (congrArg (B v u + ·) heq)

/-- On a normal neighbourhood the squared norm of the gradient is four times
the signed squared radius, also along the null cone. -/
lemma IsNormalDomain.pseudoInner_gradient_radialQuadric (hU : cov.IsNormalDomain p U)
    (hcov : cov.IsPseudoLeviCivitaConnection) (hq : q ∈ cov.expAt p '' U) :
    pseudoInner ℝ (gradient I (cov.radialQuadric p U) q)
      (gradient I (cov.radialQuadric p U) q) = 4 * cov.radialQuadric p U q := by
  obtain ⟨v, hv, rfl⟩ := hq
  have hv' : v ∈ interior (cov.expDomainAt p) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (hU.isOpen.mem_nhds hv) hU.subset_expDomainAt)
  rw [hU.gradient_radialQuadric hcov (mem_image_of_mem _ hv), hU.radialField_expAt hv,
    real_pseudoInner_smul_left, pseudoInner_smul_right, hU.radialQuadric_expAt hv,
    hcov.inner_mfderiv_expAt_radial hv' v]
  ring

/-- Only the vertex is a critical point of the local quadric. -/
lemma IsNormalDomain.gradient_radialQuadric_eq_zero_iff (hU : cov.IsNormalDomain p U)
    (hcov : cov.IsPseudoLeviCivitaConnection) (hq : q ∈ cov.expAt p '' U) :
    gradient I (cov.radialQuadric p U) q = 0 ↔ q = p := by
  obtain ⟨v, hv, rfl⟩ := hq
  rw [hU.gradient_radialQuadric hcov (mem_image_of_mem _ hv), hU.radialField_expAt hv,
    smul_eq_zero, or_iff_right two_ne_zero]
  let z : E := v
  refine Iff.trans (b := v = 0) ((hU.isInvertible_mfderiv z hv).injective.eq_iff'
    (map_zero _)) ?_
  exact ⟨fun h ↦ by subst v; exact cov.exp_zero p, fun h ↦ hU.injOn hv hU.zero_mem
    (h.trans (cov.exp_zero p).symm)⟩

end Radial

end

end CovariantDerivative

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [BoundarylessManifold I M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {n : ℕ∞} [IsManifold I (n + 2) M] [cov.ContMDiffCovariantDerivative n]

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

/-- The gradient of the signed squared radius `Q` is twice the radial vector (O'Neill,
Corollary 5.3, on a ball): `exp_p` is a partial diffeomorphism `Φ` on some `ball 0 r`, and on it
`grad Q (Φ v) = 2 dΦ_v v`, `⟪grad Q, grad Q⟫ = 4 Q` and `grad Q (Φ v) = 0 ↔ v = 0`, in every
signature, null cone included. -/
lemma exists_partialDiffeomorph_exp_gradient (hcov : cov.IsPseudoLeviCivitaConnection)
    (hn : 1 ≤ n) (p : M) :
    ∃ r > (0 : ℝ), ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M n,
      Φ.source = ball 0 r ∧ (Φ : E → M) = (fun w : E ↦ cov.exp ⟨p, w⟩) ∧
      let Q : M → ℝ := fun q ↦
        pseudoInner ℝ (show TangentSpace I p from Φ.symm q) (show TangentSpace I p from Φ.symm q)
      ContMDiffOn I 𝓘(ℝ) n Q Φ.target ∧
        ∀ v ∈ Φ.source,
          gradient I Q (Φ v) = (2 : ℝ) • mfderiv 𝓘(ℝ, E) I Φ v v ∧
          pseudoInner ℝ (gradient I Q (Φ v)) (gradient I Q (Φ v)) = 4 * Q (Φ v) ∧
          (gradient I Q (Φ v) = 0 ↔ v = 0) := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hninf : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := n + 2) (add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) _)
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivative cov 1 := ContMDiffCovariantDerivative.of_le cov hn1 hninf
  obtain ⟨r, hr, Ψ, hΨs, hΨ⟩ :=
    cov.exists_partialDiffeomorph_exp hn (p := p) BoundarylessManifold.isInteriorPoint
  let U : Set (TangentSpace I p) := (ball (0 : E) r : Set E)
  have h0 := Metric.mem_ball_self (x := (0 : E)) hr
  have hU : cov.IsNormalDomain p U :=
    (isNormalDomain_iff_exists_partialDiffeomorph hn).mpr
      ⟨h0, (convex_ball (0 : E) r).starConvex h0, Ψ, hΨs, fun w _ ↦ congrFun hΨ w⟩
  obtain ⟨Φ, hs, ht, he, hi⟩ := hU.exists_partialDiffeomorph hn
  refine ⟨r, hr, Φ, hs, he, ?_⟩
  rw [hi, ht, hs, he]
  refine ⟨hU.contMDiffOn_radialQuadric hn, fun v hv ↦ ?_⟩
  have hg := hU.gradient_radialQuadric hcov (mem_image_of_mem _ hv)
  rw [hU.radialField_expAt hv] at hg
  refine ⟨hg, ?_, ?_⟩
  · exact hU.pseudoInner_gradient_radialQuadric hcov (mem_image_of_mem _ hv)
  · exact (hU.gradient_radialQuadric_eq_zero_iff hcov (mem_image_of_mem _ hv)).trans
      ⟨fun h ↦ hU.injOn hv hU.zero_mem (h.trans (cov.exp_zero p).symm),
        fun h ↦ by subst v; exact cov.exp_zero p⟩

/-- The radial **eikonal equation**: off the null cone, the absolute radius `ρ = √|Q|` has
gradient `sign(Q) / ρ` times the radial vector and `⟪grad ρ, grad ρ⟫ = sign(Q)`, on the same
ball as `exists_partialDiffeomorph_exp_gradient`. Thus the unit radial normal is timelike on
`Q > 0` and spacelike on `Q < 0`. -/
lemma exists_partialDiffeomorph_exp_radius (hcov : cov.IsPseudoLeviCivitaConnection)
    (hn : 1 ≤ n) (p : M) :
    ∃ r > (0 : ℝ), ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M n,
      Φ.source = ball 0 r ∧ (Φ : E → M) = (fun w : E ↦ cov.exp ⟨p, w⟩) ∧
      let Q : M → ℝ := fun q ↦
        pseudoInner ℝ (show TangentSpace I p from Φ.symm q) (show TangentSpace I p from Φ.symm q)
      let ρ : M → ℝ := fun q ↦ √|Q q|
      ContMDiffOn I 𝓘(ℝ) n ρ (Φ.target ∩ {q | Q q ≠ 0}) ∧
      ∀ v ∈ Φ.source, Q (Φ v) ≠ 0 →
        gradient I ρ (Φ v) =
          ((SignType.sign (Q (Φ v)) : ℝ) / ρ (Φ v)) • mfderiv 𝓘(ℝ, E) I Φ v v ∧
        pseudoInner ℝ (gradient I ρ (Φ v)) (gradient I ρ (Φ v)) =
          (SignType.sign (Q (Φ v)) : ℝ) := by
  obtain ⟨r, hr, Φ, hΦs, hΦ, hQn, hgrad⟩ := hcov.exists_partialDiffeomorph_exp_gradient hn p
  let Q : M → ℝ := fun q ↦
    pseudoInner ℝ (show TangentSpace I p from Φ.symm q) (show TangentSpace I p from Φ.symm q)
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one hn1).ne'
  refine ⟨r, hr, Φ, hΦs, hΦ, ?_, ?_⟩
  · intro q hq
    have hQq := hQn.contMDiffAt (Φ.open_target.mem_nhds hq.1)
    exact (((Real.contDiffAt_sqrt (abs_ne_zero.mpr hq.2)).comp _
      (contDiffAt_abs hq.2)).contMDiffAt.comp q hQq).contMDiffWithinAt
  intro v hv hq
  change Q (Φ v) ≠ 0 at hq
  have hQd : MDifferentiableAt I 𝓘(ℝ) Q (Φ v) :=
    (hQn.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hv))).mdifferentiableAt hn0
  have hchain := gradient_sqrt_abs hQd hq
  have hs : √|Q (Φ v)| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hq)).ne'
  constructor
  · rw [hchain, (hgrad v hv).1, smul_smul]
    congr 1
    change ((SignType.sign (Q (Φ v)) : ℝ) / (2 * √|Q (Φ v)|)) * 2 =
      (SignType.sign (Q (Φ v)) : ℝ) / √|Q (Φ v)|
    field_simp
  · rw [hchain, pseudoInner_smul_left,
      pseudoInner_smul_right, (hgrad v hv).2.1]
    change ((SignType.sign (Q (Φ v)) : ℝ) / (2 * √|Q (Φ v)|)) *
      (((SignType.sign (Q (Φ v)) : ℝ) / (2 * √|Q (Φ v)|)) * (4 * Q (Φ v))) =
        (SignType.sign (Q (Φ v)) : ℝ)
    have hsq := Real.sq_sqrt (abs_nonneg (Q (Φ v)))
    rcases hq.lt_or_gt with hneg | hpos
    · simp only [sign_neg hneg, SignType.coe_neg_one]
      have hsq' := hsq.trans (abs_of_neg hneg)
      field_simp
      nlinarith
    · simp only [sign_pos hpos, SignType.coe_one]
      have hsq' := hsq.trans (abs_of_pos hpos)
      field_simp
      nlinarith

end CovariantDerivative.IsPseudoLeviCivitaConnection
