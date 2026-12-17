/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.EinsteinScalar
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.DivergenceIntegrals
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.DensityFundamentalLemma

/-!
# The action principle of the Einstein–scalar system

Varying the field `φ` at a fixed metric `g`, the relative scalar-field action
`S_φ[g; φ + s ψ] = -∫ ((½ ⟪∇(φ + s ψ), ∇(φ + s ψ)⟫ + V(φ + s ψ)) - (½ ⟪∇φ, ∇φ⟫ + V(φ))) dvol_g`
integrates a function that vanishes off the support of `ψ`, so no integrability at infinity is
asked.

## i. Overview

Its first variation is `-∫ (⟪∇φ, ∇ψ⟫ + V'(φ) ψ) dvol_g` (the weak form, on manifolds with
corners), and by Green's identity `∫ ψ (□φ - V'(φ)) dvol_g`, with `□ = div grad` the Laplacian of
the Levi-Civita connection, the d'Alembertian in Lorentzian signature. By the fundamental lemma,
stationarity under every compactly supported `ψ` is the Klein–Gordon equation `□φ = V'(φ)`;
together with the variation in the metric, the action is stationary in both exactly at the
solutions of the Einstein–scalar system.

**Implementation notes**

The weak form works with a boundary. To pass to the field equation, Green's identity
uses compact support of the test field. The line already exhibits both limitations
of the coupled variational principle. At zero coupling the action is independent of
the field. Compactly supported analytic tests all vanish on the line.

## ii. Key results

* `PseudoRiemannian.hasDerivAt_scalarFieldAction_add_smul`: the first variation in the field,
  weak form, `d/ds S_φ[g; φ + s ψ] = -∫ (⟪∇φ, ∇ψ⟫ + V'(φ) ψ) dvol_g`, for `ψ` of class `C¹`
  vanishing off a compact set `K`, `φ` of class `C¹` at the points of `K` and `V` of class `C¹` at
  the points of `φ(K)`, a continuous metric, on manifolds with corners.
* `IsPseudoLeviCivitaConnection.hasDerivAt_scalarFieldAction_add_smul_laplacian`:
  the first variation in the field is the Klein–Gordon operator,
  `d/ds S_φ[g; φ + s ψ] = ∫ ψ (□φ - V'(φ)) dvol_g`.
* `IsPseudoLeviCivitaConnection.forall_hasDerivAt_scalarFieldAction_add_smul_iff`: stationarity in
  the field is the Klein–Gordon equation `□φ = V'(φ)`.
* `IsPseudoLeviCivitaConnection.stationary_scalarField_iff_divergenceBilin_eq_zero` gives
  the equivalent conservation law and the extra condition on constant components.
* `IsPseudoLeviCivitaConnection.action_stationary_einsteinScalar_iff`: the action principle of the
  Einstein–scalar system: the relative Einstein–Hilbert integral plus `2κ` times the scalar-field
  action is stationary in the metric and in the field exactly at the solutions of
  `PseudoRiemannian.IsEinsteinScalarSolution`, for `κ ≠ 0`.
* `IsCompact.exists_pos_forall_abs_sub_le_of_contDiffAt`: uniform increments of a function that
  is `C¹` near a compact subset of the line.

## iii. Table of contents

- A. The action principle of the Einstein–scalar system
- B. The Lagrangian along a line of fields
- C. The Lagrangian along a line of fields is local
- D. The first variation in the field
- E. Green's identity and the Klein–Gordon equation
- F. The action principle in the metric and the field

## iv. References

* Robert M. Wald, *General Relativity*, University of Chicago Press (1984).
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definition 3.50 (the Laplacian).
-/

/-!
## A. The action principle of the Einstein–scalar system
-/

open Bundle Set Filter Module PseudoInnerProductSpace ContinuousLinearMap CovariantDerivative
open scoped Manifold Topology ContDiff

public section

/-- A function `C¹` near a compact set of the line has uniform increments from it: if `V` is
`C¹` at every point of a compact `S ⊆ ℝ`, there are `δ > 0` and `L` such that for `p ∈ S` and
`|t| ≤ δ`, `V` is `C¹` at `p + t` and `|V (p + t) - V p| ≤ L |t|` (a closed thickening of `S` on
which `V` is `C¹` is compact, so `V'` is bounded there, and the mean value inequality applies on
each ball `[p - δ, p + δ]`). -/
lemma IsCompact.exists_pos_forall_abs_sub_le_of_contDiffAt {V : ℝ → ℝ} {S : Set ℝ}
    (hS : IsCompact S) (hV : ∀ p ∈ S, ContDiffAt ℝ 1 V p) :
    ∃ δ > 0, ∃ L : ℝ, ∀ p ∈ S, ∀ t, |t| ≤ δ →
      ContDiffAt ℝ 1 V (p + t) ∧ |V (p + t) - V p| ≤ L * |t| := by
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open isOpen_interior
    fun p hp ↦ mem_interior_iff_mem_nhds.2 ((hV p hp).eventually (by simp))
  have hC (q : ℝ) (hq : q ∈ Metric.cthickening δ S) : ContDiffAt ℝ 1 V q :=
    interior_subset (hδU hq)
  obtain ⟨L, hL⟩ := (hS.cthickening (r := δ)).exists_bound_of_continuousOn fun q hq ↦
    (((hC q hq).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  refine ⟨δ, hδ, L, fun p hp t ht ↦ ⟨hC _ (Metric.closedBall_subset_cthickening hp δ ?_), ?_⟩⟩
  · rwa [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left]
  · have hm := (convex_closedBall p δ).norm_image_sub_le_of_norm_deriv_le
      (fun q hq ↦ (hC q (Metric.closedBall_subset_cthickening hp δ hq)).differentiableAt
        one_ne_zero)
      (fun q hq ↦ hL q (Metric.closedBall_subset_cthickening hp δ hq))
      (Metric.mem_closedBall_self hδ.le)
      (by rwa [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left] :
        p + t ∈ Metric.closedBall p δ)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hm

namespace PseudoRiemannian

/-!
## B. The Lagrangian along a line of fields
-/

section Line

/-- The change of the scalar-field Lagrangian along a line, on the real line:
`s a + s²/2 c + (V (p + s q) - V p)` has derivative `a + V'(p) q` at `s = 0`, for `V`
differentiable at `p`. -/
lemma hasDerivAt_mul_add_sq_div_two_mul_add_sub {V : ℝ → ℝ} {p : ℝ}
    (hV : DifferentiableAt ℝ V p) (a c q : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * a + s ^ 2 / 2 * c + (V (p + s * q) - V p)) (a + deriv V p * q)
      0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ p + s * q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q).const_add p
  have h2 : HasDerivAt (fun s : ℝ ↦ s * a + s ^ 2 / 2 * c) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).fun_add
      (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).mul_const c)
  exact h2.fun_add ((hV.hasDerivAt.comp_of_eq 0 h1 (by ring)).sub_const (V p))

/-- A bound for the change of the scalar-field Lagrangian along a line: for `|s| ≤ 1`,
`|a| ≤ A`, `|c| ≤ B`, `|q| ≤ P` and `|V (p + s q) - V p| ≤ L |s q|` with `L ≥ 0`,
`|s a + s²/2 c + (V (p + s q) - V p)| ≤ (A + B + L P) |s|`. -/
lemma abs_mul_add_sq_div_two_mul_add_sub_le {V : ℝ → ℝ} {P A B L s a c p q : ℝ}
    (hs : |s| ≤ 1) (ha : |a| ≤ A) (hc : |c| ≤ B) (hq : |q| ≤ P) (hL : 0 ≤ L)
    (hV : |V (p + s * q) - V p| ≤ L * |s * q|) :
    |s * a + s ^ 2 / 2 * c + (V (p + s * q) - V p)| ≤ (A + B + L * P) * |s| := by
  have hs2 : |s ^ 2 / 2| ≤ |s| := by
    rw [abs_div, abs_pow, abs_two]
    nlinarith [abs_nonneg s]
  calc |s * a + s ^ 2 / 2 * c + (V (p + s * q) - V p)|
      ≤ |s| * A + |s| * B + L * (|s| * P) := by
        refine (abs_add_three _ _ _).trans (add_le_add_three ?_ ?_ (hV.trans ?_))
        · rw [abs_mul]
          gcongr
        · rw [abs_mul]
          exact mul_le_mul hs2 hc (abs_nonneg _) (abs_nonneg _)
        · rw [abs_mul]
          gcongr
    _ = (A + B + L * P) * |s| := by ring

end Line

/-!
## C. The Lagrangian along a line of fields is local
-/

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- The scalar-field Lagrangian along `φ + s ψ` is local: it does not move at a point near
which `ψ` vanishes. -/
lemma lagrangian_add_smul_eq_of_eventuallyEq {φ ψ : M → ℝ} {V : ℝ → ℝ} {x : M}
    (hψ : ψ =ᶠ[𝓝 x] 0) (s : ℝ) :
    2⁻¹ * pseudoInner ℝ (gradient I (φ + s • ψ) x) (gradient I (φ + s • ψ) x) + V ((φ + s • ψ) x) =
      2⁻¹ * pseudoInner ℝ (gradient I φ x) (gradient I φ x) + V (φ x) := by
  have h : φ + s • ψ =ᶠ[𝓝 x] φ := by
    filter_upwards [hψ] with y hy
    rw [Pi.add_apply, Pi.smul_apply, hy, Pi.zero_apply, smul_zero, add_zero]
  rw [gradient, gradient, h.mvfderiv_eq, h.eq_of_nhds]

end Gradient

/-!
## D. The first variation in the field
-/

section FieldVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  {n : ℕ} [Fact (finrank ℝ E = n)]

/-- The volume density of the metric instance. -/
local notation "dvol" => Manifold.volumeDensity (n := n) I
  (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))

/-- The first variation of the scalar-field action in the field, weak form, in every
dimension and signature, on manifolds with corners, for a continuous metric: for `ψ` of class `C¹`
vanishing off a compact set `K`, `φ` of class `C¹` at the points of `K` and `V` of class `C¹` at
the points of `φ(K)`, the relative action
`S_φ[g; φ + s ψ] = -∫ ((½ ⟪∇(φ + s ψ), ∇(φ + s ψ)⟫ + V(φ + s ψ)) - (½ ⟪∇φ, ∇φ⟫ + V(φ))) dvol_g`
has derivative `-∫ (⟪∇φ, ∇ψ⟫ + V'(φ) ψ) dvol_g` at `s = 0`. The integrand is
`s ⟪∇φ, ∇ψ⟫ + s²/2 ⟪∇ψ, ∇ψ⟫ + (V(φ + s ψ) - V(φ))` on `K` and zero off it, and `O(|s|)` uniformly
(`abs_mul_add_sq_div_two_mul_add_sub_le`, `IsCompact.exists_pos_forall_abs_sub_le_of_contDiffAt`),
so the integral is differentiated under the sign
(`Manifold.densityIntegrable_and_hasDerivAt_densityIntegral`). -/
lemma hasDerivAt_scalarFieldAction_add_smul {φ ψ : M → ℝ} {V : ℝ → ℝ} {K : Set M}
    (hφ : ∀ x ∈ K, ContMDiffAt I 𝓘(ℝ) 1 φ x) (hV : ∀ x ∈ K, ContDiffAt ℝ 1 V (φ x))
    (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (hK : IsCompact K) (hψK : ∀ x ∉ K, ψ x = 0) :
    HasDerivAt (fun s : ℝ ↦ -Manifold.densityIntegral I (fun x ↦
        (2⁻¹ * pseudoInner ℝ (gradient I (φ + s • ψ) x) (gradient I (φ + s • ψ) x) +
            V ((φ + s • ψ) x)) • dvol x -
          (2⁻¹ * pseudoInner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) • dvol x))
      (-Manifold.densityIntegral I (fun x ↦
        (pseudoInner ℝ (gradient I φ x) (gradient I ψ x) + deriv V (φ x) * ψ x) • dvol x)) 0 := by
  have hv (x : M) (b : Fin n → TangentSpace I x) : 0 ≤ dvol x b :=
    Manifold.volumeDensity_nonneg I _ x b
  have hgc : Continuous fun x ↦ pseudoInner ℝ (gradient I ψ x) (gradient I ψ x) :=
    ((hψ.gradient (n := 0)).pseudoInner_bundle (hψ.gradient (n := 0))).continuous
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn fun x hx ↦
    (((hφ x hx).gradient (n := 0)).pseudoInner_bundle ((hψ x).gradient (n := 0))).continuousAt
      |>.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hgc.continuousOn
  obtain ⟨P, hP⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨δ, hδ, L, hL⟩ := (hK.image_of_continuousOn fun x hx ↦
    (hφ x hx).continuousAt.continuousWithinAt).exists_pos_forall_abs_sub_le_of_contDiffAt
      (by rintro _ ⟨x, hx, rfl⟩; exact hV x hx)
  set ε : ℝ := min 1 (δ / (|P| + 1)) with hε
  have hε0 : 0 < ε := lt_min one_pos (div_pos hδ (by positivity))
  have hsψ (s : ℝ) (hs : |s| ≤ ε) (x : M) (hx : x ∈ K) : |s * ψ x| ≤ δ := by
    rw [abs_mul]
    calc |s| * |ψ x| ≤ δ / (|P| + 1) * (|P| + 1) :=
          mul_le_mul (hs.trans (min_le_right _ _)) ((hP x hx).trans (by linarith [le_abs_self P]))
            (abs_nonneg _) (by positivity)
      _ = δ := div_mul_cancel₀ δ (by positivity)
  set f : ℝ → M → ℝ := fun s x ↦
    2⁻¹ * pseudoInner ℝ (gradient I (φ + s • ψ) x) (gradient I (φ + s • ψ) x) + V ((φ + s • ψ) x) -
      (2⁻¹ * pseudoInner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) with hf
  have hfe (s : ℝ) (x : M) (hx : x ∈ K) : f s x =
      s * pseudoInner ℝ (gradient I φ x) (gradient I ψ x) +
        s ^ 2 / 2 * pseudoInner ℝ (gradient I ψ x) (gradient I ψ x) +
          (V (φ x + s * ψ x) - V (φ x)) := by
    simp only [hf, inner_gradient_add_smul ((hφ x hx).mdifferentiableAt one_ne_zero)
      ((hψ x).mdifferentiableAt one_ne_zero), Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hfK (s : ℝ) (x : M) (hx : x ∉ K) : f s x = 0 := by
    simp only [hf, lagrangian_add_smul_eq_of_eventuallyEq
      (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) hψK) s, sub_self]
  have hs1 (s : ℝ) (x : M) (hx : x ∈ K) : ContMDiffAt I 𝓘(ℝ) 1 (φ + s • ψ) x :=
    (hφ x hx).add (contMDiffAt_const.mul (hψ x))
  have hfc (s : ℝ) (hs : |s| ≤ ε) (x : M) (hx : x ∈ K) : ContinuousAt (f s) x :=
    ((continuousAt_const.mul (((hs1 s x hx).gradient (n := 0)).pseudoInner_bundle
      ((hs1 s x hx).gradient (n := 0))).continuousAt).add
        (((hL _ ⟨x, hx, rfl⟩ _ (hsψ s hs x hx)).1.continuousAt).comp (f := φ + s • ψ)
          (hs1 s x hx).continuousAt)).sub
      ((continuousAt_const.mul (((hφ x hx).gradient (n := 0)).pseudoInner_bundle
        ((hφ x hx).gradient (n := 0))).continuousAt).add
          ((hV x hx).continuousAt.comp (hφ x hx).continuousAt))
  have hbound (s : ℝ) (hs : |s| ≤ ε) (x : M) (hx : x ∈ K) :
      |f s x| ≤ (|A| + |B| + |L| * |P|) * |s| := by
    rw [hfe s x hx]
    exact abs_mul_add_sq_div_two_mul_add_sub_le (hs.trans (min_le_left _ _))
      ((hA x hx).trans (le_abs_self A)) ((hB x hx).trans (le_abs_self B))
      ((hP x hx).trans (le_abs_self P)) (abs_nonneg L)
      (((hL _ ⟨x, hx, rfl⟩ _ (hsψ s hs x hx)).2).trans
        (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _)))
  -- The dominating density `χ dvol`, `χ = 1` on `K`.
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨χ, hχK, -, hχc, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  have hρ₀ : Manifold.DensityIntegrable I (fun x ↦ χ x • dvol x) :=
    Manifold.densityIntegrable_mul_volumeDensity I hχc.isCompact
      (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx) (fun _ _ ↦ χ.continuous.continuousAt)
      fun _ _ ↦ (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  have hf0 (x : M) : f 0 x = 0 := by
    simp only [hf, zero_smul, add_zero, sub_self]
  have hdom : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x b, ‖f s x * dvol x b - f 0 x * dvol x b‖ ≤
      (|A| + |B| + |L| * |P|) * |s - 0| * ‖χ x * dvol x b‖ := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hε0] with s hs x b
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
    rw [hf0, zero_mul, sub_zero, sub_zero, norm_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs (dvol x b), abs_of_nonneg (hv x b)]
    by_cases hx : x ∈ K
    · rw [hχK hx, Pi.one_apply, norm_one, one_mul]
      exact mul_le_mul_of_nonneg_right (hbound s hs x hx) (hv x b)
    · rw [hfK s x hx, abs_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _))
        (mul_nonneg (norm_nonneg _) (hv x b))
  have hderiv (x : M) (b : Fin n → TangentSpace I x) : HasDerivAt (fun s ↦ f s x * dvol x b)
      ((pseudoInner ℝ (gradient I φ x) (gradient I ψ x) + deriv V (φ x) * ψ x) * dvol x b) 0 := by
    by_cases hx : x ∈ K
    · exact ((hasDerivAt_mul_add_sq_div_two_mul_add_sub ((hV x hx).differentiableAt one_ne_zero)
        _ _ (ψ x)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hfe s x hx)).mul_const
          (dvol x b)
    · rw [gradient_eq_zero_of_isClosed hK.isClosed hψK hx, pseudoInner_zero_right,
        hψK x hx, mul_zero, add_zero, zero_mul]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by beta_reduce; rw [hfK s x hx, zero_mul])
  obtain ⟨-, hD⟩ := Manifold.densityIntegrable_and_hasDerivAt_densityIntegral I
    (ρ := fun s x ↦ f s x • dvol x)
    (ρ' := fun x ↦ (pseudoInner ℝ (gradient I φ x) (gradient I ψ x) + deriv V (φ x) * ψ x) • dvol x)
    (Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : ℝ) hε0) fun s hs ↦
      Manifold.densityIntegrable_mul_volumeDensity I hK (hfK s)
        (hfc s (by rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs))
        fun _ _ ↦ (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt)
    hρ₀ hdom (N := ∅) (fun _ ↦ by simp) fun x _ b ↦ hderiv x b
  refine hD.neg.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  beta_reduce
  congr 2
  funext x
  ext b
  simp only [Module.Density.sub_apply, Module.Density.smul_apply, smul_eq_mul, hf]
  ring

end FieldVariation

end PseudoRiemannian

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

open PseudoRiemannian

/-!
## E. Green's identity and the Klein–Gordon equation
-/

section FieldEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The volume density of the metric instance. -/
local notation "dvol" => Manifold.volumeDensity (n := k + 1) I
  (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))

/-- The first variation of the scalar-field action in the field is the Klein–Gordon
operator, in every dimension and signature: for a Levi-Civita connection, `φ` of class `C²`,
`V` of class `C¹` and `ψ` of class `C¹` vanishing off a compact set,
`d/ds S_φ[g; φ + s ψ] = ∫ ψ (□φ - V'(φ)) dvol_g` at `s = 0`, with
`S_φ[g; φ'] = -∫ ((½ ⟪∇φ', ∇φ'⟫ + V(φ')) - (½ ⟪∇φ, ∇φ⟫ + V(φ))) dvol_g` the relative scalar action
at the metric. The weak form (`hasDerivAt_scalarFieldAction_add_smul`) and Green's identity
(`densityIntegral_mul_laplacian_sub_mul_volumeDensity`). -/
lemma hasDerivAt_scalarFieldAction_add_smul_laplacian (hcov : cov.IsPseudoLeviCivitaConnection)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) {K : Set M} (hK : IsCompact K)
    (hψK : ∀ x ∉ K, ψ x = 0) :
    HasDerivAt (fun s : ℝ ↦ -Manifold.densityIntegral I (fun x ↦
        (2⁻¹ * pseudoInner ℝ (gradient I (φ + s • ψ) x) (gradient I (φ + s • ψ) x) +
            V ((φ + s • ψ) x)) • dvol x -
          (2⁻¹ * pseudoInner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) • dvol x))
      (Manifold.densityIntegral I (fun x ↦
        (ψ x * (cov.divergence (gradient I φ) x - deriv V (φ x))) • dvol x)) 0 := by
  refine (hasDerivAt_scalarFieldAction_add_smul (fun x _ ↦ (hφ.of_le one_le_two) x)
    (fun x _ ↦ hV.contDiffAt) hψ hK hψK).congr_deriv ?_
  exact (hcov.densityIntegral_mul_laplacian_sub_mul_volumeDensity (fun x _ ↦ hφ x) hψ hK hψK
    (f := fun x ↦ deriv V (φ x)) fun x _ ↦
      ((hV.continuous_deriv le_rfl).comp hφ.continuous).continuousAt).symm

/-- Stationarity of the scalar-field action in the field is the Klein–Gordon equation, in
every dimension and signature: for a Levi-Civita connection of a `C¹` metric, `φ` of class `C²`
and `V` of class `C¹`, the relative action `S_φ[g; φ + s ψ]` is stationary at `s = 0` for every
test field `ψ` of class `C^r` (`1 ≤ r ≤ ∞`) vanishing off a compact set exactly when
`□φ = V'(φ)` everywhere. The first variation is `∫ ψ (□φ - V'(φ)) dvol_g`
(`hasDerivAt_scalarFieldAction_add_smul_laplacian`), and the fundamental lemma
(`Manifold.eq_zero_of_forall_densityIntegral_volumeDensity_eq_zero`) applies to the continuous
`□φ - V'(φ)`. -/
lemma forall_hasDerivAt_scalarFieldAction_add_smul_iff (hcov : cov.IsPseudoLeviCivitaConnection)
    {r : ℕ∞ω} (hr₁ : 1 ≤ r) (hr : r ≤ ∞) [IsManifold I r M] {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V) :
    (∀ (ψ : M → ℝ) (K : Set M), ContMDiff I 𝓘(ℝ) r ψ → IsCompact K → (∀ x ∉ K, ψ x = 0) →
      HasDerivAt (fun s : ℝ ↦ -Manifold.densityIntegral I (fun x ↦
        (2⁻¹ * pseudoInner ℝ (gradient I (φ + s • ψ) x) (gradient I (φ + s • ψ) x) +
            V ((φ + s • ψ) x)) • dvol x -
          (2⁻¹ * pseudoInner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) • dvol x)) 0 0) ↔
      ∀ x, cov.divergence (gradient I φ) x = deriv V (φ x) := by
  have : IsManifold I (0 + 2) M := by rw [zero_add]; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (0 + 1) E (TangentSpace I : M → Type _) := by
    rw [zero_add]; infer_instance
  have : ContMDiffCovariantDerivative cov 0 := hcov.contMDiffCovariantDerivative
  have hf : Continuous fun x ↦ cov.divergence (gradient I φ) x - deriv V (φ x) :=
    (contMDiff_zero_iff.1 (cov.contMDiff_divergence_gradient (n := 0) hφ)).sub
      ((hV.continuous_deriv le_rfl).comp hφ.continuous)
  refine ⟨fun hst x ↦ sub_eq_zero.1
    (Manifold.eq_zero_of_forall_densityIntegral_volumeDensity_eq_zero (n := k + 1) I hr
      (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)) hf (fun h hh hhc ↦ ?_)
      fun v hv ↦ PseudoInnerProductSpace.pseudoInner_nondegenerate v hv), fun hKG ψ K hψ hK hψK ↦
        ?_⟩
  · rw [← (hcov.hasDerivAt_scalarFieldAction_add_smul_laplacian hφ hV (hh.of_le hr₁) hhc
      fun _ ↦ image_eq_zero_of_notMem_tsupport).unique
      (hst h (tsupport h) hh hhc fun _ ↦ image_eq_zero_of_notMem_tsupport)]
    congr 1
    funext y
    ext b
    simp only [Module.Density.smulRight_apply, Module.Density.smul_apply, smul_eq_mul]
    ring
  · refine (hcov.hasDerivAt_scalarFieldAction_add_smul_laplacian hφ hV (hψ.of_le hr₁) hK
      hψK).congr_deriv ?_
    have h0 : (fun x ↦ (ψ x * (cov.divergence (gradient I φ) x - deriv V (φ x))) • dvol x) = 0 :=
      funext fun x ↦ by
        rw [hKG x, sub_self, mul_zero]
        exact zero_smul ℝ (dvol x)
    rw [h0, Manifold.densityIntegral_zero]

/-- The first variation in the field vanishes for all compactly supported tests
exactly when the stress tensor is conserved and every constant component of the
field is at a critical point of the potential. No additional boundary test is
needed for a constant region inside a nonconstant component. -/
lemma stationary_scalarField_iff_divergenceBilin_eq_zero
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {r : ℕ∞ω} (hr₁ : 1 ≤ r) (hr : r ≤ ∞) [IsManifold I r M] {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V) :
    (∀ (ψ : M → ℝ) (K : Set M), ContMDiff I 𝓘(ℝ) r ψ → IsCompact K → (∀ x ∉ K, ψ x = 0) →
      HasDerivAt (fun s : ℝ ↦ -Manifold.densityIntegral I (fun x ↦
        (2⁻¹ * pseudoInner ℝ (gradient I (φ + s • ψ) x) (gradient I (φ + s • ψ) x) +
            V ((φ + s • ψ) x)) • dvol x -
          (2⁻¹ * pseudoInner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) • dvol x)) 0 0) ↔
      (∀ x, cov.divergenceBilin (scalarFieldStress I φ V) x = 0) ∧
        ∀ x, Set.EqOn φ (fun _ ↦ φ x) (connectedComponent x) → HasDerivAt V 0 (φ x) := by
  have : IsManifold I (0 + 2) M := by rw [zero_add]; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (0 + 1) E (TangentSpace I : M → Type _) := by
    rw [zero_add]; infer_instance
  have : ContMDiffCovariantDerivative cov 0 := hcov.contMDiffCovariantDerivative
  exact (hcov.forall_hasDerivAt_scalarFieldAction_add_smul_iff (k := k) hr₁ hr hφ hV).trans
    (hcov.isPseudoMetricCompatible.kleinGordon_iff_divergenceBilin_scalarFieldStress_eq_zero
      (fun x v ↦ by simp [hcov.torsion]) hφ (fun x ↦ hV.differentiable one_ne_zero (φ x)))

end FieldEquation

/-!
## F. The action principle in the metric and the field
-/

section ActionPrinciple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- The volume density of the metric instance. -/
local notation "dvol" => Manifold.volumeDensity (n := k + 1) I
  (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))

/-- The metric instance as a field of forms. -/
local notation "g%" => fun y : M ↦
  (ContinuousLinearEquiv.symm (PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)) :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)

/-- The action principle of the Einstein–scalar system, in every dimension and signature:
for a `C²` metric `g` with Levi-Civita connection `∇` on a boundaryless `C³` manifold, a
coupling `κ ≠ 0`, a field `φ` of class `C²` and a potential `V` of class `C¹`, the total action
`A(G, φ') = ∫ ((scal_G - 2Λ) dvol_G - (scal_g - 2Λ) dvol_g) + 2κ S(G, φ')`, with the relative
scalar action `S(G, φ') = -∫ ((½ G⁻¹(dφ', dφ') + V(φ')) dvol_G - (½ ⟪∇φ, ∇φ⟫ + V(φ)) dvol_g)`, is
stationary along every family `gₛ = g + s h` of `C²` metrics with Levi-Civita connections, for
every symmetric `C²` field `h` vanishing off a compact set, and along every line `φ + s ψ` at the
metric, for every test field `ψ` of class `C^r` (`1 ≤ r ≤ ∞`) vanishing off a compact set, exactly
when `(g, φ)` solves the Einstein–scalar system (`PseudoRiemannian.IsEinsteinScalarSolution`). In
the metric it is `action_stationary_scalarField_iff`; along `φ + s ψ` the gravitational term is
the constant `∫ 0 = 0`, since the relative Einstein–Hilbert integral does not see the field, and
the matter term is the Klein–Gordon variation (`forall_hasDerivAt_scalarFieldAction_add_smul_iff`).
-/
lemma action_stationary_einsteinScalar_iff (hcov : cov.IsPseudoLeviCivitaConnection) (Λ : ℝ)
    {κ : ℝ} (hκ : κ ≠ 0) {r : ℕ∞ω} (hr₁ : 1 ≤ r) (hr : r ≤ ∞) [IsManifold I r M] {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V) :
    ((∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      IsCompact K → (∀ x ∉ K, h x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
        (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
            TangentSpace I x →L[ℝ] ℝ) +
            s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
                Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x -
              (cov.scalarCurvature x - 2 * Λ) • dvol x) +
            2 * κ * -Manifold.densityIntegral I (fun x ↦
              (2⁻¹ * mvfderiv I φ x (((gs s).pseudoInner x).inverse (mvfderiv I φ x)) + V (φ x)) •
                  Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x -
                (2⁻¹ * pseudoInner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) •
                  dvol x)) 0 0) ∧
      ∀ (ψ : M → ℝ) (K : Set M), ContMDiff I 𝓘(ℝ) r ψ → IsCompact K → (∀ x ∉ K, ψ x = 0) →
        HasDerivAt (fun s : ℝ ↦ Manifold.densityIntegral I (fun x ↦
            (cov.scalarCurvature x - 2 * Λ) • Manifold.volumeDensity (n := k + 1) I g% x -
              (cov.scalarCurvature x - 2 * Λ) • dvol x) +
            2 * κ * -Manifold.densityIntegral I (fun x ↦
              (2⁻¹ * mvfderiv I (φ + s • ψ) x ((g% x).inverse (mvfderiv I (φ + s • ψ) x)) +
                  V ((φ + s • ψ) x)) • Manifold.volumeDensity (n := k + 1) I g% x -
                (2⁻¹ * pseudoInner ℝ (gradient I φ x) (gradient I φ x) + V (φ x)) •
                  dvol x)) 0 0) ↔
      IsEinsteinScalarSolution I M Λ κ φ V := by
  have h2κ : 2 * κ ≠ 0 := mul_ne_zero two_ne_zero hκ
  have hvol : Manifold.volumeDensity (n := k + 1) I g% = dvol := by
    simp only [coe_flatEquiv]
  have hrel : Manifold.densityIntegral I (fun x ↦
      (cov.scalarCurvature x - 2 * Λ) • Manifold.volumeDensity (n := k + 1) I g% x -
        (cov.scalarCurvature x - 2 * Λ) • dvol x) = 0 := by
    simp only [hvol, sub_self]
    exact Manifold.densityIntegral_zero I
  have key (F : ℝ → ℝ) : HasDerivAt (fun s ↦ 0 + 2 * κ * F s) 0 0 ↔ HasDerivAt F 0 0 :=
    ⟨fun hd ↦ ((hd.const_mul (2 * κ)⁻¹).congr_deriv (mul_zero _)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by beta_reduce; rw [zero_add, inv_mul_cancel_left₀ h2κ]),
      fun hd ↦ ((hd.const_mul (2 * κ)).const_add 0).congr_deriv (by rw [mul_zero])⟩
  have hKG := hcov.forall_hasDerivAt_scalarFieldAction_add_smul_iff (k := k) hr₁ hr hφ hV
  have hLC (x : M) : cov.divergence (gradient I φ) x = laplacian I φ x :=
    hcov.divergence_gradient_eq_laplacian (hφ x).mdifferentiableAt_gradient
  rw [hcov.action_stationary_scalarField_iff Λ κ (hφ.of_le one_le_two)
    (hV.continuous.comp hφ.continuous), hrel]
  simp only [mvfderiv_inverse_flatEquiv_apply, hvol]
  refine (and_congr_right fun _ ↦ (forall_congr' fun ψ ↦ forall_congr' fun K ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ key _).trans hKG).trans ?_
  rw [IsEinsteinScalarSolution]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ⟨hφ x, ?_⟩, fun h x ↦ ?_⟩
  · rw [← hLC, h x]
    exact (hV.differentiable one_ne_zero (φ x)).hasDerivAt
  · rw [hLC]
    exact (h x).2.deriv.symm

end ActionPrinciple

end CovariantDerivative.IsPseudoLeviCivitaConnection
