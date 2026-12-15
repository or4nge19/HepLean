/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.DensityPositivity
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.DivergenceIntegrals
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WaveEnergy

/-!
# Energy balance on regions with a lateral boundary

* `waveEnergy` integrates mixed stress against a hypersurface density.
* `fluxDensity_eq_smul_hypersurfaceDensity` identifies the boundary contraction on spacelike
  faces by a Gram determinant, with either orientation.
* `waveEnergy_sub_add_flux` applies the metric divergence theorem to the forced equation.

## i. Overview

The two faces are parts of the same regular-boundary parametrization. The lateral term
  uses the twisted form, so a null side requires no unit normal.

## ii. Key results

* `ContinuousAlternatingMap.cons_eq_smul_of_apply_eq_zero`
* `fluxDensity_waveCurrent_eq`
* `waveEnergy_sub_add_flux`
* `waveEnergy_eq_of_isKilling`

## iii. Table of contents

- A. Energy balance on regions with a lateral boundary

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques*, Fascicule de résultats, 11.3.4.
* A. Bernal and M. Sánchez, *Smoothness of time functions and the metric splitting of
  globally hyperbolic spacetimes*, Theorem 1.1 (spacelike time slices).
-/

/-!
## A. Energy balance on regions with a lateral boundary
-/

@[expose] public section

open Set Filter Module PseudoInnerProductSpace ContinuousAlternatingMap
open scoped Manifold Topology ContDiff

noncomputable section

/-- A top form paired with a tangent frame sees only the transverse component of its
first argument. This includes singular frames. -/
lemma ContinuousAlternatingMap.cons_eq_smul_of_apply_eq_zero
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [FiniteDimensional ℝ E]
    {k : ℕ} [Fact (finrank ℝ E = k + 1)] (α : E [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    {l : E →L[ℝ] ℝ} {n : E} (hn : l n = 1) {w : Fin k → E} (hw : ∀ i, l (w i) = 0)
    (u : E) : α (Fin.cons u w) = l u • α (Fin.cons n w) := by
  let v := u - l u • n
  have hv : l v = 0 := by simp [v, hn]
  have hdep : ¬ LinearIndependent ℝ (Fin.cons v w : Fin (k + 1) → E) := by
    intro hi
    have hspan := hi.span_eq_top_of_card_eq_finrank'
      ((Fintype.card_fin _).trans (Fact.out : finrank ℝ E = k + 1).symm)
    have hle : Submodule.span ℝ (range (Fin.cons v w)) ≤ LinearMap.ker l.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact hv
      | succ i => exact hw i
    rw [hspan] at hle
    have hzero : l n = 0 := hle (Submodule.mem_top (R := ℝ))
    exact one_ne_zero (hn.symm.trans hzero)
  have hz : α (Fin.cons v w) = 0 := α.toAlternatingMap.map_linearDependent _ hdep
  have he := α.cons_add w (l u • n) v
  have heq : l u • n + v = u := by unfold v; abel
  rw [α.cons_smul, hz, add_zero, heq] at he
  exact he

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {k : ℕ} {f : M₀ → M} {X J : Π x : M, TangentSpace I x}
  {n : Π y : M₀, TangentSpace I (f y)} {φ : M → ℝ} {V : ℝ → ℝ}

/-- For spatially compact differential on a strip the integrated mixed stress vanishes
on all sufficiently distant walls. No regularity of the walls or of the two vector fields
is needed for this support statement. -/
lemma eventually_integral_scalarFieldStress_eq_zero {a b : ℝ} {K : Set ℝ}
    {wall : ℝ → ℝ → M} {Y : Π x : M, TangentSpace I x} (hK : IsCompact K)
    (hd : ∀ t ∈ uIcc a b, ∀ R ∉ K, mvfderiv I φ (wall t R) = 0) :
    ∀ᶠ R in atTop, (∫ t in a..b,
      scalarFieldStress I φ 0 (wall t R) (X (wall t R)) (Y (wall t R))) = 0 := by
  obtain ⟨B, hB⟩ := hK.bddAbove
  filter_upwards [eventually_gt_atTop B] with R hR
  refine Eq.trans (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_)
    intervalIntegral.integral_zero
  intro t ht
  have he := hd t ht R (fun hm ↦ hR.not_ge (hB hm))
  simp [scalarFieldStress_apply, he, gradient_eq_zero_iff.mpr he]

local notation "dvol" => Manifold.volumeDensity (n := k + 1) I
  (fun x ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I x))

variable (I I₀) in
/-- The volume density of the first fundamental form of a parametrized hypersurface. -/
def hypersurfaceDensity (f : M₀ → M) (y : M₀) :
    AbsDensity ℝ (TangentSpace I₀ y) ℝ (Fin k) :=
  Module.Density.ofBilin
    ((pseudoInnerSL : TangentSpace I (f y) →L[ℝ] TangentSpace I (f y) →L[ℝ] ℝ).toLinearMap₁₂.compl₁₂
      (mfderiv I₀ I f y).toLinearMap (mfderiv I₀ I f y).toLinearMap)

variable (I) in
/-- Mixed energy density relative to the chosen surface element. -/
def waveEnergyDensity (φ : M → ℝ) (V : ℝ → ℝ) (X : Π x : M, TangentSpace I x)
    (f : M₀ → M) (n : Π y : M₀, TangentSpace I (f y))
    (σ : Π y : M₀, AbsDensity ℝ (TangentSpace I₀ y) ℝ (Fin k)) (y : M₀) :
    AbsDensity ℝ (TangentSpace I₀ y) ℝ (Fin k) :=
  scalarFieldStress I φ V (f y) (X (f y)) (n y) • σ y

variable [IsManifold I₀ 1 M₀] [MeasurableSpace E₀] [BorelSpace E₀] [Fact (finrank ℝ E₀ = k)]

variable (I I₀) in
/-- Energy on a slice parametrized by `f`, with normal `n` and surface element `σ`.
For a portion of the slice take the indicator of its induced density. -/
def waveEnergy (φ : M → ℝ) (V : ℝ → ℝ) (X : Π x : M, TangentSpace I x)
    (f : M₀ → M) (n : Π y : M₀, TangentSpace I (f y))
    (σ : Π y : M₀, AbsDensity ℝ (TangentSpace I₀ y) ℝ (Fin k)) : ℝ :=
  Manifold.densityIntegral I₀ (waveEnergyDensity I φ V X f n σ)

/-- If the energy is nonpositive, all first derivatives vanish at every point with nonzero
surface density where the chart representative of the energy density is continuous. -/
lemma mvfderiv_eq_zero_of_waveEnergy_nonpos [IsLorentzian I M]
    {σ : Π y : M₀, AbsDensity ℝ (TangentSpace I₀ y) ℝ (Fin k)}
    (hV : ∀ y, V (φ (f y)) ≤ 0) (hn : ∀ y, IsTimelike (n y))
    (hX : ∀ y, IsFutureTimelike (n y) (X (f y))) (hσ : ∀ y w, 0 ≤ σ y w)
    (hi : Manifold.DensityIntegrable I₀ (waveEnergyDensity I φ V X f n σ))
    (he : waveEnergy I I₀ φ V X f n σ ≤ 0) {y : M₀} (hy : σ y ≠ 0)
    (hc : ContinuousWithinAt (Manifold.chartDensity I₀ (waveEnergyDensity I φ V X f n σ) y)
      (range I₀) (extChartAt I₀ y y)) :
    mvfderiv I φ (f y) = 0 := by
  by_contra hd
  have hg : gradient I φ (f y) ≠ 0 := fun h ↦ hd (gradient_eq_zero_iff.mp h)
  have hw := wickForm_pos (coindex_eq_one (f y)) (α := pseudoInnerSL (𝕜 := ℝ) (n y))
    (by rw [sharpL_pseudoInnerSL]; exact hn y) hg
  have hp := wickForm_le_scalarFieldStress (hX y).1 (hn y) (hX y).2 (hV y)
  have ht := lt_of_lt_of_le (mul_pos (div_pos (hX y).1 (mul_pos (by norm_num) (hX y).2)) hw) hp
  refine he.not_gt (Manifold.densityIntegral_pos I₀ hi (fun z w ↦ ?_) ?_ hc)
  · rw [waveEnergyDensity, Module.Density.smul_apply, smul_eq_mul]
    exact mul_nonneg (nonnegOnTimelikePairs_scalarFieldStress (hV z) _ _
      (hX z).1 (hn z) (hX z).2) (hσ z w)
  · exact smul_ne_zero ht.ne' hy

variable [Fact (finrank ℝ E = k + 1)]
  {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
  {o : M₀ → Orientation ℝ E₀ (Fin k)}

variable (I I₀) in
/-- Flux density on a parametrized boundary, including null faces. -/
def fluxDensity (J : Π x : M, TangentSpace I x) (f : M₀ → M)
    (ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1)))
    (o : M₀ → Orientation ℝ E₀ (Fin k)) :
    Π y : M₀, AbsDensity ℝ (TangentSpace I₀ y) ℝ (Fin k) :=
  DifferentialForm.orientedDensity I₀ o fun y ↦
    DifferentialForm.pullback I₀ I f (fun x ↦ curryLeft (E := E) (F := ℝ)
      (DifferentialForm.ofDensity I dvol x (ĩ y (o y))) (J x)) y

omit [IsManifold I₀ 1 M₀] [MeasurableSpace E₀] [BorelSpace E₀] in
/-- Adjoining a unit timelike normal to a tangent frame preserves its absolute Gram volume. -/
lemma volumeDensity_cons_unit_normal {y : M₀} {ν : TangentSpace I (f y)}
    (hν : pseudoInner ℝ ν ν = 1) (hperp : ∀ w, pseudoInner ℝ ν (mfderiv I₀ I f y w) = 0)
    (w : Fin k → TangentSpace I₀ y) :
    dvol (f y) (Fin.cons ν fun i ↦ mfderiv I₀ I f y (w i)) =
      hypersurfaceDensity (k := k) I I₀ f y w := by
  have h1 : pseudoInnerSL (𝕜 := ℝ) ν ν = 1 := hν
  have h0 : ∀ i, pseudoInnerSL (𝕜 := ℝ) ν (mfderiv I₀ I f y (w i)) = 0 :=
    fun i ↦ hperp (w i)
  rw [Manifold.volumeDensity_apply, hypersurfaceDensity, Module.Density.ofBilin_apply,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, h1, h0,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul, Fin.succAbove_zero]
  rfl

omit [IsManifold I₀ 1 M₀] [MeasurableSpace E₀] [BorelSpace E₀] in
/-- On a spacelike face the boundary contraction is the normal component times the
induced density, with sign given by the outward-first orientation. -/
lemma fluxDensity_eq_smul_hypersurfaceDensity {y : M₀} {ν : TangentSpace I (f y)} {ε : ℝ}
    (hν : pseudoInner ℝ ν ν = 1) (hperp : ∀ w, pseudoInner ℝ ν (mfderiv I₀ I f y w) = 0)
    (hs : ∀ w : Fin k → E₀, (o y).frameSign w = ε * (ĩ y (o y)).frameSign
      (Fin.cons ν fun i ↦ mfderiv I₀ I f y (w i))) :
    fluxDensity I I₀ J f ĩ o y =
      (ε * pseudoInner ℝ (J (f y)) ν) • hypersurfaceDensity I I₀ f y := by
  refine Module.Density.ext fun w ↦ ?_
  let b : Fin k → TangentSpace I (f y) := fun i ↦ mfderiv I₀ I f y (w i)
  let ξ := ĩ y (o y)
  let α : TangentSpace I (f y) [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    DifferentialForm.ofDensity I dvol (f y) ξ
  have he : fluxDensity I I₀ J f ĩ o y w =
      (o y).frameSign w • α (Fin.cons (J (f y)) b) :=
    DifferentialForm.orientedDensity_apply I₀ o _ y w
  have hd : ξ.frameSign (Fin.cons ν b) • α (Fin.cons ν b) = dvol (f y) (Fin.cons ν b) := by
    have h := congrArg (fun ρ ↦ ρ (f y) (Fin.cons ν b))
      (DifferentialForm.orientedDensity_ofDensity I (ρ := dvol) (fun _ ↦ ξ))
    exact (DifferentialForm.orientedDensity_apply I (fun _ ↦ ξ) _ (f y)
      (Fin.cons ν b)).symm.trans h
  have : Fact (finrank ℝ (TangentSpace I (f y)) = k + 1) := ‹Fact (finrank ℝ E = k + 1)›
  have hw : ∀ i, pseudoInnerSL (𝕜 := ℝ) ν (b i) = 0 := fun i ↦ hperp (w i)
  rw [he, α.cons_eq_smul_of_apply_eq_zero (l := pseudoInnerSL (𝕜 := ℝ) ν) hν hw,
    hs w, Module.Density.smul_apply, ← volumeDensity_cons_unit_normal hν hperp w,
    real_pseudoInner_comm ν (J (f y))]
  dsimp only [ξ, b] at hd
  rw [← hd, pseudoInnerSL_apply]
  simp only [b, smul_eq_mul]
  ring

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [BoundarylessManifold I M]
  [IsManifold I 2 M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {A K Z : Set M} {S₀ S₁ : Set M₀} {F : M → ℝ}

local notation "surfaceOn" S:max => fun y : M₀ ↦
  ite (y ∈ S) (hypersurfaceDensity (k := k) I I₀ f y) 0
local notation "Jφ" => waveCurrent I φ 0 X
local notation "side" => fun y : M₀ ↦
  ite (y ∈ max S₀ S₁) 0 (fluxDensity I I₀ (waveCurrent I φ 0 X) f ĩ o y)

open Classical

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [BoundarylessManifold I M]
    [IsManifold I 2 M] [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    [IsManifold I₀ 1 M₀] [MeasurableSpace E₀] [BorelSpace E₀] in
/-- Splitting the wave flux density into upper cap, lower cap and lateral terms is a
pointwise operation and requires no regularity of the field. -/
lemma fluxDensity_waveCurrent_eq
    (hdis : Disjoint S₀ S₁)
    (hn : ∀ y ∈ S₀ ∪ S₁, pseudoInner ℝ (n y) (n y) = 1)
    (hperp : ∀ y ∈ S₀ ∪ S₁, ∀ w, pseudoInner ℝ (n y) (mfderiv I₀ I f y w) = 0)
    (hs : ∀ y ∈ S₀ ∪ S₁, ∀ w : Fin k → E₀, (o y).frameSign w =
      (if y ∈ S₀ then (-1 : ℝ) else 1) * (ĩ y (o y)).frameSign
        (Fin.cons (n y) fun i ↦ mfderiv I₀ I f y (w i))) :
    fluxDensity I I₀ Jφ f ĩ o =
      waveEnergyDensity I φ 0 X f n (surfaceOn S₁) -
        waveEnergyDensity I φ 0 X f n (surfaceOn S₀) + side := by
  funext y
  have hz (c : ℝ) : c • (0 : AbsDensity ℝ (TangentSpace I₀ y) ℝ (Fin k)) = 0 := by
    ext w
    simp
  by_cases hy : y ∈ S₀ ∪ S₁
  · rw [fluxDensity_eq_smul_hypersurfaceDensity (hn y hy) (hperp y hy) (hs y hy),
      inner_waveCurrent_left, Pi.add_apply, Pi.sub_apply, ite_eq_left hy, add_zero]
    rcases hy with hy | hy
    · simp only [waveEnergyDensity, ite_eq_left hy, ite_eq_right (disjoint_left.mp hdis hy),
        hz, zero_sub, neg_one_mul]
      ext w
      simp
    · simp only [waveEnergyDensity, ite_eq_left hy, ite_eq_right (disjoint_left.mp hdis.symm hy),
        hz, sub_zero, one_mul]
  · have h₀' : y ∉ S₀ := fun h ↦ hy (.inl h)
    have h₁' : y ∉ S₁ := fun h ↦ hy (.inr h)
    simp only [Pi.add_apply, Pi.sub_apply, waveEnergyDensity, ite_eq_right hy, ite_eq_right h₀',
      ite_eq_right h₁', sub_self, zero_add]

variable (hcov : cov.IsPseudoLeviCivitaConnection)
    (hK : IsClosed K) (hφK : ∀ x ∉ K, mvfderiv I φ x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, MeasureTheory.Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hφ : ∀ x ∈ A ∩ K, CMDiffAt 2 φ x) (hX : ∀ x ∈ A ∩ K, CMDiffAt 1 (T% X) x)
    (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    (hcover : ∀ x₀ : M, MeasureTheory.Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₀).source)) = 0)
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, MeasureTheory.Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    (hdis : Disjoint S₀ S₁)
    (hn : ∀ y ∈ S₀ ∪ S₁, pseudoInner ℝ (n y) (n y) = 1)
    (hperp : ∀ y ∈ S₀ ∪ S₁, ∀ w, pseudoInner ℝ (n y) (mfderiv I₀ I f y w) = 0)
    (hs : ∀ y ∈ S₀ ∪ S₁, ∀ w : Fin k → E₀, (o y).frameSign w =
      (if y ∈ S₀ then (-1 : ℝ) else 1) * (ĩ y (o y)).frameSign
        (Fin.cons (n y) fun i ↦ mfderiv I₀ I f y (w i)))


include hcov hK hφK hA hc hZ hφ hX hf hfi hfr hcover hout hdis hn hperp hs

/-- Energy balance with an arbitrary lateral boundary. The support may extend beyond the
slab. Only its intersection with the integration region must be compact. The cap normals
are future unit normals on both faces, so the lower face has negative boundary sign. -/
lemma waveEnergy_sub_add_flux
    (h₀ : Manifold.DensityIntegrable I₀ (waveEnergyDensity I φ 0 X f n (surfaceOn S₀)))
    (h₁ : Manifold.DensityIntegrable I₀ (waveEnergyDensity I φ 0 X f n (surfaceOn S₁)))
    (hlat : Manifold.DensityIntegrable I₀ side)
    (hwave : ∀ x ∈ A ∩ K, laplacian I φ x = F x) :
    waveEnergy I I₀ φ 0 X f n (surfaceOn S₁) -
      waveEnergy I I₀ φ 0 X f n (surfaceOn S₀) +
      Manifold.densityIntegral I₀ side =
      Manifold.densityIntegral I (fun x ↦ if x ∈ A then
        (F x * mvfderiv I φ x (X x) +
          2⁻¹ * metricInner (scalarFieldStress I φ 0 x) (lieDerivativeMetric I X x)) •
          dvol x else 0) := by
  have hjK : ∀ x ∉ K, Jφ x = 0 := by
    intro x hx
    have hg : gradient I φ x = 0 := gradient_eq_zero_iff.mpr (hφK x hx)
    have ht : scalarFieldStress I φ 0 x (X x) = 0 := by
      ext w
      simp [scalarFieldStress_apply, hg, gradient_eq_zero_iff.mp hg]
    rw [waveCurrent, ht, _root_.map_zero]
  have hj : ∀ x ∈ A ∩ K, CMDiffAt 1 (T% Jφ) x :=
    fun x hx ↦ contMDiffAt_waveCurrent (hφ x hx) contMDiffAt_const (hX x hx)
  have he := fluxDensity_waveCurrent_eq (X := X) (φ := φ) hdis hn hperp hs
  obtain ⟨hi, hsub⟩ := Manifold.densityIntegrable_sub_and_densityIntegral_sub I₀ h₁ h₀
  obtain ⟨hbi, hadd⟩ := Manifold.densityIntegrable_add_and_densityIntegral_add I₀ hi hlat
  rw [← he] at hbi hadd
  unfold waveEnergy
  rw [← hsub, ← hadd]
  refine (hcov.densityIntegral_divergence_mul_volumeDensity_eq_flux hK hjK hA hc hZ hj
    hf hfi hfr hcover hout o hbi).symm.trans ?_
  congr 1
  funext x
  split_ifs with hx
  · by_cases hk : x ∈ K
    · have hx' : x ∈ A ∩ K := ⟨hx, hk⟩
      rw [divergence_waveCurrent hcov (hφ x hx') (V := 0) (by fun_prop)
        ((hX x hx').mdifferentiableAt one_ne_zero), hwave x hx']
      simp
    · have hg : gradient I φ x = 0 := gradient_eq_zero_iff.mpr (hφK x hk)
      have ht : scalarFieldStress I φ 0 x = 0 := by
        ext u v
        simp [scalarFieldStress_apply, hg, gradient_eq_zero_iff.mp hg]
      rw [cov.divergence_eq_zero_of_isClosed hK hjK hk, ht, gradient_eq_zero_iff.mp hg,
        metricInner_zero_left]
      simp
  · rfl

/-- A Killing multiplier conserves energy between the caps of a homogeneous wave region
when the integrated lateral flux vanishes. -/
lemma waveEnergy_eq_of_isKilling
    (h₀ : Manifold.DensityIntegrable I₀ (waveEnergyDensity I φ 0 X f n (surfaceOn S₀)))
    (h₁ : Manifold.DensityIntegrable I₀ (waveEnergyDensity I φ 0 X f n (surfaceOn S₁)))
    (hlat : Manifold.DensityIntegrable I₀ side)
    (hkill : IsKilling I X)
    (hwave : ∀ x ∈ A ∩ K, laplacian I φ x = 0) (hside : Manifold.densityIntegral I₀ side = 0) :
    waveEnergy I I₀ φ 0 X f n (surfaceOn S₁) = waveEnergy I I₀ φ 0 X f n (surfaceOn S₀) := by
  have he := waveEnergy_sub_add_flux (F := 0) hcov hK hφK hA hc hZ hφ hX hf hfi hfr hcover
    hout hdis hn hperp hs h₀ h₁ hlat hwave
  apply sub_eq_zero.mp
  have hz (x : M) : (0 : ℝ) • dvol x = 0 := by
    ext w
    simp
  simp only [hside, add_zero, hkill.lieDerivativeMetric_eq_zero, Pi.zero_apply, zero_mul,
    metricInner_zero_right, mul_zero, hz, ite_self] at he
  exact he.trans (Manifold.densityIntegral_zero I (M := M) (W := ℝ) (n := k + 1))

end PseudoRiemannian
