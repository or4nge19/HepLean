/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.IndexComparison
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Variation.Timelike

/-!
# Index comparison on the future horismos

A positive direction of the submanifold index form yields a timelike deformation with
one endpoint on the immersed source and the other fixed.

## i. Overview

The acceleration pairing absorbs
the difference between the index density and its corrected mean. Orthogonality makes the
first derivative of the squared speed vanish. The positive mean controls both sides of each
break.

For the first variation, a stationary reparametrization places the endpoint velocity
in the acceleration term. Comparing two curves with timelike relative velocity
then extends the inequality to right derivatives and arbitrary source sets.

* `inner_velocity_nonneg_of_notMem_chronoFuture` gives the one-sided inequality.
* `TimeOrientation.isFutureNullNormal_of_notMem_chronoFuture` gives normality at every
  interior preimage where the parametrization is differentiable.
* `exists_timelike_variation_of_indexForm_pos` realizes the prescribed variation field.
* `submanifoldIndexForm_nonpos_of_horismos` excludes positive index on the horismos.
* `integral_ricci_le_of_horismos` uses `C¹` scalar weights vanishing at the end.
* `affine_time_le_of_integral_ricci_ge` allows a weighted deficit of null Ricci curvature.
* `affine_time_le_of_horismos` bounds the affine time under null convergence along the ray.
* `TimeOrientation.affine_time_le_one_of_nonnegOnNullCone` treats normalized normals.

## ii. Key results

* `exists_timelike_variation_of_inner_acceleration_lt_indexForm`
* `affine_time_le_of_integral_ricci_ge`
* `affine_time_le_of_horismos`
* `affine_time_le_one_of_nonnegOnNullCone`

## iii. Table of contents

- A. Index comparison on the future horismos

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.IndexComparison`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Variation.Timelike`
-/

/-!
## A. Index comparison on the future horismos
-/

public section

open Bundle Filter Set PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff

open Module MeasureTheory

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  {ι : N → M} {o : TimeOrientation I M} {p : N} {k : TangentSpace I (ι p)}
  {γ : ℝ → M} {b : ℝ}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

local notation "S" => Icc 0 b
local notation "C" => TimeOrientation.coneStructure o
local notation "T" => fun t ↦ TotalSpace.snd (velocityWithin I γ S t)

/-- A future causal geodesic admits a timelike deformation with prescribed initial
curve and fixed terminal point whenever the index of a transverse field exceeds the
initial acceleration pairing. No source submanifold is needed. -/
lemma exists_timelike_variation_of_inner_acceleration_lt_indexForm
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    {L : ℝ → M} (hL : ContMDiffAt 𝓘(ℝ) I 2 L 0) {w : TangentSpace I (L 0)}
    (hw : w ∈ (C).cone (L 0))
    (h0 : velocityWithin I γ S 0 = ⟨L 0, w⟩)
    (V : ∀ t, TangentSpace I (γ t))
    (hV : IsPiecewiseContMDiffOn I.tangent 1
      (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) 0 b)
    (hv0 : velocity I L 0 = ⟨γ 0, V 0⟩)
    (hvb : V b = 0)
    (hperp : ∀ t ∈ S, pseudoInner ℝ (V t) (T t) = 0)
    (hpos : pseudoInner ℝ (cov.accelerationWithin L univ 0) w < cov.indexForm γ 0 b V V) :
    ∃ X : ℝ → ℝ → M,
      (∀ t ∈ S, X 0 t = γ t ∧
        velocity I (fun r ↦ X r t) 0 = ⟨γ t, V t⟩) ∧
      ∀ᶠ r in 𝓝[≠] (0 : ℝ),
        X r 0 = L r ∧ X r b = γ b ∧ (C).IsTimelikeCurveOn (X r) S := by
  obtain ⟨X, hX, he⟩ := exists_longer_variation_of_inner_acceleration_lt_indexForm
    hcov hint hg hL hw h0 V hV hv0 hvb hperp hpos
  exact ⟨X, hX, he.mono fun _ hr ↦ ⟨hr.1, hr.2.1, hr.2.2.1⟩⟩

/-- For a future causal geodesic ending outside the chronological future of a set, a curve
entering the set from its starting point cannot pair negatively with its initial
velocity. Arbitrarily small positive visits suffice. -/
lemma inner_velocity_nonneg_of_notMem_chronoFuture_of_contMDiffAt
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    {P : Set M} (hq : γ b ∉ (C).chronoFuture P)
    {c : ℝ → M} (hc : ContMDiffAt 𝓘(ℝ) I 2 c 0)
    (hP : ∃ᶠ r in 𝓝[>] (0 : ℝ), c r ∈ P)
    {w : TangentSpace I (c 0)} (hw : w ∈ (C).cone (c 0))
    (h0 : velocityWithin I γ S 0 = ⟨c 0, w⟩) :
    0 ≤ pseudoInner ℝ (velocity I c 0).2 w := by
  by_contra! hlt
  have hw' : w ≠ 0 := by
    rintro rfl
    exact (C).blunt _ hw
  have hb := lt_of_velocityWithin_Icc_eq h0 hw'
  obtain ⟨δ, hs, hr, ht, -⟩ := exists_longer_timelikeCurveOn_of_inner_velocity_neg
    hcov hint hg hc hP hw h0 hlt
  exact hq ⟨δ 0, hs, hr ▸ Manifold.ConeStructure.chronoLT_of_isTimelikeCurveOn ht hb⟩

/-- First variation for an arbitrary set. At a future causal geodesic whose endpoint
is outside the chronological future, every right velocity entering the set pairs
nonnegatively with the initial tangent. The curve need only visit the set along
arbitrarily small positive parameters. -/
lemma inner_velocity_nonneg_of_notMem_chronoFuture
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    {P : Set M} (hq : γ b ∉ (C).chronoFuture P)
    {c : ℝ → M} (hc : MDifferentiableWithinAt 𝓘(ℝ) I c (Ici 0) 0)
    (hP : ∃ᶠ r in 𝓝[>] (0 : ℝ), c r ∈ P)
    {w : TangentSpace I (c 0)} (hw : w ∈ (C).cone (c 0))
    (h0 : velocityWithin I γ S 0 = ⟨c 0, w⟩) :
    0 ≤ pseudoInner ℝ (velocityWithin I c (Ici 0) 0).2 w := by
  by_contra! hlt
  let u : TangentSpace I (c 0) := (velocityWithin I c (Ici 0) 0).2
  have hu : pseudoInner ℝ u w < 0 := hlt
  obtain ⟨τ, hτ⟩ := o.nonempty_timecone (c 0)
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      pseudoInner ℝ u w + ε * pseudoInner ℝ τ w < 0 := by
    have hc' : Continuous (fun ε : ℝ ↦ pseudoInner ℝ u w + ε * pseudoInner ℝ τ w) := by
      fun_prop
    exact (hc'.continuousAt.continuousWithinAt).eventually (gt_mem_nhds (by simpa using hu))
  obtain ⟨ε, hε, hε'⟩ := (he.and self_mem_nhdsWithin).exists
  have hp : I.IsInteriorPoint (c 0) := by
    have hw' : w ≠ 0 := by
      rintro rfl
      exact (C).blunt _ hw
    have hzero := left_mem_Icc.mpr (lt_of_velocityWithin_Icc_eq h0 hw').le
    have he0 : γ 0 = c 0 := congrArg TotalSpace.proj h0
    exact he0 ▸ hint 0 hzero
  obtain ⟨d, hd, hdv⟩ := hp.exists_curve_velocity one_le_two (u + ε • τ)
  have he0 : d 0 = c 0 := congrArg TotalSpace.proj hdv
  have hd' := hd.mdifferentiableAt two_ne_zero
  have hsub : ∀ᶠ r in 𝓝[>] (0 : ℝ), (C).ChronoLT (c r) (d r) := by
    have hh := (C).eventually_chronoLT_of_sub_velocityWithin_mem hc
      hd'.mdifferentiableWithinAt he0
    rw [inter_eq_self_of_subset_right Ioi_subset_Ici_self] at hh
    apply hh
    rw [hd'.velocityWithin_eq (uniqueDiffWithinAt_Ici _), hdv]
    have htim := ((C).timelike.cone (c 0)).smul_mem hε' (o.timecone_subset_timelike _ hτ)
    exact (congrArg (fun v ↦ v ∈ (C).timelike.cone (c 0))
      (add_sub_cancel_left u (ε • τ))).mpr htim
  have hP' : ∃ᶠ r in 𝓝[>] (0 : ℝ), d r ∈ (C).chronoFuture P :=
    (hP.and_eventually hsub).mono fun r hr ↦ ⟨c r, hr.1, hr.2⟩
  have hq' : γ b ∉ (C).chronoFuture ((C).chronoFuture P) := by simpa using hq
  obtain ⟨w', he'⟩ : ∃ w' : TangentSpace I (d 0),
      (⟨d 0, w'⟩ : TangentBundle I M) = ⟨c 0, w⟩ :=
    ⟨_, TotalSpace.mk_cast he0.symm _⟩
  have hw' := (congrArg (fun z : TangentBundle I M ↦ z.2 ∈ (C).cone z.proj) he').mpr hw
  have hle := inner_velocity_nonneg_of_notMem_chronoFuture_of_contMDiffAt
    hcov hint hg hq' hd hP' hw' (h0.trans he'.symm)
  have hle' := hle.trans_eq (pseudoInner_eq_of_tangentBundle_eq hdv he')
  rw [pseudoInner_add_left, real_pseudoInner_smul_left] at hle'
  exact hε.not_ge hle'

omit [FiniteDimensional ℝ F] [IsManifold J 2 N] in
/-- A future null geodesic from a parametrized source to a point outside its
chronological future leaves the source normally. Only the germ of the map at an
interior preimage is used. It need not be injective, immersive or spacelike. -/
lemma TimeOrientation.isFutureNullNormal_of_notMem_chronoFuture
    (hcov : cov.IsPseudoLeviCivitaConnection)
    [IsManifold J 1 N] (hi : MDifferentiableAt J I ι p) (hp : J.IsInteriorPoint p)
    {P : Set M} (hP : ∀ᶠ x in 𝓝 p, ι x ∈ P)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    (hk : k ∈ (C).cone (ι p)) (hn : pseudoInner ℝ k k = 0)
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (hq : γ b ∉ (C).chronoFuture P) :
    o.IsFutureNullNormal J ι p k := by
  have hnonneg (u : TangentSpace J p) : 0 ≤ pseudoInner ℝ k (mfderiv J I ι p u) := by
    obtain ⟨c, hc, hv⟩ := hp.exists_curve_velocity le_rfl u
    have hc0 : c 0 = p := congrArg TotalSpace.proj hv
    subst p
    have hu : (velocity J c 0).2 = u := TotalSpace.mk_inj.mp hv
    have hc' := hc.mdifferentiableAt one_ne_zero
    have h := inner_velocity_nonneg_of_notMem_chronoFuture hcov hint hg hq
      (hi.comp 0 hc').mdifferentiableWithinAt
      ((hc.continuousAt.eventually hP).filter_mono nhdsWithin_le_nhds).frequently hk h0
    rw [(hi.comp 0 hc').velocityWithin_eq (uniqueDiffWithinAt_Ici _),
      velocity_comp_left hi hc', hu] at h
    exact h.trans_eq (real_pseudoInner_comm _ _)
  refine TimeOrientation.isFutureNullNormal_iff.mpr ⟨hk, hn, fun u ↦ ?_⟩
  have hneg := hnonneg (-u)
  rw [map_neg, pseudoInner_neg_right, neg_nonneg] at hneg
  exact le_antisymm hneg (hnonneg u)

section
variable [∀ x : N, PseudoInnerProductSpace ℝ (TangentSpace J x)]
  (h : IsIsometricImmersion J I 2 ι) (hcov : cov.IsPseudoLeviCivitaConnection)
include hcov
local notation "θ" => IsIsometricImmersion.nullExpansion h cov p k
local notation "d" => finrank ℝ F
local notation "R" => fun t ↦ CovariantDerivative.ricci cov (γ t) (T t) (T t)

/-- A positive index direction transverse to a null normal geodesic gives a timelike
variation from the immersed source with fixed terminal point. -/
lemma exists_timelike_variation_of_indexForm_pos
    (hp : J.IsInteriorPoint p)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    (hk : o.IsFutureNullNormal J ι p k)
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (V : ∀ t, TangentSpace I (γ t))
    (u : TangentSpace J p)
    (hV : IsPiecewiseContMDiffOn I.tangent 1
      (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) 0 b)
    (hv0 : (⟨γ 0, V 0⟩ : TangentBundle I M) =
      ⟨ι p, mfderiv J I ι p u⟩)
    (hvb : V b = 0)
    (hperp : ∀ t ∈ S, pseudoInner ℝ (V t) (T t) = 0)
    (hpos : 0 < h.submanifoldIndexForm cov p k γ 0 b u u V V) :
    ∃ X : ℝ → ℝ → M,
      (∀ t ∈ S, X 0 t = γ t ∧
        velocity I (fun r ↦ X r t) 0 = ⟨γ t, V t⟩) ∧
      ∀ᶠ r in 𝓝[≠] (0 : ℝ),
        X r 0 ∈ range ι ∧ X r b = γ b ∧
        (C).IsTimelikeCurveOn (X r) S := by
  obtain ⟨c, B, hc, hc0, hvel, hacc, hB⟩ :=
    h.exists_curve_inner_acceleration_eq_secondFundamentalFormAt cov hp u
      (fun v ↦ hk.pseudoInner_mfderiv v)
  have he : c 0 = p := congrArg TotalSpace.proj hc0
  subst p
  have hlt : pseudoInner ℝ (cov.accelerationWithin (ι ∘ c) univ 0) k <
      cov.indexForm γ 0 b V V := by
    rw [TotalSpace.mk_inj.mp hacc, hB]
    exact sub_pos.mp hpos
  obtain ⟨X, hX, he'⟩ := exists_timelike_variation_of_inner_acceleration_lt_indexForm
    hcov hint hg ((h.contMDiff (c 0)).comp 0 hc) hk.mem_cone h0
    V hV (hvel.trans hv0.symm) hvb hperp hlt
  exact ⟨X, hX, he'.mono fun r hr ↦ ⟨⟨c r, hr.1.symm⟩, hr.2⟩⟩

/-- The submanifold index form is nonpositive along a null normal to the horismos. -/
lemma submanifoldIndexForm_nonpos_of_horismos
    (hp : J.IsInteriorPoint p)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    (hk : o.IsFutureNullNormal J ι p k)
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (V : ∀ t, TangentSpace I (γ t))
    (u : TangentSpace J p)
    (hV : IsPiecewiseContMDiffOn I.tangent 1
      (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) 0 b)
    (hv0 : (⟨γ 0, V 0⟩ : TangentBundle I M) =
      ⟨ι p, mfderiv J I ι p u⟩)
    (hvb : V b = 0)
    (hperp : ∀ t ∈ S, pseudoInner ℝ (V t) (T t) = 0)
    (hq : γ b ∈ (C).horismosFuture (range ι)) :
    h.submanifoldIndexForm cov p k γ 0 b u u V V ≤ 0 := by
  have hb := lt_of_velocityWithin_Icc_eq h0 hk.ne_zero
  by_contra! hpos
  obtain ⟨X, -, hX⟩ := exists_timelike_variation_of_indexForm_pos h hcov hp hint hg hk h0 V u
    hV hv0 hvb hperp hpos
  exact hq.2 (Manifold.ConeStructure.mem_chronoFuture_of_timelike_variation hb hX)

/-- A strict violation of the weighted Ricci estimate places the terminal point of the
null normal in the chronological future of the immersed source. -/
lemma mem_chronoFuture_of_integral_ricci_gt
    (hp : J.IsInteriorPoint p)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    (hk : o.IsFutureNullNormal J ι p k)
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (hdim : finrank ℝ E = finrank ℝ F + 2)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f S) (hfb : f b = 0)
    (hlt : (f 0)^2 * θ + (d : ℝ) * (∫ t in (0 : ℝ)..b, (derivWithin f S t)^2) <
      ∫ t in (0 : ℝ)..b, (f t)^2 * R t) :
    γ b ∈ (C).chronoFuture (range ι) := by
  have hm := hcov.isPseudoMetricCompatible
  have hb := lt_of_velocityWithin_Icc_eq h0 hk.ne_zero
  have hneg (u : TangentSpace J p) (hu : u ≠ 0) : pseudoInner ℝ u u < 0 := by
    have hc : IsCausal k := ⟨hk.pseudoInner_self.ge, hk.ne_zero⟩
    exact hc.inner_self_neg_of_orthogonal_image (coindex_eq_one _)
      (f := fun w ↦ mfderiv J I ι p w) (fun w ↦ h.inner_mfderiv p w w)
      (fun w ↦ hk.pseudoInner_mfderiv w) hu
  obtain ⟨V, u, hV, hv0, hvb, hperp, hpos⟩ :=
    h.exists_submanifoldIndexForm_pos_of_integral_ricci_gt hm hb hg h0 hk.pseudoInner_self
      (fun v ↦ hk.pseudoInner_mfderiv v) hdim hneg hf hfb hlt
  obtain ⟨X, -, hX⟩ := exists_timelike_variation_of_indexForm_pos h hcov hp hint hg hk h0 V u
    hV.isPiecewiseContMDiffOn hv0 hvb hperp hpos
  exact Manifold.ConeStructure.mem_chronoFuture_of_timelike_variation hb hX

/-- The weighted Ricci comparison on the horismos for every `C¹` scalar test field
vanishing at the terminal point. -/
lemma integral_ricci_le_of_horismos
    (hp : J.IsInteriorPoint p)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    (hk : o.IsFutureNullNormal J ι p k)
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (hdim : finrank ℝ E = finrank ℝ F + 2)
    (hq : γ b ∈ (C).horismosFuture (range ι))
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f S)
    (hfb : f b = 0) :
    (∫ t in (0 : ℝ)..b, (f t)^2 * R t) ≤
      (f 0)^2 * θ +
      (d : ℝ) * ∫ t in (0 : ℝ)..b,
        (derivWithin f S t)^2 := by
  by_contra! hlt
  exact hq.2 (mem_chronoFuture_of_integral_ricci_gt h hcov hp hint hg hk h0 hdim f hf hfb hlt)

/-- The affine test gives the lower bound on initial expansion, retaining the
weighted curvature integral. -/
lemma nullExpansion_ge_of_horismos
    (hp : J.IsInteriorPoint p)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    (hk : o.IsFutureNullNormal J ι p k)
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (hdim : finrank ℝ E = finrank ℝ F + 2)
    (hq : γ b ∈ (C).horismosFuture (range ι)) :
    -(d : ℝ) / b +
      (∫ t in (0 : ℝ)..b, (1 - t / b)^2 * R t) ≤ θ := by
  have hb := lt_of_velocityWithin_Icc_eq h0 hk.ne_zero
  have hle := integral_ricci_le_of_horismos h hcov hp hint hg hk h0 hdim hq
    (fun t ↦ 1 - t / b) (by fun_prop) (by simp [hb.ne'])
  rw [zero_div, sub_zero, one_pow, one_mul, integral_sq_derivWithin_one_sub_div hb,
    ← mul_div_assoc, mul_one] at hle
  rw [neg_div]
  linarith

/-- Beyond the comparison time, a null normal with negative initial expansion and
nonnegative null Ricci curvature reaches the chronological future. -/
lemma mem_chronoFuture_of_affine_time_gt
    (hp : J.IsInteriorPoint p)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    (hk : o.IsFutureNullNormal J ι p k)
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (hdim : finrank ℝ E = finrank ℝ F + 2)
    (hθ : θ < 0)
    (hRic : ∀ t ∈ Ioo 0 b, 0 ≤ R t)
    (ht : -(d : ℝ) / θ < b) :
    γ b ∈ (C).chronoFuture (range ι) := by
  have hb := lt_of_velocityWithin_Icc_eq h0 hk.ne_zero
  exact mem_chronoFuture_of_integral_ricci_gt h hcov hp hint hg hk h0 hdim
    (fun t ↦ 1 - t / b) (by fun_prop) (by simp [hb.ne'])
    (linear_test_lt_of_affine_time_gt hb hθ hRic ht)

/-- The linear test field bounds the affine time even when Ricci curvature changes
sign. The weighted deficit must be smaller than the initial convergence. No
normalization of the null normal or sign assumption on the deficit is needed. -/
lemma affine_time_le_of_integral_ricci_ge
    (hp : J.IsInteriorPoint p)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    (hk : o.IsFutureNullNormal J ι p k)
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (hdim : finrank ℝ E = finrank ℝ F + 2)
    (hq : γ b ∈ (C).horismosFuture (range ι))
    {ε : ℝ} (hε : ε < -θ)
    (hRic : -ε ≤ ∫ t in (0 : ℝ)..b, (1 - t / b)^2 * R t) :
    b ≤ (d : ℝ) / (-θ - ε) := by
  have hb := lt_of_velocityWithin_Icc_eq h0 hk.ne_zero
  have hle := nullExpansion_ge_of_horismos h hcov hp hint hg hk h0 hdim hq
  have hr : -θ - ε ≤ (d : ℝ) / b := by
    rw [neg_div] at hle
    linarith
  rw [le_div_iff₀ (sub_pos.mpr hε), mul_comm]
  exact (le_div_iff₀ hb).mp hr

/-- A null normal on the horismos cannot run beyond the comparison time. -/
lemma affine_time_le_of_horismos
    (hp : J.IsInteriorPoint p)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    (hk : o.IsFutureNullNormal J ι p k)
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (hdim : finrank ℝ E = finrank ℝ F + 2)
    (hq : γ b ∈ (C).horismosFuture (range ι))
    (hθ : θ < 0)
    (hRic : ∀ t ∈ Ioo 0 b, 0 ≤ R t) :
    b ≤ -(d : ℝ) / θ := by
  by_contra! ht
  exact hq.2 (mem_chronoFuture_of_affine_time_gt h hcov hp hint hg hk h0 hdim hθ hRic ht)

end

end PseudoRiemannian

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  {ι : N → M} {o : TimeOrientation I M} {b : ℝ}

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "C" => TimeOrientation.coneStructure o

namespace TimeOrientation

variable [BoundarylessManifold I M]

/-- For an expansion-normalized generator, null convergence is needed only at
interior points of the segment that ends on the horismos. -/
lemma affine_time_le_one_of_nonnegOnNullCone
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    {z : TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _))}
    (hz : letI := (hi.metric one_le_two).toPseudoInnerProductSpace
          z ∈ o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg)
    (hdom : b ∈ (Dg).geodesicDomain ⟨ι z.proj, z.2⟩)
    (hq : (Dg).maximalGeodesic ⟨ι z.proj, z.2⟩ b ∈ (C).horismosFuture (range ι))
    (hRic : ∀ t ∈ Ioo 0 b,
      NonnegOnNullCone ((Dg).ricci ((Dg).maximalGeodesic ⟨ι z.proj, z.2⟩ t))) :
    b ≤ 1 := by
  by_cases hb : 0 < b
  · let _ := hP.boundarylessManifold
    let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
    obtain ⟨hk, hθ⟩ := (mem_normalizedFutureNullNormals _ _).mp hz
    obtain ⟨hg, h0⟩ := (Dg).isGeodesicOn_maximalGeodesic_Icc hb hdom
    have hneg := hP.nullExpansion_neg hi hk
    have hle := affine_time_le_of_horismos (hi.isIsometricImmersion one_le_two)
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I)
      BoundarylessManifold.isInteriorPoint (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
      hg hk h0 hP.finrank_eq hq hneg (fun t ht ↦ hRic t ht _ (by
        have hT := hg.isParallelOn_velocityWithin
        exact ((isPseudoMetricCompatible_pseudoLeviCivitaConnection I).inner_eq_of_isParallelOn
          ordConnected_Icc hT hT (left_mem_Icc.mpr hb.le) (Ioo_subset_Icc_self ht)).trans
            ((pseudoInner_eq_of_tangentBundle_eq h0 h0).trans hk.pseudoInner_self)))
    rwa [← hθ, div_self hneg.ne] at hle
  exact (not_lt.mp hb).trans zero_le_one

end TimeOrientation

end PseudoRiemannian
