/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Exponential
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.MDifferentiable
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.InverseFunctionTheorem
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.FiberDerivative
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The exponential map near the diagonal

The map `E = (π, exp) : TM → M × M` of a connection on the tangent bundle has differential
`(a, b) ↦ (a, d exp (a, b))` at `⟨p, w⟩`, whose vertical part `b ↦ d exp (0, b)` is `d exp_p` at
`w` (`CovariantDerivative.mfderiv_exp_inr`).

## i. Overview

Hence `d E` is invertible exactly when `d exp_p` is
(`CovariantDerivative.isInvertible_mfderiv_proj_exp_iff`, a block-triangular operator,
`ContinuousLinearMap.isInvertible_iff_of_fst_eq_fst`), and `E` is a local diffeomorphism
wherever `exp_p` is nonsingular, the foot point is interior and `exp` is `C^n` nearby (O'Neill,
Lemma 5.6, `CovariantDerivative.isLocalDiffeomorphAt_proj_exp_of_eventually_contMDiffAt`); `exp` is
`C^n` nearby when the radial geodesic is interior on `[0, 1)`
(`CovariantDerivative.isLocalDiffeomorphAt_proj_exp`), nonsingularity giving the end point. At the
zero vector over an interior point the differential of `exp` is `(u, v) ↦ u + v` in the chart of
`TM`, and a single partial diffeomorphism inverts `E` on `U × U` for a neighbourhood `U` of `p`,
sending the diagonal to the zero section. Only a `C^n` connection on the tangent bundle (`1 ≤ n`)
of a `C^{n+2}` Hausdorff manifold with corners is used, with no metric, torsion or completeness
condition.

## ii. Key results

* `TangentBundle.hasMFDerivAt_mk`: the fibre inclusion `T_pM → TM` has derivative the vertical
  injection.
* `CovariantDerivative.mfderiv_proj_exp`, `CovariantDerivative.mfderiv_exp_inr`,
  `CovariantDerivative.isInvertible_mfderiv_proj_exp_iff`: the differential of `E`.
* `CovariantDerivative.isLocalDiffeomorphAt_proj_exp_of_eventually_contMDiffAt`,
  `CovariantDerivative.isLocalDiffeomorphAt_proj_exp`,
  `CovariantDerivative.isLocalDiffeomorphAt_proj_exp_zero`: `E` is a local diffeomorphism where
  `exp_p` is nonsingular (O'Neill, Lemma 5.6).
* `CovariantDerivative.mfderiv_exp_zeroSection`: the differential of `exp` at the zero section.
* `CovariantDerivative.exists_partialDiffeomorph_proj_exp`: the local inverse of `E` on `U × U`.

## iii. Table of contents

- A. The exponential map near the diagonal

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 5 (Lemma 5.6).
-/

/-!
## A. The exponential map near the diagonal
-/

open Bundle Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The fibre inclusion `w ↦ ⟨p, w⟩` of `T_pM` into `TM` has derivative the vertical injection
`b ↦ (0, b)`, read in the charts. -/
lemma TangentBundle.hasMFDerivAt_mk (p : M) (u : E) :
    HasMFDerivAt 𝓘(ℝ, E) I.tangent (fun w : E ↦ (⟨p, w⟩ : TangentBundle I M)) u
      (ContinuousLinearMap.inr ℝ E E) := by
  have hb := mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) p
  have h := Bundle.hasMFDerivAt_fiberInclusion (IB := I) (E := TangentSpace I) p u
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  have h1 := (trivializationAt E (TangentSpace I : M → Type _) p).symm_apply_apply_mk hb w
  rw [TangentBundle.trivializationAt_mk_self_snd (I := I) p w] at h1
  dsimp only
  rw [h1]

namespace CovariantDerivative

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

section Differential

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The differential of `E = (π, exp)` is `(a, b) ↦ (a, d exp (a, b))`. -/
lemma mfderiv_proj_exp {v : TangentBundle I M}
    (hd : MDifferentiableAt I.tangent I cov.exp v) (z : E × E) :
    mfderiv I.tangent (I.prod I) (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) v z =
      (z.1, mfderiv I.tangent I cov.exp v z) := by
  have hp := Bundle.mdifferentiableAt_proj (IB := I) (TangentSpace I : M → Type _) (p := v)
  rw [mfderiv_prodMk hp hd, Bundle.mfderiv_proj]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The vertical part of the differential of `exp` at `⟨p, w⟩` is the differential of `exp_p` at
`w`. -/
lemma mfderiv_exp_inr {p : M} {w : E}
    (hd : MDifferentiableAt I.tangent I cov.exp ⟨p, w⟩) (b : E) :
    mfderiv I.tangent I cov.exp ⟨p, w⟩ (0, b) =
      mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) w b := by
  have h : HasMFDerivAt 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) w
      ((mfderiv I.tangent I cov.exp ⟨p, w⟩).comp (ContinuousLinearMap.inr ℝ E E)) :=
    hd.hasMFDerivAt.comp w (TangentBundle.hasMFDerivAt_mk p w)
  rw [h.mfderiv]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **The linear part of O'Neill, Lemma 5.6**: the differential of `E = (π, exp)` at `⟨p, w⟩` is
invertible exactly when the differential of `exp_p` at `w` is: in the charts it is the
block-triangular operator `(a, b) ↦ (a, d exp (a, 0) + d exp_p (w) b)`. No finite dimension. -/
lemma isInvertible_mfderiv_proj_exp_iff {p : M} {w : E}
    (hd : MDifferentiableAt I.tangent I cov.exp ⟨p, w⟩) :
    (mfderiv I.tangent (I.prod I) (fun v : TangentBundle I M ↦ (v.proj, cov.exp v))
        ⟨p, w⟩).IsInvertible ↔
      (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) w).IsInvertible := by
  let D : E × E →L[ℝ] E × E :=
    mfderiv I.tangent (I.prod I) (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) ⟨p, w⟩
  let L : E × E →L[ℝ] E := mfderiv I.tangent I cov.exp ⟨p, w⟩
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) w
  have hD (z : E × E) : D z = (z.1, L z) := cov.mfderiv_proj_exp hd z
  have hA (b : E) : A b = L (0, b) := (cov.mfderiv_exp_inr hd b).symm
  have hA' : (ContinuousLinearMap.snd ℝ E E).comp (D.comp (ContinuousLinearMap.inr ℝ E E)) = A :=
    ContinuousLinearMap.ext fun b ↦ (congrArg Prod.snd (hD (0, b))).trans (hA b).symm
  have h1 (z : E × E) : (D z).1 = z.1 := (Prod.ext_iff.mp (hD z)).1
  exact (ContinuousLinearMap.isInvertible_iff_of_fst_eq_fst h1).trans
    (congrArg ContinuousLinearMap.IsInvertible hA').to_iff

end Differential

section Diffeomorph

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **O'Neill, Lemma 5.6**: `E = (π, exp)` is a `C^n` local diffeomorphism at `⟨p, w⟩` when the
foot point `p` is interior, `exp` is `C^n` on a neighbourhood of `⟨p, w⟩` and `d exp_p` is
invertible at `w`, on a `C^{n+1}` Banach manifold with corners, `n ≠ 0`, analytic included. No
regularity of the connection enters beyond that of `exp`. -/
lemma isLocalDiffeomorphAt_proj_exp_of_eventually_contMDiffAt [CompleteSpace E] {n : ℕ∞ω}
    [IsManifold I (n + 1) M] (hn : n ≠ 0) {p : M} {w : E} (hp : I.IsInteriorPoint p)
    (hreg : ∀ᶠ v in 𝓝 (⟨p, w⟩ : TangentBundle I M), ContMDiffAt I.tangent I n cov.exp v)
    (hsing : (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) w).IsInvertible) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) n
      (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) ⟨p, w⟩ := by
  have : IsManifold I n M := IsManifold.of_le (n := n + 1) le_self_add
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨W, hWsub, hWo, hwW⟩ := mem_nhds_iff.mp hreg
  have hF : ContMDiffOn I.tangent (I.prod I) n
      (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) W := fun v hv ↦
    ((Bundle.contMDiff_proj (TangentSpace I : M → Type _)).contMDiffAt.prodMk
      (hWsub hv)).contMDiffWithinAt
  have hd : MDifferentiableAt I.tangent I cov.exp ⟨p, w⟩ := (hWsub hwW).mdifferentiableAt hn
  exact isLocalDiffeomorphAt_of_isInvertible_mfderiv'
    ((Bundle.isInteriorPoint_totalSpace_iff _).mpr hp) hWo hwW hF
    ((cov.isInvertible_mfderiv_proj_exp_iff hd).mpr hsing) hn

/-- **O'Neill, Lemma 5.6**: `E = (π, exp)` is a `C^n` local diffeomorphism at `⟨p, w⟩` wherever
`exp_p` is nonsingular at `w` and the radial geodesic `t ↦ exp_p (t w)`, `t ∈ [0, 1)`, stays in
the interior of `M` (as it always does without boundary), for a `C^n` connection on a `C^{n+2}`
manifold with corners, `1 ≤ n`. Nonsingularity puts `w` in the domain of `exp_p`
(`CovariantDerivative.mem_expDomainAt_of_isInvertible_mfderiv`) and `exp_p w` in the interior;
the interior geodesic makes `exp` `C^n` near `⟨p, w⟩`. Beats O'Neill (smooth metrics, no boundary)
by its connection, its regularity and the boundary. -/
lemma isLocalDiffeomorphAt_proj_exp {n : ℕ∞} [IsManifold I (n + 2) M]
    [cov.ContMDiffCovariantDerivative n] (hn : 1 ≤ n) {p : M} {w : E}
    (hint : ∀ t ∈ Ico (0 : ℝ) 1, I.IsInteriorPoint (cov.expAt p (t • w)))
    (hsing : (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) w).IsInvertible) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) n
      (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) ⟨p, w⟩ := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have : IsManifold I 3 M := IsManifold.of_le (n := n + 2)
    (calc
      (3 : ℕ∞ω) = 1 + 2 := by norm_num
      _ ≤ n + 2 := by simpa [add_comm] using add_le_add_right hn1 2)
  have : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := n + 2) (add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) _)
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivative cov 1 :=
    ContMDiffCovariantDerivative.of_le cov hn1 (by exact_mod_cast le_top)
  have hv : (⟨p, w⟩ : TangentBundle I M) ∈ cov.expDomain :=
    cov.mem_expDomainAt_of_isInvertible_mfderiv hsing
  have h1 : I.IsInteriorPoint (cov.expAt p ((1 : ℝ) • w)) := by
    rw [one_smul]
    exact (mdifferentiableAt_of_isInvertible_mfderiv hsing).isInteriorPoint_of_surjective_mfderiv
      hsing.surjective BoundarylessManifold.isInteriorPoint
  have hint' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      I.IsInteriorPoint (cov.maximalGeodesic ⟨p, w⟩ t) := by
    rw [(cov.maximalGeodesic_eq_expAt (cov.Icc_subset_geodesicDomain hv ht)).2]
    rcases ht.2.lt_or_eq with ht1 | rfl
    · exact hint t ⟨ht.1, ht1⟩
    · exact h1
  have h0 : cov.expAt p ((0 : ℝ) • w) = p :=
    ((cov.maximalGeodesic_eq_expAt (cov.zero_mem_geodesicDomain ⟨p, w⟩)).2).symm.trans
      (cov.maximalGeodesic_zero _)
  have hp : I.IsInteriorPoint p := by
    have h := hint 0 ⟨le_rfl, zero_lt_one⟩
    rwa [h0] at h
  exact cov.isLocalDiffeomorphAt_proj_exp_of_eventually_contMDiffAt (n := n)
    (by exact_mod_cast (zero_lt_one.trans_le hn).ne') hp
    ((cov.eventually_contMDiffAt_exp hn hv hint').mono fun _ h ↦ h.2) hsing

/-- `E = (π, exp)` is a `C^n` local diffeomorphism at the zero vector over every interior point,
for a `C^n` connection on a `C^{n+2}` manifold with corners, `1 ≤ n`. -/
lemma isLocalDiffeomorphAt_proj_exp_zero {n : ℕ∞} [IsManifold I (n + 2) M]
    [cov.ContMDiffCovariantDerivative n] (hn : 1 ≤ n) {p : M} (hp : I.IsInteriorPoint p) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) n
      (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) ⟨p, 0⟩ := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have : IsManifold I 3 M := IsManifold.of_le (n := n + 2)
    (calc
      (3 : ℕ∞ω) = 1 + 2 := by norm_num
      _ ≤ n + 2 := by simpa [add_comm] using add_le_add_right hn1 2)
  have : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := n + 2) (add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) _)
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivative cov 1 :=
    ContMDiffCovariantDerivative.of_le cov hn1 (by exact_mod_cast le_top)
  have hinv : (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.exp ⟨p, u⟩) 0).IsInvertible := by
    rw [(cov.hasMFDerivAt_exp_zero hp).mfderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  have h0 (t : ℝ) : cov.expAt p (t • (0 : E)) = p :=
    (congrArg (cov.expAt p) (smul_zero t)).trans (cov.exp_zero p)
  exact cov.isLocalDiffeomorphAt_proj_exp hn (w := 0) (fun t _ ↦ by rw [h0]; exact hp) hinv

section One

variable [IsManifold I 3 M] [cov.ContMDiffCovariantDerivative 1]

/-- At the zero vector over an interior point `p`, the differential of the exponential map is
`(u, v) ↦ u + v`: moving the foot point and moving the initial velocity both contribute the
identity. -/
lemma mfderiv_exp_zeroSection {p : M} (hp : I.IsInteriorPoint p) (u v : E) :
    mfderiv I.tangent I cov.exp ⟨p, 0⟩ (u, v) = u + v := by
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := by norm_num; infer_instance
  obtain ⟨W, hW, hpW, -, hexp⟩ := cov.exists_contMDiffOn_exp (n := 1) le_rfl hp
  have hd : MDifferentiableAt I.tangent I cov.exp ⟨p, 0⟩ :=
    (hexp.contMDiffAt (hW.mem_nhds hpW)).mdifferentiableAt one_ne_zero
  let L : (E × E) →L[ℝ] E := mfderiv I.tangent I cov.exp ⟨p, 0⟩
  change L (u, v) = u + v
  have hz := Bundle.mdifferentiableAt_zeroSection (IB := I) (F := E) ℝ (TangentSpace I : M → Type _)
    (x := p)
  have hzm (w : E) : mfderiv I I.tangent (zeroSection E (TangentSpace I)) p w = (w, 0) := by
    refine (Bundle.mfderiv_totalSpace hz (show TangentSpace I p from w)).trans ?_
    have he : (fun q ↦ (trivializationAt E (TangentSpace I) p ⟨q, 0⟩).2) =ᶠ[𝓝 p]
        (fun _ : M ↦ (0 : E)) := by
      filter_upwards [(trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) p)] with q hq
      exact congrArg Prod.snd ((trivializationAt E (TangentSpace I) p).zeroSection ℝ hq)
    change (mfderiv I I id p w, mfderiv I 𝓘(ℝ, E)
      (fun q ↦ (trivializationAt E (TangentSpace I) p ⟨q, 0⟩).2) p w) = (w, 0)
    have hread : mfderiv I 𝓘(ℝ, E)
        (fun q ↦ (trivializationAt E (TangentSpace I) p ⟨q, 0⟩).2) p = 0 :=
      he.mfderiv_eq.trans (mfderiv_const (c := (0 : E)))
    exact Prod.ext (congrArg (fun K ↦ K (show TangentSpace I p from w))
      (mfderiv_id (I := I) (x := p)))
      (congrArg (fun K ↦ K (show TangentSpace I p from w)) hread)
  have hbase (w : E) : L (w, 0) = w := by
    have h := mfderiv_comp p hd hz
    have he : cov.exp ∘ zeroSection E (TangentSpace I) = id := funext cov.exp_zero
    rw [he, mfderiv_id] at h
    have hh := congrArg (fun L ↦ L w) h
    change w = L (mfderiv I I.tangent (zeroSection E (TangentSpace I)) p w) at hh
    exact (hh.trans (congrArg L (hzm w))).symm
  have hm : MDifferentiableAt 𝓘(ℝ, E) I.tangent
      (fun w : E ↦ (⟨p, w⟩ : TangentBundle I M)) 0 := by
    rw [mdifferentiableAt_totalSpace]
    refine ⟨mdifferentiableAt_const, ?_⟩
    have he : (fun w : E ↦ (trivializationAt E (TangentSpace I) p ⟨p, w⟩).2) = id :=
      funext (TangentBundle.trivializationAt_mk_self_snd (I := I) p)
    exact he ▸ mdifferentiableAt_id
  have hmm (w : E) : mfderiv 𝓘(ℝ, E) I.tangent
      (fun v : E ↦ (⟨p, v⟩ : TangentBundle I M)) 0 w = (0, w) := by
    refine (Bundle.mfderiv_totalSpace hm w).trans ?_
    have he : (fun w : E ↦ (trivializationAt E (TangentSpace I) p ⟨p, w⟩).2) = id :=
      funext (TangentBundle.trivializationAt_mk_self_snd (I := I) p)
    change (mfderiv 𝓘(ℝ, E) I (fun _ : E ↦ p) 0 w,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
        (fun v : E ↦ (trivializationAt E (TangentSpace I) p ⟨p, v⟩).2) 0 w) = (0, w)
    rw [he, mfderiv_const, mfderiv_id]
    rfl
  have hvert (w : E) : L (0, w) = w := by
    have h := mfderiv_comp (0 : E) hd hm
    have hh := congrArg (fun L ↦ L w) h
    have he := (cov.hasMFDerivAt_exp_zero hp).mfderiv
    change (mfderiv 𝓘(ℝ, E) I (fun v : E ↦ cov.exp ⟨p, v⟩) 0) w = _ at hh
    rw [he] at hh
    change w = L (mfderiv 𝓘(ℝ, E) I.tangent
      (fun v : E ↦ (⟨p, v⟩ : TangentBundle I M)) 0 w) at hh
    exact (hh.trans (congrArg L (hmm w))).symm
  have hsum : (u, v) = (u, 0) + (0, v) := by simp
  rw [hsum, map_add, hbase, hvert]

end One

/-- A partial diffeomorphism `Φ` agreeing with `v ↦ (π v, exp v)` on its source, whose target
contains `U × U` for a neighbourhood `U` of an interior point `p`, and whose inverse sends the
diagonal to the zero section. Its source lies in `expDomain`, so the junk value of `exp` does not
occur. -/
lemma exists_partialDiffeomorph_proj_exp {n : ℕ∞} [IsManifold I (n + 2) M]
    [cov.ContMDiffCovariantDerivative n] (hn : 1 ≤ n) {p : M} (hp : I.IsInteriorPoint p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) n,
        (⟨p, 0⟩ : TangentBundle I M) ∈ Φ.source ∧ Φ.source ⊆ cov.expDomain ∧
        U ×ˢ U ⊆ Φ.target ∧
        EqOn (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) Φ Φ.source ∧
        ∀ q ∈ U, Φ.symm (q, q) = (⟨q, 0⟩ : TangentBundle I M) := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have : IsManifold I 3 M := IsManifold.of_le (n := n + 2)
    (calc
      (3 : ℕ∞ω) = 1 + 2 := by norm_num
      _ ≤ n + 2 := by simpa [add_comm] using add_le_add_right hn1 2)
  have : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := n + 2) (add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) _)
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivative cov 1 :=
    ContMDiffCovariantDerivative.of_le cov hn1 (by exact_mod_cast le_top)
  obtain ⟨W, hW, hpW, hWD, -⟩ := cov.exists_contMDiffOn_exp hn hp
  have h := cov.isLocalDiffeomorphAt_proj_exp_zero hn hp
  let L := h.localInverse
  let Φ := L.symm.restrOpen W hW
  have hpΦ : (⟨p, 0⟩ : TangentBundle I M) ∈ Φ.source := ⟨h.localInverse_mem_target, hpW⟩
  have heq : EqOn (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) Φ Φ.source := by
    intro v hv
    have hi := h.localInverse_right_inv (L.symm.map_source hv.1)
    exact (congrArg (fun v : TangentBundle I M ↦ (v.proj, cov.exp v))
      (L.right_inv hv.1)).symm.trans hi
  have hdiag (q : M) : (q, cov.exp ⟨q, 0⟩) = (q, q) :=
    congrArg (Prod.mk q) (cov.exp_zero q)
  have hpT : (p, p) ∈ Φ.target := by
    exact ((heq hpΦ).symm.trans (hdiag p)) ▸ Φ.map_source hpΦ
  obtain ⟨U₁, U₂, hU₁, hp₁, hU₂, hp₂, hUT⟩ :=
    mem_nhds_prod_iff'.mp (Φ.open_target.mem_nhds hpT)
  let Z := zeroSection E (TangentSpace I) ⁻¹' Φ.source
  have hZ : IsOpen Z := Φ.open_source.preimage (Bundle.Trivialization.continuous_zeroSection ℝ)
  refine ⟨U₁ ∩ U₂ ∩ Z, (hU₁.inter hU₂).inter hZ, ⟨⟨hp₁, hp₂⟩, hpΦ⟩,
    Φ, hpΦ, fun v hv ↦ hWD hv.2, fun z hz ↦ hUT ⟨hz.1.1.1, hz.2.1.2⟩, heq, ?_⟩
  intro q hq
  have hqΦ : (⟨q, 0⟩ : TangentBundle I M) ∈ Φ.source := hq.2
  have he : Φ ⟨q, 0⟩ = (q, q) := (heq hqΦ).symm.trans (hdiag q)
  exact (congrArg Φ.symm he).symm.trans (Φ.left_inv hqΦ)

end Diffeomorph

end CovariantDerivative
