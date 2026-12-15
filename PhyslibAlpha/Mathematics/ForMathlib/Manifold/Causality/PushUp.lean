/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Openness

/-!
# Push-up

A causally plain cone structure has no causal bubbles: the end of every causal curve is a limit of
the chronological future of its start, and its start a limit of the chronological past of its end.

## i. Overview

This controls the endpoints only, not the curves. Together with the openness of `≪`, which holds
for every cone structure, this is push-up, `p ≪ q ≤ r → p ≪ r` and `p ≤ q ≪ r → p ≪ r` (O'Neill,
Corollary
14.1), and conversely push-up gives plainness wherever every point is a limit of its chronological
future and past (Minguzzi, Theorem 2.8). From push-up follow O'Neill's Lemma 14.6,
`int J⁺(A) = I⁺(A)` and `J⁺(A) ⊆ cl I⁺(A)`, and the horismos `E⁺(A) = J⁺(A) \ I⁺(A)`: it is
achronal, it is `∂J⁺(A) ∩ J⁺(A)`, and it is `∂J⁺(A)` when `J⁺(A)` is closed.

Plainness can be tested on short curves: it suffices that near every point the causal curves from
the point end, and those to the point start, in the closure of its chronological future, resp.
past, in the manifold (`isCausallyPlain_iff_forall_nhds`). The closures are those of the manifold,
so this is endpoint approximation, not locality. The restriction-local statement is that
plainness of the restrictions to the sets of an open cover gives plainness
(`isCausallyPlain_of_forall_restrict`, Minguzzi, Theorem 2.8). That small open sets inherit
plainness is not claimed here (Minguzzi proves it for strongly causal cone structures). Lipschitz
metrics are causally plain
(`PseudoRiemannian.TimeOrientation.isCausallyPlain_coneStructure_of_locallyLipschitz`). Every
constant cone structure with open cones of nonempty interior is causally plain
(`const_isCausallyPlain`), so push-up holds in Minkowski space.

The hypotheses are forced. Without plainness push-up fails for a cone structure whose open cones
form an open set: Minkowski's cone off the line `t = 0` and the empty cone on it
(`Counterexample.CausalBubble`). On a manifold with boundary, Lemma 14.6 fails without the
accumulation hypotheses, which hold at the interior points of a continuous cone structure
(`mem_closure_chronoPast_self`).

## ii. Key results

* `ConeStructure.ChronoLT.trans_causalLE`, `ConeStructure.CausalLE.trans_chronoLT`: push-up,
  O'Neill's Corollary 14.1. More general than O'Neill (smooth metrics), PaperLib (smooth metrics,
  Lipschitz curves) and Chruściel–Grant's Lemma 1.22 (continuous causally plain metrics): every
  causally plain cone structure, with no regularity, on a manifold with corners, and without
  Minguzzi's closedness and accumulation hypotheses (Theorem 2.8, (b) ⇒ (a)).
* `ConeStructure.chronoFuture_causalFuture`, `ConeStructure.causalFuture_chronoFuture`: O'Neill's
  display `I⁺(J⁺(A)) = J⁺(I⁺(A)) = I⁺(A)`.
* `ConeStructure.isCausallyPlain_iff_trans`: causal plainness is push-up (Minguzzi, Theorem 2.8),
  without Minguzzi's closedness of the cones; `ConeStructure.isCausallyPlain_iff_causalLE` is
  Minguzzi's form of the condition, with the reflexive `J`.
* `ConeStructure.isCausallyPlain_iff_forall_nhds`: plainness from short curves, with the closures
  taken in the manifold.
* `ConeStructure.isCausallyPlain_of_forall_restrict`: plainness of the restrictions to an open
  cover gives plainness (Minguzzi, Theorem 2.8, local to global).
* `ConeStructure.const_isCausallyPlain`: constant cone structures are causally plain.
* `ConeStructure.interior_causalFuture`,
  `ConeStructure.causalFuture_subset_closure_chronoFuture_iff`: O'Neill's Lemma 14.6, with the
  exact hypotheses at the boundary of a manifold; `ConeStructure.IsContinuous.interior_causalFuture`
  is O'Neill's form.
* `ConeStructure.frontier_causalFuture`: `∂J⁺(A) = ∂I⁺(A)`, Chruściel–Grant's form of plainness.
* `ConeStructure.isAchronal_horismosFuture`, `ConeStructure.horismosFuture_eq_frontier_inter`,
  `ConeStructure.horismosFuture_eq_frontier`: the horismos (O'Neill, text before Definition 14.59,
  Exercise 14.13 (c), proof of Theorem 14.61).

## iii. Table of contents

- A. Push-up
- B. Causal plainness
- C. Closures
- D. Push-up
- E. The interior of the causal future
- F. The horismos
- G. Interior points
- H. Locality
- I. Constant cone structures

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Corollary 14.1, Lemma 14.6, p. 435, Exercise 14.13.
* E. Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019) 1930001, arXiv:1709.06494, Theorem 2.6 (p. 23), Theorem 2.7 and Theorem 2.8
  (pp. 24–25).
* P. T. Chruściel, J. D. E. Grant, *On Lorentzian causality with continuous metrics*, Classical
  Quantum Gravity 29 (2012), arXiv:1111.0400, Definition 1.16 (p. 15), Theorem 1.20 and
  Lemma 1.22 (p. 17).
-/

/-!
## A. Push-up
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology Manifold

/-- In a convex cone, a point of the closure plus a point of the interior is in the interior. -/
lemma ConvexCone.add_mem_interior_of_mem_closure {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F] (K : ConvexCone ℝ F)
    {x y : F} (hx : x ∈ closure (K : Set F)) (hy : y ∈ interior (K : Set F)) :
    x + y ∈ interior (K : Set F) := by
  convert K.smul_mem_interior two_pos (K.convex.combo_closure_interior_mem_interior hx hy
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)) using 1
  rw [smul_add, smul_smul, smul_smul]
  norm_num

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (C : ConeStructure I M)
  {p q r : M} {A : Set M}

/-!
## B. Causal plainness
-/

lemma isCausallyPlain_iff : C.IsCausallyPlain ↔
    (∀ ⦃p q⦄, C.CausalPrec p q → q ∈ closure (C.chronoFuture {p})) ∧
      ∀ ⦃p q⦄, C.CausalPrec p q → p ∈ closure (C.chronoPast {q}) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Time reversal keeps a cone structure causally plain. -/
lemma IsCausallyPlain.reverse {C : ConeStructure I M} (h : C.IsCausallyPlain) :
    C.reverse.IsCausallyPlain where
  mem_closure_chronoFuture _ _ hpq := by
    rw [reverse_chronoFuture]
    exact h.mem_closure_chronoPast (C.reverse_causalPrec_iff.1 hpq)
  mem_closure_chronoPast _ _ hpq := by
    rw [reverse_chronoPast]
    exact h.mem_closure_chronoFuture (C.reverse_causalPrec_iff.1 hpq)

@[simp]
lemma isCausallyPlain_reverse_iff : C.reverse.IsCausallyPlain ↔ C.IsCausallyPlain :=
  ⟨fun h ↦ by simpa using h.reverse, IsCausallyPlain.reverse⟩

/-- The empty cone structure is causally plain: it has no causal curve. -/
lemma isCausallyPlain_bot : (⊥ : ConeStructure I M).IsCausallyPlain where
  mem_closure_chronoFuture _ _ h := (not_causalPrec_bot h).elim
  mem_closure_chronoPast _ _ h := (not_causalPrec_bot h).elim

/-- Push-up gives causal plainness when every point is a limit of its chronological future and past
(Minguzzi, Theorem 2.8, (a) ⇒ (b)). -/
lemma isCausallyPlain_of_trans (hfut : ∀ x, x ∈ closure (C.chronoFuture {x}))
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x}))
    (h₁ : ∀ ⦃p q r⦄, C.ChronoLT p q → C.CausalLE q r → C.ChronoLT p r)
    (h₂ : ∀ ⦃p q r⦄, C.CausalLE p q → C.ChronoLT q r → C.ChronoLT p r) : C.IsCausallyPlain where
  mem_closure_chronoFuture _ q hpq := closure_mono (fun _ hw ↦
    C.mem_chronoFuture_singleton.2 (h₂ hpq.causalLE (C.mem_chronoFuture_singleton.1 hw)))
    (hfut q)
  mem_closure_chronoPast p _ hpq := closure_mono (fun _ hz ↦
    C.mem_chronoPast_singleton.2 (h₁ (C.mem_chronoPast_singleton.1 hz) hpq.causalLE))
    (hpast p)

/-- **Minguzzi's form of causal plainness** (Theorem 2.8): when every point is a limit of its
chronological future and past, causal plainness is the condition with the reflexive `J`: `p ≤ q`
puts `q` in `cl I⁺(p)` and `p` in `cl I⁻(q)`. -/
lemma isCausallyPlain_iff_causalLE (hfut : ∀ x, x ∈ closure (C.chronoFuture {x}))
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) :
    C.IsCausallyPlain ↔ (∀ ⦃p q⦄, C.CausalLE p q → q ∈ closure (C.chronoFuture {p})) ∧
      ∀ ⦃p q⦄, C.CausalLE p q → p ∈ closure (C.chronoPast {q}) := by
  refine ⟨fun hP ↦ ⟨fun p q h ↦ ?_, fun p q h ↦ ?_⟩,
    fun h ↦ ⟨fun _ _ h' ↦ h.1 h'.causalLE, fun _ _ h' ↦ h.2 h'.causalLE⟩⟩
  · rcases C.causalLE_iff.1 h with rfl | h
    · exact hfut p
    · exact hP.mem_closure_chronoFuture h
  · rcases C.causalLE_iff.1 h with rfl | h
    · exact hpast p
    · exact hP.mem_closure_chronoPast h

/-!
## C. Closures
-/

/-- O'Neill, Lemma 14.6 (2), exactly: for a causally plain cone structure, `J⁺(A) ⊆ cl I⁺(A)` iff
`A ⊆ cl I⁺(A)`. -/
lemma causalFuture_subset_closure_chronoFuture_iff (hP : C.IsCausallyPlain) :
    C.causalFuture A ⊆ closure (C.chronoFuture A) ↔ A ⊆ closure (C.chronoFuture A) := by
  refine ⟨(C.subset_causalFuture A).trans, fun hA q ⟨p, hp, hpq⟩ ↦ ?_⟩
  rcases C.causalLE_iff.1 hpq with rfl | hpq
  · exact hA hp
  · exact closure_mono (C.chronoFuture_mono (singleton_subset_iff.2 hp))
      (hP.mem_closure_chronoFuture hpq)

/-- O'Neill, Lemma 14.6 (2): `J⁺(A) ⊆ cl I⁺(A)` when every point of `A` is a limit of its
chronological future. -/
lemma causalFuture_subset_closure_chronoFuture (hP : C.IsCausallyPlain)
    (hA : ∀ x ∈ A, x ∈ closure (C.chronoFuture {x})) :
    C.causalFuture A ⊆ closure (C.chronoFuture A) :=
  (C.causalFuture_subset_closure_chronoFuture_iff hP).2 fun x hx ↦
    closure_mono (C.chronoFuture_mono (singleton_subset_iff.2 hx)) (hA x hx)

/-- The time dual of O'Neill, Lemma 14.6 (2): `J⁻(A) ⊆ cl I⁻(A)`. -/
lemma causalPast_subset_closure_chronoPast (hP : C.IsCausallyPlain)
    (hA : ∀ x ∈ A, x ∈ closure (C.chronoPast {x})) :
    C.causalPast A ⊆ closure (C.chronoPast A) := by
  simp_rw [← reverse_causalFuture, ← reverse_chronoFuture] at hA ⊢
  exact C.reverse.causalFuture_subset_closure_chronoFuture hP.reverse hA

/-- O'Neill, Lemma 14.6 (2), the equality case: `cl I⁺(A) = J⁺(A)` iff `J⁺(A)` is closed. -/
lemma closure_chronoFuture_eq_iff (h : C.causalFuture A ⊆ closure (C.chronoFuture A)) :
    closure (C.chronoFuture A) = C.causalFuture A ↔ IsClosed (C.causalFuture A) :=
  ⟨fun he ↦ by rw [← he]; exact isClosed_closure, fun hc ↦ Subset.antisymm
    (closure_minimal (C.chronoFuture_subset_causalFuture A) hc) h⟩

/-- `cl I⁺(A) = cl J⁺(A)` (Minguzzi, Theorem 2.8). -/
lemma closure_chronoFuture_eq_closure_causalFuture
    (h : C.causalFuture A ⊆ closure (C.chronoFuture A)) :
    closure (C.chronoFuture A) = closure (C.causalFuture A) :=
  Subset.antisymm (closure_mono (C.chronoFuture_subset_causalFuture A))
    (closure_minimal h isClosed_closure)

/-!
## D. Push-up
-/

section PushUp

section Implicit

variable {C}

/-- **Push-up** (O'Neill, Corollary 14.1): `p ≪ q ≤ r → p ≪ r`. -/
lemma ChronoLT.trans_causalLE (hP : C.IsCausallyPlain)
    (hpq : C.ChronoLT p q) (hqr : C.CausalLE q r) : C.ChronoLT p r := by
  rcases C.causalLE_iff.1 hqr with rfl | hqr
  · exact hpq
  obtain ⟨z, hpz, hzr⟩ := mem_closure_iff_nhds.1 (hP.mem_closure_chronoPast hqr) _
    ((C.isOpen_chronoFuture {p}).mem_nhds (C.mem_chronoFuture_singleton.2 hpq))
  exact (C.mem_chronoFuture_singleton.1 hpz).trans (C.mem_chronoPast_singleton.1 hzr)

/-- **Push-up** (O'Neill, Corollary 14.1): `p ≤ q ≪ r → p ≪ r`. -/
lemma CausalLE.trans_chronoLT (hP : C.IsCausallyPlain)
    (hpq : C.CausalLE p q) (hqr : C.ChronoLT q r) : C.ChronoLT p r :=
  C.reverse_chronoLT_iff.1 (ChronoLT.trans_causalLE
    hP.reverse (C.reverse_chronoLT_iff.2 hqr) (C.reverse_causalLE_iff.2 hpq))

lemma ChronoLT.trans_causalPrec (hP : C.IsCausallyPlain)
    (hpq : C.ChronoLT p q) (hqr : C.CausalPrec q r) : C.ChronoLT p r :=
  hpq.trans_causalLE hP hqr.causalLE

lemma CausalPrec.trans_chronoLT (hP : C.IsCausallyPlain)
    (hpq : C.CausalPrec p q) (hqr : C.ChronoLT q r) : C.ChronoLT p r :=
  hpq.causalLE.trans_chronoLT hP hqr

/-- If `y` is a limit of `I⁺(x)`, then `I⁺(y) ⊆ I⁺(x)`. -/
lemma chronoFuture_subset_of_mem_closure {x y : M}
    (hy : y ∈ closure (C.chronoFuture {x})) : C.chronoFuture {y} ⊆ C.chronoFuture {x} := by
  intro w hw
  obtain ⟨z, hzw, hxz⟩ := mem_closure_iff_nhds.1 hy _ ((C.isOpen_chronoPast {w}).mem_nhds
    (C.mem_chronoPast_singleton.2 (C.mem_chronoFuture_singleton.1 hw)))
  exact C.mem_chronoFuture_singleton.2
    ((C.mem_chronoFuture_singleton.1 hxz).trans (C.mem_chronoPast_singleton.1 hzw))

end Implicit

/-- Causal plainness is push-up (Minguzzi, Theorem 2.8), when every point is a limit of its
chronological future and past. Minguzzi assumes a proper cone structure; here no regularity is
assumed. -/
lemma isCausallyPlain_iff_trans
    (hfut : ∀ x, x ∈ closure (C.chronoFuture {x})) (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) :
    C.IsCausallyPlain ↔ (∀ ⦃p q r⦄, C.ChronoLT p q → C.CausalLE q r → C.ChronoLT p r) ∧
      ∀ ⦃p q r⦄, C.CausalLE p q → C.ChronoLT q r → C.ChronoLT p r :=
  ⟨fun hP ↦ ⟨fun _ _ _ ↦ ChronoLT.trans_causalLE hP, fun _ _ _ ↦ CausalLE.trans_chronoLT hP⟩,
    fun h ↦ C.isCausallyPlain_of_trans hfut hpast h.1 h.2⟩

/-- O'Neill, Corollary 14.1: `I⁺(J⁺(A)) = I⁺(A)`. -/
lemma chronoFuture_causalFuture (hP : C.IsCausallyPlain)
    (A : Set M) : C.chronoFuture (C.causalFuture A) = C.chronoFuture A := by
  refine Subset.antisymm ?_ (C.chronoFuture_mono (C.subset_causalFuture A))
  rintro r ⟨q, ⟨p, hp, hpq⟩, hqr⟩
  exact ⟨p, hp, hpq.trans_chronoLT hP hqr⟩

/-- O'Neill, Corollary 14.1: `J⁺(I⁺(A)) = I⁺(A)`. -/
lemma causalFuture_chronoFuture (hP : C.IsCausallyPlain)
    (A : Set M) : C.causalFuture (C.chronoFuture A) = C.chronoFuture A := by
  refine Subset.antisymm ?_ (C.subset_causalFuture _)
  rintro r ⟨q, ⟨p, hp, hpq⟩, hqr⟩
  exact ⟨p, hp, hpq.trans_causalLE hP hqr⟩

lemma chronoPast_causalPast (hP : C.IsCausallyPlain)
    (A : Set M) : C.chronoPast (C.causalPast A) = C.chronoPast A := by
  simpa only [reverse_chronoFuture, reverse_causalFuture] using
    C.reverse.chronoFuture_causalFuture hP.reverse A

lemma causalPast_chronoPast (hP : C.IsCausallyPlain)
    (A : Set M) : C.causalPast (C.chronoPast A) = C.chronoPast A := by
  simpa only [reverse_chronoFuture, reverse_causalFuture] using
    C.reverse.causalFuture_chronoFuture hP.reverse A

/-!
## E. The interior of the causal future
-/

/-- O'Neill, Lemma 14.6 (1): `int J⁺(A) = I⁺(A)`, when every point is a limit of its chronological
past. On a manifold with boundary this hypothesis is forced: at a point `t = 0` of the half-plane
`t ≥ 0` of Minkowski space, `J⁺` of the boundary line is a neighbourhood, and `I⁺` is not. -/
lemma interior_causalFuture (hP : C.IsCausallyPlain)
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) (A : Set M) :
    interior (C.causalFuture A) = C.chronoFuture A := by
  refine Subset.antisymm (fun q hq ↦ ?_)
    (interior_maximal (C.chronoFuture_subset_causalFuture A) (C.isOpen_chronoFuture A))
  obtain ⟨z, hzJ, hzq⟩ := mem_closure_iff_nhds.1 (hpast q) _ (isOpen_interior.mem_nhds hq)
  obtain ⟨p, hp, hpz⟩ := interior_subset hzJ
  exact ⟨p, hp, hpz.trans_chronoLT hP (C.mem_chronoPast_singleton.1 hzq)⟩

/-- The time dual of O'Neill, Lemma 14.6 (1): `int J⁻(A) = I⁻(A)`. -/
lemma interior_causalPast (hP : C.IsCausallyPlain)
    (hfut : ∀ x, x ∈ closure (C.chronoFuture {x})) (A : Set M) :
    interior (C.causalPast A) = C.chronoPast A := by
  simp_rw [← reverse_chronoPast] at hfut
  simp_rw [← reverse_causalFuture, ← reverse_chronoFuture]
  exact C.reverse.interior_causalFuture hP.reverse hfut A

/-- `∂J⁺(A) = ∂I⁺(A)` (Minguzzi, Theorem 2.8), Chruściel–Grant's form of causal plainness. -/
lemma frontier_causalFuture (hP : C.IsCausallyPlain)
    (hfut : ∀ x ∈ A, x ∈ closure (C.chronoFuture {x}))
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) :
    frontier (C.causalFuture A) = frontier (C.chronoFuture A) := by
  rw [frontier, frontier, ← C.closure_chronoFuture_eq_closure_causalFuture
    (C.causalFuture_subset_closure_chronoFuture hP hfut), C.interior_causalFuture hP hpast,
    (C.isOpen_chronoFuture A).interior_eq]

/-!
## F. The horismos
-/

/-- `E⁺(A)` is achronal (O'Neill, text before Definition 14.59). -/
lemma isAchronal_horismosFuture (hP : C.IsCausallyPlain)
    (A : Set M) : C.IsAchronal (C.horismosFuture A) := by
  rintro p ⟨⟨a, ha, hap⟩, -⟩ q ⟨-, hq⟩ hpq
  exact hq ⟨a, ha, hap.trans_chronoLT hP hpq⟩

/-- `E⁺(A) = ∂J⁺(A) ∩ J⁺(A)` (O'Neill, Exercise 14.13 (c)). -/
lemma horismosFuture_eq_frontier_inter
    (hP : C.IsCausallyPlain) (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) (A : Set M) :
    C.horismosFuture A = frontier (C.causalFuture A) ∩ C.causalFuture A := by
  rw [frontier, C.interior_causalFuture hP hpast, horismosFuture]
  ext q
  exact ⟨fun h ↦ ⟨⟨subset_closure h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩

/-- If `J⁺(A)` is closed, `E⁺(A) = ∂J⁺(A)` (O'Neill, proof of Theorem 14.61). -/
lemma horismosFuture_eq_frontier (hP : C.IsCausallyPlain)
    (hpast : ∀ x, x ∈ closure (C.chronoPast {x})) (hA : IsClosed (C.causalFuture A)) :
    C.horismosFuture A = frontier (C.causalFuture A) := by
  rw [C.horismosFuture_eq_frontier_inter hP hpast, inter_eq_left]
  exact hA.frontier_subset

/-!
## G. Interior points
-/

/-- At an interior point of the manifold with a nonempty open cone, the chronological future
accumulates: the chart segments in an open-cone direction are timelike. -/
lemma mem_closure_chronoFuture_self {x : M}
    (hx : I.IsInteriorPoint x) (hv : (C.timelike.cone x : Set (TangentSpace I x)).Nonempty) :
    x ∈ closure (C.chronoFuture {x}) := by
  obtain ⟨v, hv⟩ : ∃ v : E, v ∈ C.timelike.cone x := hv
  obtain ⟨N, hN, ε, hε, hseg⟩ := C.exists_nhds_chronoLT hv
  have htarget : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx)
  have hline : Tendsto (fun s : ℝ ↦ extChartAt I x x + s • v) (𝓝[>] 0)
      (𝓝 (extChartAt I x x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine mem_closure_iff_nhds.2 fun t ht ↦ ?_
  obtain ⟨s, ⟨hs₁, hs₂⟩, hs⟩ := ((hline.eventually (inter_mem htarget
    (extChartAt_preimage_mem_nhds (inter_mem hN ht)))).and self_mem_nhdsWithin).exists
  refine ⟨(extChartAt I x).symm (extChartAt I x x + s • v), hs₂.2,
    C.mem_chronoFuture_singleton.2 (hseg x (mem_of_mem_nhds hN) _ hs₂.1 s hs ?_)⟩
  rw [(extChartAt I x).right_inv hs₁, add_sub_cancel_left, inv_smul_smul₀ (ne_of_gt hs),
    dist_self]
  exact hε

/-- At an interior point of the manifold with a nonempty open cone, the chronological past
accumulates. -/
lemma mem_closure_chronoPast_self {x : M}
    (hx : I.IsInteriorPoint x) (hv : (C.timelike.cone x : Set (TangentSpace I x)).Nonempty) :
    x ∈ closure (C.chronoPast {x}) := by
  obtain ⟨v, hv⟩ := hv
  rw [← reverse_chronoFuture]
  exact C.reverse.mem_closure_chronoFuture_self hx
    ⟨-v, by rwa [SetLike.mem_coe, reverse_timelike, mem_reverse_cone, neg_neg]⟩

/-- O'Neill, Lemma 14.6 (1), in O'Neill's setting: a continuous cone structure on a manifold
without boundary. -/
lemma IsContinuous.interior_causalFuture [BoundarylessManifold I M] {C : ConeStructure I M}
    (hC : C.IsContinuous) (hP : C.IsCausallyPlain) (A : Set M) :
    interior (C.causalFuture A) = C.chronoFuture A :=
  C.interior_causalFuture hP (fun x ↦ C.mem_closure_chronoPast_self
    BoundarylessManifold.isInteriorPoint (hC.nonempty_timelike x)) A

/-- O'Neill, Lemma 14.6 (2), in O'Neill's setting: a continuous cone structure on a manifold
without boundary. -/
lemma IsContinuous.causalFuture_subset_closure_chronoFuture [BoundarylessManifold I M]
    {C : ConeStructure I M} (hC : C.IsContinuous) (hP : C.IsCausallyPlain) (A : Set M) :
    C.causalFuture A ⊆ closure (C.chronoFuture A) :=
  C.causalFuture_subset_closure_chronoFuture hP fun x _ ↦ C.mem_closure_chronoFuture_self
    BoundarylessManifold.isInteriorPoint (hC.nonempty_timelike x)

/-!
## H. Locality
-/

/-- If near `γ u` every causal curve from `γ u` ends in the closure of `I⁺(γ u)`, then so do the
points of `γ` just after `u`. -/
lemma eventually_mem_closure_chronoFuture
    (hloc : ∀ x, ∃ U ∈ 𝓝 x, ∀ γ : ℝ → M, C.IsCausalCurveOn γ (Icc 0 1) → γ 0 = x →
      MapsTo γ (Icc 0 1) U → γ 1 ∈ closure (C.chronoFuture {x}))
    {γ : ℝ → M} {a b u : ℝ} (hγ : C.IsCausalCurveOn γ (Icc a b)) (hu : u ∈ Ico a b) :
    ∀ᶠ u' in 𝓝[>] u, γ u' ∈ closure (C.chronoFuture {γ u}) := by
  obtain ⟨U, hU, hUγ⟩ := hloc (γ u)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hγ.continuousOn u (Ico_subset_Icc_self hu)).preimage_mem_nhdsWithin hU)
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_add_of_pos_right u hδ) hu.2)] with u' hu'
  have h₁ : u' < u + δ := hu'.2.trans_le (min_le_left _ _)
  have h₂ : u' < b := hu'.2.trans_le (min_le_right _ _)
  have hc := (hγ.mono (Icc_subset_Icc hu.1 h₂.le) ordConnected_Icc).comp_mul_add_of_pos
    (sub_pos.2 hu'.1) u
  rw [preimage_mul_add_Icc (sub_pos.2 hu'.1), sub_self, zero_div,
    div_self (sub_pos.2 hu'.1).ne'] at hc
  simpa using hUγ _ hc (by simp) fun t ht ↦ hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> nlinarith [ht.1, ht.2, hu'.1],
    ⟨by nlinarith [ht.1, hu'.1, hu.1], by nlinarith [ht.2, hu'.1]⟩⟩

/-- The future half of causal plainness from its local form. -/
lemma mem_closure_chronoFuture_of_forall_nhds
    (hloc : ∀ x, ∃ U ∈ 𝓝 x, ∀ γ : ℝ → M, C.IsCausalCurveOn γ (Icc 0 1) → γ 0 = x →
      MapsTo γ (Icc 0 1) U → γ 1 ∈ closure (C.chronoFuture {x}))
    (h : C.CausalPrec p q) : q ∈ closure (C.chronoFuture {p}) := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  have hs : Icc (0 : ℝ) 1 ⊆ {0} ∪ γ ⁻¹' closure (C.chronoFuture {γ 0}) := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (Or.inl rfl) fun u hu ↦ ?_
    · rw [union_inter_distrib_right, inter_comm (γ ⁻¹' _)]
      exact (isClosed_singleton.inter isClosed_Icc).union
        (hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure)
    · filter_upwards [C.eventually_mem_closure_chronoFuture hloc hγ hu.2] with u' hu'
      refine Or.inr ?_
      rcases hu.1 with hu₀ | hu₀
      · rwa [mem_singleton_iff.1 hu₀] at hu'
      · exact closure_minimal ((chronoFuture_subset_of_mem_closure hu₀).trans subset_closure)
          isClosed_closure hu'
  exact (hs ⟨zero_le_one, le_rfl⟩).resolve_left one_ne_zero

/-- **Causal plainness from short curves**: it holds iff every point has a neighbourhood in which
the causal curves from the point end in the closure of its chronological future, and those to the
point start in the closure of its chronological past. The closures are those of the manifold, so
this is endpoint approximation; the restriction-local statement is
`isCausallyPlain_of_forall_restrict`. -/
lemma isCausallyPlain_iff_forall_nhds :
    C.IsCausallyPlain ↔ (∀ x, ∃ U ∈ 𝓝 x, ∀ γ : ℝ → M, C.IsCausalCurveOn γ (Icc 0 1) →
      γ 0 = x → MapsTo γ (Icc 0 1) U → γ 1 ∈ closure (C.chronoFuture {x})) ∧
      ∀ x, ∃ U ∈ 𝓝 x, ∀ γ : ℝ → M, C.IsCausalCurveOn γ (Icc 0 1) →
        γ 1 = x → MapsTo γ (Icc 0 1) U → γ 0 ∈ closure (C.chronoPast {x}) := by
  refine ⟨fun hP ↦ ⟨fun x ↦ ⟨univ, univ_mem, fun γ hγ h0 _ ↦ ?_⟩,
    fun x ↦ ⟨univ, univ_mem, fun γ hγ h1 _ ↦ ?_⟩⟩, fun ⟨hfut, hpast⟩ ↦
    ⟨fun _ _ h ↦ C.mem_closure_chronoFuture_of_forall_nhds hfut h, fun _ _ h ↦ ?_⟩⟩
  · subst h0
    exact hP.mem_closure_chronoFuture ⟨γ, hγ, rfl, rfl⟩
  · subst h1
    exact hP.mem_closure_chronoPast ⟨γ, hγ, rfl, rfl⟩
  rw [← reverse_chronoFuture]
  refine C.reverse.mem_closure_chronoFuture_of_forall_nhds
    (fun x ↦ ?_) (C.reverse_causalPrec_iff.2 h)
  obtain ⟨U, hU, hloc⟩ := hpast x
  refine ⟨U, hU, fun γ hγ hγ0 hγU ↦ ?_⟩
  have e : (fun t : ℝ ↦ -1 * t + 1) ⁻¹' Icc 0 1 = Icc 0 1 := by
    ext t
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hγ' := hγ.comp_mul_add_of_neg (by norm_num : (-1 : ℝ) < 0) 1
  rw [reverse_reverse, e] at hγ'
  rw [reverse_chronoFuture]
  simpa using hloc _ hγ' (by simpa using hγ0)
    fun t ht ↦ hγU ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **Plainness from an open cover** (Minguzzi, Theorem 2.8, local to global): if every point has
an open neighbourhood on which the restricted cone structure is causally plain, the cone structure
is causally plain. -/
lemma isCausallyPlain_of_forall_restrict
    (h : ∀ x, ∃ U : TopologicalSpace.Opens M, x ∈ U ∧ (C.restrict U).IsCausallyPlain) :
    C.IsCausallyPlain := by
  have key : ∀ C' : ConeStructure I M,
      (∀ x, ∃ U : TopologicalSpace.Opens M, x ∈ U ∧ (C'.restrict U).IsCausallyPlain) →
        ∀ ⦃p q⦄, C'.CausalPrec p q → q ∈ closure (C'.chronoFuture {p}) := by
    intro C' h' p q hpq
    refine C'.mem_closure_chronoFuture_of_forall_nhds (fun x ↦ ?_) hpq
    obtain ⟨U, hxU, hU⟩ := h' x
    refine ⟨U, U.isOpen.mem_nhds hxU, fun γ hγ hγ0 hγU ↦ ?_⟩
    have hmem : ∀ t : ℝ, γ (projIcc 0 1 zero_le_one t) ∈ U := fun t ↦
      hγU (projIcc 0 1 zero_le_one t).2
    have heq : EqOn γ (fun t ↦ ((⟨γ (projIcc 0 1 zero_le_one t), hmem t⟩ : U) : M)) (Icc 0 1) :=
      fun t ht ↦ by simp [projIcc_of_mem _ ht]
    have h₁ := hU.mem_closure_chronoFuture
      ⟨_, IsCausalCurveOn.of_subtypeVal (hγ.congr heq), rfl, rfl⟩
    have h₂ := closure_mono (image_subset_iff.2 (chronoFuture_restrict_subset (C := C') _))
      (image_closure_subset_closure_image continuous_subtype_val ⟨_, h₁, rfl⟩)
    simpa [hγ0] using h₂
  refine ⟨key C h, fun p q hpq ↦ ?_⟩
  have h' := key C.reverse (fun x ↦ (h x).imp fun U hU ↦ ⟨hU.1, hU.2.reverse⟩)
    (C.reverse_causalPrec_iff.2 hpq)
  rwa [reverse_chronoFuture] at h'

end PushUp

/-!
## I. Constant cone structures
-/

section Const

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ConvexCone ℝ F} (hK : K.Blunt)

/-- In a constant cone structure, the displacement along a causal curve lies in the closed cone. A
continuous linear functional greater than `u` on the cone is greater than `u` on the displacement,
by the fundamental theorem of calculus for Lipschitz functions. -/
lemma const_sub_mem_closure_of_causalPrec {p q : F} (h : (const K hK).CausalPrec p q) :
    q - p ∈ closure (K : Set F) := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  by_contra hnot
  obtain ⟨f, u, hfu, hfK⟩ :=
    geometric_hahn_banach_point_closed K.convex.closure isClosed_closure hnot
  obtain ⟨L, hL⟩ := ((isLocallyLipschitzCurveOn_iff_locallyLipschitzOn).1
    hγ.isLocallyLipschitzCurveOn).exists_lipschitzOnWith_of_compact isCompact_Icc
  have hac : AbsolutelyContinuousOnInterval (f ∘ γ) 0 1 := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := ‖f‖₊ * L) ?_
    rw [uIcc_of_le zero_le_one]
    exact f.lipschitzWith.comp_lipschitzOnWith hL
  have hle := intervalIntegral.integral_mono_ae_restrict zero_le_one intervalIntegrable_const
    hac.intervalIntegrable_deriv (f := fun _ ↦ u) <| by
      filter_upwards [hγ.ae_velocity_mem] with t ht
      have hd : DifferentiableAt ℝ γ t := mdifferentiableAt_iff_differentiableAt.1 ht.1
      have hv : deriv γ t ∈ K := by
        rw [velocity_model_space] at ht
        exact ht.2
      rw [(f.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv]
      exact (hfK _ (subset_closure hv)).le
  rw [intervalIntegral.integral_const, sub_zero, one_smul, hac.integral_deriv_eq_sub] at hle
  simp only [Function.comp_apply] at hle
  linarith [map_sub f (γ 1) (γ 0)]

/-- A constant cone structure whose open cone is nonempty is causally plain. In particular push-up
holds in Minkowski space. The nonempty interior is forced: the cone structure of a ray has causal
curves and no timelike curve. -/
lemma const_isCausallyPlain (hint : (interior (K : Set F)).Nonempty) :
    (const K hK).IsCausallyPlain := by
  obtain ⟨v, hv⟩ := hint
  have hseg : ∀ {p q : F}, (const K hK).CausalPrec p q → ∀ ε : ℝ, 0 < ε →
      q - p + ε • v ∈ interior (K : Set F) := fun h ε hε ↦
    K.add_mem_interior_of_mem_closure (const_sub_mem_closure_of_causalPrec hK h)
      (K.smul_mem_interior hε hv)
  refine ⟨fun p q h ↦ ?_, fun p q h ↦ ?_⟩
  · refine mem_closure_of_tendsto ((Continuous.tendsto' (by fun_prop) 0 q (by simp)).mono_left
      nhdsWithin_le_nhds : Tendsto (fun ε : ℝ ↦ q + ε • v) (𝓝[>] 0) (𝓝 q)) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine (const K hK).mem_chronoFuture_singleton.2 (const_chronoLT hK ?_)
    convert hseg h ε hε using 1
    abel
  · refine mem_closure_of_tendsto ((Continuous.tendsto' (by fun_prop) 0 p (by simp)).mono_left
      nhdsWithin_le_nhds : Tendsto (fun ε : ℝ ↦ p - ε • v) (𝓝[>] 0) (𝓝 p)) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine (const K hK).mem_chronoPast_singleton.2 (const_chronoLT hK ?_)
    convert hseg h ε hε using 1
    abel

end Const

end Manifold.ConeStructure
