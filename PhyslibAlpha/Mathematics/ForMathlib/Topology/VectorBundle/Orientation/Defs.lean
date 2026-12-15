/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.Topology.VectorBundle.Basic

/-!
# Orientations of real vector bundles: definitions

An orientation of a real vector bundle `E` with model fibre `F` is an orientation of every fibre,
locally constant when read in the preferred trivializations: a continuous section of the
orientation double cover (Bourbaki, *Variétés* 10.2.3).

## i. Overview

The theory, and the forced hypotheses
(the degree is the rank, the base is preconnected), are in
`PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Orientation`.

* `Bundle.Trivialization.mapOrientation`: an orientation of a fibre read in a trivialization.
* `VectorBundleOrientation F E ι`: an orientation of the real vector bundle `E`.

**Implementation notes**

This file imports Mathlib only and holds no manifold or measure: a tangent bundle orientation is
`VectorBundleOrientation E (TangentSpace I) ι`.

## ii. Key results

* `Bundle.Trivialization.mapOrientation`
* `Bundle.Trivialization.mapOrientation_neg`
* `VectorBundleOrientation`

## iii. Table of contents

- A. Orientations of real vector bundles

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.2.2–10.2.4.
-/

/-!
## A. Orientations of real vector bundles
-/

@[expose] public section

noncomputable section

open Bundle
open scoped Topology

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] (ι : Type*)

/-- An orientation of the fibre over a point `b` of the base set of a linear trivialization `e`,
read as an orientation of the model fibre: its transport along the linear equivalence `E b ≃ F`
that `e` gives. -/
def Bundle.Trivialization.mapOrientation (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B}
    (hb : b ∈ e.baseSet) : Orientation ℝ (E b) ι ≃ Orientation ℝ F ι :=
  Orientation.map ι (e.linearEquivAt ℝ b hb)

variable {ι} in
/-- Reading an orientation in a trivialization commutes with reversing it. -/
lemma Bundle.Trivialization.mapOrientation_neg (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {b : B} (hb : b ∈ e.baseSet) (o : Orientation ℝ (E b) ι) :
    e.mapOrientation ι hb (-o) = -e.mapOrientation ι hb o :=
  Module.Ray.map_neg _ o

variable (F E) [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- An *orientation* of the real vector bundle `E` with model fibre `F`, indexed by `ι` (Bourbaki,
*Variétés* 10.2.3): an orientation of every fibre forming a continuous section of the orientation
double cover, that is, near each point `b` the fibre orientations read in the preferred
trivialization at `b` agree with that of the fibre over `b`. The theory takes `card ι` to be the
rank of `F`; the base is any topological space, and for `E = TangentSpace I` it is an orientation
of the manifold (10.2.4). -/
structure VectorBundleOrientation where
  /-- The orientation of the fibre over each point. -/
  toFun : ∀ b, Orientation ℝ (E b) ι
  /-- The fibre orientations are locally constant in the preferred trivializations. -/
  eventually_mapOrientation_eq' : ∀ b, ∀ᶠ x in 𝓝 b,
    ∀ hx : x ∈ (trivializationAt F E b).baseSet,
      (trivializationAt F E b).mapOrientation ι hx (toFun x) =
        (trivializationAt F E b).mapOrientation ι (FiberBundle.mem_baseSet_trivializationAt' b)
          (toFun b)

namespace VectorBundleOrientation

variable {F E ι}

instance instDFunLike :
    DFunLike (VectorBundleOrientation F E ι) B fun b ↦ Orientation ℝ (E b) ι where
  coe := toFun
  coe_injective o o' h := by
    cases o
    cases o'
    congr

/-- The opposite orientation, reversing the orientation of every fibre. -/
instance instNeg : Neg (VectorBundleOrientation F E ι) where
  neg o := ⟨fun b ↦ -o.toFun b, fun b ↦ (o.eventually_mapOrientation_eq' b).mono fun _ hx hx' ↦ by
    rw [Trivialization.mapOrientation_neg, Trivialization.mapOrientation_neg, hx hx']⟩

end VectorBundleOrientation
