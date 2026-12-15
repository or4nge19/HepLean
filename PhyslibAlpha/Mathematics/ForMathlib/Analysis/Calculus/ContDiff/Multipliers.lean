/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Instances.Matrix

/-!
# Smooth multipliers of a pointwise independent family of linear forms

Let `ℓ a y` (`a` in a finite type) and `m y` be linear forms on a vector space `X`, depending on a
parameter `y`, with `m y` in the span of the `ℓ a y`.

## i. Overview

When the `ℓ a y` are linearly independent,
the coefficients are read off by Cramer's rule on finitely many test vectors, so they are as
regular in `y` as the evaluations `y ↦ ℓ a y x` and `y ↦ m y x`. No topology on `X` is used.

**Implementation notes**

Independence at every point is needed: `ℓ y = y ^ 2 • id` and `m y = y • id` on `ℝ` admit no
continuous multiplier.

## ii. Key results

* `Module.Dual.exists_contDiffOn_eq_sum_smul`: `C^n` multipliers on any set where the family is
  independent.
* `Module.Dual.mem_span_of_frequently`: membership in the span passes to limits at an independent
  limit family.
* `Module.Dual.dense_iUnion_interior_setOf_mem_span`: if every `m y` lies in the span of one of
  countably many independent families, the parameters near which one family carries `m` are
  dense (Baire).
* `ContDiffWithinAt.matrix_det`, `ContDiffWithinAt.matrix_cramer`: the smooth counterparts of
  `Continuous.matrix_det` and `Continuous.matrix_cramer`, over any normed commutative algebra.
* `LinearIndependent.exists_det_ne_zero`, `Module.Dual.eq_sum_smul_of_det_ne_zero`: Cramer's rule
  on test vectors.

## iii. Table of contents

- A. Smooth multipliers of a pointwise independent family of linear forms

## iv. References

* `Mathlib.Analysis.Calculus.ContDiff.Operations`
* `Mathlib.LinearAlgebra.Dual.Lemmas`
* `Mathlib.LinearAlgebra.Matrix.Adjugate`
-/

/-!
## A. Smooth multipliers of a pointwise independent family of linear forms
-/

@[expose] public section

open Filter Set Submodule
open scoped Topology ContDiff Matrix

section Det

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸]
  {m : Type*} [Fintype m] [DecidableEq m] {n : WithTop ℕ∞} {s : Set E} {x : E}

/-- The determinant of a matrix with `C^n` entries is `C^n`. -/
lemma ContDiffWithinAt.matrix_det {A : E → Matrix m m 𝔸}
    (hA : ∀ i j, ContDiffWithinAt 𝕜 n (fun y => A y i j) s x) :
    ContDiffWithinAt 𝕜 n (fun y => (A y).det) s x := by
  simp only [Matrix.det_apply']
  exact ContDiffWithinAt.sum fun σ _ => contDiffWithinAt_const.mul
    (contDiffWithinAt_prod fun i _ => hA (σ i) i)

/-- Cramer's map of a matrix and a vector with `C^n` entries is `C^n`. -/
lemma ContDiffWithinAt.matrix_cramer {A : E → Matrix m m 𝔸} {b : E → m → 𝔸}
    (hA : ∀ i j, ContDiffWithinAt 𝕜 n (fun y => A y i j) s x)
    (hb : ∀ i, ContDiffWithinAt 𝕜 n (fun y => b y i) s x) (i : m) :
    ContDiffWithinAt 𝕜 n (fun y => (A y).cramer (b y) i) s x := by
  simp only [Matrix.cramer_apply]
  refine ContDiffWithinAt.matrix_det fun k j => ?_
  simp only [Matrix.updateCol_apply]
  split_ifs
  · exact hb k
  · exact hA k j

end Det

section Algebra

variable {K : Type*} [Field K] {X : Type*} [AddCommGroup X] [Module K X]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Cramer's rule on test vectors**: the values of `∑ a, c a • ℓ a` at `x b` recover `c` up to
the determinant of `ℓ a (x b)`. -/
lemma Module.Dual.cramer_sum_smul (ℓ : ι → Module.Dual K X) (x : ι → X) (c : ι → K) :
    (Matrix.of fun b a => ℓ a (x b)).cramer (fun b => (∑ a, c a • ℓ a) (x b)) =
      (Matrix.of fun b a => ℓ a (x b)).det • c := by
  rw [(funext fun b => by simp [Matrix.mulVec, dotProduct, mul_comm] :
      (fun b => (∑ a, c a • ℓ a) (x b)) = (Matrix.of fun b a => ℓ a (x b)) *ᵥ c),
    Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Linearly independent forms have test vectors on which they form an invertible matrix. -/
lemma LinearIndependent.exists_det_ne_zero {ℓ : ι → Module.Dual K X}
    (hℓ : LinearIndependent K ℓ) : ∃ x : ι → X, (Matrix.of fun b a => ℓ a (x b)).det ≠ 0 := by
  choose x hx using fun b : ι => (LinearMap.range_eq_top (f := LinearMap.pi ℓ)).1 (by
    rw [← span_eq (LinearMap.range _), LinearMap.coe_range]
    exact span_flip_eq_top_iff_linearIndependent.2 (hℓ.map' (LinearMap.ltoFun K X K K)
      (LinearMap.ker_eq_bot.2 fun f g h => LinearMap.ext (congrFun h)))) (Pi.single b 1)
  refine ⟨x, ne_of_eq_of_ne ((congrArg Matrix.det (Matrix.ext fun b a => ?_)).trans
    Matrix.det_one) one_ne_zero⟩
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (hx b) a

/-- The coefficients of a form in the span, by Cramer's rule on test vectors. -/
lemma Module.Dual.eq_sum_smul_of_det_ne_zero {ℓ : ι → Module.Dual K X} {m : Module.Dual K X}
    {x : ι → X} (hx : (Matrix.of fun b a => ℓ a (x b)).det ≠ 0)
    (hm : m ∈ span K (range ℓ)) :
    m = ∑ a, ((Matrix.of fun b a => ℓ a (x b)).det⁻¹ •
      (Matrix.of fun b a => ℓ a (x b)).cramer (fun b => m (x b))) a • ℓ a := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hm
  rw [Module.Dual.cramer_sum_smul, smul_smul, inv_mul_cancel₀ hx, one_smul]

end Algebra

section Closed

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]
  {X : Type*} [AddCommGroup X] [Module K X] {ι : Type*} [Fintype ι]

/-- Membership in the span passes to limits at an independent limit family, the forms
converging on each vector. -/
lemma Module.Dual.mem_span_of_frequently {Y : Type*} {l : Filter Y}
    {ℓ : ι → Y → Module.Dual K X} {m : Y → Module.Dual K X} {ℓ₀ : ι → Module.Dual K X}
    {m₀ : Module.Dual K X} (hind : LinearIndependent K ℓ₀)
    (hℓ : ∀ a x, Tendsto (fun y => ℓ a y x) l (𝓝 (ℓ₀ a x)))
    (hm : ∀ x, Tendsto (fun y => m y x) l (𝓝 (m₀ x)))
    (h : ∃ᶠ y in l, m y ∈ span K (range fun a => ℓ a y)) : m₀ ∈ span K (range ℓ₀) := by
  classical
  obtain ⟨x, hx⟩ := hind.exists_det_ne_zero
  have hB : Tendsto (fun y => Matrix.of fun b a => ℓ a y (x b)) l
      (𝓝 (Matrix.of fun b a => ℓ₀ a (x b))) :=
    tendsto_pi_nhds.2 fun b => tendsto_pi_nhds.2 fun a => hℓ a (x b)
  have hd := (continuous_id.matrix_det.tendsto _).comp hB
  refine (mem_span_range_iff_exists_fun K).2 ⟨(Matrix.of fun b a => ℓ₀ a (x b)).det⁻¹ •
    (Matrix.of fun b a => ℓ₀ a (x b)).cramer (fun b => m₀ (x b)), LinearMap.ext fun z => ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact tendsto_nhds_unique_of_frequently_eq
    (tendsto_finsetSum _ fun a _ => (((continuous_apply a).tendsto _).comp ((hd.inv₀ hx).smul
      (((continuous_fst.matrix_cramer continuous_snd).tendsto _).comp
        (hB.prodMk_nhds (tendsto_pi_nhds.2 fun b => hm (x b)))))).mul (hℓ a z))
    (hm z) ((h.and_eventually (hd.eventually_ne hx)).mono fun y hy => by
      simpa [Function.comp_def, smul_eq_mul] using
        (LinearMap.congr_fun (Module.Dual.eq_sum_smul_of_det_ne_zero hy.2 hy.1) z).symm)

end Closed

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {X : Type*} [AddCommGroup X] [Module 𝕜 X] {ι : Type*} [Fintype ι] {n : WithTop ℕ∞}

/-- Smooth multipliers: on a set where the forms `ℓ a y` are independent and carry `m y` in
their span, the coefficients are `C^n` as soon as every evaluation `y ↦ ℓ a y x`, `y ↦ m y x`
is. -/
lemma Module.Dual.exists_contDiffOn_eq_sum_smul {s : Set Y} {ℓ : ι → Y → Module.Dual 𝕜 X}
    {m : Y → Module.Dual 𝕜 X} (hind : ∀ y ∈ s, LinearIndependent 𝕜 fun a => ℓ a y)
    (hℓ : ∀ a x, ContDiffOn 𝕜 n (fun y => ℓ a y x) s) (hm : ∀ x, ContDiffOn 𝕜 n (fun y => m y x) s)
    (hmem : ∀ y ∈ s, m y ∈ span 𝕜 (range fun a => ℓ a y)) :
    ∃ c : ι → Y → 𝕜, (∀ a, ContDiffOn 𝕜 n (c a) s) ∧ ∀ y ∈ s, m y = ∑ a, c a y • ℓ a y := by
  classical
  choose! c hc using fun y hy => (mem_span_range_iff_exists_fun 𝕜).1 (hmem y hy)
  refine ⟨fun a y => c y a, fun a y₀ hy₀ => ?_, fun y hy => (hc y hy).symm⟩
  obtain ⟨x, hx⟩ := (hind y₀ hy₀).exists_det_ne_zero
  have hdet := ContDiffWithinAt.matrix_det (A := fun y => Matrix.of fun b a => ℓ a y (x b))
    fun b a => hℓ a (x b) y₀ hy₀
  refine ((hdet.inv hx).mul (ContDiffWithinAt.matrix_cramer
    (A := fun y => Matrix.of fun b a => ℓ a y (x b)) (fun b a => hℓ a (x b) y₀ hy₀)
    (fun b => hm (x b) y₀ hy₀) a)).congr_of_eventuallyEq_of_mem ?_ hy₀
  filter_upwards [self_mem_nhdsWithin, hdet.continuousWithinAt.eventually_ne hx] with y hy hdy
  rw [← hc y hy, Module.Dual.cramer_sum_smul, Pi.smul_apply, smul_eq_mul, Pi.inv_apply,
    ← mul_assoc, inv_mul_cancel₀ hdy, one_mul]

end Smooth

section Baire

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]
  {X : Type*} [AddCommGroup X] [Module K X]

/-- Baire for multipliers: if every `m y` lies in the span of one of countably many
everywhere-independent families, the parameters near which a single family carries `m` are
dense. -/
lemma Module.Dual.dense_iUnion_interior_setOf_mem_span {Y : Type*} [TopologicalSpace Y]
    [BaireSpace Y] {κ : Type*} [Countable κ] {ι : κ → Type*} [∀ k, Fintype (ι k)]
    {ℓ : ∀ k, ι k → Y → Module.Dual K X} {m : Y → Module.Dual K X}
    (hind : ∀ k y, LinearIndependent K fun a => ℓ k a y)
    (hℓ : ∀ k a x, Continuous fun y => ℓ k a y x) (hm : ∀ x, Continuous fun y => m y x)
    (hmem : ∀ y, ∃ k, m y ∈ span K (range fun a => ℓ k a y)) :
    Dense (⋃ k, interior {y | m y ∈ span K (range fun a => ℓ k a y)}) :=
  dense_iUnion_interior_of_closed (fun k => isClosed_iff_frequently.2 fun y hy =>
    Module.Dual.mem_span_of_frequently (hind k y) (fun a x => (hℓ k a x).tendsto y)
      (fun x => (hm x).tendsto y) hy) (eq_univ_of_forall fun y => mem_iUnion.2 (hmem y))

end Baire
