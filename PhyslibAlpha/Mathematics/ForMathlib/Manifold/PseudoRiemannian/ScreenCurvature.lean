/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.HodgeStar
public import PhyslibAlpha.Mathematics.Geometry.Lorentzian
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullScreen
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Symmetries

/-!
# The tidal map and the screen curvature of a direction

The tidal map of a tangent vector `k` is `w ↦ R(w, k)k`, the negative of O'Neill's tidal force
operator `F_k` (Definition 8.8; `R = -R^{O'Neill}`), and its trace is the Ricci curvature
`Ric(k, k)`.

## i. Overview

For a metric connection it takes its values in the orthogonal hyperplane `kᗮ`
(curvature is skew for the metric) and kills the generator line (`R(k, k) = 0`). It therefore
descends to an endomorphism of the null screen `kᗮ / (kᗮ ∩ ℝ k)`, the *screen curvature*, by the
quotient construction of the optical endomorphism (`CovariantDerivative.opticalEndomorphism`).
Every positive power of the screen curvature has the trace of the same power of the tidal map,
so its trace is `Ric(k, k)`, for every metric connection, every `k` and every signature; for a
torsion-free connection it is self-adjoint for the screen metric (O'Neill, Lemma 8.9). In a frame
`e i` of `kᗮ` whose classes are as many as the screen dimension, with diagonal Gram matrix `ε i`,
`Ric(k, k) = Σ ⟪R(e i, k)k, e i⟫ / ε i`; for a null `k` with an orthonormal frame of a negative
definite screen, `Ric(k, k) = -Σ ⟪R(e i, k)k, e i⟫`, the curvature term of the null index form.

* `CovariantDerivative.tidalMap`: `w ↦ R(w, k)k`.
* `CovariantDerivative.screenCurvature`: the class of `v ∈ kᗮ` goes to the class of `R(v, k)k`.

**Implementation notes**

O'Neill proves Lemma 8.9 for the Levi-Civita connection, in an orthonormal frame, with a separate
null-frame computation when `k` is null; here the trace identity holds on the intrinsic screen
for every metric connection, and the frame readout asks only that the classes of the frame be as
many as the screen dimension, with any nondegenerate diagonal Gram matrix.

## ii. Key results

* `PseudoInnerProductSpace.exists_basis_nullScreen`, `PseudoRiemannian.exists_screen_basis`:
  an orthonormal basis of the Lorentzian screen and representatives in the tangent space.
* `PseudoInnerProductSpace.isCompl_screenLine_span`: full orthogonal families of nonzero squares
  in the hyperplane span a complement to the generator line.
* `LinearMap.BilinForm.trace_eq_sum_div_of_iIsOrtho`: the trace in an orthogonal family with
  nonzero squares, as many as the dimension.
* `CovariantDerivative.trace_tidalMap`: the trace of the tidal map is `Ric(k, k)`.
* `CovariantDerivative.IsPseudoMetricCompatible.curvatureTensor_mem_orthogonal`: `R(v, k)k ⊥ k`.
* `CovariantDerivative.IsPseudoMetricCompatible.inner_tidalMap_comm`: the tidal map of a
  torsion-free metric connection is symmetric.
* `CovariantDerivative.trace_pow_screenCurvature`, `CovariantDerivative.trace_screenCurvature`:
  the trace moments of the screen curvature are those of the tidal map; its trace is `Ric(k, k)`.
* `CovariantDerivative.isSelfAdjoint_screenCurvature`: self-adjointness (O'Neill, Lemma 8.9).
* `CovariantDerivative.ricci_eq_sum_screen`, `CovariantDerivative.ricci_eq_neg_sum_screen`:
  `Ric(k, k)` in a screen frame.

## iii. Table of contents

- A. The tidal map and the screen curvature of a direction

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Definition 3.51, Definition 8.8 and Lemma 8.9.
-/

/-!
## A. The tidal map and the screen curvature of a direction
-/

public section

open Bundle Module Submodule PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The trace in an orthogonal family**: for a family `c` orthogonal for a bilinear form `B`,
with nonzero squares and as many vectors as the dimension, `tr f = Σ B(f cᵢ, cᵢ) / B(cᵢ, cᵢ)`. -/
lemma trace_eq_sum_div_of_iIsOrtho {B : LinearMap.BilinForm K V} {c : ι → V} (hB : B.iIsOrtho c)
    (hc : ∀ i, B (c i) (c i) ≠ 0) (hcard : Fintype.card ι = finrank K V) (f : V →ₗ[K] V) :
    LinearMap.trace K V f = ∑ i, B (f (c i)) (c i) / B (c i) (c i) := by
  let b := basisOfLinearIndependentOfCardEqFinrank' c (linearIndependent_of_iIsOrtho hB hc) hcard
  have hb : ⇑b = c := coe_basisOfLinearIndependentOfCardEqFinrank' c _ hcard
  have hcoord (i : ι) (z : V) : b.repr z i = B z (c i) / B (c i) (c i) := by
    have hlin : b.coord i = (B (c i) (c i))⁻¹ • B.flip (c i) := b.ext fun j ↦ by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.smul_apply,
        LinearMap.BilinForm.flip_apply, hb, Finsupp.single_apply, smul_eq_mul]
      by_cases h : j = i
      · subst h
        rw [ite_eq_left rfl, inv_mul_cancel₀ (hc j)]
      · rw [ite_eq_right h, iIsOrtho_def.mp hB j i h, mul_zero]
    have h := LinearMap.congr_fun hlin z
    rw [Module.Basis.coord_apply, LinearMap.smul_apply, LinearMap.BilinForm.flip_apply,
      smul_eq_mul] at h
    rw [h, div_eq_inv_mul]
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hcoord, hb]

end LinearMap.BilinForm

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [PseudoInnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : V}

/-- A full orthogonal family in `kᗮ` with nonzero squares spans a complement to the generator
line in that hyperplane. This works in every signature, including the empty screen. -/
lemma isCompl_screenLine_span {ι : Type*} [Fintype ι] {e : ι → V}
    (hcard : Fintype.card ι = finrank ℝ (NullScreen k))
    (hperp : ∀ i, pseudoInner ℝ k (e i) = 0)
    (ho : ∀ i j, i ≠ j → pseudoInner ℝ (e i) (e j) = 0)
    (hn : ∀ i, pseudoInner ℝ (e i) (e i) ≠ 0) :
    IsCompl (screenLine k) (span ℝ (Set.range fun i ↦
      (⟨e i, mem_orthogonal_span_singleton.mpr (hperp i)⟩ : orthogonalHyperplane k))) := by
  let v : ι → orthogonalHyperplane k :=
    fun i ↦ ⟨e i, mem_orthogonal_span_singleton.mpr (hperp i)⟩
  have hi : LinearIndependent ℝ ((screenLine k).mkQ ∘ v) :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := screenMetric k) ho hn
  refine ⟨?_, codisjoint_iff.mpr ((map_mkQ_eq_top _ _).mp ?_)⟩
  · simpa only [ker_mkQ] using (Submodule.range_ker_disjoint hi).symm
  · rw [map_span, ← Set.range_comp]
    exact hi.span_eq_top_of_card_eq_finrank' hcard

/-- In coindex one the intrinsic null screen admits a basis with Gram matrix `-1`. -/
lemma exists_basis_nullScreen (hind : coindex V = 1) (hk : IsNull k) :
    ∃ b : Basis (Fin (finrank ℝ V - 2)) ℝ (NullScreen k),
      ∀ i j, screenMetric k (b i) (b j) = if i = j then -1 else 0 := by
  have hs := (toBilinForm_isSymm (E := V)).orthogonalQuotient (ℝ ∙ k)
  -- Only the algebraic screen matters. Give it the finite-dimensional topology to use the
  -- pseudo-orthonormal basis theorem, without imposing a topology condition on the ambient space.
  let φ := (finBasis ℝ (NullScreen k)).equivFun
  let _ := NormedAddCommGroup.induced _ _ φ φ.injective
  let _ := NormedSpace.induced ℝ _ _ φ
  let _ : TopologicalSpace (NullScreen k) := TopologicalSpace.induced φ inferInstance
  let _ : PseudoInnerProductSpace ℝ (NullScreen k) :=
    ofBilinForm (screenMetric k) ⟨LinearMap.BilinForm.isSymm_def.mp hs⟩
      (nondegenerate_screenMetric k).1
  rw [← finrank_nullScreen hk]
  obtain ⟨b, hb, hsq⟩ := exists_basis_isOrthoᵢ_abs_eq_one (V := NullScreen k)
  refine ⟨b, fun i j ↦ ?_⟩
  split
  · subst j
    have hneg : 0 < -screenMetric k (b i) (b i) :=
      posDef_neg_screenMetric hind hk _ (b.ne_zero i)
    have h : |screenMetric k (b i) (b i)| = 1 := hsq i
    rw [abs_of_neg (neg_pos.mp hneg)] at h
    exact neg_eq_iff_eq_neg.mp h
  · exact hb ‹i ≠ j›

end PseudoInnerProductSpace

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] {x : M}

/-- A null tangent vector in a Lorentzian manifold admits orthonormal screen representatives.
Their span complements the generator line by `PseudoInnerProductSpace.isCompl_screenLine_span`. -/
lemma exists_screen_basis [IsLorentzian I M] {k : TangentSpace I x} (hk : IsNull k) :
    ∃ e : Fin (finrank ℝ E - 2) → TangentSpace I x, (∀ i, pseudoInner ℝ k (e i) = 0) ∧
      ∀ i j, pseudoInner ℝ (e i) (e j) = if i = j then -1 else 0 := by
  have := finiteDimensional_of_isLorentzian (I := I) x
  have hdim : finrank ℝ E = finrank ℝ (TangentSpace I x) := rfl
  rw [hdim]
  obtain ⟨b, hb⟩ := exists_basis_nullScreen (coindex_eq_one x) hk
  choose v hv using fun i ↦ (screenLine k).mkQ_surjective (b i)
  refine ⟨fun i ↦ v i, fun i ↦ mem_orthogonal_span_singleton.mp (v i).property, fun i j ↦ ?_⟩
  rw [← hb, ← hv i, ← hv j]
  rfl

end PseudoRiemannian

namespace CovariantDerivative

section Tidal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

/-- The *tidal map* `w ↦ R(w, k)k` of a tangent vector `k`: the negative of O'Neill's tidal force
operator (Definition 8.8), on the whole tangent space. -/
@[expose] noncomputable def tidalMap (x : M) (k : TangentSpace I x) :
    Module.End ℝ (TangentSpace I x) where
  toFun w := cov.curvatureTensor x w k k
  map_add' a b := by simp
  map_smul' a b := by simp

@[simp]
lemma tidalMap_apply (x : M) (k w : TangentSpace I x) :
    cov.tidalMap x k w = cov.curvatureTensor x w k k :=
  rfl

/-- The tidal map kills its generator. -/
@[simp]
lemma tidalMap_self (x : M) (k : TangentSpace I x) : cov.tidalMap x k k = 0 := by
  rw [tidalMap_apply, curvatureTensor_self, zero_apply]

/-- **The trace of the tidal map is the Ricci curvature** `Ric(k, k)` (O'Neill, Lemma 8.9, with
`R = -R^{O'Neill}`). -/
lemma trace_tidalMap (x : M) (k : TangentSpace I x) :
    LinearMap.trace ℝ _ (cov.tidalMap x k) = cov.ricci x k k :=
  (cov.ricci_apply x k k).symm

end Tidal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The tidal vector `R(v, k)k` is orthogonal to `k`, for every `v`, for a metric connection. -/
lemma IsPseudoMetricCompatible.curvatureTensor_mem_orthogonal
    (hm : cov.IsPseudoMetricCompatible) (x : M) (k v : TangentSpace I x) :
    cov.curvatureTensor x v k k ∈ orthogonalHyperplane k := by
  rw [mem_orthogonal_span_singleton]
  have h := hm.inner_curvatureTensor x v k k k
  rw [real_pseudoInner_comm] at h
  linarith

/-- The tidal map of a metric connection takes its values in `kᗮ`. -/
lemma IsPseudoMetricCompatible.tidalMap_mem_orthogonal (hm : cov.IsPseudoMetricCompatible)
    (x : M) (k v : TangentSpace I x) : cov.tidalMap x k v ∈ orthogonalHyperplane k :=
  hm.curvatureTensor_mem_orthogonal x k v

/-- **The tidal map is symmetric** for a torsion-free metric connection:
`⟪R(v, k)k, w⟫ = ⟪v, R(w, k)k⟫`, by the pair symmetry of curvature (O'Neill, Lemma 8.9). -/
lemma IsPseudoMetricCompatible.inner_tidalMap_comm [IsManifold I 3 M]
    (hm : cov.IsPseudoMetricCompatible) (ht : cov.torsion = 0) (x : M)
    (k v w : TangentSpace I x) :
    pseudoInner ℝ (cov.tidalMap x k v) w = pseudoInner ℝ v (cov.tidalMap x k w) := by
  rw [tidalMap_apply, tidalMap_apply, hm.inner_curvatureTensor_pair_swap ht x v k k w,
    hm.inner_curvatureTensor x k w v k, cov.curvatureTensor_swap x k w, neg_apply,
    pseudoInner_neg_right, neg_neg]

/-- The tidal map kills the generator line inside `kᗮ`. -/
lemma screenLine_le_ker_tidalMap (hm : cov.IsPseudoMetricCompatible) (x : M)
    (k : TangentSpace I x) :
    screenLine k ≤ LinearMap.ker (((cov.tidalMap x k).codRestrict (orthogonalHyperplane k)
      (hm.tidalMap_mem_orthogonal x k)).comp (orthogonalHyperplane k).subtype) := by
  intro v hv
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_comap.mp hv)
  have hc' : (v : TangentSpace I x) = c • k := hc.symm
  rw [LinearMap.mem_ker]
  refine Subtype.ext ?_
  rw [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.subtype_apply, hc', map_smul,
    tidalMap_self, smul_zero, ZeroMemClass.coe_zero]

/-- The *screen curvature* along `k`: the class of `v ∈ kᗮ` goes to the class of `R(v, k)k`, the
tidal map descended to the null screen `kᗮ / (kᗮ ∩ ℝ k)`, for a metric connection. -/
@[expose] noncomputable def screenCurvature (hm : cov.IsPseudoMetricCompatible) (x : M)
    (k : TangentSpace I x) : Module.End ℝ (NullScreen k) :=
  (screenLine k).mapQ (screenLine k)
    (((cov.tidalMap x k).codRestrict (orthogonalHyperplane k)
      (hm.tidalMap_mem_orthogonal x k)).comp (orthogonalHyperplane k).subtype)
    fun v hv ↦ by
      rw [Submodule.mem_comap, LinearMap.mem_ker.mp (screenLine_le_ker_tidalMap hm x k hv)]
      exact Submodule.zero_mem _

/-- The screen curvature on a class: `[v] ↦ [R(v, k)k]`. -/
@[simp]
lemma screenCurvature_mk (hm : cov.IsPseudoMetricCompatible) {x : M} {k : TangentSpace I x}
    (v : orthogonalHyperplane k) :
    screenCurvature hm x k (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (⟨cov.curvatureTensor x v k k,
        hm.curvatureTensor_mem_orthogonal x k v⟩ : orthogonalHyperplane k) :=
  rfl

/-- **The trace moments of the screen curvature are those of the tidal map**, in every positive
degree, for every metric connection and every `k`. -/
lemma trace_pow_screenCurvature (hm : cov.IsPseudoMetricCompatible) (x : M)
    (k : TangentSpace I x) (n : ℕ) :
    LinearMap.trace ℝ _ (cov.tidalMap x k ^ (n + 1)) =
      LinearMap.trace ℝ _ (screenCurvature hm x k ^ (n + 1)) := by
  rw [LinearMap.trace_pow_succ_eq_trace_subquotient (orthogonalHyperplane k) (screenLine k) _
    (hm.tidalMap_mem_orthogonal x k) (screenLine_le_ker_tidalMap hm x k) n]
  congr 2
  ext z
  rfl

/-- **The trace of the screen curvature is the Ricci curvature** `Ric(k, k)`, for every metric
connection and every tangent vector `k`, in every signature. -/
lemma trace_screenCurvature (hm : cov.IsPseudoMetricCompatible) (x : M)
    (k : TangentSpace I x) :
    LinearMap.trace ℝ _ (screenCurvature hm x k) = cov.ricci x k k := by
  simpa only [zero_add, pow_one, trace_tidalMap] using (trace_pow_screenCurvature hm x k 0).symm

/-- **The screen curvature is self-adjoint** for the screen metric when the connection is
torsion-free (O'Neill, Lemma 8.9). -/
lemma isSelfAdjoint_screenCurvature [IsManifold I 3 M] (hm : cov.IsPseudoMetricCompatible)
    (ht : cov.torsion = 0) (x : M) (k : TangentSpace I x) :
    (screenMetric k).IsSelfAdjoint (screenCurvature hm x k) := by
  intro v w
  induction v using Submodule.Quotient.induction_on with
  | _ v =>
    induction w using Submodule.Quotient.induction_on with
    | _ w => simpa [screenCurvature, screenMetric, pseudoInnerSL_apply (𝕜 := ℝ),
        LinearMap.codRestrict_apply] using hm.inner_tidalMap_comm ht x k v w

/-- **Ricci curvature in a screen frame.** For vectors `e i` orthogonal to `k`, with diagonal Gram
matrix of nonzero entries `ε i`, whose classes are as many as the dimension of the screen of `k`,
`Ric(k, k) = Σ ⟪R(e i, k)k, e i⟫ / ε i`. No nullness of `k` is asked. -/
lemma ricci_eq_sum_screen (hm : cov.IsPseudoMetricCompatible) {x : M} {k : TangentSpace I x}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → TangentSpace I x} {ε : ι → ℝ}
    (hcard : Fintype.card ι = finrank ℝ (NullScreen k)) (hε : ∀ i, ε i ≠ 0)
    (he : ∀ i j, pseudoInner ℝ (e i) (e j) = if i = j then ε i else 0)
    (hperp : ∀ i, pseudoInner ℝ k (e i) = 0) :
    cov.ricci x k k = ∑ i, pseudoInner ℝ (cov.curvatureTensor x (e i) k k) (e i) / ε i := by
  let c : ι → NullScreen k := fun i ↦
    Submodule.Quotient.mk ⟨e i, mem_orthogonal_span_singleton.mpr (hperp i)⟩
  have hc (i j : ι) : screenMetric k (c i) (c j) = if i = j then ε i else 0 := by
    simpa [c, screenMetric, pseudoInnerSL_apply (𝕜 := ℝ)] using he i j
  have hcc (i : ι) : screenMetric k (c i) (c i) = ε i := by rw [hc, ite_eq_left rfl]
  rw [← trace_screenCurvature hm x k, LinearMap.BilinForm.trace_eq_sum_div_of_iIsOrtho
    (fun i j hij ↦ (hc i j).trans (ite_eq_right hij)) (fun i ↦ (hcc i).symm ▸ hε i) hcard]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcc]
  rfl

/-- **Ricci curvature in an orthonormal screen frame** of a null vector: with
`⟪e i, e j⟫ = -δ i j` and `dim - 2` vectors orthogonal to `k`, `Ric(k, k) = -Σ ⟪R(e i, k)k, e i⟫`.
The vector `k = 0` is allowed. -/
lemma ricci_eq_neg_sum_screen (hm : cov.IsPseudoMetricCompatible) {x : M}
    {k : TangentSpace I x} (hk : pseudoInner ℝ k k = 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → TangentSpace I x} (hd : finrank ℝ E = Fintype.card ι + 2)
    (he : ∀ i j, pseudoInner ℝ (e i) (e j) = if i = j then -1 else 0)
    (hperp : ∀ i, pseudoInner ℝ k (e i) = 0) :
    cov.ricci x k k = -∑ i, pseudoInner ℝ (cov.curvatureTensor x (e i) k k) (e i) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  have hE : finrank ℝ (TangentSpace I x) = finrank ℝ E := rfl
  have hcard : Fintype.card ι = finrank ℝ (NullScreen k) := by
    rw [finrank_nullScreen ⟨hk, hk0⟩, hE]
    omega
  rw [ricci_eq_sum_screen hm hcard (ε := fun _ ↦ -1) (fun _ ↦ by norm_num) he hperp,
    ← Finset.sum_neg_distrib]
  simp only [div_neg, div_one]

end CovariantDerivative
