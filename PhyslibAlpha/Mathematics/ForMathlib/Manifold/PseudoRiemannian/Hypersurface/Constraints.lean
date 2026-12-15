/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hypersurface
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Constraints
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Einstein
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Symmetries
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.HomTrace

/-!
# The contracted Gauss and Codazzi equations of a hypersurface

Contracting the Gauss and Codazzi equations of a hypersurface with unit normal `ν` of sign
`ε = ±1` gives the normal components of the Einstein tensor `G` of the ambient manifold, in every
signature:

## i. Overview

* `2 G(ν, ν) = -ε scal_γ + (tr_γ B)² - |B|²_γ` (the contracted Gauss equation),
* `G(ν, dι u) = -(div_γ B - d (tr_γ B))(u)` (the contracted Codazzi equation),

with `γ` the induced metric, `B` the second fundamental form in O'Neill's sign, and the scalar
curvature, divergence and traces those of `γ` and its Levi-Civita connection. For `ε = -1`, a
spacelike hypersurface in O'Neill's signature `(-, +, …, +)`, the right sides are the Hamiltonian
and momentum constraint functions, so Einstein's equation `G + Λ g = κ T` implies the constraint
equations of general relativity (Wald) for `(γ, B)`, with energy density `ρ = T(ν, ν)` and momentum
density `j = -T(ν, dι ·)`.

**Implementation notes**

The traces of `N` split along `T N = dι (T M) ⊕ ℝ ν`
(`PseudoInnerProductSpace.trace_eq_sum_inner_add`, `metricTrace_eq_sum_add`) and are evaluated in
a basis of `T M` and its metric dual basis; pair symmetry of the ambient curvature moves the
normal into the slots of the Gauss and Codazzi equations, and
`CovariantDerivative.IsPseudoMetricCompatible.mvfderiv_metricTrace`, `d (tr_g h) = tr_g (∇ h)`,
gives the trace term of the contracted Codazzi equation.

## ii. Key results

* `PseudoInnerProductSpace.sum_apply_sharpL_coord_comm`, `metricInner_eq_sum`: contractions in a
  basis and its metric dual basis.
* `PseudoInnerProductSpace.trace_eq_sum_inner_add`, `metricTrace_eq_sum_add`: traces on a space
  of one dimension more.
* `PseudoRiemannian.IsUnitNormal.two_mul_einsteinTensor_apply_self`: the **contracted Gauss
  equation**.
* `PseudoRiemannian.IsUnitNormal.einsteinTensor_apply_mfderiv`: the **contracted Codazzi
  equation**.
* `PseudoRiemannian.IsUnitNormal.satisfiesConstraints`: Einstein's equation implies the
  constraint equations on a spacelike hypersurface.

## iii. Table of contents

- A. The contracted Gauss and Codazzi equations of a hypersurface
- B. The contracted Gauss and Codazzi equations

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Theorem 4.5 and Proposition 4.33.
* Robert M. Wald, *General Relativity*, University of Chicago Press (1984).
* Yvonne Choquet-Bruhat, *General Relativity and the Einstein Equations*, Oxford University
  Press (2009).
-/

/-!
## A. The contracted Gauss and Codazzi equations of a hypersurface
-/

public section

open Bundle FiberBundle Filter Set VectorField Module
open scoped Manifold ContDiff Topology

namespace PseudoInnerProductSpace

section DualBasis

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  [IsTopologicalAddGroup U] [ContinuousSMul ℝ U] [T2Space U] [FiniteDimensional ℝ U]
  [PseudoInnerProductSpace ℝ U] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ U)

omit [DecidableEq ι] in
/-- A vector is the sum of the basis weighted by its pairings with the metric dual basis. -/
lemma eq_sum_inner_sharpL_coord (v : U) :
    v = ∑ j, pseudoInner ℝ (sharpL U (LinearMap.toContinuousLinearMap (b.coord j))) v • b j := by
  conv_lhs => rw [← b.sum_repr v]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pseudoInner_sharpL_left]
  rfl

omit [DecidableEq ι] in
/-- Contractions with a basis and its metric dual basis are symmetric:
`Σ_i β(dᵢ, bᵢ) = Σ_i β(bᵢ, dᵢ)` for every bilinear form `β`. -/
lemma sum_apply_sharpL_coord_comm (β : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) :
    ∑ i, β (sharpL U (LinearMap.toContinuousLinearMap (b.coord i))) (b i) =
      ∑ i, β (b i) (sharpL U (LinearMap.toContinuousLinearMap (b.coord i))) := by
  let d : ι → U := fun i ↦ sharpL U (LinearMap.toContinuousLinearMap (b.coord i))
  show ∑ i, β (d i) (b i) = ∑ i, β (b i) (d i)
  have hl (i : ι) : β (d i) (b i) = ∑ j, pseudoInner ℝ (d j) (d i) * β (b j) (b i) := by
    conv_lhs => rw [eq_sum_inner_sharpL_coord b (d i)]
    simp [map_sum, map_smul, LinearMap.sum_apply, d]
  have hr (i : ι) : β (b i) (d i) = ∑ j, pseudoInner ℝ (d j) (d i) * β (b i) (b j) := by
    conv_lhs => rw [eq_sum_inner_sharpL_coord b (d i)]
    simp [map_sum, map_smul, d]
  simp only [hl, hr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_pseudoInner_comm]

/-- The scalar product of bilinear forms in a basis and its metric dual basis `dᵢ`:
`⟨h, k⟩_g = Σ_{i,j} h(bᵢ, dⱼ) k(dᵢ, bⱼ)`
(`metricInner_eq_sum_basis₂` with the bases `b` and `d`). -/
lemma metricInner_eq_sum (h k : U →L[ℝ] U →L[ℝ] ℝ) :
    metricInner h k = ∑ i, ∑ j,
      h (b i) (sharpL U (LinearMap.toContinuousLinearMap (b.coord j))) *
        k (sharpL U (LinearMap.toContinuousLinearMap (b.coord i))) (b j) := by
  simp only [sharpL_coord_eq_dualBasis]
  rw [metricInner_eq_sum_basis₂ b (metricForm.dualBasis toBilinForm_nondegenerate b),
    LinearMap.BilinForm.dualBasis_dualBasis _ toBilinForm_isSymm]

end DualBasis

section Hyperplane

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  [IsTopologicalAddGroup U] [ContinuousSMul ℝ U] [T2Space U] [FiniteDimensional ℝ U]
  [PseudoInnerProductSpace ℝ U]
  {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
  [PseudoInnerProductSpace ℝ W] {L : U →L[ℝ] W} {n : W}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ U)

omit [ContinuousSMul ℝ W] [T2Space W] in
/-- The trace on an ambient space of one dimension more: for an isometry `L` with image
orthogonal to a non-null `n`, `tr A = Σᵢ ⟪L dᵢ, A (L bᵢ)⟫ + ⟪A n, n⟫ / ⟪n, n⟫`, with `dᵢ` the
metric dual basis of `bᵢ`. -/
lemma trace_eq_sum_inner_add (hL : ∀ u v, pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v)
    (hn : ∀ u, pseudoInner ℝ n (L u) = 0) (hnn : pseudoInner ℝ n n ≠ 0)
    (hdim : finrank ℝ W = finrank ℝ U + 1) (A : W →ₗ[ℝ] W) :
    LinearMap.trace ℝ W A =
      ∑ i, pseudoInner ℝ (L (sharpL U (LinearMap.toContinuousLinearMap (b.coord i)))) (A (L (b i)))
        +
        pseudoInner ℝ (A n) n / pseudoInner ℝ n n := by
  rw [trace_eq_trace_adjoint_comp_add hL hn hnn hdim, trace_eq_sum_inner b]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, inner_adjoint_right]

/-- The metric trace on an ambient space of one dimension more:
`tr_g β = Σᵢ β(L bᵢ, L dᵢ) + β(n, n) / ⟪n, n⟫`. -/
lemma metricTrace_eq_sum_add (hL : ∀ u v, pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v)
    (hn : ∀ u, pseudoInner ℝ n (L u) = 0) (hnn : pseudoInner ℝ n n ≠ 0)
    (hdim : finrank ℝ W = finrank ℝ U + 1) (β : W →L[ℝ] W →L[ℝ] ℝ) :
    metricTrace β =
      ∑ i, β (L (b i)) (L (sharpL U (LinearMap.toContinuousLinearMap (b.coord i)))) +
        β n n / pseudoInner ℝ n n := by
  rw [metricTrace_eq_trace_sharpL, trace_eq_sum_inner_add b hL hn hnn hdim]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, pseudoInner_sharpL_right,
    pseudoInner_sharpL_left]

end Hyperplane

end PseudoInnerProductSpace

/-!
## B. The contracted Gauss and Codazzi equations
-/

namespace PseudoRiemannian.IsUnitNormal

open CovariantDerivative PseudoInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsContMDiffPseudoRiemannianBundle J ∞ E' (TangentSpace J : N → Type _)]
  {covN : CovariantDerivative J E' (TangentSpace J : N → Type _)}
  [ContMDiffCovariantDerivative covN 1]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]
  {ι : C^1⟮I, M; J, N⟯} {ν : Π x, ((ι : M → N) *ᵖ (TangentSpace J)) x} {ε : ℝ}

/-- The **contracted Gauss equation** (the Hamiltonian constraint as a curvature identity): the
Einstein tensor of `N` on the unit normal is
`2 G(ν, ν) = -ε scal + (tr_γ B)² - |B|²_γ`, in every signature and for both signs `ε = ±1`. -/
lemma two_mul_einsteinTensor_apply_self (hν : IsUnitNormal ι ν ε)
    (h : IsIsometricImmersion I J ∞ ι) (hcovN : covN.IsPseudoLeviCivitaConnection)
    (hcov : cov.IsPseudoLeviCivitaConnection) (x : M) :
    2 * covN.einsteinTensor (ι x) (ν x) (ν x) =
      -ε * cov.scalarCurvature x + metricTrace (covN.secondFundamentalForm ι ν x) ^ 2 -
        metricNormSq (covN.secondFundamentalForm ι ν x) := by
  classical
  set B := covN.secondFundamentalForm ι ν x with hBdef
  set R := covN.curvatureTensor (ι x) with hRdef
  let L : TangentSpace I x →L[ℝ] TangentSpace J (ι x) := mfderiv I J ι x
  let n : TangentSpace J (ι x) := ν x
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d : Fin (finrank ℝ (TangentSpace I x)) → TangentSpace I x :=
    fun i ↦ sharpL (TangentSpace I x) (LinearMap.toContinuousLinearMap (b.coord i))
  have hL : ∀ u v, pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v := h.inner_mfderiv x
  have hn : ∀ u, pseudoInner ℝ n (L u) = 0 := hν.inner_mfderivAlong x
  have hnn : pseudoInner ℝ n n = ε := hν.inner_self x
  have hnn0 : pseudoInner ℝ n n ≠ 0 := hν.inner_self_ne_zero x
  have hdim : finrank ℝ (TangentSpace J (ι x)) = finrank ℝ (TangentSpace I x) + 1 :=
    hν.finrank_eq
  have hε := hν.mul_self
  have hpair := hcovN.isPseudoMetricCompatible.inner_curvatureTensor_pair_swap hcovN.torsion (ι x)
  -- the normal Ricci curvature
  have hA : covN.ricci (ι x) n n = ∑ i, pseudoInner ℝ (R (L (b i)) n n) (L (d i)) := by
    rw [ricci_apply, trace_eq_sum_inner_add b hL hn hnn0 hdim]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, curvatureTensor_self, zero_apply,
      pseudoInner_zero_left, zero_div, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_pseudoInner_comm]
  -- the tangential Ricci curvature, by the Gauss equation
  have hB (a c : TangentSpace I x) : covN.ricci (ι x) (L a) (L c) =
      cov.ricci x a c - ε * (metricTrace B * B a c - ∑ i, B (b i) c * B a (d i)) +
        ε * pseudoInner ℝ (R n (L a) (L c)) n := by
    have hg (i) := hν.inner_curvatureTensor h hcovN hcov x (b i) a c (d i)
    rw [ricci_apply, trace_eq_sum_inner_add b hL hn hnn0 hdim, ricci_apply,
      trace_eq_sum_inner b, metricTrace_eq_sum b B]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : ∑ i, pseudoInner ℝ (L (d i)) (R (L (b i)) (L a) (L c)) =
        ∑ i, (pseudoInner ℝ (d i) (cov.curvatureTensor x (b i) a c) -
          ε * (B (b i) (d i) * B a c - B (b i) c * B a (d i))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_pseudoInner_comm _ (L (d i)),
        real_pseudoInner_comm _ (d i), hg i]
      ring
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hnn, div_eq_mul_inv, hν.inv_eq]
    ring
  -- the mixed normal terms sum to the normal Ricci curvature, by pair symmetry
  have hC : ∑ j, pseudoInner ℝ (R n (L (b j)) (L (d j))) n = covN.ricci (ι x) n n := by
    have hsw := sum_apply_sharpL_coord_comm b (LinearMap.mk₂ ℝ
      (fun p q ↦ pseudoInner ℝ (R (L p) n n) (L q))
      (fun p₁ p₂ q ↦ by simp [map_add, add_apply, pseudoInner_add_left])
      (fun c p q ↦ by simp [map_smul, smul_apply])
      (fun p q₁ q₂ ↦ by simp [map_add, pseudoInner_add_right])
      (fun c p q ↦ by simp [map_smul, pseudoInner_smul_right]))
    simp only [LinearMap.mk₂_apply] at hsw
    rw [hA, ← hsw]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact hpair n (L (b j)) (L (d j)) n
  have hscalM : ∑ j, cov.ricci x (b j) (d j) = cov.scalarCurvature x := by
    rw [scalarCurvature_eq_metricTrace, metricTrace_eq_sum b]
  have htr : ∑ j, B (b j) (d j) = metricTrace B := (metricTrace_eq_sum b B).symm
  have hBs : ∀ u v, B u v = B v u :=
    hν.secondFundamentalForm_comm hcovN (h.contMDiffAt x (by simp))
  have hnorm : ∑ j, ∑ i, B (b i) (d j) * B (b j) (d i) = metricNormSq B := by
    rw [metricNormSq, metricInner_eq_sum b, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hBs (b j)]
  have hscal : covN.scalarCurvature (ι x) = cov.scalarCurvature x -
      ε * (metricTrace B ^ 2 - metricNormSq B) + 2 * ε * covN.ricci (ι x) n n := by
    rw [scalarCurvature_eq_metricTrace, metricTrace_eq_sum_add b hL hn hnn0 hdim]
    simp only [hB]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hC, hscalM, htr, hnorm, hnn, div_eq_mul_inv,
      hν.inv_eq]
    ring
  change 2 * covN.einsteinTensor (ι x) n n = _
  rw [einsteinTensor_apply, hscal, hnn]
  linear_combination (metricTrace B ^ 2 - metricNormSq B - 2 * covN.ricci (ι x) n n) * hε

/-- The **contracted Codazzi equation** (the momentum constraint as a curvature identity): the
Einstein tensor of `N` on the unit normal and a tangent vector is
`G(ν, dι u) = -(div_γ B - d (tr_γ B))(u)`, in every signature and for both signs `ε = ±1`. -/
lemma einsteinTensor_apply_mfderiv (hν : IsUnitNormal ι ν ε) (h : IsIsometricImmersion I J ∞ ι)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (x : M) (u : TangentSpace I x) :
    covN.einsteinTensor (ι x) (ν x) (mfderiv I J ι x u) =
      -momentumConstraint I M (covN.secondFundamentalForm ι ν) x u := by
  classical
  set R := covN.curvatureTensor (ι x) with hRdef
  set C := (pseudoLeviCivitaConnection I M).homBundle
    ((pseudoLeviCivitaConnection I M).homBundle (trivial I M ℝ)) (covN.secondFundamentalForm ι ν) x
    with hCdef
  let L : TangentSpace I x →L[ℝ] TangentSpace J (ι x) := mfderiv I J ι x
  let n : TangentSpace J (ι x) := ν x
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d : Fin (finrank ℝ (TangentSpace I x)) → TangentSpace I x :=
    fun i ↦ sharpL (TangentSpace I x) (LinearMap.toContinuousLinearMap (b.coord i))
  have hL : ∀ u v, pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v := h.inner_mfderiv x
  have hn : ∀ u, pseudoInner ℝ n (L u) = 0 := hν.inner_mfderivAlong x
  have hnn0 : pseudoInner ℝ n n ≠ 0 := hν.inner_self_ne_zero x
  have hdim : finrank ℝ (TangentSpace J (ι x)) = finrank ℝ (TangentSpace I x) + 1 :=
    hν.finrank_eq
  have hpair := hcovN.isPseudoMetricCompatible.inner_curvatureTensor_pair_swap hcovN.torsion (ι x)
  have hcod (v w : TangentSpace I x) := hν.inner_curvatureTensor_normal h hcovN
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) x u v w
  -- the mixed Ricci curvature, by the Codazzi equation
  have hric : covN.ricci (ι x) n (L u) = ∑ i, (C u (d i) (b i) - C (d i) u (b i)) := by
    rw [ricci_apply, trace_eq_sum_inner_add b hL hn hnn0 hdim]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, curvatureTensor_self, zero_apply,
      pseudoInner_zero_left, zero_div, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_pseudoInner_comm, hpair (L (b i)) n (L u) (L (d i))]
    exact hcod (d i) (b i)
  -- the two contractions
  have htrC : ∑ i, C u (d i) (b i) =
      mvfderiv I (fun y ↦ metricTrace (covN.secondFundamentalForm ι ν y)) x u := by
    rw [IsPseudoMetricCompatible.mvfderiv_metricTrace
      (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
      ((hν.contMDiff_secondFundamentalForm h.contMDiff x).mdifferentiableAt one_ne_zero) u,
      metricTrace_eq_sum b]
    exact sum_apply_sharpL_coord_comm b ((ContinuousLinearMap.coeLM ℝ).comp (C u).toLinearMap)
  have hdiv : ∑ i, C (d i) u (b i) =
      (pseudoLeviCivitaConnection I M).divergenceBilin (covN.secondFundamentalForm ι ν) x u := by
    rw [divergenceBilin_apply, trace_eq_sum_inner b]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, pseudoInner_sharpL_right]
    exact sum_apply_sharpL_coord_comm b (LinearMap.mk₂ ℝ (fun p q ↦ C p u q)
      (fun p₁ p₂ q ↦ by simp) (fun c p q ↦ by simp) (fun p q₁ q₂ ↦ by simp)
      (fun c p q ↦ by simp))
  change covN.einsteinTensor (ι x) n (L u) = _
  rw [einsteinTensor_apply, hn u, mul_zero, sub_zero, hric, Finset.sum_sub_distrib, htrC, hdiv,
    momentumConstraint, sub_apply]
  ring

/-- Einstein's equation implies the constraint equations on a hypersurface with `ε = -1`, spacelike
in O'Neill's signature `(-, +, …, +)`: if `G + Λ g = κ T` on `N`, the induced metric `γ` and the
second fundamental form `B` of `ι` satisfy the constraints with energy density `ρ = T(ν, ν)` and
momentum density `j = -T(ν, dι ·)`, with `B(u, v) = -⟪D̄_u ν, dι v⟫` in O'Neill's sign. -/
lemma satisfiesConstraints (hν : IsUnitNormal ι ν (-1)) (h : IsIsometricImmersion I J ∞ ι)
    (hcovN : covN.IsPseudoLeviCivitaConnection) {Λ κ : ℝ}
    {T : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ}
    (hE : SatisfiesEinstein J N Λ κ T) :
    SatisfiesConstraints I M (covN.secondFundamentalForm ι ν) Λ κ
      (fun x ↦ T (ι x) (ν x) (ν x)) (fun x ↦ -((T (ι x) (ν x)).comp (mfderiv I J ι x))) where
  hamiltonian x := by
    let n : TangentSpace J (ι x) := ν x
    have h2 : 2 * covN.einsteinTensor (ι x) n n = _ :=
      hν.two_mul_einsteinTensor_apply_self h hcovN
        (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) x
    have hEx := hE.apply (ι x) n n
    rw [← hcovN.einsteinTensor_eq] at hEx
    have hnn : pseudoInner ℝ n n = -1 := hν.inner_self x
    have hρ : T (ι x) (ν x) (ν x) = T (ι x) n n := rfl
    rw [hamiltonianConstraint, hρ]
    rw [hnn] at hEx
    linarith
  momentum x := by
    ext u
    let n : TangentSpace J (ι x) := ν x
    have h1 : covN.einsteinTensor (ι x) n (mfderiv I J ι x u) = _ :=
      hν.einsteinTensor_apply_mfderiv h hcovN x u
    have hEx := hE.apply (ι x) n (mfderiv I J ι x u)
    rw [← hcovN.einsteinTensor_eq] at hEx
    have hn : pseudoInner ℝ n (mfderiv I J ι x u) = 0 := hν.inner_mfderivAlong x u
    rw [hn, mul_zero, add_zero] at hEx
    change _ = κ * -(T (ι x) n (mfderiv I J ι x u))
    linarith

end PseudoRiemannian.IsUnitNormal
