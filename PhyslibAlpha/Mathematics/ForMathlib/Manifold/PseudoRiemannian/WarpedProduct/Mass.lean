/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.LocallyConstant
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.Einstein

/-!
# The mass first integral on a warped product

## i. Overview

Write `r` for the warping function and `a` for the squared length of its gradient.
For a two-dimensional base and an Einstein fibre of dimension `n + 1` with Ricci tensor
`n k g`, the horizontal vacuum equations make `rⁿ (k - a - 2Λr² / ((n + 1)(n + 2))) / 2`
locally constant. The proof differentiates the squared length using metric compatibility.
It requires no static coordinates and allows zero or null gradients.

## ii. Key results

* `mvfderiv_tangherliniMass` computes the differential at any nonzero radius.
* `isLocallyConstant_tangherliniMass_iff` characterizes conservation by a first-order equation.
* `IsWarpedProduct.existsUnique_tangherlini_of_vacuum` determines the squared radial gradient
  on a connected base without any coordinate hypothesis.
* `IsWarpedProduct.isEinstein_and_existsUnique_tangherlini_of_vacuum` also derives
  the Einstein condition of the fibre.

## iii. Table of contents

- A. The integrating factor
- B. The vacuum equation

## iv. References

The normalization is the one used in `IsWarpedProduct.satisfiesEinstein_of_tangherlini`.
-/

public section

open Bundle Module NormedSpace Filter CovariantDerivative ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

/-!
## A. The integrating factor
-/

/-- The parameter `m` obtained by solving the Tangherlini lapse equation for the mass.
Here `a` is the squared length of the gradient of the radius in the base metric. -/
@[expose] noncomputable def tangherliniMass (n : ℕ) (k Λ r a : ℝ) : ℝ :=
  2⁻¹ * (r ^ n * (k - a) - 2 * Λ / ((n + 1) * (n + 2)) * r ^ (n + 2))

lemma tangherliniMass_eq_iff {n : ℕ} {k Λ r a m : ℝ} (hr : r ≠ 0) :
    tangherliniMass n k Λ r a = m ↔
      a = k - 2 * m / r ^ n - 2 * Λ * r ^ 2 / ((n + 1) * (n + 2)) := by
  have hn : (r ^ n) ≠ 0 := pow_ne_zero _ hr
  unfold tangherliniMass
  rw [pow_add]
  constructor
  · rintro rfl
    field_simp
    ring
  · rintro rfl
    field_simp
    ring

/-- Half the radial trace term expressed in terms of the mass. -/
lemma radial_trace_div_two_eq {r : ℝ} (hr : r ≠ 0) (n : ℕ) (k Λ a : ℝ) :
    (n * (k - a) / r - 2 * Λ * r / (n + 1)) / 2 =
      n * tangherliniMass n k Λ r a / r ^ (n + 1) - 2 * Λ * r / ((n + 1) * (n + 2)) := by
  simp only [tangherliniMass, pow_add, pow_one]
  field_simp
  ring

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r a : M → ℝ} {x : M}

lemma mdifferentiableAt_tangherliniMass (n : ℕ) (k Λ : ℝ)
    (hr : MDifferentiableAt I 𝓘(ℝ) r x) (ha : MDifferentiableAt I 𝓘(ℝ) a x) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ tangherliniMass n k Λ (r y) (a y)) x := by
  have hp (j : ℕ) : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ r y ^ j) x :=
    (differentiableAt_id.pow j).comp_mdifferentiableAt hr
  exact mdifferentiableAt_const.mul (((hp n).mul (mdifferentiableAt_const.sub ha)).sub
    (mdifferentiableAt_const.mul (hp (n + 2))))

/-- The factor multiplying `dr` is the right hand side of the radial trace equation. -/
lemma mvfderiv_tangherliniMass (n : ℕ) (k Λ : ℝ) (h0 : r x ≠ 0)
    (hr : MDifferentiableAt I 𝓘(ℝ) r x) (ha : MDifferentiableAt I 𝓘(ℝ) a x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ tangherliniMass n k Λ (r y) (a y)) x v =
      r x ^ n / 2 * ((n * (k - a x) / r x - 2 * Λ * r x / (n + 1)) *
        mvfderiv I r x v - mvfderiv I a x v) := by
  have hp (j : ℕ) : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ r y ^ j) x :=
    (differentiableAt_id.pow j).comp_mdifferentiableAt hr
  have hd (j : ℕ) : mvfderiv I (fun y ↦ r y ^ j) x v =
      j * r x ^ (j - 1) * mvfderiv I r x v := by
    rw [mvfderiv_comp_apply_eq_deriv_mul (g := fun s : ℝ ↦ s ^ j)
      (differentiableAt_id.pow j) hr v, deriv_pow_field]
  have hn : (n : ℝ) * r x ^ (n - 1) = n * r x ^ n / r x := by
    rw [eq_div_iff h0]
    cases n <;> simp [pow_succ, mul_assoc]
  have hsub : n + 2 - 1 = n + 1 := rfl
  let c := 2 * Λ / (((n : ℝ) + 1) * (n + 2))
  have hk := (mdifferentiableAt_const (c := k)).sub ha
  have hc := (mdifferentiableAt_const (c := c)).mul (hp (n + 2))
  have he : (fun y ↦ tangherliniMass n k Λ (r y) (a y)) =
      (fun _ ↦ (2 : ℝ)⁻¹) * ((fun y ↦ r y ^ n) * ((fun _ ↦ k) - a) -
        (fun _ ↦ c) * (fun y ↦ r y ^ (n + 2))) := rfl
  rw [he, mvfderiv_mul mdifferentiableAt_const (((hp n).mul hk).sub hc),
    mvfderiv_sub ((hp n).mul hk) hc, mvfderiv_mul (hp n) hk,
    mvfderiv_mul mdifferentiableAt_const (hp (n + 2)), mvfderiv_sub mdifferentiableAt_const ha]
  simp only [mvfderiv_const, smul_zero, zero_sub, add_zero, smul_apply, smul_eq_mul, sub_apply,
    add_apply, neg_apply, Pi.sub_apply, hd, hn, c]
  simp only [hsub, pow_add, pow_one, Nat.cast_add, Nat.cast_ofNat]
  field_simp
  ring

/-- The first integral requires differentiability only on a neighbourhood. -/
lemma eventuallyEq_tangherliniMass_iff [IsManifold I 1 M] (n : ℕ) (k Λ : ℝ)
    (h0 : r x ≠ 0) (hr : ∀ᶠ y in 𝓝 x, MDiffAt r y) (ha : ∀ᶠ y in 𝓝 x, MDiffAt a y) :
    ((fun y ↦ tangherliniMass n k Λ (r y) (a y)) =ᶠ[𝓝 x]
      fun _ ↦ tangherliniMass n k Λ (r x) (a x)) ↔
      ∀ᶠ y in 𝓝 x, ∀ v, mvfderiv I a y v =
        (n * (k - a y) / r y - 2 * Λ * r y / (n + 1)) * mvfderiv I r y v := by
  have hn := hr.self_of_nhds.continuousAt.eventually_ne h0
  constructor
  · intro h
    filter_upwards [hr, ha, hn, h.eventually_nhds] with y hy hy' hy₀ hh
    intro v
    have hc : (fun z ↦ tangherliniMass n k Λ (r z) (a z)) =ᶠ[𝓝 y]
        fun _ ↦ tangherliniMass n k Λ (r x) (a x) := hh
    have he := mvfderiv_tangherliniMass n k Λ hy₀ hy hy' v
    rw [hc.mvfderiv_eq, mvfderiv_const, zero_apply] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left
      (div_ne_zero (pow_ne_zero _ hy₀) two_ne_zero))).symm
  · intro h
    refine eventuallyEq_of_mfderiv_eq_zero (I := I) ((hr.and ha).mono fun _ hy ↦
      mdifferentiableAt_tangherliniMass n k Λ hy.1 hy.2) ?_
    filter_upwards [hr, ha, hn, h] with y hy hy' hy₀ hh
    refine mvfderiv_eq_zero_iff.mp (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [mvfderiv_tangherliniMass n k Λ hy₀ hy hy', hh v, sub_self, mul_zero, zero_apply]

/-- Local conservation is equivalent to the differential equation for `a` along `r`.
Neither a metric nor a choice of radial coordinate is required. In particular `dr` may vanish. -/
lemma isLocallyConstant_tangherliniMass_iff [IsManifold I 1 M] (n : ℕ) (k Λ : ℝ)
    (h0 : ∀ x, r x ≠ 0) (hr : MDifferentiable I 𝓘(ℝ) r) (ha : MDifferentiable I 𝓘(ℝ) a) :
    IsLocallyConstant (fun x ↦ tangherliniMass n k Λ (r x) (a x)) ↔
      ∀ (x : M) (v : TangentSpace I x), mvfderiv I a x v =
        (n * (k - a x) / r x - 2 * Λ * r x / (n + 1)) * mvfderiv I r x v := by
  rw [IsLocallyConstant.iff_eventually_eq]
  have he (y : M) := eventuallyEq_tangherliniMass_iff n k Λ (h0 y)
    (Eventually.of_forall hr) (Eventually.of_forall ha)
  exact ⟨fun h y ↦ ((he y).mp (h y)).self_of_nhds,
    fun h y ↦ (he y).mpr (Eventually.of_forall h)⟩

end

/-- For a differentiable radial profile the time equation is precisely conservation of mass. -/
lemma radial_eq_iff_deriv_tangherliniMass {r : ℝ} (hr : r ≠ 0) {a : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a r) (n : ℕ) (k Λ : ℝ) :
    r * deriv a r + n * a r = n * k - 2 * Λ / (n + 1) * r ^ 2 ↔
      deriv (fun s ↦ tangherliniMass n k Λ s (a s)) r = 0 := by
  have H := mvfderiv_tangherliniMass n k Λ (r := id) hr
    differentiableAt_id.mdifferentiableAt ha.mdifferentiableAt (1 : ℝ)
  simp only [mvfderiv_eq_fderiv, id_eq] at H
  have hm : deriv (fun s ↦ tangherliniMass n k Λ s (a s)) r =
      r ^ n / 2 * (n * (k - a r) / r - 2 * Λ * r / (n + 1) - deriv a r) := by
    simpa only [fderiv_apply_one_eq_deriv, deriv_id, mul_one] using
      (show fderiv ℝ (fun s ↦ tangherliniMass n k Λ s (a s)) r 1 =
        r ^ n / 2 * ((n * (k - a r) / r - 2 * Λ * r / (n + 1)) * fderiv ℝ id r 1 -
          fderiv ℝ a r 1) from H)
  rw [hm, mul_eq_zero, or_iff_right (div_ne_zero (pow_ne_zero _ hr) two_ne_zero)]
  field_simp
  constructor <;> intro he <;> linarith

/-- The angular equation follows by differentiating the radial equation as a germ.
Only differentiability at the point of the profile and its first derivative is needed. -/
lemma angular_eq_of_radial {r d b c : ℝ} {a : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a r) (hd : DifferentiableAt ℝ (deriv a) r)
    (h : ∀ᶠ s in 𝓝 r, s * deriv a s + d * a s = b - c * s ^ 2) :
    r * deriv (deriv a) r + (d + 1) * deriv a r = -(2 * c * r) := by
  have he : (fun s ↦ s * deriv a s + d * a s) =ᶠ[𝓝 r] fun s ↦ b - c * s ^ 2 := h
  have h₁ := ((hasDerivAt_id' r).mul hd.hasDerivAt).add (ha.hasDerivAt.const_mul d)
  have h₂ := (((hasDerivAt_id' r).pow 2).const_mul c).const_sub b
  have e := (h₁.congr_of_eventuallyEq he.symm).unique h₂
  norm_num at e
  linarith

/-- The radial equation on an open interval determines the mass uniquely as soon as the
interval is nonempty. The equation needs only the first derivative of the lapse. -/
lemma radial_eq_iff_existsUnique_tangherlini {V : Set ℝ} (hV : IsOpen V) (hc : IsConnected V)
    (h0 : ∀ r ∈ V, r ≠ 0) {a : ℝ → ℝ} (ha : DifferentiableOn ℝ a V) (n : ℕ) (k Λ : ℝ) :
    (∀ r ∈ V, r * deriv a r + n * a r = n * k - 2 * Λ / (n + 1) * r ^ 2) ↔
      ∃! m : ℝ, ∀ r ∈ V, a r = k - 2 * m / r ^ n - 2 * Λ * r ^ 2 / ((n + 1) * (n + 2)) := by
  let M := fun r ↦ tangherliniMass n k Λ r (a r)
  have hd (r : ℝ) (hr : r ∈ V) := ha.differentiableAt (hV.mem_nhds hr)
  have hM : DifferentiableOn ℝ M V := fun r hr ↦
    (mdifferentiableAt_iff_differentiableAt.mp
      (mdifferentiableAt_tangherliniMass n k Λ (r := id)
        differentiableAt_id.mdifferentiableAt (hd r hr).mdifferentiableAt)).differentiableWithinAt
  have hm (r : ℝ) (hr : r ∈ V) :=
    radial_eq_iff_deriv_tangherliniMass (h0 r hr) (hd r hr) n k Λ
  constructor
  · intro h
    obtain ⟨m, hm'⟩ := hV.exists_is_const_of_deriv_eq_zero hc.2 hM fun {r} hr ↦
      (hm r hr).mp (h r hr)
    refine ⟨m, fun r hr ↦ (tangherliniMass_eq_iff (h0 r hr)).mp (hm' r hr), ?_⟩
    intro m' hm''
    obtain ⟨r, hr⟩ := hc.1
    exact ((tangherliniMass_eq_iff (h0 r hr)).mpr (hm'' r hr)).symm.trans (hm' r hr)
  · rintro ⟨m, hm', _⟩ r hr
    have he : M =ᶠ[𝓝 r] fun _ ↦ m := Filter.eventually_of_mem (hV.mem_nhds hr) fun s hs ↦
      (tangherliniMass_eq_iff (h0 s hs)).mpr (hm' s hs)
    exact (hm r hr).mpr (he.deriv_eq.trans (deriv_const r m))

/-!
## B. The vacuum equation
-/

namespace IsWarpedProduct

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB 2 B]
  [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [T2Space F] [IsManifold IF 2 F]
  [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffVectorBundle 2 (EB × EF) (TangentSpace (IB.prod IF) : B × F → Type _) (IB.prod IF)]
  [∀ b : B, PseudoInnerProductSpace ℝ (TangentSpace IB b)]
  [∀ p : F, PseudoInnerProductSpace ℝ (TangentSpace IF p)]
  [∀ x : B × F, PseudoInnerProductSpace ℝ (TangentSpace (IB.prod IF) x)]
  [IsContMDiffPseudoRiemannianBundle IB 1 EB (TangentSpace IB : B → Type _)]
  [IsContMDiffPseudoRiemannianBundle IF 1 EF (TangentSpace IF : F → Type _)]
  [IsContMDiffPseudoRiemannianBundle (IB.prod IF) 1 (EB × EF)
    (TangentSpace (IB.prod IF) : B × F → Type _)]
  {f : B → ℝ} (hW : IsWarpedProduct IB IF F f)
  {cov : CovariantDerivative (IB.prod IF) (EB × EF) (TangentSpace (IB.prod IF) : B × F → Type _)}
  {covB : CovariantDerivative IB EB (TangentSpace IB : B → Type _)}
  {covF : CovariantDerivative IF EF (TangentSpace IF : F → Type _)}
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative covB 1]
  [ContMDiffCovariantDerivative covF 1]
  (hcov : cov.IsPseudoLeviCivitaConnection) (hcovB : covB.IsPseudoLeviCivitaConnection)
  (hcovF : covF.IsPseudoLeviCivitaConnection)

variable (covF) in
omit [IsContMDiffPseudoRiemannianBundle IF 1 EF (TangentSpace IF : F → Type _)] in
/-- Scalar curvature admits the sectional curvature normalization in every positive
dimension. In dimension one the scalar curvature vanishes. -/
lemma _root_.CovariantDerivative.scalarCurvature_eq_normalized {n : ℕ}
    (hd : finrank ℝ EF = n + 1) (q : F) :
    covF.scalarCurvature q =
      n * (covF.scalarCurvature q / (n * (n + 1))) * (finrank ℝ EF : ℝ) := by
  by_cases hn : n = 0
  · subst n
    rw [scalarCurvature_eq_zero_of_finrank_eq_one hd, Nat.cast_zero, zero_mul, zero_mul]
  rw [hd]
  push_cast
  field_simp

include hW hcov hcovB hcovF

/-- It suffices to test the vacuum equation above one fibre point with the prescribed
Ricci tensor. The base need not carry a static coordinate system. -/
lemma existsUnique_tangherlini_of_vacuum
    [IsContMDiffPseudoRiemannianBundle IB 2 EB (TangentSpace IB : B → Type _)]
    [ConnectedSpace B] {n : ℕ} {k Λ : ℝ} (hB : finrank ℝ EB = 2)
    (hd : finrank ℝ EF = n + 1) (hf : ContMDiff IB 𝓘(ℝ) 2 f)
    {q : F} (hF : covF.ricci q = (n * k) • PseudoInnerProductSpace.pseudoInnerSL)
    (h : ∀ b : B, cov.einsteinTensor (b, q) + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace (IB.prod IF) (b, q) →L[ℝ] TangentSpace (IB.prod IF) (b, q) →L[ℝ] ℝ) = 0) :
    ∃! m : ℝ, ∀ b : B, pseudoInner ℝ (gradient IB f b) (gradient IB f b) =
      k - 2 * m / f b ^ n - 2 * Λ * f b ^ 2 / ((n + 1) * (n + 2)) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty B)
  refine ⟨tangherliniMass n k Λ (f z) (pseudoInner ℝ (gradient IB f z) (gradient IB f z)),
    fun b ↦ (tangherliniMass_eq_iff (hW.ne_zero b)).mp ?_,
    fun m hm ↦ ((tangherliniMass_eq_iff (hW.ne_zero z)).mpr (hm z)).symm⟩
  have : Nontrivial EF := Module.nontrivial_of_finrank_eq_succ hd
  have ha : MDifferentiable IB 𝓘(ℝ)
      (fun x ↦ pseudoInner ℝ (gradient IB f x) (gradient IB f x)) :=
    fun x ↦ (hf x).mdifferentiableAt_gradient.pseudoInner_bundle (hf x).mdifferentiableAt_gradient
  refine ((isLocallyConstant_tangherliniMass_iff n k Λ hW.ne_zero
    (hf.mdifferentiable two_ne_zero) ha).mpr ?_).apply_eq_of_preconnectedSpace b z
  intro x v
  have he := (hW.einsteinTensor_add_smul_eq_zero_iff_of_finrank_eq_two
    hcov hcovB hcovF hB (x := (x, q)) hF (hf x) Λ).mp (h x)
  rw [hd] at he
  rw [hcovB.isPseudoMetricCompatible.mvfderiv_gradient_sq_of_hessian (hf x) he.hessian_eq,
    he.laplacian_eq]
  push_cast
  ring

omit hcov hcovB hcovF in
/-- Vacuum determines both the Einstein condition of the fibre and the first integral
on the base. The normalized scalar curvature at any one fibre point fixes `k`. In dimension
one the fibre is Ricci-flat and the quotient by zero chooses `k = 0`, absorbing the constant
term of the lapse into the mass. -/
lemma isEinstein_and_existsUnique_tangherlini_of_vacuum
    [IsContMDiffPseudoRiemannianBundle IB 2 EB (TangentSpace IB : B → Type _)]
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection (IB.prod IF) (B × F)) 1]
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IB B) 1]
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IF F) 1]
    [ConnectedSpace B] {n : ℕ} {Λ κ : ℝ} (hB : finrank ℝ EB = 2)
    (hd : finrank ℝ EF = n + 1) (hf : ContMDiff IB 𝓘(ℝ) 2 f) (q : F)
    (h : SatisfiesEinstein (IB.prod IF) (B × F) Λ κ 0) :
    let k := (pseudoLeviCivitaConnection IF F).scalarCurvature q / (n * (n + 1) : ℝ)
    IsEinstein IF F (n * k) ∧ ∃! m : ℝ, ∀ b : B,
      pseudoInner ℝ (gradient IB f b) (gradient IB f b) =
        k - 2 * m / f b ^ n - 2 * Λ * f b ^ 2 / ((n + 1) * (n + 2)) := by
  let k := (pseudoLeviCivitaConnection IF F).scalarCurvature q / (n * (n + 1) : ℝ)
  have hF : IsEinstein IF F (n * k) := by
    obtain ⟨z⟩ := (inferInstance : Nonempty B)
    have hdim : finrank ℝ (EB × EF) ≠ 2 := by rw [finrank_prod, hB, hd]; omega
    have he := hW.isEinstein_fiber (hf z) ((satisfiesEinstein_zero_iff_isEinstein hdim).mp h)
    have hd' : (finrank ℝ EF : ℝ) ≠ 0 := by rw [hd]; positivity
    have hc := mul_right_cancel₀ hd' ((he.scalarCurvature_eq q).symm.trans
      ((pseudoLeviCivitaConnection IF F).scalarCurvature_eq_normalized hd q))
    exact hc ▸ he
  refine ⟨hF, hW.existsUnique_tangherlini_of_vacuum
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) hB hd hf (hF q) ?_⟩
  exact fun b ↦ (satisfiesEinstein_zero_iff.mp h) (b, q)

end IsWarpedProduct

end PseudoRiemannian
