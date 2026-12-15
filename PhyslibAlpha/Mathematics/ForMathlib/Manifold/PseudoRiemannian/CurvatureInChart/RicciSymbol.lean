/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart.Jet

/-!
# The principal symbol of the Ricci tensor

For a symmetric form `G`, a covector `ξ` and a symmetric form `h` on `E`, `ricciSymbol G ξ h` is
the principal symbol of the Ricci tensor at the metric value `G`, in the real convention in which a
derivative contributes `ξ`: changing only the second derivatives of a metric by `ξ ⊗ ξ ⊗ h` changes
its Ricci tensor in a chart by `ricciSymbol G ξ h`. It is `½ (ξ ⊗ β + β ⊗ ξ) - ½ G⁻¹(ξ, ξ) h`,
where `β = harmonicGaugeSymbol G ξ h` is the symbol of the Bianchi operator
`h ↦ div h - ½ d (tr_G h)` and `ξ ⊗ a + a ⊗ ξ = killingSymbol ξ a` is the symbol of the Lie
derivative of the metric along a vector field. No adapted coordinates and no signature are
assumed.

## i. Overview

Off the null cone, where `G⁻¹(ξ, ξ) ≠ 0`, the kernel of the symbol is exactly the image of
`killingSymbol ξ`, the directions of infinitesimal diffeomorphisms, and its image is the kernel of
the Bianchi symbol, the principal part of the contracted Bianchi identity. On the null cone the
kernel is cut out by the Bianchi symbol. Once the Bianchi symbol vanishes (harmonic, or wave,
gauge) the symbol is the scalar wave symbol `-½ G⁻¹(ξ, ξ) h` on each component.

* `PseudoRiemannian.killingSymbol ξ a`: the symmetrized product `ξ ⊗ a + a ⊗ ξ`.
* `PseudoRiemannian.harmonicGaugeSymbol G ξ h`: the symbol of the Bianchi operator,
  `h(G⁻¹ ξ, ·) - ½ tr (G⁻¹ h) ξ`.
* `PseudoRiemannian.waveGaugeInChart g z`: the lowered contracted Christoffel vector
  `w ↦ g_{wk} g^{ij} Γ^k_{ij}` of a field of forms in a chart.
* `PseudoRiemannian.ricciSymbol G ξ h`: the principal symbol of the Ricci tensor.

## ii. Key results

* `PseudoRiemannian.ricciInChart_sub_of_rankOne_jet`, `ricciInChart_add_quadratic`: `ricciSymbol`
  is the symbol of the Ricci tensor in a chart, at every invertible symmetric metric value.
* `PseudoRiemannian.waveGaugeInChart_sub_of_rankOne_jet`: changing the first derivatives by
  `ξ ⊗ h` changes the lowered contracted Christoffel vector by the Bianchi symbol.
* `PseudoRiemannian.ricciSymbol_killingSymbol`, `ricciSymbol_eq_zero_iff`,
  `ricciSymbol_eq_zero_iff_of_null`: the kernel of the symbol, off and on the null cone.
* `PseudoRiemannian.harmonicGaugeSymbol_ricciSymbol`, `exists_ricciSymbol_eq_iff`: the
  contracted Bianchi identity for the symbol, and the image of the symbol off the null cone.
* `PseudoRiemannian.existsUnique_harmonicGaugeSymbol_sub_killingSymbol_eq_zero`,
  `ricciSymbol_sub_harmonicGauge`: off the null cone every `h` has a unique representative
  modulo `killingSymbol ξ` with vanishing Bianchi symbol, on which the symbol is scalar.

## iii. Table of contents

- A. The principal symbol of the Ricci tensor

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart.Jet`
-/

/-!
## A. The principal symbol of the Ricci tensor
-/

open ContinuousLinearMap
open scoped ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] public section

/-- The symbol `ξ ⊗ a + a ⊗ ξ` of the Lie derivative of the metric along a vector field, the
field lowered to the covector `a`. -/
noncomputable def killingSymbol (ξ a : E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ξ.smulRight a + a.smulRight ξ

variable [FiniteDimensional ℝ E]

/-- The symbol at `ξ` of the Bianchi operator `h ↦ div h - ½ d (tr_G h)`:
`h(G⁻¹ ξ, ·) - ½ tr (G⁻¹ h) ξ`. -/
noncomputable def harmonicGaugeSymbol (G : E →L[ℝ] E →L[ℝ] ℝ) (ξ : E →L[ℝ] ℝ)
    (h : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  h (G.inverse ξ) - (LinearMap.trace ℝ E (G.inverse ∘L h).toLinearMap / 2) • ξ

/-- The lowered contracted Christoffel vector `g_{wk} g^{ij} Γ^k_{ij}` of a field of forms,
evaluated on `w`. The trace contracts both input slots of the Christoffel symbols. -/
noncomputable def waveGaugeInChart (g : E → E →L[ℝ] E →L[ℝ] ℝ) (z w : E) : ℝ :=
  LinearMap.trace ℝ E ((g z).inverse ∘L
    (compL ℝ E E ℝ ((g z).flip w) ∘L christoffel g z)).toLinearMap

/-- The principal symbol of the Ricci tensor at the metric value `G` and the covector `ξ`. -/
noncomputable def ricciSymbol (G : E →L[ℝ] E →L[ℝ] ℝ) (ξ : E →L[ℝ] ℝ)
    (h : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • (killingSymbol ξ (harmonicGaugeSymbol G ξ h) - ξ (G.inverse ξ) • h)

end

public section

lemma killingSymbol_apply (ξ a : E →L[ℝ] ℝ) (v w : E) :
    killingSymbol ξ a v w = ξ v * a w + a v * ξ w := rfl

/-- At a nonzero covector, lowering an infinitesimal displacement loses no information. -/
lemma killingSymbol_eq_zero_iff {ξ : E →L[ℝ] ℝ} (hξ : ξ ≠ 0) (a : E →L[ℝ] ℝ) :
    killingSymbol ξ a = 0 ↔ a = 0 := by
  refine ⟨fun he ↦ ?_, fun ha ↦ by ext v w; simp [killingSymbol_apply, ha]⟩
  obtain ⟨v, hv⟩ : ∃ v, ξ v ≠ 0 := by
    by_contra! h
    exact hξ (ContinuousLinearMap.ext h)
  have hk (x y : E) := congrArg (fun k : E →L[ℝ] E →L[ℝ] ℝ ↦ k x y) he
  have hvv := hk v v
  simp only [killingSymbol_apply, zero_apply] at hvv
  have ha : a v = 0 := (mul_eq_zero.mp (show ξ v * a v = 0 by linarith)).resolve_left hv
  ext w
  simpa only [killingSymbol_apply, zero_apply, ha, zero_mul, add_zero, mul_eq_zero,
    or_iff_right hv] using hk v w

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The inverse of a symmetric form pairs covectors symmetrically. -/
lemma apply_inverse_comm {G : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ x y, G x y = G y x)
    (ξ a : E →L[ℝ] ℝ) : ξ (G.inverse a) = a (G.inverse ξ) := by
  by_cases hG : G.IsInvertible
  · simpa only [hG.self_apply_inverse] using hs (G.inverse ξ) (G.inverse a)
  · simp [inverse_of_not_isInvertible hG]

/-- The metric trace of a symmetrized product is twice the inverse metric pairing. -/
lemma trace_inverse_killingSymbol {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hs : ∀ x y, G x y = G y x) (η a : E →L[ℝ] ℝ) :
    LinearMap.trace ℝ E (G.inverse ∘L killingSymbol η a).toLinearMap = 2 * a (G.inverse η) := by
  have hA : (G.inverse ∘L killingSymbol η a).toLinearMap =
      η.toLinearMap.smulRight (G.inverse a) + a.toLinearMap.smulRight (G.inverse η) := by
    ext u
    simp [killingSymbol]
  rw [hA, map_add, LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  simp only [coe_coe, apply_inverse_comm hs η a, two_mul]

/-- The harmonic symbol on a symmetrized product of two arbitrary covectors. -/
lemma harmonicGaugeSymbol_killingSymbol_left {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hs : ∀ x y, G x y = G y x) (ξ η a : E →L[ℝ] ℝ) :
    harmonicGaugeSymbol G ξ (killingSymbol η a) =
      η (G.inverse ξ) • a + a (G.inverse ξ) • η - a (G.inverse η) • ξ := by
  ext u
  simp only [harmonicGaugeSymbol, sub_apply, smul_apply, smul_eq_mul, killingSymbol_apply,
    trace_inverse_killingSymbol hs, add_apply]
  ring

/-- Changing only the first derivatives of the metric by `ξ ⊗ h` changes the lowered contracted
Christoffel vector by the Bianchi symbol. No second derivatives or symmetry of `h` are
required. -/
lemma waveGaugeInChart_sub_of_rankOne_jet {g₁ g₂ : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hinv : (g₁ z).IsInvertible) (hs : ∀ u v, g₁ z u v = g₁ z v u) (h0 : g₁ z = g₂ z)
    (ξ : E →L[ℝ] ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ)
    (h1 : ∀ u v w, fderiv ℝ g₁ z u v w - fderiv ℝ g₂ z u v w = ξ u * h v w) (w : E) :
    waveGaugeInChart g₁ z w - waveGaugeInChart g₂ z w = harmonicGaugeSymbol (g₁ z) ξ h w := by
  let C (g : E → E →L[ℝ] E →L[ℝ] ℝ) := compL ℝ E E ℝ ((g z).flip w) ∘L christoffel g z
  have hC (u v : E) : C g₁ u v - C g₂ u v =
      (killingSymbol ξ (h.flip w) u v - ξ w * h u v) / 2 := by
    simp only [C, comp_apply, compL_apply, flip_apply, apply_christoffel hinv,
      apply_christoffel (h0 ▸ hinv : (g₂ z).IsInvertible), killingSymbol_apply]
    linarith [h1 u v w, h1 v u w, h1 w u v]
  have hL : ((g₁ z).inverse ∘L C g₁).toLinearMap - ((g₂ z).inverse ∘L C g₂).toLinearMap =
      (2 : ℝ)⁻¹ • (((g₁ z).inverse ∘L killingSymbol ξ (h.flip w)).toLinearMap -
        ξ w • ((g₁ z).inverse ∘L h).toLinearMap) := by
    ext u
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, coe_coe, comp_apply, ← h0]
    rw [← map_sub, ← map_smul, ← map_sub, ← map_smul]
    congr 1
    ext v
    simp only [sub_apply, smul_apply, smul_eq_mul]
    linarith [hC u v]
  change LinearMap.trace ℝ E _ - LinearMap.trace ℝ E _ = _
  rw [← map_sub, hL, map_smul, map_sub, map_smul, trace_inverse_killingSymbol hs]
  simp only [harmonicGaugeSymbol, sub_apply, smul_apply, flip_apply, smul_eq_mul]
  ring

/-- On a symmetrized product `killingSymbol ξ a`, the Bianchi symbol is `G⁻¹(ξ, ξ) a`. -/
lemma harmonicGaugeSymbol_killingSymbol {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hs : ∀ x y, G x y = G y x) (ξ a : E →L[ℝ] ℝ) :
    harmonicGaugeSymbol G ξ (killingSymbol ξ a) = ξ (G.inverse ξ) • a := by
  rw [harmonicGaugeSymbol_killingSymbol_left hs]
  ext v
  simp only [sub_apply, add_apply]
  abel

omit [FiniteDimensional ℝ E] in
/-- The Bianchi symbol is additive in the variation of the metric. -/
lemma harmonicGaugeSymbol_sub (G : E →L[ℝ] E →L[ℝ] ℝ) (ξ : E →L[ℝ] ℝ)
    (h k : E →L[ℝ] E →L[ℝ] ℝ) :
    harmonicGaugeSymbol G ξ (h - k) = harmonicGaugeSymbol G ξ h - harmonicGaugeSymbol G ξ k := by
  have he : (G.inverse ∘L (h - k)).toLinearMap =
      (G.inverse ∘L h).toLinearMap - (G.inverse ∘L k).toLinearMap := by ext v; simp
  ext v
  simp only [harmonicGaugeSymbol, he, map_sub, sub_apply, smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
lemma harmonicGaugeSymbol_smul (G : E →L[ℝ] E →L[ℝ] ℝ) (ξ : E →L[ℝ] ℝ)
    (c : ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ) :
    harmonicGaugeSymbol G ξ (c • h) = c • harmonicGaugeSymbol G ξ h := by
  have he : (G.inverse ∘L (c • h)).toLinearMap = c • (G.inverse ∘L h).toLinearMap := by
    ext u
    simp
  ext u
  simp only [harmonicGaugeSymbol, he, map_smul, sub_apply, smul_apply, smul_eq_mul]
  ring

/-- Off the null cone, every `h` has a unique representative modulo `killingSymbol ξ` with
vanishing Bianchi symbol, obtained by subtracting `killingSymbol ξ a` with
`a = harmonicGaugeSymbol G ξ h / G⁻¹(ξ, ξ)`. -/
lemma existsUnique_harmonicGaugeSymbol_sub_killingSymbol_eq_zero
    {G : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ x y, G x y = G y x)
    {ξ : E →L[ℝ] ℝ} (hq : ξ (G.inverse ξ) ≠ 0) (h : E →L[ℝ] E →L[ℝ] ℝ) :
    ∃! a : E →L[ℝ] ℝ, harmonicGaugeSymbol G ξ (h - killingSymbol ξ a) = 0 := by
  simp_rw [harmonicGaugeSymbol_sub, harmonicGaugeSymbol_killingSymbol hs, sub_eq_zero]
  refine ⟨(ξ (G.inverse ξ))⁻¹ • harmonicGaugeSymbol G ξ h, by simp [smul_smul, hq], ?_⟩
  intro a ha
  rw [ha, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- On the null cone, the Bianchi symbol is invariant under adding any `killingSymbol ξ a`. -/
lemma harmonicGaugeSymbol_sub_killingSymbol_of_null {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hs : ∀ x y, G x y = G y x) {ξ : E →L[ℝ] ℝ}
    (hq : ξ (G.inverse ξ) = 0) (h : E →L[ℝ] E →L[ℝ] ℝ) (a : E →L[ℝ] ℝ) :
    harmonicGaugeSymbol G ξ (h - killingSymbol ξ a) = harmonicGaugeSymbol G ξ h := by
  rw [harmonicGaugeSymbol_sub, harmonicGaugeSymbol_killingSymbol hs, hq, zero_smul, sub_zero]

omit [FiniteDimensional ℝ E] in
/-- At a null covector, the kernel of the Ricci symbol is the kernel of the Bianchi symbol. -/
lemma ricciSymbol_eq_zero_iff_of_null {G : E →L[ℝ] E →L[ℝ] ℝ}
    {ξ : E →L[ℝ] ℝ} (hq : ξ (G.inverse ξ) = 0) (h : E →L[ℝ] E →L[ℝ] ℝ) :
    ricciSymbol G ξ h = 0 ↔ harmonicGaugeSymbol G ξ h = 0 := by
  by_cases hξ : ξ = 0
  · subst ξ
    have hB : harmonicGaugeSymbol G 0 h = 0 := by ext v; simp [harmonicGaugeSymbol]
    simp only [hB, iff_true]
    ext u v
    simp [ricciSymbol, hB, killingSymbol_apply, smul_apply]
  rw [← killingSymbol_eq_zero_iff hξ (harmonicGaugeSymbol G ξ h)]
  constructor <;> intro he <;> ext v w
  · have hv := congrArg (fun b : E →L[ℝ] E →L[ℝ] ℝ ↦ b v w) he
    simpa [ricciSymbol, hq, smul_apply] using hv
  · simp [ricciSymbol, he, hq, smul_apply]

omit [FiniteDimensional ℝ E] in
/-- Removing the Bianchi term leaves the scalar wave symbol `-½ G⁻¹(ξ, ξ) h`. -/
lemma ricciSymbol_sub_harmonicGauge (G : E →L[ℝ] E →L[ℝ] ℝ)
    (ξ : E →L[ℝ] ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ) :
    ricciSymbol G ξ h - (2 : ℝ)⁻¹ • killingSymbol ξ (harmonicGaugeSymbol G ξ h) =
      (-(ξ (G.inverse ξ)) / 2) • h := by
  unfold ricciSymbol
  module

/-- The directions of infinitesimal diffeomorphisms are in the kernel of the Ricci symbol at
every covector. -/
lemma ricciSymbol_killingSymbol {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hs : ∀ x y, G x y = G y x) (ξ a : E →L[ℝ] ℝ) :
    ricciSymbol G ξ (killingSymbol ξ a) = 0 := by
  ext v w
  simp only [ricciSymbol, harmonicGaugeSymbol_killingSymbol hs, smul_apply, sub_apply,
    smul_eq_mul, killingSymbol_apply, zero_apply]
  ring

/-- Away from the null cone, the directions of infinitesimal diffeomorphisms exhaust the
kernel of the Ricci symbol. -/
lemma ricciSymbol_eq_zero_iff {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hs : ∀ x y, G x y = G y x) {ξ : E →L[ℝ] ℝ} (hq : ξ (G.inverse ξ) ≠ 0)
    (h : E →L[ℝ] E →L[ℝ] ℝ) :
    ricciSymbol G ξ h = 0 ↔ ∃ a, h = killingSymbol ξ a := by
  refine ⟨fun he ↦ ⟨(ξ (G.inverse ξ))⁻¹ • harmonicGaugeSymbol G ξ h, ?_⟩, ?_⟩
  · ext v w
    have hv := congrArg (fun k : E →L[ℝ] E →L[ℝ] ℝ ↦ k v w) he
    simp only [ricciSymbol, smul_apply, sub_apply, smul_eq_mul, killingSymbol_apply,
      zero_apply] at hv ⊢
    field_simp [hq]
    linarith
  · rintro ⟨a, rfl⟩
    exact ricciSymbol_killingSymbol hs ξ a

/-- The contracted Bianchi identity for the symbol: the Bianchi symbol kills the image of the
Ricci symbol. -/
lemma harmonicGaugeSymbol_ricciSymbol {G : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ u v, G u v = G v u)
    (ξ : E →L[ℝ] ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ) :
    harmonicGaugeSymbol G ξ (ricciSymbol G ξ h) = 0 := by
  rw [ricciSymbol, harmonicGaugeSymbol_smul, harmonicGaugeSymbol_sub,
    harmonicGaugeSymbol_killingSymbol hs, harmonicGaugeSymbol_smul]
  ext u
  simp

/-- Away from the null cone, the image of the Ricci symbol is the kernel of the Bianchi symbol;
`-2 f / G⁻¹(ξ, ξ)` is a preimage of such an `f`. -/
lemma exists_ricciSymbol_eq_iff {G : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ u v, G u v = G v u)
    {ξ : E →L[ℝ] ℝ} (hq : ξ (G.inverse ξ) ≠ 0) (f : E →L[ℝ] E →L[ℝ] ℝ) :
    (∃ h, ricciSymbol G ξ h = f) ↔ harmonicGaugeSymbol G ξ f = 0 := by
  refine ⟨?_, fun hf ↦ ⟨(-2 / ξ (G.inverse ξ)) • f, ?_⟩⟩
  · rintro ⟨h, rfl⟩
    exact harmonicGaugeSymbol_ricciSymbol hs ξ h
  · ext u v
    simp only [ricciSymbol, harmonicGaugeSymbol_smul, hf, killingSymbol_apply, smul_apply,
      zero_apply, smul_eq_mul, sub_apply]
    field_simp [hq]
    ring

/-- If only the Hessian changes, by `ξ ⊗ ξ ⊗ h`, the chart Ricci tensor changes by
exactly its principal symbol. All contributions involving the common first jet cancel. -/
lemma ricciInChart_sub_of_rankOne_jet {g₁ g₂ : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hc₁ : ContDiffAt ℝ 2 g₁ z) (hc₂ : ContDiffAt ℝ 2 g₂ z)
    (hinv : (g₁ z).IsInvertible) (hs : ∀ x y, g₁ z x y = g₁ z y x)
    (h0 : g₁ z = g₂ z) (h1 : fderiv ℝ g₁ z = fderiv ℝ g₂ z)
    (ξ : E →L[ℝ] ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ) (hh : ∀ v w, h v w = h w v)
    (h2 : ∀ u v a b, fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ g₁ y' a b) y v) z u -
      fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ g₂ y' a b) y v) z u = ξ u * ξ v * h a b) :
    ricciInChart g₁ z - ricciInChart g₂ z = ricciSymbol (g₁ z) ξ h := by
  let A := (g₁ z).inverse ∘L h
  let X := (g₁ z).inverse ξ
  have hinv₂ := h0 ▸ hinv
  have hΓ : christoffel g₁ z = christoffel g₂ z := by
    ext u v
    rw [christoffel_apply, christoffel_apply, h0, h1]
  have hD (u v w : E) : fderiv ℝ (christoffel g₁) z u v w -
      fderiv ℝ (christoffel g₂) z u v w =
      (ξ u / 2) • (ξ v • A w + ξ w • A v - h v w • X) := by
    rw [fderiv_christoffel_apply ((contDiffAt_christoffel hc₁ hinv).differentiableAt one_ne_zero),
      fderiv_christoffel_apply ((contDiffAt_christoffel hc₂ hinv₂).differentiableAt one_ne_zero)]
    apply hinv.injective
    ext c
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, map_add, add_apply, A, X,
      comp_apply, hinv.self_apply_inverse]
    rw [apply_fderiv_christoffel_apply hc₁ hinv, h0, apply_fderiv_christoffel_apply hc₂ hinv₂,
      h1, hΓ]
    linarith [h2 u v w c, h2 u w v c, h2 u c v w]
  ext v w
  have hR : (2 : ℝ) • (riemannInChartLM g₁ z v w - riemannInChartLM g₂ z v w) =
      ξ w • (ξ.toLinearMap.smulRight (A v) - ξ v • A.toLinearMap) -
        h v w • ξ.toLinearMap.smulRight X + ξ v • (h.flip w).toLinearMap.smulRight X := by
    ext u
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, coe_coe, flip_apply]
    simp only [riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk, hΓ]
    calc (2 : ℝ) • _ = (2 : ℝ) • ((fderiv ℝ (christoffel g₁) z u v w -
          fderiv ℝ (christoffel g₂) z u v w) - (fderiv ℝ (christoffel g₁) z v u w -
          fderiv ℝ (christoffel g₂) z v u w)) := by congr 1; abel
      _ = _ := by rw [hD, hD]; module
  have ht := congrArg (LinearMap.trace ℝ E) hR
  simp only [map_smul, map_sub, map_add, LinearMap.trace_smulRight, coe_coe, flip_apply,
    smul_eq_mul] at ht
  have hAv : ξ (A v) = h X v := (apply_inverse_comm hs ξ (h v)).trans (hh v X)
  simp only [sub_apply, ricciInChart_apply, ricciSymbol, harmonicGaugeSymbol, smul_apply,
    smul_eq_mul, sub_apply, killingSymbol_apply]
  dsimp only [A, X] at ht hAv
  rw [hAv] at ht
  linarith

/-- Every rank-one change of second jet is realized by a quadratic variation of an arbitrary
background. Thus the formula computes the symbol of the nonlinear chart operator at every
invertible symmetric metric value, including points where its Christoffel symbols are nonzero. -/
lemma ricciInChart_add_quadratic {g : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hc : ContDiffAt ℝ 2 g z) (hinv : (g z).IsInvertible) (hs : ∀ v w, g z v w = g z w v)
    (ξ : E →L[ℝ] ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ) (hh : ∀ v w, h v w = h w v) :
    ricciInChart (fun y ↦ g y + (ξ (y - z) ^ 2 / 2) • h) z =
      ricciInChart g z + ricciSymbol (g z) ξ h := by
  let p := fun y ↦ ξ (y - z)
  have hp (y : E) : HasFDerivAt p ξ y := by
    simpa only [p, map_sub] using (ξ.hasFDerivAt (x := y)).sub_const (ξ z)
  have hp' : ContDiff ℝ 2 p := ξ.contDiff.comp (contDiff_id.sub contDiff_const)
  have hq (y : E) : HasFDerivAt (fun y ↦ p y ^ 2 / 2) (p y • ξ) y := by
    convert (((hp y).mul (hp y)).mul_const (2 : ℝ)⁻¹) using 1
    · ext t; simp [sq, div_eq_mul_inv]
    · ext v; simp; ring
  have hpert : ContDiff ℝ 2 (fun y ↦ (p y ^ 2 / 2) • h) := by
    refine contDiff_clm_apply_iff.mpr fun a ↦ contDiff_clm_apply_iff.mpr fun b ↦ ?_
    exact ((hp'.pow 2).div_const 2).mul contDiff_const
  have hpc := hc.add hpert.contDiffAt
  have h0 : g z + (p z ^ 2 / 2) • h = g z := by ext a b; simp [p, smul_apply]
  have h1 : fderiv ℝ (fun y ↦ g y + (p y ^ 2 / 2) • h) z = fderiv ℝ g z := by
    ext u a b
    rw [fderiv_apply₂ (hpc.differentiableAt (by norm_num)), fderiv_apply₂ (hc.differentiableAt (by
        norm_num))]
    have hd := (contDiffAt_apply_apply hc a b).differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
    change fderiv ℝ (fun y ↦ g y a b + p y ^ 2 / 2 * h a b) z u = _
    rw [(hd.hasFDerivAt.fun_add ((hq z).mul_const (h a b))).fderiv]
    simp [p]
  have h2 (u v a b : E) : fderiv ℝ (fun y ↦ fderiv ℝ
        (fun y' ↦ (g y' + (p y' ^ 2 / 2) • h) a b) y v) z u -
      fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ g y' a b) y v) z u = ξ u * ξ v * h a b := by
    have he : (fun y ↦ fderiv ℝ (fun y' ↦ (g y' + (p y' ^ 2 / 2) • h) a b) y v) =ᶠ[𝓝 z]
        fun y ↦ fderiv ℝ (fun y' ↦ g y' a b) y v + p y * (ξ v * h a b) := by
      filter_upwards [hc.eventually (by simp)] with y hy
      have hd := (contDiffAt_apply_apply hy a b).differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
      have hf := (hd.hasFDerivAt.fun_add ((hq y).mul_const (h a b))).fderiv
      change fderiv ℝ (fun y' ↦ g y' a b + p y' ^ 2 / 2 * h a b) y v = _
      rw [hf]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [he.fderiv_eq, ((differentiableAt_fderiv_apply_apply hc a b v).hasFDerivAt.fun_add
      ((hp z).mul_const (ξ v * h a b))).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have he := ricciInChart_sub_of_rankOne_jet hpc hc (h0.symm ▸ hinv) (h0.symm ▸ hs) h0 h1 ξ h hh h2
  rw [h0] at he
  ext a b
  have hv := congrArg (fun k : E →L[ℝ] E →L[ℝ] ℝ ↦ k a b) he
  simp only [sub_apply, add_apply] at hv ⊢
  linarith

end

end PseudoRiemannian
