/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import BeurlingKatoRevisited.DunfordTwoPointBridge

/-!
# Holomorphic extension of sectorial `C₀`-semigroups

Let `T(t) = e^{-tA}` be a bounded `C₀`-semigroup on a complex Banach space `X` whose negative
generator `A` is sectorial of angle `θ` (`IsSectorial`, `0 ∈ σ(A)` allowed), and fix
`θ < ψ < π/2`. For `z` in the open sector `holSector ψ = {z ≠ 0, |arg z| < π/2 - ψ}` put
`S(z) = (1 + A)⁻¹ + (2πi)⁻¹ ∫_{∂Σ_ψ} (e^{-zλ} - (1 + λ)⁻¹) (λ - A)⁻¹ dλ` (`holExt`).

## Results

* `integrable_lineFun_holKernel` (a): both ray integrals converge. On the rays `arg λ = ±ψ`,
  `Re (zλ) ≥ cos (|arg z| + ψ) |z| |λ| > 0` (`re_mul_line_ge`).
* `holExt_ofReal` (b): `S(t) = T(t)` for real `t > 0` (from `IsSectorial.operator_sub_Jop_eq`).
* `differentiableOn_holExt` (c): `S` is holomorphic on the open sector (differentiation under the
  integral sign, dominated by `e^x e^{-a e^x}` in logarithmic coordinates on a neighbourhood
  inside a closed subsector).
* `exists_norm_holExt_le` (d): `S` is bounded on every closed subsector `|arg z| ≤ β`,
  `β < π/2 - ψ`. The proof writes `S(z) = (1 + |z| A)⁻¹ + (2πi)⁻¹ ∫_{∂Σ_ψ} (e^{-zλ} -
  (1 + |z|λ)⁻¹) (λ - A)⁻¹ dλ` (`holExt_eq`, resolvent contour identity) and bounds the last
  integral independently of `|z|` (`integrable_lineFun_scaledKernel`: the substitution
  `x ↦ x + log |z|` in logarithmic coordinates).
* `holExt_add` (e): `S(z₁ + z₂) = S(z₁) S(z₂)` on the open sector, by the identity theorem
  (the sector is open, convex and closed under addition: `mem_holSector_iff`).
* `sectorial_generates_holomorphic_semigroup`: the conjunction of (a)–(e); thus `T` extends to
  a holomorphic semigroup on the sector of half-angle `π/2 - ψ`, bounded on closed subsectors.
-/

namespace BeurlingKatoRevisited.HolomorphicExtension

noncomputable section

open Complex Set MeasureTheory Filter Topology Metric
open BeurlingKatoRevisited.DunfordTwoPointBridge BeurlingKatoRevisited.TwoPointCauchyNecessity
open BeurlingKatoRevisited.ComplexC0Semigroup

/-! ## Scalar kernels and estimates -/

section Scalar

/-- The open sector `{z ≠ 0, |arg z| < π/2 - ψ}`. -/
def holSector (ψ : ℝ) : Set ℂ := {z | z ≠ 0 ∧ |arg z| < Real.pi / 2 - ψ}

/-- The kernel `e^{-zλ} - (1 + λ)⁻¹`. -/
def holKernel (z l : ℂ) : ℂ := exp (-(z * l)) - 1 / (1 + l)

/-- The scale-adapted kernel `e^{-zλ} - (1 + |z| λ)⁻¹`. -/
def scaledKernel (z l : ℂ) : ℂ := exp (-(z * l)) - 1 / (1 + ((‖z‖ : ℝ) : ℂ) * l)

/-- Splitting `holKernel` into the scale-adapted kernel and a resolvent-type difference. -/
lemma holKernel_eq (z l : ℂ) : holKernel z l = scaledKernel z l +
    (1 / (1 + ((‖z‖ : ℝ) : ℂ) * l) - 1 / (1 + ((1 : ℝ) : ℂ) * l)) := by
  simp only [holKernel, scaledKernel, ofReal_one, one_mul]
  ring

/-- On the ray of angle `φ = ±ψ`, `Re (z e^{x + iφ}) ≥ cos (β + ψ) |z| e^x` whenever
`|arg z| ≤ β` and `β + ψ ≤ π`. -/
lemma re_mul_line_ge {ψ β φ : ℝ} (hψ : 0 ≤ ψ) (hφ : φ = ψ ∨ φ = -ψ) {z : ℂ}
    (hz : |arg z| ≤ β) (hβ : β + ψ ≤ Real.pi) (x : ℝ) :
    Real.cos (β + ψ) * (‖z‖ * Real.exp x) ≤ (z * exp (x + φ * I)).re := by
  have e : z * exp (x + φ * I) =
      ((‖z‖ * Real.exp x : ℝ) : ℂ) * exp (((arg z + φ : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
    rw [exp_add, ofReal_mul, ofReal_exp, ofReal_add]
    rw [show ((arg z : ℂ) + φ) * I = arg z * I + φ * I by ring, exp_add]
    ring
  rw [e, re_ofReal_mul, exp_ofReal_mul_I_re, mul_comm (Real.cos _)]
  have hφa : |φ| = ψ := by rcases hφ with rfl | rfl <;> simp [abs_of_nonneg hψ]
  have h1 : |arg z + φ| ≤ β + ψ := (abs_add_le _ _).trans (by rw [hφa]; linarith)
  have h2 : Real.cos (β + ψ) ≤ Real.cos (arg z + φ) := by
    rw [← Real.cos_abs (arg z + φ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hβ h1
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Pointwise bound `|e^{-u} - (1 + w)⁻¹| ≤ (2 + c^{-1/2}) e^{-|x|/2}` when
`|u| = |w| = e^x`, `Re u ≥ c e^x` and `Re w ≥ 0`. -/
lemma norm_exp_neg_sub_inv_le {c : ℝ} (hc : 0 < c) {x : ℝ} {u w : ℂ} (hu : ‖u‖ = Real.exp x)
    (hure : c * Real.exp x ≤ u.re) (hw : ‖w‖ = Real.exp x) (hwre : 0 ≤ w.re) :
    ‖exp (-u) - 1 / (1 + w)‖ ≤ (2 + (√c)⁻¹) * Real.exp (-|x| / 2) := by
  have h1 : 1 ≤ ‖1 + w‖ := one_le_norm_one_add hwre
  have h2 : ‖w‖ ≤ ‖1 + w‖ := norm_le_norm_one_add hwre
  have hK : 0 ≤ (√c)⁻¹ := by positivity
  have hex := Real.exp_pos x
  rcases le_total x 0 with hx | hx
  · have habs : -|x| / 2 = x / 2 := by rw [abs_of_nonpos hx]; ring
    rw [habs]
    have e1 : ‖exp (-u) - 1‖ ≤ Real.exp x :=
      (norm_exp_neg_sub_one_le (le_trans (by positivity) hure)).trans hu.le
    have hne : 1 + w ≠ 0 := norm_pos_iff.mp (by linarith)
    have e2 : ‖1 - 1 / (1 + w)‖ ≤ Real.exp x := by
      have : (1 : ℂ) - 1 / (1 + w) = w / (1 + w) := by field_simp; ring
      rw [this, norm_div, hw, div_le_iff₀ (by linarith)]
      nlinarith
    have hx2 : Real.exp x ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr (by linarith)
    calc ‖exp (-u) - 1 / (1 + w)‖ = ‖(exp (-u) - 1) + (1 - 1 / (1 + w))‖ := by ring_nf
      _ ≤ Real.exp x + Real.exp x := (norm_add_le _ _).trans (add_le_add e1 e2)
      _ ≤ 2 * Real.exp (x / 2) := by linarith
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith
  · have habs : -|x| / 2 = -(x / 2) := by rw [abs_of_nonneg hx]; ring
    rw [habs]
    have hy : 0 < c * Real.exp x := by positivity
    have e1 : ‖exp (-u)‖ ≤ (√c)⁻¹ * Real.exp (-(x / 2)) := by
      rw [norm_exp, neg_re]
      calc Real.exp (-u.re) ≤ Real.exp (-(c * Real.exp x)) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ (√(c * Real.exp x))⁻¹ := exp_neg_le_inv_sqrt hy
        _ = _ := by rw [Real.sqrt_mul hc.le, sqrt_exp, mul_inv, Real.exp_neg]
    have e2 : ‖1 / (1 + w)‖ ≤ Real.exp (-(x / 2)) := by
      rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
      have hx2 : 1 ≤ Real.exp (-(x / 2)) * Real.exp x := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      calc (1 : ℝ) ≤ Real.exp (-(x / 2)) * Real.exp x := hx2
        _ ≤ Real.exp (-(x / 2)) * ‖1 + w‖ := by
            gcongr; rw [← hw]; exact h2
    calc ‖exp (-u) - 1 / (1 + w)‖ ≤ ‖exp (-u)‖ + ‖1 / (1 + w)‖ := norm_sub_le _ _
      _ ≤ (√c)⁻¹ * Real.exp (-(x / 2)) + Real.exp (-(x / 2)) := add_le_add e1 e2
      _ ≤ _ := by
          have := Real.exp_pos (-(x / 2))
          nlinarith

/-- Pointwise bound of the scale-adapted kernel along a boundary ray:
`|e^{-zλ} - (1 + |z|λ)⁻¹| ≤ (2 + cos (β + ψ)^{-1/2}) e^{-|x + log |z||/2}` for `λ = e^{x + iφ}`. -/
lemma norm_scaledKernel_le {ψ β φ : ℝ} (hψ : 0 ≤ ψ) (hφ : φ = ψ ∨ φ = -ψ)
    (hc : 0 < Real.cos (β + ψ)) (hβ : β + ψ ≤ Real.pi) {z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| ≤ β) (hcφ : 0 ≤ Real.cos φ) (x : ℝ) :
    ‖scaledKernel z (exp (x + φ * I))‖ ≤
      (2 + (√(Real.cos (β + ψ)))⁻¹) * Real.exp (-|x + Real.log ‖z‖| / 2) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hnorm : ‖z‖ * Real.exp x = Real.exp (x + Real.log ‖z‖) := by
    rw [Real.exp_add, Real.exp_log hn, mul_comm]
  refine norm_exp_neg_sub_inv_le hc ?_ ?_ ?_ ?_
  · rw [norm_mul, norm_exp_line, hnorm]
  · rw [← hnorm]; exact re_mul_line_ge hψ hφ hz hβ x
  · rw [norm_mul, norm_exp_line, Complex.norm_real, Real.norm_of_nonneg hn.le, hnorm]
  · rw [re_ofReal_mul, exp_line_re]; positivity

end Scalar

/-! ## The extended operator family -/

section Operator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {D : Submodule ℂ X} {A : D →ₗ[ℂ] X} {θ Msec ψ : ℝ}

variable (A ψ) in
/-- The candidate holomorphic extension
`S(z) = (1 + A)⁻¹ + (2πi)⁻¹ ∫_{∂Σ_ψ} (e^{-zλ} - (1 + λ)⁻¹) (λ - A)⁻¹ dλ`. -/
def holExt (z : ℂ) : X →L[ℂ] X := Jop A 1 + sectorBoundaryIntegral ψ (holKernel z) (res A)

omit [CompleteSpace X] in
/-- The sector-boundary integral in logarithmic coordinates. -/
lemma sectorBoundaryIntegral_eq_lineFun (f : ℂ → ℂ) (R : ℂ → X →L[ℂ] X) :
    sectorBoundaryIntegral ψ f R = (2 * (Real.pi : ℂ) * I)⁻¹ •
      ((∫ x, lineFun (-ψ) (fun l => f l • R l) x) - ∫ x, lineFun ψ (fun l => f l • R l) x) := by
  rw [sectorBoundaryIntegral, rayIntegral_eq_integral_lineFun, rayIntegral_eq_integral_lineFun]

/-- `0 < cos φ` on the boundary rays `φ = ±ψ`, `0 < ψ < π/2`. -/
lemma cos_pos_of_ray (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) {φ : ℝ} (hφ : φ = ψ ∨ φ = -ψ) :
    0 < Real.cos φ := by
  rw [cos_eq_of_eq_or_eq_neg hφ]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ⟩

omit [CompleteSpace X] in
/-- **Scale-free ray estimate.** Along a boundary ray, `(e^{-zλ} - (1 + |z|λ)⁻¹) (λ - A)⁻¹` is
integrable and its integral is bounded independently of `|z|`, uniformly for `|arg z| ≤ β`. -/
theorem integrable_lineFun_scaledKernel (hA : IsSectorial A θ Msec) (hθ : 0 ≤ θ)
    (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2) {φ : ℝ} (hφ : φ = ψ ∨ φ = -ψ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : β + ψ < Real.pi / 2) {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| ≤ β) :
    Integrable (lineFun φ (fun l => scaledKernel z l • res A l)) ∧
      ‖∫ x, lineFun φ (fun l => scaledKernel z l • res A l) x‖ ≤
        Msec * ((2 + (√(Real.cos (β + ψ)))⁻¹) * ∫ x : ℝ, Real.exp (-|x| / 2)) := by
  have hψ0 : 0 < ψ := hθ.trans_lt hθψ
  have hψπ : ψ < Real.pi := by linarith [Real.pi_pos]
  have hθπ : θ ≤ Real.pi := by linarith
  have hM := hA.nonneg hθπ
  have hc : 0 < Real.cos (β + ψ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ⟩
  have hcφ := cos_pos_of_ray hψ0 hψ hφ
  have hS := line_mem_negSec hθψ hψ0 hψπ hφ
  set K := 2 + (√(Real.cos (β + ψ)))⁻¹
  set a := Real.log ‖z‖
  have hbound : ∀ x, ‖lineFun φ (fun l => scaledKernel z l • res A l) x‖ ≤
      Msec * (K * Real.exp (-|x + a| / 2)) := fun x =>
    (hA.norm_lineFun_le (scaledKernel z) (hS x)).trans (mul_le_mul_of_nonneg_left
      (norm_scaledKernel_le hψ0.le hφ hc (by linarith) hz0 hz hcφ.le x) hM)
  have hbI : Integrable (fun x : ℝ => Msec * (K * Real.exp (-|x + a| / 2))) :=
    ((integrable_exp_neg_abs_half.comp_add_right a).const_mul K).const_mul Msec
  have hRc := hA.continuous_res_line hθψ hψ0 hψπ hφ
  have hk := continuous_one_div_line (norm_nonneg z) hcφ.le
  have hcont : Continuous (lineFun φ (fun l => scaledKernel z l • res A l)) := by
    unfold lineFun scaledKernel
    fun_prop
  refine ⟨hbI.mono' hcont.aestronglyMeasurable (Eventually.of_forall hbound), ?_⟩
  refine (norm_integral_le_of_norm_le hbI (Eventually.of_forall hbound)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_const_mul,
    integral_add_right_eq_self (fun x : ℝ => Real.exp (-|x| / 2)) a]

omit [CompleteSpace X] in
/-- **(a) Convergence of the ray integrals.** For `z` in the open sector `|arg z| < π/2 - ψ`,
`(e^{-zλ} - (1 + λ)⁻¹) (λ - A)⁻¹` is integrable along both boundary rays. -/
theorem integrable_lineFun_holKernel (hA : IsSectorial A θ Msec) (hθ : 0 ≤ θ)
    (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2) {φ : ℝ} (hφ : φ = ψ ∨ φ = -ψ) {z : ℂ}
    (hz : z ∈ holSector ψ) :
    Integrable (lineFun φ (fun l => holKernel z l • res A l)) := by
  have h1 := (integrable_lineFun_scaledKernel hA hθ hθψ hψ hφ (abs_nonneg _)
    (by linarith [hz.2]) hz.1 le_rfl).1
  have h2 := hA.integrable_lineFun_kdiff hθ hθψ hψ hφ (norm_pos_iff.mpr hz.1) one_pos
  have e : lineFun φ (fun l => holKernel z l • res A l) = fun x =>
      lineFun φ (fun l => scaledKernel z l • res A l) x + lineFun φ
        (fun l => (1 / (1 + ((‖z‖ : ℝ) : ℂ) * l) - 1 / (1 + ((1 : ℝ) : ℂ) * l)) • res A l) x := by
    funext x
    simp only [lineFun, holKernel_eq, add_smul, smul_add]
  rw [e]
  exact h1.add h2

/-- `S(z) = (1 + |z| A)⁻¹ + (2πi)⁻¹ ∫_{∂Σ_ψ} (e^{-zλ} - (1 + |z|λ)⁻¹) (λ - A)⁻¹ dλ` on the open
sector (resolvent contour identity). -/
theorem holExt_eq (hA : IsSectorial A θ Msec) (hθ : 0 ≤ θ) (hθψ : θ < ψ)
    (hψ : ψ < Real.pi / 2) {z : ℂ} (hz : z ∈ holSector ψ) :
    holExt A ψ z = Jop A ‖z‖ + sectorBoundaryIntegral ψ (scaledKernel z) (res A) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
  have hb : |arg z| + ψ < Real.pi / 2 := by linarith [hz.2]
  have s1 := (integrable_lineFun_scaledKernel hA hθ hθψ hψ (Or.inl rfl) (abs_nonneg _) hb hz.1
    le_rfl).1
  have s2 := (integrable_lineFun_scaledKernel hA hθ hθψ hψ (Or.inr rfl) (abs_nonneg _) hb hz.1
    le_rfl).1
  have k1 := hA.integrable_lineFun_kdiff hθ hθψ hψ (Or.inl rfl) hn one_pos
  have k2 := hA.integrable_lineFun_kdiff hθ hθψ hψ (Or.inr rfl) hn one_pos
  have e : ∀ φ : ℝ, lineFun φ (fun l => holKernel z l • res A l) = fun x =>
      lineFun φ (fun l => scaledKernel z l • res A l) x + lineFun φ
        (fun l => (1 / (1 + ((‖z‖ : ℝ) : ℂ) * l) - 1 / (1 + ((1 : ℝ) : ℂ) * l)) • res A l) x := by
    intro φ
    funext x
    simp only [lineFun, holKernel_eq, add_smul, smul_add]
  have hk := hA.sectorBoundaryIntegral_kdiff hθ hθψ hψ hn one_pos
  rw [sectorBoundaryIntegral_eq_lineFun] at hk
  rw [holExt, sectorBoundaryIntegral_eq_lineFun, sectorBoundaryIntegral_eq_lineFun, e, e,
    integral_add s1 k1, integral_add s2 k2]
  rw [show (2 * (Real.pi : ℂ) * I)⁻¹ • (((∫ x, lineFun (-ψ) (fun l => scaledKernel z l • res A l) x)
    + ∫ x, lineFun (-ψ) (fun l => (1 / (1 + ((‖z‖ : ℝ) : ℂ) * l) - 1 / (1 + ((1 : ℝ) : ℂ) * l)) •
      res A l) x) - ((∫ x, lineFun ψ (fun l => scaledKernel z l • res A l) x) +
      ∫ x, lineFun ψ (fun l => (1 / (1 + ((‖z‖ : ℝ) : ℂ) * l) - 1 / (1 + ((1 : ℝ) : ℂ) * l)) •
        res A l) x)) =
    (2 * (Real.pi : ℂ) * I)⁻¹ • ((∫ x, lineFun (-ψ) (fun l => scaledKernel z l • res A l) x) -
      ∫ x, lineFun ψ (fun l => scaledKernel z l • res A l) x) +
    (2 * (Real.pi : ℂ) * I)⁻¹ • ((∫ x, lineFun (-ψ) (fun l => (1 / (1 + ((‖z‖ : ℝ) : ℂ) * l) -
      1 / (1 + ((1 : ℝ) : ℂ) * l)) • res A l) x) - ∫ x, lineFun ψ (fun l =>
        (1 / (1 + ((‖z‖ : ℝ) : ℂ) * l) - 1 / (1 + ((1 : ℝ) : ℂ) * l)) • res A l) x) by module,
    hk]
  abel

/-- **(b) Agreement with the semigroup.** `S(t) = T(t)` for real `t > 0`. -/
theorem holExt_ofReal (T : C0Semigroup X) {M : ℝ} (hM : ∀ t : NNReal, ‖T t‖ ≤ M)
    (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ) (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2)
    {t : ℝ} (ht : 0 < t) : holExt T.negGen.toFun ψ t = T t.toNNReal := by
  have h := hA.operator_sub_Jop_eq T hM hθ hθψ hψ one_pos ht
  have hf : fz 1 t = holKernel (t : ℂ) := by
    funext l
    simp [fz, holKernel]
  rw [hf] at h
  rw [holExt, ← h]
  abel

/-- **(d) Uniform boundedness on closed subsectors.** For every `β < π/2 - ψ` there is `C` with
`‖S(z)‖ ≤ C` for all `z ≠ 0` with `|arg z| ≤ β`. -/
theorem exists_norm_holExt_le (hA : IsSectorial A θ Msec) (hθ : 0 ≤ θ) (hθψ : θ < ψ)
    (hψ : ψ < Real.pi / 2) {β : ℝ} (hβ : β < Real.pi / 2 - ψ) :
    ∃ C, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ β → ‖holExt A ψ z‖ ≤ C := by
  have hθπ : θ ≤ Real.pi := by linarith [Real.pi_pos]
  set β' := max β 0
  have hβ' : β' + ψ < Real.pi / 2 := by
    have : β' < Real.pi / 2 - ψ := max_lt hβ (by linarith [hθ.trans_lt hθψ])
    linarith
  set B := Msec * ((2 + (√(Real.cos (β' + ψ)))⁻¹) * ∫ x : ℝ, Real.exp (-|x| / 2))
  refine ⟨Msec + ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * (B + B), fun z hz0 hz => ?_⟩
  have hz' : |arg z| ≤ β' := hz.trans (le_max_left _ _)
  have hzS : z ∈ holSector ψ := ⟨hz0, by linarith⟩
  have b1 := (integrable_lineFun_scaledKernel hA hθ hθψ hψ (Or.inr rfl) (le_max_right _ _) hβ'
    hz0 hz').2
  have b2 := (integrable_lineFun_scaledKernel hA hθ hθψ hψ (Or.inl rfl) (le_max_right _ _) hβ'
    hz0 hz').2
  rw [holExt_eq hA hθ hθψ hψ hzS, sectorBoundaryIntegral_eq_lineFun]
  refine (norm_add_le _ _).trans (add_le_add (hA.norm_Jop_le hθπ (norm_pos_iff.mpr hz0)) ?_)
  rw [norm_smul]
  gcongr
  exact (norm_sub_le _ _).trans (add_le_add b1 b2)

end Operator

/-! ## Holomorphy -/

section Holomorphy

/-- Integrability of `x ↦ e^x e^{-a e^x}` on `ℝ` for `a > 0`. -/
lemma integrable_exp_mul_exp_neg_exp {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp x * Real.exp (-(a * Real.exp x))) := by
  refine integrable_of_exp_decay (by fun_prop) (C := max 1 (2 / a ^ 2)) (x₁ := 0) (x₂ := 0)
    (fun x _ => ?_) (fun x _ => ?_)
  · rw [Real.norm_of_nonneg (by positivity)]
    have h1 : Real.exp (-(a * Real.exp x)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := Real.exp_pos x; nlinarith)
    have h2 : Real.exp x * Real.exp (-(a * Real.exp x)) ≤ Real.exp x := by
      have := Real.exp_pos x; nlinarith
    exact h2.trans (le_mul_of_one_le_left (Real.exp_pos x).le (le_max_left _ _))
  · rw [Real.norm_of_nonneg (by positivity), Real.exp_neg, Real.exp_neg, ← div_eq_mul_inv,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
    have hy : (a * Real.exp x) ^ 2 / 2 ≤ Real.exp (a * Real.exp x) := by
      have := Real.pow_div_factorial_le_exp (x := a * Real.exp x) (by positivity) 2
      simpa using this
    have he : 2 / a ^ 2 * ((a * Real.exp x) ^ 2 / 2) = Real.exp x * Real.exp x := by
      field_simp
    calc Real.exp x * Real.exp x = 2 / a ^ 2 * ((a * Real.exp x) ^ 2 / 2) := he.symm
      _ ≤ max 1 (2 / a ^ 2) * Real.exp (a * Real.exp x) :=
          mul_le_mul (le_max_right _ _) hy (by positivity) (by positivity)

/-- Every point of the open sector has a neighbourhood lying in a closed subsector
`|arg z| ≤ β` (with `β + ψ < π/2`) and bounded away from `0`. -/
lemma exists_nhds_subsector {ψ : ℝ} (hψ0 : 0 ≤ ψ) {z₀ : ℂ} (hz : z₀ ∈ holSector ψ) :
    ∃ β ρ : ℝ, 0 ≤ β ∧ β + ψ < Real.pi / 2 ∧ 0 < ρ ∧
      ∀ᶠ z in 𝓝 z₀, ρ ≤ ‖z‖ ∧ |arg z| ≤ β := by
  have hn : 0 < ‖z₀‖ := norm_pos_iff.mpr hz.1
  have hslit : z₀ ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg]
    refine ⟨fun h => ?_, hz.1⟩
    have := hz.2
    rw [h, abs_of_pos Real.pi_pos] at this
    linarith [Real.pi_pos]
  refine ⟨(|arg z₀| + (Real.pi / 2 - ψ)) / 2, ‖z₀‖ / 2, by linarith [abs_nonneg (arg z₀), hz.2],
    by linarith [hz.2], by positivity, ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, |arg z| < (|arg z₀| + (Real.pi / 2 - ψ)) / 2 :=
    (continuousAt_arg hslit).abs.eventually_lt continuousAt_const (by linarith [hz.2])
  have h2 : ∀ᶠ z in 𝓝 z₀, ‖z₀‖ / 2 < ‖z‖ :=
    continuousAt_const.eventually_lt continuous_norm.continuousAt (by linarith)
  filter_upwards [h1, h2] with z hz1 hz2
  exact ⟨hz2.le, hz1.le⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {D : Submodule ℂ X} {A : D →ₗ[ℂ] X} {θ Msec ψ : ℝ}

omit [CompleteSpace X] in
/-- **Differentiation under the integral sign** along a boundary ray: on the open sector,
`z ↦ ∫ (e^{-zλ} - (1 + λ)⁻¹) (λ - A)⁻¹ dλ` has derivative `∫ -λ e^{-zλ} (λ - A)⁻¹ dλ`. -/
theorem hasDerivAt_integral_lineFun_holKernel (hA : IsSectorial A θ Msec) (hθ : 0 ≤ θ)
    (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2) {φ : ℝ} (hφ : φ = ψ ∨ φ = -ψ) {z₀ : ℂ}
    (hz : z₀ ∈ holSector ψ) :
    HasDerivAt (fun z => ∫ x, lineFun φ (fun l => holKernel z l • res A l) x)
      (∫ x, lineFun φ (fun l => (-(l * exp (-(z₀ * l)))) • res A l) x) z₀ := by
  have hψ0 : 0 < ψ := hθ.trans_lt hθψ
  have hψπ : ψ < Real.pi := by linarith [Real.pi_pos]
  have hθπ : θ ≤ Real.pi := by linarith
  have hM := hA.nonneg hθπ
  have hcφ := cos_pos_of_ray hψ0 hψ hφ
  have hS := line_mem_negSec hθψ hψ0 hψπ hφ
  have hRc := hA.continuous_res_line hθψ hψ0 hψπ hφ
  have hk : Continuous fun x : ℝ => 1 / (1 + exp (x + φ * I)) := by
    have := continuous_one_div_line zero_le_one hcφ.le
    simpa only [ofReal_one, one_mul] using this
  have ⟨β, ρ, hβ0, hβ, hρ, hev⟩ := exists_nhds_subsector hψ0.le hz
  have hc : 0 < Real.cos (β + ψ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ⟩
  set c := Real.cos (β + ψ)
  have hF : ∀ z : ℂ, Continuous (lineFun φ (fun l => holKernel z l • res A l)) := by
    intro z
    unfold lineFun holKernel
    fun_prop
  have hF' : Continuous (lineFun φ (fun l => (-(l * exp (-(z₀ * l)))) • res A l)) := by
    unfold lineFun
    fun_prop
  have hbound : ∀ x : ℝ, ∀ z ∈ {z : ℂ | ρ ≤ ‖z‖ ∧ |arg z| ≤ β},
      ‖lineFun φ (fun l => (-(l * exp (-(z * l)))) • res A l) x‖ ≤
        Msec * (Real.exp x * Real.exp (-((c * ρ) * Real.exp x))) := by
    intro x z hzs
    refine (hA.norm_lineFun_le (fun l => -(l * exp (-(z * l)))) (hS x)).trans
      (mul_le_mul_of_nonneg_left ?_ hM)
    rw [norm_neg, norm_mul, norm_exp_line, norm_exp, neg_re]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos x).le
    have h1 := re_mul_line_ge hψ0.le hφ hzs.2 (by linarith) x
    have h2 : c * ρ * Real.exp x ≤ c * (‖z‖ * Real.exp x) := by
      have := Real.exp_pos x
      have := mul_le_mul_of_nonneg_right hzs.1 this.le
      nlinarith
    linarith
  have hdiff : ∀ x : ℝ, ∀ z : ℂ,
      HasDerivAt (fun z => lineFun φ (fun l => holKernel z l • res A l) x)
        (lineFun φ (fun l => (-(l * exp (-(z * l)))) • res A l) x) z := by
    intro x z
    set L := exp (x + φ * I)
    have h1 : HasDerivAt (fun z : ℂ => exp (-(z * L))) (exp (-(z * L)) * (-(1 * L))) z :=
      ((hasDerivAt_id z).mul_const L).neg.cexp
    have h2 := ((h1.sub_const (1 / (1 + L))).smul_const (res A L)).const_smul L
    have e : L • ((exp (-(z * L)) * (-(1 * L))) • res A L) =
        lineFun φ (fun l => (-(l * exp (-(z * l)))) • res A l) x := by
      simp only [lineFun]
      congr 2
      ring
    rw [e] at h2
    exact h2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x => lineFun φ (fun l => holKernel z l • res A l) x)
    (F' := fun z x => lineFun φ (fun l => (-(l * exp (-(z * l)))) • res A l) x)
    (bound := fun x => Msec * (Real.exp x * Real.exp (-((c * ρ) * Real.exp x)))) hev
    (Eventually.of_forall fun z => (hF z).aestronglyMeasurable)
    (integrable_lineFun_holKernel hA hθ hθψ hψ hφ hz) hF'.aestronglyMeasurable
    (Eventually.of_forall hbound)
    ((integrable_exp_mul_exp_neg_exp (mul_pos hc hρ)).const_mul Msec)
    (Eventually.of_forall fun x z _ => hdiff x z)).2

omit [CompleteSpace X] in
/-- **(c) Holomorphy.** `z ↦ S(z)` is complex differentiable on the open sector
`{z ≠ 0, |arg z| < π/2 - ψ}`. -/
theorem differentiableOn_holExt (hA : IsSectorial A θ Msec) (hθ : 0 ≤ θ) (hθψ : θ < ψ)
    (hψ : ψ < Real.pi / 2) : DifferentiableOn ℂ (holExt A ψ) (holSector ψ) := by
  intro z hz
  have h1 := (hasDerivAt_integral_lineFun_holKernel hA hθ hθψ hψ (Or.inr rfl) hz).differentiableAt
  have h2 := (hasDerivAt_integral_lineFun_holKernel hA hθ hθψ hψ (Or.inl rfl) hz).differentiableAt
  have e : holExt A ψ = fun z => Jop A 1 + (2 * (Real.pi : ℂ) * I)⁻¹ •
      ((∫ x, lineFun (-ψ) (fun l => holKernel z l • res A l) x) -
        ∫ x, lineFun ψ (fun l => holKernel z l • res A l) x) := by
    funext z
    rw [holExt, sectorBoundaryIntegral_eq_lineFun]
  rw [e]
  exact (((h1.sub h2).const_smul ((2 * (Real.pi : ℂ) * I)⁻¹)).const_add (Jop A 1)).differentiableWithinAt

end Holomorphy

/-! ## The semigroup law -/

section Geometry

variable {ψ : ℝ}

/-- `Re (e^{iφ} z) = |z| cos (arg z + φ)`. -/
lemma re_exp_mul (φ : ℝ) (z : ℂ) :
    (exp (φ * I) * z).re = ‖z‖ * Real.cos (arg z + φ) := by
  have e : exp (φ * I) * z = ((‖z‖ : ℝ) : ℂ) * exp (((arg z + φ : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
    rw [ofReal_add, show ((arg z : ℂ) + φ) * I = arg z * I + φ * I by ring, exp_add]
    ring
  rw [e, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- For `0 ≤ ψ ≤ π/2` the sector `|arg z| < π/2 - ψ` is the intersection of the two open
half-planes `Re (e^{±iψ} z) > 0`. -/
lemma mem_holSector_iff (hψ0 : 0 ≤ ψ) (hψ : ψ ≤ Real.pi / 2) (z : ℂ) :
    z ∈ holSector ψ ↔ 0 < (exp (ψ * I) * z).re ∧ 0 < (exp ((-ψ : ℝ) * I) * z).re := by
  rw [re_exp_mul, re_exp_mul]
  have hπ := Real.pi_pos
  have ha := neg_pi_lt_arg z
  have hb := arg_le_pi z
  constructor
  · rintro ⟨hz0, hz⟩
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    rw [abs_lt] at hz
    exact ⟨mul_pos hn (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩),
      mul_pos hn (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)⟩
  · rintro ⟨h1, h2⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at h1
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    refine ⟨hz0, abs_lt.mpr ⟨?_, ?_⟩⟩
    · by_contra h
      have : Real.cos (arg z + -ψ) ≤ 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      nlinarith
    · by_contra h
      have : Real.cos (arg z + ψ) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      nlinarith

/-- The sector is closed under addition. -/
lemma add_mem_holSector (hψ0 : 0 ≤ ψ) (hψ : ψ ≤ Real.pi / 2) {z w : ℂ} (hz : z ∈ holSector ψ)
    (hw : w ∈ holSector ψ) : z + w ∈ holSector ψ := by
  rw [mem_holSector_iff hψ0 hψ] at hz hw ⊢
  simp only [mul_add, add_re]
  exact ⟨add_pos hz.1 hw.1, add_pos hz.2 hw.2⟩

/-- The sector is convex. -/
lemma convex_holSector (hψ0 : 0 ≤ ψ) (hψ : ψ ≤ Real.pi / 2) : Convex ℝ (holSector ψ) := by
  intro z hz w hw a b ha hb hab
  rw [mem_holSector_iff hψ0 hψ] at hz hw ⊢
  have e : ∀ c : ℂ, (c * (a • z + b • w)).re = a * (c * z).re + b * (c * w).re := by
    intro c
    simp only [Complex.real_smul, mul_add, add_re]
    rw [show c * (↑a * z) = (a : ℂ) * (c * z) by ring, show c * (↑b * w) = (b : ℂ) * (c * w) by
      ring, re_ofReal_mul, re_ofReal_mul]
  rw [e, e]
  rcases (eq_or_lt_of_le ha) with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using And.intro hw.1 hw.2
  · exact ⟨by nlinarith [hz.1, hw.1], by nlinarith [hz.2, hw.2]⟩

/-- The sector is open. -/
lemma isOpen_holSector (hψ0 : 0 ≤ ψ) : IsOpen (holSector ψ) := by
  have e : holSector ψ = openSec (Real.pi / 2 + ψ) := by
    unfold holSector openSec
    rw [show Real.pi - (Real.pi / 2 + ψ) = Real.pi / 2 - ψ by ring]
  rw [e]
  exact isOpen_openSec (by linarith [Real.pi_pos])

/-- Positive reals lie in the sector. -/
lemma ofReal_mem_holSector (hψ : ψ < Real.pi / 2) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ∈ holSector ψ :=
  ⟨by exact_mod_cast ht.ne', by rw [arg_ofReal_of_nonneg ht.le, abs_zero]; linarith⟩

/-- Positive reals accumulate at `1` in `ℂ`. -/
lemma frequently_ofReal_pos :
    ∃ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), ∃ t : ℝ, 0 < t ∧ z = (t : ℂ) := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (continuous_ofReal.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  refine ht.frequently ?_
  have hpos : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ), 0 < t :=
    nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  exact (hpos.mono fun t h => ⟨t, h, rfl⟩).frequently

end Geometry

section Semigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {θ Msec ψ : ℝ}

/-- **(e) Semigroup law** on the open sector: `S(z₁ + z₂) = S(z₁) S(z₂)` (identity theorem,
starting from the semigroup law of `T` on the positive axis). -/
theorem holExt_add (T : C0Semigroup X) {M : ℝ} (hM : ∀ t : NNReal, ‖T t‖ ≤ M)
    (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ) (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ holSector ψ) (hz₂ : z₂ ∈ holSector ψ) :
    holExt T.negGen.toFun ψ (z₁ + z₂) =
      holExt T.negGen.toFun ψ z₁ * holExt T.negGen.toFun ψ z₂ := by
  set S := holExt T.negGen.toFun ψ
  have hψ0 : 0 ≤ ψ := (hθ.trans_lt hθψ).le
  have hU := isOpen_holSector hψ0
  have hconn := (convex_holSector hψ0 hψ.le).isPreconnected
  have h1 : (1 : ℂ) ∈ holSector ψ := by exact_mod_cast ofReal_mem_holSector hψ one_pos
  have hd := differentiableOn_holExt hA hθ hθψ hψ
  have hreal : ∀ s t : ℝ, 0 < s → 0 < t → S ((s : ℂ) + t) = S s * S t := by
    intro s t hs ht
    simp only [S]
    rw [← ofReal_add, holExt_ofReal T hM hA hθ hθψ hψ (add_pos hs ht),
      holExt_ofReal T hM hA hθ hθψ hψ hs, holExt_ofReal T hM hA hθ hθψ hψ ht,
      Real.toNNReal_add hs.le ht.le, T.operator_add]
    rfl
  have hshift : ∀ w ∈ holSector ψ, DifferentiableOn ℂ (fun z => S (z + w)) (holSector ψ) :=
    fun w hw => hd.comp (differentiableOn_id.add_const w)
      (fun z hz => add_mem_holSector hψ0 hψ.le hz hw)
  -- Step 1: `S(z + t) = S(z) S(t)` for `z` in the sector and real `t > 0`.
  have step1 : ∀ t : ℝ, 0 < t → ∀ z ∈ holSector ψ, S (z + t) = S z * S t := by
    intro t ht
    have hw := ofReal_mem_holSector hψ ht
    refine ((hshift _ hw).analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
      ((hd.mul_const (S t)).analyticOnNhd hU) hconn h1 ?_
    exact frequently_ofReal_pos.mono fun z ⟨s, hs, hz⟩ => by rw [hz]; exact hreal s t hs ht
  -- Step 2: vary the second argument.
  have step2 : EqOn (fun z => S (z₁ + z)) (fun z => S z₁ * S z) (holSector ψ) := by
    have hd2 : DifferentiableOn ℂ (fun z => S (z₁ + z)) (holSector ψ) := by
      have := hshift z₁ hz₁
      refine this.congr fun z _ => ?_
      rw [add_comm]
    refine (hd2.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
      ((hd.const_mul (S z₁)).analyticOnNhd hU) hconn h1 ?_
    exact frequently_ofReal_pos.mono fun z ⟨t, ht, hz⟩ => by rw [hz]; exact step1 t ht z₁ hz₁
  exact step2 hz₂

/-- **Sectorial generators give bounded holomorphic semigroups.** Let `T(t) = e^{-tA}` be a
bounded `C₀`-semigroup on a complex Banach space whose negative generator is sectorial of angle
`θ`, and let `θ < ψ < π/2`. Then `S(z) = (1 + A)⁻¹ + (2πi)⁻¹ ∫_{∂Σ_ψ} (e^{-zλ} - (1 + λ)⁻¹)
(λ - A)⁻¹ dλ` is well defined on the sector `|arg z| < π/2 - ψ` (both ray integrals converge),
agrees with `T` on `(0, ∞)`, is holomorphic there, is bounded on every closed subsector
`|arg z| ≤ β < π/2 - ψ`, and satisfies `S(z₁ + z₂) = S(z₁) S(z₂)`. -/
theorem sectorial_generates_holomorphic_semigroup (T : C0Semigroup X) {M : ℝ}
    (hM : ∀ t : NNReal, ‖T t‖ ≤ M) (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ)
    (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2) :
    (∀ z ∈ holSector ψ, ∀ φ : ℝ, (φ = ψ ∨ φ = -ψ) →
      Integrable (lineFun φ (fun l => holKernel z l • res T.negGen.toFun l))) ∧
    (∀ t : ℝ, 0 < t → holExt T.negGen.toFun ψ t = T t.toNNReal) ∧
    DifferentiableOn ℂ (holExt T.negGen.toFun ψ) (holSector ψ) ∧
    (∀ β : ℝ, β < Real.pi / 2 - ψ →
      ∃ C, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ β → ‖holExt T.negGen.toFun ψ z‖ ≤ C) ∧
    (∀ z₁ ∈ holSector ψ, ∀ z₂ ∈ holSector ψ, holExt T.negGen.toFun ψ (z₁ + z₂) =
      holExt T.negGen.toFun ψ z₁ * holExt T.negGen.toFun ψ z₂) :=
  ⟨fun _ hz _ hφ => integrable_lineFun_holKernel hA hθ hθψ hψ hφ hz,
    fun _ ht => holExt_ofReal T hM hA hθ hθψ hψ ht,
    differentiableOn_holExt hA hθ hθψ hψ,
    fun _ hβ => exists_norm_holExt_le hA hθ hθψ hψ hβ,
    fun _ hz₁ _ hz₂ => holExt_add T hM hA hθ hθψ hψ hz₁ hz₂⟩

end Semigroup

end

end BeurlingKatoRevisited.HolomorphicExtension
