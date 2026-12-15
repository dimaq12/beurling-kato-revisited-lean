/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import BeurlingKatoRevisited.ComplexC0Semigroup

/-!
# Duhamel identities and one-point Kato criteria for the imaginary-axis resolvent

Let `T` be a strongly continuous semigroup on a complex Banach space `X` with negative generator
`A` (so that formally `T t = e^{-tA}`), and let
`Q_t(ξ) x = ∫₀ᵗ e^{iξ(t-s)} T s x ds` be the twisted integral.

* `twistedIntegral_mem_domain`, `duhamel_left`, `duhamel_right`: the Duhamel identities
  `(iξ + A) Q_t(ξ) x = (e^{iξt} - T t) x` for all `x`, and
  `Q_t(ξ) (iξ y + A y) = (e^{iξt} - T t) y` for `y ∈ D(A)`.
* `hittingTime`: for `φ₀ ∈ (0, 2π)` and `ξ ≠ 0`, the time `t(ξ) = φ₀ / ξ` for `ξ > 0` and
  `t(ξ) = (2π - φ₀) / |ξ|` for `ξ < 0`; it satisfies `e^{iξ t(ξ)} = e^{iφ₀}` and
  `0 < t(ξ) ≤ 2π / |ξ|` (`exp_hittingTime`, `hittingTime_pos`, `hittingTime_le`).
* `twistedResolvent_right_inverse`, `twistedResolvent_left_inverse`,
  `norm_twistedResolvent_le`: if `e^{iξτ} = ζ` and `ζ - T τ` is invertible, then
  `Q_τ(ξ) (ζ - T τ)⁻¹` is a two-sided inverse of `iξ + A`.
* `global_kato_onePoint_imagResolvent`: if `‖T t‖ ≤ M` for all `t` and
  `‖(ζ - T t)⁻¹‖ ≤ K` for all `t > 0`, where `ζ = e^{iφ₀}`, then for every real `ξ ≠ 0` the
  operator `iξ + A` has the bounded two-sided inverse `onePointResolvent T φ₀ ξ` of norm at most
  `2π M K / |ξ|`; `injective_imagShift_global` records injectivity of `iξ + A` on `D(A)`.
* `local_kato_onePoint_imagResolvent`: the same conclusion for `|ξ| > 2π / δ` under the bounds
  `‖T t‖ ≤ M₁` for `t ≤ δ` and `‖(ζ - T t)⁻¹‖ ≤ K` for `0 < t < δ`.
-/

namespace BeurlingKatoRevisited.DuhamelKatoSufficiency

open Filter Set Topology MeasureTheory Complex Real
open scoped NNReal
open BeurlingKatoRevisited.ComplexC0Semigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable (T : C0Semigroup X)

/-! ### Duhamel identities -/

/-- `e^{iξt} e^{-iξt} = 1`. -/
theorem exp_mul_exp_rescale (ξ : ℝ) (t : ℝ≥0) :
    Complex.exp (((ξ * t : ℝ) : ℂ) * I) * Complex.exp (-((ξ : ℂ) * I) * ((t : ℝ) : ℂ)) = 1 := by
  rw [← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

/-- The twisted integral `Q_t(ξ) x` lies in the domain of `A`. -/
theorem twistedIntegral_mem_domain (ξ : ℝ) (t : ℝ≥0) (x : X) :
    T.twistedIntegral ξ t x ∈ T.negGen.domain := by
  rw [T.twistedIntegral_eq_smul_orbitIntegral]
  refine T.negGen.domain.smul_mem _ ?_
  exact (T.mem_domain_rescale_iff _).1 ((T.rescale _).orbitIntegral_mem_domain x t)

/-- **Duhamel identity.** `(iξ + A) Q_t(ξ) x = e^{iξt} x - T t x` for every `x`. -/
theorem duhamel_left (ξ : ℝ) (t : ℝ≥0) (x : X) :
    ((ξ : ℂ) * I) • T.twistedIntegral ξ t x +
        T.negGen ⟨T.twistedIntegral ξ t x, twistedIntegral_mem_domain T ξ t x⟩ =
      Complex.exp (((ξ * t : ℝ) : ℂ) * I) • x - T t x := by
  have hF : (T.rescale (-((ξ : ℂ) * I))).orbitIntegral x t ∈ T.negGen.domain :=
    (T.mem_domain_rescale_iff _).1 ((T.rescale _).orbitIntegral_mem_domain x t)
  have key := (T.rescale (-((ξ : ℂ) * I))).negGen_orbitIntegral x t
  rw [T.negGen_rescale _ hF, C0Semigroup.rescale_apply] at key
  rw [T.negGen_congr _ (T.negGen.domain.smul_mem _ hF)
    (T.twistedIntegral_eq_smul_orbitIntegral ξ t x), T.negGen_smul _ hF,
    T.twistedIntegral_eq_smul_orbitIntegral]
  have he := exp_mul_exp_rescale ξ t
  linear_combination (norm := module)
    Complex.exp (((ξ * t : ℝ) : ℂ) * I) • key - he • T t x

/-- **Duhamel identity on the domain.** `Q_t(ξ) (iξ y + A y) = e^{iξt} y - T t y` for
`y ∈ D(A)`. -/
theorem duhamel_right (ξ : ℝ) (t : ℝ≥0) {y : X} (hy : y ∈ T.negGen.domain) :
    T.twistedIntegral ξ t (((ξ : ℂ) * I) • y + T.negGen ⟨y, hy⟩) =
      Complex.exp (((ξ * t : ℝ) : ℂ) * I) • y - T t y := by
  have hyS : y ∈ (T.rescale (-((ξ : ℂ) * I))).negGen.domain := T.mem_domain_rescale _ hy
  have hgen : ((ξ : ℂ) * I) • y + T.negGen ⟨y, hy⟩ =
      (T.rescale (-((ξ : ℂ) * I))).negGen ⟨y, hyS⟩ := by
    rw [T.negGen_rescale _ hy]
    module
  have key := (T.rescale (-((ξ : ℂ) * I))).operator_sub_eq_neg_orbitIntegral hyS t
  rw [C0Semigroup.rescale_apply] at key
  rw [T.twistedIntegral_eq_smul_orbitIntegral, hgen]
  have he := exp_mul_exp_rescale ξ t
  linear_combination (norm := module)
    Complex.exp (((ξ * t : ℝ) : ℂ) * I) • key - he • T t y

/-! ### The hitting time -/

/-- The hitting time `t(ξ)`: `φ₀ / ξ` for `ξ > 0` and `(2π - φ₀) / |ξ|` otherwise. -/
noncomputable def hittingTime (φ₀ ξ : ℝ) : ℝ :=
  if 0 < ξ then φ₀ / ξ else (2 * π - φ₀) / |ξ|

/-- `e^{iξ t(ξ)} = e^{iφ₀}` for `ξ ≠ 0`. -/
theorem exp_hittingTime (φ₀ : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    Complex.exp (((ξ * hittingTime φ₀ ξ : ℝ) : ℂ) * I) = Complex.exp ((φ₀ : ℂ) * I) := by
  unfold hittingTime
  split_ifs with h
  · rw [mul_div_cancel₀ _ hξ]
  · have hneg : ξ < 0 := lt_of_le_of_ne (not_lt.mp h) hξ
    have : ξ * ((2 * π - φ₀) / |ξ|) = φ₀ - 2 * π := by
      rw [abs_of_neg hneg]
      field_simp
      ring
    rw [this]
    push_cast
    rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- `0 < t(ξ)` for `φ₀ ∈ (0, 2π)` and `ξ ≠ 0`. -/
theorem hittingTime_pos {φ₀ : ℝ} (hφ₀ : φ₀ ∈ Ioo 0 (2 * π)) {ξ : ℝ} (hξ : ξ ≠ 0) :
    0 < hittingTime φ₀ ξ := by
  unfold hittingTime
  split_ifs with h
  · exact div_pos hφ₀.1 h
  · exact div_pos (by linarith [hφ₀.2]) (abs_pos.mpr hξ)

/-- `t(ξ) ≤ 2π / |ξ|` for `φ₀ ∈ (0, 2π)`. -/
theorem hittingTime_le {φ₀ : ℝ} (hφ₀ : φ₀ ∈ Ioo 0 (2 * π)) (ξ : ℝ) :
    hittingTime φ₀ ξ ≤ 2 * π / |ξ| := by
  unfold hittingTime
  split_ifs with h
  · rw [abs_of_pos h]
    exact div_le_div_of_nonneg_right hφ₀.2.le h.le
  · exact div_le_div_of_nonneg_right (by linarith [hφ₀.1]) (abs_nonneg ξ)

/-! ### Two-sided inverse of `iξ + A` from a hitting time -/

omit [CompleteSpace X] in
/-- `(ζ - T τ)⁻¹` commutes with every `T h` (the inverse is taken in the ring of bounded
operators, and is `0` if `ζ - T τ` is not invertible). -/
theorem commute_inverse (ζ : ℂ) (τ h : ℝ≥0) :
    Commute (Ring.inverse (ζ • (1 : X →L[ℂ] X) - T τ)) (T h) := by
  have hc : Commute (ζ • (1 : X →L[ℂ] X) - T τ) (T h) :=
    ((Commute.one_left _).smul_left ζ).sub_left (T.commute_operator τ h)
  by_cases hu : IsUnit (ζ • (1 : X →L[ℂ] X) - T τ)
  · obtain ⟨u, hu⟩ := hu
    rw [← hu] at hc ⊢
    rw [Ring.inverse_unit]
    exact hc.units_inv_left
  · rw [Ring.inverse_non_unit _ hu]
    exact Commute.zero_left _

/-- The candidate resolvent `Q_τ(ξ) (ζ - T τ)⁻¹`. -/
noncomputable def twistedResolvent (ζ : ℂ) (ξ : ℝ) (τ : ℝ≥0) : X →L[ℂ] X :=
  (T.twistedIntegral ξ τ).comp (Ring.inverse (ζ • (1 : X →L[ℂ] X) - T τ))

/-- The candidate resolvent takes values in `D(A)`. -/
theorem twistedResolvent_mem_domain (ζ : ℂ) (ξ : ℝ) (τ : ℝ≥0) (x : X) :
    twistedResolvent T ζ ξ τ x ∈ T.negGen.domain :=
  twistedIntegral_mem_domain T ξ τ _

/-- If `e^{iξτ} = ζ` and `ζ - T τ` is invertible, then `Q_τ(ξ) (ζ - T τ)⁻¹` is a right inverse
of `iξ + A`. -/
theorem twistedResolvent_right_inverse {ζ : ℂ} {ξ : ℝ} {τ : ℝ≥0}
    (hζ : Complex.exp (((ξ * τ : ℝ) : ℂ) * I) = ζ)
    (hu : IsUnit (ζ • (1 : X →L[ℂ] X) - T τ)) (x : X) :
    ((ξ : ℂ) * I) • twistedResolvent T ζ ξ τ x +
        T.negGen ⟨twistedResolvent T ζ ξ τ x, twistedResolvent_mem_domain T ζ ξ τ x⟩ = x := by
  have h := duhamel_left T ξ τ (Ring.inverse (ζ • (1 : X →L[ℂ] X) - T τ) x)
  rw [hζ] at h
  refine h.trans ?_
  have hmul := Ring.mul_inverse_cancel _ hu
  have := congrArg (fun L : X →L[ℂ] X => L x) hmul
  simpa using this

/-- If `e^{iξτ} = ζ` and `ζ - T τ` is invertible, then `Q_τ(ξ) (ζ - T τ)⁻¹` is a left inverse
of `iξ + A` on `D(A)`. -/
theorem twistedResolvent_left_inverse {ζ : ℂ} {ξ : ℝ} {τ : ℝ≥0}
    (hζ : Complex.exp (((ξ * τ : ℝ) : ℂ) * I) = ζ)
    (hu : IsUnit (ζ • (1 : X →L[ℂ] X) - T τ)) {y : X} (hy : y ∈ T.negGen.domain) :
    twistedResolvent T ζ ξ τ (((ξ : ℂ) * I) • y + T.negGen ⟨y, hy⟩) = y := by
  set B := Ring.inverse (ζ • (1 : X →L[ℂ] X) - T τ) with hB
  have hcomm := commute_inverse T ζ τ
  have hz : B y ∈ T.negGen.domain := T.map_mem_domain_of_commute B hcomm hy
  have hAz := T.negGen_map_of_commute B hcomm hy
  have h1 : B (((ξ : ℂ) * I) • y + T.negGen ⟨y, hy⟩) =
      ((ξ : ℂ) * I) • B y + T.negGen ⟨B y, hz⟩ := by
    rw [map_add, map_smul, hAz]
  rw [twistedResolvent, ContinuousLinearMap.comp_apply, ← hB, h1, duhamel_right T ξ τ hz, hζ]
  have hmul := Ring.mul_inverse_cancel _ hu
  have := congrArg (fun L : X →L[ℂ] X => L y) hmul
  simpa using this

/-- Norm bound `‖Q_τ(ξ) (ζ - T τ)⁻¹‖ ≤ τ M K`. -/
theorem norm_twistedResolvent_le {ζ : ℂ} {ξ : ℝ} {τ : ℝ≥0} {M K : ℝ}
    (hM : ∀ s : ℝ≥0, s ≤ τ → ‖T s‖ ≤ M)
    (hK : ‖Ring.inverse (ζ • (1 : X →L[ℂ] X) - T τ)‖ ≤ K) :
    ‖twistedResolvent T ζ ξ τ‖ ≤ τ * M * K := by
  have hQ := T.norm_twistedIntegral_le ξ τ hM
  have hM0 : 0 ≤ M := T.nonneg_of_norm_le (hM 0 (zero_le : (0 : ℝ≥0) ≤ τ))
  calc ‖twistedResolvent T ζ ξ τ‖
      ≤ ‖T.twistedIntegral ξ τ‖ * ‖Ring.inverse (ζ • (1 : X →L[ℂ] X) - T τ)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ τ * M * K :=
        mul_le_mul hQ hK (norm_nonneg _) (mul_nonneg τ.coe_nonneg hM0)

/-! ### Global and local one-point Kato criteria -/

/-- The resolvent candidate `R(iξ) := Q_{t(ξ)}(ξ) (e^{iφ₀} - T t(ξ))⁻¹`. -/
noncomputable def onePointResolvent (φ₀ ξ : ℝ) : X →L[ℂ] X :=
  twistedResolvent T (Complex.exp ((φ₀ : ℂ) * I)) ξ (hittingTime φ₀ ξ).toNNReal

/-- `e^{iξ t(ξ)} = e^{iφ₀}`, with `t(ξ)` viewed in `ℝ≥0`. -/
theorem exp_hittingTime_toNNReal {φ₀ : ℝ} (hφ₀ : φ₀ ∈ Ioo 0 (2 * π)) {ξ : ℝ} (hξ : ξ ≠ 0) :
    Complex.exp (((ξ * ((hittingTime φ₀ ξ).toNNReal : ℝ) : ℝ) : ℂ) * I) =
      Complex.exp ((φ₀ : ℂ) * I) := by
  rw [Real.coe_toNNReal _ (hittingTime_pos hφ₀ hξ).le]
  exact exp_hittingTime φ₀ hξ

/-- Common core of the global and local criteria. -/
theorem onePointResolvent_inverse_and_bound {φ₀ M K : ℝ} (hφ₀ : φ₀ ∈ Ioo 0 (2 * π)) {ξ : ℝ}
    (hξ : ξ ≠ 0)
    (hM : ∀ s : ℝ≥0, s ≤ (hittingTime φ₀ ξ).toNNReal → ‖T s‖ ≤ M)
    (hu : IsUnit (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) -
      T (hittingTime φ₀ ξ).toNNReal))
    (hK : ‖Ring.inverse (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) -
      T (hittingTime φ₀ ξ).toNNReal)‖ ≤ K) :
    (∀ x : X, ∃ h : onePointResolvent T φ₀ ξ x ∈ T.negGen.domain,
        ((ξ : ℂ) * I) • onePointResolvent T φ₀ ξ x +
          T.negGen ⟨onePointResolvent T φ₀ ξ x, h⟩ = x) ∧
      (∀ (y : X) (hy : y ∈ T.negGen.domain),
        onePointResolvent T φ₀ ξ (((ξ : ℂ) * I) • y + T.negGen ⟨y, hy⟩) = y) ∧
      ‖onePointResolvent T φ₀ ξ‖ ≤ 2 * π * M * K / |ξ| := by
  have hζ := exp_hittingTime_toNNReal hφ₀ hξ
  refine ⟨fun x => ⟨twistedResolvent_mem_domain T _ ξ _ x,
    twistedResolvent_right_inverse T hζ hu x⟩,
    fun y hy => twistedResolvent_left_inverse T hζ hu hy, ?_⟩
  have h1 := norm_twistedResolvent_le T (ξ := ξ) hM hK
  have hM0 : 0 ≤ M := T.nonneg_of_norm_le (hM 0 (zero_le : (0 : ℝ≥0) ≤ _))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hτ : (((hittingTime φ₀ ξ).toNNReal : ℝ≥0) : ℝ) ≤ 2 * π / |ξ| := by
    rw [Real.coe_toNNReal _ (hittingTime_pos hφ₀ hξ).le]
    exact hittingTime_le hφ₀ ξ
  calc ‖onePointResolvent T φ₀ ξ‖ ≤ _ := h1
    _ ≤ 2 * π / |ξ| * M * K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ hM0) hK0
    _ = 2 * π * M * K / |ξ| := by ring

/-- **Global one-point Kato criterion.** Let `ζ = e^{iφ₀}` with `φ₀ ∈ (0, 2π)`. If
`‖T t‖ ≤ M` for all `t ≥ 0` and `ζ - T t` is invertible with `‖(ζ - T t)⁻¹‖ ≤ K` for all
`t > 0`, then for every real `ξ ≠ 0` the operator `R = Q_{t(ξ)}(ξ) (ζ - T t(ξ))⁻¹` is a bounded
two-sided inverse of `iξ + A` with `‖R‖ ≤ 2π M K / |ξ|`. -/
theorem global_kato_onePoint_imagResolvent {φ₀ M K : ℝ} (hφ₀ : φ₀ ∈ Ioo 0 (2 * π))
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M)
    (hu : ∀ t : ℝ≥0, 0 < t →
      IsUnit (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t))
    (hK : ∀ t : ℝ≥0, 0 < t →
      ‖Ring.inverse (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t)‖ ≤ K)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    (∀ x : X, ∃ h : onePointResolvent T φ₀ ξ x ∈ T.negGen.domain,
        ((ξ : ℂ) * I) • onePointResolvent T φ₀ ξ x +
          T.negGen ⟨onePointResolvent T φ₀ ξ x, h⟩ = x) ∧
      (∀ (y : X) (hy : y ∈ T.negGen.domain),
        onePointResolvent T φ₀ ξ (((ξ : ℂ) * I) • y + T.negGen ⟨y, hy⟩) = y) ∧
      ‖onePointResolvent T φ₀ ξ‖ ≤ 2 * π * M * K / |ξ| := by
  have hτ : 0 < (hittingTime φ₀ ξ).toNNReal := Real.toNNReal_pos.mpr (hittingTime_pos hφ₀ hξ)
  exact onePointResolvent_inverse_and_bound T hφ₀ hξ (fun s _ => hM s) (hu _ hτ) (hK _ hτ)

/-- Under the hypotheses of the global criterion, `iξ + A` is injective on `D(A)` for `ξ ≠ 0`. -/
theorem injective_imagShift_global {φ₀ M K : ℝ} (hφ₀ : φ₀ ∈ Ioo 0 (2 * π))
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M)
    (hu : ∀ t : ℝ≥0, 0 < t →
      IsUnit (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t))
    (hK : ∀ t : ℝ≥0, 0 < t →
      ‖Ring.inverse (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t)‖ ≤ K)
    {ξ : ℝ} (hξ : ξ ≠ 0) {y : X} (hy : y ∈ T.negGen.domain)
    (h0 : ((ξ : ℂ) * I) • y + T.negGen ⟨y, hy⟩ = 0) : y = 0 := by
  have := (global_kato_onePoint_imagResolvent T hφ₀ hM hu hK hξ).2.1 y hy
  rw [h0, map_zero] at this
  exact this.symm

/-- **Local one-point Kato criterion.** Let `ζ = e^{iφ₀}` with `φ₀ ∈ (0, 2π)` and `δ > 0`. If
`‖T t‖ ≤ M₁` for `0 ≤ t ≤ δ` and `ζ - T t` is invertible with `‖(ζ - T t)⁻¹‖ ≤ K` for
`0 < t < δ`, then for every real `ξ` with `|ξ| > 2π / δ` the operator
`R = Q_{t(ξ)}(ξ) (ζ - T t(ξ))⁻¹` is a bounded two-sided inverse of `iξ + A` with
`‖R‖ ≤ 2π M₁ K / |ξ|`. -/
theorem local_kato_onePoint_imagResolvent {φ₀ M₁ K δ : ℝ} (hφ₀ : φ₀ ∈ Ioo 0 (2 * π))
    (hδ : 0 < δ)
    (hM : ∀ t : ℝ≥0, (t : ℝ) ≤ δ → ‖T t‖ ≤ M₁)
    (hu : ∀ t : ℝ≥0, 0 < t → (t : ℝ) < δ →
      IsUnit (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t))
    (hK : ∀ t : ℝ≥0, 0 < t → (t : ℝ) < δ →
      ‖Ring.inverse (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t)‖ ≤ K)
    {ξ : ℝ} (hξ : 2 * π / δ < |ξ|) :
    (∀ x : X, ∃ h : onePointResolvent T φ₀ ξ x ∈ T.negGen.domain,
        ((ξ : ℂ) * I) • onePointResolvent T φ₀ ξ x +
          T.negGen ⟨onePointResolvent T φ₀ ξ x, h⟩ = x) ∧
      (∀ (y : X) (hy : y ∈ T.negGen.domain),
        onePointResolvent T φ₀ ξ (((ξ : ℂ) * I) • y + T.negGen ⟨y, hy⟩) = y) ∧
      ‖onePointResolvent T φ₀ ξ‖ ≤ 2 * π * M₁ * K / |ξ| := by
  have hξpos : 0 < |ξ| := lt_trans (div_pos (by positivity) hδ) hξ
  have hξ0 : ξ ≠ 0 := abs_pos.mp hξpos
  have hτ : 0 < (hittingTime φ₀ ξ).toNNReal := Real.toNNReal_pos.mpr (hittingTime_pos hφ₀ hξ0)
  have hτδ : (((hittingTime φ₀ ξ).toNNReal : ℝ≥0) : ℝ) < δ := by
    rw [Real.coe_toNNReal _ (hittingTime_pos hφ₀ hξ0).le]
    refine lt_of_le_of_lt (hittingTime_le hφ₀ ξ) ?_
    rw [div_lt_iff₀ hξpos]
    rw [div_lt_iff₀ hδ] at hξ
    linarith
  refine onePointResolvent_inverse_and_bound T hφ₀ hξ0 (fun s hs => hM s ?_) (hu _ hτ hτδ)
    (hK _ hτ hτδ)
  exact le_trans (NNReal.coe_le_coe.mpr hs) hτδ.le

/-! ### The half-plane Laplace resolvent -/

omit [CompleteSpace X] in
/-- `‖e^{-zt} T t‖ ≤ M e^{-(Re z) t}` when `‖T t‖ ≤ M`. -/
theorem norm_rescale_le {M : ℝ} (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M) (z : ℂ) (t : ℝ≥0) :
    ‖T.rescale (-z) t‖ ≤ M * Real.exp (-z.re * t) := by
  have : T.rescale (-z) t = Complex.exp (-z * ((t : ℝ) : ℂ)) • T t := rfl
  rw [this, norm_smul, Complex.norm_exp]
  have hre : (-z * ((t : ℝ) : ℂ)).re = -z.re * t := by simp
  rw [hre, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM t) (Real.exp_pos _).le

omit [CompleteSpace X] in
/-- `‖e^{-zs} T s x‖ ≤ M ‖x‖ e^{-(Re z) s}` for `s ≥ 0`. -/
theorem norm_rescale_orbit_le {M : ℝ} (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M) (z : ℂ) (x : X) {s : ℝ}
    (hs : 0 ≤ s) : ‖T.rescale (-z) s.toNNReal x‖ ≤ M * ‖x‖ * Real.exp (-z.re * s) := by
  have hs' : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs
  have h1 := norm_rescale_le T hM z s.toNNReal
  rw [hs'] at h1
  calc ‖T.rescale (-z) s.toNNReal x‖ ≤ ‖T.rescale (-z) s.toNNReal‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * Real.exp (-z.re * s) * ‖x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg x)
    _ = M * ‖x‖ * Real.exp (-z.re * s) := by ring

omit [CompleteSpace X] in
/-- Integrability of `s ↦ e^{-zs} T s x` on `(0, ∞)` for `Re z > 0`. -/
theorem integrableOn_rescale_orbit {M : ℝ} (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M) {z : ℂ}
    (hz : 0 < z.re) (x : X) :
    IntegrableOn (fun s : ℝ => T.rescale (-z) s.toNNReal x) (Ioi 0) := by
  have hg : IntegrableOn (fun s : ℝ => M * ‖x‖ * Real.exp (-z.re * s)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hz).const_mul _
  refine Integrable.mono' hg ((T.rescale (-z)).continuous_orbit_toNNReal x).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  exact norm_rescale_orbit_le T hM z x (le_of_lt hs)

/-- The Laplace integral `∫₀^∞ e^{-zs} T s x ds`. -/
noncomputable def laplaceIntegral (z : ℂ) (x : X) : X :=
  ∫ s in Ioi (0 : ℝ), Complex.exp (-z * s) • T s.toNNReal x

omit [CompleteSpace X] in
/-- The Laplace integral as an integral of the rescaled semigroup. -/
theorem laplaceIntegral_eq (z : ℂ) (x : X) :
    laplaceIntegral T z x = ∫ s in Ioi (0 : ℝ), T.rescale (-z) s.toNNReal x := by
  refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  simp only [C0Semigroup.rescale_apply, Real.coe_toNNReal s (le_of_lt (show 0 < s from hs))]

/-- **Laplace resolvent on the right half-plane.** If `‖T t‖ ≤ M` for all `t` and `Re z > 0`,
then the Laplace integral `R(z) x = ∫₀^∞ e^{-zs} T s x ds` defines a bounded operator which is a
two-sided inverse of `z + A`, with `‖R(z)‖ ≤ M / Re z`. -/
theorem laplace_resolvent {M : ℝ} (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M) {z : ℂ} (hz : 0 < z.re) :
    ∃ R : X →L[ℂ] X, (∀ x, R x = laplaceIntegral T z x) ∧
      (∀ x, ∃ h : R x ∈ T.negGen.domain, z • R x + T.negGen ⟨R x, h⟩ = x) ∧
      (∀ (y : X) (hy : y ∈ T.negGen.domain), R (z • y + T.negGen ⟨y, hy⟩) = y) ∧
      ‖R‖ ≤ M / z.re := by
  set S := T.rescale (-z) with hSdef
  have hint := integrableOn_rescale_orbit T hM hz
  have hM0 : 0 ≤ M := T.nonneg_of_norm_le (hM 0)
  have hbound : ∀ x : X, ‖∫ s in Ioi (0 : ℝ), S s.toNNReal x‖ ≤ M / z.re * ‖x‖ := by
    intro x
    have hg : IntegrableOn (fun s : ℝ => M * ‖x‖ * Real.exp (-z.re * s)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hz).const_mul _
    calc _ ≤ ∫ s in Ioi (0 : ℝ), M * ‖x‖ * Real.exp (-z.re * s) := by
          refine norm_integral_le_of_norm_le hg ((ae_restrict_iff' measurableSet_Ioi).2
            (Eventually.of_forall fun s hs => ?_))
          exact norm_rescale_orbit_le T hM z x (le_of_lt hs)
      _ = M / z.re * ‖x‖ := by
          rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -z.re < 0)]
          simp only [mul_zero, Real.exp_zero]
          field_simp
  let L : X →ₗ[ℂ] X :=
    { toFun := fun x => ∫ s in Ioi (0 : ℝ), S s.toNNReal x
      map_add' := fun x y => by
        simp only [map_add]
        exact integral_add (hint x) (hint y)
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c _ }
  let R : X →L[ℂ] X := L.mkContinuous (M / z.re) hbound
  have hR : ∀ x, R x = ∫ s in Ioi (0 : ℝ), S s.toNNReal x := fun x => rfl
  have hlim : ∀ x, Tendsto (fun t : ℝ≥0 => S.orbitIntegral x t) atTop (𝓝 (R x)) := fun x =>
    intervalIntegral_tendsto_integral_Ioi 0 (hint x) (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have hshift : ∀ (x : X) (h : ℝ≥0), S h (R x) = R x - S.orbitIntegral x h := by
    intro x h
    have h1 : Tendsto (fun t : ℝ≥0 => S h (S.orbitIntegral x t)) atTop (𝓝 (S h (R x))) :=
      ((S h).continuous.tendsto _).comp (hlim x)
    have h2 : Tendsto (fun t : ℝ≥0 => S h (S.orbitIntegral x t)) atTop
        (𝓝 (R x - S.orbitIntegral x h)) := by
      have hadd : Tendsto (fun t : ℝ≥0 => t + h) atTop atTop :=
        tendsto_atTop_mono (fun t => le_self_add) tendsto_id
      have := ((hlim x).comp hadd).sub_const
        (S.orbitIntegral x h)
      exact this.congr fun t => (S.operator_orbitIntegral x t h).symm
    exact tendsto_nhds_unique h1 h2
  have htend : ∀ x : X, Tendsto (S.diffQuot (R x)) (𝓝[>] 0) (𝓝 (-x)) := by
    intro x
    have h0 := tendsto_slope_nnreal_of_hasDerivAt (S.hasDerivAt_orbitIntegral x 0)
    rw [Real.toNNReal_zero, S.zero_apply] at h0
    refine h0.neg.congr fun h => ?_
    rw [C0Semigroup.diffQuot_apply, hshift, zero_add, S.orbitIntegral_zero, sub_zero,
      sub_sub_cancel_left, smul_neg]
  refine ⟨R, fun x => (hR x).trans (laplaceIntegral_eq T z x).symm, fun x => ?_,
    fun y hy => ?_, LinearMap.mkContinuous_norm_le _ (div_nonneg hM0 hz.le) hbound⟩
  · have hS : R x ∈ S.negGen.domain := S.mem_domain_of_tendsto (htend x)
    have hT : R x ∈ T.negGen.domain := (T.mem_domain_rescale_iff _).1 hS
    refine ⟨hT, ?_⟩
    have e1 := S.negGen_eq_of_tendsto hS (htend x)
    have e2 : S.negGen ⟨R x, hS⟩ = T.negGen ⟨R x, hT⟩ - (-z) • R x := T.negGen_rescale _ hT hS
    rw [e2] at e1
    linear_combination (norm := module) e1
  · have hyS : y ∈ S.negGen.domain := T.mem_domain_rescale _ hy
    have hgen : z • y + T.negGen ⟨y, hy⟩ = S.negGen ⟨y, hyS⟩ := by
      rw [show S.negGen ⟨y, hyS⟩ = T.negGen ⟨y, hy⟩ - (-z) • y from T.negGen_rescale _ hy hyS]
      module
    rw [hgen]
    have h1 := hlim (S.negGen ⟨y, hyS⟩)
    have hzero : Tendsto (fun t : ℝ≥0 => S t y) atTop (𝓝 0) := by
      have he : Tendsto (fun t : ℝ≥0 => M * ‖y‖ * Real.exp (-z.re * t)) atTop (𝓝 0) := by
        have := Real.tendsto_exp_atBot.comp
          ((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop_of_neg
            (neg_neg_of_pos hz))
        simpa using this.const_mul (M * ‖y‖)
      refine squeeze_zero_norm (fun t => ?_) he
      have := norm_rescale_orbit_le T hM z y t.coe_nonneg
      rwa [Real.toNNReal_coe] at this
    have h2 : Tendsto (fun t : ℝ≥0 => S.orbitIntegral (S.negGen ⟨y, hyS⟩) t) atTop (𝓝 y) := by
      have := (tendsto_const_nhds (x := y)).sub hzero
      rw [sub_zero] at this
      refine this.congr fun t => ?_
      have key := S.operator_sub_eq_neg_orbitIntegral hyS t
      rw [← neg_sub, key, neg_neg]
    exact tendsto_nhds_unique h1 h2

end BeurlingKatoRevisited.DuhamelKatoSufficiency
