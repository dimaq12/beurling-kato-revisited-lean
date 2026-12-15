/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Sectorial extension of resolvent bounds and divided-difference transfer

Throughout, `X` is a complex normed space (complete where needed), `D` a submodule of `X` and
`A : D →ₗ[ℂ] X` a linear operator defined on `D` (not assumed closed or bounded).
`IsBoundedInverse A z R` means that `R ∈ 𝓛(X)` is a two-sided inverse of `z + A`.

## Results

* `IsBoundedInverse.unique`: bounded inverses of `z + A` are unique.
* `IsBoundedInverse.perturb`, `IsBoundedInverse.norm_perturb_le` (Neumann perturbation): if `R₀`
  is a bounded inverse of `z₀ + A` with `‖R₀‖ ≤ B` and `|z - z₀| B < 1`, then
  `R₀ (1 + (z - z₀) R₀)⁻¹` is a bounded inverse of `z + A` of norm at most
  `B / (1 - |z - z₀| B)`.
* `imagResolvent_to_sectorial`, `imagResolvent_to_sectorial_arg`: if `‖(iξ + A)⁻¹‖ ≤ C₀ / |ξ|`
  for all real `ξ ≠ 0` and `‖(z + A)⁻¹‖ ≤ M / Re z` for `Re z > 0`, then for every `z ≠ 0` in
  the closed sector `|arg z| ≤ π/2 + arctan (1 / (2 C₀))` (equivalently, a region of the form
  `-(2 C₀ Re z) ≤ |Im z|`), `z + A` has a bounded inverse with
  `‖z (z + A)⁻¹‖ ≤ max 1 M · √(1 + 4 C₀²)`.
* `divDiff`, `C_eval_sub_eq_mul_divDiff`, `divByMonic_eq_divDiff`, `sum_norm_coeff_divDiff_le`:
  the divided-difference polynomial `Q = (P(ζ) - P) / (ζ - X)` and the bound
  `∑ |qⱼ| ≤ ∑ k |pₖ|` for `|ζ| ≤ 1`.
* `isUnit_algebraMap_sub_of_norm_aeval_lt`, `norm_inverse_algebraMap_sub_le`,
  `family_isUnit_and_norm_inverse_le`: in a complete normed `ℂ`-algebra, `‖P(T)‖ ≤ ρ < |P(ζ)|`
  implies that `ζ - T` is invertible with
  `‖(ζ - T)⁻¹‖ ≤ (max_{i < deg P} ‖T^i‖) (∑ k |pₖ|) / (|P(ζ)| - ρ)`.
* `exists_isMaxOn_norm_eval_unitCircle`: `|P|` has a maximum point on the unit circle.
* `eventually_norm_eval_one_sub_le`, `norm_eval_one_pow_le_of_forall_Ioo`,
  `norm_eval_one_pow_le_of_forall_pos`, `norm_eval_one_lt_of_forall_Ioo`: if `T t → 1` strongly
  as `t → 0⁺` and `‖T t‖` is bounded near `0`, then `|w(1)|^N ≤ liminf_{t → 0⁺} ‖w(T t)^N‖`
  on a nontrivial space; in particular a bound `‖w(T t)^N‖ ≤ ρ < |w(ζ)|^N` forces
  `|w(1)| < |w(ζ)|` and `ζ ≠ 1`.
-/

namespace BeurlingKatoRevisited.SectorialExtension

open Complex Polynomial Filter Topology
open scoped Real

section BoundedInverse

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {D : Submodule ℂ X} (A : D →ₗ[ℂ] X)

/-- `R` is a bounded two-sided inverse of the operator `z + A` defined on `D`. -/
structure IsBoundedInverse (z : ℂ) (R : X →L[ℂ] X) : Prop where
  mem : ∀ x, R x ∈ D
  right_inv : ∀ x, z • R x + A ⟨R x, mem x⟩ = x
  left_inv : ∀ y : D, R (z • (y : X) + A y) = y

variable {A}

/-- Composition of operators applied to a vector. -/
lemma mul_app (f g : X →L[ℂ] X) (x : X) : (f * g) x = f (g x) := rfl

/-- Bounded inverses of `z + A` are unique. -/
theorem IsBoundedInverse.unique {z : ℂ} {R₁ R₂ : X →L[ℂ] X}
    (h₁ : IsBoundedInverse A z R₁) (h₂ : IsBoundedInverse A z R₂) : R₁ = R₂ := by
  ext x
  have := h₂.left_inv ⟨R₁ x, h₁.mem x⟩
  simp only at this
  rw [h₁.right_inv x] at this
  exact this.symm

/-- The operator `z + A` applied to `R₀ u` for a bounded inverse `R₀` of `z₀ + A`. -/
lemma IsBoundedInverse.shift_apply {z₀ : ℂ} {R₀ : X →L[ℂ] X}
    (h : IsBoundedInverse A z₀ R₀) (z : ℂ) (u : X) :
    z • R₀ u + A ⟨R₀ u, h.mem u⟩ = u + (z - z₀) • R₀ u := by
  have := h.right_inv u
  rw [sub_smul]
  linear_combination (norm := module) this

variable [CompleteSpace X]

/-- Neumann perturbation: if `R₀` is a bounded inverse of `z₀ + A` with `‖R₀‖ ≤ B` and
`‖z - z₀‖ * B < 1`, then `R₀ (1 + (z - z₀) R₀)⁻¹` is a bounded inverse of `z + A`. -/
theorem IsBoundedInverse.perturb {z₀ z : ℂ} {R₀ : X →L[ℂ] X} {B : ℝ}
    (h : IsBoundedInverse A z₀ R₀) (hB : ‖R₀‖ ≤ B) (hz : ‖z - z₀‖ * B < 1) :
    IsBoundedInverse A z (R₀ * Ring.inverse (1 + (z - z₀) • R₀)) := by
  set S : X →L[ℂ] X := 1 + (z - z₀) • R₀ with hS
  have hnorm : ‖-((z - z₀) • R₀)‖ < 1 := by
    rw [norm_neg]
    calc ‖(z - z₀) • R₀‖ ≤ ‖z - z₀‖ * ‖R₀‖ := (norm_smul (z - z₀) R₀).le
      _ ≤ ‖z - z₀‖ * B := by gcongr
      _ < 1 := hz
  have hunit : IsUnit S := by
    have := isUnit_one_sub_of_norm_lt_one hnorm
    rwa [sub_neg_eq_add] at this
  have hSS : S * Ring.inverse S = 1 := Ring.mul_inverse_cancel S hunit
  have hSS' : Ring.inverse S * S = 1 := Ring.inverse_mul_cancel S hunit
  have hcomm : R₀ * Ring.inverse S = Ring.inverse S * R₀ := by
    have hc : Commute S R₀ := by
      simp only [hS, Commute, SemiconjBy, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
        mul_smul_comm]
    calc R₀ * Ring.inverse S = Ring.inverse S * S * R₀ * Ring.inverse S := by rw [hSS', one_mul]
      _ = Ring.inverse S * R₀ * (S * Ring.inverse S) := by rw [mul_assoc _ S, hc.eq]; noncomm_ring
      _ = Ring.inverse S * R₀ := by rw [hSS, mul_one]
  refine ⟨fun x => h.mem _, ?_, ?_⟩
  · intro x
    change z • R₀ (Ring.inverse S x) + A ⟨R₀ (Ring.inverse S x), _⟩ = x
    rw [h.shift_apply z]
    have := congrArg (fun T : X →L[ℂ] X => T x) hSS
    simpa [hS, add_mul, mul_app] using this
  · intro y
    have h1 : z • (y : X) + A y = (z₀ • (y : X) + A y) + (z - z₀) • (y : X) := by
      rw [sub_smul]; abel
    rw [hcomm, mul_app, h1, map_add, h.left_inv, map_smul]
    have : (y : X) + (z - z₀) • R₀ y = S y := by simp [hS]
    rw [this, ← mul_app, hSS']
    rfl

/-- Norm bound in the Neumann perturbation. -/
theorem IsBoundedInverse.norm_perturb_le {z₀ z : ℂ} {R₀ : X →L[ℂ] X} {B : ℝ}
    (h : IsBoundedInverse A z₀ R₀) (hB : ‖R₀‖ ≤ B) (hz : ‖z - z₀‖ * B < 1) :
    ‖R₀ * Ring.inverse (1 + (z - z₀) • R₀)‖ ≤ B / (1 - ‖z - z₀‖ * B) := by
  have hR := h.perturb hB hz
  set R := R₀ * Ring.inverse (1 + (z - z₀) • R₀)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hpos : 0 < 1 - ‖z - z₀‖ * B := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hB0 hpos.le) fun x => ?_
  -- `y := (1 + (z - z₀) R₀)⁻¹ x` satisfies `y + (z - z₀) R₀ y = x`.
  set y := Ring.inverse (1 + (z - z₀) • R₀) x
  have hRx : R x = R₀ y := rfl
  have hy : y = x - (z - z₀) • R₀ y := by
    have := hR.right_inv x
    have h2 := h.shift_apply z y
    have h3 : z • R₀ y + A ⟨R₀ y, h.mem y⟩ = x := this
    rw [h3] at h2
    rw [h2]; abel
  have h1 : ‖R₀ y‖ ≤ B * ‖x‖ + ‖z - z₀‖ * B * ‖R₀ y‖ := by
    calc ‖R₀ y‖ ≤ B * ‖y‖ := (R₀.le_opNorm y).trans (by gcongr)
      _ ≤ B * (‖x‖ + ‖z - z₀‖ * ‖R₀ y‖) := by
          gcongr
          exact (congrArg norm hy).le.trans ((norm_sub_le _ _).trans (by rw [norm_smul]))
      _ = _ := by ring
  rw [hRx, div_mul_eq_mul_div, le_div_iff₀ hpos]
  nlinarith

end BoundedInverse

section Sectorial

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {D : Submodule ℂ X} {A : D →ₗ[ℂ] X}

/-- Elementary estimate `‖z‖ * (2 C₀) ≤ |Im z| √(1 + 4 C₀²)` when `2 C₀ |Re z| ≤ |Im z|`. -/
lemma norm_mul_two_mul_le {C₀ : ℝ} (hC₀ : 0 < C₀) {z : ℂ} (h : 2 * C₀ * |z.re| ≤ |z.im|) :
    ‖z‖ * (2 * C₀) ≤ |z.im| * √(1 + 4 * C₀ ^ 2) := by
  have hz := Complex.sq_norm_sub_sq_re z
  have hb : 0 ≤ |z.im| * √(1 + 4 * C₀ ^ 2) := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity) hb two_ne_zero]
  simp only [mul_pow]
  rw [Real.sq_sqrt (by positivity), sq_abs]
  have h2 : (2 * C₀ * |z.re|) ^ 2 ≤ |z.im| ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq_abs, sq_abs] at h2
  nlinarith

/-- Elementary estimate `‖z‖ ≤ Re z √(1 + 4 C₀²)` when `|Im z| ≤ 2 C₀ Re z`. -/
lemma norm_le_re_mul_sqrt {C₀ : ℝ} {z : ℂ} (hre : 0 < z.re) (h : |z.im| ≤ 2 * C₀ * z.re) :
    ‖z‖ ≤ z.re * √(1 + 4 * C₀ ^ 2) := by
  have hz := Complex.sq_norm_sub_sq_re z
  have hC : 0 ≤ C₀ := by
    by_contra hc
    push Not at hc
    have : 2 * C₀ * z.re < 0 := by nlinarith
    linarith [abs_nonneg z.im]
  have hb : 0 ≤ z.re * √(1 + 4 * C₀ ^ 2) := by positivity
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hb two_ne_zero, mul_pow,
    Real.sq_sqrt (by positivity)]
  have h2 : |z.im| ^ 2 ≤ (2 * C₀ * z.re) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2
  nlinarith

/-- Sectorial extension of resolvent bounds. Assume that `iξ + A` has a bounded inverse of norm
at most `C₀ / |ξ|` for every real `ξ ≠ 0`, and that `z + A` has a bounded inverse of norm at most
`M / Re z` whenever `Re z > 0`. Then for every `z ≠ 0` in the closed sector
`Re z ≥ -|Im z| / (2 C₀)` (that is, `|arg z| ≤ π/2 + arctan (1 / (2 C₀))`), the operator `z + A`
has a bounded inverse `R` with `‖z‖ ‖R‖ ≤ max 1 M · √(1 + 4 C₀²)`. -/
theorem imagResolvent_to_sectorial {C₀ M : ℝ} (hC₀ : 0 < C₀)
    (hI : ∀ ξ : ℝ, ξ ≠ 0 → ∃ R : X →L[ℂ] X,
      IsBoundedInverse A ((ξ : ℂ) * I) R ∧ ‖R‖ ≤ C₀ / |ξ|)
    (hH : ∀ z : ℂ, 0 < z.re → ∃ R : X →L[ℂ] X, IsBoundedInverse A z R ∧ ‖R‖ ≤ M / z.re)
    {z : ℂ} (hz : z ≠ 0) (hsec : -(2 * C₀ * z.re) ≤ |z.im|) :
    ∃ R : X →L[ℂ] X, IsBoundedInverse A z R ∧
      ‖z‖ * ‖R‖ ≤ max 1 M * √(1 + 4 * C₀ ^ 2) := by
  have hsq : 0 ≤ √(1 + 4 * C₀ ^ 2) := Real.sqrt_nonneg _
  by_cases hA : z.im ≠ 0 ∧ 2 * C₀ * |z.re| ≤ |z.im|
  · -- Neumann perturbation around `i Im z`.
    rcases hA with ⟨him, hle⟩
    set ξ := z.im
    have hξ : 0 < |ξ| := abs_pos.mpr him
    rcases hI ξ him with ⟨R₀, hR₀, hB⟩
    have hdiff : z - (ξ : ℂ) * I = (z.re : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im z]
      ring
    have hnd : ‖z - (ξ : ℂ) * I‖ = |z.re| := by rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    have hhalf : ‖z - (ξ : ℂ) * I‖ * (C₀ / |ξ|) ≤ 1 / 2 := by
      rw [hnd, mul_div_assoc', div_le_iff₀ hξ]
      linarith
    have hlt : ‖z - (ξ : ℂ) * I‖ * (C₀ / |ξ|) < 1 := by linarith
    refine ⟨_, hR₀.perturb hB hlt, ?_⟩
    have hnorm := hR₀.norm_perturb_le hB hlt
    have hR : ‖R₀ * Ring.inverse (1 + (z - (ξ : ℂ) * I) • R₀)‖ ≤ 2 * C₀ / |ξ| := by
      refine hnorm.trans ?_
      have hpos : 0 < 1 - ‖z - (ξ : ℂ) * I‖ * (C₀ / |ξ|) := by linarith
      rw [div_le_div_iff₀ hpos hξ]
      have : 0 ≤ C₀ / |ξ| * |ξ| := by positivity
      rw [div_mul_cancel₀ _ hξ.ne'] at this ⊢
      nlinarith
    calc ‖z‖ * ‖R₀ * Ring.inverse (1 + (z - (ξ : ℂ) * I) • R₀)‖
        ≤ ‖z‖ * (2 * C₀ / |ξ|) := by gcongr
      _ = ‖z‖ * (2 * C₀) / |ξ| := by ring
      _ ≤ |ξ| * √(1 + 4 * C₀ ^ 2) / |ξ| :=
          div_le_div_of_nonneg_right (norm_mul_two_mul_le hC₀ hle) hξ.le
      _ = √(1 + 4 * C₀ ^ 2) := by field_simp
      _ ≤ max 1 M * √(1 + 4 * C₀ ^ 2) :=
          le_mul_of_one_le_left hsq (le_max_left _ _)
  · -- Half-plane bound.
    have hre : 0 < z.re ∧ |z.im| ≤ 2 * C₀ * z.re := by
      by_cases him : z.im = 0
      · have hre0 : z.re ≠ 0 := by
          intro h; exact hz (Complex.ext h him)
        rw [him, abs_zero] at hsec ⊢
        have : 0 ≤ z.re := by
          by_contra hc; push Not at hc; nlinarith
        have hpos : 0 < z.re := lt_of_le_of_ne this (Ne.symm hre0)
        exact ⟨hpos, by positivity⟩
      · have h2 : |z.im| < 2 * C₀ * |z.re| := by
          push Not at hA; exact hA him
        rcases le_or_gt z.re 0 with h | h
        · rw [abs_of_nonpos h] at h2; linarith
        · rw [abs_of_pos h] at h2; exact ⟨h, h2.le⟩
    rcases hre with ⟨hre, hle⟩
    rcases hH z hre with ⟨R, hR, hB⟩
    refine ⟨R, hR, ?_⟩
    have hz' := norm_le_re_mul_sqrt hre hle
    calc ‖z‖ * ‖R‖ ≤ z.re * √(1 + 4 * C₀ ^ 2) * (M / z.re) :=
          mul_le_mul hz' hB (norm_nonneg _) (by positivity)
      _ = M * √(1 + 4 * C₀ ^ 2) := by field_simp
      _ ≤ max 1 M * √(1 + 4 * C₀ ^ 2) := by gcongr; exact le_max_right _ _

/-- The closed sector `|arg z| ≤ π/2 + arctan (1 / (2 C₀))` lies in the region
`-(2 C₀ Re z) ≤ |Im z|`. -/
theorem neg_two_mul_re_le_abs_im_of_abs_arg_le {C₀ : ℝ} (hC₀ : 0 < C₀) {z : ℂ}
    (h : |arg z| ≤ π / 2 + Real.arctan (1 / (2 * C₀))) : -(2 * C₀ * z.re) ≤ |z.im| := by
  have hre : z.re = ‖z‖ * Real.cos |arg z| := by rw [Real.cos_abs, norm_mul_cos_arg]
  have him : |z.im| = ‖z‖ * Real.sin |arg z| := by
    rw [← norm_mul_sin_arg, abs_mul, abs_norm]
    congr 1
    rcases le_total 0 (arg z) with hθ | hθ
    · rw [abs_of_nonneg hθ, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ (arg_le_pi z))]
    · rw [abs_of_nonpos hθ, abs_of_nonpos
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ (neg_pi_lt_arg z).le), Real.sin_neg]
  have hφ0 : 0 ≤ |arg z| := abs_nonneg _
  have hφπ : |arg z| ≤ π := abs_arg_le_pi z
  rw [hre, him]
  generalize |arg z| = φ at *
  suffices hs : -(2 * C₀ * Real.cos φ) ≤ Real.sin φ by nlinarith [norm_nonneg z]
  rcases le_or_gt φ (π / 2) with h1 | h1
  · have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
    have := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ
    nlinarith
  · have hφeq : φ = (φ - π / 2) + π / 2 := by ring
    rw [hφeq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have hψ1 : φ - π / 2 ≤ Real.arctan (1 / (2 * C₀)) := by linarith
    have hψ2 : φ - π / 2 < π / 2 := hψ1.trans_lt (Real.arctan_lt_pi_div_two _)
    have hcos : 0 < Real.cos (φ - π / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ2⟩
    have htan : Real.tan (φ - π / 2) ≤ 1 / (2 * C₀) := by
      rcases hψ1.lt_or_eq with h2 | h2
      · have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith)
          (Real.arctan_lt_pi_div_two _) h2
        rw [Real.tan_arctan] at this
        exact this.le
      · rw [h2, Real.tan_arctan]
    rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcos (by positivity)] at htan
    nlinarith

/-- Angle form of `imagResolvent_to_sectorial`: on the closed sector
`|arg z| ≤ π/2 + arctan (1 / (2 C₀))`, `z ≠ 0`, the operator `z + A` has a bounded inverse `R`
with `‖z‖ ‖R‖ ≤ max 1 M · √(1 + 4 C₀²)`. -/
theorem imagResolvent_to_sectorial_arg {C₀ M : ℝ} (hC₀ : 0 < C₀)
    (hI : ∀ ξ : ℝ, ξ ≠ 0 → ∃ R : X →L[ℂ] X,
      IsBoundedInverse A ((ξ : ℂ) * I) R ∧ ‖R‖ ≤ C₀ / |ξ|)
    (hH : ∀ z : ℂ, 0 < z.re → ∃ R : X →L[ℂ] X, IsBoundedInverse A z R ∧ ‖R‖ ≤ M / z.re)
    {z : ℂ} (hz : z ≠ 0) (harg : |arg z| ≤ π / 2 + Real.arctan (1 / (2 * C₀))) :
    ∃ R : X →L[ℂ] X, IsBoundedInverse A z R ∧
      ‖z‖ * ‖R‖ ≤ max 1 M * √(1 + 4 * C₀ ^ 2) :=
  imagResolvent_to_sectorial hC₀ hI hH hz (neg_two_mul_re_le_abs_im_of_abs_arg_le hC₀ harg)

end Sectorial

section DividedDifference

/-- The divided-difference polynomial `Q(z) = (P(ζ) - P(z)) / (ζ - z)`, written explicitly as
`∑ₖ pₖ ∑_{i<k} z^i ζ^(k-1-i)`. -/
noncomputable def divDiff (P : ℂ[X]) (ζ : ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    C (P.coeff k) * ∑ i ∈ Finset.range k, X ^ i * C ζ ^ (k - 1 - i)

/-- The polynomial identity `P(ζ) - P = (ζ - X) Q`. -/
theorem C_eval_sub_eq_mul_divDiff (P : ℂ[X]) (ζ : ℂ) :
    C (P.eval ζ) - P = (C ζ - X) * divDiff P ζ := by
  have h2 := P.as_sum_range_C_mul_X_pow
  calc C (P.eval ζ) - P
      = ∑ k ∈ Finset.range (P.natDegree + 1), C (P.coeff k) * (C ζ ^ k - X ^ k) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← h2, eval_eq_sum_range, map_sum]
        simp only [map_mul, map_pow]
    _ = (C ζ - X) * divDiff P ζ := by
        rw [divDiff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_left_comm, (Commute.all X (C ζ)).mul_neg_geom_sum₂]

/-- The divided-difference polynomial is the quotient of `P` by `X - ζ`. -/
theorem divByMonic_eq_divDiff (P : ℂ[X]) (ζ : ℂ) : P /ₘ (X - C ζ) = divDiff P ζ := by
  refine (div_modByMonic_unique (divDiff P ζ) (C (P.eval ζ)) (monic_X_sub_C ζ) ⟨?_, ?_⟩).1
  · have := C_eval_sub_eq_mul_divDiff P ζ
    linear_combination this
  · rw [degree_X_sub_C]
    exact (degree_C_le).trans_lt (by norm_num)

/-- Expanded form of the divided-difference polynomial. -/
theorem divDiff_eq_sum (P : ℂ[X]) (ζ : ℂ) :
    divDiff P ζ = ∑ k ∈ Finset.range (P.natDegree + 1), ∑ i ∈ Finset.range k,
      C (P.coeff k * ζ ^ (k - 1 - i)) * X ^ i := by
  rw [divDiff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C_mul, C_pow]
  ring

/-- Coefficients of the divided-difference polynomial. -/
theorem coeff_divDiff (P : ℂ[X]) (ζ : ℂ) (j : ℕ) :
    (divDiff P ζ).coeff j = ∑ k ∈ Finset.range (P.natDegree + 1), ∑ i ∈ Finset.range k,
      if j = i then P.coeff k * ζ ^ (k - 1 - i) else 0 := by
  rw [divDiff_eq_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul_X_pow]

/-- The divided-difference polynomial has degree less than `natDegree P`. -/
theorem coeff_divDiff_eq_zero (P : ℂ[X]) (ζ : ℂ) {j : ℕ} (hj : P.natDegree ≤ j) :
    (divDiff P ζ).coeff j = 0 := by
  rw [coeff_divDiff]
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hk hi
  rw [ite_eq_right_iff]
  intro h
  omega

/-- `ℓ¹` bound for the coefficients of the divided difference when `‖ζ‖ ≤ 1`:
`∑ⱼ |qⱼ| ≤ ∑ₖ k |pₖ|`. -/
theorem sum_norm_coeff_divDiff_le (P : ℂ[X]) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ∑ j ∈ Finset.range P.natDegree, ‖(divDiff P ζ).coeff j‖ ≤
      ∑ k ∈ Finset.range (P.natDegree + 1), (k : ℝ) * ‖P.coeff k‖ := by
  have key : ∀ k i : ℕ, ∑ j ∈ Finset.range P.natDegree,
      ‖if j = i then P.coeff k * ζ ^ (k - 1 - i) else 0‖ ≤ ‖P.coeff k‖ := by
    intro k i
    have : (fun j => ‖if j = i then P.coeff k * ζ ^ (k - 1 - i) else 0‖) =
        fun j => if j = i then ‖P.coeff k * ζ ^ (k - 1 - i)‖ else 0 := by
      ext j; split_ifs <;> simp
    rw [this, Finset.sum_ite_eq']
    have h1 : ‖P.coeff k * ζ ^ (k - 1 - i)‖ ≤ ‖P.coeff k‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hζ)
    split_ifs
    · exact h1
    · exact norm_nonneg _
  calc ∑ j ∈ Finset.range P.natDegree, ‖(divDiff P ζ).coeff j‖
      ≤ ∑ j ∈ Finset.range P.natDegree, ∑ k ∈ Finset.range (P.natDegree + 1),
          ∑ i ∈ Finset.range k, ‖if j = i then P.coeff k * ζ ^ (k - 1 - i) else 0‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [coeff_divDiff]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_sum_le _ _)
    _ = ∑ k ∈ Finset.range (P.natDegree + 1), ∑ i ∈ Finset.range k,
          ∑ j ∈ Finset.range P.natDegree,
            ‖if j = i then P.coeff k * ζ ^ (k - 1 - i) else 0‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1), ∑ i ∈ Finset.range k, ‖P.coeff k‖ :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => key k i
    _ = _ := by simp

/-- In a monoid, if both `a * q` and `q * a` are units, then `a` is a unit. -/
theorem isUnit_of_isUnit_mul_of_isUnit_mul {M : Type*} [Monoid M] {a q : M}
    (h₁ : IsUnit (a * q)) (h₂ : IsUnit (q * a)) : IsUnit a := by
  rcases h₁ with ⟨u, hu⟩
  rcases h₂ with ⟨v, hv⟩
  have hr : a * (q * ↑u⁻¹) = 1 := by rw [← mul_assoc, ← hu, Units.mul_inv]
  have hl : (↑v⁻¹ * q) * a = 1 := by rw [mul_assoc, ← hv, Units.inv_mul]
  have heq := left_inv_eq_right_inv hl hr
  exact ⟨⟨a, q * ↑u⁻¹, hr, by rw [← heq]; exact hl⟩, rfl⟩

variable {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℂ 𝓐]

/-- Operator form of the divided-difference identity: `P(ζ) - P(T) = (ζ - T) Q(T)`. -/
theorem algebraMap_eval_sub_aeval_eq_mul (P : ℂ[X]) (ζ : ℂ) (T : 𝓐) :
    algebraMap ℂ 𝓐 (P.eval ζ) - aeval T P = (algebraMap ℂ 𝓐 ζ - T) * aeval T (divDiff P ζ) := by
  have := congrArg (aeval T) (C_eval_sub_eq_mul_divDiff P ζ)
  simpa only [map_sub, map_mul, aeval_C, aeval_X] using this

/-- Operator form of the divided-difference identity: `P(ζ) - P(T) = Q(T) (ζ - T)`. -/
theorem algebraMap_eval_sub_aeval_eq_mul' (P : ℂ[X]) (ζ : ℂ) (T : 𝓐) :
    algebraMap ℂ 𝓐 (P.eval ζ) - aeval T P = aeval T (divDiff P ζ) * (algebraMap ℂ 𝓐 ζ - T) := by
  have := congrArg (aeval T) ((C_eval_sub_eq_mul_divDiff P ζ).trans (mul_comm _ _))
  simpa only [map_sub, map_mul, aeval_C, aeval_X] using this

/-- Norm bound for `Q(T)`: if `‖ζ‖ ≤ 1` and `‖T^i‖ ≤ M` for `i < deg P`, then
`‖Q(T)‖ ≤ M ∑ₖ k |pₖ|`. -/
theorem norm_aeval_divDiff_le (P : ℂ[X]) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (T : 𝓐) {M : ℝ}
    (hT : ∀ i < P.natDegree, ‖T ^ i‖ ≤ M) :
    ‖aeval T (divDiff P ζ)‖ ≤
      M * ∑ k ∈ Finset.range (P.natDegree + 1), (k : ℝ) * ‖P.coeff k‖ := by
  rw [divDiff_eq_sum, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mem_range] at hk
  calc ∑ i ∈ Finset.range k, ‖aeval T (C (P.coeff k * ζ ^ (k - 1 - i)) * X ^ i)‖
      ≤ ∑ i ∈ Finset.range k, ‖P.coeff k‖ * M := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [map_mul, aeval_C, aeval_X_pow, ← Algebra.smul_def, norm_smul, norm_mul, norm_pow]
        have h1 : ‖ζ‖ ^ (k - 1 - i) ≤ 1 := pow_le_one₀ (norm_nonneg _) hζ
        have h2 := hT i (by omega)
        have h3 : 0 ≤ ‖T ^ i‖ := norm_nonneg _
        calc ‖P.coeff k‖ * ‖ζ‖ ^ (k - 1 - i) * ‖T ^ i‖ ≤ ‖P.coeff k‖ * 1 * M := by gcongr
          _ = _ := by ring
    _ = M * ((k : ℝ) * ‖P.coeff k‖) := by simp; ring

/-- Divided-difference transfer of invertibility: if `‖P(T)‖ ≤ ρ < |P(ζ)|`, then `ζ - T` is
invertible. -/
theorem isUnit_algebraMap_sub_of_norm_aeval_lt [CompleteSpace 𝓐] (P : ℂ[X]) (ζ : ℂ) (T : 𝓐)
    {ρ : ℝ} (hρ : ‖aeval T P‖ ≤ ρ) (hlt : ρ < ‖P.eval ζ‖) :
    IsUnit (algebraMap ℂ 𝓐 ζ - T) := by
  set c := P.eval ζ
  have hc : c ≠ 0 := by
    intro h; rw [h, norm_zero] at hlt; linarith [norm_nonneg (aeval T P)]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hsmall : ‖c⁻¹ • aeval T P‖ < 1 := by
    rw [norm_smul, norm_inv, inv_mul_lt_iff₀ hcpos, mul_one]
    exact hρ.trans_lt hlt
  have hU : IsUnit (algebraMap ℂ 𝓐 c - aeval T P) := by
    have h1 : algebraMap ℂ 𝓐 c - aeval T P =
        algebraMap ℂ 𝓐 c * (1 - c⁻¹ • aeval T P) := by
      rw [mul_sub, mul_one, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [h1]
    exact ((isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ 𝓐)).mul
      (isUnit_one_sub_of_norm_lt_one hsmall)
  refine isUnit_of_isUnit_mul_of_isUnit_mul (q := aeval T (divDiff P ζ)) ?_ ?_
  · rwa [← algebraMap_eval_sub_aeval_eq_mul]
  · rwa [← algebraMap_eval_sub_aeval_eq_mul']

/-- Divided-difference resolvent bound: if `‖ζ‖ ≤ 1`, `‖T^i‖ ≤ M` for `i < deg P` and
`‖P(T)‖ ≤ ρ < |P(ζ)|`, then `‖(ζ - T)⁻¹‖ ≤ M (∑ₖ k |pₖ|) / (|P(ζ)| - ρ)`. -/
theorem norm_inverse_algebraMap_sub_le [CompleteSpace 𝓐] (P : ℂ[X]) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (T : 𝓐) {ρ M : ℝ} (hT : ∀ i < P.natDegree, ‖T ^ i‖ ≤ M) (hρ : ‖aeval T P‖ ≤ ρ)
    (hlt : ρ < ‖P.eval ζ‖) :
    ‖Ring.inverse (algebraMap ℂ 𝓐 ζ - T)‖ ≤
      M * (∑ k ∈ Finset.range (P.natDegree + 1), (k : ℝ) * ‖P.coeff k‖) / (‖P.eval ζ‖ - ρ) := by
  have ha := isUnit_algebraMap_sub_of_norm_aeval_lt P ζ T hρ hlt
  set a := algebraMap ℂ 𝓐 ζ - T
  set W := Ring.inverse a
  set q := aeval T (divDiff P ζ)
  set c := P.eval ζ
  have hWa : W * a = 1 := Ring.inverse_mul_cancel a ha
  have h1 : W * (algebraMap ℂ 𝓐 c - aeval T P) = q := by
    rw [algebraMap_eval_sub_aeval_eq_mul, ← mul_assoc, hWa, one_mul]
  have h2 : c • W = q + W * aeval T P := by
    rw [Algebra.smul_def, Algebra.commutes, ← h1, mul_sub]; abel
  have h3 : ‖c‖ * ‖W‖ ≤ ‖q‖ + ‖W‖ * ρ := by
    rw [← norm_smul, h2]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_mul_le _ _).trans ?_))
    exact mul_le_mul_of_nonneg_left hρ (norm_nonneg _)
  have hq := norm_aeval_divDiff_le P hζ T hT
  have hpos : 0 < ‖c‖ - ρ := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith

/-- Uniform version for a family `T t`, `t ∈ J`: if `‖P(T t)‖ ≤ ρ < |P(ζ)|` and
`‖(T t)^i‖ ≤ M` for `i < deg P`, then every `ζ - T t` is invertible with a uniform bound. -/
theorem family_isUnit_and_norm_inverse_le [CompleteSpace 𝓐] {ι : Type*} (J : Set ι)
    (T : ι → 𝓐) (P : ℂ[X]) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {ρ M : ℝ}
    (hT : ∀ t ∈ J, ∀ i < P.natDegree, ‖T t ^ i‖ ≤ M) (hρ : ∀ t ∈ J, ‖aeval (T t) P‖ ≤ ρ)
    (hlt : ρ < ‖P.eval ζ‖) :
    ∀ t ∈ J, IsUnit (algebraMap ℂ 𝓐 ζ - T t) ∧ ‖Ring.inverse (algebraMap ℂ 𝓐 ζ - T t)‖ ≤
      M * (∑ k ∈ Finset.range (P.natDegree + 1), (k : ℝ) * ‖P.coeff k‖) / (‖P.eval ζ‖ - ρ) :=
  fun t ht => ⟨isUnit_algebraMap_sub_of_norm_aeval_lt P ζ (T t) (hρ t ht) hlt,
    norm_inverse_algebraMap_sub_le P hζ (T t) (hT t ht) (hρ t ht) hlt⟩

/-- The modulus of a polynomial has a maximum point on the unit circle. -/
theorem exists_isMaxOn_norm_eval_unitCircle (P : ℂ[X]) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ ‖P.eval ζ‖ := by
  rcases (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (P.continuous.norm.continuousOn) with
    ⟨ζ, hζ, hmax⟩
  refine ⟨ζ, by simpa using hζ, fun z hz => ?_⟩
  exact hmax (show z ∈ Metric.sphere (0 : ℂ) 1 by simpa using hz)

/-- A point where `|P|` is strictly larger than `|P(1)|` differs from `1`. -/
theorem ne_one_of_norm_eval_one_lt {P : ℂ[X]} {ζ : ℂ} (h : ‖P.eval 1‖ < ‖P.eval ζ‖) : ζ ≠ 1 := by
  rintro rfl
  exact lt_irrefl _ h

end DividedDifference

section Detection

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- If `T t → 1` strongly along `l` and `‖T t‖` is eventually bounded, then
`(T t)^k → 1` strongly along `l`. -/
theorem tendsto_pow_apply {ι : Type*} {l : Filter ι} {T : ι → X →L[ℂ] X} {K : ℝ}
    (hK : ∀ᶠ t in l, ‖T t‖ ≤ K) (hs : ∀ x, Tendsto (fun t => T t x) l (𝓝 x)) (k : ℕ) (x : X) :
    Tendsto (fun t => (T t ^ k) x) l (𝓝 x) := by
  induction k with
  | zero => simpa using tendsto_const_nhds
  | succ k ih =>
    rw [tendsto_iff_norm_sub_tendsto_zero] at ih ⊢
    have h2 := tendsto_iff_norm_sub_tendsto_zero.1 (hs x)
    have hg : Tendsto (fun t => K * ‖(T t ^ k) x - x‖ + ‖T t x - x‖) l (𝓝 0) := by
      simpa using (ih.const_mul K).add h2
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hg
    filter_upwards [hK] with t ht
    have : (T t ^ (k + 1)) x - x = T t ((T t ^ k) x - x) + (T t x - x) := by
      rw [pow_succ', mul_app, map_sub]; abel
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact ((T t).le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

/-- Under the same hypotheses, `P(T t) x → P(1) x` for every polynomial `P`. -/
theorem tendsto_aeval_apply {ι : Type*} {l : Filter ι} {T : ι → X →L[ℂ] X} {K : ℝ}
    (hK : ∀ᶠ t in l, ‖T t‖ ≤ K) (hs : ∀ x, Tendsto (fun t => T t x) l (𝓝 x)) (P : ℂ[X])
    (x : X) : Tendsto (fun t => aeval (T t) P x) l (𝓝 (P.eval 1 • x)) := by
  have hlim : P.eval 1 • x = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i • x := by
    rw [eval_eq_sum_range, Finset.sum_smul]
    simp
  rw [hlim]
  have : (fun t => aeval (T t) P x) =
      fun t => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i • (T t ^ i) x := by
    ext t
    rw [aeval_eq_sum_range, _root_.sum_apply]
    rfl
  rw [this]
  exact tendsto_finsetSum _ fun i _ => (tendsto_pow_apply hK hs i x).const_smul _

/-- Lower semicontinuity at `1`: for every `ε > 0`, eventually `|P(1)| - ε ≤ ‖P(T t)‖`. -/
theorem eventually_norm_eval_one_sub_le [Nontrivial X] {ι : Type*} {l : Filter ι}
    {T : ι → X →L[ℂ] X} {K : ℝ} (hK : ∀ᶠ t in l, ‖T t‖ ≤ K)
    (hs : ∀ x, Tendsto (fun t => T t x) l (𝓝 x)) (P : ℂ[X]) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, ‖P.eval 1‖ - ε ≤ ‖aeval (T t) P‖ := by
  rcases exists_ne (0 : X) with ⟨x, hx⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hlim := (tendsto_aeval_apply hK hs P x).norm
  rw [norm_smul] at hlim
  have hlt : (‖P.eval 1‖ - ε) * ‖x‖ < ‖P.eval 1‖ * ‖x‖ := by
    have := mul_lt_mul_of_pos_right (show ‖P.eval 1‖ - ε < ‖P.eval 1‖ by linarith) hxpos
    exact this
  filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with t ht
  have h1 : ‖aeval (T t) P x‖ ≤ ‖aeval (T t) P‖ * ‖x‖ := (aeval (T t) P).le_opNorm x
  exact le_of_mul_le_mul_right (ht.le.trans h1) hxpos

/-- If `‖P(T t)‖ ≤ S` eventually along a nontrivial filter, then `|P(1)| ≤ S`. -/
theorem norm_eval_one_le_of_eventually [Nontrivial X] {ι : Type*} {l : Filter ι} [l.NeBot]
    {T : ι → X →L[ℂ] X} {K : ℝ} (hK : ∀ᶠ t in l, ‖T t‖ ≤ K)
    (hs : ∀ x, Tendsto (fun t => T t x) l (𝓝 x)) (P : ℂ[X]) {S : ℝ}
    (hS : ∀ᶠ t in l, ‖aeval (T t) P‖ ≤ S) : ‖P.eval 1‖ ≤ S := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rcases ((eventually_norm_eval_one_sub_le hK hs P hε).and hS).exists with ⟨t, h1, h2⟩
  linarith

/-- Power form along `t → 0⁺`: if `T t → 1` strongly as `t → 0⁺` and `‖T t‖` is bounded
near `0`, then for every `ε > 0`, eventually `|w(1)|^N - ε ≤ ‖w(T t)^N‖`. -/
theorem eventually_norm_eval_one_pow_sub_le [Nontrivial X] {T : ℝ → X →L[ℂ] X} {K : ℝ}
    (hK : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖T t‖ ≤ K)
    (hs : ∀ x, Tendsto (fun t => T t x) (𝓝[>] (0 : ℝ)) (𝓝 x)) (w : ℂ[X]) (N : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖w.eval 1‖ ^ N - ε ≤ ‖(aeval (T t) w) ^ N‖ := by
  have := eventually_norm_eval_one_sub_le hK hs (w ^ N) hε
  simpa only [eval_pow, norm_pow, map_pow] using this

/-- Local form: if `‖w(T t)^N‖ ≤ S` for all `t ∈ (0, δ)`, then `|w(1)|^N ≤ S`. -/
theorem norm_eval_one_pow_le_of_forall_Ioo [Nontrivial X] {T : ℝ → X →L[ℂ] X} {K : ℝ}
    (hK : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖T t‖ ≤ K)
    (hs : ∀ x, Tendsto (fun t => T t x) (𝓝[>] (0 : ℝ)) (𝓝 x)) (w : ℂ[X]) (N : ℕ)
    {δ S : ℝ} (hδ : 0 < δ) (hS : ∀ t ∈ Set.Ioo 0 δ, ‖(aeval (T t) w) ^ N‖ ≤ S) :
    ‖w.eval 1‖ ^ N ≤ S := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖aeval (T t) (w ^ N)‖ ≤ S := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    simpa only [map_pow] using hS t ht
  have := norm_eval_one_le_of_eventually hK hs (w ^ N) hev
  simpa only [eval_pow, norm_pow] using this

/-- Global form: if `‖w(T t)^N‖ ≤ S` for all `t > 0`, then `|w(1)|^N ≤ S`. -/
theorem norm_eval_one_pow_le_of_forall_pos [Nontrivial X] {T : ℝ → X →L[ℂ] X} {K : ℝ}
    (hK : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖T t‖ ≤ K)
    (hs : ∀ x, Tendsto (fun t => T t x) (𝓝[>] (0 : ℝ)) (𝓝 x)) (w : ℂ[X]) (N : ℕ) {S : ℝ}
    (hS : ∀ t, 0 < t → ‖(aeval (T t) w) ^ N‖ ≤ S) : ‖w.eval 1‖ ^ N ≤ S :=
  norm_eval_one_pow_le_of_forall_Ioo hK hs w N one_pos fun t ht => hS t ht.1

/-- Automatic separation: if `‖w(T t)^N‖ ≤ ρ` on `(0, δ)` and `ρ < |w(ζ)|^N`, then
`|w(1)| < |w(ζ)|`, so in particular `ζ ≠ 1`. -/
theorem norm_eval_one_lt_of_forall_Ioo [Nontrivial X] {T : ℝ → X →L[ℂ] X} {K : ℝ}
    (hK : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖T t‖ ≤ K)
    (hs : ∀ x, Tendsto (fun t => T t x) (𝓝[>] (0 : ℝ)) (𝓝 x)) (w : ℂ[X]) (N : ℕ)
    {δ ρ : ℝ} (hδ : 0 < δ) (hS : ∀ t ∈ Set.Ioo 0 δ, ‖(aeval (T t) w) ^ N‖ ≤ ρ) {ζ : ℂ}
    (hρ : ρ < ‖w.eval ζ‖ ^ N) : ‖w.eval 1‖ < ‖w.eval ζ‖ ∧ ζ ≠ 1 := by
  have h1 := (norm_eval_one_pow_le_of_forall_Ioo hK hs w N hδ hS).trans_lt hρ
  have h2 : ‖w.eval 1‖ < ‖w.eval ζ‖ := lt_of_pow_lt_pow_left₀ N (norm_nonneg _) h1
  exact ⟨h2, by rintro rfl; exact lt_irrefl _ h2⟩

end Detection


end BeurlingKatoRevisited.SectorialExtension
