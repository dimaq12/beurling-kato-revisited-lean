/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import BeurlingKatoRevisited.ComplexC0Semigroup
import BeurlingKatoRevisited.DuhamelKatoSufficiency
import BeurlingKatoRevisited.SectorialExtension
import BeurlingKatoRevisited.TwoPointCauchyNecessity
import BeurlingKatoRevisited.LaplaceUniqueness

/-!
# The Dunford–Cauchy two-point representation for sectorial `C₀`-semigroups

Let `T(t) = e^{-tA}` be a `C₀`-semigroup on a complex Banach space `X` with `‖T(t)‖ ≤ M`, whose
negative generator `A` is sectorial of angle `θ < ψ < π/2` in the sense of `IsSectorial`:
for every `z ≠ 0` with `|arg z| ≤ π - θ`, the operator `z + A` has a bounded inverse `R` with
`‖z‖ ‖R‖ ≤ Msec` (the point `0` need not belong to the resolvent set of `A`). Write
`plusRes A z = (z + A)⁻¹`, `res A λ = (λ - A)⁻¹ = -(-λ + A)⁻¹` and
`Jop A t = t⁻¹ (t⁻¹ + A)⁻¹ = (1 + tA)⁻¹`. This file removes the representation hypothesis `hrep`
of `TwoPointCauchyNecessity` for such semigroups.

## Results

* `IsSectorial.hasDerivAt`: `z ↦ (z + A)⁻¹` is holomorphic on the open sector, with derivative
  `-(z + A)⁻²` (resolvent identity `isBoundedInverse_sub_eq`).
* `integral_line_eq_of_strip`: Cauchy's theorem on a horizontal strip with exponential decay at
  both ends (from the rectangle theorem); in logarithmic coordinates `λ = e^{x + iφ}` it rotates
  ray integrals (`rayIntegral_eq_integral_lineFun`).
* `integral_lineFun_sP_pos`, `integral_lineFun_sP_neg`: the elementary ray integrals of
  `(λ - 1)⁻¹ - (λ + p)⁻¹` (logarithmic primitive).
* `IsSectorial.sectorBoundaryIntegral_kdiff` (resolvent contour identity): for `a, b > 0`,
  `(2πi)⁻¹ ∫_{∂Σ_ψ} ((1 + aλ)⁻¹ - (1 + bλ)⁻¹) (λ - A)⁻¹ dλ = (1 + aA)⁻¹ - (1 + bA)⁻¹`.
  The poles `-1/a`, `-1/b` are split off explicitly by the resolvent identity; the rest,
  holomorphic off the sector, is rotated from the ray `arg λ = ψ` to `arg λ = 2π - ψ` through the
  negative axis.
* `IsSectorial.laplace_twoPoint` (Fubini): the Laplace transform in `s` of
  `(2πi)⁻¹ ∫_{∂Σ_ψ} (e^{-sλ} - (1 + tλ)⁻¹) (λ - A)⁻¹ dλ` equals `(z + A)⁻¹ - z⁻¹ (1 + tA)⁻¹`.
* `IsSectorial.operator_sub_Jop_eq`: by uniqueness of Laplace transforms, for all `s, t > 0`,
  `T(s) - (1 + tA)⁻¹ = (2πi)⁻¹ ∫_{∂Σ_ψ} (e^{-sλ} - (1 + tλ)⁻¹) (λ - A)⁻¹ dλ`.
* `sectorial_rayResolventBound` (ray bounds and `‖(1 + tA)⁻¹‖ ≤ Msec`) and
  `sectorial_twoPoint_cauchy_rep` (the hypothesis `hrep` in exactly the form used by
  `TwoPointCauchyNecessity.exists_geometric_bound`).
* `global_necessity`: if `θ < π/2` and `|w(1)| < ‖w‖_∞`, then
  `‖w(T(t))^N‖ ≤ C η^N` for all `N` and `t > 0`, with `0 < η < ‖w‖_∞`;
  `eventually_sup_root_lt_discNorm_of_sectorial` is the corresponding root test.
-/

namespace BeurlingKatoRevisited.DunfordTwoPointBridge

noncomputable section

open Complex Set MeasureTheory Filter Topology
open scoped Interval
open BeurlingKatoRevisited.SectorialExtension BeurlingKatoRevisited.TwoPointCauchyNecessity
open BeurlingKatoRevisited.ComplexC0Semigroup BeurlingKatoRevisited.DuhamelKatoSufficiency
open BeurlingKatoRevisited.LaplaceUniqueness

/-! ## Resolvents on a closed sector -/

section Resolvent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {D : Submodule ℂ X} (A : D →ₗ[ℂ] X)

open Classical in
/-- The bounded inverse `(z + A)⁻¹` when it exists, and `0` otherwise. -/
def plusRes (z : ℂ) : X →L[ℂ] X :=
  if h : ∃ R, IsBoundedInverse A z R then (Classical.indefiniteDescription _ h).1 else 0

/-- The resolvent `R(λ) = (λ - A)⁻¹ = -(-λ + A)⁻¹`. -/
def res (l : ℂ) : X →L[ℂ] X := -plusRes A (-l)

variable {A}

/-- `plusRes A z` is the bounded inverse of `z + A` whenever one exists. -/
theorem plusRes_eq {z : ℂ} {R : X →L[ℂ] X} (h : IsBoundedInverse A z R) : plusRes A z = R := by
  have hex : ∃ R, IsBoundedInverse A z R := ⟨R, h⟩
  rw [plusRes, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.indefiniteDescription _ hex).2.unique h

/-- The resolvent identity `R₁ - R₂ = (w - z) R₁ R₂` for bounded inverses of `z + A`, `w + A`. -/
theorem isBoundedInverse_sub_eq {z w : ℂ} {Rz Rw : X →L[ℂ] X} (hz : IsBoundedInverse A z Rz)
    (hw : IsBoundedInverse A w Rw) : Rz - Rw = (w - z) • (Rz * Rw) := by
  ext x
  have h1 := hz.left_inv ⟨Rw x, hw.mem x⟩
  have h2 := hw.right_inv x
  have h3 : z • Rw x + A ⟨Rw x, hw.mem x⟩ = x + (z - w) • Rw x := by
    rw [sub_smul]; linear_combination (norm := module) h2
  simp only at h1
  rw [h3, map_add, map_smul] at h1
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
    Pi.smul_apply, mul_app]
  linear_combination (norm := module) h1

/-- The closed sector `{z ≠ 0, |arg z| ≤ π - θ}`. -/
def closedSec (θ : ℝ) : Set ℂ := {z | z ≠ 0 ∧ |arg z| ≤ Real.pi - θ}

/-- The open sector `{z ≠ 0, |arg z| < π - θ}`. -/
def openSec (θ : ℝ) : Set ℂ := {z | z ≠ 0 ∧ |arg z| < Real.pi - θ}

/-- The open sector lies in the closed sector. -/
lemma openSec_subset_closedSec (θ : ℝ) : openSec θ ⊆ closedSec θ :=
  fun _ hz => ⟨hz.1, hz.2.le⟩

/-- The open sector is open. -/
lemma isOpen_openSec {θ : ℝ} (hθ : 0 ≤ θ) : IsOpen (openSec θ) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hslit : w ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg]
    refine ⟨fun h => ?_, hw.1⟩
    have := hw.2
    rw [h, abs_of_pos Real.pi_pos] at this
    linarith
  have hc : ContinuousAt (fun z => |arg z|) w := (continuousAt_arg hslit).abs
  have h1 : ∀ᶠ z in 𝓝 w, |arg z| < Real.pi - θ := hc.eventually_lt continuousAt_const hw.2
  have h2 : ∀ᶠ z in 𝓝 w, z ≠ 0 := isOpen_ne.mem_nhds hw.1
  filter_upwards [h1, h2] with z hz1 hz2
  exact ⟨hz2, hz1⟩

variable {θ Msec : ℝ}

/-- Sectoriality hypothesis on `A`: `z + A` has a bounded inverse `R` with `‖z‖ ‖R‖ ≤ Msec`
for every `z ≠ 0` with `|arg z| ≤ π - θ`. -/
def IsSectorial (A : D →ₗ[ℂ] X) (θ Msec : ℝ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → |arg z| ≤ Real.pi - θ → ∃ R, IsBoundedInverse A z R ∧ ‖z‖ * ‖R‖ ≤ Msec

/-- On the closed sector, `plusRes A z` is the bounded inverse of `z + A`. -/
theorem IsSectorial.isBoundedInverse (hA : IsSectorial A θ Msec) {z : ℂ} (hz : z ∈ closedSec θ) :
    IsBoundedInverse A z (plusRes A z) := by
  have ⟨R, hR, _⟩ := hA z hz.1 hz.2
  rw [plusRes_eq hR]; exact hR

/-- The sectorial bound `‖z‖ ‖(z + A)⁻¹‖ ≤ Msec`. -/
theorem IsSectorial.norm_mul_norm_le (hA : IsSectorial A θ Msec) {z : ℂ} (hz : z ∈ closedSec θ) :
    ‖z‖ * ‖plusRes A z‖ ≤ Msec := by
  have ⟨R, hR, hb⟩ := hA z hz.1 hz.2
  rw [plusRes_eq hR]; exact hb

/-- The sectorial bound `‖(z + A)⁻¹‖ ≤ Msec / ‖z‖`. -/
theorem IsSectorial.norm_le (hA : IsSectorial A θ Msec) {z : ℂ} (hz : z ∈ closedSec θ) :
    ‖plusRes A z‖ ≤ Msec / ‖z‖ := by
  rw [le_div_iff₀ (norm_pos_iff.mpr hz.1), mul_comm]
  exact hA.norm_mul_norm_le hz

/-- The resolvent identity on the closed sector. -/
theorem IsSectorial.sub_eq (hA : IsSectorial A θ Msec) {z w : ℂ} (hz : z ∈ closedSec θ)
    (hw : w ∈ closedSec θ) :
    plusRes A z - plusRes A w = (w - z) • (plusRes A z * plusRes A w) :=
  isBoundedInverse_sub_eq (hA.isBoundedInverse hz) (hA.isBoundedInverse hw)

/-- Continuity of `z ↦ (z + A)⁻¹` on the closed sector. -/
theorem IsSectorial.continuousOn (hA : IsSectorial A θ Msec) :
    ContinuousOn (plusRes A) (closedSec θ) := by
  intro w hw
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw.1
  have hg : ContinuousAt (fun z : ℂ => ‖z - w‖ * (Msec / ‖z‖) * (Msec / ‖w‖)) w := by
    refine ContinuousAt.mul (ContinuousAt.mul (by fun_prop) ?_) continuousAt_const
    exact continuousAt_const.div continuous_norm.continuousAt hw0
  have hg0 : Tendsto (fun z : ℂ => ‖z - w‖ * (Msec / ‖z‖) * (Msec / ‖w‖)) (𝓝[closedSec θ] w)
      (𝓝 0) := by
    have := hg.tendsto
    simp only [sub_self, norm_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg0
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [hA.sub_eq hz hw, norm_smul, norm_sub_rev]
  calc ‖z - w‖ * ‖plusRes A z * plusRes A w‖ ≤ ‖z - w‖ * (‖plusRes A z‖ * ‖plusRes A w‖) :=
        mul_le_mul_of_nonneg_left (_root_.norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ‖z - w‖ * ((Msec / ‖z‖) * (Msec / ‖w‖)) := by
        gcongr
        · exact (norm_nonneg _).trans (hA.norm_le hz)
        · exact hA.norm_le hz
        · exact hA.norm_le hw
    _ = _ := by ring

/-- Holomorphy of `z ↦ (z + A)⁻¹` on the open sector, with derivative `-(z + A)⁻²`. -/
theorem IsSectorial.hasDerivAt (hA : IsSectorial A θ Msec) (hθ : 0 ≤ θ) {w : ℂ}
    (hw : w ∈ openSec θ) : HasDerivAt (plusRes A) (-(plusRes A w * plusRes A w)) w := by
  have hnhds : openSec θ ∈ 𝓝 w := (isOpen_openSec hθ).mem_nhds hw
  have hcont : ContinuousAt (plusRes A) w :=
    hA.continuousOn.continuousAt (mem_of_superset hnhds (openSec_subset_closedSec θ))
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun z => -(plusRes A z * plusRes A w)) (𝓝[≠] w)
      (𝓝 (-(plusRes A w * plusRes A w))) :=
    ((hcont.mul continuousAt_const).neg).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnhds] with z hz hzO
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr hz
  rw [slope_def_module, hA.sub_eq (openSec_subset_closedSec θ hzO)
    (openSec_subset_closedSec θ hw), smul_smul, ← neg_sub z w, mul_neg, inv_mul_cancel₀ hzw,
    neg_one_smul]

/-- For `0 < y ≤ 2π`, `arg (-exp (x + i y)) = y - π`. -/
lemma arg_neg_exp {w : ℂ} (h0 : 0 < w.im) (h1 : w.im ≤ 2 * Real.pi) :
    arg (-exp w) = w.im - Real.pi := by
  rw [← exp_sub_pi_mul_I, ← log_im, log_exp]
  · simp
  · simp; linarith
  · simp; linarith

/-- On the strip `ψ ≤ Im w ≤ 2π - ψ`, the point `-exp w` lies in the open sector
`|arg z| < π - θ` when `θ < ψ`. -/
lemma neg_exp_mem_openSec {ψ : ℝ} (hθψ : θ < ψ) (hψ : 0 < ψ) {w : ℂ}
    (hw : w.im ∈ Icc ψ (2 * Real.pi - ψ)) : -exp w ∈ openSec θ := by
  refine ⟨neg_ne_zero.mpr (exp_ne_zero w), ?_⟩
  rw [arg_neg_exp (by linarith [hw.1]) (by linarith [hw.2]), abs_lt]
  constructor <;> linarith [hw.1, hw.2]

end Resolvent

/-! ## Cauchy's theorem on a horizontal strip -/

section Strip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
/-- A continuous function with exponentially decaying ends is integrable on `ℝ`. -/
theorem integrable_of_exp_decay {f : ℝ → E} (hf : Continuous f) {C x₁ x₂ : ℝ}
    (h₁ : ∀ x, x ≤ x₁ → ‖f x‖ ≤ C * Real.exp x)
    (h₂ : ∀ x, x₂ ≤ x → ‖f x‖ ≤ C * Real.exp (-x)) : Integrable f := by
  have i1 : IntegrableOn f (Iic x₁) := by
    refine Integrable.mono' ((integrableOn_exp_Iic x₁).const_mul C)
      hf.aestronglyMeasurable.restrict ?_
    exact (ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall h₁)
  have i2 : IntegrableOn f (Ioi x₂) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi x₂ one_pos).const_mul C)
      hf.aestronglyMeasurable.restrict ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun x hx => by simpa using h₂ x (le_of_lt hx))
  have i3 : IntegrableOn f (Icc x₁ x₂) := hf.continuousOn.integrableOn_Icc
  rw [← integrableOn_univ]
  have : (univ : Set ℝ) = Iic x₁ ∪ Icc x₁ x₂ ∪ Ioi x₂ := by
    ext x
    simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ioi, true_iff]
    by_cases h : x ≤ x₁
    · exact Or.inl (Or.inl h)
    · by_cases h' : x ≤ x₂
      · exact Or.inl (Or.inr ⟨(not_le.mp h).le, h'⟩)
      · exact Or.inr (not_le.mp h')
  rw [this]
  exact (i1.union i3).union i2

/-- **Cauchy's theorem on a horizontal strip.** If `G` is holomorphic on a neighbourhood of the
closed strip `a ≤ Im w ≤ b` and decays like `e^{-|Re w|}` at both ends, uniformly in the strip,
then the integrals of `G` along the two boundary lines coincide. -/
theorem integral_line_eq_of_strip {G : ℂ → E} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ w : ℂ, w.im ∈ Icc a b → DifferentiableAt ℂ G w)
    {C x₁ x₂ : ℝ} (h₁ : ∀ w : ℂ, w.im ∈ Icc a b → w.re ≤ x₁ → ‖G w‖ ≤ C * Real.exp w.re)
    (h₂ : ∀ w : ℂ, w.im ∈ Icc a b → x₂ ≤ w.re → ‖G w‖ ≤ C * Real.exp (-w.re)) :
    ∫ x : ℝ, G (x + a * I) = ∫ x : ℝ, G (x + b * I) := by
  have hline : ∀ y ∈ Icc a b, Integrable (fun x : ℝ => G (x + y * I)) := by
    intro y hy
    have hc : Continuous (fun x : ℝ => G (x + y * I)) := by
      refine continuous_iff_continuousAt.2 fun x => ?_
      exact (hd _ (by simpa using hy)).continuousAt.comp (by fun_prop)
    refine integrable_of_exp_decay hc (x₁ := x₁) (x₂ := x₂) (C := C) (fun x hx => ?_)
      (fun x hx => ?_)
    · simpa using h₁ (x + y * I) (by simpa using hy) (by simpa using hx)
    · simpa using h₂ (x + y * I) (by simpa using hy) (by simpa using hx)
  have hta := intervalIntegral_tendsto_integral (hline a ⟨le_rfl, hab⟩)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have htb := intervalIntegral_tendsto_integral (hline b ⟨hab, le_rfl⟩)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  set V : ℕ → E := fun n => I • (∫ y in a..b, G ((n : ℝ) + y * I)) -
    I • (∫ y in a..b, G ((-(n : ℝ) : ℝ) + y * I)) with hV
  have heq : ∀ n : ℕ, (∫ x in (-(n : ℝ))..(n : ℝ), G (x + a * I)) -
      (∫ x in (-(n : ℝ))..(n : ℝ), G (x + b * I)) = -V n := by
    intro n
    have hc : ContinuousOn G ([[(-(n : ℝ)), (n : ℝ)]] ×ℂ [[a, b]]) := by
      intro w hw
      rw [mem_reProdIm, uIcc_of_le hab] at hw
      exact (hd w hw.2).continuousAt.continuousWithinAt
    have hd' : DifferentiableOn ℂ G (Ioo (min (-(n : ℝ)) n) (max (-(n : ℝ)) n) ×ℂ
        Ioo (min a b) (max a b)) := by
      intro w hw
      rw [mem_reProdIm, min_eq_left hab, max_eq_right hab] at hw
      exact (hd w (Ioo_subset_Icc_self hw.2)).differentiableWithinAt
    have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn G
      ⟨-(n : ℝ), a⟩ ⟨(n : ℝ), b⟩ hc hd'
    simp only at h
    rw [hV]
    simp only
    linear_combination (norm := module) h
  have hVlim : Tendsto V atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => 2 * (C * |b - a|) * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (2 * (C * |b - a|))
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (Nat.ceil (max x₂ (-x₁)))] with n hn
    have hn' : max x₂ (-x₁) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hb1 : ‖∫ y in a..b, G ((n : ℝ) + y * I)‖ ≤ C * Real.exp (-(n : ℝ)) * |b - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
      rw [uIoc_of_le hab] at hy
      simpa using h₂ ((n : ℝ) + y * I) (by simpa using Ioc_subset_Icc_self hy)
        (by simpa using (le_max_left _ _).trans hn')
    have hb2 : ‖∫ y in a..b, G ((-(n : ℝ) : ℝ) + y * I)‖ ≤ C * Real.exp (-(n : ℝ)) * |b - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
      rw [uIoc_of_le hab] at hy
      have := h₁ ((-(n : ℝ) : ℝ) + y * I) (by simpa using Ioc_subset_Icc_self hy)
        (by simp; linarith [(le_max_right x₂ (-x₁)).trans hn'])
      simpa using this
    calc ‖V n‖ ≤ ‖I • (∫ y in a..b, G ((n : ℝ) + y * I))‖ +
          ‖I • (∫ y in a..b, G ((-(n : ℝ) : ℝ) + y * I))‖ := norm_sub_le _ _
      _ ≤ C * Real.exp (-(n : ℝ)) * |b - a| + C * Real.exp (-(n : ℝ)) * |b - a| := by
          rw [norm_smul, norm_smul, norm_I, one_mul, one_mul]
          exact add_le_add hb1 hb2
      _ = 2 * (C * |b - a|) * Real.exp (-(n : ℝ)) := by ring
  have h1 := hta.sub htb
  have h2 : Tendsto (fun n : ℕ => (∫ x in (-(n : ℝ))..(n : ℝ), G (x + a * I)) -
      (∫ x in (-(n : ℝ))..(n : ℝ), G (x + b * I))) atTop (𝓝 0) := by
    have := hVlim.neg
    rw [neg_zero] at this
    exact this.congr fun n => (heq n).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)

end Strip

/-! ## Lines in logarithmic coordinates and decay conditions -/

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The integrand `e^{x + iφ} F(e^{x + iφ})` of `∫ F(λ) dλ` along the ray of angle `φ`,
written in the logarithmic coordinate `x = log |λ|`. -/
def lineFun (φ : ℝ) (F : ℂ → E) (x : ℝ) : E := exp (x + φ * I) • F (exp (x + φ * I))

/-- The point `e^x e^{iφ}` of the ray of angle `φ`. -/
lemma rayPoint_exp (φ x : ℝ) : rayPoint φ (Real.exp x) = exp (x + φ * I) := by
  rw [rayPoint, exp_add, ofReal_exp]

/-- The ray integrand after the substitution `r = e^x`. -/
lemma abs_exp_smul_rayIntegrand (φ : ℝ) (f : ℂ → ℂ) (R : ℂ → E →L[ℂ] E) (x : ℝ) :
    |Real.exp x| • ((f (rayPoint φ (Real.exp x)) * exp (φ * I)) • R (rayPoint φ (Real.exp x))) =
      lineFun φ (fun l => f l • R l) x := by
  rw [abs_of_pos (Real.exp_pos x), rayPoint_exp, lineFun, ← Complex.coe_smul, smul_smul,
    smul_smul]
  congr 1
  rw [exp_add, ofReal_exp]; ring

/-- The image of `ℝ` under the real exponential is `(0, ∞)`. -/
lemma image_exp_univ : Real.exp '' univ = Ioi 0 := by rw [image_univ, Real.range_exp]

/-- The ray integral in logarithmic coordinates. -/
theorem rayIntegral_eq_integral_lineFun (φ : ℝ) (f : ℂ → ℂ) (R : ℂ → E →L[ℂ] E) :
    rayIntegral φ f R = ∫ x, lineFun φ (fun l => f l • R l) x := by
  rw [rayIntegral, ← image_exp_univ, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ]
  simp_rw [abs_exp_smul_rayIntegrand]

/-- Integrability along a ray in logarithmic coordinates. -/
theorem integrableOn_ray_iff (φ : ℝ) (f : ℂ → ℂ) (R : ℂ → E →L[ℂ] E) :
    IntegrableOn (fun r : ℝ => (f (rayPoint φ r) * exp (φ * I)) • R (rayPoint φ r)) (Ioi 0) ↔
      Integrable (lineFun φ (fun l => f l • R l)) := by
  rw [← image_exp_univ, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    integrableOn_univ]
  simp_rw [abs_exp_smul_rayIntegrand]

/-- `lineFun` is `2π`-periodic in the angle. -/
lemma lineFun_add_two_pi (φ : ℝ) (F : ℂ → E) :
    lineFun (φ + 2 * Real.pi) F = lineFun φ F := by
  funext x
  have : (x : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I = (x + φ * I) + 2 * Real.pi * I := by
    push_cast; ring
  rw [lineFun, lineFun, this, exp_periodic]

/-- `lineFun` of a scalar function times a fixed vector. -/
lemma lineFun_smul_const (φ : ℝ) (g : ℂ → ℂ) (J : E) (x : ℝ) :
    lineFun φ (fun l => g l • J) x = lineFun φ g x • J := by
  simp only [lineFun, smul_eq_mul, smul_smul]

/-- `F` is bounded near `0` and `O(|λ|⁻²)` at infinity on the set `S`. -/
def SmallLarge (S : Set ℂ) (F : ℂ → E) : Prop :=
  ∃ C r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
    ∀ l ∈ S, (‖l‖ ≤ r₁ → ‖F l‖ ≤ C) ∧ (r₂ ≤ ‖l‖ → ‖F l‖ ≤ C / ‖l‖ ^ 2)

omit [NormedSpace ℂ E] in
/-- `SmallLarge` is stable under addition. -/
lemma SmallLarge.add {S : Set ℂ} {F G : ℂ → E} (hF : SmallLarge S F) (hG : SmallLarge S G) :
    SmallLarge S (fun l => F l + G l) := by
  have ⟨C, r₁, r₂, h1, h2, hb⟩ := hF
  have ⟨C', r₁', r₂', h1', h2', hb'⟩ := hG
  refine ⟨C + C', min r₁ r₁', max r₂ r₂', lt_min h1 h1', lt_max_of_lt_left h2, fun l hl => ⟨?_, ?_⟩⟩
  · intro h
    exact (norm_add_le _ _).trans (add_le_add ((hb l hl).1 (h.trans (min_le_left _ _)))
      ((hb' l hl).1 (h.trans (min_le_right _ _))))
  · intro h
    rw [add_div]
    exact (norm_add_le _ _).trans (add_le_add ((hb l hl).2 ((le_max_left _ _).trans h))
      ((hb' l hl).2 ((le_max_right _ _).trans h)))

omit [NormedSpace ℂ E] in
/-- `SmallLarge` is stable under negation. -/
lemma SmallLarge.neg {S : Set ℂ} {F : ℂ → E} (hF : SmallLarge S F) :
    SmallLarge S (fun l => -F l) := by
  have ⟨C, r₁, r₂, h1, h2, hb⟩ := hF
  exact ⟨C, r₁, r₂, h1, h2, fun l hl => by simpa using hb l hl⟩

/-- `SmallLarge` for a scalar function times a fixed vector. -/
lemma SmallLarge.smul_const {S : Set ℂ} {g : ℂ → ℂ} (hg : SmallLarge S g) (J : E) :
    SmallLarge S (fun l => g l • J) := by
  have ⟨C, r₁, r₂, h1, h2, hb⟩ := hg
  refine ⟨C * ‖J‖, r₁, r₂, h1, h2, fun l hl => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_right ((hb l hl).1 h) (norm_nonneg _)
  · rw [norm_smul, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right ((hb l hl).2 h) (norm_nonneg _)

omit [NormedSpace ℂ E] in
/-- `SmallLarge` passes to subsets. -/
lemma SmallLarge.mono {S T : Set ℂ} {F : ℂ → E} (hF : SmallLarge S F) (hTS : T ⊆ S) :
    SmallLarge T F := by
  have ⟨C, r₁, r₂, h1, h2, hb⟩ := hF
  exact ⟨C, r₁, r₂, h1, h2, fun l hl => hb l (hTS hl)⟩

omit [NormedSpace ℂ E] in
/-- `SmallLarge` only depends on the values near `0` and near infinity. -/
lemma SmallLarge.congr {S : Set ℂ} {F G : ℂ → E} (hF : SmallLarge S F) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (h : ∀ l ∈ S, ‖l‖ ≤ ρ₁ ∨ ρ₂ ≤ ‖l‖ → G l = F l) :
    SmallLarge S G := by
  have ⟨C, r₁, r₂, h1, h2, hb⟩ := hF
  refine ⟨C, min r₁ ρ₁, max r₂ ρ₂, lt_min h1 hρ₁, lt_max_of_lt_left h2,
    fun l hl => ⟨fun hl' => ?_, fun hl' => ?_⟩⟩
  · rw [h l hl (Or.inl (hl'.trans (min_le_right _ _)))]
    exact (hb l hl).1 (hl'.trans (min_le_left _ _))
  · rw [h l hl (Or.inr ((le_max_right _ _).trans hl'))]
    exact (hb l hl).2 ((le_max_left _ _).trans hl')

/-- Decay of `e^w F(e^w)` at both ends of a strip, from `SmallLarge`. -/
lemma SmallLarge.exp_decay {S : Set ℂ} {F : ℂ → E} (hF : SmallLarge S F) :
    ∃ C x₁ x₂ : ℝ, ∀ w : ℂ, exp w ∈ S →
      (w.re ≤ x₁ → ‖exp w • F (exp w)‖ ≤ C * Real.exp w.re) ∧
      (x₂ ≤ w.re → ‖exp w • F (exp w)‖ ≤ C * Real.exp (-w.re)) := by
  have ⟨C, r₁, r₂, h1, h2, hb⟩ := hF
  refine ⟨C, Real.log r₁, Real.log r₂, fun w hw => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hn : ‖exp w‖ ≤ r₁ := by
      rw [norm_exp]; exact (Real.le_log_iff_exp_le h1).mp hx
    rw [norm_smul, norm_exp, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hb _ hw).1 hn) (Real.exp_pos _).le
  · have hn : r₂ ≤ ‖exp w‖ := by
      rw [norm_exp]; exact (Real.log_le_iff_le_exp h2).mp hx
    have := (hb _ hw).2 hn
    rw [norm_exp] at this
    rw [norm_smul, norm_exp, Real.exp_neg]
    calc Real.exp w.re * ‖F (exp w)‖ ≤ Real.exp w.re * (C / Real.exp w.re ^ 2) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = C * (Real.exp w.re)⁻¹ := by
          have := (Real.exp_pos w.re).ne'
          field_simp

/-- Integrability along a line from `SmallLarge` and continuity. -/
lemma SmallLarge.integrable_lineFun {S : Set ℂ} {F : ℂ → E} (hF : SmallLarge S F) {φ : ℝ}
    (hS : ∀ x : ℝ, exp (x + φ * I) ∈ S) (hc : Continuous (lineFun φ F)) :
    Integrable (lineFun φ F) := by
  have ⟨C, x₁, x₂, h⟩ := hF.exp_decay
  refine integrable_of_exp_decay hc (C := C) (x₁ := x₁) (x₂ := x₂) (fun x hx => ?_)
    (fun x hx => ?_)
  · simpa [lineFun] using (h _ (hS x)).1 (by simpa using hx)
  · simpa [lineFun] using (h _ (hS x)).2 (by simpa using hx)

end Line

/-! ## A scalar contour integral -/

section Scalar

/-- The scalar function `(λ - 1)⁻¹ - (λ + p)⁻¹`. -/
def sP (p : ℝ) (l : ℂ) : ℂ := (l - 1)⁻¹ - (l + p)⁻¹

/-- The reverse triangle inequality `‖u‖ - ‖v‖ ≤ ‖u + v‖`. -/
lemma norm_add_ge (u v : ℂ) : ‖u‖ - ‖v‖ ≤ ‖u + v‖ := by
  simpa using norm_sub_norm_le u (-v)

/-- The norm of a positive real number in `ℂ`. -/
lemma norm_ofReal_of_pos {p : ℝ} (hp : 0 < p) : ‖(p : ℂ)‖ = p := by
  rw [Complex.norm_real, Real.norm_of_nonneg hp.le]

/-- `(λ - 1)⁻¹ - (λ + p)⁻¹` is bounded near `0` and `O(|λ|⁻²)` at infinity. -/
theorem smallLarge_sP {p : ℝ} (hp : 0 < p) : SmallLarge univ (sP p) := by
  refine ⟨2 + 2 / p + 4 * (1 + p), min (1 / 2) (p / 2), max 2 (2 * p), by positivity,
    by positivity, fun l _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 : 1 / 2 ≤ ‖l - 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) l
      rw [norm_one, norm_sub_rev] at this
      linarith [min_le_left (1 / 2 : ℝ) (p / 2)]
    have h2 : p / 2 ≤ ‖l + p‖ := by
      have := norm_add_ge (p : ℂ) l
      rw [norm_ofReal_of_pos hp, add_comm] at this
      linarith [min_le_right (1 / 2 : ℝ) (p / 2)]
    calc ‖sP p l‖ ≤ ‖(l - 1)⁻¹‖ + ‖(l + p)⁻¹‖ := norm_sub_le _ _
      _ ≤ (1 / 2)⁻¹ + (p / 2)⁻¹ := by
          rw [norm_inv, norm_inv]
          exact add_le_add (inv_anti₀ (by norm_num) h1) (inv_anti₀ (by positivity) h2)
      _ ≤ 2 + 2 / p + 4 * (1 + p) := by
          have : (p / 2)⁻¹ = 2 / p := by rw [inv_div]
          rw [this]; norm_num; positivity
  · have hl : 2 ≤ ‖l‖ := (le_max_left _ _).trans h
    have hl' : 2 * p ≤ ‖l‖ := (le_max_right _ _).trans h
    have h1 : ‖l‖ / 2 ≤ ‖l - 1‖ := by
      have := norm_sub_norm_le l (1 : ℂ)
      rw [norm_one] at this
      linarith
    have h2 : ‖l‖ / 2 ≤ ‖l + p‖ := by
      have := norm_add_ge l (p : ℂ)
      rw [norm_ofReal_of_pos hp] at this
      linarith
    have hne1 : l - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
    have hne2 : l + p ≠ 0 := norm_pos_iff.mp (by linarith)
    have e : sP p l = ((1 + p : ℝ) : ℂ) * ((l - 1)⁻¹ * (l + p)⁻¹) := by
      rw [sP]; push_cast; field_simp; ring
    rw [e, norm_mul, norm_mul, norm_inv, norm_inv, norm_ofReal_of_pos (by linarith)]
    have hl0 : 0 < ‖l‖ := by linarith
    calc (1 + p) * (‖l - 1‖⁻¹ * ‖l + ↑p‖⁻¹) ≤ (1 + p) * ((‖l‖ / 2)⁻¹ * (‖l‖ / 2)⁻¹) := by
          gcongr
      _ = 4 * (1 + p) / ‖l‖ ^ 2 := by field_simp; ring
      _ ≤ (2 + 2 / p + 4 * (1 + p)) / ‖l‖ ^ 2 := by
          gcongr; have : 0 ≤ 2 / p := by positivity
          linarith

/-- Imaginary part of `1 - (1 + p)(L + p)⁻¹`. -/
lemma im_one_sub_mul_inv (L : ℂ) (p : ℝ) :
    (1 - (1 + p) * (L + p)⁻¹).im = (1 + p) * L.im / normSq (L + p) := by
  simp only [sub_im, one_im, mul_im, inv_im, inv_re]
  simp
  ring

/-- Imaginary part of `e^{x + iφ}`. -/
lemma exp_line_im (x φ : ℝ) : (exp (x + φ * I)).im = Real.exp x * Real.sin φ := by
  rw [exp_im]; simp

/-- Real part of `e^{x + iφ}`. -/
lemma exp_line_re (x φ : ℝ) : (exp (x + φ * I)).re = Real.exp x * Real.cos φ := by
  rw [exp_re]; simp

/-- Modulus of `e^{x + iφ}`. -/
lemma norm_exp_line (x φ : ℝ) : ‖exp (x + φ * I)‖ = Real.exp x := by
  rw [norm_exp]; simp

/-- Integrability of `(λ - 1)⁻¹ - (λ + p)⁻¹` along a ray off the real axis. -/
theorem integrable_lineFun_sP {p : ℝ} (hp : 0 < p) {φ : ℝ} (hφ : Real.sin φ ≠ 0) :
    Integrable (lineFun φ (sP p)) := by
  set L : ℝ → ℂ := fun x => exp (x + φ * I) with hLdef
  have hLim : ∀ x, (L x).im ≠ 0 := fun x => by
    simp only [hLdef, exp_line_im]; exact mul_ne_zero (Real.exp_pos x).ne' hφ
  have hLp : ∀ x, L x + p ≠ 0 := fun x h => hLim x (by
    have := congrArg Complex.im h; simpa using this)
  have hL1 : ∀ x, L x - 1 ≠ 0 := fun x h => hLim x (by
    have := congrArg Complex.im h; simpa using this)
  have hcont : Continuous (lineFun φ (sP p)) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hLc : Continuous L := by fun_prop
    show ContinuousAt (fun x => L x * ((L x - 1)⁻¹ - (L x + p)⁻¹)) x
    exact hLc.continuousAt.mul (((hLc.continuousAt.sub continuousAt_const).inv₀ (hL1 x)).sub
      ((hLc.continuousAt.add continuousAt_const).inv₀ (hLp x)))
  exact (smallLarge_sP hp).integrable_lineFun (fun _ => mem_univ _) hcont

/-- Evaluation of `∫ (λ - 1)⁻¹ - (λ + p)⁻¹ dλ` along a ray not on the real axis, given the
boundary value at `0` of the logarithmic primitive. -/
lemma integral_lineFun_sP_aux {p : ℝ} (hp : 0 < p) {φ : ℝ} (hφ : Real.sin φ ≠ 0) {m : ℂ}
    (hbot : Tendsto (fun x : ℝ => log (1 - (1 + p) * (exp (x + φ * I) + p)⁻¹)) atBot (𝓝 m)) :
    ∫ x, lineFun φ (sP p) x = -m := by
  set L : ℝ → ℂ := fun x => exp (x + φ * I) with hLdef
  have hLim : ∀ x, (L x).im ≠ 0 := fun x => by
    simp only [hLdef, exp_line_im]; exact mul_ne_zero (Real.exp_pos x).ne' hφ
  have hLp : ∀ x, L x + p ≠ 0 := fun x h => hLim x (by
    have := congrArg Complex.im h; simpa using this)
  have hL1 : ∀ x, L x - 1 ≠ 0 := fun x h => hLim x (by
    have := congrArg Complex.im h; simpa using this)
  set w : ℝ → ℂ := fun x => 1 - (1 + p) * (L x + p)⁻¹ with hwdef
  have hw_eq : ∀ x, w x = (L x - 1) * (L x + p)⁻¹ := fun x => by
    have := hLp x
    simp only [hwdef]; field_simp; ring
  have hwim : ∀ x, (w x).im = (1 + p) * (L x).im / normSq (L x + p) := fun x => by
    simp only [hwdef, sub_im, one_im, mul_im, inv_im, inv_re]
    simp
    ring
  have hwslit : ∀ x, w x ∈ slitPlane := fun x => by
    refine mem_slitPlane_iff.mpr (Or.inr ?_)
    rw [hwim]
    have : normSq (L x + p) ≠ 0 := (normSq_pos.mpr (hLp x)).ne'
    exact div_ne_zero (mul_ne_zero (by positivity) (hLim x)) this
  have hLd : ∀ x, HasDerivAt L (L x) x := fun x => by
    have h := (((hasDerivAt_id x).ofReal_comp).add_const ((φ : ℂ) * I)).cexp
    simpa using h
  have hwd : ∀ x, HasDerivAt w ((1 + p) * ((L x + p) ^ 2)⁻¹ * L x) x := fun x => by
    have h1 : HasDerivAt (fun y => (L y + p)⁻¹) (-((L x + p) ^ 2)⁻¹ * L x) x :=
      (hasDerivAt_inv (hLp x)).comp x ((hLd x).add_const (p : ℂ))
    have h2 := (h1.const_mul ((1 : ℂ) + p)).const_sub 1
    convert h2 using 1
    ring
  have hderiv : ∀ x, HasDerivAt (fun y => log (w y)) (lineFun φ (sP p) x) x := fun x => by
    refine ((hwd x).clog_real (hwslit x)).congr_deriv ?_
    rw [hw_eq, show lineFun φ (sP p) x = L x * ((L x - 1)⁻¹ - (L x + p)⁻¹) from rfl]
    have := hLp x; have := hL1 x
    field_simp
    ring
  have hcont : Continuous (lineFun φ (sP p)) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hLc : Continuous L := by fun_prop
    show ContinuousAt (fun x => L x * ((L x - 1)⁻¹ - (L x + p)⁻¹)) x
    exact hLc.continuousAt.mul (((hLc.continuousAt.sub continuousAt_const).inv₀ (hL1 x)).sub
      ((hLc.continuousAt.add continuousAt_const).inv₀ (hLp x)))
  have hint : Integrable (lineFun φ (sP p)) :=
    (smallLarge_sP hp).integrable_lineFun (fun _ => mem_univ _) hcont
  have htop : Tendsto (fun x => log (w x)) atTop (𝓝 0) := by
    have hcob : Tendsto (fun x => L x + p) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun x => ?_) (tendsto_atTop_add_const_right _ (-p)
        Real.tendsto_exp_atTop)
      have := norm_add_ge (L x) (p : ℂ)
      rw [norm_ofReal_of_pos hp, hLdef, norm_exp_line] at this
      simpa [sub_eq_add_neg] using this
    have hinv := tendsto_inv₀_cobounded.comp hcob
    have hw1 : Tendsto w atTop (𝓝 1) := by
      have := (hinv.const_mul ((1 : ℂ) + p)).const_sub 1
      simpa using this
    have := (continuousAt_clog (by simp : (1 : ℂ) ∈ slitPlane)).tendsto.comp hw1
    simpa [Function.comp_def] using this
  have := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [this, zero_sub]

/-- Limit of `1 - (1 + p)(e^{x + iφ} + p)⁻¹` as `x → -∞`. -/
lemma tendsto_line_atBot {p : ℝ} (hp : 0 < p) (φ : ℝ) :
    Tendsto (fun x : ℝ => 1 - (1 + p) * (exp (x + φ * I) + p)⁻¹) atBot (𝓝 (-(p : ℂ)⁻¹)) := by
  have h0 : Tendsto (fun x : ℝ => exp (x + φ * I)) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_exp_line] using Real.tendsto_exp_atBot
  have hc : ContinuousAt (fun z : ℂ => 1 - (1 + p) * (z + p)⁻¹) 0 := by
    refine continuousAt_const.sub (continuousAt_const.mul ((continuousAt_id.add
      continuousAt_const).inv₀ ?_))
    simpa using hp.ne'
  have := hc.tendsto.comp h0
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hval : (1 : ℂ) - (1 + (p : ℂ)) * ((0 : ℂ) + (p : ℂ))⁻¹ = -(p : ℂ)⁻¹ := by
    rw [zero_add, add_mul, one_mul, mul_inv_cancel₀ hp']
    ring
  rw [hval] at this
  exact this

/-- Along the ray of angle `φ ∈ (0, π)`: `∫ (λ - 1)⁻¹ - (λ + p)⁻¹ dλ = log p - π i`. -/
theorem integral_lineFun_sP_pos {p : ℝ} (hp : 0 < p) {φ : ℝ} (hφ0 : 0 < φ)
    (hφ : φ < Real.pi) : ∫ x, lineFun φ (sP p) x = Real.log p - Real.pi * I := by
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφ
  have hre : (-(p : ℂ)⁻¹).re < 0 := by simp [hp]
  have him : (-(p : ℂ)⁻¹).im = 0 := by simp
  have hlim := tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him
  have hw := tendsto_line_atBot hp φ
  have hwin : Tendsto (fun x : ℝ => 1 - (1 + p) * (exp (x + φ * I) + p)⁻¹) atBot
      (𝓝[{z : ℂ | 0 ≤ z.im}] (-(p : ℂ)⁻¹)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hw, Eventually.of_forall fun x => ?_⟩
    have hLp : exp (x + φ * I) + p ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp [exp_line_im] at this
      exact absurd this hsin.ne'
    show 0 ≤ (1 - (1 + p) * (exp (x + φ * I) + p)⁻¹).im
    rw [im_one_sub_mul_inv, exp_line_im]
    exact div_nonneg (mul_nonneg (by linarith) (mul_pos (Real.exp_pos x) hsin).le)
      (normSq_nonneg _)
  rw [integral_lineFun_sP_aux hp hsin.ne' (hlim.comp hwin)]
  have : ‖-(p : ℂ)⁻¹‖ = p⁻¹ := by rw [norm_neg, norm_inv, norm_ofReal_of_pos hp]
  rw [this, Real.log_inv]
  push_cast; ring

/-- Along the ray of angle `φ ∈ (-π, 0)`: `∫ (λ - 1)⁻¹ - (λ + p)⁻¹ dλ = log p + π i`. -/
theorem integral_lineFun_sP_neg {p : ℝ} (hp : 0 < p) {φ : ℝ} (hφ0 : φ < 0)
    (hφ : -Real.pi < φ) : ∫ x, lineFun φ (sP p) x = Real.log p + Real.pi * I := by
  have hsin : Real.sin φ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hφ0 hφ
  have hre : (-(p : ℂ)⁻¹).re < 0 := by simp [hp]
  have him : (-(p : ℂ)⁻¹).im = 0 := by simp
  have hlim := tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him
  have hw := tendsto_line_atBot hp φ
  have hwin : Tendsto (fun x : ℝ => 1 - (1 + p) * (exp (x + φ * I) + p)⁻¹) atBot
      (𝓝[{z : ℂ | z.im < 0}] (-(p : ℂ)⁻¹)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hw, Eventually.of_forall fun x => ?_⟩
    have hLp : exp (x + φ * I) + p ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp [exp_line_im] at this
      exact absurd this hsin.ne
    show (1 - (1 + p) * (exp (x + φ * I) + p)⁻¹).im < 0
    rw [im_one_sub_mul_inv, exp_line_im]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith)
      (mul_neg_of_pos_of_neg (Real.exp_pos x) hsin)) (normSq_pos.mpr hLp)
  rw [integral_lineFun_sP_aux hp hsin.ne (hlim.comp hwin)]
  have : ‖-(p : ℂ)⁻¹‖ = p⁻¹ := by rw [norm_neg, norm_inv, norm_ofReal_of_pos hp]
  rw [this, Real.log_inv]
  push_cast; ring

end Scalar

/-! ## The resolvent contour identity -/

section ResolventContour

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {D : Submodule ℂ X} {A : D →ₗ[ℂ] X} {θ Msec ψ : ℝ}

variable (A) in
/-- `J(t) = t⁻¹ (t⁻¹ + A)⁻¹ = (1 + t A)⁻¹`. -/
def Jop (t : ℝ) : X →L[ℂ] X := ((t : ℂ)⁻¹) • plusRes A ((t : ℂ)⁻¹)

/-- The reflected sector `{λ : -λ ∈ closedSec θ}`, where `R(λ) = (λ - A)⁻¹` is controlled. -/
def negSec (θ : ℝ) : Set ℂ := {l | -l ∈ closedSec θ}

/-- Positive reals lie in the closed sector. -/
lemma ofReal_mem_closedSec (hθ : θ ≤ Real.pi) {a : ℝ} (ha : 0 < a) : (a : ℂ) ∈ closedSec θ :=
  ⟨by exact_mod_cast ha.ne', by rw [arg_ofReal_of_nonneg ha.le, abs_zero]; linarith⟩

/-- The sectorial constant is nonnegative. -/
lemma IsSectorial.nonneg (hA : IsSectorial A θ Msec) (hθ : θ ≤ Real.pi) : 0 ≤ Msec := by
  have := hA.norm_mul_norm_le (ofReal_mem_closedSec hθ one_pos)
  exact (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans this

/-- `‖(λ - A)⁻¹‖ ≤ Msec / ‖λ‖` on the reflected sector. -/
lemma IsSectorial.norm_res_le (hA : IsSectorial A θ Msec) {l : ℂ} (hl : l ∈ negSec θ) :
    ‖res A l‖ ≤ Msec / ‖l‖ := by
  rw [res, norm_neg, ← norm_neg l]; exact hA.norm_le hl

/-- `‖J(t)‖ ≤ Msec` for `t > 0`. -/
theorem IsSectorial.norm_Jop_le (hA : IsSectorial A θ Msec) (hθ : θ ≤ Real.pi) {t : ℝ}
    (ht : 0 < t) : ‖Jop A t‖ ≤ Msec := by
  have hmem : ((t : ℂ)⁻¹) ∈ closedSec θ := by
    have := ofReal_mem_closedSec hθ (inv_pos.mpr ht); push_cast at this; exact this
  rw [Jop, norm_smul]
  exact hA.norm_mul_norm_le hmem

/-- `R(λ) J(a) = (1 + a λ)⁻¹ (R(λ) + a J(a))` (resolvent identity). -/
theorem IsSectorial.res_mul_Jop (hA : IsSectorial A θ Msec) (hθ : θ ≤ Real.pi) {l : ℂ}
    (hl : l ∈ negSec θ) {a : ℝ} (ha : 0 < a) (hal : 1 + a * l ≠ 0) :
    res A l * Jop A a = (1 + a * l)⁻¹ • (res A l + (a : ℂ) • Jop A a) := by
  have hmem : ((a : ℂ)⁻¹) ∈ closedSec θ := by
    have := ofReal_mem_closedSec hθ (inv_pos.mpr ha); push_cast at this; exact this
  have h := hA.sub_eq hl hmem
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hc : (a : ℂ)⁻¹ - -l ≠ 0 := by
    intro h0; apply hal
    have : (1 : ℂ) + a * l = a * ((a : ℂ)⁻¹ - -l) := by field_simp; ring
    rw [this, h0, mul_zero]
  have hprod : plusRes A (-l) * plusRes A ((a : ℂ)⁻¹) =
      ((a : ℂ)⁻¹ - -l)⁻¹ • (plusRes A (-l) - plusRes A ((a : ℂ)⁻¹)) := by
    rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  simp only [res, Jop]
  rw [neg_mul, mul_smul_comm, hprod, smul_smul, smul_smul]
  have e1 : (a : ℂ)⁻¹ * ((a : ℂ)⁻¹ - -l)⁻¹ = (1 + a * l)⁻¹ := by
    rw [← mul_inv]
    congr 1
    field_simp
    ring
  have e2 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
  rw [e1, e2, one_smul, smul_sub, smul_add, smul_neg]
  abel

/-- The difference `R(λ) (J(a) - J(b)) - (λ - 1)⁻¹ (J(a) - J(b))`, holomorphic off the sector. -/
def hFun (A : D →ₗ[ℂ] X) (a b : ℝ) (l : ℂ) : X →L[ℂ] X :=
  res A l * (Jop A a - Jop A b) - (l - 1)⁻¹ • (Jop A a - Jop A b)

/-- Decomposition of `((1 + a λ)⁻¹ - (1 + b λ)⁻¹) R(λ)` into a part holomorphic off the sector
and two explicit scalar parts. -/
theorem IsSectorial.kdiff_smul_res_eq (hA : IsSectorial A θ Msec) (hθ : θ ≤ Real.pi) {l : ℂ}
    (hl : l ∈ negSec θ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hal : 1 + a * l ≠ 0)
    (hbl : 1 + b * l ≠ 0) :
    (1 / (1 + a * l) - 1 / (1 + b * l)) • res A l =
      hFun A a b l + sP a⁻¹ l • Jop A a - sP b⁻¹ l • Jop A b := by
  rw [hFun, mul_sub, hA.res_mul_Jop hθ hl ha hal, hA.res_mul_Jop hθ hl hb hbl, sP, sP]
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have ea : (l + ((a⁻¹ : ℝ) : ℂ))⁻¹ = (a : ℂ) * (1 + a * l)⁻¹ := by
    have : l + ((a⁻¹ : ℝ) : ℂ) = (a : ℂ)⁻¹ * (1 + a * l) := by push_cast; field_simp; ring
    rw [this, mul_inv, inv_inv]
  have eb : (l + ((b⁻¹ : ℝ) : ℂ))⁻¹ = (b : ℂ) * (1 + b * l)⁻¹ := by
    have : l + ((b⁻¹ : ℝ) : ℂ) = (b : ℂ)⁻¹ * (1 + b * l) := by push_cast; field_simp; ring
    rw [this, mul_inv, inv_inv]
  rw [ea, eb]
  simp only [one_div, smul_add, smul_sub, sub_smul, smul_smul]
  abel_nf
  module

/-- Lower bounds for `‖1 + aλ‖`. -/
lemma norm_one_add_mul_ge {a : ℝ} (ha : 0 < a) (l : ℂ) :
    1 - a * ‖l‖ ≤ ‖1 + a * l‖ ∧ a * ‖l‖ - 1 ≤ ‖1 + a * l‖ := by
  have hn : ‖(a : ℂ) * l‖ = a * ‖l‖ := by rw [norm_mul, norm_ofReal_of_pos ha]
  constructor
  · have := norm_add_ge 1 ((a : ℂ) * l); rwa [norm_one, hn] at this
  · have := norm_add_ge ((a : ℂ) * l) 1; rwa [norm_one, hn, add_comm] at this

/-- Points of the reflected sector are nonzero. -/
lemma ne_of_mem_negSec {l : ℂ} (hl : l ∈ negSec θ) : l ≠ 0 := fun h => hl.1 (by simp [h])

/-- `(1 + aλ)⁻¹ - (1 + bλ)⁻¹ = (b - a) λ (1 + aλ)⁻¹ (1 + bλ)⁻¹`. -/
lemma kdiff_eq {a b : ℝ} {l : ℂ} (hal : 1 + a * l ≠ 0) (hbl : 1 + b * l ≠ 0) :
    1 / (1 + a * l) - 1 / (1 + b * l) =
      ((b - a : ℝ) : ℂ) * l * ((1 + a * l)⁻¹ * (1 + b * l)⁻¹) := by
  rw [div_sub_div _ _ hal hbl, div_eq_mul_inv, mul_inv]
  push_cast; ring

/-- The kernel `((1 + a λ)⁻¹ - (1 + b λ)⁻¹) R(λ)` is bounded near `0` and `O(|λ|⁻²)` at
infinity on the reflected sector. -/
theorem IsSectorial.smallLarge_kdiff (hA : IsSectorial A θ Msec) (hθ : θ ≤ Real.pi) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    SmallLarge (negSec θ) (fun l => (1 / (1 + a * l) - 1 / (1 + b * l)) • res A l) := by
  have hM := hA.nonneg hθ
  set K := 4 * |b - a| * Msec
  have hK : 0 ≤ K := by positivity
  refine ⟨K + K / (a * b), min (1 / (2 * a)) (1 / (2 * b)), max (2 / a) (2 / b), by positivity,
    by positivity, fun l hl => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hl0 : 0 < ‖l‖ := norm_pos_iff.mpr (ne_of_mem_negSec hl)
    have h1 : a * ‖l‖ ≤ 1 / 2 := by
      have := h.trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have h2 : b * ‖l‖ ≤ 1 / 2 := by
      have := h.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have ha' : 1 / 2 ≤ ‖1 + a * l‖ := by linarith [(norm_one_add_mul_ge ha l).1]
    have hb' : 1 / 2 ≤ ‖1 + b * l‖ := by linarith [(norm_one_add_mul_ge hb l).1]
    have hal : 1 + (a : ℂ) * l ≠ 0 := norm_pos_iff.mp (by linarith)
    have hbl : 1 + (b : ℂ) * l ≠ 0 := norm_pos_iff.mp (by linarith)
    have ia : ‖1 + (a : ℂ) * l‖⁻¹ ≤ 2 := (inv_anti₀ (by norm_num) ha').trans_eq (by norm_num)
    have ib : ‖1 + (b : ℂ) * l‖⁻¹ ≤ 2 := (inv_anti₀ (by norm_num) hb').trans_eq (by norm_num)
    rw [norm_smul, kdiff_eq hal hbl, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv,
      Complex.norm_real, Real.norm_eq_abs]
    calc |b - a| * ‖l‖ * (‖1 + (a : ℂ) * l‖⁻¹ * ‖1 + (b : ℂ) * l‖⁻¹) * ‖res A l‖ ≤
          |b - a| * ‖l‖ * (2 * 2) * (Msec / ‖l‖) := by
          gcongr
          exact hA.norm_res_le hl
      _ = K := by field_simp; ring
      _ ≤ K + K / (a * b) := le_add_of_nonneg_right (by positivity)
  · have hl1 : 2 ≤ a * ‖l‖ := by
      have := (le_max_left _ _).trans h
      rw [div_le_iff₀ ha] at this; linarith
    have hl2 : 2 ≤ b * ‖l‖ := by
      have := (le_max_right _ _).trans h
      rw [div_le_iff₀ hb] at this; linarith
    have hl0 : 0 < ‖l‖ := by nlinarith
    have ha' : a * ‖l‖ / 2 ≤ ‖1 + a * l‖ := by linarith [(norm_one_add_mul_ge ha l).2]
    have hb' : b * ‖l‖ / 2 ≤ ‖1 + b * l‖ := by linarith [(norm_one_add_mul_ge hb l).2]
    have hal : 1 + (a : ℂ) * l ≠ 0 := norm_pos_iff.mp (by linarith)
    have hbl : 1 + (b : ℂ) * l ≠ 0 := norm_pos_iff.mp (by linarith)
    have ia : ‖1 + (a : ℂ) * l‖⁻¹ ≤ 2 / (a * ‖l‖) :=
      (inv_anti₀ (by positivity) ha').trans_eq (by rw [inv_div])
    have ib : ‖1 + (b : ℂ) * l‖⁻¹ ≤ 2 / (b * ‖l‖) :=
      (inv_anti₀ (by positivity) hb').trans_eq (by rw [inv_div])
    rw [norm_smul, kdiff_eq hal hbl, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv,
      Complex.norm_real, Real.norm_eq_abs]
    calc |b - a| * ‖l‖ * (‖1 + (a : ℂ) * l‖⁻¹ * ‖1 + (b : ℂ) * l‖⁻¹) * ‖res A l‖ ≤
          |b - a| * ‖l‖ * (2 / (a * ‖l‖) * (2 / (b * ‖l‖))) * (Msec / ‖l‖) := by
          gcongr
          exact hA.norm_res_le hl
      _ = K / (a * b) / ‖l‖ ^ 2 := by field_simp; ring
      _ ≤ (K + K / (a * b)) / ‖l‖ ^ 2 := by
          gcongr; exact le_add_of_nonneg_left hK

/-- `hFun` is bounded near `0` and `O(|λ|⁻²)` at infinity on the reflected sector. -/
theorem IsSectorial.smallLarge_hFun (hA : IsSectorial A θ Msec) (hθ : θ ≤ Real.pi) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : SmallLarge (negSec θ) (hFun A a b) := by
  have h := ((hA.smallLarge_kdiff hθ ha hb).add
    (((smallLarge_sP (inv_pos.mpr ha)).mono (subset_univ _)).smul_const (Jop A a)).neg).add
    (((smallLarge_sP (inv_pos.mpr hb)).mono (subset_univ _)).smul_const (Jop A b))
  refine h.congr (ρ₁ := min (1 / (2 * a)) (1 / (2 * b))) (ρ₂ := 2 / a + 2 / b) (by positivity)
    fun l hl hl' => ?_
  have hne : ∀ c : ℝ, 0 < c → (‖l‖ ≤ 1 / (2 * c) ∨ 2 / c ≤ ‖l‖) → 1 + (c : ℂ) * l ≠ 0 := by
    intro c hc hcl
    refine norm_pos_iff.mp ?_
    rcases hcl with hcl | hcl
    · rw [le_div_iff₀ (by positivity)] at hcl
      linarith [(norm_one_add_mul_ge hc l).1]
    · rw [div_le_iff₀ hc] at hcl
      linarith [(norm_one_add_mul_ge hc l).2]
  have hpos : 0 < 2 / a ∧ 0 < 2 / b := ⟨by positivity, by positivity⟩
  have hal : 1 + (a : ℂ) * l ≠ 0 := hne a ha (by
    rcases hl' with h' | h'
    · exact Or.inl (h'.trans (min_le_left _ _))
    · exact Or.inr (by linarith))
  have hbl : 1 + (b : ℂ) * l ≠ 0 := hne b hb (by
    rcases hl' with h' | h'
    · exact Or.inl (h'.trans (min_le_right _ _))
    · exact Or.inr (by linarith))
  rw [hA.kdiff_smul_res_eq hθ hl ha hb hal hbl]
  abel

/-- Points `-exp w` of the strip lie in the reflected sector. -/
lemma exp_mem_negSec (hθψ : θ < ψ) (hψ0 : 0 < ψ) {w : ℂ}
    (hw : w.im ∈ Icc ψ (2 * Real.pi - ψ)) : exp w ∈ negSec θ :=
  openSec_subset_closedSec θ (neg_exp_mem_openSec hθψ hψ0 hw)

/-- Holomorphy of `e^w hFun(e^w)` on a neighbourhood of the strip `ψ ≤ Im w ≤ 2π - ψ`. -/
theorem IsSectorial.differentiableAt_strip [CompleteSpace X] (hA : IsSectorial A θ Msec)
    (hθ : 0 ≤ θ) (hθψ : θ < ψ) (a b : ℝ) {w : ℂ} (hw : w.im ∈ Icc ψ (2 * Real.pi - ψ)) :
    DifferentiableAt ℂ (fun w => exp w • hFun A a b (exp w)) w := by
  have hψ0 : 0 < ψ := hθ.trans_lt hθψ
  have hm := neg_exp_mem_openSec hθψ hψ0 hw
  have hP : DifferentiableAt ℂ (fun w => plusRes A (-exp w)) w :=
    (hA.hasDerivAt hθ hm).differentiableAt.comp w differentiableAt_exp.neg
  have hne : exp w - 1 ≠ 0 := by
    intro h
    have h1 : -exp w = -1 := by rw [sub_eq_zero.mp h]
    have := hm.2
    rw [h1, arg_neg_one, abs_of_pos Real.pi_pos] at this
    linarith
  show DifferentiableAt ℂ (fun w => exp w • (-plusRes A (-exp w) * (Jop A a - Jop A b) -
    (exp w - 1)⁻¹ • (Jop A a - Jop A b))) w
  exact differentiableAt_exp.smul ((hP.neg.mul_const _).sub
    (((differentiableAt_exp.sub_const 1).inv hne).smul_const _))

/-- Splitting the ray integral of `((1 + aλ)⁻¹ - (1 + bλ)⁻¹) R(λ)` along a ray of the strip. -/
theorem IsSectorial.integral_lineFun_kdiff_eq [CompleteSpace X] (hA : IsSectorial A θ Msec)
    (hθ : 0 ≤ θ) (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {φ : ℝ} (hφ : φ ∈ Icc ψ (2 * Real.pi - ψ)) (hcos : 0 ≤ Real.cos φ)
    (hsin : Real.sin φ ≠ 0) :
    ∫ x, lineFun φ (fun l => (1 / (1 + a * l) - 1 / (1 + b * l)) • res A l) x =
      (∫ x, lineFun φ (hFun A a b) x) + (∫ x, lineFun φ (sP a⁻¹) x) • Jop A a -
        (∫ x, lineFun φ (sP b⁻¹) x) • Jop A b := by
  have hψ0 : 0 < ψ := hθ.trans_lt hθψ
  have hθπ : θ ≤ Real.pi := by linarith [Real.pi_pos]
  have hS : ∀ x : ℝ, exp (x + φ * I) ∈ negSec θ := fun x =>
    exp_mem_negSec hθψ hψ0 (by simpa using hφ)
  have hpt : ∀ x, lineFun φ (fun l => (1 / (1 + a * l) - 1 / (1 + b * l)) • res A l) x =
      lineFun φ (hFun A a b) x + lineFun φ (sP a⁻¹) x • Jop A a -
        lineFun φ (sP b⁻¹) x • Jop A b := by
    intro x
    have hre : 0 ≤ (exp (x + φ * I)).re := by
      rw [exp_line_re]; exact mul_nonneg (Real.exp_pos x).le hcos
    have hne : ∀ c : ℝ, 0 < c → 1 + (c : ℂ) * exp (x + φ * I) ≠ 0 := fun c hc h => by
      have := congrArg Complex.re h
      simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        zero_re] at this
      nlinarith
    simp only [lineFun]
    rw [hA.kdiff_smul_res_eq hθπ (hS x) ha hb (hne a ha) (hne b hb), smul_sub, smul_add,
      smul_smul, smul_smul, smul_eq_mul, smul_eq_mul]
  have hcontH : Continuous (lineFun φ (hFun A a b)) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hc : Continuous fun x : ℝ => (x : ℂ) + φ * I := by fun_prop
    exact ContinuousAt.comp (g := fun w => exp w • hFun A a b (exp w))
      (f := fun x : ℝ => (x : ℂ) + φ * I)
      (hA.differentiableAt_strip hθ hθψ a b (w := x + φ * I) (by simpa using hφ)).continuousAt
      hc.continuousAt
  have iH := (hA.smallLarge_hFun hθπ ha hb).integrable_lineFun hS hcontH
  have iA := integrable_lineFun_sP (inv_pos.mpr ha) hsin
  have iB := integrable_lineFun_sP (inv_pos.mpr hb) hsin
  have i1 : Integrable (fun x => lineFun φ (hFun A a b) x + lineFun φ (sP a⁻¹) x • Jop A a) :=
    iH.add (iA.smul_const _)
  have i2 : Integrable (fun x => lineFun φ (sP b⁻¹) x • Jop A b) := iB.smul_const _
  have i3 : Integrable (fun x => lineFun φ (sP a⁻¹) x • Jop A a) := iA.smul_const _
  simp_rw [hpt]
  rw [integral_sub i1 i2, integral_add iH i3, integral_smul_const, integral_smul_const]

/-- **Resolvent contour identity.** For a sectorial `A` of angle `θ < ψ < π/2` and `a, b > 0`,
`(2πi)⁻¹ ∫_{∂Σ_ψ} ((1 + aλ)⁻¹ - (1 + bλ)⁻¹) (λ - A)⁻¹ dλ = (1 + aA)⁻¹ - (1 + bA)⁻¹`. -/
theorem IsSectorial.sectorBoundaryIntegral_kdiff [CompleteSpace X] (hA : IsSectorial A θ Msec)
    (hθ : 0 ≤ θ) (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    sectorBoundaryIntegral ψ (fun l => 1 / (1 + a * l) - 1 / (1 + b * l)) (res A) =
      Jop A a - Jop A b := by
  have hψ0 : 0 < ψ := hθ.trans_lt hθψ
  have hπ := Real.pi_pos
  have hθπ : θ ≤ Real.pi := by linarith
  have hφ1 : ψ ∈ Icc ψ (2 * Real.pi - ψ) := ⟨le_rfl, by linarith⟩
  have hφ2 : 2 * Real.pi - ψ ∈ Icc ψ (2 * Real.pi - ψ) := ⟨by linarith, le_rfl⟩
  have hcos1 : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcos2 : 0 ≤ Real.cos (2 * Real.pi - ψ) := by rw [Real.cos_two_pi_sub]; exact hcos1
  have hsin1 : Real.sin ψ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith)).ne'
  have hsin2 : Real.sin (2 * Real.pi - ψ) ≠ 0 := by
    rw [Real.sin_two_pi_sub]; exact neg_ne_zero.mpr hsin1
  have hper : 2 * Real.pi - ψ = -ψ + 2 * Real.pi := by ring
  rw [sectorBoundaryIntegral, rayIntegral_eq_integral_lineFun, rayIntegral_eq_integral_lineFun,
    ← lineFun_add_two_pi (-ψ), ← hper, hA.integral_lineFun_kdiff_eq hθ hθψ hψ ha hb hφ1 hcos1 hsin1,
    hA.integral_lineFun_kdiff_eq hθ hθψ hψ ha hb hφ2 hcos2 hsin2]
  have hstrip : ∫ x, lineFun ψ (hFun A a b) x = ∫ x, lineFun (2 * Real.pi - ψ) (hFun A a b) x := by
    have ⟨C, x₁, x₂, ht⟩ := (hA.smallLarge_hFun hθπ ha hb).exp_decay
    exact integral_line_eq_of_strip (G := fun w => exp w • hFun A a b (exp w)) (by linarith)
      (fun w hw => hA.differentiableAt_strip hθ hθψ a b hw)
      (fun w hw h => (ht w (exp_mem_negSec hθψ hψ0 hw)).1 h)
      (fun w hw h => (ht w (exp_mem_negSec hθψ hψ0 hw)).2 h)
  have hs : ∀ p : ℝ, 0 < p → ∫ x, lineFun (2 * Real.pi - ψ) (sP p) x =
      Real.log p + Real.pi * I := by
    intro p hp
    rw [hper, lineFun_add_two_pi]
    exact integral_lineFun_sP_neg hp (by linarith) (by linarith)
  rw [hstrip, hs _ (inv_pos.mpr ha), hs _ (inv_pos.mpr hb),
    integral_lineFun_sP_pos (inv_pos.mpr ha) hψ0 (by linarith),
    integral_lineFun_sP_pos (inv_pos.mpr hb) hψ0 (by linarith)]
  have h2 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  set H := ∫ x, lineFun (2 * Real.pi - ψ) (hFun A a b) x
  have : H + ((Real.log a⁻¹ : ℂ) + Real.pi * I) • Jop A a -
      ((Real.log b⁻¹ : ℂ) + Real.pi * I) • Jop A b -
      (H + ((Real.log a⁻¹ : ℂ) - Real.pi * I) • Jop A a -
      ((Real.log b⁻¹ : ℂ) - Real.pi * I) • Jop A b) =
      (2 * (Real.pi : ℂ) * I) • (Jop A a - Jop A b) := by module
  rw [this, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Points of the two boundary rays `arg λ = ±ψ` lie in the reflected open sector. -/
lemma neg_rayPoint_mem_openSec (hθψ : θ < ψ) (hψ0 : 0 < ψ) (hψπ : ψ < Real.pi) {φ : ℝ}
    (hφ : φ = ψ ∨ φ = -ψ) {r : ℝ} (hr : 0 < r) : -rayPoint φ r ∈ openSec θ := by
  rcases hφ with rfl | rfl
  · rw [← Real.exp_log hr, rayPoint_exp]
    exact neg_exp_mem_openSec hθψ hψ0 (by simp; linarith)
  · rw [← Real.exp_log hr, rayPoint_exp]
    have e : ((Real.log r : ℝ) : ℂ) + ((-ψ : ℝ) : ℂ) * I =
        (((Real.log r : ℝ) : ℂ) + ((2 * Real.pi - ψ : ℝ) : ℂ) * I) - 2 * Real.pi * I := by
      push_cast; ring
    rw [e, exp_periodic.sub_eq]
    refine neg_exp_mem_openSec hθψ hψ0 ?_
    rw [show ((((Real.log r : ℝ) : ℂ) + ((2 * Real.pi - ψ : ℝ) : ℂ) * I)).im =
      2 * Real.pi - ψ by simp]
    exact ⟨by linarith, le_rfl⟩

/-- **Ray bounds for the resolvent.** On both boundary rays `arg λ = ±ψ`, `λ ↦ (λ - A)⁻¹` is
continuous and `‖(λ - A)⁻¹‖ ≤ Msec / |λ|`. -/
theorem IsSectorial.rayResolventBound (hA : IsSectorial A θ Msec) (hθψ : θ < ψ) (hψ0 : 0 < ψ)
    (hψπ : ψ < Real.pi) {φ : ℝ} (hφ : φ = ψ ∨ φ = -ψ) :
    RayResolventBound φ Msec (res A) := by
  have hmem : ∀ r ∈ Ioi (0 : ℝ), -rayPoint φ r ∈ closedSec θ := fun r hr =>
    openSec_subset_closedSec θ (neg_rayPoint_mem_openSec hθψ hψ0 hψπ hφ hr)
  refine ⟨?_, fun r hr => ?_⟩
  · have hc : Continuous fun r : ℝ => -rayPoint φ r := by unfold rayPoint; fun_prop
    exact (hA.continuousOn.comp hc.continuousOn hmem).neg
  · have h := hA.norm_le (hmem r hr)
    rw [norm_neg, rayPoint, norm_ray φ hr.le] at h
    rw [res, norm_neg]
    exact h

end ResolventContour

/-! ## Laplace transform of the two-point contour integral -/

section LaplaceContour

/-- `|e^{-w} - 1| ≤ |w|` for `Re w ≥ 0`. -/
lemma norm_exp_neg_sub_one_le {w : ℂ} (hw : 0 ≤ w.re) : ‖exp (-w) - 1‖ ≤ ‖w‖ := by
  have := (convex_halfSpace_re_le (r := 0)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := exp) (f' := exp) (C := 1) (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx => by rw [norm_exp]; exact Real.exp_le_one_iff.mpr hx) (x := 0) (y := -w)
    (by simp) (by simp; linarith)
  simpa using this

/-- `e^{-y} ≤ y^{-1/2}` for `y > 0`. -/
lemma exp_neg_le_inv_sqrt {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ (√y)⁻¹ := by
  rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos y) (Real.sqrt_pos.mpr hy)]
  have h1 : √y ≤ 1 + y := by nlinarith [Real.sq_sqrt hy.le, Real.sqrt_nonneg y]
  linarith [Real.add_one_le_exp y]

/-- Lower bounds for `‖1 + tλ‖` when `Re λ ≥ 0` and `t ≥ 0`. -/
lemma norm_one_add_ofReal_mul_ge {t : ℝ} (ht : 0 ≤ t) {l : ℂ} (hl : 0 ≤ l.re) :
    1 ≤ ‖1 + t * l‖ ∧ t * ‖l‖ ≤ ‖1 + t * l‖ := by
  have hre : (1 + (t : ℂ) * l).re = 1 + t * l.re := by simp
  have him : (1 + (t : ℂ) * l).im = t * l.im := by simp
  have hsq : ‖1 + (t : ℂ) * l‖ ^ 2 = (1 + t * l.re) ^ 2 + (t * l.im) ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, hre, him]; ring
  have hl2 : ‖l‖ ^ 2 = l.re ^ 2 + l.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have h0 : 0 ≤ ‖1 + (t : ℂ) * l‖ := norm_nonneg _
  constructor
  · nlinarith [mul_nonneg ht hl]
  · nlinarith [mul_nonneg ht hl, mul_nonneg ht (norm_nonneg l), mul_nonneg (mul_nonneg ht ht) hl]

/-- The two-point kernel `e^{-sλ} - (1 + tλ)⁻¹`. -/
def fz (t s : ℝ) (l : ℂ) : ℂ := exp (-((s : ℂ) * l)) - 1 / (1 + t * l)

/-- `√(e^x) = e^{x/2}`. -/
lemma sqrt_exp (x : ℝ) : √(Real.exp x) = Real.exp (x / 2) := by
  rw [show Real.exp x = Real.exp (x / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf,
    Real.sqrt_sq (Real.exp_pos _).le]

/-- Pointwise bound of the two-point kernel on a ray `|arg λ| = |φ|` with `cos φ = c > 0`:
`|e^{-sλ} - (1 + tλ)⁻¹| ≤ (s + t + (s c)^{-1/2} + t⁻¹) e^{-|log |λ||/2}`. -/
lemma norm_fz_le {φ : ℝ} (hc : 0 < Real.cos φ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    ‖fz t s (exp (x + φ * I))‖ ≤
      (s + t + (√(s * Real.cos φ))⁻¹ + t⁻¹) * Real.exp (-|x| / 2) := by
  set l := exp (x + φ * I) with hl
  have hnl : ‖l‖ = Real.exp x := norm_exp_line x φ
  have hrel : l.re = Real.exp x * Real.cos φ := exp_line_re x φ
  have hre0 : 0 ≤ l.re := by rw [hrel]; positivity
  have ⟨h1, h2⟩ := norm_one_add_ofReal_mul_ge ht.le hre0
  have hK : 0 ≤ (√(s * Real.cos φ))⁻¹ := by positivity
  rcases le_total x 0 with hx | hx
  · have habs : -|x| / 2 = x / 2 := by rw [abs_of_nonpos hx]; ring
    rw [habs]
    have e1 : ‖exp (-((s : ℂ) * l)) - 1‖ ≤ s * Real.exp x := by
      refine (norm_exp_neg_sub_one_le ?_).trans ?_
      · simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; positivity
      · rw [norm_mul, norm_ofReal_of_pos hs, hnl]
    have hne : 1 + (t : ℂ) * l ≠ 0 := norm_pos_iff.mp (by linarith)
    have e2 : ‖1 - 1 / (1 + t * l)‖ ≤ t * Real.exp x := by
      have : (1 : ℂ) - 1 / (1 + t * l) = (t * l) / (1 + t * l) := by field_simp; ring
      rw [this, norm_div, norm_mul, norm_ofReal_of_pos ht, hnl, div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ t * Real.exp x)
      linarith
    have hx2 : Real.exp x ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr (by linarith)
    calc ‖fz t s l‖ = ‖(exp (-((s : ℂ) * l)) - 1) + (1 - 1 / (1 + t * l))‖ := by
          rw [fz]; ring_nf
      _ ≤ s * Real.exp x + t * Real.exp x := (norm_add_le _ _).trans (add_le_add e1 e2)
      _ ≤ (s + t) * Real.exp (x / 2) := by nlinarith
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have : 0 ≤ t⁻¹ := by positivity
          linarith
  · have habs : -|x| / 2 = -(x / 2) := by rw [abs_of_nonneg hx]; ring
    rw [habs]
    have hy : 0 < s * (Real.exp x * Real.cos φ) := by positivity
    have e1 : ‖exp (-((s : ℂ) * l))‖ ≤ (√(s * Real.cos φ))⁻¹ * Real.exp (-(x / 2)) := by
      rw [norm_exp]
      have : (-((s : ℂ) * l)).re = -(s * (Real.exp x * Real.cos φ)) := by
        simp only [neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hrel]
      rw [this]
      refine (exp_neg_le_inv_sqrt hy).trans (le_of_eq ?_)
      rw [show s * (Real.exp x * Real.cos φ) = (s * Real.cos φ) * Real.exp x by ring,
        Real.sqrt_mul (by positivity), sqrt_exp, mul_inv, Real.exp_neg]
    have e2 : ‖1 / (1 + (t : ℂ) * l)‖ ≤ t⁻¹ * Real.exp (-(x / 2)) := by
      rw [norm_div, norm_one, div_le_iff₀ (by linarith [Real.exp_pos x, h2, hnl]
        : (0 : ℝ) < ‖1 + (t : ℂ) * l‖)]
      rw [hnl] at h2
      have hx2 : Real.exp (-(x / 2)) * Real.exp x ≥ 1 := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      calc (1 : ℝ) ≤ t⁻¹ * Real.exp (-(x / 2)) * (t * Real.exp x) := by
            rw [show t⁻¹ * Real.exp (-(x / 2)) * (t * Real.exp x) =
              (t⁻¹ * t) * (Real.exp (-(x / 2)) * Real.exp x) by ring, inv_mul_cancel₀ ht.ne',
              one_mul]; exact hx2
        _ ≤ t⁻¹ * Real.exp (-(x / 2)) * ‖1 + (t : ℂ) * l‖ := by gcongr
    calc ‖fz t s l‖ ≤ ‖exp (-((s : ℂ) * l))‖ + ‖1 / (1 + (t : ℂ) * l)‖ := norm_sub_le _ _
      _ ≤ (√(s * Real.cos φ))⁻¹ * Real.exp (-(x / 2)) + t⁻¹ * Real.exp (-(x / 2)) :=
          add_le_add e1 e2
      _ ≤ _ := by
          rw [← add_mul]
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith

/-- The scalar Laplace transform `∫₀^∞ e^{-zs} (e^{-sλ} - (1 + tλ)⁻¹) ds`. -/
lemma integral_laplace_fz {z : ℝ} (hz : 0 < z) (t : ℝ) {l : ℂ} (hl : 0 ≤ l.re) :
    ∫ s in Ioi (0 : ℝ), ((Real.exp (-z * s) : ℝ) : ℂ) * fz t s l =
      1 / (z + l) - 1 / (1 + t * l) / z := by
  have e : ∀ s : ℝ, ((Real.exp (-z * s) : ℝ) : ℂ) * fz t s l =
      exp ((-((z : ℂ) + l)) * s) - (1 / (1 + t * l)) * exp ((-(z : ℂ)) * s) := by
    intro s
    rw [fz, ofReal_exp, mul_sub, ← exp_add]
    push_cast; ring_nf
  simp_rw [e]
  have ha1 : (-((z : ℂ) + l)).re < 0 := by simp; linarith
  have ha2 : (-(z : ℂ)).re < 0 := by simp; linarith
  have hzl : (z : ℂ) + l ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [integral_sub (integrableOn_exp_mul_complex_Ioi ha1 0)
    ((integrableOn_exp_mul_complex_Ioi ha2 0).const_mul _), integral_const_mul,
    integral_exp_mul_complex_Ioi ha1 0, integral_exp_mul_complex_Ioi ha2 0]
  rw [ofReal_zero, mul_zero, mul_zero, exp_zero]
  field_simp

/-- Integrability of `e^{-|x|/2}` on `ℝ`. -/
lemma integrable_exp_neg_abs_half : Integrable (fun x : ℝ => Real.exp (-|x| / 2)) := by
  have h : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
    refine integrable_of_exp_decay (by fun_prop) (C := 1) (x₁ := 0) (x₂ := 0) (fun x hx => ?_)
      (fun x hx => ?_)
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_nonpos hx, neg_neg, one_mul]
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_nonneg hx, one_mul]
  have := h.comp_div (R := 2) two_ne_zero
  convert this using 2 with x
  rw [abs_div, abs_two]; ring_nf

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {D : Submodule ℂ X} {A : D →ₗ[ℂ] X} {θ Msec ψ : ℝ}

/-- `cos (±ψ) = cos ψ`. -/
lemma cos_eq_of_eq_or_eq_neg {φ ψ : ℝ} (hφ : φ = ψ ∨ φ = -ψ) : Real.cos φ = Real.cos ψ := by
  rcases hφ with rfl | rfl
  · rfl
  · exact Real.cos_neg _

/-- Points of the boundary rays lie in the reflected sector. -/
lemma line_mem_negSec (hθψ : θ < ψ) (hψ0 : 0 < ψ) (hψπ : ψ < Real.pi) {φ : ℝ}
    (hφ : φ = ψ ∨ φ = -ψ) (x : ℝ) : exp (x + φ * I) ∈ negSec θ := by
  have := neg_rayPoint_mem_openSec hθψ hψ0 hψπ hφ (Real.exp_pos x)
  rw [rayPoint_exp] at this
  exact openSec_subset_closedSec θ this

/-- Continuity of the resolvent along a boundary ray, in logarithmic coordinates. -/
lemma IsSectorial.continuous_res_line (hA : IsSectorial A θ Msec) (hθψ : θ < ψ) (hψ0 : 0 < ψ)
    (hψπ : ψ < Real.pi) {φ : ℝ} (hφ : φ = ψ ∨ φ = -ψ) :
    Continuous fun x : ℝ => res A (exp (x + φ * I)) := by
  have hc : Continuous fun x : ℝ => -exp (x + φ * I) := by fun_prop
  exact (hA.continuousOn.comp_continuous hc
    (fun x => line_mem_negSec hθψ hψ0 hψπ hφ x)).neg

/-- `‖e^{x+iφ} f(λ) R(λ)‖ ≤ Msec |f(λ)|` on the reflected sector. -/
lemma IsSectorial.norm_lineFun_le (hA : IsSectorial A θ Msec) {φ : ℝ} (f : ℂ → ℂ) {x : ℝ}
    (hx : exp (x + φ * I) ∈ negSec θ) :
    ‖lineFun φ (fun l => f l • res A l) x‖ ≤ Msec * ‖f (exp (x + φ * I))‖ := by
  rw [lineFun, norm_smul, norm_smul, norm_exp_line]
  have h := hA.norm_res_le hx
  rw [norm_exp_line] at h
  calc Real.exp x * (‖f (exp (x + φ * I))‖ * ‖res A (exp (x + φ * I))‖) ≤
      Real.exp x * (‖f (exp (x + φ * I))‖ * (Msec / Real.exp x)) := by gcongr
    _ = Msec * ‖f (exp (x + φ * I))‖ := by
      have := (Real.exp_pos x).ne'; field_simp

/-- **Fubini step.** Along a boundary ray, the Laplace transform in `s` of
`∫ (e^{-sλ} - (1 + tλ)⁻¹) R(λ) dλ` is `∫ ((z + λ)⁻¹ - z⁻¹ (1 + tλ)⁻¹) R(λ) dλ`. -/
theorem IsSectorial.laplace_ray [CompleteSpace X] (hA : IsSectorial A θ Msec) (hθ : 0 ≤ θ)
    (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2) {φ : ℝ} (hφ : φ = ψ ∨ φ = -ψ) {t z : ℝ} (ht : 0 < t)
    (hz : 0 < z) :
    Integrable (fun s : ℝ => ((Real.exp (-z * s) : ℝ) : ℂ) •
        ∫ x, lineFun φ (fun l => fz t s l • res A l) x) (volume.restrict (Ioi 0)) ∧
      ∫ s in Ioi (0 : ℝ), ((Real.exp (-z * s) : ℝ) : ℂ) •
          ∫ x, lineFun φ (fun l => fz t s l • res A l) x =
        ∫ x, lineFun φ (fun l => (1 / (z + l) - 1 / (1 + t * l) / z) • res A l) x := by
  have hψ0 : 0 < ψ := hθ.trans_lt hθψ
  have hψπ : ψ < Real.pi := by linarith [Real.pi_pos]
  have hθπ : θ ≤ Real.pi := by linarith
  have hc : 0 < Real.cos φ := by
    rw [cos_eq_of_eq_or_eq_neg hφ]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ⟩
  set c := Real.cos φ with hcdef
  have hS := line_mem_negSec hθψ hψ0 hψπ hφ
  have hre : ∀ x : ℝ, 0 ≤ (exp (x + φ * I)).re := fun x => by
    rw [exp_line_re]; positivity
  have ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ → (X →L[ℂ] X), f = fun s x =>
      ((Real.exp (-z * s) : ℝ) : ℂ) • lineFun φ (fun l => fz t s l • res A l) x := ⟨_, rfl⟩
  have hRc := hA.continuous_res_line hθψ hψ0 hψπ hφ
  have hcont : Continuous (Function.uncurry f) := by
    have hR' : Continuous fun p : ℝ × ℝ => res A (exp ((p.2 : ℂ) + φ * I)) :=
      hRc.comp continuous_snd
    have hne : ∀ p : ℝ × ℝ, 1 + (t : ℂ) * exp ((p.2 : ℂ) + φ * I) ≠ 0 := fun p =>
      norm_pos_iff.mp (lt_of_lt_of_le one_pos (norm_one_add_ofReal_mul_ge ht.le (hre p.2)).1)
    have hd : Continuous fun p : ℝ × ℝ => 1 + (t : ℂ) * exp ((p.2 : ℂ) + φ * I) := by fun_prop
    have hk : Continuous fun p : ℝ × ℝ => 1 / (1 + (t : ℂ) * exp ((p.2 : ℂ) + φ * I)) :=
      by
        simp only [one_div]
        exact continuous_iff_continuousAt.2 fun p => hd.continuousAt.inv₀ (hne p)
    rw [hfdef]
    simp only [Function.uncurry_def, lineFun, fz]
    fun_prop
  have ⟨g1, hg1def⟩ : ∃ g1 : ℝ → ℝ, g1 = fun s => Real.exp (-z * s) * s +
      (t + t⁻¹) * Real.exp (-z * s) + (√c)⁻¹ * (s ^ (-(1 / 2) : ℝ) * Real.exp (-z * s)) :=
    ⟨_, rfl⟩
  have hg1 : Integrable g1 (volume.restrict (Ioi 0)) := by
    have i1 : IntegrableOn (fun s : ℝ => Real.exp (-z * s) * s) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 1) one_pos hz).congr_fun
        (fun s hs => by simp only [Real.rpow_one]; ring) measurableSet_Ioi
    have i2 : IntegrableOn (fun s : ℝ => Real.exp (-z * s)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 hz
    have i3 : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ) * Real.exp (-z * s)) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < -(1 / 2)) one_pos
        hz).congr_fun (fun s hs => by simp only [Real.rpow_one]) measurableSet_Ioi
    rw [hg1def]
    exact (i1.add (i2.const_mul _)).add (i3.const_mul _)
  have hbound : ∀ s, 0 < s → ∀ x, ‖f s x‖ ≤ Msec * (g1 s * Real.exp (-|x| / 2)) := by
    intro s hs x
    have hM := hA.nonneg hθπ
    have h1 := hA.norm_lineFun_le (fz t s) (hS x)
    have h2 := norm_fz_le hc hs ht x
    have heq : Real.exp (-z * s) * (s + t + (√(s * c))⁻¹ + t⁻¹) = g1 s := by
      simp only [hg1def]
      rw [Real.sqrt_mul hs.le, mul_inv, Real.sqrt_eq_rpow s, ← Real.rpow_neg hs.le]
      ring
    rw [hfdef]
    simp only
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← heq]
    calc Real.exp (-z * s) * ‖lineFun φ (fun l => fz t s l • res A l) x‖ ≤
        Real.exp (-z * s) * (Msec * ((s + t + (√(s * c))⁻¹ + t⁻¹) * Real.exp (-|x| / 2))) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hM)
      _ = _ := by ring
  have hμ : (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) =
      (volume.prod volume).restrict (Ioi 0 ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hint : Integrable (Function.uncurry f) ((volume.restrict (Ioi 0)).prod volume) := by
    refine Integrable.mono' ((hg1.mul_prod integrable_exp_neg_abs_half).const_mul Msec)
      hcont.aestronglyMeasurable ?_
    rw [hμ]
    exact ae_restrict_of_forall_mem (measurableSet_Ioi.prod MeasurableSet.univ)
      fun p hp => hbound p.1 hp.1 p.2
  have e1 : ∀ s, ((Real.exp (-z * s) : ℝ) : ℂ) •
      ∫ x, lineFun φ (fun l => fz t s l • res A l) x = ∫ x, f s x :=
    fun s => by rw [hfdef]; exact (integral_smul _ _).symm
  constructor
  · simp_rw [e1]
    exact hint.integral_prod_left
  · simp_rw [e1]
    rw [integral_integral_swap hint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e2 : ∀ s, f s x = (((Real.exp (-z * s) : ℝ) : ℂ) * fz t s (exp (x + φ * I))) •
        (exp (x + φ * I) • res A (exp (x + φ * I))) := by
      intro s
      simp only [hfdef, lineFun]
      rw [smul_comm (exp (x + φ * I)), smul_smul]
    simp_rw [e2]
    rw [integral_smul_const, integral_laplace_fz hz t (hre x), lineFun, smul_comm]

/-- `1 + a e^{x + iφ} ≠ 0` when `a ≥ 0` and `cos φ ≥ 0`. -/
lemma one_add_ofReal_mul_line_ne_zero {a : ℝ} (ha : 0 ≤ a) {φ : ℝ} (hc : 0 ≤ Real.cos φ)
    (x : ℝ) : 1 + (a : ℂ) * exp (x + φ * I) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le one_pos (norm_one_add_ofReal_mul_ge ha
    (by rw [exp_line_re]; positivity)).1)

/-- Continuity of `x ↦ (1 + a e^{x + iφ})⁻¹` when `cos φ ≥ 0`. -/
lemma continuous_one_div_line {a : ℝ} (ha : 0 ≤ a) {φ : ℝ} (hc : 0 ≤ Real.cos φ) :
    Continuous fun x : ℝ => 1 / (1 + (a : ℂ) * exp (x + φ * I)) := by
  have hd : Continuous fun x : ℝ => 1 + (a : ℂ) * exp (x + φ * I) := by fun_prop
  simp only [one_div]
  exact continuous_iff_continuousAt.2 fun x =>
    hd.continuousAt.inv₀ (one_add_ofReal_mul_line_ne_zero ha hc x)

/-- Continuity in `s` of the ray integral of `(e^{-sλ} - (1 + tλ)⁻¹) R(λ)`. -/
theorem IsSectorial.continuousOn_ray_fz [CompleteSpace X] (hA : IsSectorial A θ Msec)
    (hθ : 0 ≤ θ) (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2) {φ : ℝ} (hφ : φ = ψ ∨ φ = -ψ) {t : ℝ}
    (ht : 0 < t) :
    ContinuousOn (fun s : ℝ => ∫ x, lineFun φ (fun l => fz t s l • res A l) x) (Ioi 0) := by
  have hψ0 : 0 < ψ := hθ.trans_lt hθψ
  have hψπ : ψ < Real.pi := by linarith [Real.pi_pos]
  have hθπ : θ ≤ Real.pi := by linarith
  have hM := hA.nonneg hθπ
  have hc : 0 < Real.cos φ := by
    rw [cos_eq_of_eq_or_eq_neg hφ]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ⟩
  have hS := line_mem_negSec hθψ hψ0 hψπ hφ
  have hRc := hA.continuous_res_line hθψ hψ0 hψπ hφ
  have hk := continuous_one_div_line ht.le hc.le
  have hcx : ∀ s : ℝ, Continuous (fun x => lineFun φ (fun l => fz t s l • res A l) x) := by
    intro s
    simp only [lineFun, fz]
    fun_prop
  intro s₀ hs₀
  have hs₀' : (0 : ℝ) < s₀ := hs₀
  refine ContinuousAt.continuousWithinAt ?_
  set Kmax := 2 * s₀ + t + (√(s₀ / 2 * Real.cos φ))⁻¹ + t⁻¹
  refine continuousAt_of_dominated (bound := fun x => Msec * (Kmax * Real.exp (-|x| / 2)))
    (Eventually.of_forall fun s => (hcx s).aestronglyMeasurable) ?_
    ((integrable_exp_neg_abs_half.const_mul Kmax).const_mul Msec) ?_
  · filter_upwards [Ioo_mem_nhds (by linarith : s₀ / 2 < s₀) (by linarith : s₀ < 2 * s₀)]
      with s hs
    refine Eventually.of_forall fun x => ?_
    have hspos : 0 < s := by linarith [hs.1]
    refine (hA.norm_lineFun_le (fz t s) (hS x)).trans (mul_le_mul_of_nonneg_left ?_ hM)
    refine (norm_fz_le hc hspos ht x).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h1 : (√(s * Real.cos φ))⁻¹ ≤ (√(s₀ / 2 * Real.cos φ))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hs.1.le hc.le))
    linarith [hs.2]
  · refine Eventually.of_forall fun x => ?_
    have : Continuous fun s : ℝ => lineFun φ (fun l => fz t s l • res A l) x := by
      simp only [lineFun, fz]
      fun_prop
    exact this.continuousAt

/-- Integrability of `((1 + aλ)⁻¹ - (1 + bλ)⁻¹) R(λ)` along the boundary rays. -/
theorem IsSectorial.integrable_lineFun_kdiff (hA : IsSectorial A θ Msec) (hθ : 0 ≤ θ)
    (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2) {φ : ℝ} (hφ : φ = ψ ∨ φ = -ψ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    Integrable (lineFun φ (fun l => (1 / (1 + a * l) - 1 / (1 + b * l)) • res A l)) := by
  have hψ0 : 0 < ψ := hθ.trans_lt hθψ
  have hψπ : ψ < Real.pi := by linarith [Real.pi_pos]
  have hθπ : θ ≤ Real.pi := by linarith
  have hc : 0 < Real.cos φ := by
    rw [cos_eq_of_eq_or_eq_neg hφ]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ⟩
  have hRc := hA.continuous_res_line hθψ hψ0 hψπ hφ
  have hka := continuous_one_div_line ha.le hc.le
  have hkb := continuous_one_div_line hb.le hc.le
  refine (hA.smallLarge_kdiff hθπ ha hb).integrable_lineFun
    (line_mem_negSec hθψ hψ0 hψπ hφ) ?_
  unfold lineFun
  fun_prop

omit [NormedSpace ℂ X] in
/-- Additivity of the ray integral. -/
lemma rayIntegral_add [NormedSpace ℂ X] {φ : ℝ} {f g : ℂ → ℂ} {R : ℂ → X →L[ℂ] X}
    (hf : IntegrableOn (fun r : ℝ => (f (rayPoint φ r) * exp (φ * I)) • R (rayPoint φ r)) (Ioi 0))
    (hg : IntegrableOn (fun r : ℝ => (g (rayPoint φ r) * exp (φ * I)) • R (rayPoint φ r))
      (Ioi 0)) :
    rayIntegral φ (fun l => f l + g l) R = rayIntegral φ f R + rayIntegral φ g R := by
  unfold rayIntegral
  rw [← integral_add hf hg]
  congr 1
  funext r
  rw [add_mul, add_smul]

/-- Homogeneity of the ray integral. -/
lemma rayIntegral_const_mul {φ : ℝ} (c : ℂ) (f : ℂ → ℂ) (R : ℂ → X →L[ℂ] X) :
    rayIntegral φ (fun l => c * f l) R = c • rayIntegral φ f R := by
  unfold rayIntegral
  rw [← integral_smul]
  congr 1
  funext r
  rw [smul_smul, mul_assoc]

/-- Homogeneity of the sector-boundary integral. -/
lemma sectorBoundaryIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (R : ℂ → X →L[ℂ] X) :
    sectorBoundaryIntegral ψ (fun l => c * f l) R = c • sectorBoundaryIntegral ψ f R := by
  unfold sectorBoundaryIntegral
  rw [rayIntegral_const_mul, rayIntegral_const_mul, ← smul_sub, smul_comm]

/-- Uniform bound `sup_{s > 0} ‖(2πi)⁻¹ ∫_{∂Σ_ψ} (e^{-sλ} - (1 + tλ)⁻¹) R(λ) dλ‖ < ∞`. -/
theorem IsSectorial.exists_norm_twoPoint_le [CompleteSpace X] (hA : IsSectorial A θ Msec)
    (hθ : 0 ≤ θ) (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2) {t : ℝ} (ht : 0 < t) :
    ∃ C, ∀ s, 0 < s → ‖sectorBoundaryIntegral ψ (fz t s) (res A)‖ ≤ C := by
  have hψ0 : 0 < ψ := hθ.trans_lt hθψ
  have hψπ : ψ < Real.pi := by linarith [Real.pi_pos]
  have hθπ : θ ≤ Real.pi := by linarith
  set B := Msec * (1 * (1 + 1 / Real.cos ψ) + 4 * 1)
  refine ⟨‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * (B + B) + (Msec + Msec), fun s hs => ?_⟩
  have hfun : fz t s = fun l => twoPointRegularizer (Polynomial.X) ((s : ℂ) * l) +
      (1 / (1 + s * l) - 1 / (1 + t * l)) := by
    funext l
    simp [fz, twoPointRegularizer]
  have ha : ∀ u ∈ sectorExpImage ψ, ‖(Polynomial.X : Polynomial ℂ).eval u‖ ≤ 1 := fun u hu => by
    rw [Polynomial.eval_X]
    exact mem_closedBall_zero_iff.mp (sectorExpImage_subset_closedBall hψ0 hψ hu)
  have hb : ∀ u ∈ sectorExpImage ψ,
      ‖(Polynomial.X : Polynomial ℂ).derivative.eval u‖ ≤ 1 := fun u _ => by simp
  have hP : ∀ φ : ℝ, (φ = ψ ∨ φ = -ψ) →
      IntegrableOn (fun r : ℝ => (twoPointRegularizer Polynomial.X (s * rayPoint φ r) *
        exp (φ * I)) • res A (rayPoint φ r)) (Ioi 0) ∧
      ‖rayIntegral φ (fun l => twoPointRegularizer Polynomial.X (s * l)) (res A)‖ ≤ B := by
    intro φ hφ
    have habs : |φ| ≤ ψ := by rcases hφ with rfl | rfl <;> simp [abs_of_pos hψ0]
    exact integrableOn_rayIntegrand hψ0 hψ habs (hA.rayResolventBound hθψ hψ0 hψπ hφ) ha hb hs
  have hK : ∀ φ : ℝ, (φ = ψ ∨ φ = -ψ) →
      IntegrableOn (fun r : ℝ => ((1 / (1 + s * rayPoint φ r) - 1 / (1 + t * rayPoint φ r)) *
        exp (φ * I)) • res A (rayPoint φ r)) (Ioi 0) := fun φ hφ =>
    (integrableOn_ray_iff φ (fun l => 1 / (1 + s * l) - 1 / (1 + t * l)) (res A)).mpr
      (hA.integrable_lineFun_kdiff hθ hθψ hψ hφ hs ht)
  have hsplit : sectorBoundaryIntegral ψ (fz t s) (res A) =
      sectorBoundaryIntegral ψ (fun l => twoPointRegularizer Polynomial.X (s * l)) (res A) +
        sectorBoundaryIntegral ψ (fun l => 1 / (1 + s * l) - 1 / (1 + t * l)) (res A) := by
    rw [hfun]
    unfold sectorBoundaryIntegral
    rw [rayIntegral_add (f := fun l => twoPointRegularizer Polynomial.X (s * l))
      (g := fun l => 1 / (1 + s * l) - 1 / (1 + t * l)) (hP _ (Or.inr rfl)).1 (hK _ (Or.inr rfl)),
      rayIntegral_add (f := fun l => twoPointRegularizer Polynomial.X (s * l))
      (g := fun l => 1 / (1 + s * l) - 1 / (1 + t * l)) (hP _ (Or.inl rfl)).1 (hK _ (Or.inl rfl))]
    module
  rw [hsplit, hA.sectorBoundaryIntegral_kdiff hθ hθψ hψ hs ht]
  have h1 : ‖sectorBoundaryIntegral ψ (fun l => twoPointRegularizer Polynomial.X (s * l))
      (res A)‖ ≤ ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * (B + B) := by
    rw [sectorBoundaryIntegral, norm_smul]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add (hP _ (Or.inr rfl)).2 (hP _ (Or.inl rfl)).2)
  calc _ ≤ ‖sectorBoundaryIntegral ψ (fun l => twoPointRegularizer Polynomial.X (s * l))
        (res A)‖ + (‖Jop A s‖ + ‖Jop A t‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    _ ≤ _ := add_le_add h1 (add_le_add (hA.norm_Jop_le hθπ hs) (hA.norm_Jop_le hθπ ht))

/-- The Laplace transform in `s` of `(2πi)⁻¹ ∫_{∂Σ_ψ} (e^{-sλ} - (1 + tλ)⁻¹) R(λ) dλ` is
`(z + A)⁻¹ - z⁻¹ (1 + tA)⁻¹`. -/
theorem IsSectorial.laplace_twoPoint [CompleteSpace X] (hA : IsSectorial A θ Msec)
    (hθ : 0 ≤ θ) (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2) {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    Integrable (fun s : ℝ => ((Real.exp (-z * s) : ℝ) : ℂ) •
        sectorBoundaryIntegral ψ (fz t s) (res A)) (volume.restrict (Ioi 0)) ∧
      ∫ s in Ioi (0 : ℝ), ((Real.exp (-z * s) : ℝ) : ℂ) •
          sectorBoundaryIntegral ψ (fz t s) (res A) =
        plusRes A z - (z : ℂ)⁻¹ • Jop A t := by
  have ⟨i1, e1⟩ := hA.laplace_ray hθ hθψ hψ (Or.inr rfl) ht hz
  have ⟨i2, e2⟩ := hA.laplace_ray hθ hθψ hψ (Or.inl rfl) ht hz
  have hG : ∀ s : ℝ, ((Real.exp (-z * s) : ℝ) : ℂ) • sectorBoundaryIntegral ψ (fz t s) (res A) =
      (2 * (Real.pi : ℂ) * I)⁻¹ • ((((Real.exp (-z * s) : ℝ) : ℂ) •
        ∫ x, lineFun (-ψ) (fun l => fz t s l • res A l) x) -
        (((Real.exp (-z * s) : ℝ) : ℂ) • ∫ x, lineFun ψ (fun l => fz t s l • res A l) x)) := by
    intro s
    rw [sectorBoundaryIntegral, rayIntegral_eq_integral_lineFun, rayIntegral_eq_integral_lineFun,
      smul_comm, smul_sub]
  simp_rw [hG]
  refine ⟨(i1.sub i2).smul ((2 * (Real.pi : ℂ) * I)⁻¹), ?_⟩
  rw [integral_smul, integral_sub i1 i2, e1, e2, ← rayIntegral_eq_integral_lineFun,
    ← rayIntegral_eq_integral_lineFun]
  show sectorBoundaryIntegral ψ (fun l => 1 / (z + l) - 1 / (1 + t * l) / z) (res A) = _
  have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hg : (fun l : ℂ => 1 / (z + l) - 1 / (1 + t * l) / z) =
      fun l => (z : ℂ)⁻¹ * (1 / (1 + ((z⁻¹ : ℝ) : ℂ) * l) - 1 / (1 + t * l)) := by
    funext l
    have : (1 : ℂ) + ((z⁻¹ : ℝ) : ℂ) * l = (z : ℂ)⁻¹ * (z + l) := by
      push_cast; field_simp
    rw [this, one_div, one_div (_ * _), mul_inv, inv_inv, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hz0, one_mul, div_eq_mul_inv, one_div]
    ring
  rw [hg, sectorBoundaryIntegral_const_mul,
    hA.sectorBoundaryIntegral_kdiff hθ hθψ hψ (inv_pos.mpr hz) ht]
  conv_lhs => rw [Jop]
  rw [ofReal_inv, inv_inv, smul_sub, smul_smul, inv_mul_cancel₀ hz0, one_smul]

end LaplaceContour

/-! ## Identification with the semigroup -/

section Identification

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {θ Msec ψ : ℝ}

/-- `∫₀^∞ e^{-zs} ds = z⁻¹`. -/
lemma integral_exp_neg_mul_Ioi_complex {z : ℝ} (hz : 0 < z) :
    ∫ s in Ioi (0 : ℝ), ((Real.exp (-z * s) : ℝ) : ℂ) = (z : ℂ)⁻¹ := by
  rw [integral_complex_ofReal, integral_exp_mul_Ioi (by linarith : -z < 0) 0]
  simp

/-- **Dunford–Cauchy two-point representation.** For a bounded `C₀`-semigroup `T(t) = e^{-tA}`
whose negative generator is sectorial of angle `θ < ψ < π/2`, for all `s, t > 0`:
`T(s) - (1 + tA)⁻¹ = (2πi)⁻¹ ∫_{∂Σ_ψ} (e^{-sλ} - (1 + tλ)⁻¹) (λ - A)⁻¹ dλ`. -/
theorem IsSectorial.operator_sub_Jop_eq (T : C0Semigroup X) {M : ℝ}
    (hM : ∀ t : NNReal, ‖T t‖ ≤ M) (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ)
    (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2) {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : 0 < s) :
    T s.toNNReal - Jop T.negGen.toFun t =
      sectorBoundaryIntegral ψ (fz t s) (res T.negGen.toFun) := by
  set A := T.negGen.toFun
  have hθπ : θ ≤ Real.pi := by linarith [Real.pi_pos]
  have ⟨CG, hCG⟩ := hA.exists_norm_twoPoint_le hθ hθψ hψ ht
  have hGc : ContinuousOn (fun s => sectorBoundaryIntegral ψ (fz t s) (res A)) (Ioi 0) := by
    have h1 := hA.continuousOn_ray_fz hθ hθψ hψ (Or.inr rfl) ht
    have h2 := hA.continuousOn_ray_fz hθ hθψ hψ (Or.inl rfl) ht
    have : (fun s => sectorBoundaryIntegral ψ (fz t s) (res A)) = fun s =>
        (2 * (Real.pi : ℂ) * I)⁻¹ • ((∫ x, lineFun (-ψ) (fun l => fz t s l • res A l) x) -
          ∫ x, lineFun ψ (fun l => fz t s l • res A l) x) := by
      funext s
      rw [sectorBoundaryIntegral, rayIntegral_eq_integral_lineFun,
        rayIntegral_eq_integral_lineFun]
    rw [this]
    exact (h1.sub h2).const_smul ((2 * (Real.pi : ℂ) * I)⁻¹)
  ext x
  have key := eqOn_of_laplace_eq (f := fun s => sectorBoundaryIntegral ψ (fz t s) (res A) x)
    (g := fun s => T s.toNNReal x - Jop A t x)
    ((ContinuousLinearMap.apply ℂ X x).continuous.comp_continuousOn hGc)
    ((T.continuous_orbit_toNNReal x).continuousOn.sub continuousOn_const)
    (C := CG * ‖x‖) (D := M * ‖x‖ + Msec * ‖x‖)
    (fun s hs => ((sectorBoundaryIntegral ψ (fz t s) (res A)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hCG s hs) (norm_nonneg _)))
    (fun s hs => (norm_sub_le _ _).trans (add_le_add
      (((T s.toNNReal).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)))
      (((Jop A t).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hA.norm_Jop_le hθπ ht) (norm_nonneg _)))))
    (fun z hz => ?_) hs
  · exact key.symm
  · have ⟨hint, heq⟩ := hA.laplace_twoPoint hθ hθψ hψ ht hz
    have hzc : 0 < (z : ℂ).re := by simpa using hz
    have ⟨R, hRl, hR1, hR2, _⟩ := laplace_resolvent T hM hzc
    have hRinv : IsBoundedInverse A (z : ℂ) R :=
      ⟨fun x => (hR1 x).1, fun x => (hR1 x).2, fun y => hR2 y.1 y.2⟩
    have hP : plusRes A z = R := plusRes_eq hRinv
    have i1 : IntegrableOn (fun s : ℝ => ((Real.exp (-z * s) : ℝ) : ℂ) • T s.toNNReal x)
        (Ioi 0) :=
      integrableOn_laplace (T.continuous_orbit_toNNReal x).continuousOn (C := M * ‖x‖)
        (fun s _ => ((T s.toNNReal).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))) hz
    have i2 : IntegrableOn (fun s : ℝ => ((Real.exp (-z * s) : ℝ) : ℂ) • Jop A t x) (Ioi 0) :=
      integrableOn_laplace continuousOn_const (C := ‖Jop A t x‖) (fun _ _ => le_rfl) hz
    have hlap : ∫ s in Ioi (0 : ℝ), ((Real.exp (-z * s) : ℝ) : ℂ) • T s.toNNReal x =
        laplaceIntegral T z x := by
      rw [laplaceIntegral]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      rw [ofReal_exp]; push_cast; ring_nf
    calc ∫ s in Ioi (0 : ℝ), ((Real.exp (-z * s) : ℝ) : ℂ) •
          sectorBoundaryIntegral ψ (fz t s) (res A) x =
        ∫ s in Ioi (0 : ℝ), (((Real.exp (-z * s) : ℝ) : ℂ) •
          sectorBoundaryIntegral ψ (fz t s) (res A)) x := rfl
      _ = (∫ s in Ioi (0 : ℝ), ((Real.exp (-z * s) : ℝ) : ℂ) •
          sectorBoundaryIntegral ψ (fz t s) (res A)) x :=
        (ContinuousLinearMap.integral_apply hint x).symm
      _ = R x - (z : ℂ)⁻¹ • Jop A t x := by rw [heq, hP]; rfl
      _ = ∫ s in Ioi (0 : ℝ), ((Real.exp (-z * s) : ℝ) : ℂ) • (T s.toNNReal x - Jop A t x) := by
        simp_rw [smul_sub]
        rw [integral_sub i1 i2, hlap, integral_smul_const, integral_exp_neg_mul_Ioi_complex hz,
          hRl]

omit [CompleteSpace X] in
/-- **(a) Ray bounds.** Under sectoriality of angle `θ < ψ < π/2`, the resolvent
`R(λ) = (λ - A)⁻¹` satisfies the ray hypotheses of `TwoPointCauchyNecessity` on both rays
`arg λ = ±ψ`, and `‖(1 + tA)⁻¹‖ ≤ Msec` for every `t > 0`. -/
theorem sectorial_rayResolventBound (T : C0Semigroup X) (hA : IsSectorial T.negGen.toFun θ Msec)
    (hθ : 0 ≤ θ) (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2) :
    RayResolventBound ψ Msec (res T.negGen.toFun) ∧
      RayResolventBound (-ψ) Msec (res T.negGen.toFun) ∧
      ∀ t, 0 < t → ‖Jop T.negGen.toFun t‖ ≤ Msec := by
  have hψ0 : 0 < ψ := hθ.trans_lt hθψ
  have hψπ : ψ < Real.pi := by linarith [Real.pi_pos]
  exact ⟨hA.rayResolventBound hθψ hψ0 hψπ (Or.inl rfl),
    hA.rayResolventBound hθψ hψ0 hψπ (Or.inr rfl),
    fun t ht => hA.norm_Jop_le (by linarith) ht⟩

/-- **(b) The two-point Cauchy representation**, in exactly the form of the hypothesis `hrep` of
`TwoPointCauchyNecessity.exists_geometric_bound`: for all `t > 0` and `m ≥ 1`,
`T(mt) - (1 + tA)⁻¹ = (2πi)⁻¹ ∫_{∂Σ_ψ} (e^{-mtλ} - (1 + tλ)⁻¹) (λ - A)⁻¹ dλ`. -/
theorem sectorial_twoPoint_cauchy_rep (T : C0Semigroup X) {M : ℝ}
    (hM : ∀ t : NNReal, ‖T t‖ ≤ M) (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ)
    (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2) :
    ∀ t, 0 < t → ∀ m : ℕ, 1 ≤ m → (fun s : ℝ => T s.toNNReal) (m * t) - Jop T.negGen.toFun t =
      sectorBoundaryIntegral ψ (fun l => exp (-((m : ℂ) * t * l)) - 1 / (1 + t * l))
        (res T.negGen.toFun) := by
  intro t ht m hm
  have hs : 0 < (m : ℝ) * t := mul_pos (by exact_mod_cast hm) ht
  have hfun : fz t ((m : ℝ) * t) = fun l => exp (-((m : ℂ) * t * l)) - 1 / (1 + t * l) := by
    funext l
    simp only [fz, ofReal_mul, ofReal_natCast]
  have := hA.operator_sub_Jop_eq T hM hθ hθψ hψ ht hs
  rw [hfun] at this
  exact this

omit [CompleteSpace X] in
/-- The semigroup law in the form `T(m t) = T(t)^m` (for every real `t`, reading `T` at
`max t 0`). -/
lemma operator_toNNReal_nat_mul (T : C0Semigroup X) (m : ℕ) (t : ℝ) :
    T ((m : ℝ) * t).toNNReal = T t.toNNReal ^ m := by
  rw [Real.toNNReal_mul (Nat.cast_nonneg m), Real.toNNReal_natCast, ← nsmul_eq_mul]
  induction m with
  | zero => rw [zero_smul, pow_zero, T.operator_zero]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, ← ih]
    exact T.operator_add _ _

omit [CompleteSpace X] in
/-- For a `C₀`-semigroup, `P(T)(t) = P(T(t))`. -/
lemma polyOfFamily_semigroup (T : C0Semigroup X) (P : Polynomial ℂ) (t : ℝ) :
    polyOfFamily P (fun s : ℝ => T s.toNNReal) t = Polynomial.aeval (T t.toNNReal) P :=
  polyOfFamily_eq_aeval (fun m _ => operator_toNNReal_nat_mul T m t) P

/-- **(c) Global necessity for sectorial `C₀`-semigroups.** Let `T(t) = e^{-tA}` be a bounded
`C₀`-semigroup on a complex Banach space whose negative generator is sectorial of angle
`θ < π/2` (`0 ∈ σ(A)` allowed). If `|w(1)| < ‖w‖_∞`, then there are `C` and
`0 < η < ‖w‖_∞` with `‖w(T(t))^N‖ ≤ C η^N` for all `N` and all `t > 0`. -/
theorem global_necessity (T : C0Semigroup X) {M : ℝ} (hM : ∀ t : NNReal, ‖T t‖ ≤ M)
    (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ) (hθ2 : θ < Real.pi / 2)
    (w : Polynomial ℂ) (hw : ‖w.eval 1‖ < discNorm w) :
    ∃ C η : ℝ, 0 < η ∧ η < discNorm w ∧
      ∀ N : ℕ, ∀ t : ℝ, 0 < t → ‖Polynomial.aeval (T t.toNNReal) w ^ N‖ ≤ C * η ^ N := by
  set ψ := (θ + Real.pi / 2) / 2
  have hθψ : θ < ψ := by simp only [ψ]; linarith
  have hψ : ψ < Real.pi / 2 := by simp only [ψ]; linarith
  have hψ0 : 0 < ψ := hθ.trans_lt hθψ
  have ⟨hRp, hRm, hJ⟩ := sectorial_rayResolventBound T hA hθ hθψ hψ
  have ⟨C, η, hη0, hηD, hb⟩ := exists_geometric_bound (T := fun s : ℝ => T s.toNNReal) hψ0 hψ
    hRp hRm hJ
    (sectorial_twoPoint_cauchy_rep T hM hA hθ hθψ hψ) w hw
  refine ⟨C, η, hη0, hηD, fun N t ht => ?_⟩
  have := hb N t ht
  rwa [polyOfFamily_semigroup, map_pow] at this

/-- **Root test below `‖w‖_∞`** for sectorial `C₀`-semigroups: under the hypotheses of
`global_necessity` there are `N₀` and `ρ < ‖w‖_∞` with `sup_{t>0} ‖w(T(t))^N‖ ≤ ρ^N` and
`(sup_{t>0} ‖w(T(t))^N‖)^{1/N} < ‖w‖_∞` for all `N ≥ N₀`. -/
theorem eventually_sup_root_lt_discNorm_of_sectorial (T : C0Semigroup X) {M : ℝ}
    (hM : ∀ t : NNReal, ‖T t‖ ≤ M) (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ)
    (hθ2 : θ < Real.pi / 2) (w : Polynomial ℂ) (hw : ‖w.eval 1‖ < discNorm w) :
    ∃ N₀ : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ρ < discNorm w ∧ ∀ N, N₀ ≤ N →
      (∀ t : ℝ, 0 < t → ‖Polynomial.aeval (T t.toNNReal) w ^ N‖ ≤ ρ ^ N) ∧
      (⨆ t : Ioi (0 : ℝ), ‖Polynomial.aeval (T (t : ℝ).toNNReal) w ^ N‖) ^ ((N : ℝ)⁻¹) <
        discNorm w := by
  set ψ := (θ + Real.pi / 2) / 2
  have hθψ : θ < ψ := by simp only [ψ]; linarith
  have hψ : ψ < Real.pi / 2 := by simp only [ψ]; linarith
  have hψ0 : 0 < ψ := hθ.trans_lt hθψ
  have ⟨hRp, hRm, hJ⟩ := sectorial_rayResolventBound T hA hθ hθψ hψ
  have ⟨N₀, ρ, hρ0, hρD, hb⟩ := eventually_sup_root_lt_discNorm
    (T := fun s : ℝ => T s.toNNReal) hψ0 hψ hRp hRm hJ
    (sectorial_twoPoint_cauchy_rep T hM hA hθ hθψ hψ) w hw
  refine ⟨N₀, ρ, hρ0, hρD, fun N hN => ?_⟩
  have ⟨h1, h2⟩ := hb N hN
  simp only [polyOfFamily_semigroup, map_pow] at h1 h2
  exact ⟨h1, h2⟩

end Identification

end

end BeurlingKatoRevisited.DunfordTwoPointBridge

