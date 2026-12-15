/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import BeurlingKatoRevisited.DunfordTwoPointBridge
import BeurlingKatoRevisited.DefectSufficiency
import BeurlingKatoRevisited.FeketeAndWienerAlgebra

/-!
# Global equivalences for bounded `C₀`-semigroups

Let `T(t) = e^{-tA}` be a `C₀`-semigroup on a complex Banach space `E` with `‖T t‖ ≤ M` for all
`t ≥ 0`, and let `A` be its negative generator. Sectoriality is understood in the sense of
`DunfordTwoPointBridge.IsSectorial`: for `z ≠ 0` with `|arg z| ≤ π - θ`, `z + A` has a bounded
inverse `R` with `‖z‖ ‖R‖ ≤ Msec`. `discNorm w = max_{|z| = 1} |w(z)|`.

## Results

* `isSectorial_of_sector_bound`: the sector conclusion `|arg z| ≤ π/2 + arctan(1/(2C₀))` of
  `DefectSufficiency` is sectoriality of angle `θ = π/2 - arctan(1/(2C₀)) ∈ [0, π/2)`.
* `circlePoly ζ = (1 + ζ̄ z)/2`: for `|ζ| = 1`, `ζ ≠ 1`, one has `circlePoly ζ (ζ) = 1`,
  `discNorm (circlePoly ζ) = 1` and `|circlePoly ζ (1)| < 1`.
* `sectorial_implies_global_onePoint_kato`: sectoriality of angle `θ < π/2` implies, for every
  `ζ` on the unit circle other than `1`, that `ζ - T t` is invertible for all `t > 0` with
  `sup_{t > 0} ‖(ζ - T t)⁻¹‖ < ∞`.
* `global_equivalence`: on a nontrivial space, the following are equivalent:
  (1) `A` is sectorial of some angle `θ ∈ [0, π/2)`;
  (2) for every polynomial `w` with `|w(1)| < ‖w‖_∞` there is `N ≥ 1` with
      `sup_{t > 0} ‖w(T t)^N‖ < ‖w‖_∞^N`;
  (3) for some polynomial `w` and some `N`, `sup_{t > 0} ‖w(T t)^N‖ < ‖w‖_∞^N`;
  (4) for some `ζ` on the unit circle, `ζ ≠ 1`, `sup_{t > 0} ‖(ζ - T t)⁻¹‖ < ∞`;
  (5) the same for every such `ζ`;
  (6) for some `w` with `|w(1)| < ‖w‖_∞`, the global rate `γ_glob` of `t ↦ w(T t)` is
      `< ‖w‖_∞`;
  (7) the same for every such `w`.
  Suprema over `t > 0` are expressed by a real bound `ρ`.
* `tsum_smul_pow_cauchyPow`, `wienerOfFamily_cauchyPow_semigroup`: for `Σ (m + 1) |c_m| < ∞`,
  `Σ_m (c^{*N})_m T(m t) = (Σ_m c_m T(m t))^N` (Cauchy product of absolutely convergent operator
  series, `T(m t) = T(t)^m`).
* `global_wiener_necessity`: for sectorial `A` of angle `θ < ψ < π/2` and
  `w = Σ c_m z^m` with `Σ (m + 1) |c_m| < ∞`, `|w| ≤ α` and `|w'| ≤ L` on `K_ψ`,
  `‖w(T(t))^N‖ ≤ (1 + 2 Msec) α^N + (Msec / π)(N L α^{N-1}(1 + 1 / cos ψ) + 4 α^N)` for all
  `t > 0` and `N`, where `w(T(t))^N` is the true operator power.
-/

namespace BeurlingKatoRevisited.MainEquivalences

noncomputable section

open Complex Polynomial Set Filter Topology Metric
open scoped NNReal ENNReal Real
open BeurlingKatoRevisited.ComplexC0Semigroup BeurlingKatoRevisited.SectorialExtension
  BeurlingKatoRevisited.TwoPointCauchyNecessity BeurlingKatoRevisited.DunfordTwoPointBridge
  BeurlingKatoRevisited.DefectSufficiency BeurlingKatoRevisited.FeketeAndWienerAlgebra

/-! ## The sector angle -/

/-- The sector conclusion `|arg z| ≤ π/2 + arctan(1/(2C₀))` gives sectoriality of angle
`θ = π/2 - arctan(1/(2C₀))`, and `0 ≤ θ < π/2`. -/
theorem isSectorial_of_sector_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Submodule ℂ E} {A : D →ₗ[ℂ] E} {C₀ Msec : ℝ} (hC₀ : 0 < C₀)
    (h : ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π / 2 + Real.arctan (1 / (2 * C₀)) →
      ∃ R : E →L[ℂ] E, IsBoundedInverse A z R ∧ ‖z‖ * ‖R‖ ≤ Msec) :
    0 ≤ π / 2 - Real.arctan (1 / (2 * C₀)) ∧ π / 2 - Real.arctan (1 / (2 * C₀)) < π / 2 ∧
      IsSectorial A (π / 2 - Real.arctan (1 / (2 * C₀))) Msec := by
  have h1 := Real.arctan_lt_pi_div_two (1 / (2 * C₀))
  have h2 : 0 < Real.arctan (1 / (2 * C₀)) := Real.arctan_pos.2 (by positivity)
  exact ⟨by linarith, by linarith, fun z hz harg => h z hz (by linarith)⟩

/-! ## Scalar facts on the unit circle -/

/-- The supremum `discNorm w` is a maximum of `|w|` on the unit circle. -/
theorem exists_norm_eval_eq_discNorm (w : ℂ[X]) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖w.eval ζ‖ = discNorm w := by
  obtain ⟨ζ, hζ, hmax⟩ := exists_isMaxOn_norm_eval_unitCircle w
  refine ⟨ζ, hζ, le_antisymm ?_ ?_⟩
  · exact norm_eval_le_discNorm_of_mem_sphere w (mem_sphere_zero_iff_norm.2 hζ)
  · refine csSup_le ⟨_, mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hζ)⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hmax z (mem_sphere_zero_iff_norm.1 hz)

/-- `0 ≤ discNorm w`. -/
theorem discNorm_nonneg (w : ℂ[X]) : 0 ≤ discNorm w := by
  obtain ⟨ζ, -, h⟩ := exists_norm_eval_eq_discNorm w
  rw [← h]; exact norm_nonneg _

/-- The polynomial `w_ζ(z) = (1 + ζ̄ z) / 2`. -/
def circlePoly (ζ : ℂ) : ℂ[X] := C (1 / 2) + C (starRingEnd ℂ ζ / 2) * X

lemma eval_circlePoly (ζ z : ℂ) : (circlePoly ζ).eval z = (1 + starRingEnd ℂ ζ * z) / 2 := by
  simp only [circlePoly, eval_add, eval_C, eval_mul, eval_X]; ring

/-- `w_ζ(ζ) = 1` for `|ζ| = 1`. -/
lemma eval_circlePoly_self {ζ : ℂ} (hζ : ‖ζ‖ = 1) : (circlePoly ζ).eval ζ = 1 := by
  rw [eval_circlePoly, Complex.conj_mul', hζ]; norm_num

/-- `|w_ζ(z)| ≤ 1` on the closed unit disc. -/
lemma norm_eval_circlePoly_le {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : ‖z‖ ≤ 1) :
    ‖(circlePoly ζ).eval z‖ ≤ 1 := by
  rw [eval_circlePoly, norm_div, Complex.norm_ofNat]
  have : ‖1 + starRingEnd ℂ ζ * z‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_conj, hζ, one_mul]
    linarith
  linarith

/-- `discNorm w_ζ = 1` for `|ζ| = 1`. -/
theorem discNorm_circlePoly {ζ : ℂ} (hζ : ‖ζ‖ = 1) : discNorm (circlePoly ζ) = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz, h⟩ := exists_norm_eval_eq_discNorm (circlePoly ζ)
    rw [← h]; exact norm_eval_circlePoly_le hζ hz.le
  · have := norm_eval_le_discNorm_of_mem_sphere (circlePoly ζ) (mem_sphere_zero_iff_norm.2 hζ)
    rwa [eval_circlePoly_self hζ, norm_one] at this

/-- Strict triangle inequality on the unit circle: `|1 + u| < 2` for `|u| = 1`, `u ≠ 1`. -/
lemma norm_one_add_lt_two {u : ℂ} (hu : ‖u‖ = 1) (hu1 : u ≠ 1) : ‖1 + u‖ < 2 := by
  have hp := parallelogram_law_with_norm ℝ (1 : ℂ) u
  rw [norm_one, hu] at hp
  have hpos : 0 < ‖1 - u‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hu1))
  have h0 := norm_nonneg (1 + u)
  nlinarith

/-- `|w_ζ(1)| < 1` for `|ζ| = 1`, `ζ ≠ 1`. -/
theorem norm_eval_one_circlePoly_lt {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) :
    ‖(circlePoly ζ).eval 1‖ < 1 := by
  rw [eval_circlePoly, mul_one, norm_div, Complex.norm_ofNat]
  have hc : starRingEnd ℂ ζ ≠ 1 := by
    intro h; apply hζ1
    rw [← Complex.conj_conj ζ, h, map_one]
  have := norm_one_add_lt_two (by rwa [Complex.norm_conj]) hc
  linarith

/-- The gap condition `|w_ζ(1)| < discNorm w_ζ`. -/
theorem norm_eval_one_circlePoly_lt_discNorm {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) :
    ‖(circlePoly ζ).eval 1‖ < discNorm (circlePoly ζ) := by
  rw [discNorm_circlePoly hζ]; exact norm_eval_one_circlePoly_lt hζ hζ1

/-! ## Uniform bounds for `w(T t)` -/

section Equivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `‖w(T t)‖ ≤ (Σ_k |w_k|) M` for a semigroup bounded by `M`. -/
theorem norm_aeval_operator_le (T : C0Semigroup E) {M : ℝ} (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M)
    (w : ℂ[X]) (t : ℝ≥0) :
    ‖aeval (T t) w‖ ≤ (∑ k ∈ Finset.range (w.natDegree + 1), ‖w.coeff k‖) * M := by
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [pow_operator]
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))

/-- A real bound for all members of a family bounds `powerSup`. -/
theorem powerSup_le_ofReal {𝓐 ι : Type*} [NormedRing 𝓐] {B : ι → 𝓐} {N : ℕ} {ρ : ℝ}
    (h : ∀ i, ‖B i ^ N‖ ≤ ρ) : powerSup B N ≤ ENNReal.ofReal ρ :=
  iSup_le fun i => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h i)

/-- The family `t ↦ w(T t)`, `t > 0`, is bounded: `powerSup _ 1 ≠ ∞`. -/
theorem powerSup_aeval_one_ne_top (T : C0Semigroup E) {M : ℝ} (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M)
    (w : ℂ[X]) :
    powerSup (fun t : {t : ℝ≥0 // 0 < t} => aeval (T t.1) w) 1 ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (powerSup_le_ofReal fun t => by rw [pow_one]; exact norm_aeval_operator_le T hM w t.1)

/-- A strict real bound `sup_{t > 0} ‖w(T t)^N‖ ≤ ρ < c^N` (`N ≥ 1`) gives `γ_glob < c`. -/
theorem gammaGlob_lt_of_bound (T : C0Semigroup E) {M : ℝ} (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M)
    (w : ℂ[X]) {N : ℕ} (hN : 1 ≤ N) {ρ c : ℝ} (hc : 0 < c) (hρc : ρ < c ^ N)
    (hρ : ∀ t : ℝ≥0, 0 < t → ‖aeval (T t) w ^ N‖ ≤ ρ) :
    gammaGlob (fun t : {t : ℝ≥0 // 0 < t} => aeval (T t.1) w) < ENNReal.ofReal c := by
  rw [gammaGlob_lt_iff (powerSup_aeval_one_ne_top T hM w)]
  refine ⟨N, hN, (powerSup_le_ofReal
    (B := fun t : {t : ℝ≥0 // 0 < t} => aeval (T t.1) w) fun t => hρ t.1 t.2).trans_lt ?_⟩
  rw [← ENNReal.ofReal_pow hc.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos hc N)).2 hρc

/-- Conversely, `γ_glob < c` gives `N ≥ 1` and a real bound
`sup_{t > 0} ‖w(T t)^N‖ ≤ ρ < c^N`. -/
theorem exists_bound_of_gammaGlob_lt (T : C0Semigroup E) {M : ℝ} (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M)
    (w : ℂ[X]) {c : ℝ} (hc : 0 ≤ c)
    (h : gammaGlob (fun t : {t : ℝ≥0 // 0 < t} => aeval (T t.1) w) < ENNReal.ofReal c) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ ρ : ℝ, ρ < c ^ N ∧ ∀ t : ℝ≥0, 0 < t → ‖aeval (T t) w ^ N‖ ≤ ρ := by
  rw [gammaGlob_lt_iff (powerSup_aeval_one_ne_top T hM w)] at h
  obtain ⟨N, hN, hlt⟩ := h
  rw [← ENNReal.ofReal_pow hc] at hlt
  have hne : powerSup (fun t : {t : ℝ≥0 // 0 < t} => aeval (T t.1) w) N ≠ ∞ :=
    ne_top_of_lt hlt
  refine ⟨N, hN, _, ENNReal.toReal_lt_of_lt_ofReal hlt, fun t ht => ?_⟩
  have := ENNReal.toReal_mono hne
    (le_iSup (fun s : {t : ℝ≥0 // 0 < t} => ‖aeval (T s.1) w ^ N‖ₑ) ⟨t, ht⟩)
  rwa [toReal_eNorm] at this

/-! ## Sectoriality implies the one-point Kato condition -/

variable [CompleteSpace E]

/-- **Sectoriality implies the global one-point Kato condition.** If `‖T t‖ ≤ M` and the
negative generator is sectorial of angle `θ ∈ [0, π/2)`, then for every `ζ` with `|ζ| = 1`,
`ζ ≠ 1`, the operators `ζ - T t` (`t > 0`) are invertible with a uniform bound on the
inverses. -/
theorem sectorial_implies_global_onePoint_kato (T : C0Semigroup E) {M θ Msec : ℝ}
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M) (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ)
    (hθ2 : θ < π / 2) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) :
    ∃ K : ℝ, ∀ t : ℝ≥0, 0 < t →
      IsUnit (ζ • (1 : E →L[ℂ] E) - T t) ∧ ‖Ring.inverse (ζ • (1 : E →L[ℂ] E) - T t)‖ ≤ K := by
  set w := circlePoly ζ
  obtain ⟨C, η, hη0, hη1, hb⟩ :=
    global_necessity T hM hA hθ hθ2 w (norm_eval_one_circlePoly_lt_discNorm hζ hζ1)
  rw [discNorm_circlePoly hζ] at hη1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C * η ^ N < 1 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hη0.le hη1).const_mul C
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds one_pos)).exists
  have hfam := family_isUnit_and_norm_inverse_le (𝓐 := E →L[ℂ] E) {t : ℝ≥0 | 0 < t}
    (fun t => T t) (w ^ N) hζ.le (ρ := C * η ^ N) (M := M)
    (fun t _ i _ => by rw [pow_operator]; exact hM _)
    (fun t ht => by
      rw [map_pow]
      have := hb N (t : ℝ) (NNReal.coe_pos.2 ht)
      rwa [Real.toNNReal_coe] at this)
    (by rw [eval_pow, norm_pow, eval_circlePoly_self hζ, norm_one, one_pow]; exact hN)
  refine ⟨(M * ∑ k ∈ Finset.range ((w ^ N).natDegree + 1), (k : ℝ) * ‖(w ^ N).coeff k‖) /
    (‖eval ζ (w ^ N)‖ - C * η ^ N), fun t ht => ?_⟩
  have := hfam t ht
  rwa [Algebra.algebraMap_eq_smul_one] at this

/-- Sectoriality of angle `θ ∈ [0, π/2)` gives, for every polynomial `w` with
`|w(1)| < ‖w‖_∞`, some `N ≥ 1` and `ρ < ‖w‖_∞^N` with `‖w(T t)^N‖ ≤ ρ` for all `t > 0`. -/
theorem sectorial_implies_polynomial_bound (T : C0Semigroup E) {M θ Msec : ℝ}
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M) (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ)
    (hθ2 : θ < π / 2) (w : ℂ[X]) (hw : ‖w.eval 1‖ < discNorm w) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ ρ : ℝ, ρ < discNorm w ^ N ∧
      ∀ t : ℝ≥0, 0 < t → ‖aeval (T t) w ^ N‖ ≤ ρ := by
  obtain ⟨C, η, hη0, hηD, hb⟩ := global_necessity T hM hA hθ hθ2 w hw
  set D := discNorm w
  have hD : 0 < D := hη0.trans hηD
  obtain ⟨N, hN1, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ C * (η / D) ^ N < 1 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hη0.le hD.le)
      ((div_lt_one hD).2 hηD)).const_mul C
    rw [mul_zero] at this
    exact ((eventually_ge_atTop 1).and (this.eventually (gt_mem_nhds one_pos))).exists
  refine ⟨N, hN1, C * η ^ N, ?_, fun t ht => ?_⟩
  · have hDN : 0 < D ^ N := pow_pos hD N
    have e : C * η ^ N = C * (η / D) ^ N * D ^ N := by
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ hDN.ne']
    rw [e]
    calc C * (η / D) ^ N * D ^ N < 1 * D ^ N := mul_lt_mul_of_pos_right hN hDN
      _ = D ^ N := one_mul _
  · have := hb N (t : ℝ) (NNReal.coe_pos.2 ht)
    rwa [Real.toNNReal_coe] at this

/-- A global polynomial defect bound `sup_{t > 0} ‖w(T t)^N‖ ≤ ρ < ‖w‖_∞^N` implies
sectoriality of some angle `θ ∈ [0, π/2)`. -/
theorem exists_isSectorial_of_polynomial_bound [Nontrivial E] (T : C0Semigroup E) {M : ℝ}
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M) (w : ℂ[X]) (N : ℕ) {ρ : ℝ} (hρD : ρ < discNorm w ^ N)
    (hρ : ∀ t : ℝ≥0, 0 < t → ‖aeval (T t) w ^ N‖ ≤ ρ) :
    ∃ θ Msec : ℝ, 0 ≤ θ ∧ θ < π / 2 ∧ IsSectorial T.negGen.toFun θ Msec := by
  obtain ⟨ζ, hζ, hζD⟩ := exists_norm_eval_eq_discNorm w
  obtain ⟨C₀, hC₀, Msec, h⟩ :=
    global_defect_implies_sectorial T hM w N hρ ⟨ζ, hζ, by rwa [hζD]⟩
  obtain ⟨h1, h2, h3⟩ := isSectorial_of_sector_bound hC₀ h
  exact ⟨_, Msec, h1, h2, h3⟩

/-- The one-point Kato condition at a single `ζ ≠ 1` on the unit circle implies sectoriality of
some angle `θ ∈ [0, π/2)`. -/
theorem exists_isSectorial_of_onePoint (T : C0Semigroup E) {M : ℝ}
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) {K : ℝ}
    (hK : ∀ t : ℝ≥0, 0 < t →
      IsUnit (ζ • (1 : E →L[ℂ] E) - T t) ∧ ‖Ring.inverse (ζ • (1 : E →L[ℂ] E) - T t)‖ ≤ K) :
    ∃ θ Msec : ℝ, 0 ≤ θ ∧ θ < π / 2 ∧ IsSectorial T.negGen.toFun θ Msec := by
  obtain ⟨φ₀, hφ₀, hexp⟩ := exists_angle_of_norm_eq_one hζ hζ1
  have hC₀ : 0 < 2 * π * max 1 M * max 1 K := by positivity
  obtain ⟨h1, h2, h3⟩ := isSectorial_of_sector_bound hC₀ (fun z hz harg =>
    onePoint_sectorial' T hφ₀ (M := max 1 M) (K := max 1 K)
      (fun t => (hM t).trans (le_max_right _ _))
      (fun t ht => by rw [hexp]; exact (hK t ht).1)
      (fun t ht => by rw [hexp]; exact (hK t ht).2.trans (le_max_right _ _)) hz harg)
  exact ⟨_, _, h1, h2, h3⟩

/-! ## The main equivalence theorem -/

/-- **Global equivalence theorem.** For a `C₀`-semigroup with `‖T t‖ ≤ M` on a nontrivial complex
Banach space, with negative generator `A`, the following are equivalent:
1. `A` is sectorial of some angle `θ ∈ [0, π/2)`;
2. for every polynomial `w` with `|w(1)| < ‖w‖_∞` there are `N ≥ 1` and `ρ < ‖w‖_∞^N` with
   `‖w(T t)^N‖ ≤ ρ` for all `t > 0`;
3. there are a polynomial `w`, `N` and `ρ < ‖w‖_∞^N` with `‖w(T t)^N‖ ≤ ρ` for all `t > 0`;
4. for some `ζ ≠ 1` with `|ζ| = 1`, all `ζ - T t` (`t > 0`) are invertible with uniformly
   bounded inverses;
5. the same holds for every `ζ ≠ 1` with `|ζ| = 1`;
6. for some `w` with `|w(1)| < ‖w‖_∞`, `γ_glob(t ↦ w(T t)) < ‖w‖_∞`;
7. for every `w` with `|w(1)| < ‖w‖_∞`, `γ_glob(t ↦ w(T t)) < ‖w‖_∞`. -/
theorem global_equivalence [Nontrivial E] (T : C0Semigroup E) {M : ℝ}
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M) :
    List.TFAE [
      ∃ θ Msec : ℝ, 0 ≤ θ ∧ θ < π / 2 ∧ IsSectorial T.negGen.toFun θ Msec,
      ∀ w : ℂ[X], ‖w.eval 1‖ < discNorm w → ∃ N : ℕ, 1 ≤ N ∧ ∃ ρ : ℝ, ρ < discNorm w ^ N ∧
        ∀ t : ℝ≥0, 0 < t → ‖aeval (T t) w ^ N‖ ≤ ρ,
      ∃ (w : ℂ[X]) (N : ℕ) (ρ : ℝ), ρ < discNorm w ^ N ∧
        ∀ t : ℝ≥0, 0 < t → ‖aeval (T t) w ^ N‖ ≤ ρ,
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ ≠ 1 ∧ ∃ K : ℝ, ∀ t : ℝ≥0, 0 < t →
        IsUnit (ζ • (1 : E →L[ℂ] E) - T t) ∧ ‖Ring.inverse (ζ • (1 : E →L[ℂ] E) - T t)‖ ≤ K,
      ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ ≠ 1 → ∃ K : ℝ, ∀ t : ℝ≥0, 0 < t →
        IsUnit (ζ • (1 : E →L[ℂ] E) - T t) ∧ ‖Ring.inverse (ζ • (1 : E →L[ℂ] E) - T t)‖ ≤ K,
      ∃ w : ℂ[X], ‖w.eval 1‖ < discNorm w ∧
        gammaGlob (fun t : {t : ℝ≥0 // 0 < t} => aeval (T t.1) w) < ENNReal.ofReal (discNorm w),
      ∀ w : ℂ[X], ‖w.eval 1‖ < discNorm w →
        gammaGlob (fun t : {t : ℝ≥0 // 0 < t} => aeval (T t.1) w) <
          ENNReal.ofReal (discNorm w)] := by
  have hm1 : ‖(-1 : ℂ)‖ = 1 := by simp
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  tfae_have 1 → 5 := fun ⟨θ, Msec, hθ, hθ2, hA⟩ ζ hζ hζ1 =>
    sectorial_implies_global_onePoint_kato T hM hA hθ hθ2 hζ hζ1
  tfae_have 5 → 4 := fun h => ⟨-1, hm1, hne, h (-1) hm1 hne⟩
  tfae_have 4 → 1 := fun ⟨ζ, hζ, hζ1, K, hK⟩ => exists_isSectorial_of_onePoint T hM hζ hζ1 hK
  tfae_have 1 → 2 := fun ⟨θ, Msec, hθ, hθ2, hA⟩ w hw =>
    sectorial_implies_polynomial_bound T hM hA hθ hθ2 w hw
  tfae_have 2 → 3 := fun h => by
    obtain ⟨N, -, ρ, hρD, hρ⟩ := h (circlePoly (-1)) (norm_eval_one_circlePoly_lt_discNorm hm1 hne)
    exact ⟨circlePoly (-1), N, ρ, hρD, hρ⟩
  tfae_have 3 → 1 := fun ⟨w, N, ρ, hρD, hρ⟩ =>
    exists_isSectorial_of_polynomial_bound T hM w N hρD hρ
  tfae_have 2 → 7 := fun h w hw => by
    obtain ⟨N, hN, ρ, hρD, hρ⟩ := h w hw
    exact gammaGlob_lt_of_bound T hM w hN ((norm_nonneg _).trans_lt hw) hρD hρ
  tfae_have 7 → 6 := fun h =>
    ⟨circlePoly (-1), norm_eval_one_circlePoly_lt_discNorm hm1 hne,
      h _ (norm_eval_one_circlePoly_lt_discNorm hm1 hne)⟩
  tfae_have 6 → 3 := fun ⟨w, _, hγ⟩ => by
    obtain ⟨N, -, ρ, hρD, hρ⟩ := exists_bound_of_gammaGlob_lt T hM w (discNorm_nonneg w) hγ
    exact ⟨w, N, ρ, hρD, hρ⟩
  tfae_finish

end Equivalence

/-! ## The Wiener algebra `A^{1,1}`: operator powers -/

section Wiener

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Cauchy product of operator power series.** In a complete normed algebra, if
`‖S^m‖ ≤ M` for all `m` and `Σ |c_m|, Σ |d_m| < ∞`, then
`Σ_m (c * d)_m S^m = (Σ_m c_m S^m)(Σ_m d_m S^m)`. -/
theorem tsum_smul_pow_cauchyMul {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℂ 𝓐] [CompleteSpace 𝓐]
    (S : 𝓐) {M : ℝ} (hS : ∀ m : ℕ, ‖S ^ m‖ ≤ M) {c d : ℕ → ℂ} (hc : Summable fun m => ‖c m‖)
    (hd : Summable fun m => ‖d m‖) :
    ∑' m, cauchyMul c d m • S ^ m = (∑' m, c m • S ^ m) * (∑' m, d m • S ^ m) := by
  have key : ∀ {e : ℕ → ℂ}, (Summable fun m => ‖e m‖) → Summable fun m => ‖e m • S ^ m‖ :=
    fun {e} he => (he.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hS m) (norm_nonneg _)))
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (key hc) (key hd)]
  refine tsum_congr fun m => ?_
  rw [cauchyMul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [smul_mul_smul_comm, ← pow_add, hp]

/-- **Powers of operator power series.** Under `‖S^m‖ ≤ M` and `Σ (m + 1) |c_m| < ∞`,
`Σ_m (c^{*N})_m S^m = (Σ_m c_m S^m)^N`. -/
theorem tsum_smul_pow_cauchyPow {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℂ 𝓐] [CompleteSpace 𝓐]
    (S : 𝓐) {M : ℝ} (hS : ∀ m : ℕ, ‖S ^ m‖ ≤ M) {c : ℕ → ℂ}
    (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖) (N : ℕ) :
    ∑' m, cauchyPow c N m • S ^ m = (∑' m, c m • S ^ m) ^ N := by
  induction N with
  | zero =>
    rw [pow_zero, tsum_eq_single 0 (fun m hm => by simp [cauchyPow, hm])]
    simp [cauchyPow]
  | succ N ih =>
    rw [cauchyPow, tsum_smul_pow_cauchyMul S hS
      (summable_norm_of_summable_succ_mul (summable_cauchyPow hc N))
      (summable_norm_of_summable_succ_mul hc), ih, pow_succ]

/-- For the semigroup family `s ↦ T(max s 0)`, `w(T)(t) = Σ_m c_m T(t)^m`. -/
theorem wienerOfFamily_semigroup (T : C0Semigroup E) (c : ℕ → ℂ) (t : ℝ) :
    wienerOfFamily c (fun s : ℝ => T s.toNNReal) t = ∑' m, c m • T t.toNNReal ^ m := by
  refine tsum_congr fun m => ?_
  congr 1
  split_ifs with h
  · rw [h, pow_zero]
  · exact operator_toNNReal_nat_mul T m t

variable [CompleteSpace E]

/-- **`A^{1,1}` functional calculus is multiplicative on powers.** For a semigroup with
`‖T t‖ ≤ M` and `Σ (m + 1) |c_m| < ∞`,
`Σ_m (c^{*N})_m T(m t) = (Σ_m c_m T(m t))^N`. -/
theorem wienerOfFamily_cauchyPow_semigroup (T : C0Semigroup E) {M : ℝ}
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M) {c : ℕ → ℂ}
    (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖) (N : ℕ) (t : ℝ) :
    wienerOfFamily (cauchyPow c N) (fun s : ℝ => T s.toNNReal) t =
      wienerOfFamily c (fun s : ℝ => T s.toNNReal) t ^ N := by
  rw [wienerOfFamily_semigroup, wienerOfFamily_semigroup]
  exact tsum_smul_pow_cauchyPow _ (fun m => by rw [← operator_toNNReal_nat_mul]; exact hM _) hc N

/-- **Global `A^{1,1}` necessity for sectorial semigroups.** Let `‖T t‖ ≤ M` and let the negative
generator be sectorial of angle `θ`, `0 ≤ θ < ψ < π/2`. Let `w = Σ c_m z^m` with
`Σ (m + 1) |c_m| < ∞`, `|w| ≤ α` and `|w'| ≤ L` on `K_ψ`. Then for every `N` and `t > 0`,
`‖w(T(t))^N‖ ≤ (1 + 2 Msec) α^N + (Msec / π)(N L α^{N-1}(1 + 1 / cos ψ) + 4 α^N)`,
where `w(T(t)) = Σ_m c_m T(m t)`. -/
theorem global_wiener_necessity (T : C0Semigroup E) {M θ Msec ψ : ℝ}
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M) (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ)
    (hθψ : θ < ψ) (hψ : ψ < π / 2) {c : ℕ → ℂ}
    (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖) {α L : ℝ}
    (hα : ∀ u ∈ sectorExpImage ψ, ‖wienerEval c u‖ ≤ α)
    (hL : ∀ u ∈ sectorExpImage ψ, ‖wienerDeriv c u‖ ≤ L) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖wienerOfFamily c (fun s : ℝ => T s.toNNReal) t ^ N‖ ≤ (1 + 2 * Msec) * α ^ N +
      Msec / π * (N * L * α ^ (N - 1) * (1 + 1 / Real.cos ψ) + 4 * α ^ N) := by
  have hψ0 : 0 < ψ := hθ.trans_lt hθψ
  obtain ⟨hRp, hRm, hJ⟩ := sectorial_rayResolventBound T hA hθ hθψ hψ
  rw [← wienerOfFamily_cauchyPow_semigroup T hM hc N t]
  exact norm_wienerOfFamily_cauchyPow_le hψ0 hψ hRp hRm (hJ t ht) ht
    (sectorial_twoPoint_cauchy_rep T hM hA hθ hθψ hψ t ht) hc hα hL N

omit [CompleteSpace E] in
/-- A power series with `Σ |c_m| < ∞` is holomorphic on the open unit disc and continuous on the
closed unit disc (`DiffContOnCl ℂ (wienerEval c) (ball 0 1)`). -/
theorem diffContOnCl_wienerEval {c : ℕ → ℂ} (hc : Summable fun m => ‖c m‖) :
    DiffContOnCl ℂ (wienerEval c) (ball 0 1) := by
  have hb : ∀ m, ∀ u ∈ closedBall (0 : ℂ) 1, ‖c m * u ^ m‖ ≤ ‖c m‖ := fun m u hu => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le_one (mem_closedBall_zero_iff.1 hu) m)
  refine ⟨differentiableOn_tsum_of_summable_norm hc (fun m => by fun_prop) isOpen_ball
    fun m u hu => hb m u (ball_subset_closedBall hu), ?_⟩
  rw [closure_ball _ one_ne_zero]
  exact continuousOn_tsum (fun m => by fun_prop) hc hb

omit [CompleteSpace E] in
/-- **Strict maximum-modulus separation in `A^{1,1}(𝔻)`.** If `Σ |c_m| < ∞`, `|w(z)| ≤ D` on the
unit circle and `|w(1)| < D`, then `|w(u)| < D` at every point `u` of the open unit disc. -/
theorem norm_wienerEval_lt_of_mem_ball {c : ℕ → ℂ} (hc : Summable fun m => ‖c m‖) {D : ℝ}
    (hD : ∀ z ∈ sphere (0 : ℂ) 1, ‖wienerEval c z‖ ≤ D) (h1 : ‖wienerEval c 1‖ < D)
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : ‖wienerEval c u‖ < D := by
  have hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖wienerEval c z‖ ≤ D := fun z hz =>
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (diffContOnCl_wienerEval hc)
      (fun z hz => hD z (by rwa [frontier_ball _ one_ne_zero] at hz))
      (by rwa [closure_ball _ one_ne_zero])
  by_contra hcon
  push Not at hcon
  have hmax : IsMaxOn (norm ∘ wienerEval c) (ball (0 : ℂ) 1) u :=
    isMaxOn_iff.mpr fun z hz => (hle z (ball_subset_closedBall hz)).trans hcon
  have h2 := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball (diffContOnCl_wienerEval hc) hu hmax
    (show (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) by rw [closure_ball _ one_ne_zero]; simp)
  simp only [Function.comp_apply, Function.const_apply] at h2
  linarith

/-- **Geometric `A^{1,1}(𝔻)` necessity bound.** For a bounded `C₀`-semigroup whose negative
generator is sectorial of angle `θ ∈ [0, π/2)`, every `w ∈ A^{1,1}(𝔻)` with `|w| ≤ D` on `𝕋` and
`|w(1)| < D` satisfies `‖w(T(t))^N‖ ≤ C η^N` for all `N` and `t > 0` with `0 < η < D`. -/
theorem global_wiener_geometric_bound (T : C0Semigroup E) {M θ Msec : ℝ}
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M) (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ)
    (hθ2 : θ < π / 2) {c : ℕ → ℂ}
    (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖) {D : ℝ}
    (hD : ∀ z ∈ sphere (0 : ℂ) 1, ‖wienerEval c z‖ ≤ D) (h1 : ‖wienerEval c 1‖ < D) :
    ∃ C η : ℝ, 0 < η ∧ η < D ∧ ∀ N : ℕ, ∀ t : ℝ, 0 < t →
      ‖wienerOfFamily c (fun s : ℝ => T s.toNNReal) t ^ N‖ ≤ C * η ^ N := by
  have hc1 := summable_norm_of_summable_succ_mul hc
  have hc2 := summable_nat_mul_norm_of_summable_succ_mul hc
  set ψ := (θ + π / 2) / 2 with hψd
  have hθψ : θ < ψ := by linarith
  have hψ : ψ < π / 2 := by linarith
  have hψ0 : 0 < ψ := hθ.trans_lt hθψ
  have hKc := isCompact_sectorExpImage hψ0 hψ
  have hKb := sectorExpImage_subset_closedBall hψ0 hψ
  have hcont : ContinuousOn (wienerEval c) (closedBall 0 1) := by
    have := (diffContOnCl_wienerEval hc1).2; rwa [closure_ball _ one_ne_zero] at this
  obtain ⟨u, hu, hmax⟩ := hKc.exists_isMaxOn ⟨0, zero_mem_sectorExpImage⟩ (hcont.mono hKb).norm
  set α := ‖wienerEval c u‖
  have hα0 : 0 ≤ α := norm_nonneg _
  have hαD : α < D := by
    by_cases h : u = 1
    · simp only [α, h]; exact h1
    · exact norm_wienerEval_lt_of_mem_ball hc1 hD h1
        (by simpa using norm_lt_one_of_mem_sectorExpImage hψ0 hψ hu h)
  set L := ∑' m : ℕ, (m : ℝ) * ‖c m‖
  have hL0 : 0 ≤ L := tsum_nonneg fun m => by positivity
  have hL : ∀ v ∈ sectorExpImage ψ, ‖wienerDeriv c v‖ ≤ L := fun v hv => by
    refine tsum_of_norm_bounded hc2.hasSum fun m => ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, mul_comm ‖c m‖]
    exact mul_le_of_le_one_right (by positivity)
      (norm_pow_le_one (mem_closedBall_zero_iff.1 (hKb hv)) _)
  have hM0 : 0 ≤ Msec := hA.nonneg (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ⟩
  have hpi := Real.pi_pos
  set η := (α + D) / 2 with hηd
  have hαη : α < η := by linarith
  have hsub : 0 < η - α := sub_pos.2 hαη
  refine ⟨(1 + 2 * Msec) + Msec / π * (L * (1 + 1 / Real.cos ψ) / (η - α) + 4), η,
    by linarith, by linarith, fun N t ht => ?_⟩
  refine (global_wiener_necessity T hM hA hθ hθψ hψ hc (fun v hv => isMaxOn_iff.1 hmax v hv) hL N
    ht).trans ?_
  have e1 : α ^ N ≤ η ^ N := pow_le_pow_left₀ hα0 hαη.le N
  have e2 : (N : ℝ) * L * α ^ (N - 1) ≤ L * (η ^ N / (η - α)) := by
    rw [mul_comm (N : ℝ) L, mul_assoc]
    exact mul_le_mul_of_nonneg_left (nat_mul_pow_pred_le hα0 hαη N) hL0
  calc _ ≤ (1 + 2 * Msec) * η ^ N + Msec / π * (L * (η ^ N / (η - α)) *
        (1 + 1 / Real.cos ψ) + 4 * η ^ N) := by gcongr
    _ = _ := by field_simp

end Wiener

end

end BeurlingKatoRevisited.MainEquivalences
