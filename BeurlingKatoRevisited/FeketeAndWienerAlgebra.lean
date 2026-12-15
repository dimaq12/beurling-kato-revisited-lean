/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import BeurlingKatoRevisited.TwoPointCauchyNecessity
import BeurlingKatoRevisited.RenormingSharpness
import BeurlingKatoRevisited.ComplexC0Semigroup

/-!
# Fekete's lemma for power suprema and the Wiener algebra `A^{1,1}`

## Fekete's lemma and the global exponential rate

* `tendsto_rpow_iInf_of_submultiplicative`: if `a : ℕ → ℝ≥0∞` satisfies
  `a (N + M) ≤ a N * a M` and `a 1 < ∞`, then `a N ^ (1 / N) → inf_{N ≥ 1} a N ^ (1 / N)`.
  Zero terms are allowed; the hypothesis `a 1 < ∞` cannot be dropped (the sequence equal to `1`
  at even and `∞` at odd indices is submultiplicative and its roots do not converge).
  The proof reduces to `Submultiplicative.eventually_rpow_lt_of_rpow_lt` from Mathlib.
* For a family `B : ι → 𝓐` in a normed ring, `powerSup B N = sup_t ‖B t ^ N‖` (in `ℝ≥0∞`) is
  submultiplicative (`submultiplicative_powerSup`). `gammaGlob B` is the upper rate
  `limsup_N (powerSup B N) ^ (1 / N)` (`RenormingSharpness.powerLimsup`). If the family is
  bounded (`powerSup B 1 ≠ ∞`), then this `limsup` is a limit (`tendsto_gammaGlob`), equals
  `inf_{N ≥ 1} (powerSup B N) ^ (1 / N)` (`gammaGlob_eq_iInf`), and
  `gammaGlob B < c ↔ ∃ N ≥ 1, powerSup B N < c ^ N` for every `c ∈ ℝ≥0∞` (`gammaGlob_lt_iff`).

## A local counterexample in `A^{1,1}(𝔻)`

`cubeCoeff` is the coefficient sequence of `(1 - z) Σ_{m ≥ 1} z^m / m^3`: `c 0 = 0`, `c 1 = 1`,
`c m = 1 / m^3 - 1 / (m - 1)^3` for `m ≥ 2`. `wiener_algebra_local_counterexample` collects:
`Σ (m + 1) |c m| < ∞`, `Σ c m = 0` (so `w(1) = 0`), `|w(1/4)| ≥ 1/6 > 0`, and, for the unbounded
semigroup `S(t) = e^t` on `ℂ`, divergence of `Σ |c m| e^{m t}` and of `Σ c m e^{m t}` for every
`t > 0` (from `|c m| ≥ 1 / m^4`, `m ≥ 2`).

## Global `A^{1,1}` necessity

Let `c : ℕ → ℂ` with `Σ (m + 1) |c m| < ∞`, `w(u) = Σ c m u^m` (`wienerEval`) and
`w'(u) = Σ m c m u^{m-1}` (`wienerDeriv`) on the closed unit disc, and
`w(T)(t) = Σ c m T(m t)` (`wienerOfFamily`, the term `m = 0` read as the identity). Under the
representation hypothesis `hrep` of `TwoPointCauchyNecessity` (for all `m ≥ 1`,
`T(m t) - J = (2πi)⁻¹ ∫_{∂Σ_ψ} (e^{-m t λ} - 1 / (1 + t λ)) R(λ) dλ`):

* `hasSum_wienerOfFamily`, `wienerOfFamily_eq`: the series converges (no boundedness of `T` is
  assumed; it follows from `hrep`) and
  `w(T)(t) = w(0) + (w(1) - w(0)) J + (2πi)⁻¹ ∫_{∂Σ_ψ} H_w(t λ) R(λ) dλ`, with
  `H_w(s) = w(e^{-s}) - w(0) - (w(1) - w(0)) / (1 + s)` (`twoPointRegularizerFun`). The proof
  interchanges the series with the ray integrals (`hasSum_integral_of_summable_integral_norm`),
  using the `L¹` bound `M (m (1 + 1 / cos ψ) + 4)` of the monomial integrands.
* `norm_wienerOfFamily_le`: if `|w| ≤ a` and `|w'| ≤ b` on `K_ψ`, then
  `‖w(T)(t)‖ ≤ (1 + 2 M₀) a + (M / π) (b (1 + 1 / cos ψ) + 4 a)`. The proof applies the
  polynomial estimate `norm_polyOfFamily_le_of_bounds` to the partial sums, with the bounds
  `a + Σ_{m ≥ n} |c m|` and `b + Σ_{m ≥ n} m |c m|`, and passes to the limit.
* Powers: `cauchyPow c N` is the coefficient sequence of `w^N` (iterated Cauchy products);
  it again satisfies `Σ (m + 1) |·| < ∞` (`summable_cauchyPow`), with
  `w_{c^{*N}} = w^N` and `w_{c^{*N}}' = N w^{N-1} w'` on the closed disc.
  `norm_wienerOfFamily_cauchyPow_le`: if `|w| ≤ α`, `|w'| ≤ L` on `K_ψ`, then
  `‖w^N(T)(t)‖ ≤ (1 + 2 M₀) α^N + (M / π) (N L α^{N-1} (1 + 1 / cos ψ) + 4 α^N)`, where
  `w^N(T)(t) = Σ_m (c^{*N})_m T(m t)`.
-/

namespace BeurlingKatoRevisited.FeketeAndWienerAlgebra

noncomputable section

open Filter Topology Set
open scoped ENNReal NNReal

/-! ## Fekete's lemma in `ℝ≥0∞` -/

section Fekete

variable {a : ℕ → ℝ≥0∞}

/-- A submultiplicative sequence satisfies `a (N + 1) ≤ a 1 ^ (N + 1)`. -/
theorem le_pow_one_of_submultiplicative (h : Submultiplicative a) (N : ℕ) :
    a (N + 1) ≤ a 1 ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    calc a (N + 1 + 1) ≤ a (N + 1) * a 1 := h _ _
      _ ≤ a 1 ^ (N + 1) * a 1 := by gcongr
      _ = a 1 ^ (N + 1 + 1) := (pow_succ _ _).symm

/-- If `a 1 < ∞`, then every term `a N`, `N ≥ 1`, of a submultiplicative sequence is finite. -/
theorem ne_top_of_submultiplicative (h : Submultiplicative a) (h1 : a 1 ≠ ∞) {N : ℕ}
    (hN : N ≠ 0) : a N ≠ ∞ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  exact ne_top_of_le_ne_top (ENNReal.pow_ne_top h1) (le_pow_one_of_submultiplicative h k)

/-- **Fekete's lemma in `ℝ≥0∞`.** If `a (N + M) ≤ a N * a M` for all `N, M` and `a 1 < ∞`, then
`a N ^ (1 / N) → inf_{N ≥ 1} a N ^ (1 / N)`. Zero terms are allowed. -/
theorem tendsto_rpow_iInf_of_submultiplicative (h : Submultiplicative a) (h1 : a 1 ≠ ∞) :
    Tendsto (fun N : ℕ => a N ^ (1 / (N : ℝ))) atTop
      (𝓝 (⨅ N : ℕ, ⨅ (_ : 1 ≤ N), a N ^ (1 / (N : ℝ)))) := by
  set u : ℕ → ℝ := fun n => if n = 0 then 1 else (a n).toReal with hu_def
  have hfin : ∀ n, n ≠ 0 → a n ≠ ∞ := fun n hn => ne_top_of_submultiplicative h h1 hn
  have hu0 : ∀ n, 0 ≤ u n := by
    intro n; simp only [hu_def]; split_ifs <;> positivity
  have hu : Submultiplicative u := by
    intro m n
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hu_def]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hu_def]
    simp only [hu_def, hm, hn, Nat.add_eq_zero_iff, and_false, ite_false]
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hfin m hm) (hfin n hn)) (h m n)
  have hrel : ∀ n, n ≠ 0 → a n ^ (1 / (n : ℝ)) = ENNReal.ofReal (u n ^ (n : ℝ)⁻¹) := by
    intro n hn
    have : a n = ENNReal.ofReal (u n) := by
      simp only [hu_def, hn, ite_false]; exact (ENNReal.ofReal_toReal (hfin n hn)).symm
    rw [this, one_div, ENNReal.ofReal_rpow_of_nonneg (hu0 n) (by positivity)]
  refine tendsto_order.2 ⟨fun l hl => ?_, fun c hc => ?_⟩
  · filter_upwards [eventually_ne_atTop 0] with n hn
    exact hl.trans_le (iInf₂_le n (Nat.one_le_iff_ne_zero.mpr hn))
  · rcases eq_or_ne c ∞ with rfl | hctop
    · filter_upwards [eventually_ne_atTop 0] with n hn
      exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hfin n hn))
    obtain ⟨n, hn⟩ := iInf_lt_iff.mp hc
    obtain ⟨hn1, hnc⟩ := iInf_lt_iff.mp hn
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
    rw [hrel n hn0, ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hctop] at hnc
    filter_upwards [hu.eventually_rpow_lt_of_rpow_lt hu0 hn0 hnc, eventually_ne_atTop 0]
      with p hp hp0
    rw [hrel p hp0, ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hctop]
    exact hp

/-- For a submultiplicative sequence with `a 1 < ∞`, the upper exponential rate
`limsup_N a N ^ (1 / N)` equals `inf_{N ≥ 1} a N ^ (1 / N)`. -/
theorem powerLimsup_eq_iInf_of_submultiplicative (h : Submultiplicative a) (h1 : a 1 ≠ ∞) :
    RenormingSharpness.powerLimsup a = ⨅ N : ℕ, ⨅ (_ : 1 ≤ N), a N ^ (1 / (N : ℝ)) :=
  (tendsto_rpow_iInf_of_submultiplicative h h1).limsup_eq

/-- `x ^ (1 / N) < c ↔ x < c ^ N` in `ℝ≥0∞` for `N ≥ 1`. -/
theorem rpow_one_div_lt_iff {x c : ℝ≥0∞} {N : ℕ} (hN : N ≠ 0) :
    x ^ (1 / (N : ℝ)) < c ↔ x < c ^ N := by
  rw [one_div, ENNReal.rpow_inv_lt_iff (by positivity), ENNReal.rpow_natCast]

/-- For a submultiplicative sequence with `a 1 < ∞`:
`limsup_N a N ^ (1 / N) < c ↔ ∃ N ≥ 1, a N < c ^ N`. -/
theorem powerLimsup_lt_iff_of_submultiplicative (h : Submultiplicative a) (h1 : a 1 ≠ ∞)
    (c : ℝ≥0∞) :
    RenormingSharpness.powerLimsup a < c ↔ ∃ N : ℕ, 1 ≤ N ∧ a N < c ^ N := by
  rw [powerLimsup_eq_iInf_of_submultiplicative h h1]
  constructor
  · intro hc
    obtain ⟨n, hn⟩ := iInf_lt_iff.mp hc
    obtain ⟨hn1, hnc⟩ := iInf_lt_iff.mp hn
    exact ⟨n, hn1, (rpow_one_div_lt_iff (Nat.one_le_iff_ne_zero.mp hn1)).mp hnc⟩
  · rintro ⟨n, hn1, hnc⟩
    exact lt_of_le_of_lt (iInf₂_le n hn1)
      ((rpow_one_div_lt_iff (Nat.one_le_iff_ne_zero.mp hn1)).mpr hnc)

/-- The alternating sequence `a(N) = 1` for even `N` and `a(N) = ∞` for odd `N` is
submultiplicative, yet its `N`-th roots do not converge (oscillating between `1` and `∞`),
showing that `a 1 < ∞` cannot be omitted in Fekete's lemma on `ℝ≥0∞`. -/
def alternatingTopSeq (N : ℕ) : ℝ≥0∞ := if Even N then 1 else ∞

theorem submultiplicative_alternatingTopSeq : Submultiplicative alternatingTopSeq := by
  intro m n
  unfold alternatingTopSeq
  by_cases hm : Even m <;> by_cases hn : Even n
  · simp [hm, hn, hm.add hn]
  · have hmn : ¬ Even (m + n) := fun h => hn ((Nat.even_add.mp h).mp hm)
    simp [hm, hn, hmn]
  · have hmn : ¬ Even (m + n) := fun h => hm ((Nat.even_add.mp h).mpr hn)
    simp [hm, hn, hmn]
  · have hmn : Even (m + n) := Nat.even_add.mpr ⟨fun h => False.elim (hm h), fun h => False.elim (hn h)⟩
    simp [hm, hn, hmn]

theorem alternatingTopSeq_two_mul (k : ℕ) :
    alternatingTopSeq (2 * k) ^ (1 / ((2 * k : ℕ) : ℝ)) = 1 := by
  have hev : Even (2 * k) := even_two_mul k
  simp [alternatingTopSeq, hev]

theorem alternatingTopSeq_two_mul_add_one (k : ℕ) :
    alternatingTopSeq (2 * k + 1) ^ (1 / ((2 * k + 1 : ℕ) : ℝ)) = ∞ := by
  have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
  have hpos : (0 : ℝ) < 1 / ((2 * k + 1 : ℕ) : ℝ) := by positivity
  rw [alternatingTopSeq, ite_eq_right_iff.mpr fun h => False.elim (hodd h), ENNReal.top_rpow_of_pos hpos]

end Fekete

/-! ## The global exponential rate of a family of elements of a normed ring -/

section Gamma

variable {𝓐 : Type*} [NormedRing 𝓐] {ι : Type*}

/-- `sup_t ‖B t ^ N‖`, computed in `ℝ≥0∞` (no boundedness assumption). -/
def powerSup (B : ι → 𝓐) (N : ℕ) : ℝ≥0∞ := ⨆ t, ‖B t ^ N‖ₑ

/-- `‖x y‖ₑ ≤ ‖x‖ₑ ‖y‖ₑ` in a normed ring. -/
lemma enorm_mul_le_of_normedRing (x y : 𝓐) : ‖x * y‖ₑ ≤ ‖x‖ₑ * ‖y‖ₑ := by
  simp only [eNorm_eq_nnNorm]
  exact_mod_cast nnNorm_mul_le x y

/-- `N ↦ sup_t ‖B t ^ N‖` is submultiplicative. -/
theorem submultiplicative_powerSup (B : ι → 𝓐) : Submultiplicative (powerSup B) := by
  intro m n
  refine iSup_le fun t => ?_
  rw [pow_add]
  exact (enorm_mul_le_of_normedRing _ _).trans
    (mul_le_mul' (le_iSup (fun t => ‖B t ^ m‖ₑ) t) (le_iSup (fun t => ‖B t ^ n‖ₑ) t))

/-- The global exponential rate `γ_glob(B) = limsup_N (sup_t ‖B t ^ N‖) ^ (1 / N)`; by
`tendsto_gammaGlob` this `limsup` is a limit when the family is bounded. -/
def gammaGlob (B : ι → 𝓐) : ℝ≥0∞ := RenormingSharpness.powerLimsup (powerSup B)

/-- **Fekete for power suprema.** For a bounded family, `(sup_t ‖B t ^ N‖) ^ (1 / N)` converges
to `γ_glob(B)`. -/
theorem tendsto_gammaGlob {B : ι → 𝓐} (hB : powerSup B 1 ≠ ∞) :
    Tendsto (fun N : ℕ => powerSup B N ^ (1 / (N : ℝ))) atTop (𝓝 (gammaGlob B)) := by
  have := tendsto_rpow_iInf_of_submultiplicative (submultiplicative_powerSup B) hB
  rwa [gammaGlob, powerLimsup_eq_iInf_of_submultiplicative (submultiplicative_powerSup B) hB]

/-- For a bounded family, `γ_glob(B) = inf_{N ≥ 1} (sup_t ‖B t ^ N‖) ^ (1 / N)`. -/
theorem gammaGlob_eq_iInf {B : ι → 𝓐} (hB : powerSup B 1 ≠ ∞) :
    gammaGlob B = ⨅ N : ℕ, ⨅ (_ : 1 ≤ N), powerSup B N ^ (1 / (N : ℝ)) :=
  powerLimsup_eq_iInf_of_submultiplicative (submultiplicative_powerSup B) hB

/-- For a bounded family, `γ_glob(B) < c ↔ ∃ N ≥ 1, sup_t ‖B t ^ N‖ < c ^ N`. -/
theorem gammaGlob_lt_iff {B : ι → 𝓐} (hB : powerSup B 1 ≠ ∞) (c : ℝ≥0∞) :
    gammaGlob B < c ↔ ∃ N : ℕ, 1 ≤ N ∧ powerSup B N < c ^ N :=
  powerLimsup_lt_iff_of_submultiplicative (submultiplicative_powerSup B) hB c

end Gamma

/-! ## The Wiener algebra `A^{1,1}(𝔻)`: scalar part -/

section WienerScalar

/-- The function `w(u) = Σ_m c_m u^m` attached to a coefficient sequence. -/
def wienerEval (c : ℕ → ℂ) (u : ℂ) : ℂ := ∑' m, c m * u ^ m

/-- The termwise derivative `w'(u) = Σ_m m c_m u^{m-1}`. -/
def wienerDeriv (c : ℕ → ℂ) (u : ℂ) : ℂ := ∑' m, c m * (m : ℂ) * u ^ (m - 1)

end WienerScalar

/-! ## A sharp local counterexample in `A^{1,1}(𝔻)` -/

section Counterexample

/-- The coefficients of `(1 - z) Σ_{m ≥ 1} z^m / m^3`:
`c 0 = 0`, `c 1 = 1`, `c m = 1 / m^3 - 1 / (m - 1)^3` for `m ≥ 2`. -/
def cubeCoeff (m : ℕ) : ℝ := 1 / (m : ℝ) ^ 3 - 1 / ((m - 1 : ℕ) : ℝ) ^ 3

/-- `c 0 = 0`. -/
@[simp] lemma cubeCoeff_zero : cubeCoeff 0 = 0 := by simp [cubeCoeff]

/-- `c 1 = 1`. -/
@[simp] lemma cubeCoeff_one : cubeCoeff 1 = 1 := by simp [cubeCoeff]

/-- `c m = 1 / m^3 - 1 / (m - 1)^3` for `m ≥ 2`. -/
lemma cubeCoeff_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    cubeCoeff m = 1 / (m : ℝ) ^ 3 - 1 / ((m : ℝ) - 1) ^ 3 := by
  rw [cubeCoeff, Nat.cast_sub (by omega), Nat.cast_one]

/-- `c (n + 1) = 1 / (n + 1)^3 - 1 / n^3` (with `1 / 0 = 0`). -/
lemma cubeCoeff_succ (n : ℕ) :
    cubeCoeff (n + 1) = 1 / ((n + 1 : ℕ) : ℝ) ^ 3 - 1 / (n : ℝ) ^ 3 := by
  simp [cubeCoeff]

/-- For `m ≥ 2`, `|c m| = 1 / (m - 1)^3 - 1 / m^3`. -/
lemma abs_cubeCoeff_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    |cubeCoeff m| = 1 / ((m : ℝ) - 1) ^ 3 - 1 / (m : ℝ) ^ 3 := by
  have hx : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [cubeCoeff_of_two_le hm, abs_of_nonpos, neg_sub]
  have hy : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have : 1 / (m : ℝ) ^ 3 ≤ 1 / ((m : ℝ) - 1) ^ 3 :=
    one_div_le_one_div_of_le (pow_pos hy 3) (pow_le_pow_left₀ hy.le (by linarith) 3)
  linarith

/-- Lower bound `|c m| ≥ 1 / m^4` for `m ≥ 2`. -/
lemma one_div_pow_four_le_abs_cubeCoeff {m : ℕ} (hm : 2 ≤ m) :
    1 / (m : ℝ) ^ 4 ≤ |cubeCoeff m| := by
  have hx : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [abs_cubeCoeff_of_two_le hm]
  set x : ℝ := (m : ℝ) with hxdef
  have hy : 0 < x - 1 := by linarith
  have key : (1 + x) * (x - 1) ^ 3 ≤ x ^ 4 := by nlinarith [sq_nonneg (x - 1), sq_nonneg x]
  rw [le_sub_iff_add_le, div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hy 3, pow_pos (show (0 : ℝ) < x by linarith) 3]

/-- Upper bound `|c m| ≤ 1` for all `m`. -/
lemma abs_cubeCoeff_le_one (m : ℕ) : |cubeCoeff m| ≤ 1 := by
  rcases lt_or_ge m 2 with hm | hm
  · interval_cases m <;> simp
  · have hx : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_cubeCoeff_of_two_le hm]
    have hy : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have h1 : 1 / ((m : ℝ) - 1) ^ 3 ≤ 1 := by
      rw [div_le_one (pow_pos hy 3)]
      exact one_le_pow₀ (by linarith)
    have h2 : 0 ≤ 1 / (m : ℝ) ^ 3 := by positivity
    linarith

/-- Weighted bound `(m + 1) |c m| ≤ 12 / m^2` for all `m` (with `12 / 0 = 0`). -/
lemma succ_mul_abs_cubeCoeff_le (m : ℕ) : ((m : ℝ) + 1) * |cubeCoeff m| ≤ 12 / (m : ℝ) ^ 2 := by
  rcases lt_or_ge m 2 with hm | hm
  · interval_cases m <;> norm_num
  · have hx : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_cubeCoeff_of_two_le hm]
    set x : ℝ := (m : ℝ) with hxdef
    have hy : 0 < x - 1 := by linarith
    have h1 : (x + 1) * (1 / (x - 1) ^ 3 - 1 / x ^ 3) ≤ (x + 1) / (x - 1) ^ 3 := by
      rw [mul_sub, mul_one_div]
      have : 0 ≤ (x + 1) * (1 / x ^ 3) := by positivity
      linarith
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg x), mul_nonneg (sub_nonneg.mpr hx)
      (sq_nonneg (x - 2)), mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx)]

/-- `Σ_m (m + 1) |c m| < ∞`: the coefficients define an element of `A^{1,1}(𝔻)`. -/
theorem summable_succ_mul_abs_cubeCoeff :
    Summable fun m : ℕ => ((m : ℝ) + 1) * |cubeCoeff m| := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) succ_mul_abs_cubeCoeff_le ?_
  have := (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two
  simpa [div_eq_mul_inv] using this.mul_left 12

/-- `Σ |c m| < ∞`. -/
theorem summable_abs_cubeCoeff : Summable fun m : ℕ => |cubeCoeff m| :=
  Summable.of_nonneg_of_le (fun m => abs_nonneg _)
    (fun m => le_mul_of_one_le_left (abs_nonneg _) (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)) summable_succ_mul_abs_cubeCoeff

/-- `Σ c m` converges. -/
theorem summable_cubeCoeff : Summable cubeCoeff :=
  summable_abs_cubeCoeff.of_abs

/-- Telescoping: `Σ_{m ≤ n} c m = 1 / n^3`. -/
lemma sum_range_succ_cubeCoeff (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), cubeCoeff m = 1 / (n : ℝ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, cubeCoeff_succ]; ring

/-- `Σ_m c m = 0`, i.e. `w(1) = 0`. -/
theorem hasSum_cubeCoeff : HasSum cubeCoeff 0 := by
  rw [summable_cubeCoeff.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
  simp_rw [sum_range_succ_cubeCoeff, one_div]
  exact (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop |>.inv_tendsto_atTop

/-- The value `w(1/4) = Σ_m c m 4^{-m} ≥ 1/6`. -/
theorem one_sixth_le_tsum_cubeCoeff_mul :
    1 / 6 ≤ ∑' m, cubeCoeff m * (1 / 4 : ℝ) ^ m := by
  set g : ℕ → ℝ := fun m => ((if m = 0 then (1 : ℝ) else 0) + (if m = 1 then 1 / 2 else 0)) -
    (1 / 4 : ℝ) ^ m with hg
  have hgeo : Summable fun m : ℕ => (1 / 4 : ℝ) ^ m :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs0 : Summable fun m : ℕ => if m = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) (by intro m hm; simp at hm; simp [hm])
  have hs1 : Summable fun m : ℕ => if m = 1 then (1 / 2 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {1}) (by intro m hm; simp at hm; simp [hm])
  have hgs : Summable g := (hs0.add hs1).sub hgeo
  have hgsum : ∑' m, g m = 1 / 6 := by
    rw [hg, Summable.tsum_sub (hs0.add hs1) hgeo, Summable.tsum_add hs0 hs1, tsum_ite_eq,
      tsum_ite_eq, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hfs : Summable fun m => cubeCoeff m * (1 / 4 : ℝ) ^ m := by
    refine Summable.of_norm_bounded summable_abs_cubeCoeff fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4) ^ m)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (n := m) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
  rw [← hgsum]
  refine Summable.tsum_le_tsum (fun m => ?_) hgs hfs
  simp only [hg]
  rcases lt_or_ge m 2 with hm | hm
  · interval_cases m <;> norm_num
  · have h1 : m ≠ 0 := by omega
    have h2 : m ≠ 1 := by omega
    simp only [h1, h2, ite_false, add_zero, zero_sub]
    have := neg_abs_le (cubeCoeff m)
    have h3 := abs_cubeCoeff_le_one m
    have hp : (0 : ℝ) < (1 / 4) ^ m := by positivity
    nlinarith

/-- `|w(1/4)| > 0`, where `w(u) = Σ_m c m u^m` and `1/4` lies in the closed unit disc. -/
theorem norm_wienerEval_cubeCoeff_pos :
    0 < ‖wienerEval (fun m => (cubeCoeff m : ℂ)) (1 / 4)‖ := by
  have : wienerEval (fun m => (cubeCoeff m : ℂ)) (1 / 4) =
      ((∑' m, cubeCoeff m * (1 / 4 : ℝ) ^ m : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, wienerEval]
    congr 1; funext m; push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs]
  have := one_sixth_le_tsum_cubeCoeff_mul
  positivity

/-- `w(1) = 0`. -/
theorem wienerEval_cubeCoeff_one : wienerEval (fun m => (cubeCoeff m : ℂ)) 1 = 0 := by
  simp only [wienerEval, one_pow, mul_one]
  rw [← Complex.ofReal_tsum, hasSum_cubeCoeff.tsum_eq, Complex.ofReal_zero]

/-- For the unbounded scalar semigroup `S(t) = e^t` on `X = ℂ`, the series
`Σ_m |c m| e^{m t}` diverges for every `t > 0`. -/
theorem not_summable_abs_cubeCoeff_mul_exp {t : ℝ} (ht : 0 < t) :
    ¬ Summable fun m : ℕ => |cubeCoeff m| * Real.exp (m * t) := by
  intro hs
  have hlim := hs.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
  obtain ⟨m, hm⟩ := exists_nat_gt (max (N : ℝ) (max 2 (120 / t ^ 5)))
  have hmN : N ≤ m := by
    have : (N : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
    exact_mod_cast this.le
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) < m := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    exact_mod_cast this.le
  have hmt : 120 / t ^ 5 < m := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have h1 := hN m hmN
  have hx : (0 : ℝ) < m := by positivity
  have hc := one_div_pow_four_le_abs_cubeCoeff hm2
  have he : (m * t) ^ 5 / 120 ≤ Real.exp (m * t) := by
    have := Real.pow_div_factorial_le_exp (x := (m : ℝ) * t) (by positivity) 5
    simpa [Nat.factorial] using this
  have key : (m : ℝ) * t ^ 5 / 120 ≤ |cubeCoeff m| * Real.exp (m * t) := by
    calc (m : ℝ) * t ^ 5 / 120 = 1 / (m : ℝ) ^ 4 * ((m * t) ^ 5 / 120) := by
          field_simp
      _ ≤ _ := mul_le_mul hc he (by positivity) (abs_nonneg _)
  have h2 : 1 < (m : ℝ) * t ^ 5 / 120 := by
    rw [div_lt_iff₀ (by positivity)] at hmt
    rw [lt_div_iff₀ (by norm_num)]; linarith
  linarith

/-- The same divergence for the signed series `Σ_m c m e^{m t}`. -/
theorem not_summable_cubeCoeff_mul_exp {t : ℝ} (ht : 0 < t) :
    ¬ Summable fun m : ℕ => cubeCoeff m * Real.exp (m * t) := by
  intro hs
  refine not_summable_abs_cubeCoeff_mul_exp ht ?_
  have := hs.abs
  simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using this

/-- **Local counterexample in `A^{1,1}(𝔻)`.** The coefficients `c` of
`(1 - z) Σ_{m ≥ 1} z^m / m^3` satisfy `Σ (m + 1) |c m| < ∞`, `w(1) = Σ c m = 0`,
`|w(1/4)| > 0`, while for the unbounded semigroup `S(t) = e^t` on `ℂ` the series
`Σ_m c m S(m t)` diverges absolutely (and even as a signed series) for every `t > 0`. -/
theorem wiener_algebra_local_counterexample :
    Summable (fun m : ℕ => ((m : ℝ) + 1) * |cubeCoeff m|) ∧ HasSum cubeCoeff 0 ∧
      wienerEval (fun m => (cubeCoeff m : ℂ)) 1 = 0 ∧
      0 < ‖wienerEval (fun m => (cubeCoeff m : ℂ)) (1 / 4)‖ ∧ ‖(1 / 4 : ℂ)‖ ≤ 1 ∧
      ∀ t : ℝ, 0 < t → ¬ Summable (fun m : ℕ => |cubeCoeff m| * Real.exp (m * t)) ∧
        ¬ Summable (fun m : ℕ => cubeCoeff m * Real.exp (m * t)) :=
  ⟨summable_succ_mul_abs_cubeCoeff, hasSum_cubeCoeff, wienerEval_cubeCoeff_one,
    norm_wienerEval_cubeCoeff_pos, by norm_num,
    fun _ ht => ⟨not_summable_abs_cubeCoeff_mul_exp ht, not_summable_cubeCoeff_mul_exp ht⟩⟩

/-- **`A^{1,1}` local counterexample packaged as an explicit `C₀`-semigroup on `ℂ`.** -/
def expSemigroup : ComplexC0Semigroup.C0Semigroup ℂ where
  operator t := ((Real.exp (t : ℝ) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  operator_zero := by ext; simp
  operator_add s t := by
    ext
    simp [Real.exp_add, mul_comm]
  continuous_orbit z := by
    have hc : Continuous (fun t : ℝ≥0 => ((Real.exp (t : ℝ) : ℝ) : ℂ) * z) := by fun_prop
    simpa using hc

theorem expSemigroup_apply (t : ℝ≥0) :
    expSemigroup t = ((Real.exp (t : ℝ) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) := rfl

end Counterexample

/-! ## Global `A^{1,1}` necessity for operator families -/

section WienerOperator

open Complex Polynomial MeasureTheory TwoPointCauchyNecessity

/-- The two-point regularizer `H_f(s) = f(e^{-s}) - f(0) - (f(1) - f(0)) / (1 + s)` of a function
`f : ℂ → ℂ`. -/
def twoPointRegularizerFun (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  f (exp (-s)) - f 0 - (f 1 - f 0) / (1 + s)

/-- The partial sum `Σ_{m < n} c_m z^m` as a polynomial. -/
def partialPoly (c : ℕ → ℂ) (n : ℕ) : ℂ[X] := ∑ m ∈ Finset.range n, C (c m) * X ^ m

/-! ### Scalar facts -/

section Scalar

variable {c : ℕ → ℂ}

/-- `Σ (m + 1) |c m| < ∞` implies `Σ |c m| < ∞`. -/
lemma summable_norm_of_summable_succ_mul (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖) :
    Summable fun m => ‖c m‖ :=
  Summable.of_nonneg_of_le (fun m => norm_nonneg _)
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)) hc

/-- `Σ (m + 1) |c m| < ∞` implies `Σ m |c m| < ∞`. -/
lemma summable_nat_mul_norm_of_summable_succ_mul
    (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖) :
    Summable fun m : ℕ => (m : ℝ) * ‖c m‖ :=
  Summable.of_nonneg_of_le (fun m => by positivity)
    (fun m => mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) hc

/-- `|u^m| ≤ 1` on the closed unit disc. -/
lemma norm_pow_le_one {u : ℂ} (hu : ‖u‖ ≤ 1) (m : ℕ) : ‖u ^ m‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu

/-- The series of `w(u)` converges absolutely on the closed unit disc. -/
lemma hasSum_wienerEval (hc : Summable fun m => ‖c m‖) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    HasSum (fun m => c m * u ^ m) (wienerEval c u) := by
  refine (Summable.of_norm_bounded hc fun m => ?_).hasSum
  rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le_one hu m)

/-- The series of `w'(u)` converges absolutely on the closed unit disc. -/
lemma hasSum_wienerDeriv (hc : Summable fun m : ℕ => (m : ℝ) * ‖c m‖) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    HasSum (fun m => c m * (m : ℂ) * u ^ (m - 1)) (wienerDeriv c u) := by
  refine (Summable.of_norm_bounded hc fun m => ?_).hasSum
  rw [norm_mul, norm_mul, Complex.norm_natCast, mul_comm (m : ℝ)]
  exact mul_le_of_le_one_right (by positivity) (norm_pow_le_one hu _)

/-- `w(0) = c 0`. -/
lemma wienerEval_zero (c : ℕ → ℂ) : wienerEval c 0 = c 0 := by
  rw [wienerEval, tsum_eq_single 0 (fun m hm => by simp [zero_pow hm])]
  simp

/-- Evaluation of the partial-sum polynomial. -/
lemma eval_partialPoly (n : ℕ) (u : ℂ) :
    (partialPoly c n).eval u = ∑ m ∈ Finset.range n, c m * u ^ m := by
  simp [partialPoly, eval_finsetSum]

/-- Evaluation of the derivative of the partial-sum polynomial. -/
lemma eval_derivative_partialPoly (n : ℕ) (u : ℂ) :
    (partialPoly c n).derivative.eval u = ∑ m ∈ Finset.range n, c m * (m : ℂ) * u ^ (m - 1) := by
  simp [partialPoly, eval_finsetSum, derivative_X_pow, mul_assoc]

/-- Coefficients of the partial-sum polynomial. -/
lemma coeff_partialPoly (n k : ℕ) : (partialPoly c n).coeff k = if k < n then c k else 0 := by
  simp [partialPoly]

/-- Tail estimate `|P_n(u)| ≤ |w(u)| + Σ_{m ≥ n} |c_m|` on the closed unit disc. -/
lemma norm_eval_partialPoly_le (hc : Summable fun m => ‖c m‖) (n : ℕ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖(partialPoly c n).eval u‖ ≤ ‖wienerEval c u‖ + ∑' k, ‖c (k + n)‖ := by
  have hs := hasSum_wienerEval hc hu
  have hsplit := hs.summable.sum_add_tsum_nat_add n
  rw [hs.tsum_eq] at hsplit
  have hnorm : Summable fun k => ‖c (k + n) * u ^ (k + n)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le_one hu _))
      ((summable_nat_add_iff n).mpr hc)
  rw [eval_partialPoly, eq_sub_of_add_eq hsplit]
  calc _ ≤ ‖wienerEval c u‖ + ‖∑' k, c (k + n) * u ^ (k + n)‖ := norm_sub_le _ _
    _ ≤ ‖wienerEval c u‖ + ∑' k, ‖c (k + n)‖ := by
        gcongr
        refine (norm_tsum_le_tsum_norm hnorm).trans
          (Summable.tsum_le_tsum (fun k => ?_) hnorm ((summable_nat_add_iff n).mpr hc))
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le_one hu _)

/-- Tail estimate `|P_n'(u)| ≤ |w'(u)| + Σ_{m ≥ n} m |c_m|` on the closed unit disc. -/
lemma norm_eval_derivative_partialPoly_le (hc : Summable fun m : ℕ => (m : ℝ) * ‖c m‖) (n : ℕ)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖(partialPoly c n).derivative.eval u‖ ≤
      ‖wienerDeriv c u‖ + ∑' k, ((k + n : ℕ) : ℝ) * ‖c (k + n)‖ := by
  have hs := hasSum_wienerDeriv hc hu
  have hsplit := hs.summable.sum_add_tsum_nat_add n
  rw [hs.tsum_eq] at hsplit
  have hle : ∀ k, ‖c (k + n) * ((k + n : ℕ) : ℂ) * u ^ (k + n - 1)‖ ≤
      ((k + n : ℕ) : ℝ) * ‖c (k + n)‖ := by
    intro k
    rw [norm_mul, norm_mul, Complex.norm_natCast, mul_comm ‖c (k + n)‖]
    exact mul_le_of_le_one_right (by positivity) (norm_pow_le_one hu _)
  have hg : Summable fun k => ((k + n : ℕ) : ℝ) * ‖c (k + n)‖ :=
    (summable_nat_add_iff n).mpr hc
  have hnorm : Summable fun k => ‖c (k + n) * ((k + n : ℕ) : ℂ) * u ^ (k + n - 1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg
  rw [eval_derivative_partialPoly, eq_sub_of_add_eq hsplit]
  calc _ ≤ ‖wienerDeriv c u‖ + ‖∑' k, c (k + n) * ((k + n : ℕ) : ℂ) * u ^ (k + n - 1)‖ :=
        norm_sub_le _ _
    _ ≤ _ := by
        gcongr
        exact (norm_tsum_le_tsum_norm hnorm).trans (Summable.tsum_le_tsum hle hnorm hg)

/-- Termwise expansion of the two-point regularizer of `w`:
`H_w(s) = Σ_{m ≥ 1} c_m (e^{-m s} - 1 / (1 + s))` for `Re s ≥ 0`. -/
lemma hasSum_twoPointRegularizerFun (hc : Summable fun m => ‖c m‖) {s : ℂ} (hs : 0 ≤ s.re) :
    HasSum (fun m : ℕ => c (m + 1) * (exp (-(((m + 1 : ℕ) : ℂ) * s)) - 1 / (1 + s)))
      (twoPointRegularizerFun (wienerEval c) s) := by
  have hu : ‖exp (-s)‖ ≤ 1 := by
    rw [norm_exp, neg_re, Real.exp_le_one_iff]; linarith
  have h1 := (hasSum_nat_add_iff' 1).mpr (hasSum_wienerEval hc hu)
  have h2 := (hasSum_nat_add_iff' 1).mpr (hasSum_wienerEval hc (u := 1) (by simp))
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, one_pow] at h1 h2
  have := h1.sub (h2.mul_right (1 / (1 + s)))
  convert this using 1
  · funext m
    rw [mul_sub, ← exp_nat_mul, ← mul_neg]
  · rw [twoPointRegularizerFun, wienerEval_zero]; ring


/-! ### Products in `A^{1,1}(𝔻)` -/

/-- The Cauchy product `(c * d)_m = Σ_{i + j = m} c_i d_j` of coefficient sequences. -/
def cauchyMul (c d : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, c p.1 * d p.2

/-- The coefficient sequence of `w^N`, defined by iterated Cauchy products. -/
def cauchyPow (c : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => fun m => if m = 0 then 1 else 0
  | N + 1 => cauchyMul (cauchyPow c N) c

/-- `A^{1,1}(𝔻)` is closed under Cauchy products. -/
theorem summable_cauchyMul {c d : ℕ → ℂ} (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖)
    (hd : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖d m‖) :
    Summable fun m : ℕ => ((m : ℝ) + 1) * ‖cauchyMul c d m‖ := by
  set C : ℕ → ℝ := fun m => ((m : ℝ) + 1) * ‖c m‖
  set D : ℕ → ℝ := fun m => ((m : ℝ) + 1) * ‖d m‖
  have hC : Summable fun m => ‖C m‖ :=
    hc.congr fun m => (Real.norm_of_nonneg (by positivity)).symm
  have hD : Summable fun m => ‖D m‖ :=
    hd.congr fun m => (Real.norm_of_nonneg (by positivity)).symm
  have key := summable_norm_sum_mul_antidiagonal_of_summable_norm hC hD
  refine key.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  have hnn : 0 ≤ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, C kl.1 * D kl.2 :=
    Finset.sum_nonneg fun kl _ => by positivity
  rw [Real.norm_of_nonneg hnn, cauchyMul]
  calc ((m : ℝ) + 1) * ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, c p.1 * d p.2‖
      ≤ ((m : ℝ) + 1) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ‖c p.1‖ * ‖d p.2‖ := by
        gcongr
        refine (norm_sum_le _ _).trans_eq ?_
        simp only [norm_mul]
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ((m : ℝ) + 1) * (‖c p.1‖ * ‖d p.2‖) :=
          Finset.mul_sum _ _ _
    _ ≤ _ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hm : ((p.1 : ℝ) + p.2) = m := by
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; exact_mod_cast hp
        simp only [C, D]
        have h1 : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
        have h3 : 0 ≤ ‖c p.1‖ * ‖d p.2‖ := by positivity
        have : ((m : ℝ) + 1) ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) := by nlinarith
        calc ((m : ℝ) + 1) * (‖c p.1‖ * ‖d p.2‖)
            ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * (‖c p.1‖ * ‖d p.2‖) :=
              mul_le_mul_of_nonneg_right this h3
          _ = _ := by ring

/-- Absolute convergence of `Σ c_m u^m` for `|u| ≤ 1`. -/
lemma summable_norm_mul_pow {c : ℕ → ℂ} (hc : Summable fun m => ‖c m‖) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    Summable fun m => ‖c m * u ^ m‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le_one hu m))
    hc

/-- Absolute convergence of `Σ m c_m u^{m-1}` for `|u| ≤ 1`. -/
lemma summable_norm_deriv_term {c : ℕ → ℂ} (hc : Summable fun m : ℕ => (m : ℝ) * ‖c m‖) {u : ℂ}
    (hu : ‖u‖ ≤ 1) : Summable fun m => ‖c m * (m : ℂ) * u ^ (m - 1)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => by
      rw [norm_mul, norm_mul, Complex.norm_natCast, mul_comm ‖c m‖]
      exact mul_le_of_le_one_right (by positivity) (norm_pow_le_one hu _)) hc

/-- `w_{c * d} = w_c · w_d` on the closed unit disc. -/
theorem wienerEval_cauchyMul {c d : ℕ → ℂ} (hc : Summable fun m => ‖c m‖)
    (hd : Summable fun m => ‖d m‖) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    wienerEval (cauchyMul c d) u = wienerEval c u * wienerEval d u := by
  rw [wienerEval, wienerEval, wienerEval, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_mul_pow hc hu) (summable_norm_mul_pow hd hu)]
  refine tsum_congr fun m => ?_
  rw [cauchyMul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

/-- `k u^{k-1} u^l = k u^{k+l-1}` (both sides vanish for `k = 0`). -/
lemma nat_mul_pow_pred_mul_pow (u : ℂ) (k l : ℕ) :
    (k : ℂ) * u ^ (k - 1) * u ^ l = (k : ℂ) * u ^ (k + l - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [mul_assoc, ← pow_add, show k - 1 + l = k + l - 1 by omega]

/-- Leibniz rule `(w_c w_d)' = w_c' w_d + w_c w_d'` for the termwise derivative. -/
theorem wienerDeriv_cauchyMul {c d : ℕ → ℂ} (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖)
    (hd : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖d m‖) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    wienerDeriv (cauchyMul c d) u =
      wienerDeriv c u * wienerEval d u + wienerEval c u * wienerDeriv d u := by
  have hc1 := summable_norm_of_summable_succ_mul hc
  have hd1 := summable_norm_of_summable_succ_mul hd
  have hc2 := summable_norm_deriv_term (summable_nat_mul_norm_of_summable_succ_mul hc) hu
  have hd2 := summable_norm_deriv_term (summable_nat_mul_norm_of_summable_succ_mul hd) hu
  have hc0 := summable_norm_mul_pow hc1 hu
  have hd0 := summable_norm_mul_pow hd1 hu
  simp only [wienerDeriv, wienerEval]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hc2 hd0,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hc0 hd2,
    ← Summable.tsum_add (summable_norm_sum_mul_antidiagonal_of_summable_norm hc2 hd0).of_norm
      (summable_norm_sum_mul_antidiagonal_of_summable_norm hc0 hd2).of_norm]
  refine tsum_congr fun m => ?_
  rw [← Finset.sum_add_distrib, cauchyMul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 := nat_mul_pow_pred_mul_pow u p.1 p.2
  have h2 := nat_mul_pow_pred_mul_pow u p.2 p.1
  rw [add_comm p.2 p.1] at h2
  rw [hp] at h1 h2
  have hcast : (m : ℂ) = (p.1 : ℂ) + p.2 := by rw [← hp]; push_cast; ring
  rw [hcast]
  linear_combination (-(c p.1 * d p.2)) * h1 - c p.1 * d p.2 * h2

/-- The coefficients of `w^0 = 1` lie in `A^{1,1}(𝔻)`. -/
lemma summable_cauchyPow_zero : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖cauchyPow c 0 m‖ :=
  summable_of_ne_finset_zero (s := {0}) fun m hm => by
    simp only [Finset.mem_singleton] at hm
    simp [cauchyPow, hm]

/-- The coefficients of `w^N` again satisfy `Σ (m + 1) |·| < ∞`. -/
theorem summable_cauchyPow (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖) (N : ℕ) :
    Summable fun m : ℕ => ((m : ℝ) + 1) * ‖cauchyPow c N m‖ := by
  induction N with
  | zero => exact summable_cauchyPow_zero
  | succ N ih => exact summable_cauchyMul ih hc

/-- `w_{c^{*N}} = w_c ^ N` on the closed unit disc. -/
theorem wienerEval_cauchyPow (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖) (N : ℕ) {u : ℂ}
    (hu : ‖u‖ ≤ 1) : wienerEval (cauchyPow c N) u = wienerEval c u ^ N := by
  induction N with
  | zero =>
    rw [wienerEval, tsum_eq_single 0 (fun m hm => by simp [cauchyPow, hm])]
    simp [cauchyPow]
  | succ N ih =>
    rw [cauchyPow, wienerEval_cauchyMul
      (summable_norm_of_summable_succ_mul (summable_cauchyPow hc N))
      (summable_norm_of_summable_succ_mul hc) hu, ih, pow_succ]

/-- `(w^N)' = N w^{N-1} w'` for the termwise derivative on the closed unit disc. -/
theorem wienerDeriv_cauchyPow (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖) (N : ℕ)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    wienerDeriv (cauchyPow c N) u = N * wienerEval c u ^ (N - 1) * wienerDeriv c u := by
  induction N with
  | zero =>
    rw [wienerDeriv, tsum_eq_single 0 (fun m hm => by simp [cauchyPow, hm])]
    simp [cauchyPow]
  | succ N ih =>
    rw [cauchyPow, wienerDeriv_cauchyMul (summable_cauchyPow hc N) hc hu, ih,
      wienerEval_cauchyPow hc N hu]
    rcases N with _ | N
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring

end Scalar

/-! ### Operator estimates -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ψ : ℝ} {R : ℂ → E →L[ℂ] E} {M M₀ : ℝ} {T : ℝ → E →L[ℂ] E} {J : E →L[ℂ] E} {t : ℝ}

/-- `w(T)(t) = Σ_m c_m T(m t)`, where the term `m = 0` uses the identity in place of `T(0)`. -/
def wienerOfFamily (c : ℕ → ℂ) (T : ℝ → E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  ∑' m, c m • (if m = 0 then (1 : E →L[ℂ] E) else T (m * t))

/-- Bound on the contour term for a polynomial with `|Q| ≤ a`, `|Q'| ≤ b` on `K_ψ`. -/
theorem norm_sectorBoundaryIntegral_le (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (hRp : RayResolventBound ψ M R) (hRm : RayResolventBound (-ψ) M R) {Q : ℂ[X]} {a b : ℝ}
    (ha : ∀ u ∈ sectorExpImage ψ, ‖Q.eval u‖ ≤ a)
    (hb : ∀ u ∈ sectorExpImage ψ, ‖Q.derivative.eval u‖ ≤ b) (ht : 0 < t) :
    ‖sectorBoundaryIntegral ψ (fun l => twoPointRegularizer Q (t * l)) R‖ ≤
      M / Real.pi * (b * (1 + 1 / Real.cos ψ) + 4 * a) := by
  have hM := hRp.nonneg
  have hpi := Real.pi_pos
  have hrayp := (integrableOn_rayIntegrand hψ0 hψ (by rw [abs_of_pos hψ0]) hRp ha hb ht).2
  have haym := (integrableOn_rayIntegrand hψ0 hψ (by rw [abs_neg, abs_of_pos hψ0]) hRm
    ha hb ht).2
  rw [sectorBoundaryIntegral, norm_smul]
  have hn : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat, norm_real,
      Real.norm_of_nonneg hpi.le]
  rw [hn]
  calc _ ≤ (2 * Real.pi)⁻¹ * (M * (b * (1 + 1 / Real.cos ψ) + 4 * a) +
        M * (b * (1 + 1 / Real.cos ψ) + 4 * a)) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add haym hrayp))
          (by positivity)
    _ = _ := by field_simp; ring

/-- **Operator estimate with prescribed scalar bounds.** Under the representation hypothesis,
for every polynomial `Q` with `|Q| ≤ a` and `|Q'| ≤ b` on `K_ψ`,
`‖Q(T)(t)‖ ≤ (1 + 2 M₀) a + (M / π) (b (1 + 1 / cos ψ) + 4 a)`. -/
theorem norm_polyOfFamily_le_of_bounds (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (hRp : RayResolventBound ψ M R) (hRm : RayResolventBound (-ψ) M R) (hJ : ‖J‖ ≤ M₀)
    (ht : 0 < t)
    (hrep : ∀ m : ℕ, 1 ≤ m → T (m * t) - J =
      sectorBoundaryIntegral ψ (fun l => exp (-((m : ℂ) * t * l)) - 1 / (1 + t * l)) R)
    {Q : ℂ[X]} {a b : ℝ} (ha : ∀ u ∈ sectorExpImage ψ, ‖Q.eval u‖ ≤ a)
    (hb : ∀ u ∈ sectorExpImage ψ, ‖Q.derivative.eval u‖ ≤ b) :
    ‖polyOfFamily Q T t‖ ≤ (1 + 2 * M₀) * a + M / Real.pi * (b * (1 + 1 / Real.cos ψ) + 4 * a) := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 zero_mem_sectorExpImage)
  have hA : ‖Q.eval 0 • (1 : E →L[ℂ] E)‖ ≤ a := by
    rw [norm_smul]
    calc _ ≤ a * 1 := mul_le_mul (ha 0 zero_mem_sectorExpImage)
          ContinuousLinearMap.norm_id_le (norm_nonneg _) ha0
      _ = a := mul_one _
  have hB : ‖(Q.eval 1 - Q.eval 0) • J‖ ≤ 2 * a * M₀ := by
    rw [norm_smul]
    exact mul_le_mul (norm_eval_one_sub_eval_zero_le ha) hJ (norm_nonneg _) (by linarith)
  have hC := norm_sectorBoundaryIntegral_le hψ0 hψ hRp hRm ha hb ht
  rw [polyOfFamily_eq hψ0 hψ hRp hRm ht hrep]
  calc _ ≤ ‖Q.eval 0 • (1 : E →L[ℂ] E)‖ + ‖(Q.eval 1 - Q.eval 0) • J‖ +
        ‖sectorBoundaryIntegral ψ (fun l => twoPointRegularizer Q (t * l)) R‖ := norm_add₃_le
    _ ≤ a + 2 * a * M₀ + M / Real.pi * (b * (1 + 1 / Real.cos ψ) + 4 * a) := by gcongr
    _ = _ := by ring

/-- Integrability and `L¹` bound of the monomial integrand `(e^{-k t λ} - 1 / (1 + t λ)) R(λ)`
along a ray: `∫ ‖·‖ ≤ M (k (1 + 1 / cos ψ) + 4)`. -/
theorem integrableOn_monomial_rayIntegrand (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) {φ : ℝ}
    (hφ : |φ| ≤ ψ) (hR : RayResolventBound φ M R) {k : ℕ} (hk : k ≠ 0) (ht : 0 < t) :
    IntegrableOn (fun r : ℝ => ((exp (-((k : ℂ) * t * rayPoint φ r)) -
      1 / (1 + t * rayPoint φ r)) * exp (φ * I)) • R (rayPoint φ r)) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), ‖((exp (-((k : ℂ) * t * rayPoint φ r)) -
      1 / (1 + t * rayPoint φ r)) * exp (φ * I)) • R (rayPoint φ r)‖ ≤
      M * (k * (1 + 1 / Real.cos ψ) + 4) := by
  have hdisc : ∀ u ∈ sectorExpImage ψ, ‖u‖ ≤ 1 := fun u hu =>
    mem_closedBall_zero_iff.mp (sectorExpImage_subset_closedBall hψ0 hψ hu)
  have ha : ∀ u ∈ sectorExpImage ψ, ‖((X : ℂ[X]) ^ k).eval u‖ ≤ 1 := by
    intro u hu
    rw [eval_pow, eval_X]
    exact norm_pow_le_one (hdisc u hu) k
  have hb : ∀ u ∈ sectorExpImage ψ, ‖((X : ℂ[X]) ^ k).derivative.eval u‖ ≤ k := by
    intro u hu
    rw [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (norm_pow_le_one (hdisc u hu) _)
  have hpt : ∀ r : ℝ, exp (-((k : ℂ) * t * rayPoint φ r)) - 1 / (1 + t * rayPoint φ r) =
      twoPointRegularizer ((X : ℂ[X]) ^ k) (t * rayPoint φ r) := by
    intro r
    rw [twoPointRegularizer_X_pow hk, mul_assoc]
  simp only [hpt]
  have hint := (integrableOn_rayIntegrand hψ0 hψ hφ hR ha hb ht).1
  rcases integrableOn_rescaled_rayDensity ht hψ0 hψ ha hb hφ with ⟨hI, hJ⟩
  have hM := hR.nonneg
  have hbound : ∀ r ∈ Ioi (0 : ℝ),
      ‖(twoPointRegularizer ((X : ℂ[X]) ^ k) (t * rayPoint φ r) * exp (φ * I)) •
        R (rayPoint φ r)‖ ≤
      M * (‖twoPointRegularizer ((X : ℂ[X]) ^ k) (((t * r : ℝ) : ℂ) * exp (φ * I))‖ / r) := by
    intro r hr
    rw [norm_smul, norm_mul, norm_exp_ofReal_mul_I, mul_one, ofReal_mul_rayPoint]
    calc _ ≤ ‖twoPointRegularizer ((X : ℂ[X]) ^ k) (((t * r : ℝ) : ℂ) * exp (φ * I))‖ *
          (M / r) := mul_le_mul_of_nonneg_left (hR.2 r hr) (norm_nonneg _)
      _ = _ := by ring
  refine ⟨hint, (setIntegral_mono_on hint.norm (hI.const_mul M) measurableSet_Ioi hbound).trans ?_⟩
  rw [integral_const_mul]
  have h4 := mul_le_mul_of_nonneg_left hJ hM
  rw [mul_one] at h4
  exact h4

/-- Interchange of the `A^{1,1}` series with a ray integral. -/
theorem hasSum_rayIntegral (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) {φ : ℝ} (hφ : |φ| ≤ ψ)
    (hR : RayResolventBound φ M R) (ht : 0 < t) {c : ℕ → ℂ}
    (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖) :
    HasSum (fun m : ℕ => c (m + 1) • rayIntegral φ
        (fun l => exp (-(((m + 1 : ℕ) : ℂ) * t * l)) - 1 / (1 + t * l)) R)
      (rayIntegral φ (fun l => twoPointRegularizerFun (wienerEval c) (t * l)) R) := by
  set G : ℕ → ℝ → E →L[ℂ] E := fun m r =>
    ((exp (-(((m + 1 : ℕ) : ℂ) * t * rayPoint φ r)) - 1 / (1 + t * rayPoint φ r)) *
      exp (φ * I)) • R (rayPoint φ r) with hG
  set F : ℕ → ℝ → E →L[ℂ] E := fun m r => c (m + 1) • G m r with hF
  have hmono := fun m : ℕ =>
    integrableOn_monomial_rayIntegrand hψ0 hψ hφ hR (k := m + 1) (Nat.succ_ne_zero m) ht
  have hint : ∀ m, Integrable (F m) (volume.restrict (Ioi 0)) :=
    fun m => (hmono m).1.smul (c (m + 1))
  have hM := hR.nonneg
  have hc0 : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ⟩
  set K : ℝ := M * (1 + 1 / Real.cos ψ + 4)
  have hK : 0 ≤ K := by positivity
  have hnorm_le : ∀ m, ∫ r in Ioi (0 : ℝ), ‖F m r‖ ≤
      K * ((((m + 1 : ℕ) : ℝ) + 1) * ‖c (m + 1)‖) := by
    intro m
    have heq : ∫ r in Ioi (0 : ℝ), ‖F m r‖ = ‖c (m + 1)‖ * ∫ r in Ioi (0 : ℝ), ‖G m r‖ := by
      simp only [hF, norm_smul]
      exact integral_const_mul _ _
    rw [heq]
    have h1 : ∫ r in Ioi (0 : ℝ), ‖G m r‖ ≤ M * (((m + 1 : ℕ) : ℝ) * (1 + 1 / Real.cos ψ) + 4) :=
      (hmono m).2
    have hk : M * (((m + 1 : ℕ) : ℝ) * (1 + 1 / Real.cos ψ) + 4) ≤
        K * (((m + 1 : ℕ) : ℝ) + 1) := by
      simp only [K]
      have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ 1 / Real.cos ψ := by positivity
      nlinarith [mul_nonneg hM this, mul_nonneg (mul_nonneg hM this) h2, mul_nonneg hM h2]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans hk) (norm_nonneg (c (m + 1)))
    exact h3.trans_eq (by ring)
  have hsum : Summable fun m => ∫ r in Ioi (0 : ℝ), ‖F m r‖ :=
    Summable.of_nonneg_of_le (fun m => integral_nonneg fun r => norm_nonneg _) hnorm_le
      (((summable_nat_add_iff 1).mpr hc).mul_left K)
  have key := hasSum_integral_of_summable_integral_norm hint hsum
  convert key using 1
  · funext m
    simp only [hF, hG, rayIntegral]
    rw [integral_smul]
  · rw [rayIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hs : 0 ≤ ((t : ℂ) * rayPoint φ r).re := by
      rw [ofReal_mul_rayPoint]
      exact re_nonneg_of_mem_closedSector hψ0 hψ
        (ofReal_mul_exp_mem_closedSector hψ0 hψ hφ (mul_pos ht hr).le)
    have hsc := ((hasSum_twoPointRegularizerFun (summable_norm_of_summable_succ_mul hc)
      hs).mul_right (exp (φ * I))).smul_const (R (rayPoint φ r))
    refine (HasSum.tsum_eq ?_).symm
    convert hsc using 1
    funext m
    simp only [hF, hG, smul_smul, mul_assoc]

/-- Interchange of the `A^{1,1}` series with the contour integral over `∂Σ_ψ`. -/
theorem hasSum_sectorBoundaryIntegral (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (hRp : RayResolventBound ψ M R) (hRm : RayResolventBound (-ψ) M R) (ht : 0 < t)
    {c : ℕ → ℂ} (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖) :
    HasSum (fun m : ℕ => c (m + 1) • sectorBoundaryIntegral ψ
        (fun l => exp (-(((m + 1 : ℕ) : ℂ) * t * l)) - 1 / (1 + t * l)) R)
      (sectorBoundaryIntegral ψ (fun l => twoPointRegularizerFun (wienerEval c) (t * l)) R) := by
  have hp := hasSum_rayIntegral hψ0 hψ (by rw [abs_of_pos hψ0]) hRp ht hc
  have hm := hasSum_rayIntegral hψ0 hψ (by rw [abs_neg, abs_of_pos hψ0]) hRm ht hc
  have := (hm.sub hp).const_smul (2 * Real.pi * I)⁻¹
  simp only [sectorBoundaryIntegral]
  convert this using 1
  funext m
  rw [← smul_sub, smul_comm]

/-- **Two-point representation of `w(T)(t)` for `w ∈ A^{1,1}(𝔻)`.** Under the monomial
representation hypothesis, the series `Σ_m c_m T(m t)` (with `T(0)` read as the identity)
converges to `w(0) + (w(1) - w(0)) J + (2πi)⁻¹ ∫_{∂Σ_ψ} H_w(t λ) R(λ) dλ`. -/
theorem hasSum_wienerOfFamily (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (hRp : RayResolventBound ψ M R) (hRm : RayResolventBound (-ψ) M R) (ht : 0 < t)
    (hrep : ∀ m : ℕ, 1 ≤ m → T (m * t) - J =
      sectorBoundaryIntegral ψ (fun l => exp (-((m : ℂ) * t * l)) - 1 / (1 + t * l)) R)
    {c : ℕ → ℂ} (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖) :
    HasSum (fun m : ℕ => c m • (if m = 0 then (1 : E →L[ℂ] E) else T (m * t)))
      (wienerEval c 0 • (1 : E →L[ℂ] E) + (wienerEval c 1 - wienerEval c 0) • J +
        sectorBoundaryIntegral ψ (fun l => twoPointRegularizerFun (wienerEval c) (t * l)) R) := by
  have hW := (hasSum_nat_add_iff' 1).mpr
    (hasSum_wienerEval (summable_norm_of_summable_succ_mul hc) (u := 1) (by simp))
  simp only [Finset.range_one, Finset.sum_singleton, mul_one, one_pow] at hW
  have key := (hW.smul_const J).add (hasSum_sectorBoundaryIntegral hψ0 hψ hRp hRm ht hc)
  rw [← hasSum_nat_add_iff' 1]
  convert key using 1
  · funext n
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero n)),
      eq_add_of_sub_eq' (hrep (n + 1) (Nat.le_add_left 1 n)),
      smul_add]
  · simp only [Finset.range_one, Finset.sum_singleton, wienerEval_zero, ite_true]
    rw [add_assoc, add_sub_cancel_left]

/-- The representation of `hasSum_wienerOfFamily` as an identity. -/
theorem wienerOfFamily_eq (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (hRp : RayResolventBound ψ M R) (hRm : RayResolventBound (-ψ) M R) (ht : 0 < t)
    (hrep : ∀ m : ℕ, 1 ≤ m → T (m * t) - J =
      sectorBoundaryIntegral ψ (fun l => exp (-((m : ℂ) * t * l)) - 1 / (1 + t * l)) R)
    {c : ℕ → ℂ} (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖) :
    wienerOfFamily c T t = wienerEval c 0 • (1 : E →L[ℂ] E) +
      (wienerEval c 1 - wienerEval c 0) • J +
        sectorBoundaryIntegral ψ (fun l => twoPointRegularizerFun (wienerEval c) (t * l)) R :=
  (hasSum_wienerOfFamily hψ0 hψ hRp hRm ht hrep hc).tsum_eq

/-- `Q(T)(t)` for the partial-sum polynomial is the corresponding partial sum. -/
lemma polyOfFamily_partialPoly (c : ℕ → ℂ) (n : ℕ) :
    polyOfFamily (partialPoly c n) T t =
      ∑ m ∈ Finset.range n, c m • (if m = 0 then (1 : E →L[ℂ] E) else T (m * t)) := by
  set D := (partialPoly c n).natDegree
  set G : ℕ → E →L[ℂ] E := fun m => (partialPoly c n).coeff m •
    (if m = 0 then (1 : E →L[ℂ] E) else T (m * t))
  have h1 : polyOfFamily (partialPoly c n) T t = ∑ m ∈ Finset.range (n + (D + 1)), G m := by
    rw [polyOfFamily]
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k _ hk => ?_
    have hk' : D < k := by
      rw [Finset.mem_range, not_lt] at hk
      omega
    simp only [coeff_eq_zero_of_natDegree_lt hk', zero_smul]
  rw [h1, Finset.sum_range_add]
  have h2 : ∑ j ∈ Finset.range (D + 1), G (n + j) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [G, coeff_partialPoly]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [G, coeff_partialPoly, Finset.mem_range.mp hm, ite_true]

/-- **Global `A^{1,1}` necessity estimate (`N = 1`).** Under the monomial representation
hypothesis, for `w = Σ c_m z^m` with `Σ (m + 1) |c_m| < ∞`, `|w| ≤ a` and `|w'| ≤ b` on `K_ψ`,
`‖w(T)(t)‖ ≤ (1 + 2 M₀) a + (M / π) (b (1 + 1 / cos ψ) + 4 a)`. -/
theorem norm_wienerOfFamily_le (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (hRp : RayResolventBound ψ M R) (hRm : RayResolventBound (-ψ) M R) (hJ : ‖J‖ ≤ M₀)
    (ht : 0 < t)
    (hrep : ∀ m : ℕ, 1 ≤ m → T (m * t) - J =
      sectorBoundaryIntegral ψ (fun l => exp (-((m : ℂ) * t * l)) - 1 / (1 + t * l)) R)
    {c : ℕ → ℂ} (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖) {a b : ℝ}
    (ha : ∀ u ∈ sectorExpImage ψ, ‖wienerEval c u‖ ≤ a)
    (hb : ∀ u ∈ sectorExpImage ψ, ‖wienerDeriv c u‖ ≤ b) :
    ‖wienerOfFamily c T t‖ ≤
      (1 + 2 * M₀) * a + M / Real.pi * (b * (1 + 1 / Real.cos ψ) + 4 * a) := by
  have hS := hasSum_wienerOfFamily hψ0 hψ hRp hRm ht hrep hc
  have hlim : Tendsto (fun n => polyOfFamily (partialPoly c n) T t) atTop
      (𝓝 (wienerOfFamily c T t)) := by
    simp_rw [polyOfFamily_partialPoly]
    rw [wienerOfFamily, hS.tsum_eq]
    exact hS.tendsto_sum_nat
  have hc1 := summable_norm_of_summable_succ_mul hc
  have hc2 := summable_nat_mul_norm_of_summable_succ_mul hc
  set ε : ℕ → ℝ := fun n => ∑' k, ‖c (k + n)‖
  set δ : ℕ → ℝ := fun n => ∑' k, ((k + n : ℕ) : ℝ) * ‖c (k + n)‖
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_sum_nat_add fun k => ‖c k‖
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_sum_nat_add fun k => (k : ℝ) * ‖c k‖
  have hdisc : ∀ u ∈ sectorExpImage ψ, ‖u‖ ≤ 1 := fun u hu => by
    simpa using sectorExpImage_subset_closedBall hψ0 hψ hu
  have hbound : ∀ n, ‖polyOfFamily (partialPoly c n) T t‖ ≤
      (1 + 2 * M₀) * (a + ε n) + M / Real.pi * ((b + δ n) * (1 + 1 / Real.cos ψ) +
        4 * (a + ε n)) := by
    intro n
    refine norm_polyOfFamily_le_of_bounds hψ0 hψ hRp hRm hJ ht hrep (fun u hu => ?_)
      (fun u hu => ?_)
    · exact (norm_eval_partialPoly_le hc1 n (hdisc u hu)).trans (by linarith [ha u hu])
    · exact (norm_eval_derivative_partialPoly_le hc2 n (hdisc u hu)).trans
        (by linarith [hb u hu])
  have hR : Tendsto (fun n => (1 + 2 * M₀) * (a + ε n) + M / Real.pi * ((b + δ n) *
      (1 + 1 / Real.cos ψ) + 4 * (a + ε n))) atTop
      (𝓝 ((1 + 2 * M₀) * (a + 0) + M / Real.pi * ((b + 0) * (1 + 1 / Real.cos ψ) +
        4 * (a + 0)))) := by
    refine ((hε.const_add a).const_mul _).add (Tendsto.const_mul _ ?_)
    exact ((hδ.const_add b).mul_const _).add ((hε.const_add a).const_mul 4)
  simp only [add_zero] at hR
  exact le_of_tendsto_of_tendsto' hlim.norm hR hbound

/-- **Global `A^{1,1}` necessity estimate for powers.** Under the monomial representation
hypothesis, let `w = Σ c_m z^m` with `Σ (m + 1) |c_m| < ∞`, `|w| ≤ α` and `|w'| ≤ L` on `K_ψ`.
Then for the coefficients `c^{*N}` of `w^N`,
`‖w^N(T)(t)‖ ≤ (1 + 2 M₀) α^N + (M / π) (N L α^{N-1} (1 + 1 / cos ψ) + 4 α^N)`. -/
theorem norm_wienerOfFamily_cauchyPow_le (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (hRp : RayResolventBound ψ M R) (hRm : RayResolventBound (-ψ) M R) (hJ : ‖J‖ ≤ M₀)
    (ht : 0 < t)
    (hrep : ∀ m : ℕ, 1 ≤ m → T (m * t) - J =
      sectorBoundaryIntegral ψ (fun l => exp (-((m : ℂ) * t * l)) - 1 / (1 + t * l)) R)
    {c : ℕ → ℂ} (hc : Summable fun m : ℕ => ((m : ℝ) + 1) * ‖c m‖) {α L : ℝ}
    (hα : ∀ u ∈ sectorExpImage ψ, ‖wienerEval c u‖ ≤ α)
    (hL : ∀ u ∈ sectorExpImage ψ, ‖wienerDeriv c u‖ ≤ L) (N : ℕ) :
    ‖wienerOfFamily (cauchyPow c N) T t‖ ≤ (1 + 2 * M₀) * α ^ N +
      M / Real.pi * (N * L * α ^ (N - 1) * (1 + 1 / Real.cos ψ) + 4 * α ^ N) := by
  have hdisc : ∀ u ∈ sectorExpImage ψ, ‖u‖ ≤ 1 := fun u hu =>
    mem_closedBall_zero_iff.mp (sectorExpImage_subset_closedBall hψ0 hψ hu)
  have hα0 : 0 ≤ α := (norm_nonneg _).trans (hα 0 zero_mem_sectorExpImage)
  refine norm_wienerOfFamily_le hψ0 hψ hRp hRm hJ ht hrep (summable_cauchyPow hc N)
    (fun u hu => ?_) (fun u hu => ?_)
  · rw [wienerEval_cauchyPow hc N (hdisc u hu), norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hα u hu) N
  · rw [wienerDeriv_cauchyPow hc N (hdisc u hu), norm_mul, norm_mul, norm_pow,
      Complex.norm_natCast]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hα u hu) (N - 1)
    have h2 := hL u hu
    calc (N : ℝ) * ‖wienerEval c u‖ ^ (N - 1) * ‖wienerDeriv c u‖ ≤ N * α ^ (N - 1) * L := by
          gcongr
      _ = _ := by ring

end WienerOperator

end

end BeurlingKatoRevisited.FeketeAndWienerAlgebra
