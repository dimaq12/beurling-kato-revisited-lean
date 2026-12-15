/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BeurlingKatoRevisited.OnePointSectorial

/-!
# Polynomial defect conditions imply sectoriality

Let `T(t) = e^{-tA}` be a strongly continuous semigroup on a complex Banach space `X` with
negative generator `A`.

* `exists_angle_of_norm_eq_one`, `exists_unitCircle_lt_iff`, `pow_operator`
  (`T(t)^n = T(nt)`), `isBoundedInverse_of_rescale`, `isBoundedInverse_add_smul_subtype_iff`:
  auxiliary facts.
* `onePoint_sectorial'`: the one-point sectorial criterion `onePoint_sectorial` without the
  positivity assumptions `0 < M`, `0 < K` (they are automatic on a nontrivial space, and the
  conclusion is trivial on the zero space).
* `global_defect_implies_sectorial`: if `‖T t‖ ≤ M` for all `t`, `w` is a polynomial, `N ∈ ℕ`,
  `‖w(T t)^N‖ ≤ ρ` for all `t > 0`, and `ρ < |w(ζ)|^N` for some `|ζ| = 1` (equivalently,
  `ρ < (max_{|z| = 1} |w(z)|)^N`, see `exists_unitCircle_lt_iff`), then `A` is sectorial: there
  is `C₀ > 0` such that on the closed sector `|arg z| ≤ π/2 + arctan(1/(2C₀))`, `z ≠ 0`, the
  operator `z + A` has a bounded inverse `R` with `‖z‖ ‖R‖` uniformly bounded.
* `local_onePoint_shifted_sectorial`, `local_defect_implies_shifted_sectorial`: if
  `‖T t‖ ≤ M e^{ω₀ t}` and, for one `ζ = e^{iφ₀}` with `φ₀ ∈ (0, 2π)`, the operators `ζ - T t`
  are invertible with `‖(ζ - T t)⁻¹‖ ≤ K` for `0 < t < δ`, then for every `ω > ω₀` the operator
  `A + ω` is sectorial in the same sense. The existential form needs no growth hypothesis, since
  every `C₀`-semigroup on a Banach space is exponentially bounded (`exists_norm_le_exp`).
* `local_polynomial_defect_implies_shifted_sectorial`: the same conclusion under the local
  polynomial condition `‖w(T t)^N‖ ≤ ρ < |w(ζ)|^N` for `0 < t < δ`.

The proofs combine the divided-difference transfer and the detection lemma of
`SectorialExtension`, the Duhamel/hitting-time resolvent bounds of `DuhamelKatoSufficiency`, the
Laplace resolvent, and Neumann perturbation in the resolvent parameter.
-/

namespace BeurlingKatoRevisited.DefectSufficiency

open Complex Polynomial Filter Topology
open scoped NNReal Real
open BeurlingKatoRevisited.ComplexC0Semigroup BeurlingKatoRevisited.DuhamelKatoSufficiency
  BeurlingKatoRevisited.SectorialExtension BeurlingKatoRevisited.OnePointSectorial

section Auxiliary

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- `R` inverts `z + (A + ω)` if and only if it inverts `(z + ω) + A`. -/
theorem isBoundedInverse_add_smul_subtype_iff {D : Submodule ℂ X} {A : D →ₗ[ℂ] X} (ω z : ℂ)
    (R : X →L[ℂ] X) :
    IsBoundedInverse (A + ω • D.subtype) z R ↔ IsBoundedInverse A (z + ω) R := by
  constructor
  · intro h
    refine ⟨h.mem, fun x => ?_, fun y => ?_⟩
    · have h1 := h.right_inv x
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.subtype_apply] at h1
      rw [add_smul]
      linear_combination (norm := module) h1
    · have h1 := h.left_inv y
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.subtype_apply] at h1
      have e : (z + ω) • (y : X) + A y = z • (y : X) + (A y + ω • (y : X)) := by
        rw [add_smul]; abel
      rw [e]; exact h1
  · intro h
    refine ⟨h.mem, fun x => ?_, fun y => ?_⟩
    · have h1 := h.right_inv x
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.subtype_apply]
      rw [add_smul] at h1
      linear_combination (norm := module) h1
    · have h1 := h.left_inv y
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.subtype_apply]
      have e : z • (y : X) + (A y + ω • (y : X)) = (z + ω) • (y : X) + A y := by
        rw [add_smul]; abel
      rw [e]; exact h1

/-- A bounded inverse of `z + (A - c)`, the shifted negative generator of `e^{ct} T t`, is a
bounded inverse of `(z - c) + A`. -/
theorem isBoundedInverse_of_rescale (T : C0Semigroup X) (c z : ℂ) {R : X →L[ℂ] X}
    (h : IsBoundedInverse (T.rescale c).negGen.toFun z R) :
    IsBoundedInverse T.negGen.toFun (z - c) R := by
  refine ⟨fun x => (T.mem_domain_rescale_iff c).1 (h.mem x), fun x => ?_, fun y => ?_⟩
  · have h1 := h.right_inv x
    have h2 := T.negGen_rescale c ((T.mem_domain_rescale_iff c).1 (h.mem x)) (h.mem x)
    change z • R x + (T.rescale c).negGen ⟨R x, h.mem x⟩ = x at h1
    change (z - c) • R x + T.negGen ⟨R x, _⟩ = x
    rw [h2] at h1
    rw [sub_smul]
    linear_combination (norm := module) h1
  · rcases y with ⟨y, hy0⟩
    have hy : y ∈ (T.rescale c).negGen.domain := T.mem_domain_rescale c hy0
    have h1 := h.left_inv ⟨y, hy⟩
    have h2 := T.negGen_rescale c hy0 hy
    change R (z • y + (T.rescale c).negGen ⟨y, hy⟩) = y at h1
    change R ((z - c) • y + T.negGen ⟨y, hy0⟩) = y
    rw [h2] at h1
    have e : (z - c) • y + T.negGen ⟨y, hy0⟩ = z • y + (T.negGen ⟨y, hy0⟩ - c • y) := by
      rw [sub_smul]; abel
    rw [e]; exact h1

/-- `T(t)^n = T(n t)`. -/
theorem pow_operator (T : C0Semigroup X) (t : ℝ≥0) (n : ℕ) : T t ^ n = T (n * t) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact T.operator_zero.symm
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, T.operator_add]
    rfl

/-- Strong continuity at `0⁺` for the real-time parametrization `t ↦ T (max t 0)`. -/
theorem tendsto_nhdsGT_zero (T : C0Semigroup X) (x : X) :
    Tendsto (fun t : ℝ => T t.toNNReal x) (𝓝[>] 0) (𝓝 x) := by
  have := (T.continuous_orbit_toNNReal x).tendsto 0
  rw [Real.toNNReal_zero, T.zero_apply] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- An exponential bound `‖T t‖ ≤ M e^{ω₀ t}` forces `0 ≤ M`. -/
theorem nonneg_of_norm_le_exp (T : C0Semigroup X) {M ω₀ : ℝ}
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω₀ * t)) : 0 ≤ M := by
  have := hM 0
  rw [NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one] at this
  exact (norm_nonneg _).trans this

/-- Under `‖T t‖ ≤ M e^{ω₀ t}`, `‖T s‖ ≤ M e^{|ω₀| L}` for `s ≤ L`. -/
theorem norm_le_of_le (T : C0Semigroup X) {M ω₀ : ℝ}
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω₀ * t)) {s : ℝ≥0} {L : ℝ} (hs : (s : ℝ) ≤ L) :
    ‖T s‖ ≤ M * Real.exp (|ω₀| * L) := by
  refine (hM s).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (nonneg_of_norm_le_exp T hM))
  calc ω₀ * s ≤ |ω₀| * s := mul_le_mul_of_nonneg_right (le_abs_self _) s.2
    _ ≤ |ω₀| * L := mul_le_mul_of_nonneg_left hs (abs_nonneg _)

/-- The rescaled semigroup `e^{-ω₀ t} T t` is bounded by `M` when `‖T t‖ ≤ M e^{ω₀ t}`. -/
theorem norm_rescale_neg_le (T : C0Semigroup X) {M ω₀ : ℝ}
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω₀ * t)) (t : ℝ≥0) :
    ‖T.rescale (-(ω₀ : ℂ)) t‖ ≤ M := by
  have e : T.rescale (-(ω₀ : ℂ)) t = Complex.exp (-(ω₀ : ℂ) * ((t : ℝ) : ℂ)) • T t := rfl
  have hre : (-(ω₀ : ℂ) * ((t : ℝ) : ℂ)).re = -(ω₀ * t) := by simp
  rw [e, norm_smul, Complex.norm_exp, hre]
  calc Real.exp (-(ω₀ * t)) * ‖T t‖ ≤ Real.exp (-(ω₀ * t)) * (M * Real.exp (ω₀ * t)) :=
        mul_le_mul_of_nonneg_left (hM t) (Real.exp_pos _).le
    _ = M := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

end Auxiliary

/-- A point of the unit circle other than `1` is `e^{iφ₀}` for some `φ₀ ∈ (0, 2π)`. -/
theorem exists_angle_of_norm_eq_one {ζ : ℂ} (h1 : ‖ζ‖ = 1) (hne : ζ ≠ 1) :
    ∃ φ₀ ∈ Set.Ioo 0 (2 * π), Complex.exp ((φ₀ : ℂ) * I) = ζ := by
  have hζ : Complex.exp ((arg ζ : ℂ) * I) = ζ := by
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [h1, ofReal_one, one_mul] at this
  have harg0 : arg ζ ≠ 0 := by
    intro h
    apply hne
    rw [← hζ, h, ofReal_zero, zero_mul, Complex.exp_zero]
  rcases lt_or_gt_of_ne harg0 with h | h
  · refine ⟨arg ζ + 2 * π, ⟨by linarith [neg_pi_lt_arg ζ], by linarith⟩, ?_⟩
    have e : ((arg ζ + 2 * π : ℝ) : ℂ) * I = (arg ζ : ℂ) * I + 2 * π * I := by push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hζ]
  · exact ⟨arg ζ, ⟨h, by linarith [arg_le_pi ζ, Real.pi_pos]⟩, hζ⟩

/-- `ρ` lies below `|w(ζ)|^N` for some `|ζ| = 1` if and only if it lies below `|w(ζ₀)|^N` at
every maximum point `ζ₀` of `|w|` on the unit circle, i.e. `ρ < (max_{|z|=1} |w(z)|)^N`. -/
theorem exists_unitCircle_lt_iff (w : ℂ[X]) (N : ℕ) (ρ : ℝ) :
    (∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ρ < ‖w.eval ζ‖ ^ N) ↔
      ∀ ζ₀ : ℂ, ‖ζ₀‖ = 1 → (∀ z : ℂ, ‖z‖ = 1 → ‖w.eval z‖ ≤ ‖w.eval ζ₀‖) →
        ρ < ‖w.eval ζ₀‖ ^ N := by
  constructor
  · rintro ⟨ζ, hζ, hlt⟩ ζ₀ _ hmax
    exact hlt.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hmax ζ hζ) N)
  · intro h
    rcases exists_isMaxOn_norm_eval_unitCircle w with ⟨ζ₀, hζ₀, hmax⟩
    exact ⟨ζ₀, hζ₀, h ζ₀ hζ₀ hmax⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **One-point sectorial criterion without positivity assumptions.** Under the hypotheses of
`onePoint_sectorial` but without `0 < M` and `0 < K`, the same conclusion holds: on the closed
sector `|arg z| ≤ π/2 + arctan(1/(4πMK))`, `z ≠ 0`, the operator `z + A` has a bounded inverse
`R` with `‖z‖ ‖R‖ ≤ max 1 M · √(1 + 4 (2πMK)²)`. -/
theorem onePoint_sectorial' (T : C0Semigroup X) {φ₀ M K : ℝ}
    (hφ₀ : φ₀ ∈ Set.Ioo 0 (2 * π)) (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M)
    (hu : ∀ t : ℝ≥0, 0 < t →
      IsUnit (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t))
    (hK : ∀ t : ℝ≥0, 0 < t →
      ‖Ring.inverse (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t)‖ ≤ K)
    {z : ℂ} (hz : z ≠ 0)
    (harg : |arg z| ≤ π / 2 + Real.arctan (1 / (2 * (2 * π * M * K)))) :
    ∃ R : X →L[ℂ] X, IsBoundedInverse T.negGen.toFun z R ∧
      ‖z‖ * ‖R‖ ≤ max 1 M * √(1 + 4 * (2 * π * M * K) ^ 2) := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · refine ⟨0, ⟨fun x => ?_, fun x => Subsingleton.elim _ _, fun y => Subsingleton.elim _ _⟩, ?_⟩
    · exact zero_mem _
    · rw [norm_zero, mul_zero]
      exact mul_nonneg (le_max_of_le_left zero_le_one) (Real.sqrt_nonneg _)
  · have hM1 : 1 ≤ M := by
      have := hM 0
      rwa [T.operator_zero, norm_one] at this
    have hu1 := hu 1 one_pos
    have hinv : Ring.inverse (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T 1) ≠ 0 := by
      intro h
      have := Ring.mul_inverse_cancel _ hu1
      rw [h, mul_zero] at this
      exact zero_ne_one this
    have hKpos : 0 < K := (norm_pos_iff.2 hinv).trans_le (hK 1 one_pos)
    exact onePoint_sectorial T hφ₀ (by linarith) hKpos hM hu hK hz harg

/-- **Global polynomial defect condition implies sectoriality.** Let `‖T t‖ ≤ M` for all `t`,
let `w` be a polynomial and `N ∈ ℕ`, and assume `‖w(T t)^N‖ ≤ ρ` for all `t > 0` and
`ρ < |w(ζ)|^N` for some `|ζ| = 1` (equivalently `ρ < (max_{|z|=1} |w(z)|)^N`). Then there is
`C₀ > 0` such that on the closed sector `|arg z| ≤ π/2 + arctan(1/(2C₀))`, `z ≠ 0`, the operator
`z + A` has a bounded inverse `R` with `‖z‖ ‖R‖` uniformly bounded. -/
theorem global_defect_implies_sectorial [Nontrivial X] (T : C0Semigroup X) {M : ℝ}
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M) (w : ℂ[X]) (N : ℕ) {ρ : ℝ}
    (hρ : ∀ t : ℝ≥0, 0 < t → ‖(aeval (T t) w) ^ N‖ ≤ ρ)
    (hgap : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ρ < ‖w.eval ζ‖ ^ N) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ Msec : ℝ, ∀ z : ℂ, z ≠ 0 →
      |arg z| ≤ π / 2 + Real.arctan (1 / (2 * C₀)) →
      ∃ R : X →L[ℂ] X, IsBoundedInverse T.negGen.toFun z R ∧ ‖z‖ * ‖R‖ ≤ Msec := by
  obtain ⟨ζ, hζ1, hζρ⟩ := hgap
  have hdet := norm_eval_one_lt_of_forall_Ioo (T := fun t : ℝ => T t.toNNReal) (K := M)
    (Eventually.of_forall fun t => hM _) (tendsto_nhdsGT_zero T) w N one_pos
    (fun t ht => hρ _ (Real.toNNReal_pos.2 ht.1)) hζρ
  obtain ⟨φ₀, hφ₀, hexp⟩ := exists_angle_of_norm_eq_one hζ1 hdet.2
  have hfam := family_isUnit_and_norm_inverse_le (𝓐 := X →L[ℂ] X) {t : ℝ≥0 | 0 < t}
    (fun t => T t) (w ^ N) hζ1.le (ρ := ρ) (M := M)
    (fun t _ i _ => by rw [pow_operator]; exact hM _)
    (fun t ht => by rw [map_pow]; exact hρ t ht)
    (by rw [eval_pow, norm_pow]; exact hζρ)
  obtain ⟨K, hKb⟩ : ∃ K : ℝ, ∀ t : ℝ≥0, 0 < t →
      IsUnit (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t) ∧
      ‖Ring.inverse (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t)‖ ≤ K := by
    refine ⟨(M * ∑ k ∈ Finset.range ((w ^ N).natDegree + 1), (k : ℝ) * ‖(w ^ N).coeff k‖) /
      (‖eval ζ (w ^ N)‖ - ρ), fun t ht => ?_⟩
    have := hfam t ht
    rw [Algebra.algebraMap_eq_smul_one] at this
    rw [hexp]
    exact this
  refine ⟨2 * π * max 1 M * max 1 K, by positivity,
    max 1 (max 1 M) * √(1 + 4 * (2 * π * max 1 M * max 1 K) ^ 2), fun z hz harg =>
    onePoint_sectorial T hφ₀ (by positivity) (by positivity)
      (fun t => (hM t).trans (le_max_right _ _)) (fun t ht => (hKb t ht).1)
      (fun t ht => (hKb t ht).2.trans (le_max_right _ _)) hz harg⟩

/-- **Local one-point criterion, shifted sectorial form.** Let `‖T t‖ ≤ M e^{ω₀ t}` for all
`t ≥ 0`, and let `ζ = e^{iφ₀}`, `φ₀ ∈ (0, 2π)`, be such that `ζ - T t` is invertible with
`‖(ζ - T t)⁻¹‖ ≤ K` for `0 < t < δ`. Then for every `ω > ω₀` the operator `A + ω` is sectorial:
there is `C₀ > 0` such that on the closed sector `|arg z| ≤ π/2 + arctan(1/(2C₀))`, `z ≠ 0`,
the operator `(z + ω) + A` has a bounded inverse `R` with `‖z‖ ‖R‖` uniformly bounded. -/
theorem local_onePoint_shifted_sectorial (T : C0Semigroup X) {M ω₀ : ℝ}
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω₀ * t)) {φ₀ K δ : ℝ}
    (hφ₀ : φ₀ ∈ Set.Ioo 0 (2 * π)) (hδ : 0 < δ)
    (hu : ∀ t : ℝ≥0, 0 < t → (t : ℝ) < δ →
      IsUnit (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t))
    (hK : ∀ t : ℝ≥0, 0 < t → (t : ℝ) < δ →
      ‖Ring.inverse (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t)‖ ≤ K)
    {ω : ℝ} (hω : ω₀ < ω) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ Msec : ℝ, ∀ z : ℂ, z ≠ 0 →
      |arg z| ≤ π / 2 + Real.arctan (1 / (2 * C₀)) →
      ∃ R : X →L[ℂ] X, IsBoundedInverse T.negGen.toFun (z + ω) R ∧ ‖z‖ * ‖R‖ ≤ Msec := by
  set μ := ω - ω₀ with hμdef
  have hμ : 0 < μ := sub_pos.2 hω
  have hM0 : 0 ≤ M := nonneg_of_norm_le_exp T hM
  set S := T.rescale (-(ω₀ : ℂ)) with hSdef
  have hS : ∀ t : ℝ≥0, ‖S t‖ ≤ M := norm_rescale_neg_le T hM
  set M₁ := M * Real.exp (|ω₀| * δ) with hM₁def
  have hM₁ : ∀ t : ℝ≥0, (t : ℝ) ≤ δ → ‖T t‖ ≤ M₁ := fun t ht => norm_le_of_le T hM ht
  set C₁ := 2 * π * M₁ * K with hC₁def
  set R₁ := max (2 * π / δ) (2 * C₁ * |ω|) with hR₁def
  set C₀ := max 1 (max (2 * C₁) (M * R₁ / μ)) with hC₀def
  set A' : T.negGen.domain →ₗ[ℂ] X := T.negGen.toFun + (ω : ℂ) • T.negGen.domain.subtype
  -- Laplace resolvent of `S`, transferred to `A`.
  have hLap : ∀ z : ℂ, 0 ≤ z.re → ∃ R : X →L[ℂ] X,
      IsBoundedInverse T.negGen.toFun (z + ω) R ∧ ‖R‖ ≤ M / (z.re + μ) := by
    intro z hz
    have hre : 0 < (z + (μ : ℂ)).re := by simp; linarith
    rcases laplace_isBoundedInverse S hS hre with ⟨R, hR, hRb⟩
    refine ⟨R, ?_, by simpa using hRb⟩
    have := isBoundedInverse_of_rescale T _ _ hR
    have e : z + (μ : ℂ) - -(ω₀ : ℂ) = z + ω := by rw [hμdef]; push_cast; ring
    rwa [e] at this
  have hH : ∀ z : ℂ, 0 < z.re → ∃ R : X →L[ℂ] X, IsBoundedInverse A' z R ∧ ‖R‖ ≤ M / z.re := by
    intro z hz
    rcases hLap z hz.le with ⟨R, hR, hRb⟩
    refine ⟨R, (isBoundedInverse_add_smul_subtype_iff _ _ _).2 hR, hRb.trans ?_⟩
    exact div_le_div_of_nonneg_left hM0 hz (by linarith)
  have hI : ∀ ξ : ℝ, ξ ≠ 0 → ∃ R : X →L[ℂ] X,
      IsBoundedInverse A' ((ξ : ℂ) * I) R ∧ ‖R‖ ≤ C₀ / |ξ| := by
    intro ξ hξ
    have hξpos : 0 < |ξ| := abs_pos.2 hξ
    suffices h : ∃ R : X →L[ℂ] X,
        IsBoundedInverse T.negGen.toFun ((ξ : ℂ) * I + ω) R ∧ ‖R‖ ≤ C₀ / |ξ| by
      rcases h with ⟨R, hR, hRb⟩
      exact ⟨R, (isBoundedInverse_add_smul_subtype_iff _ _ _).2 hR, hRb⟩
    by_cases hbig : R₁ < |ξ|
    · -- Hitting-time resolvent of `iξ + A`, perturbed by `ω`.
      have hξδ : 2 * π / δ < |ξ| := lt_of_le_of_lt (le_max_left _ _) hbig
      have hξω : 2 * C₁ * |ω| < |ξ| := lt_of_le_of_lt (le_max_right _ _) hbig
      rcases local_kato_onePoint_imagResolvent T hφ₀ hδ hM₁ hu hK hξδ with ⟨h1, h2, h3⟩
      have hR₀ : IsBoundedInverse T.negGen.toFun ((ξ : ℂ) * I) (onePointResolvent T φ₀ ξ) :=
        ⟨fun x => (h1 x).1, fun x => (h1 x).2, fun y => h2 y.1 y.2⟩
      set B := C₁ / |ξ| with hBdef
      have hB : ‖onePointResolvent T φ₀ ξ‖ ≤ B := h3
      have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
      have hnd : ‖((ξ : ℂ) * I + ω) - (ξ : ℂ) * I‖ = |ω| := by
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      have hhalf : ‖((ξ : ℂ) * I + ω) - (ξ : ℂ) * I‖ * B ≤ 1 / 2 := by
        rw [hnd, hBdef, mul_div_assoc', div_le_iff₀ hξpos]
        linarith
      have hlt : ‖((ξ : ℂ) * I + ω) - (ξ : ℂ) * I‖ * B < 1 := by linarith
      refine ⟨_, hR₀.perturb hB hlt, (hR₀.norm_perturb_le hB hlt).trans ?_⟩
      have hpos : 0 < 1 - ‖((ξ : ℂ) * I + ω) - (ξ : ℂ) * I‖ * B := by linarith
      rw [div_le_iff₀ hpos]
      have h2B : 2 * B ≤ C₀ / |ξ| := by
        rw [hBdef, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (le_max_of_le_right (le_max_left _ _)) hξpos.le
      have hC0 : 0 ≤ C₀ / |ξ| := le_trans (by positivity) h2B
      nlinarith
    · -- Laplace resolvent at `μ + iξ`.
      push Not at hbig
      rcases hLap ((ξ : ℂ) * I) (by simp) with ⟨R, hR, hRb⟩
      refine ⟨R, hR, hRb.trans ?_⟩
      have hre : ((ξ : ℂ) * I).re + μ = μ := by simp
      rw [hre, div_le_div_iff₀ hμ hξpos]
      have h1 : M * |ξ| ≤ M * R₁ := mul_le_mul_of_nonneg_left hbig hM0
      have h2 : M * R₁ ≤ C₀ * μ := by
        rw [← div_le_iff₀ hμ]
        exact le_max_of_le_right (le_max_right _ _)
      linarith
  refine ⟨C₀, lt_of_lt_of_le one_pos (le_max_left _ _), max 1 M * √(1 + 4 * C₀ ^ 2),
    fun z hz harg => ?_⟩
  rcases imagResolvent_to_sectorial_arg (lt_of_lt_of_le one_pos (le_max_left _ _)) hI hH hz harg
    with ⟨R, hR, hRb⟩
  exact ⟨R, (isBoundedInverse_add_smul_subtype_iff _ _ _).1 hR, hRb⟩

/-- Every `C₀`-semigroup on a Banach space is exponentially bounded:
`‖T t‖ ≤ M e^{ω₀ t}` for some `M, ω₀`. -/
theorem exists_norm_le_exp (T : C0Semigroup X) :
    ∃ M ω₀ : ℝ, ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω₀ * t) := by
  obtain ⟨C, -, hC⟩ := T.exists_norm_le 1
  set C' := max 1 C with hC'def
  have hC1 : 1 ≤ C' := le_max_left _ _
  have hCpos : 0 < C' := lt_of_lt_of_le one_pos hC1
  refine ⟨C', Real.log C', fun t => ?_⟩
  set n := ⌊t⌋₊ with hndef
  have hn : (n : ℝ≥0) ≤ t := Nat.floor_le t.2
  have hr1 : t - n ≤ 1 := by
    rw [tsub_le_iff_left]
    exact (Nat.lt_floor_add_one t).le
  have ht : t = (n : ℝ≥0) * 1 + (t - n) := by rw [mul_one, add_tsub_cancel_of_le hn]
  have hsplit : T t = T 1 ^ n * T (t - n) := by
    rw [pow_operator]
    conv_lhs => rw [ht]
    rw [T.operator_add]
    rfl
  have h1 : ‖T 1‖ ≤ C' := (hC 1 le_rfl).trans (le_max_right _ _)
  have h2 : ‖T (t - n)‖ ≤ C' := (hC _ hr1).trans (le_max_right _ _)
  have hpow : ∀ k : ℕ, ‖T 1 ^ k‖ ≤ C' ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih h1 (norm_nonneg _) (by positivity))
  have hn' : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast hn
  have hexp : C' ^ n ≤ Real.exp (Real.log C' * t) := by
    calc C' ^ n = Real.exp (n * Real.log C') := by rw [Real.exp_nat_mul, Real.exp_log hCpos]
      _ ≤ Real.exp (Real.log C' * t) := by
          rw [Real.exp_le_exp, mul_comm]
          exact mul_le_mul_of_nonneg_left hn' (Real.log_nonneg hC1)
  rw [hsplit]
  calc ‖T 1 ^ n * T (t - n)‖ ≤ ‖T 1 ^ n‖ * ‖T (t - n)‖ := norm_mul_le _ _
    _ ≤ C' ^ n * C' := mul_le_mul (hpow n) h2 (norm_nonneg _) (by positivity)
    _ ≤ Real.exp (Real.log C' * t) * C' := mul_le_mul_of_nonneg_right hexp hCpos.le
    _ = C' * Real.exp (Real.log C' * t) := mul_comm _ _

/-- **Local one-point criterion, existential shifted form.** If `ζ - T t` is invertible with
`‖(ζ - T t)⁻¹‖ ≤ K` for `0 < t < δ`, where `ζ = e^{iφ₀}`, `φ₀ ∈ (0, 2π)`, then `A + ω` is
sectorial for some real `ω`: there is `C₀ > 0` such that on the closed sector
`|arg z| ≤ π/2 + arctan(1/(2C₀))`, `z ≠ 0`, the operator `(z + ω) + A` has a bounded inverse `R`
with `‖z‖ ‖R‖` uniformly bounded. No growth assumption is needed (see `exists_norm_le_exp`). -/
theorem local_defect_implies_shifted_sectorial (T : C0Semigroup X) {φ₀ K δ : ℝ}
    (hφ₀ : φ₀ ∈ Set.Ioo 0 (2 * π)) (hδ : 0 < δ)
    (hu : ∀ t : ℝ≥0, 0 < t → (t : ℝ) < δ →
      IsUnit (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t))
    (hK : ∀ t : ℝ≥0, 0 < t → (t : ℝ) < δ →
      ‖Ring.inverse (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t)‖ ≤ K) :
    ∃ ω : ℝ, ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ Msec : ℝ, ∀ z : ℂ, z ≠ 0 →
      |arg z| ≤ π / 2 + Real.arctan (1 / (2 * C₀)) →
      ∃ R : X →L[ℂ] X, IsBoundedInverse T.negGen.toFun (z + ω) R ∧ ‖z‖ * ‖R‖ ≤ Msec := by
  obtain ⟨M, ω₀, hM⟩ := exists_norm_le_exp T
  exact ⟨ω₀ + 1, local_onePoint_shifted_sectorial T hM hφ₀ hδ hu hK (lt_add_one ω₀)⟩

/-- **Local polynomial defect condition implies shifted sectoriality.** Let
`‖T t‖ ≤ M e^{ω₀ t}`, let `w` be a polynomial and `N ∈ ℕ`, and assume `‖w(T t)^N‖ ≤ ρ` for
`0 < t < δ` and `ρ < |w(ζ)|^N` for some `|ζ| = 1` (equivalently
`ρ < (max_{|z|=1} |w(z)|)^N`). Then for every `ω > ω₀` there is `C₀ > 0` such that on the closed
sector `|arg z| ≤ π/2 + arctan(1/(2C₀))`, `z ≠ 0`, the operator `(z + ω) + A` has a bounded
inverse `R` with `‖z‖ ‖R‖` uniformly bounded. -/
theorem local_polynomial_defect_implies_shifted_sectorial [Nontrivial X] (T : C0Semigroup X)
    {M ω₀ : ℝ} (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M * Real.exp (ω₀ * t)) (w : ℂ[X]) (N : ℕ) {δ ρ : ℝ}
    (hδ : 0 < δ) (hρ : ∀ t : ℝ≥0, 0 < t → (t : ℝ) < δ → ‖(aeval (T t) w) ^ N‖ ≤ ρ)
    (hgap : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ρ < ‖w.eval ζ‖ ^ N) {ω : ℝ} (hω : ω₀ < ω) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ Msec : ℝ, ∀ z : ℂ, z ≠ 0 →
      |arg z| ≤ π / 2 + Real.arctan (1 / (2 * C₀)) →
      ∃ R : X →L[ℂ] X, IsBoundedInverse T.negGen.toFun (z + ω) R ∧ ‖z‖ * ‖R‖ ≤ Msec := by
  obtain ⟨ζ, hζ1, hζρ⟩ := hgap
  have hbd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖T t.toNNReal‖ ≤ M * Real.exp (|ω₀| * 1) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact norm_le_of_le T hM (by rw [Real.coe_toNNReal _ ht.1.le]; exact ht.2.le)
  have hdet := norm_eval_one_lt_of_forall_Ioo (T := fun t : ℝ => T t.toNNReal) hbd
    (tendsto_nhdsGT_zero T) w N hδ
    (fun t ht => hρ _ (Real.toNNReal_pos.2 ht.1)
      (by rw [Real.coe_toNNReal _ ht.1.le]; exact ht.2)) hζρ
  obtain ⟨φ₀, hφ₀, hexp⟩ := exists_angle_of_norm_eq_one hζ1 hdet.2
  have hfam := family_isUnit_and_norm_inverse_le (𝓐 := X →L[ℂ] X)
    {t : ℝ≥0 | 0 < t ∧ (t : ℝ) < δ} (fun t => T t) (w ^ N) hζ1.le (ρ := ρ)
    (M := M * Real.exp (|ω₀| * ((w ^ N).natDegree * δ)))
    (fun t ht i hi => by
      rw [pow_operator]
      refine norm_le_of_le T hM ?_
      push_cast
      exact mul_le_mul (Nat.cast_le.2 hi.le) ht.2.le t.2 (Nat.cast_nonneg _))
    (fun t ht => by rw [map_pow]; exact hρ t ht.1 ht.2)
    (by rw [eval_pow, norm_pow]; exact hζρ)
  obtain ⟨K, hKb⟩ : ∃ K : ℝ, ∀ t ∈ {t : ℝ≥0 | 0 < t ∧ (t : ℝ) < δ},
      IsUnit (algebraMap ℂ (X →L[ℂ] X) ζ - T t) ∧
      ‖Ring.inverse (algebraMap ℂ (X →L[ℂ] X) ζ - T t)‖ ≤ K := ⟨_, hfam⟩
  rw [Algebra.algebraMap_eq_smul_one, ← hexp] at hKb
  exact local_onePoint_shifted_sectorial T hM hφ₀ hδ (fun t h1 h2 => (hKb t ⟨h1, h2⟩).1)
    (fun t h1 h2 => (hKb t ⟨h1, h2⟩).2) hω

end BeurlingKatoRevisited.DefectSufficiency

