/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Two-point Cauchy estimates and necessity without a regularizing factor

Fix an angle `0 < ψ < π / 2`.

## Scalar part

* `closedSector ψ = {s : |Im s| ≤ tan ψ · Re s}`, which equals `{s : |arg s| ≤ ψ}`
  (`mem_closedSector_iff_abs_arg_le`).
* `sectorExpImage ψ = K_ψ = {e^{-s} : s ∈ closedSector ψ} ∪ {0}`. We prove that `K_ψ` lies in the
  closed unit disc, that it is compact (as the image of a rectangle under
  `(ρ, θ) ↦ ρ^{1 + iθ}`), and that `K_ψ \ {1}` lies in the open unit disc.
* For a polynomial `w`, `discNorm w = ‖w‖_∞ = sup_{|z| = 1} |w(z)|` and
  `sectorSup ψ w = α_ψ(w) = sup_{u ∈ K_ψ} |w(u)|`. If `|w(1)| < ‖w‖_∞` then
  `α_ψ(w) < ‖w‖_∞` (`sectorSup_lt_discNorm`), by compactness and the maximum modulus principle;
  this hypothesis excludes constant polynomials (`ne_C_of_norm_eval_one_lt`).
* The two-point regularizer `H_Q(s) = Q(e^{-s}) - Q(0) - (Q(1) - Q(0)) / (1 + s)` satisfies,
  for `|φ| ≤ ψ`, `x > 0`, `a ≥ sup_{K_ψ} |Q|`, `b ≥ sup_{K_ψ} |Q'|`:
  `|H_Q(x e^{iφ})| ≤ x (b + 2a)` and `|H_Q(x e^{iφ})| ≤ b e^{-x cos ψ} + 2a / x`, hence
  `∫₀^∞ |H_Q(x e^{iφ})| dx / x ≤ b (1 + 1 / cos ψ) + 4a` (`integral_rayDensity_le`).
  For `Q = w^N` one may take `a = α^N`, `b = N L α^{N-1}` with `L = sup_{K_ψ} |w'|`.

## Operator part

Let `E` be a complex Banach space, `R : ℂ → L(E)` continuous on the two rays of `∂Σ_ψ` with
`‖R(λ)‖ ≤ M / |λ|` there, `J ∈ L(E)` with `‖J‖ ≤ M₀`, and `T : ℝ → L(E)`. The contour integral
`(2πi)⁻¹ ∫_{∂Σ_ψ} f(λ) R(λ) dλ` is written as two Bochner integrals over `(0, ∞)`, the boundary
being oriented from `∞ e^{iψ}` through `0` to `∞ e^{-iψ}` (`sectorBoundaryIntegral`).

The hypothesis `hrep` of the operator theorems is the representation
`T(m t) - J = (2πi)⁻¹ ∫_{∂Σ_ψ} (e^{-m t λ} - 1 / (1 + t λ)) R(λ) dλ` for all `m ≥ 1`. For a
sectorial operator `A` of angle `< ψ`, `T(t) = e^{-tA}`, `J = (I + tA)⁻¹` and
`R(λ) = (λ - A)⁻¹`, this is the standard Dunford–Cauchy formula for sectorial operators
(M. Haase, *The Functional Calculus for Sectorial Operators*, 2006); it is taken as an abstract hypothesis in this file and proved unconditionally for sectorial
`C₀`-semigroups in `BeurlingKatoRevisited.DunfordTwoPointBridge.sectorial_twoPoint_cauchy_rep`.
Everything else is proved:

* `polyOfFamily_eq`: `P(T)(t) = P(0) + (P(1) - P(0)) J + (2πi)⁻¹ ∫_{∂Σ_ψ} H_P(tλ) R(λ) dλ`,
  where `P(T)(t) = Σ_m p_m T(m t)` with `T(0)` read as the identity.
* `norm_polyOfFamily_pow_le`: `‖(w^N)(T)(t)‖ ≤ (1 + 2M₀) α^N +
  (M / π) [N L α^{N-1} (1 + 1 / cos ψ) + 4 α^N]` for all `t > 0` (the version with
  `1 + 1 / cos² ψ` is `norm_polyOfFamily_pow_le'`).
* `exists_geometric_bound`, `eventually_sup_root_lt_discNorm`: if `|w(1)| < ‖w‖_∞`, then
  `sup_{t>0} ‖(w^N)(T)(t)‖ ≤ C η^N` with `η < ‖w‖_∞`, and
  `(sup_{t>0} ‖(w^N)(T)(t)‖)^{1/N} < ‖w‖_∞` for all large `N`.
* Small times: `tendsto_norm_aeval_pow_sub_aeval_pow` shows
  `‖w(S(t))^N - w(e^{-ωt} S(t))^N‖ → 0` as `t → 0⁺` when `S` is bounded near `0`, and
  `eventually_norm_aeval_pow_le` gives `limsup_{t → 0⁺} ‖w(S(t))^N‖ ≤ C η^N` when
  `T(t) = e^{-ωt} S(t)` satisfies the semigroup law and the representation hypothesis.
-/

namespace BeurlingKatoRevisited.TwoPointCauchyNecessity

noncomputable section

open Complex Polynomial Set MeasureTheory Filter Topology Metric

/-! ## The closed sector and its exponential image -/

/-- The closed sector `{s : |Im s| ≤ tan ψ · Re s}`. For `0 < ψ < Real.pi / 2` it coincides with
`{s : |arg s| ≤ ψ}`, see `mem_closedSector_iff_abs_arg_le`. -/
def closedSector (ψ : ℝ) : Set ℂ := {s | |s.im| ≤ Real.tan ψ * s.re}

/-- The set `K_ψ = {exp (-s) : s ∈ closedSector ψ} ∪ {0}`. -/
def sectorExpImage (ψ : ℝ) : Set ℂ := (fun s => exp (-s)) '' closedSector ψ ∪ {0}

variable {ψ : ℝ}

lemma tan_pos_of_mem (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) : 0 < Real.tan ψ :=
  Real.tan_pos_of_pos_of_lt_pi_div_two hψ0 hψ

/-- Points of the closed sector have nonnegative real part. -/
lemma re_nonneg_of_mem_closedSector (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) {s : ℂ}
    (hs : s ∈ closedSector ψ) : 0 ≤ s.re := by
  have ht := tan_pos_of_mem hψ0 hψ
  have h1 : 0 ≤ Real.tan ψ * s.re := (abs_nonneg _).trans hs
  exact nonneg_of_mul_nonneg_right (by linarith) ht

lemma zero_mem_closedSector : (0 : ℂ) ∈ closedSector ψ := by
  simp [closedSector]

/-- The closed sector is a cone. -/
lemma smul_mem_closedSector {s : ℂ} (hs : s ∈ closedSector ψ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (τ : ℂ) * s ∈ closedSector ψ := by
  simp only [closedSector, mem_ofPred_eq, re_ofReal_mul, im_ofReal_mul, abs_mul,
    abs_of_nonneg hτ] at hs ⊢
  nlinarith

/-- The closed sector is stable under adding nonnegative reals. -/
lemma add_ofReal_mem_closedSector (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) {s : ℂ}
    (hs : s ∈ closedSector ψ) {c : ℝ} (hc : 0 ≤ c) : s + c ∈ closedSector ψ := by
  have ht := tan_pos_of_mem hψ0 hψ
  simp only [closedSector, mem_ofPred_eq, add_re, ofReal_re, add_im, ofReal_im,
    add_zero] at hs ⊢
  nlinarith

/-- The closed sector is convex. -/
lemma convex_closedSector : Convex ℝ (closedSector ψ) := by
  intro x hx y hy a b ha hb _
  simp only [closedSector, mem_ofPred_eq, add_re, add_im, smul_re, smul_im, smul_eq_mul] at hx hy ⊢
  calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
    _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (Real.tan ψ * x.re) + b * (Real.tan ψ * y.re) := by gcongr
    _ = Real.tan ψ * (a * x.re + b * y.re) := by ring

lemma exp_neg_mem_sectorExpImage {s : ℂ} (hs : s ∈ closedSector ψ) :
    exp (-s) ∈ sectorExpImage ψ :=
  Or.inl ⟨s, hs, rfl⟩

lemma zero_mem_sectorExpImage : (0 : ℂ) ∈ sectorExpImage ψ := Or.inr rfl

lemma one_mem_sectorExpImage : (1 : ℂ) ∈ sectorExpImage ψ :=
  Or.inl ⟨0, zero_mem_closedSector, by simp⟩

/-- `K_ψ` is a subset of the closed unit disc. -/
lemma sectorExpImage_subset_closedBall (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) :
    sectorExpImage ψ ⊆ closedBall (0 : ℂ) 1 := by
  rintro u (⟨s, hs, rfl⟩ | hu)
  · have := re_nonneg_of_mem_closedSector hψ0 hψ hs
    simp only [mem_closedBall, dist_zero_right, norm_exp, neg_re]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · rw [mem_singleton_iff.mp hu]; simp

/-- `K_ψ \ {1}` is a subset of the open unit disc. -/
lemma norm_lt_one_of_mem_sectorExpImage (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) {u : ℂ}
    (hu : u ∈ sectorExpImage ψ) (h1 : u ≠ 1) : ‖u‖ < 1 := by
  rcases hu with ⟨s, hs, rfl⟩ | hu
  · have hre := re_nonneg_of_mem_closedSector hψ0 hψ hs
    rw [norm_exp, neg_re, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]
    rcases hre.lt_or_eq with h | h
    · exact h
    · exfalso
      have him : s.im = 0 := by
        have : |s.im| ≤ 0 := by have := hs; simp only [closedSector, mem_ofPred_eq] at this;
                                rw [← h] at this; simpa using this
        exact abs_nonpos_iff.mp this
      have : s = 0 := Complex.ext h.symm him
      exact h1 (by simp [this])
  · rw [mem_singleton_iff.mp hu]; simp

/-- Parametrisation of `K_ψ` as a continuous image of a compact rectangle. -/
lemma sectorExpImage_eq_image (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) :
    sectorExpImage ψ = (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (1 + (p.2 : ℂ) * I)) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.tan ψ) (Real.tan ψ)) := by
  have ht := tan_pos_of_mem hψ0 hψ
  ext u
  constructor
  · rintro (⟨s, hs, rfl⟩ | hu)
    · have hre := re_nonneg_of_mem_closedSector hψ0 hψ hs
      rcases hre.lt_or_eq with h | h
      · refine ⟨(Real.exp (-s.re), s.im / s.re), ⟨⟨(Real.exp_pos _).le, ?_⟩, ?_⟩, ?_⟩
        · exact Real.exp_le_one_iff.mpr (by linarith)
        · have hs' : |s.im| ≤ Real.tan ψ * s.re := hs
          rw [mem_Icc, ← abs_le, abs_div, abs_of_pos h, div_le_iff₀ h]
          exact hs'
        · simp only
          have hne : ((Real.exp (-s.re) : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast (Real.exp_pos _).ne'
          rw [cpow_def_of_ne_zero hne, ← ofReal_log (Real.exp_pos _).le, Real.log_exp]
          congr 1
          apply Complex.ext <;> simp
          field_simp
      · have him : s.im = 0 := by
          have : |s.im| ≤ 0 := by have := hs; simp only [closedSector, mem_ofPred_eq] at this;
                                  rw [← h] at this; simpa using this
          exact abs_nonpos_iff.mp this
        have : s = 0 := Complex.ext h.symm him
        refine ⟨(1, 0), ⟨⟨zero_le_one, le_rfl⟩, ⟨by linarith, ht.le⟩⟩, ?_⟩
        simp [this]
    · rw [mem_singleton_iff.mp hu]
      refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, ht.le⟩⟩, ?_⟩
      simp
  · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρ0, hρ1⟩, hθ⟩, rfl⟩
    simp only
    rcases hρ0.lt_or_eq with h | h
    · left
      refine ⟨-(Real.log ρ : ℂ) * (1 + θ * I), ?_, ?_⟩
      · have hl : Real.log ρ ≤ 0 := Real.log_nonpos h.le hρ1
        have hθ' : |θ| ≤ Real.tan ψ := abs_le.mpr hθ
        simp only [closedSector, mem_ofPred_eq]
        simp only [neg_mul, neg_re, mul_re, ofReal_re, add_re, one_re, mul_im, ofReal_im,
          I_re, mul_zero, I_im, mul_one, sub_zero, add_im, one_im, zero_add, zero_mul,
          neg_im, add_zero, abs_neg, abs_mul]
        rw [abs_of_nonpos hl]
        nlinarith [abs_nonneg θ]
      · have hne : ((ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
        simp only [neg_mul, neg_neg]
        rw [cpow_def_of_ne_zero hne, ← ofReal_log h.le]
    · right
      rcases h.symm with rfl
      simp only [ofReal_zero, mem_singleton_iff]
      apply zero_cpow
      intro h0
      have := congrArg Complex.re h0
      simp at this

/-- `K_ψ` is compact. -/
lemma isCompact_sectorExpImage (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) :
    IsCompact (sectorExpImage ψ) := by
  rw [sectorExpImage_eq_image hψ0 hψ]
  refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
  intro p hp
  apply ContinuousAt.continuousWithinAt
  have h1 : ContinuousAt (fun p : ℝ × ℝ => ((p.1 : ℂ), 1 + (p.2 : ℂ) * I)) p := by fun_prop
  refine ContinuousAt.comp (f := fun p : ℝ × ℝ => ((p.1 : ℂ), 1 + (p.2 : ℂ) * I))
    (g := fun x : ℂ × ℂ => x.1 ^ x.2) ?_ h1
  apply continuousAt_cpow_of_re_pos
  · left; simpa using hp.1.1
  · simp

/-- Segments from `0` to a point of `K_ψ` stay in `K_ψ`. -/
lemma segment_zero_subset_sectorExpImage (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) {u : ℂ}
    (hu : u ∈ sectorExpImage ψ) : segment ℝ 0 u ⊆ sectorExpImage ψ := by
  intro z hz
  rw [segment_eq_image] at hz
  rcases hz with ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩
  simp only [smul_zero, zero_add]
  rcases hu with ⟨s, hs, rfl⟩ | hu
  · rcases hτ0.lt_or_eq with h | h
    · left
      refine ⟨s + ((-Real.log τ : ℝ) : ℂ), add_ofReal_mem_closedSector hψ0 hψ hs ?_, ?_⟩
      · have := Real.log_nonpos h.le hτ1; linarith
      · simp only [neg_add, ofReal_neg, neg_neg, exp_add, Complex.real_smul]
        rw [ofReal_log h.le, exp_log (by exact_mod_cast h.ne')]
        ring
    · right; simp [← h]
  · right; simp [mem_singleton_iff.mp hu]

/-! ## Strict separation `α_ψ(w) < ‖w‖_∞` -/

/-- The supremum norm `‖w‖_∞ = sup_{|z| = 1} |w(z)|` of a polynomial on the unit circle. -/
def discNorm (w : ℂ[X]) : ℝ := sSup ((fun z => ‖w.eval z‖) '' sphere (0 : ℂ) 1)

/-- The quantity `α_ψ(w) = sup_{u ∈ K_ψ} |w(u)|`. -/
def sectorSup (ψ : ℝ) (w : ℂ[X]) : ℝ := sSup ((fun u => ‖w.eval u‖) '' sectorExpImage ψ)

lemma norm_eval_le_discNorm_of_mem_sphere (w : ℂ[X]) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖w.eval z‖ ≤ discNorm w :=
  le_csSup ((isCompact_sphere (0 : ℂ) 1).bddAbove_image w.continuous.norm.continuousOn)
    (mem_image_of_mem _ hz)

/-- Maximum modulus principle: `|w(z)| ≤ ‖w‖_∞` on the closed unit disc. -/
lemma norm_eval_le_discNorm (w : ℂ[X]) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖w.eval z‖ ≤ discNorm w := by
  have hd : DiffContOnCl ℂ (fun z => w.eval z) (ball (0 : ℂ) 1) :=
    w.differentiable.diffContOnCl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_ ?_
  · intro z hz
    rw [frontier_ball _ one_ne_zero] at hz
    exact norm_eval_le_discNorm_of_mem_sphere w hz
  · rwa [closure_ball _ one_ne_zero]

/-- For a constant polynomial `‖C c‖_∞ = |c|`. -/
lemma discNorm_C (c : ℂ) : discNorm (C c) = ‖c‖ := by
  simp only [discNorm, eval_C]
  rw [Set.Nonempty.image_const ⟨1, by simp⟩, csSup_singleton]

/-- The hypothesis `|w(1)| < ‖w‖_∞` excludes constant polynomials. -/
lemma ne_C_of_norm_eval_one_lt (w : ℂ[X]) (h : ‖w.eval 1‖ < discNorm w) (c : ℂ) :
    w ≠ C c := by
  rintro rfl
  rw [discNorm_C, eval_C] at h
  exact lt_irrefl _ h

/-- The hypothesis `|w(1)| < ‖w‖_∞` forces `w` to have positive degree. -/
lemma natDegree_pos_of_norm_eval_one_lt (w : ℂ[X]) (h : ‖w.eval 1‖ < discNorm w) :
    0 < w.natDegree := by
  by_contra h0
  push Not at h0
  exact ne_C_of_norm_eval_one_lt w h _ (eq_C_of_natDegree_le_zero h0)

/-- Strict maximum modulus: if `|w(1)| < ‖w‖_∞`, then `|w(u)| < ‖w‖_∞` on the open disc. -/
lemma norm_eval_lt_discNorm (w : ℂ[X]) (h : ‖w.eval 1‖ < discNorm w) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) : ‖w.eval u‖ < discNorm w := by
  by_contra hcon
  push Not at hcon
  have hmax : IsMaxOn (norm ∘ fun z => w.eval z) (ball (0 : ℂ) 1) u := by
    refine isMaxOn_iff.mpr fun z hz => ?_
    exact (norm_eval_le_discNorm w (ball_subset_closedBall hz)).trans hcon
  have heq := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball w.differentiable.diffContOnCl hu hmax
  have h1 : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; simp
  have h2 := heq h1
  simp only [Function.comp_apply, Function.const_apply] at h2
  linarith

/-- Every value of `|w|` on `K_ψ` is bounded by `α_ψ(w)`. -/
lemma norm_eval_le_sectorSup (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) (w : ℂ[X]) {u : ℂ}
    (hu : u ∈ sectorExpImage ψ) : ‖w.eval u‖ ≤ sectorSup ψ w :=
  le_csSup ((isCompact_sectorExpImage hψ0 hψ).bddAbove_image w.continuous.norm.continuousOn)
    (mem_image_of_mem _ hu)

/-- `|w(1)| ≤ α_ψ(w)`. -/
lemma norm_eval_one_le_sectorSup (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) (w : ℂ[X]) :
    ‖w.eval 1‖ ≤ sectorSup ψ w :=
  norm_eval_le_sectorSup hψ0 hψ w one_mem_sectorExpImage

/-- `|w(0)| ≤ α_ψ(w)`. -/
lemma norm_eval_zero_le_sectorSup (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) (w : ℂ[X]) :
    ‖w.eval 0‖ ≤ sectorSup ψ w :=
  norm_eval_le_sectorSup hψ0 hψ w zero_mem_sectorExpImage

lemma sectorSup_nonneg (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) (w : ℂ[X]) :
    0 ≤ sectorSup ψ w :=
  (norm_nonneg _).trans (norm_eval_zero_le_sectorSup hψ0 hψ w)

/-- The supremum defining `α_ψ(w)` is a maximum over `K_ψ`. -/
lemma exists_eq_sectorSup (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) (w : ℂ[X]) :
    ∃ u ∈ sectorExpImage ψ, ‖w.eval u‖ = sectorSup ψ w := by
  rcases (isCompact_sectorExpImage hψ0 hψ).exists_isMaxOn
    ⟨0, zero_mem_sectorExpImage⟩ w.continuous.norm.continuousOn with ⟨u, hu, hmax⟩
  refine ⟨u, hu, le_antisymm (norm_eval_le_sectorSup hψ0 hψ w hu) ?_⟩
  exact csSup_le ⟨_, mem_image_of_mem _ hu⟩ (by
    rintro _ ⟨v, hv, rfl⟩; exact isMaxOn_iff.mp hmax v hv)

/-- **Strict separation.** If `|w(1)| < ‖w‖_∞`, then `α_ψ(w) < ‖w‖_∞`. -/
theorem sectorSup_lt_discNorm (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) (w : ℂ[X])
    (h : ‖w.eval 1‖ < discNorm w) : sectorSup ψ w < discNorm w := by
  rw [sectorSup, (isCompact_sectorExpImage hψ0 hψ).sSup_lt_iff_of_continuous
    ⟨0, zero_mem_sectorExpImage⟩ w.continuous.norm.continuousOn]
  intro u hu
  by_cases h1 : u = 1
  · subst h1; exact h
  · refine norm_eval_lt_discNorm w h ?_
    simpa using norm_lt_one_of_mem_sectorExpImage hψ0 hψ hu h1

/-! ## The two-point regularizer -/

/-- The two-point regularizer `H_Q(s) = Q(e^{-s}) - Q(0) - (Q(1) - Q(0)) / (1 + s)`. -/
def twoPointRegularizer (Q : ℂ[X]) (s : ℂ) : ℂ :=
  Q.eval (exp (-s)) - Q.eval 0 - (Q.eval 1 - Q.eval 0) / (1 + s)

/-- `|1 + s| ≥ 1` when `Re s ≥ 0`. -/
lemma one_le_norm_one_add {s : ℂ} (hs : 0 ≤ s.re) : 1 ≤ ‖1 + s‖ :=
  calc (1 : ℝ) ≤ (1 + s).re := by simp; linarith
    _ ≤ ‖1 + s‖ := re_le_norm _

/-- `|1 + s| ≥ |s|` when `Re s ≥ 0`. -/
lemma norm_le_norm_one_add {s : ℂ} (hs : 0 ≤ s.re) : ‖s‖ ≤ ‖1 + s‖ := by
  have h : ‖s‖ ^ 2 ≤ ‖1 + s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add]
    nlinarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h

/-- Points of the ray `x e^{iφ}`, `|φ| ≤ ψ`, lie in the closed sector. -/
lemma ofReal_mul_exp_mem_closedSector (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) {φ : ℝ}
    (hφ : |φ| ≤ ψ) {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) * exp (φ * I) ∈ closedSector ψ := by
  refine smul_mem_closedSector ?_ hx
  have hc : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ⟩
  simp only [closedSector, mem_ofPred_eq, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    Real.tan_eq_sin_div_cos]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have hφ' := abs_le.mp hφ
  rcases le_total 0 φ with h | h
  · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith))]
    have : 0 ≤ Real.sin (ψ - φ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub] at this
    linarith
  · rw [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith))]
    have : 0 ≤ Real.sin (ψ + φ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_add] at this
    linarith

/-- For `0 < ψ < π / 2` the closed sector is `{s : |arg s| ≤ ψ}` (with `arg 0 = 0`). -/
lemma mem_closedSector_iff_abs_arg_le (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) (s : ℂ) :
    s ∈ closedSector ψ ↔ |arg s| ≤ ψ := by
  constructor
  · intro hs
    by_contra hlt
    push Not at hlt
    have hs0 : s ≠ 0 := by
      rintro rfl; simp at hlt; linarith
    have hr : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hc : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ⟩
    have hre : s.re = ‖s‖ * Real.cos (arg s) := (norm_mul_cos_arg s).symm
    have him : s.im = ‖s‖ * Real.sin (arg s) := (norm_mul_sin_arg s).symm
    have habs : |arg s| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith [neg_pi_lt_arg s], arg_le_pi s⟩
    have hsin : |Real.sin (arg s)| = Real.sin |arg s| := by
      rcases le_total 0 (arg s) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (arg_le_pi s))]
      · rw [abs_of_nonpos h, abs_of_nonpos
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (neg_pi_lt_arg s).le), Real.sin_neg]
    have hpos : 0 < Real.sin (|arg s| - ψ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub, ← hsin, Real.cos_abs] at hpos
    have hs' : |s.im| ≤ Real.tan ψ * s.re := hs
    rw [hre, him, abs_mul, abs_of_pos hr, Real.tan_eq_sin_div_cos] at hs'
    have key : ‖s‖ * (|Real.sin (arg s)| * Real.cos ψ - Real.cos (arg s) * Real.sin ψ) ≤ 0 := by
      have := mul_le_mul_of_nonneg_right hs' hc.le
      rw [show Real.sin ψ / Real.cos ψ * (‖s‖ * Real.cos (arg s)) * Real.cos ψ =
        ‖s‖ * Real.cos (arg s) * Real.sin ψ by field_simp] at this
      nlinarith
    nlinarith [mul_pos hr hpos]
  · intro h
    rw [← norm_mul_exp_arg_mul_I s]
    exact ofReal_mul_exp_mem_closedSector hψ0 hψ h (norm_nonneg _)

/-- `|w(e^{-s})| ≤ α_ψ(w)` on the closed sector. -/
lemma norm_eval_exp_neg_le_sectorSup (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) (w : ℂ[X]) {s : ℂ}
    (hs : s ∈ closedSector ψ) : ‖w.eval (exp (-s))‖ ≤ sectorSup ψ w :=
  norm_eval_le_sectorSup hψ0 hψ w (exp_neg_mem_sectorExpImage hs)

/-- The real part of `x e^{iφ}` is at least `x cos ψ` when `|φ| ≤ ψ`. -/
lemma mul_cos_le_re_ray (hψ : ψ < Real.pi / 2) {φ : ℝ} (hφ : |φ| ≤ ψ) {x : ℝ} (hx : 0 ≤ x) :
    x * Real.cos ψ ≤ ((x : ℂ) * exp (φ * I)).re := by
  rw [re_ofReal_mul, exp_ofReal_mul_I_re, ← Real.cos_abs φ]
  gcongr
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hφ

lemma norm_ray (φ : ℝ) {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ) * exp (φ * I)‖ = x := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hx]

variable {Q : ℂ[X]} {a b : ℝ}

/-- Mean value estimate along `[0, s]`: `|Q(e^{-s}) - Q(1)| ≤ b |s|`. -/
lemma norm_eval_exp_sub_eval_one_le (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (hb : ∀ u ∈ sectorExpImage ψ, ‖Q.derivative.eval u‖ ≤ b) {s : ℂ}
    (hs : s ∈ closedSector ψ) : ‖Q.eval (exp (-s)) - Q.eval 1‖ ≤ b * ‖s‖ := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 zero_mem_sectorExpImage)
  have hderiv : ∀ z : ℂ, HasDerivAt (fun z => Q.eval (exp (-z)))
      (Q.derivative.eval (exp (-z)) * (exp (-z) * (-1))) z := fun z =>
    HasDerivAt.comp (h₂ := fun u => Q.eval u) z (Q.hasDerivAt _) ((hasDerivAt_neg z).cexp)
  have key := convex_closedSector.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => Q.eval (exp (-z))) (C := b) (fun z _ => (hderiv z).hasDerivWithinAt) ?_
    zero_mem_closedSector hs
  · simpa using key
  · intro z hz
    have hre := re_nonneg_of_mem_closedSector hψ0 hψ hz
    rw [norm_mul, norm_mul, norm_neg, norm_one, mul_one, norm_exp, neg_re]
    calc _ ≤ b * Real.exp (-z.re) :=
          mul_le_mul_of_nonneg_right (hb _ (exp_neg_mem_sectorExpImage hz)) (Real.exp_pos _).le
      _ ≤ b * 1 := by gcongr; exact Real.exp_le_one_iff.mpr (by linarith)
      _ = b := mul_one b

/-- Mean value estimate along `[0, u]` inside `K_ψ`: `|Q(u) - Q(0)| ≤ b |u|`. -/
lemma norm_eval_sub_eval_zero_le (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (hb : ∀ u ∈ sectorExpImage ψ, ‖Q.derivative.eval u‖ ≤ b) {u : ℂ}
    (hu : u ∈ sectorExpImage ψ) : ‖Q.eval u - Q.eval 0‖ ≤ b * ‖u‖ := by
  have key := (convex_segment (0 : ℂ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => Q.eval z) (fun z _ => (Q.hasDerivAt z).hasDerivWithinAt)
    (fun z hz => hb z (segment_zero_subset_sectorExpImage hψ0 hψ hu hz))
    (left_mem_segment ℝ 0 u) (right_mem_segment ℝ 0 u)
  simpa using key

lemma norm_eval_one_sub_eval_zero_le (ha : ∀ u ∈ sectorExpImage ψ, ‖Q.eval u‖ ≤ a) :
    ‖Q.eval 1 - Q.eval 0‖ ≤ 2 * a := by
  have h1 := ha 1 one_mem_sectorExpImage
  have h0 := ha 0 zero_mem_sectorExpImage
  linarith [norm_sub_le (Q.eval 1) (Q.eval 0)]

/-- Small-`x` estimate: `|H_Q(x e^{iφ})| ≤ x (b + 2a)`. -/
lemma norm_twoPointRegularizer_le_small (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (ha : ∀ u ∈ sectorExpImage ψ, ‖Q.eval u‖ ≤ a)
    (hb : ∀ u ∈ sectorExpImage ψ, ‖Q.derivative.eval u‖ ≤ b) {φ : ℝ} (hφ : |φ| ≤ ψ)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖twoPointRegularizer Q ((x : ℂ) * exp (φ * I))‖ ≤ x * (b + 2 * a) := by
  set s : ℂ := (x : ℂ) * exp (φ * I) with hs_def
  have hs := ofReal_mul_exp_mem_closedSector hψ0 hψ hφ hx
  have hre := re_nonneg_of_mem_closedSector hψ0 hψ hs
  have h1 := one_le_norm_one_add hre
  have hne : (1 + s) ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith
  have hns : ‖s‖ = x := norm_ray φ hx
  have hid : twoPointRegularizer Q s =
      (Q.eval (exp (-s)) - Q.eval 1) + (Q.eval 1 - Q.eval 0) * (s / (1 + s)) := by
    unfold twoPointRegularizer; field_simp; ring
  have hA := norm_eval_exp_sub_eval_one_le hψ0 hψ hb hs
  have hB := norm_eval_one_sub_eval_zero_le ha
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 zero_mem_sectorExpImage)
  have hC : ‖s / (1 + s)‖ ≤ x := by
    rw [norm_div, hns, div_le_iff₀ (by linarith)]
    nlinarith
  rw [hid]
  calc _ ≤ ‖Q.eval (exp (-s)) - Q.eval 1‖ + ‖Q.eval 1 - Q.eval 0‖ * ‖s / (1 + s)‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ b * x + 2 * a * x := by
        rw [hns] at hA
        gcongr
    _ = x * (b + 2 * a) := by ring

/-- Large-`x` estimate: `|H_Q(x e^{iφ})| ≤ b e^{-x cos ψ} + 2a / x`. -/
lemma norm_twoPointRegularizer_le_large (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (ha : ∀ u ∈ sectorExpImage ψ, ‖Q.eval u‖ ≤ a)
    (hb : ∀ u ∈ sectorExpImage ψ, ‖Q.derivative.eval u‖ ≤ b) {φ : ℝ} (hφ : |φ| ≤ ψ)
    {x : ℝ} (hx : 0 < x) :
    ‖twoPointRegularizer Q ((x : ℂ) * exp (φ * I))‖ ≤
      b * Real.exp (-(x * Real.cos ψ)) + 2 * a / x := by
  set s : ℂ := (x : ℂ) * exp (φ * I) with hs_def
  have hs := ofReal_mul_exp_mem_closedSector hψ0 hψ hφ hx.le
  have hre := re_nonneg_of_mem_closedSector hψ0 hψ hs
  have h1 : x ≤ ‖1 + s‖ := (norm_ray φ hx.le).symm.le.trans (norm_le_norm_one_add hre)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 zero_mem_sectorExpImage)
  have hA := norm_eval_sub_eval_zero_le hψ0 hψ hb (exp_neg_mem_sectorExpImage hs)
  have hB := norm_eval_one_sub_eval_zero_le ha
  have hexp : ‖exp (-s)‖ ≤ Real.exp (-(x * Real.cos ψ)) := by
    rw [norm_exp, neg_re]
    exact Real.exp_le_exp.mpr (by linarith [mul_cos_le_re_ray hψ hφ hx.le])
  unfold twoPointRegularizer
  calc _ ≤ ‖Q.eval (exp (-s)) - Q.eval 0‖ + ‖(Q.eval 1 - Q.eval 0) / (1 + s)‖ :=
        norm_sub_le _ _
    _ ≤ b * Real.exp (-(x * Real.cos ψ)) + 2 * a / x := by
        gcongr
        · exact hA.trans (by gcongr)
        · rw [norm_div]
          exact div_le_div₀ (by linarith [norm_nonneg (Q.eval 1 - Q.eval 0)]) hB hx h1

/-- Continuity of `x ↦ H_Q(x e^{iφ})` on `[0, ∞)`. -/
lemma continuousOn_twoPointRegularizer_ray (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) (Q : ℂ[X])
    {φ : ℝ} (hφ : |φ| ≤ ψ) :
    ContinuousOn (fun x : ℝ => twoPointRegularizer Q ((x : ℂ) * exp (φ * I))) (Ici 0) := by
  intro x hx
  have hs := ofReal_mul_exp_mem_closedSector hψ0 hψ hφ hx
  have h1 := one_le_norm_one_add (re_nonneg_of_mem_closedSector hψ0 hψ hs)
  have hne : 1 + (x : ℂ) * exp (φ * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith
  apply ContinuousAt.continuousWithinAt
  have hr : Continuous (fun x : ℝ => (x : ℂ) * exp (φ * I)) :=
    continuous_ofReal.mul continuous_const
  have hc1 : Continuous (fun x : ℝ => Q.eval (exp (-((x : ℂ) * exp (φ * I))))) := by
    have h1 : Continuous (fun z : ℂ => Q.eval z) := Q.continuous
    have h2 : Continuous (fun x : ℝ => exp (-((x : ℂ) * exp (φ * I)))) :=
      Complex.continuous_exp.comp hr.neg
    exact h1.comp h2
  have hc2 : ContinuousAt (fun x : ℝ => 1 + (x : ℂ) * exp (φ * I)) x :=
    (continuous_const.add hr).continuousAt
  have := (hc1.continuousAt.sub (continuousAt_const (y := Q.eval 0))).sub
    (ContinuousAt.div (continuousAt_const (y := Q.eval 1 - Q.eval 0)) hc2 hne)
  exact this

/-- The scalar function `x ↦ |H_Q(x e^{iφ})| / x` whose `L¹(0, ∞)` norm is estimated. -/
def rayDensity (Q : ℂ[X]) (φ : ℝ) (x : ℝ) : ℝ :=
  ‖twoPointRegularizer Q ((x : ℂ) * exp (φ * I))‖ / x

lemma rayDensity_nonneg (Q : ℂ[X]) (φ : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rayDensity Q φ x :=
  div_nonneg (norm_nonneg _) hx

lemma continuousOn_rayDensity (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) (Q : ℂ[X]) {φ : ℝ}
    (hφ : |φ| ≤ ψ) : ContinuousOn (rayDensity Q φ) (Ioi 0) :=
  (((continuousOn_twoPointRegularizer_ray hψ0 hψ Q hφ).mono Ioi_subset_Ici_self).norm).div
    continuousOn_id fun _ hx => ne_of_gt hx

lemma rayDensity_le_small (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (ha : ∀ u ∈ sectorExpImage ψ, ‖Q.eval u‖ ≤ a)
    (hb : ∀ u ∈ sectorExpImage ψ, ‖Q.derivative.eval u‖ ≤ b) {φ : ℝ} (hφ : |φ| ≤ ψ)
    {x : ℝ} (hx : 0 < x) : rayDensity Q φ x ≤ b + 2 * a := by
  rw [rayDensity, div_le_iff₀ hx]
  exact (norm_twoPointRegularizer_le_small hψ0 hψ ha hb hφ hx.le).trans_eq (mul_comm _ _)

lemma rayDensity_le_large (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (ha : ∀ u ∈ sectorExpImage ψ, ‖Q.eval u‖ ≤ a)
    (hb : ∀ u ∈ sectorExpImage ψ, ‖Q.derivative.eval u‖ ≤ b) {φ : ℝ} (hφ : |φ| ≤ ψ)
    {x : ℝ} (hx : 0 < x) :
    rayDensity Q φ x ≤ (b / Real.cos ψ + 2 * a) * x ^ (-2 : ℝ) := by
  have hc : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ⟩
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 zero_mem_sectorExpImage)
  have he : Real.exp (-(x * Real.cos ψ)) ≤ 1 / (x * Real.cos ψ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (x * Real.cos ψ)])
  have h1 := norm_twoPointRegularizer_le_large hψ0 hψ ha hb hφ hx
  rw [rayDensity]
  calc _ ≤ (b * (1 / (x * Real.cos ψ)) + 2 * a / x) / x := by
        gcongr
        exact h1.trans (by gcongr)
    _ = (b / Real.cos ψ + 2 * a) * x ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hx.le, Real.rpow_two]
        field_simp

/-- Integrability of `x ↦ |H_Q(x e^{iφ})| / x` on `(0, ∞)`. -/
theorem integrableOn_rayDensity (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (ha : ∀ u ∈ sectorExpImage ψ, ‖Q.eval u‖ ≤ a)
    (hb : ∀ u ∈ sectorExpImage ψ, ‖Q.derivative.eval u‖ ≤ b) {φ : ℝ} (hφ : |φ| ≤ ψ) :
    IntegrableOn (rayDensity Q φ) (Ioi 0) ∧
      ∫ x in Ioi 0, rayDensity Q φ x ≤ b * (1 + 1 / Real.cos ψ) + 4 * a := by
  have hcont := continuousOn_rayDensity hψ0 hψ Q hφ
  have hI1 : IntegrableOn (rayDensity Q φ) (Ioc 0 1) := by
    refine Integrable.mono' (g := fun _ => b + 2 * a) (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
    · exact (hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      rw [Real.norm_of_nonneg (rayDensity_nonneg Q φ hx.1.le)]
      exact rayDensity_le_small hψ0 hψ ha hb hφ hx.1
  have hg : IntegrableOn (fun x : ℝ => (b / Real.cos ψ + 2 * a) * x ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
  have hI2 : IntegrableOn (rayDensity Q φ) (Ioi 1) := by
    refine Integrable.mono' hg ?_ ?_
    · exact (hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
      have hx0 : (0 : ℝ) < x := zero_lt_one.trans hx
      rw [Real.norm_of_nonneg (rayDensity_nonneg Q φ hx0.le)]
      exact rayDensity_le_large hψ0 hψ ha hb hφ hx0
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  refine ⟨hunion ▸ hI1.union hI2, ?_⟩
  rw [← hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hI1 hI2]
  have hJ1 : ∫ x in Ioc (0 : ℝ) 1, rayDensity Q φ x ≤ b + 2 * a := by
    calc _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (b + 2 * a) :=
          setIntegral_mono_on hI1 (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
            fun x hx => rayDensity_le_small hψ0 hψ ha hb hφ hx.1
      _ = b + 2 * a := by simp
  have hJ2 : ∫ x in Ioi (1 : ℝ), rayDensity Q φ x ≤ b / Real.cos ψ + 2 * a := by
    calc _ ≤ ∫ x in Ioi (1 : ℝ), (b / Real.cos ψ + 2 * a) * x ^ (-2 : ℝ) :=
          setIntegral_mono_on hI2 hg measurableSet_Ioi
            fun x hx => rayDensity_le_large hψ0 hψ ha hb hφ (zero_lt_one.trans hx)
      _ = b / Real.cos ψ + 2 * a := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
          norm_num
  have : b / Real.cos ψ = b * (1 / Real.cos ψ) := by ring
  linarith

/-- **Scale-free `L¹(dx/x)` bound of the two-point regularizer** along a ray `|φ| ≤ ψ`:
`∫₀^∞ |H_Q(x e^{iφ})| dx / x ≤ b (1 + 1 / cos ψ) + 4 a`. -/
theorem integral_rayDensity_le (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (ha : ∀ u ∈ sectorExpImage ψ, ‖Q.eval u‖ ≤ a)
    (hb : ∀ u ∈ sectorExpImage ψ, ‖Q.derivative.eval u‖ ≤ b) {φ : ℝ} (hφ : |φ| ≤ ψ) :
    ∫ x in Ioi 0, rayDensity Q φ x ≤ b * (1 + 1 / Real.cos ψ) + 4 * a :=
  (integrableOn_rayDensity hψ0 hψ ha hb hφ).2

/-- Rescaling `x = t r`: integrability of `r ↦ |H_Q(t r e^{iφ})| / r`, with the same integral. -/
lemma rescaled_rayDensity {t : ℝ} (ht : 0 < t) (Q : ℂ[X]) (φ : ℝ) :
    (fun r : ℝ => ‖twoPointRegularizer Q (((t * r : ℝ) : ℂ) * exp (φ * I))‖ / r) =
      fun r => t * rayDensity Q φ (t * r) := by
  ext r
  rcases eq_or_ne r 0 with rfl | hr
  · simp [rayDensity]
  · rw [rayDensity]; field_simp

lemma integrableOn_rescaled_rayDensity {t : ℝ} (ht : 0 < t) (hψ0 : 0 < ψ)
    (hψ : ψ < Real.pi / 2) (ha : ∀ u ∈ sectorExpImage ψ, ‖Q.eval u‖ ≤ a)
    (hb : ∀ u ∈ sectorExpImage ψ, ‖Q.derivative.eval u‖ ≤ b) {φ : ℝ} (hφ : |φ| ≤ ψ) :
    IntegrableOn (fun r : ℝ => ‖twoPointRegularizer Q (((t * r : ℝ) : ℂ) * exp (φ * I))‖ / r)
      (Ioi 0) ∧
    ∫ r in Ioi 0, ‖twoPointRegularizer Q (((t * r : ℝ) : ℂ) * exp (φ * I))‖ / r ≤
      b * (1 + 1 / Real.cos ψ) + 4 * a := by
  rw [rescaled_rayDensity ht]
  rcases integrableOn_rayDensity hψ0 hψ ha hb hφ with ⟨hI, hJ⟩
  refine ⟨?_, ?_⟩
  · refine Integrable.const_mul ?_ t
    have := (integrableOn_Ioi_comp_mul_left_iff (rayDensity Q φ) 0 ht).mpr (by simpa using hI)
    exact this
  · rw [integral_const_mul, integral_comp_mul_left_Ioi _ _ ht, mul_zero, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    exact hJ

/-! ## Scalar algebra for the two-point regularizer -/

/-- The regularizer of the monomial `z ^ m`, `m ≥ 1`, is `e^{-m s} - 1 / (1 + s)`. -/
lemma twoPointRegularizer_X_pow {m : ℕ} (hm : m ≠ 0) (s : ℂ) :
    twoPointRegularizer ((X : ℂ[X]) ^ m) s = exp (-((m : ℂ) * s)) - 1 / (1 + s) := by
  simp [twoPointRegularizer, zero_pow hm, ← exp_nat_mul]

/-- Linearity: `H_P(s) = Σ_{m ≥ 1} p_m (e^{-m s} - 1 / (1 + s))`. -/
lemma sum_coeff_mul_twoPointRegularizer_X_pow (P : ℂ[X]) (s : ℂ) :
    ∑ i ∈ Finset.range P.natDegree,
        P.coeff (i + 1) * (exp (-(((i + 1 : ℕ) : ℂ) * s)) - 1 / (1 + s)) =
      twoPointRegularizer P s := by
  have h1 : P.eval (exp (-s)) = P.coeff 0 +
      ∑ i ∈ Finset.range P.natDegree, P.coeff (i + 1) * exp (-(((i + 1 : ℕ) : ℂ) * s)) := by
    rw [eval_eq_sum_range, Finset.sum_range_succ', add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← exp_nat_mul, mul_neg]
  have h2 : P.eval 1 = P.coeff 0 + ∑ i ∈ Finset.range P.natDegree, P.coeff (i + 1) := by
    rw [eval_eq_sum_range, Finset.sum_range_succ', add_comm]
    simp
  rw [twoPointRegularizer, h1, h2, ← coeff_zero_eq_eval_zero]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, div_eq_mul_one_div (_ + _ - _)]
  ring

/-! ## The operator theorem -/

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The point `r e^{iφ}` of the ray of angle `φ`. -/
def rayPoint (φ r : ℝ) : ℂ := (r : ℂ) * exp (φ * I)

/-- The integral `∫₀^∞ f(r e^{iφ}) R(r e^{iφ}) e^{iφ} dr` of `f(λ) R(λ) dλ` along the ray of
angle `φ`, oriented from `0` to `∞`. -/
def rayIntegral (φ : ℝ) (f : ℂ → ℂ) (R : ℂ → E →L[ℂ] E) : E →L[ℂ] E :=
  ∫ r in Ioi (0 : ℝ), (f (rayPoint φ r) * exp (φ * I)) • R (rayPoint φ r)

/-- The contour integral `(2πi)⁻¹ ∫_{∂Σ_ψ} f(λ) R(λ) dλ`, where `∂Σ_ψ` is oriented from
`∞ e^{iψ}` through `0` to `∞ e^{-iψ}` (positively oriented around the sector `Σ_ψ`). -/
def sectorBoundaryIntegral (ψ : ℝ) (f : ℂ → ℂ) (R : ℂ → E →L[ℂ] E) : E →L[ℂ] E :=
  (2 * Real.pi * I)⁻¹ • (rayIntegral (-ψ) f R - rayIntegral ψ f R)

/-- `P(T)(t) = Σ_m p_m T(m t)` for a polynomial `P = Σ_m p_m z^m`, where the term `m = 0`
uses the identity operator in place of `T(0)`. -/
def polyOfFamily (P : ℂ[X]) (T : ℝ → E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m • (if m = 0 then 1 else T (m * t))

/-- Hypotheses on an operator function `R` along the ray of angle `φ`: continuity in `r > 0`
and the bound `‖R(r e^{iφ})‖ ≤ M / r`. -/
def RayResolventBound (φ M : ℝ) (R : ℂ → E →L[ℂ] E) : Prop :=
  ContinuousOn (fun r : ℝ => R (rayPoint φ r)) (Ioi 0) ∧
    ∀ r : ℝ, 0 < r → ‖R (rayPoint φ r)‖ ≤ M / r

variable {R : ℂ → E →L[ℂ] E} {M : ℝ}

lemma RayResolventBound.nonneg {φ : ℝ} (hR : RayResolventBound φ M R) : 0 ≤ M := by
  have := (norm_nonneg _).trans (hR.2 1 one_pos)
  simpa using this

lemma ofReal_mul_rayPoint (t φ r : ℝ) :
    (t : ℂ) * rayPoint φ r = ((t * r : ℝ) : ℂ) * exp (φ * I) := by
  simp only [rayPoint, ofReal_mul]; ring

/-- Integrability of the operator-valued integrand `H_Q(tλ) R(λ) dλ/dr` along a ray. -/
lemma integrableOn_rayIntegrand (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) {φ : ℝ} (hφ : |φ| ≤ ψ)
    (hR : RayResolventBound φ M R) (ha : ∀ u ∈ sectorExpImage ψ, ‖Q.eval u‖ ≤ a)
    (hb : ∀ u ∈ sectorExpImage ψ, ‖Q.derivative.eval u‖ ≤ b) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r : ℝ => (twoPointRegularizer Q (t * rayPoint φ r) * exp (φ * I)) •
      R (rayPoint φ r)) (Ioi 0) ∧
    ‖rayIntegral φ (fun l => twoPointRegularizer Q (t * l)) R‖ ≤
      M * (b * (1 + 1 / Real.cos ψ) + 4 * a) := by
  rcases integrableOn_rescaled_rayDensity ht hψ0 hψ ha hb hφ with ⟨hI, hJ⟩
  have hM := hR.nonneg
  have hcont : ContinuousOn (fun r : ℝ => (twoPointRegularizer Q (t * rayPoint φ r) *
      exp (φ * I)) • R (rayPoint φ r)) (Ioi 0) := by
    refine ContinuousOn.smul (ContinuousOn.mul (g := fun _ : ℝ => exp (φ * I)) ?_
      continuousOn_const) hR.1
    simp only [ofReal_mul_rayPoint]
    refine ContinuousOn.comp
      (g := fun x : ℝ => twoPointRegularizer Q ((x : ℂ) * exp (φ * I)))
      (f := fun r : ℝ => t * r) (continuousOn_twoPointRegularizer_ray hψ0 hψ Q hφ)
      (continuousOn_const.mul continuousOn_id) fun r hr => ?_
    exact (mul_pos ht hr).le
  have hbound : ∀ r ∈ Ioi (0 : ℝ), ‖(twoPointRegularizer Q (t * rayPoint φ r) * exp (φ * I)) •
      R (rayPoint φ r)‖ ≤
      M * (‖twoPointRegularizer Q (((t * r : ℝ) : ℂ) * exp (φ * I))‖ / r) := by
    intro r hr
    rw [norm_smul, norm_mul, norm_exp_ofReal_mul_I, mul_one, ofReal_mul_rayPoint]
    calc _ ≤ ‖twoPointRegularizer Q (((t * r : ℝ) : ℂ) * exp (φ * I))‖ * (M / r) :=
          mul_le_mul_of_nonneg_left (hR.2 r hr) (norm_nonneg _)
      _ = _ := by ring
  have hint : IntegrableOn (fun r : ℝ => (twoPointRegularizer Q (t * rayPoint φ r) *
      exp (φ * I)) • R (rayPoint φ r)) (Ioi 0) := by
    refine Integrable.mono' (hI.const_mul M) (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound)
  refine ⟨hint, ?_⟩
  rw [rayIntegral]
  calc _ ≤ ∫ r in Ioi (0 : ℝ),
        M * (‖twoPointRegularizer Q (((t * r : ℝ) : ℂ) * exp (φ * I))‖ / r) :=
        norm_integral_le_of_norm_le (hI.const_mul M)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound))
    _ = M * ∫ r in Ioi (0 : ℝ),
        ‖twoPointRegularizer Q (((t * r : ℝ) : ℂ) * exp (φ * I))‖ / r := integral_const_mul _ _
    _ ≤ M * (b * (1 + 1 / Real.cos ψ) + 4 * a) := mul_le_mul_of_nonneg_left hJ hM

/-- Integrability along a ray for an arbitrary polynomial `Q` (using the bounds
`α_ψ(Q)` and `α_ψ(Q')`). -/
lemma integrableOn_rayIntegrand' (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) {φ : ℝ} (hφ : |φ| ≤ ψ)
    (hR : RayResolventBound φ M R) (Q : ℂ[X]) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r : ℝ => (twoPointRegularizer Q (t * rayPoint φ r) * exp (φ * I)) •
      R (rayPoint φ r)) (Ioi 0) :=
  (integrableOn_rayIntegrand hψ0 hψ hφ hR (fun _ hu => norm_eval_le_sectorSup hψ0 hψ Q hu)
    (fun _ hu => norm_eval_le_sectorSup hψ0 hψ Q.derivative hu) ht).1

/-- Linearity of the ray integral over finite sums. -/
lemma rayIntegral_finset_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (f : ι → ℂ → ℂ) (φ : ℝ)
    (hf : ∀ i ∈ S, IntegrableOn (fun r : ℝ => (f i (rayPoint φ r) * exp (φ * I)) •
      R (rayPoint φ r)) (Ioi 0)) :
    rayIntegral φ (fun l => ∑ i ∈ S, c i * f i l) R = ∑ i ∈ S, c i • rayIntegral φ (f i) R := by
  unfold rayIntegral
  have : ∀ r : ℝ, ((∑ i ∈ S, c i * f i (rayPoint φ r)) * exp (φ * I)) • R (rayPoint φ r) =
      ∑ i ∈ S, c i • ((f i (rayPoint φ r) * exp (φ * I)) • R (rayPoint φ r)) := by
    intro r
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_assoc]
  simp_rw [this]
  rw [integral_finsetSum S
    (f := fun i r => c i • ((f i (rayPoint φ r) * exp (φ * I)) • R (rayPoint φ r)))
    fun i hi => (hf i hi).smul (c i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul]

/-- Linearity of the sector-boundary integral over finite sums. -/
lemma sectorBoundaryIntegral_finset_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (f : ι → ℂ → ℂ)
    (hf : ∀ φ ∈ ({ψ, -ψ} : Set ℝ), ∀ i ∈ S, IntegrableOn (fun r : ℝ =>
      (f i (rayPoint φ r) * exp (φ * I)) • R (rayPoint φ r)) (Ioi 0)) :
    sectorBoundaryIntegral ψ (fun l => ∑ i ∈ S, c i * f i l) R =
      ∑ i ∈ S, c i • sectorBoundaryIntegral ψ (f i) R := by
  unfold sectorBoundaryIntegral
  rw [rayIntegral_finset_sum S c f (-ψ) (hf (-ψ) (by simp)),
    rayIntegral_finset_sum S c f ψ (hf ψ (by simp)), ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_sub, smul_comm]

variable {T : ℝ → E →L[ℂ] E} {J : E →L[ℂ] E} {t : ℝ}

/-- **Two-point representation of `P(T)`.** If, for every `m ≥ 1`,
`T(m t) - J = (2πi)⁻¹ ∫_{∂Σ_ψ} (e^{-m t λ} - 1 / (1 + t λ)) R(λ) dλ`, then
`P(T)(t) = P(0) + (P(1) - P(0)) J + (2πi)⁻¹ ∫_{∂Σ_ψ} H_P(t λ) R(λ) dλ`. -/
theorem polyOfFamily_eq (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    (hRp : RayResolventBound ψ M R) (hRm : RayResolventBound (-ψ) M R) (ht : 0 < t)
    (hrep : ∀ m : ℕ, 1 ≤ m → T (m * t) - J =
      sectorBoundaryIntegral ψ (fun l => exp (-((m : ℂ) * t * l)) - 1 / (1 + t * l)) R)
    (P : ℂ[X]) :
    polyOfFamily P T t = P.eval 0 • (1 : E →L[ℂ] E) + (P.eval 1 - P.eval 0) • J +
      sectorBoundaryIntegral ψ (fun l => twoPointRegularizer P (t * l)) R := by
  have hT : ∀ i : ℕ, T (((i + 1 : ℕ) : ℝ) * t) = J + sectorBoundaryIntegral ψ
      (fun l => twoPointRegularizer ((X : ℂ[X]) ^ (i + 1)) (t * l)) R := by
    intro i
    rw [eq_add_of_sub_eq' (hrep (i + 1) (Nat.le_add_left 1 i))]
    congr 2
    funext l
    rw [twoPointRegularizer_X_pow (Nat.succ_ne_zero i), mul_assoc]
  have hint : ∀ φ ∈ ({ψ, -ψ} : Set ℝ), ∀ i ∈ Finset.range P.natDegree,
      IntegrableOn (fun r : ℝ => (twoPointRegularizer ((X : ℂ[X]) ^ (i + 1))
        (t * rayPoint φ r) * exp (φ * I)) • R (rayPoint φ r)) (Ioi 0) := by
    intro φ hφ i _
    rcases hφ with rfl | hφ
    · exact integrableOn_rayIntegrand' hψ0 hψ (by rw [abs_of_pos hψ0]) hRp _ ht
    · rw [mem_singleton_iff] at hφ; subst hφ
      exact integrableOn_rayIntegrand' hψ0 hψ (by rw [abs_neg, abs_of_pos hψ0]) hRm _ ht
  have hsum := sectorBoundaryIntegral_finset_sum (Finset.range P.natDegree)
    (fun i => P.coeff (i + 1))
    (fun i l => twoPointRegularizer ((X : ℂ[X]) ^ (i + 1)) (t * l)) hint
  have hfun : (fun l => ∑ i ∈ Finset.range P.natDegree,
      P.coeff (i + 1) * twoPointRegularizer ((X : ℂ[X]) ^ (i + 1)) (t * l)) =
      fun l => twoPointRegularizer P (t * l) := by
    funext l
    rw [← sum_coeff_mul_twoPointRegularizer_X_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [twoPointRegularizer_X_pow (Nat.succ_ne_zero i)]
  rw [hfun] at hsum
  have h1 : P.eval 1 - P.eval 0 = ∑ i ∈ Finset.range P.natDegree, P.coeff (i + 1) := by
    rw [eval_eq_sum_range, Finset.sum_range_succ', ← coeff_zero_eq_eval_zero]
    simp
  unfold polyOfFamily
  rw [Finset.sum_range_succ', hsum, h1, Finset.sum_smul, ← coeff_zero_eq_eval_zero]
  simp only [Nat.add_one_ne_zero, ite_false, ite_true, hT, smul_add, Finset.sum_add_distrib]
  abel

/-- Polynomial bounds for `w ^ N` on `K_ψ` in terms of `α_ψ(w)`. -/
lemma norm_eval_pow_le (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) (w : ℂ[X]) (N : ℕ) {u : ℂ}
    (hu : u ∈ sectorExpImage ψ) : ‖(w ^ N).eval u‖ ≤ sectorSup ψ w ^ N := by
  rw [eval_pow, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_eval_le_sectorSup hψ0 hψ w hu) N

/-- Derivative bound for `w ^ N` on `K_ψ`: `|(w^N)'(u)| ≤ N α^{N-1} L`, `L = sup_{K_ψ} |w'|`. -/
lemma norm_eval_derivative_pow_le (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2) (w : ℂ[X]) (N : ℕ)
    {u : ℂ} (hu : u ∈ sectorExpImage ψ) :
    ‖(w ^ N).derivative.eval u‖ ≤
      N * sectorSup ψ w.derivative * sectorSup ψ w ^ (N - 1) := by
  rw [derivative_pow, eval_mul, eval_mul, eval_C, eval_pow, norm_mul, norm_mul, norm_pow,
    Complex.norm_natCast]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_eval_le_sectorSup hψ0 hψ w hu) (N - 1)
  have h2 := norm_eval_le_sectorSup hψ0 hψ w.derivative hu
  have h3 := sectorSup_nonneg hψ0 hψ w
  calc _ ≤ (N : ℝ) * sectorSup ψ w ^ (N - 1) * sectorSup ψ w.derivative := by gcongr
    _ = _ := by ring

/-- **Operator estimate.** Under the two-point Dunford–Cauchy representation hypothesis,
for every polynomial `w`, every `N` and `t > 0`,
`‖(w^N)(T)(t)‖ ≤ (1 + 2 M₀) α^N + (M_ψ / π) [N L α^{N-1} (1 + 1 / cos ψ) + 4 α^N]`,
with `α = α_ψ(w)` and `L = sup_{K_ψ} |w'|`. -/
theorem norm_polyOfFamily_pow_le [CompleteSpace E] (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    {M₀ : ℝ} (hRp : RayResolventBound ψ M R) (hRm : RayResolventBound (-ψ) M R)
    (hJ : ‖J‖ ≤ M₀) (ht : 0 < t)
    (hrep : ∀ m : ℕ, 1 ≤ m → T (m * t) - J =
      sectorBoundaryIntegral ψ (fun l => exp (-((m : ℂ) * t * l)) - 1 / (1 + t * l)) R)
    (w : ℂ[X]) (N : ℕ) :
    ‖polyOfFamily (w ^ N) T t‖ ≤ (1 + 2 * M₀) * sectorSup ψ w ^ N +
      M / Real.pi * (N * sectorSup ψ w.derivative * sectorSup ψ w ^ (N - 1) *
        (1 + 1 / Real.cos ψ) + 4 * sectorSup ψ w ^ N) := by
  set α := sectorSup ψ w
  set B := (N : ℝ) * sectorSup ψ w.derivative * α ^ (N - 1)
  have ha : ∀ u ∈ sectorExpImage ψ, ‖(w ^ N).eval u‖ ≤ α ^ N :=
    fun u hu => norm_eval_pow_le hψ0 hψ w N hu
  have hb : ∀ u ∈ sectorExpImage ψ, ‖(w ^ N).derivative.eval u‖ ≤ B :=
    fun u hu => norm_eval_derivative_pow_le hψ0 hψ w N hu
  have hM := hRp.nonneg
  have hpi := Real.pi_pos
  have hrayp := (integrableOn_rayIntegrand hψ0 hψ (by rw [abs_of_pos hψ0]) hRp ha hb ht).2
  have haym := (integrableOn_rayIntegrand hψ0 hψ (by rw [abs_neg, abs_of_pos hψ0]) hRm
    ha hb ht).2
  have hA : ‖(w ^ N).eval 0 • (1 : E →L[ℂ] E)‖ ≤ α ^ N := by
    rw [norm_smul]
    calc _ ≤ α ^ N * 1 := mul_le_mul (ha 0 zero_mem_sectorExpImage)
          ContinuousLinearMap.norm_id_le (norm_nonneg _) (pow_nonneg (sectorSup_nonneg hψ0 hψ w) N)
      _ = α ^ N := mul_one _
  have hB : ‖((w ^ N).eval 1 - (w ^ N).eval 0) • J‖ ≤ 2 * α ^ N * M₀ := by
    rw [norm_smul]
    exact mul_le_mul (norm_eval_one_sub_eval_zero_le ha) hJ (norm_nonneg _)
      (by linarith [pow_nonneg (sectorSup_nonneg hψ0 hψ w) N])
  have hC : ‖sectorBoundaryIntegral ψ (fun l => twoPointRegularizer (w ^ N) (t * l)) R‖ ≤
      M / Real.pi * (B * (1 + 1 / Real.cos ψ) + 4 * α ^ N) := by
    rw [sectorBoundaryIntegral, norm_smul]
    have hn : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat, norm_real,
        Real.norm_of_nonneg hpi.le]
    rw [hn]
    calc _ ≤ (2 * Real.pi)⁻¹ * (M * (B * (1 + 1 / Real.cos ψ) + 4 * α ^ N) +
          M * (B * (1 + 1 / Real.cos ψ) + 4 * α ^ N)) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add haym hrayp))
            (by positivity)
      _ = _ := by field_simp; ring
  rw [polyOfFamily_eq hψ0 hψ hRp hRm ht hrep]
  calc _ ≤ ‖(w ^ N).eval 0 • (1 : E →L[ℂ] E)‖ + ‖((w ^ N).eval 1 - (w ^ N).eval 0) • J‖ +
        ‖sectorBoundaryIntegral ψ (fun l => twoPointRegularizer (w ^ N) (t * l)) R‖ :=
        norm_add₃_le
    _ ≤ α ^ N + 2 * α ^ N * M₀ + M / Real.pi * (B * (1 + 1 / Real.cos ψ) + 4 * α ^ N) := by
        gcongr
    _ = _ := by ring

/-- The estimate of `norm_polyOfFamily_pow_le` with the weaker constant `1 + 1 / cos² ψ`. -/
theorem norm_polyOfFamily_pow_le' [CompleteSpace E] (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    {M₀ : ℝ} (hRp : RayResolventBound ψ M R) (hRm : RayResolventBound (-ψ) M R)
    (hJ : ‖J‖ ≤ M₀) (ht : 0 < t)
    (hrep : ∀ m : ℕ, 1 ≤ m → T (m * t) - J =
      sectorBoundaryIntegral ψ (fun l => exp (-((m : ℂ) * t * l)) - 1 / (1 + t * l)) R)
    (w : ℂ[X]) (N : ℕ) :
    ‖polyOfFamily (w ^ N) T t‖ ≤ (1 + 2 * M₀) * sectorSup ψ w ^ N +
      M / Real.pi * (N * sectorSup ψ w.derivative * sectorSup ψ w ^ (N - 1) *
        (1 + 1 / Real.cos ψ ^ 2) + 4 * sectorSup ψ w ^ N) := by
  refine (norm_polyOfFamily_pow_le hψ0 hψ hRp hRm hJ ht hrep w N).trans ?_
  have hc : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ⟩
  have hc1 : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
  have hk : 1 / Real.cos ψ ≤ 1 / Real.cos ψ ^ 2 := by
    rw [div_le_div_iff₀ hc (by positivity)]; nlinarith
  have hM := hRp.nonneg
  have h0 : 0 ≤ (N : ℝ) * sectorSup ψ w.derivative * sectorSup ψ w ^ (N - 1) := by
    have := sectorSup_nonneg hψ0 hψ w.derivative
    have := pow_nonneg (sectorSup_nonneg hψ0 hψ w) (N - 1)
    positivity
  gcongr

/-- Elementary inequality `N a^{N-1} ≤ η^N / (η - a)` for `0 ≤ a < η`. -/
lemma nat_mul_pow_pred_le {a η : ℝ} (ha : 0 ≤ a) (haη : a < η) (N : ℕ) :
    (N : ℝ) * a ^ (N - 1) ≤ η ^ N / (η - a) := by
  have hpos : 0 < η - a := sub_pos.mpr haη
  rw [le_div_iff₀ hpos]
  have hgeom := geom_sum₂_mul η a N
  have hterm : ∀ i ∈ Finset.range N, a ^ (N - 1) ≤ η ^ i * a ^ (N - 1 - i) := by
    intro i hi
    have hi' : i ≤ N - 1 := by have := Finset.mem_range.mp hi; omega
    calc a ^ (N - 1) = a ^ i * a ^ (N - 1 - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      _ ≤ η ^ i * a ^ (N - 1 - i) := by
          gcongr
  have hsum : (N : ℝ) * a ^ (N - 1) ≤ ∑ i ∈ Finset.range N, η ^ i * a ^ (N - 1 - i) := by
    have := Finset.sum_le_sum hterm
    simpa using this
  calc (N : ℝ) * a ^ (N - 1) * (η - a) ≤
        (∑ i ∈ Finset.range N, η ^ i * a ^ (N - 1 - i)) * (η - a) :=
        mul_le_mul_of_nonneg_right hsum hpos.le
    _ = η ^ N - a ^ N := hgeom
    _ ≤ η ^ N := by linarith [pow_nonneg ha N]

/-- **Global necessity without regularizing factor.** Under the representation hypothesis for
all `t > 0`, every polynomial `w` with `|w(1)| < ‖w‖_∞` satisfies
`sup_{t > 0} ‖(w^N)(T)(t)‖ ≤ C η^N` for all `N ≥ 1`, with some `0 < η < ‖w‖_∞`. -/
theorem exists_geometric_bound [CompleteSpace E] (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    {M₀ : ℝ} {J : ℝ → E →L[ℂ] E} (hRp : RayResolventBound ψ M R)
    (hRm : RayResolventBound (-ψ) M R) (hJ : ∀ t, 0 < t → ‖J t‖ ≤ M₀)
    (hrep : ∀ t, 0 < t → ∀ m : ℕ, 1 ≤ m → T (m * t) - J t =
      sectorBoundaryIntegral ψ (fun l => exp (-((m : ℂ) * t * l)) - 1 / (1 + t * l)) R)
    (w : ℂ[X]) (hw : ‖w.eval 1‖ < discNorm w) :
    ∃ C η : ℝ, 0 < η ∧ η < discNorm w ∧
      ∀ N : ℕ, ∀ t, 0 < t → ‖polyOfFamily (w ^ N) T t‖ ≤ C * η ^ N := by
  set α := sectorSup ψ w
  set D := discNorm w
  set L := sectorSup ψ w.derivative
  have hαD : α < D := sectorSup_lt_discNorm hψ0 hψ w hw
  have hα0 : 0 ≤ α := sectorSup_nonneg hψ0 hψ w
  have hL0 : 0 ≤ L := sectorSup_nonneg hψ0 hψ w.derivative
  have hM := hRp.nonneg
  have hc : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ⟩
  set η := (α + D) / 2
  have hαη : α < η := by simp only [η]; linarith
  have hηD : η < D := by simp only [η]; linarith
  have hη0 : 0 < η := lt_of_le_of_lt hα0 hαη
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hJ 1 one_pos)
  refine ⟨(1 + 2 * M₀) + M / Real.pi * (L * (1 + 1 / Real.cos ψ) / (η - α) + 4), η, hη0, hηD,
    fun N t ht => ?_⟩
  refine (norm_polyOfFamily_pow_le hψ0 hψ hRp hRm (hJ t ht) ht (hrep t ht) w N).trans ?_
  have h1 : α ^ N ≤ η ^ N := pow_le_pow_left₀ hα0 hαη.le N
  have h2 : (N : ℝ) * L * α ^ (N - 1) ≤ L * (η ^ N / (η - α)) := by
    rw [mul_comm (N : ℝ) L, mul_assoc]
    exact mul_le_mul_of_nonneg_left (nat_mul_pow_pred_le hα0 hαη N) hL0
  have hk : 0 ≤ 1 + 1 / Real.cos ψ := by positivity
  have hpi := Real.pi_pos
  have hsub : 0 < η - α := sub_pos.mpr hαη
  calc _ ≤ (1 + 2 * M₀) * η ^ N + M / Real.pi * (L * (η ^ N / (η - α)) *
        (1 + 1 / Real.cos ψ) + 4 * η ^ N) := by gcongr
    _ = _ := by field_simp

/-- **Root test below `‖w‖_∞`.** Under the hypotheses of `exists_geometric_bound` there is
`N₀` such that `(sup_{t > 0} ‖(w^N)(T)(t)‖)^{1/N} < ‖w‖_∞` for all `N ≥ N₀`; more precisely
there is `ρ < ‖w‖_∞` with `sup_{t>0} ‖(w^N)(T)(t)‖ ≤ ρ^N` for `N ≥ N₀`. -/
theorem eventually_sup_root_lt_discNorm [CompleteSpace E] (hψ0 : 0 < ψ)
    (hψ : ψ < Real.pi / 2) {M₀ : ℝ} {J : ℝ → E →L[ℂ] E} (hRp : RayResolventBound ψ M R)
    (hRm : RayResolventBound (-ψ) M R) (hJ : ∀ t, 0 < t → ‖J t‖ ≤ M₀)
    (hrep : ∀ t, 0 < t → ∀ m : ℕ, 1 ≤ m → T (m * t) - J t =
      sectorBoundaryIntegral ψ (fun l => exp (-((m : ℂ) * t * l)) - 1 / (1 + t * l)) R)
    (w : ℂ[X]) (hw : ‖w.eval 1‖ < discNorm w) :
    ∃ N₀ : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ρ < discNorm w ∧ ∀ N, N₀ ≤ N →
      (∀ t, 0 < t → ‖polyOfFamily (w ^ N) T t‖ ≤ ρ ^ N) ∧
      (⨆ t : Ioi (0 : ℝ), ‖polyOfFamily (w ^ N) T t‖) ^ ((N : ℝ)⁻¹) < discNorm w := by
  rcases exists_geometric_bound hψ0 hψ hRp hRm hJ hrep w hw with ⟨C, η, hη0, hηD, hbound⟩
  set D := discNorm w
  set ρ := (η + D) / 2
  have hηρ : η < ρ := by simp only [ρ]; linarith
  have hρD : ρ < D := by simp only [ρ]; linarith
  have hρ0 : 0 < ρ := hη0.trans hηρ
  have hq0 : 0 ≤ η / ρ := (div_pos hη0 hρ0).le
  have hq1 : η / ρ < 1 := (div_lt_one hρ0).mpr hηρ
  have htend : Tendsto (fun N : ℕ => C * (η / ρ) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C
  rcases eventually_atTop.mp ((tendsto_order.1 htend).2 1 one_pos) with ⟨N₁, hN₁⟩
  refine ⟨max N₁ 1, ρ, hρ0, hρD, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : N ≠ 0 := by have := le_trans (le_max_right N₁ 1) hN; omega
  have hle : ∀ t, 0 < t → ‖polyOfFamily (w ^ N) T t‖ ≤ ρ ^ N := by
    intro t ht
    refine (hbound N t ht).trans ?_
    have h := (hN₁ N hN1).le
    have : C * η ^ N = C * (η / ρ) ^ N * ρ ^ N := by
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero N hρ0.ne')]
    rw [this]
    calc _ ≤ 1 * ρ ^ N := mul_le_mul_of_nonneg_right h (pow_nonneg hρ0.le N)
      _ = ρ ^ N := one_mul _
  refine ⟨hle, ?_⟩
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
  have hsup : (⨆ t : Ioi (0 : ℝ), ‖polyOfFamily (w ^ N) T t‖) ≤ ρ ^ N :=
    ciSup_le fun t => hle t t.2
  have hsup0 : 0 ≤ ⨆ t : Ioi (0 : ℝ), ‖polyOfFamily (w ^ N) T t‖ :=
    Real.iSup_nonneg fun _ => norm_nonneg _
  calc _ ≤ (ρ ^ N) ^ ((N : ℝ)⁻¹) :=
        Real.rpow_le_rpow hsup0 hsup (inv_nonneg.mpr (Nat.cast_nonneg N))
    _ = ρ := Real.pow_rpow_inv_natCast hρ0.le hN0
    _ < D := hρD

end Operator

/-! ## Small-time version -/

section Local

/-- If `V(t)` stays bounded as `t → 0⁺` and `c(t) → 1`, then
`‖P(V(t)) - P(c(t) V(t))‖ → 0` as `t → 0⁺` for every polynomial `P`. -/
theorem tendsto_aeval_sub_aeval_smul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (P : ℂ[X]) {V : ℝ → A} {c : ℝ → ℂ} {K : ℝ}
    (hV : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖V t‖ ≤ K) (hc : Tendsto c (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun t => ‖aeval (V t) P - aeval (c t • V t) P‖) (𝓝[>] 0) (𝓝 0) := by
  have hexp : ∀ t, aeval (V t) P - aeval (c t • V t) P =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i * (1 - c t ^ i)) • V t ^ i := by
    intro t
    rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.smul_pow, smul_smul, ← sub_smul]
    congr 1; ring
  have hK : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖aeval (V t) P - aeval (c t • V t) P‖ ≤
      ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * ‖1 - c t ^ i‖ * K ^ i := by
    filter_upwards [hV] with t ht
    rw [hexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [norm_smul, norm_mul]
      gcongr
      exact (norm_pow_le' _ hi).trans (pow_le_pow_left₀ (norm_nonneg _) ht i)
  have hg : Tendsto (fun t => ∑ i ∈ Finset.range (P.natDegree + 1),
      ‖P.coeff i‖ * ‖1 - c t ^ i‖ * K ^ i) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t => ∑ i ∈ Finset.range (P.natDegree + 1),
        ‖P.coeff i‖ * ‖1 - c t ^ i‖ * K ^ i) (𝓝[>] 0)
        (𝓝 (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * ‖(1 : ℂ) - 1 ^ i‖ * K ^ i)) :=
      tendsto_finsetSum _ fun i _ =>
        ((tendsto_const_nhds.sub (hc.pow i)).norm.const_mul _).mul_const _
    simpa using this
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hK hg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Under the semigroup law `T(m t) = T(t)^m`, `P(T)(t)` is the polynomial calculus `P(T(t))`. -/
lemma polyOfFamily_eq_aeval {T : ℝ → E →L[ℂ] E} {t : ℝ}
    (hT : ∀ m : ℕ, 1 ≤ m → T (m * t) = T t ^ m) (P : ℂ[X]) :
    polyOfFamily P T t = aeval (T t) P := by
  rw [polyOfFamily, aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · simp only [hi.ne', ite_false, hT i hi]

lemma tendsto_exp_neg_mul_nhdsGT (ω : ℝ) :
    Tendsto (fun t : ℝ => ((Real.exp (-(ω * t)) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (fun t : ℝ => ((Real.exp (-(ω * t)) : ℝ) : ℂ)) := by fun_prop
  have := hcont.tendsto 0
  simp only [mul_zero, neg_zero, Real.exp_zero, ofReal_one] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- **Removal of the exponential weight for small times.** If `S(t)` is bounded as `t → 0⁺`,
then `‖w(S(t))^N - w(e^{-ω t} S(t))^N‖ → 0` as `t → 0⁺`, for every polynomial `w` and `N`. -/
theorem tendsto_norm_aeval_pow_sub_aeval_pow {S : ℝ → E →L[ℂ] E} {K : ℝ}
    (hS : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖S t‖ ≤ K) (ω : ℝ) (w : ℂ[X]) (N : ℕ) :
    Tendsto (fun t => ‖aeval (S t) w ^ N -
      aeval (((Real.exp (-(ω * t)) : ℝ) : ℂ) • S t) w ^ N‖) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_aeval_sub_aeval_smul (w ^ N) hS (tendsto_exp_neg_mul_nhdsGT ω)
  convert h using 3 with t
  rw [map_pow, map_pow]

/-- **Local small-time necessity.** Let `T(t) = e^{-ω t} S(t)` satisfy the semigroup law
`T(m t) = T(t)^m` and the two-point representation hypothesis of `exists_geometric_bound`, and
let `S` be bounded near `0`. Then for every polynomial `w` with `|w(1)| < ‖w‖_∞` there are
`C` and `0 < η < ‖w‖_∞` with `limsup_{t → 0⁺} ‖w(S(t))^N‖ ≤ C η^N` for every `N`. -/
theorem eventually_norm_aeval_pow_le [CompleteSpace E] (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / 2)
    {R : ℂ → E →L[ℂ] E} {M M₀ ω K : ℝ} {J S T : ℝ → E →L[ℂ] E}
    (hRp : RayResolventBound ψ M R) (hRm : RayResolventBound (-ψ) M R)
    (hJ : ∀ t, 0 < t → ‖J t‖ ≤ M₀)
    (hrep : ∀ t, 0 < t → ∀ m : ℕ, 1 ≤ m → T (m * t) - J t =
      sectorBoundaryIntegral ψ (fun l => exp (-((m : ℂ) * t * l)) - 1 / (1 + t * l)) R)
    (hTS : ∀ t, 0 < t → T t = ((Real.exp (-(ω * t)) : ℝ) : ℂ) • S t)
    (hsg : ∀ t, 0 < t → ∀ m : ℕ, 1 ≤ m → T (m * t) = T t ^ m)
    (hS : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖S t‖ ≤ K) (w : ℂ[X]) (hw : ‖w.eval 1‖ < discNorm w) :
    ∃ C η : ℝ, 0 < η ∧ η < discNorm w ∧ ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖aeval (S t) w ^ N‖ ≤ C * η ^ N + ε := by
  rcases exists_geometric_bound hψ0 hψ hRp hRm hJ hrep w hw with ⟨C, η, hη0, hηD, hbound⟩
  refine ⟨C, η, hη0, hηD, fun N ε hε => ?_⟩
  have hlim := tendsto_norm_aeval_pow_sub_aeval_pow hS ω w N
  filter_upwards [(tendsto_order.1 hlim).2 ε hε, self_mem_nhdsWithin] with t ht htpos
  have htpos' : (0 : ℝ) < t := htpos
  have hT : aeval (((Real.exp (-(ω * t)) : ℝ) : ℂ) • S t) w ^ N = polyOfFamily (w ^ N) T t := by
    rw [polyOfFamily_eq_aeval (hsg t htpos') (w ^ N), map_pow, hTS t htpos']
  have h2 := hbound N t htpos'
  rw [← hT] at h2
  set a := aeval (S t) w ^ N
  set b := aeval (((Real.exp (-(ω * t)) : ℝ) : ℂ) • S t) w ^ N
  have h3 : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    calc ‖a‖ = ‖(a - b) + b‖ := by rw [sub_add_cancel]
      _ ≤ ‖a - b‖ + ‖b‖ := norm_add_le _ _
  linarith

end Local

end

end BeurlingKatoRevisited.TwoPointCauchyNecessity
