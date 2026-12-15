/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Uniqueness for the Laplace transform of bounded continuous functions

Let `E` be a complex Banach space and let `f : ℝ → E` be continuous and bounded on `(0, ∞)`.
We prove that if the Laplace transform `∫_{(0,∞)} e^{-z s} f(s) ds` vanishes for every real
`z > 0`, then `f` vanishes identically on `(0, ∞)`.

The proof passes to the Mellin transform of `φ(t) = f(-log t)` (extended by zero outside
`(0, 1)`): the Laplace transform of `f` at `z` equals the Mellin transform of `φ` at `z`.
This Mellin transform is holomorphic on the half-plane `0 < re s`, so by the identity theorem it
vanishes on the whole half-plane, and Mellin inversion on the line `re s = 1` gives `φ = 0` on
`(0, 1)`.

## Main results

* `eq_zero_of_laplace_eq_zero`: vanishing Laplace transform forces `f = 0` on `(0, ∞)`.
* `eqOn_of_laplace_eq`: two bounded continuous functions with equal Laplace transforms agree
  on `(0, ∞)`.
* `eq_zero_of_laplace_eq_zero_of_exp_bound`: the same uniqueness statement for functions of
  exponential growth `‖f s‖ ≤ C e^{ω s}` whose Laplace transform vanishes for all `z > z₀`.
-/

namespace BeurlingKatoRevisited.LaplaceUniqueness

open Real Complex Set MeasureTheory Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Mellin transform of a function, written as an integral over the real line after the
substitution `t = e^{-u}`. -/
theorem mellin_eq_integral_exp_neg (g : ℝ → E) (s : ℂ) :
    mellin g s = ∫ u : ℝ, Complex.exp (-s * u) • g (Real.exp (-u)) := by
  have himage : rexp ∘ Neg.neg '' univ = Ioi 0 := by
    rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ,
      Real.range_exp]
  have hderiv : ∀ x ∈ (univ : Set ℝ),
      HasDerivWithinAt (rexp ∘ Neg.neg) (-rexp (-x)) univ x :=
    fun x _ ↦ mul_neg_one (rexp (-x)) ▸
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt
  have hinj : (univ : Set ℝ).InjOn (rexp ∘ Neg.neg) :=
    Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)
  rw [mellin, ← himage, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj,
    setIntegral_univ]
  congr 1
  ext x
  simp only [Function.comp_apply, abs_neg, abs_of_pos (Real.exp_pos _)]
  have hc : ∀ v : E, rexp (-x) • ((rexp (-x) : ℝ) : ℂ) ^ (s - 1) • v = cexp (-s * x) • v := by
    intro v
    rw [← Complex.coe_smul, ← smul_assoc, smul_eq_mul]
    congr 1
    push_cast
    conv in cexp _ * _ => lhs; rw [← cpow_one (cexp _)]
    rw [← cpow_add _ _ (Complex.exp_ne_zero _), cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [pi_pos]) (by simpa using pi_nonneg)]
    ring_nf
  exact hc _

/-- A bounded function continuous on `(0, ∞)` has an absolutely convergent Laplace integral at
every real `z > 0`. -/
theorem integrableOn_laplace {f : ℝ → E} (hf : ContinuousOn f (Ioi 0)) {C : ℝ}
    (hb : ∀ s, 0 < s → ‖f s‖ ≤ C) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun s : ℝ ↦ (Real.exp (-z * s) : ℂ) • f s) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hz).const_mul C) ?_ ?_
  · exact ((Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.smul hf).aestronglyMeasurable
      measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb s hs) (Real.exp_pos _).le

variable [CompleteSpace E]

/-- **Uniqueness for the Laplace transform.** A function `f` that is continuous and bounded on
`(0, ∞)` and whose Laplace transform vanishes at every real `z > 0` is zero on `(0, ∞)`. -/
theorem eq_zero_of_laplace_eq_zero {f : ℝ → E} (hf : ContinuousOn f (Set.Ioi 0)) {C : ℝ}
    (hb : ∀ s, 0 < s → ‖f s‖ ≤ C)
    (h : ∀ z : ℝ, 0 < z → ∫ s in Set.Ioi (0:ℝ), (Real.exp (-z * s) : ℂ) • f s = 0) :
    ∀ s, 0 < s → f s = 0 := by
  -- the function `φ(t) = f(-log t)` on `(0,1)`, extended by zero
  set φ : ℝ → E := (Ioo 0 1).indicator (fun t ↦ f (-Real.log t)) with hφ
  have hφexp : ∀ u : ℝ, φ (rexp (-u)) = (Ioi 0).indicator f u := by
    intro u
    by_cases hu : 0 < u
    · have : rexp (-u) ∈ Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
      rw [hφ, indicator_of_mem this, indicator_of_mem (show u ∈ Ioi 0 from hu), Real.log_exp,
        neg_neg]
    · have : rexp (-u) ∉ Ioo 0 1 := fun h' ↦ hu (by
        have := Real.exp_lt_one_iff.1 h'.2; linarith)
      rw [hφ, indicator_of_notMem this, indicator_of_notMem (show u ∉ Ioi 0 from hu)]
  have hmellin : ∀ s : ℂ, mellin φ s = ∫ u in Ioi (0:ℝ), Complex.exp (-s * u) • f u := by
    intro s
    rw [mellin_eq_integral_exp_neg, ← integral_indicator measurableSet_Ioi]
    congr 1
    ext u
    rw [hφexp, indicator_smul_apply]
  -- measurability and bounds for `φ`
  have hcontφ : ContinuousOn (fun t ↦ f (-Real.log t)) (Ioo 0 1) := by
    refine hf.comp (Real.continuousOn_log.mono fun t (ht : t ∈ Ioo (0:ℝ) 1) ↦ ht.1.ne').neg
      fun t ht ↦ ?_
    exact neg_pos.2 (Real.log_neg ht.1 ht.2)
  have hbφ : ∀ t, ‖φ t‖ ≤ max C 0 := by
    intro t
    by_cases ht : t ∈ Ioo 0 1
    · rw [hφ, indicator_of_mem ht]
      exact (hb _ (neg_pos.2 (Real.log_neg ht.1 ht.2))).trans (le_max_left _ _)
    · rw [hφ, indicator_of_notMem ht, norm_zero]
      exact le_max_right _ _
  have hint : Integrable φ := by
    rw [hφ, integrable_indicator_iff measurableSet_Ioo]
    refine IntegrableOn.of_bound (by simp) (hcontφ.aestronglyMeasurable measurableSet_Ioo)
      (max C 0) (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    simpa [hφ, indicator_of_mem ht] using hbφ t
  have hloc : LocallyIntegrableOn φ (Ioi 0) := hint.integrableOn.locallyIntegrableOn
  have htop : ∀ a : ℝ, φ =O[atTop] (· ^ (-a)) := by
    intro a
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have : t ∉ Ioo 0 1 := fun h' ↦ by linarith [h'.2]
    simp [hφ, indicator_of_notMem this]
  have hbot : φ =O[𝓝[>] 0] (· ^ (-(0:ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (max C 0) (Eventually.of_forall fun t ↦ ?_)
    simpa using hbφ t
  -- holomorphy of the Mellin transform on the right half-plane
  set U : Set ℂ := {s : ℂ | 0 < s.re} with hU
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (mellin φ) U := fun s hs ↦
    (mellin_differentiableAt_of_isBigO_rpow hloc (htop (s.re + 1)) (by linarith) hbot
      hs).differentiableWithinAt
  have hanalytic : AnalyticOnNhd ℂ (mellin φ) U := hdiff.analyticOnNhd hUopen
  -- vanishing on the positive real axis
  have hreal : ∀ z : ℝ, 0 < z → mellin φ (z : ℂ) = 0 := by
    intro z hz
    rw [hmellin, ← h z hz]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    congr 1
    push_cast
    ring_nf
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), mellin φ w = 0 := by
    have h1 : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds one_pos
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), mellin φ (x : ℂ) = 0 :=
      eventually_nhdsWithin_of_eventually_nhds (h1.mono fun x hx ↦ hreal x hx)
    have htend : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousWithinAt.tendsto.trans (by simp)) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
    exact htend.frequently hev.frequently
  have hzero : EqOn (mellin φ) 0 U :=
    hanalytic.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_re_gt 0).isPreconnected (by simp [hU]) hfreq
  have hline : ∀ y : ℝ, mellin φ ((1 : ℝ) + y * I) = 0 := fun y ↦ hzero (by simp [hU])
  -- Mellin inversion on the line `re s = 1`
  have hconv : MellinConvergent φ ((1 : ℝ) : ℂ) :=
    mellinConvergent_of_isBigO_rpow hloc (htop 2) (by norm_num) hbot (by simp)
  have hvert : Complex.VerticalIntegrable (mellin φ) 1 := by
    simp only [Complex.VerticalIntegrable, hline]
    exact integrable_zero _ _ _
  intro s hs
  have hx : 0 < rexp (-s) := Real.exp_pos _
  have hmem : rexp (-s) ∈ Ioo 0 1 := ⟨hx, Real.exp_lt_one_iff.2 (by linarith)⟩
  have hcont : ContinuousAt φ (rexp (-s)) := by
    have hc : ContinuousAt (fun t ↦ f (-Real.log t)) (rexp (-s)) :=
      hcontφ.continuousAt (isOpen_Ioo.mem_nhds hmem)
    refine hc.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
    simp [hφ, indicator_of_mem ht]
  have hinv := mellinInv_mellin_eq 1 φ hx hconv hvert hcont
  have hlhs : mellinInv 1 (mellin φ) (rexp (-s)) = 0 := by
    simp only [mellinInv]
    have : ∀ y : ℝ, mellin φ (1 + y * I) = 0 := fun y ↦ by simpa using hline y
    simp [this]
  rw [hlhs, hφexp, indicator_of_mem (show s ∈ Ioi 0 from hs)] at hinv
  exact hinv.symm

/-- Two functions that are continuous and bounded on `(0, ∞)` and have the same Laplace
transform at every real `z > 0` coincide on `(0, ∞)`. -/
theorem eqOn_of_laplace_eq {f g : ℝ → E} (hf : ContinuousOn f (Ioi 0))
    (hg : ContinuousOn g (Ioi 0)) {C D : ℝ} (hfb : ∀ s, 0 < s → ‖f s‖ ≤ C)
    (hgb : ∀ s, 0 < s → ‖g s‖ ≤ D)
    (h : ∀ z : ℝ, 0 < z → ∫ s in Ioi (0:ℝ), (Real.exp (-z * s) : ℂ) • f s =
      ∫ s in Ioi (0:ℝ), (Real.exp (-z * s) : ℂ) • g s) :
    EqOn f g (Ioi 0) := by
  intro s hs
  have := eq_zero_of_laplace_eq_zero (f := f - g) (hf.sub hg) (C := C + D)
    (fun s hs ↦ (norm_sub_le _ _).trans (add_le_add (hfb s hs) (hgb s hs)))
    (fun z hz ↦ by
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub (integrableOn_laplace hf hfb hz) (integrableOn_laplace hg hgb hz), h z hz,
        sub_self]) s hs
  exact sub_eq_zero.1 this

/-- **Uniqueness for the Laplace transform, exponential growth.** If `f` is continuous on
`(0, ∞)`, satisfies `‖f s‖ ≤ C e^{ω s}` there, and its Laplace transform vanishes at every real
`z > z₀`, then `f` is zero on `(0, ∞)`. -/
theorem eq_zero_of_laplace_eq_zero_of_exp_bound {f : ℝ → E} (hf : ContinuousOn f (Ioi 0))
    {C ω z₀ : ℝ} (hb : ∀ s, 0 < s → ‖f s‖ ≤ C * Real.exp (ω * s))
    (h : ∀ z : ℝ, z₀ < z → ∫ s in Ioi (0:ℝ), (Real.exp (-z * s) : ℂ) • f s = 0) :
    ∀ s, 0 < s → f s = 0 := by
  set a := max z₀ ω
  have key := eq_zero_of_laplace_eq_zero (f := fun s ↦ (Real.exp (-a * s) : ℂ) • f s)
    ((Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.smul hf) (C := |C|)
    (fun s hs ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-a * s) * ‖f s‖ ≤ Real.exp (-a * s) * (C * Real.exp (ω * s)) :=
            mul_le_mul_of_nonneg_left (hb s hs) (Real.exp_pos _).le
        _ = C * Real.exp ((ω - a) * s) := by
            rw [mul_left_comm, ← Real.exp_add]; ring_nf
        _ ≤ |C| * Real.exp ((ω - a) * s) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
        _ ≤ |C| * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
            exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
              (by linarith [le_max_right z₀ ω]) hs.le)
        _ = |C| := mul_one _)
    (fun z hz ↦ by
      rw [← h (z + a) (by linarith [le_max_left z₀ ω])]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      simp only [smul_smul]
      congr 1
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      ring_nf)
  intro s hs
  have := key s hs
  simpa [smul_eq_zero, Complex.ofReal_ne_zero, (Real.exp_pos _).ne'] using this

end BeurlingKatoRevisited.LaplaceUniqueness
