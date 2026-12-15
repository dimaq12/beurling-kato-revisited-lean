/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import BeurlingKatoRevisited.HolomorphicExtension
import BeurlingKatoRevisited.DefectSufficiency

/-!
# Local necessity and the holomorphic extension to the full sector

Let `S(t) = e^{-tA}` be a `C₀`-semigroup on a complex Banach space `X` and `ω ∈ ℝ`.

## Local necessity

Assume that `T(t) = e^{-ωt} S(t)` is bounded and that `A + ω` is sectorial of angle
`0 ≤ θ < π/2` (in the sense of `IsSectorial`, i.e. `(z + ω) + A` is boundedly invertible with
`‖z‖ ‖((z + ω) + A)⁻¹‖ ≤ Msec` for `z ≠ 0`, `|arg z| ≤ π - θ`).

* `local_necessity_of_rescale`: the statement for the hypothesis written directly as
  sectoriality of the negative generator of `T`.
* `isSectorial_rescale_of_shifted`: the shifted hypothesis on `A` gives sectoriality of the
  negative generator `A + ω` of `T`.
* `local_necessity`: for every polynomial `w` with `|w(1)| < ‖w‖_∞` (`discNorm`) there are `C`
  and `0 < η < ‖w‖_∞` such that, for every `N` and `ε > 0`, `‖w(S(t))^N‖ ≤ C η^N + ε` for all
  sufficiently small `t > 0`.
* `local_necessity_of_norm_le_exp`: the same with boundedness of `T` replaced by a growth bound
  `‖S(t)‖ ≤ M e^{ω₀ t}`, `ω₀ ≤ ω`.

## Gluing of the holomorphic extensions

Now let `T` be bounded with sectorial negative generator `A` of angle `0 ≤ θ < π/2`.

* `holExt_eq_of_sector`: for `θ < ψ₁ ≤ ψ₂ < π/2` the extensions `holExt A ψ₁` and
  `holExt A ψ₂` agree on `holSector ψ₂` (identity theorem).
* `holExtFull`: `S(z) := holExt A ψ(z) z` with `ψ(z) = (θ + (π/2 - |arg z|))/2`.
* `holExtFull_eq_holExt`: `holExtFull` agrees with every admissible `holExt A ψ` on
  `holSector ψ`.
* `holomorphic_extension_full_sector`: on the full sector `holSector θ`
  `= {z ≠ 0, |arg z| < π/2 - θ}` the glued function is holomorphic, agrees with `T` on
  `(0, ∞)`, is bounded on every closed subsector `|arg z| ≤ β < π/2 - θ` and satisfies
  `S(z₁ + z₂) = S(z₁) S(z₂)`.
* `tendsto_holExtFull_apply`: strong continuity at `0` within closed subsectors:
  `S(z) x → x` as `z → 0` with `z ≠ 0`, `|arg z| ≤ β < π/2 - θ`.
-/

namespace BeurlingKatoRevisited.LocalNecessityAndGluing

noncomputable section

open Complex Set Filter Topology Metric MeasureTheory
open scoped NNReal
open BeurlingKatoRevisited.DunfordTwoPointBridge BeurlingKatoRevisited.TwoPointCauchyNecessity
open BeurlingKatoRevisited.ComplexC0Semigroup BeurlingKatoRevisited.SectorialExtension
open BeurlingKatoRevisited.HolomorphicExtension BeurlingKatoRevisited.DuhamelKatoSufficiency
open BeurlingKatoRevisited.LaplaceUniqueness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-! ## Local necessity -/

section Necessity

variable {θ Msec : ℝ}

omit [CompleteSpace X] in
/-- The rescaled semigroup `e^{-ωt} S(t)` at real times, with an explicit real exponential. -/
lemma rescale_toNNReal_eq (S : C0Semigroup X) (ω : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    S.rescale (-(ω : ℂ)) t.toNNReal = ((Real.exp (-(ω * t)) : ℝ) : ℂ) • S t.toNNReal := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [smul_apply, C0Semigroup.rescale_apply, Real.coe_toNNReal _ ht,
    ofReal_exp]
  push_cast
  ring_nf

omit [CompleteSpace X] in
/-- If `(z + ω) + A` has bounded inverses with `‖z‖ ‖R‖ ≤ Msec` on the closed sector
`|arg z| ≤ π - θ`, then the negative generator `A + ω` of `e^{-ωt} S(t)` is sectorial. -/
theorem isSectorial_rescale_of_shifted (S : C0Semigroup X) {ω : ℝ}
    (hA : ∀ z : ℂ, z ≠ 0 → |arg z| ≤ Real.pi - θ →
      ∃ R : X →L[ℂ] X, IsBoundedInverse S.negGen.toFun (z + ω) R ∧ ‖z‖ * ‖R‖ ≤ Msec) :
    IsSectorial (S.rescale (-(ω : ℂ))).negGen.toFun θ Msec := by
  intro z hz harg
  obtain ⟨R, hR, hb⟩ := hA z hz harg
  refine ⟨R, ?_, hb⟩
  have e : (S.rescale (-(ω : ℂ))).rescale (ω : ℂ) = S := by
    simpa using S.rescale_rescale (-(ω : ℂ))
  have h := DefectSufficiency.isBoundedInverse_of_rescale (S.rescale (-(ω : ℂ))) (ω : ℂ)
    (z + ω) (R := R) (by rw [e]; exact hR)
  simpa using h

/-- **Local necessity, rescaled form.** Let `T(t) = e^{-ωt} S(t)` be bounded, with sectorial
negative generator of angle `0 ≤ θ < π/2`. If `|w(1)| < ‖w‖_∞`, there are `C` and
`0 < η < ‖w‖_∞` such that for every `N` and `ε > 0`, eventually as `t → 0⁺`,
`‖w(S(t))^N‖ ≤ C η^N + ε`. -/
theorem local_necessity_of_rescale (S : C0Semigroup X) {ω M : ℝ}
    (hM : ∀ t : NNReal, ‖S.rescale (-(ω : ℂ)) t‖ ≤ M)
    (hA : IsSectorial (S.rescale (-(ω : ℂ))).negGen.toFun θ Msec) (hθ : 0 ≤ θ)
    (hθ2 : θ < Real.pi / 2) (w : Polynomial ℂ) (hw : ‖w.eval 1‖ < discNorm w) :
    ∃ C η : ℝ, 0 < η ∧ η < discNorm w ∧ ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖Polynomial.aeval (S t.toNNReal) w ^ N‖ ≤ C * η ^ N + ε := by
  set T := S.rescale (-(ω : ℂ))
  set ψ := (θ + Real.pi / 2) / 2
  have hθψ : θ < ψ := by simp only [ψ]; linarith
  have hψ : ψ < Real.pi / 2 := by simp only [ψ]; linarith
  have hψ0 : 0 < ψ := hθ.trans_lt hθψ
  have ⟨hRp, hRm, hJ⟩ := sectorial_rayResolventBound T hA hθ hθψ hψ
  have hrep := sectorial_twoPoint_cauchy_rep T hM hA hθ hθψ hψ
  obtain ⟨K, -, hK⟩ := S.exists_norm_le 1
  have hS : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(fun s : ℝ => S s.toNNReal) t‖ ≤ K := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact hK _ (Real.toNNReal_le_one.2 ht.2.le)
  have hTS : ∀ t, 0 < t → (fun s : ℝ => T s.toNNReal) t =
      ((Real.exp (-(ω * t)) : ℝ) : ℂ) • (fun s : ℝ => S s.toNNReal) t :=
    fun t ht => rescale_toNNReal_eq S ω ht.le
  have hsg : ∀ t, 0 < t → ∀ m : ℕ, 1 ≤ m →
      (fun s : ℝ => T s.toNNReal) (m * t) = (fun s : ℝ => T s.toNNReal) t ^ m :=
    fun t _ m _ => operator_toNNReal_nat_mul T m t
  exact eventually_norm_aeval_pow_le hψ0 hψ hRp hRm hJ hrep hTS hsg hS w hw

/-- **Local necessity.** Let `S(t) = e^{-tA}` be a `C₀`-semigroup on a complex Banach space and
`ω ∈ ℝ` such that `e^{-ωt} S(t)` is bounded and `A + ω` is sectorial of angle `0 ≤ θ < π/2`:
`(z + ω) + A` has a bounded inverse `R` with `‖z‖ ‖R‖ ≤ Msec` for `z ≠ 0`, `|arg z| ≤ π - θ`.
If `|w(1)| < ‖w‖_∞`, there are `C` and `0 < η < ‖w‖_∞` such that for every `N` and `ε > 0`,
`‖w(S(t))^N‖ ≤ C η^N + ε` for all sufficiently small `t > 0`. -/
theorem local_necessity (S : C0Semigroup X) {ω M : ℝ}
    (hM : ∀ t : NNReal, ‖S.rescale (-(ω : ℂ)) t‖ ≤ M)
    (hA : ∀ z : ℂ, z ≠ 0 → |arg z| ≤ Real.pi - θ →
      ∃ R : X →L[ℂ] X, IsBoundedInverse S.negGen.toFun (z + ω) R ∧ ‖z‖ * ‖R‖ ≤ Msec)
    (hθ : 0 ≤ θ) (hθ2 : θ < Real.pi / 2) (w : Polynomial ℂ) (hw : ‖w.eval 1‖ < discNorm w) :
    ∃ C η : ℝ, 0 < η ∧ η < discNorm w ∧ ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖Polynomial.aeval (S t.toNNReal) w ^ N‖ ≤ C * η ^ N + ε :=
  local_necessity_of_rescale S hM (isSectorial_rescale_of_shifted S hA) hθ hθ2 w hw

omit [CompleteSpace X] in
/-- A growth bound `‖S(t)‖ ≤ M e^{ω₀ t}` with `ω₀ ≤ ω` bounds `e^{-ωt} S(t)` by `M`. -/
theorem norm_rescale_le_of_norm_le_exp (S : C0Semigroup X) {M ω₀ ω : ℝ}
    (hM : ∀ t : NNReal, ‖S t‖ ≤ M * Real.exp (ω₀ * t)) (hω : ω₀ ≤ ω) (t : NNReal) :
    ‖S.rescale (-(ω : ℂ)) t‖ ≤ M := by
  have h0 : 0 ≤ M := DefectSufficiency.nonneg_of_norm_le_exp S hM
  have e : S.rescale (-(ω : ℂ)) t = Complex.exp (-(ω : ℂ) * ((t : ℝ) : ℂ)) • S t := rfl
  have hre : (-(ω : ℂ) * ((t : ℝ) : ℂ)).re = -(ω * t) := by simp
  rw [e, norm_smul, Complex.norm_exp, hre]
  have ht : ω₀ * t ≤ ω * t := mul_le_mul_of_nonneg_right hω t.2
  calc Real.exp (-(ω * t)) * ‖S t‖ ≤ Real.exp (-(ω * t)) * (M * Real.exp (ω₀ * t)) :=
        mul_le_mul_of_nonneg_left (hM t) (Real.exp_pos _).le
    _ ≤ Real.exp (-(ω * t)) * (M * Real.exp (ω * t)) := by gcongr
    _ = M := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- **Local necessity under a growth bound.** As `local_necessity`, with boundedness of
`e^{-ωt} S(t)` replaced by `‖S(t)‖ ≤ M e^{ω₀ t}` for some `ω₀ ≤ ω`. -/
theorem local_necessity_of_norm_le_exp (S : C0Semigroup X) {ω ω₀ M : ℝ}
    (hM : ∀ t : NNReal, ‖S t‖ ≤ M * Real.exp (ω₀ * t)) (hω : ω₀ ≤ ω)
    (hA : ∀ z : ℂ, z ≠ 0 → |arg z| ≤ Real.pi - θ →
      ∃ R : X →L[ℂ] X, IsBoundedInverse S.negGen.toFun (z + ω) R ∧ ‖z‖ * ‖R‖ ≤ Msec)
    (hθ : 0 ≤ θ) (hθ2 : θ < Real.pi / 2) (w : Polynomial ℂ) (hw : ‖w.eval 1‖ < discNorm w) :
    ∃ C η : ℝ, 0 < η ∧ η < discNorm w ∧ ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖Polynomial.aeval (S t.toNNReal) w ^ N‖ ≤ C * η ^ N + ε :=
  local_necessity S (norm_rescale_le_of_norm_le_exp S hM hω) hA hθ hθ2 w hw

/-- **Sectoriality of angle `< π/2` forces uniform boundedness of the semigroup.**
For any `C₀`-semigroup `T` on a complex Banach space whose negative generator `A` is sectorial of
angle `θ ∈ [0, π/2)`, `sup_{t ≥ 0} ‖T(t)‖ < ∞`. The proof identifies `T(s)` with the bounded
two-point Dunford–Cauchy integral via exponential Laplace uniqueness. -/
theorem bounded_of_sectorial (T : C0Semigroup X)
    (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ)
    (hθ2 : θ < Real.pi / 2) : ∃ M : ℝ, ∀ t : ℝ≥0, ‖T t‖ ≤ M := by
  set ψ := (θ + Real.pi / 2) / 2 with hψd
  have hθψ : θ < ψ := by linarith
  have hψ : ψ < Real.pi / 2 := by linarith
  set A := T.negGen.toFun
  have hθπ : θ ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨M₀, w₀, hexp⟩ := DefectSufficiency.exists_norm_le_exp T
  have hM₀ : 0 ≤ M₀ := DefectSufficiency.nonneg_of_norm_le_exp T hexp
  set w := max w₀ 0
  have hw : 0 ≤ w := le_max_right _ _
  have hexp' : ∀ t : ℝ≥0, ‖T t‖ ≤ M₀ * Real.exp (w * t) := fun t =>
    (hexp t).trans (by gcongr; exact le_max_left _ _)
  have hTw : ∀ t, ‖T.rescale (-(w : ℂ)) t‖ ≤ M₀ :=
    norm_rescale_le_of_norm_le_exp T hexp' le_rfl
  obtain ⟨CG, hCG⟩ := hA.exists_norm_twoPoint_le hθ hθψ hψ one_pos
  have hGc : ContinuousOn (fun s => sectorBoundaryIntegral ψ (fz 1 s) (res A)) (Ioi 0) := by
    have h1 := hA.continuousOn_ray_fz hθ hθψ hψ (Or.inr rfl) one_pos
    have h2 := hA.continuousOn_ray_fz hθ hθψ hψ (Or.inl rfl) one_pos
    simp_rw [sectorBoundaryIntegral, rayIntegral_eq_integral_lineFun]
    exact (h1.sub h2).const_smul ((2 * (Real.pi : ℂ) * I)⁻¹)
  have key : ∀ s : ℝ, 0 < s → ∀ x, T s.toNNReal x =
      Jop A 1 x + sectorBoundaryIntegral ψ (fz 1 s) (res A) x := by
    intro s hs x
    have hlap := eq_zero_of_laplace_eq_zero_of_exp_bound
      (f := fun s => T s.toNNReal x - (Jop A 1 x + sectorBoundaryIntegral ψ (fz 1 s) (res A) x))
      ((T.continuous_orbit_toNNReal x).continuousOn.sub (continuousOn_const.add
        ((ContinuousLinearMap.apply ℂ X x).continuous.comp_continuousOn hGc)))
      (C := M₀ * ‖x‖ + (Msec * ‖x‖ + CG * ‖x‖)) (ω := w) (z₀ := w) ?_ ?_ s hs
    · exact sub_eq_zero.1 hlap
    · intro s hs
      have he : 1 ≤ Real.exp (w * s) := Real.one_le_exp (by positivity)
      have a1 : ‖T s.toNNReal x‖ ≤ M₀ * Real.exp (w * s) * ‖x‖ := by
        have := hexp' s.toNNReal
        rw [Real.coe_toNNReal _ hs.le] at this
        exact (T s.toNNReal).le_of_opNorm_le this x
      have a2 : ‖Jop A 1 x‖ ≤ Msec * ‖x‖ :=
        (Jop A 1).le_of_opNorm_le (hA.norm_Jop_le hθπ one_pos) x
      have a3 : ‖sectorBoundaryIntegral ψ (fz 1 s) (res A) x‖ ≤ CG * ‖x‖ :=
        (sectorBoundaryIntegral ψ (fz 1 s) (res A)).le_of_opNorm_le (hCG s hs) x
      have a4 : 0 ≤ Msec * ‖x‖ + CG * ‖x‖ := (norm_nonneg _).trans (norm_add_le_of_le a2 a3)
      calc _ ≤ M₀ * Real.exp (w * s) * ‖x‖ + (Msec * ‖x‖ + CG * ‖x‖) :=
            norm_sub_le_of_le a1 (norm_add_le_of_le a2 a3)
        _ ≤ _ := by nlinarith
    · intro z hz
      have hz0 : 0 < z := hw.trans_lt hz
      have hzc : 0 < ((z - w : ℝ) : ℂ).re := by simpa using hz
      obtain ⟨R, hRl, hR1, hR2, -⟩ := laplace_resolvent (T.rescale (-(w : ℂ))) hTw hzc
      have hRinv : IsBoundedInverse A (z : ℂ) R := by
        have := DefectSufficiency.isBoundedInverse_of_rescale T (-(w : ℂ))
          ((z - w : ℝ) : ℂ) (R := R) ⟨fun x => (hR1 x).1, fun x => (hR1 x).2, fun y => hR2 y.1 y.2⟩
        simpa using this
      obtain ⟨hint, heq⟩ := hA.laplace_twoPoint hθ hθψ hψ one_pos hz0
      have hfe : EqOn (fun s : ℝ => Complex.exp (-((z - w : ℝ) : ℂ) * s) •
          T.rescale (-(w : ℂ)) s.toNNReal x)
          (fun s : ℝ => ((Real.exp (-z * s) : ℝ) : ℂ) • T s.toNNReal x) (Ioi 0) := fun s hs => by
        simp only [C0Semigroup.rescale_apply, smul_smul, Real.coe_toNNReal _ (le_of_lt hs),
          ← Complex.exp_add, ofReal_exp]
        congr 2; push_cast; ring
      have i1 : IntegrableOn (fun s : ℝ => ((Real.exp (-z * s) : ℝ) : ℂ) • T s.toNNReal x)
          (Ioi 0) := by
        refine IntegrableOn.congr_fun ?_ hfe measurableSet_Ioi
        refine (integrableOn_laplace (f := fun s => T.rescale (-(w : ℂ)) s.toNNReal x)
          ((T.rescale (-(w : ℂ))).continuous_orbit_toNNReal x).continuousOn (C := M₀ * ‖x‖)
          (fun s _ => (T.rescale (-(w : ℂ)) s.toNNReal).le_of_opNorm_le (hTw _) x)
          (sub_pos.2 hz)).congr_fun (fun s _ => ?_) measurableSet_Ioi
        simp only [ofReal_exp]; push_cast; rfl
      have i2 : IntegrableOn (fun s : ℝ => ((Real.exp (-z * s) : ℝ) : ℂ) • Jop A 1 x) (Ioi 0) :=
        integrableOn_laplace continuousOn_const (C := ‖Jop A 1 x‖) (fun _ _ => le_rfl) hz0
      have i3 : IntegrableOn (fun s : ℝ => ((Real.exp (-z * s) : ℝ) : ℂ) •
          sectorBoundaryIntegral ψ (fz 1 s) (res A) x) (Ioi 0) :=
        (ContinuousLinearMap.apply ℂ X x).integrable_comp hint
      have l1 : ∫ s in Ioi (0 : ℝ), ((Real.exp (-z * s) : ℝ) : ℂ) • T s.toNNReal x = R x := by
        rw [hRl, laplaceIntegral]; exact (setIntegral_congr_fun measurableSet_Ioi hfe).symm
      have l3 : ∫ s in Ioi (0 : ℝ), ((Real.exp (-z * s) : ℝ) : ℂ) •
          sectorBoundaryIntegral ψ (fz 1 s) (res A) x = R x - (z : ℂ)⁻¹ • Jop A 1 x := by
        have := congrArg (fun B : X →L[ℂ] X => B x) heq
        rw [plusRes_eq hRinv] at this
        refine Eq.trans ?_ this
        exact (ContinuousLinearMap.integral_apply hint x).symm
      simp_rw [smul_sub, smul_add]
      have i23 := integral_add i2 i3
      have i4 := integral_sub i1 (i2.add i3)
      simp only [Pi.add_apply] at i4
      rw [i4, i23, l1, l3, integral_smul_const, integral_exp_neg_mul_Ioi_complex hz0]
      abel
  refine ⟨max ‖T 0‖ (Msec + CG), fun t => ?_⟩
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from t.2) with h | h
  · rw [← h]; exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    have : T t = Jop A 1 + sectorBoundaryIntegral ψ (fz 1 t) (res A) := by
      ext x; simpa using key t h x
    rw [this]
    exact norm_add_le_of_le (hA.norm_Jop_le hθπ one_pos) (hCG _ h)

/-- **Local necessity without any a priori growth assumption.** If `S` is a `C₀`-semigroup on a
complex Banach space and `A + ω` is sectorial of angle `θ ∈ [0, π/2)`, then `e^{-ωt} S(t)` is
automatically bounded (`bounded_of_sectorial`) and for every polynomial `w` with `|w(1)| < ‖w‖_∞`
there are `C` and `0 < η < ‖w‖_∞` such that `limsup_{t ↓ 0} ‖w(S(t))^N‖ ≤ C η^N` for all `N`. -/
theorem local_necessity_no_growth (S : C0Semigroup X) {ω : ℝ}
    (hA : ∀ z : ℂ, z ≠ 0 → |arg z| ≤ Real.pi - θ →
      ∃ R : X →L[ℂ] X, IsBoundedInverse S.negGen.toFun (z + ω) R ∧ ‖z‖ * ‖R‖ ≤ Msec)
    (hθ : 0 ≤ θ) (hθ2 : θ < Real.pi / 2) (w : Polynomial ℂ) (hw : ‖w.eval 1‖ < discNorm w) :
    ∃ C η : ℝ, 0 < η ∧ η < discNorm w ∧ ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖Polynomial.aeval (S t.toNNReal) w ^ N‖ ≤ C * η ^ N + ε := by
  obtain ⟨M, hM⟩ := bounded_of_sectorial (S.rescale (-(ω : ℂ)))
    (isSectorial_rescale_of_shifted S hA) hθ hθ2
  exact local_necessity S hM hA hθ hθ2 w hw

/-- **Sectoriality implies equation (1) without a priori boundedness.** -/
theorem norm_aeval_pow_le_of_sectorial (T : C0Semigroup X)
    (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ) (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2)
    (w : Polynomial ℂ) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖Polynomial.aeval (T t.toNNReal) w ^ N‖ ≤ (1 + 2 * Msec) * sectorSup ψ w ^ N +
      Msec / Real.pi * (N * sectorSup ψ w.derivative * sectorSup ψ w ^ (N - 1) *
        (1 + 1 / Real.cos ψ) + 4 * sectorSup ψ w ^ N) := by
  obtain ⟨M, hM⟩ := bounded_of_sectorial T hA hθ (hθψ.trans hψ)
  obtain ⟨hp, hm, hJ⟩ := sectorial_rayResolventBound T hA hθ hθψ hψ
  have := norm_polyOfFamily_pow_le (T := fun s : ℝ => T s.toNNReal) (hθ.trans_lt hθψ) hψ hp hm
    (hJ t ht) ht (sectorial_twoPoint_cauchy_rep T hM hA hθ hθψ hψ t ht) w N
  rwa [polyOfFamily_semigroup, map_pow] at this

/-- **Two-point Dunford–Cauchy representation without a priori boundedness.** -/
theorem two_point_no_bound (T : C0Semigroup X) (hA : IsSectorial T.negGen.toFun θ Msec)
    (hθ : 0 ≤ θ) (hθψ : θ < ψ) (hψ : ψ < Real.pi / 2) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    T s.toNNReal - Jop T.negGen.toFun t =
      sectorBoundaryIntegral ψ (fz t s) (res T.negGen.toFun) := by
  obtain ⟨M, hM⟩ := bounded_of_sectorial T hA hθ (hθψ.trans hψ)
  exact hA.operator_sub_Jop_eq T hM hθ hθψ hψ ht hs

end Necessity

/-! ## Independence of the aperture and gluing -/

section Gluing

variable {θ Msec : ℝ}

/-- Shrinking `ψ` enlarges the sector. -/
lemma holSector_anti {ψ₁ ψ₂ : ℝ} (h : ψ₁ ≤ ψ₂) : holSector ψ₂ ⊆ holSector ψ₁ :=
  fun _ hz => ⟨hz.1, by have := hz.2; linarith⟩

/-- **Independence of the aperture.** For `θ < ψ₁ ≤ ψ₂ < π/2`, the extensions `holExt A ψ₁` and
`holExt A ψ₂` agree on the smaller sector `holSector ψ₂`. -/
theorem holExt_eq_of_sector (T : C0Semigroup X) {M : ℝ} (hM : ∀ t : NNReal, ‖T t‖ ≤ M)
    (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ) {ψ₁ ψ₂ : ℝ} (h1 : θ < ψ₁)
    (h12 : ψ₁ ≤ ψ₂) (h2 : ψ₂ < Real.pi / 2) :
    EqOn (holExt T.negGen.toFun ψ₁) (holExt T.negGen.toFun ψ₂) (holSector ψ₂) := by
  have hψ0 : 0 ≤ ψ₂ := (hθ.trans (h1.le.trans h12))
  have hU := isOpen_holSector hψ0
  have hconn := (convex_holSector hψ0 h2.le).isPreconnected
  have hone : (1 : ℂ) ∈ holSector ψ₂ := by exact_mod_cast ofReal_mem_holSector h2 one_pos
  have hd1 : DifferentiableOn ℂ (holExt T.negGen.toFun ψ₁) (holSector ψ₂) :=
    (differentiableOn_holExt hA hθ h1 (h12.trans_lt h2)).mono (holSector_anti h12)
  have hd2 := differentiableOn_holExt hA hθ (h1.trans_le h12) h2
  refine (hd1.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hd2.analyticOnNhd hU)
    hconn hone ?_
  refine frequently_ofReal_pos.mono fun z ⟨t, ht, hz⟩ => ?_
  rw [hz, holExt_ofReal T hM hA hθ h1 (h12.trans_lt h2) ht,
    holExt_ofReal T hM hA hθ (h1.trans_le h12) h2 ht]

/-- The aperture used at `z`: `ψ(z) = (θ + (π/2 - |arg z|))/2`. -/
def gluedAngle (θ : ℝ) (z : ℂ) : ℝ := (θ + (Real.pi / 2 - |arg z|)) / 2

variable (θ) in
/-- The glued extension `S(z) = holExt A ψ(z) z`, `ψ(z) = (θ + (π/2 - |arg z|))/2`, intended on
the full sector `holSector θ = {z ≠ 0, |arg z| < π/2 - θ}`. -/
def holExtFull {D : Submodule ℂ X} (A : D →ₗ[ℂ] X) (z : ℂ) : X →L[ℂ] X :=
  holExt A (gluedAngle θ z) z

lemma lt_gluedAngle {z : ℂ} (hz : z ∈ holSector θ) : θ < gluedAngle θ z := by
  have := hz.2; unfold gluedAngle; linarith

lemma gluedAngle_lt {z : ℂ} (hθ2 : θ < Real.pi / 2) : gluedAngle θ z < Real.pi / 2 := by
  have := abs_nonneg (arg z); unfold gluedAngle; linarith

lemma mem_holSector_gluedAngle {z : ℂ} (hz : z ∈ holSector θ) :
    z ∈ holSector (gluedAngle θ z) :=
  ⟨hz.1, by have := hz.2; unfold gluedAngle; linarith⟩

/-- Two admissible apertures give the same value at a common point. -/
theorem holExt_eq_holExt (T : C0Semigroup X) {M : ℝ} (hM : ∀ t : NNReal, ‖T t‖ ≤ M)
    (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ) {ψ ψ' : ℝ} (hθψ : θ < ψ)
    (hψ : ψ < Real.pi / 2) (hθψ' : θ < ψ') (hψ' : ψ' < Real.pi / 2) {z : ℂ}
    (hz : z ∈ holSector ψ) (hz' : z ∈ holSector ψ') :
    holExt T.negGen.toFun ψ z = holExt T.negGen.toFun ψ' z := by
  rcases le_total ψ ψ' with h | h
  · exact holExt_eq_of_sector T hM hA hθ hθψ h hψ' hz'
  · exact (holExt_eq_of_sector T hM hA hθ hθψ' h hψ hz).symm

/-- The glued extension agrees with `holExt A ψ` on `holSector ψ` for every admissible `ψ`. -/
theorem holExtFull_eq_holExt (T : C0Semigroup X) {M : ℝ} (hM : ∀ t : NNReal, ‖T t‖ ≤ M)
    (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ) {ψ : ℝ} (hθψ : θ < ψ)
    (hψ : ψ < Real.pi / 2) {z : ℂ} (hz : z ∈ holSector ψ) :
    holExtFull θ T.negGen.toFun z = holExt T.negGen.toFun ψ z := by
  have hzθ : z ∈ holSector θ := holSector_anti hθψ.le hz
  exact holExt_eq_holExt T hM hA hθ (lt_gluedAngle hzθ) (gluedAngle_lt (hθψ.trans hψ)) hθψ hψ
    (mem_holSector_gluedAngle hzθ) hz

/-- Holomorphy of the glued extension on the full sector. -/
theorem differentiableOn_holExtFull (T : C0Semigroup X) {M : ℝ}
    (hM : ∀ t : NNReal, ‖T t‖ ≤ M) (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ)
    (hθ2 : θ < Real.pi / 2) :
    DifferentiableOn ℂ (holExtFull θ T.negGen.toFun) (holSector θ) := by
  intro z hz
  set ψ := gluedAngle θ z
  have hθψ : θ < ψ := lt_gluedAngle hz
  have hψ : ψ < Real.pi / 2 := gluedAngle_lt hθ2
  have hU := isOpen_holSector (hθ.trans hθψ.le)
  have hzψ : z ∈ holSector ψ := mem_holSector_gluedAngle hz
  have hdiff : DifferentiableAt ℂ (holExt T.negGen.toFun ψ) z :=
    (differentiableOn_holExt hA hθ hθψ hψ).differentiableAt (hU.mem_nhds hzψ)
  refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hU.mem_nhds hzψ] with u hu
  exact holExtFull_eq_holExt T hM hA hθ hθψ hψ hu

/-- The glued extension agrees with `T` on `(0, ∞)`. -/
theorem holExtFull_ofReal (T : C0Semigroup X) {M : ℝ} (hM : ∀ t : NNReal, ‖T t‖ ≤ M)
    (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ) (hθ2 : θ < Real.pi / 2) {t : ℝ}
    (ht : 0 < t) : holExtFull θ T.negGen.toFun t = T t.toNNReal := by
  set ψ := (θ + Real.pi / 2) / 2
  have hθψ : θ < ψ := by simp only [ψ]; linarith
  have hψ : ψ < Real.pi / 2 := by simp only [ψ]; linarith
  rw [holExtFull_eq_holExt T hM hA hθ hθψ hψ (ofReal_mem_holSector hψ ht),
    holExt_ofReal T hM hA hθ hθψ hψ ht]

/-- The glued extension is bounded on every closed subsector `|arg z| ≤ β < π/2 - θ`. -/
theorem exists_norm_holExtFull_le (T : C0Semigroup X) {M : ℝ} (hM : ∀ t : NNReal, ‖T t‖ ≤ M)
    (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ) (hθ2 : θ < Real.pi / 2) {β : ℝ}
    (hβ : β < Real.pi / 2 - θ) :
    ∃ C, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ β → ‖holExtFull θ T.negGen.toFun z‖ ≤ C := by
  set β' := max β 0
  have hβ' : β' < Real.pi / 2 - θ := max_lt hβ (by linarith)
  set ψ := (θ + (Real.pi / 2 - β')) / 2
  have hθψ : θ < ψ := by simp only [ψ]; linarith
  have hψ : ψ < Real.pi / 2 := by simp only [ψ]; linarith [le_max_right β 0]
  have hβψ : β' < Real.pi / 2 - ψ := by simp only [ψ]; linarith
  obtain ⟨C, hC⟩ := exists_norm_holExt_le hA hθ hθψ hψ hβψ
  refine ⟨C, fun z hz0 hz => ?_⟩
  have hz' : |arg z| ≤ β' := hz.trans (le_max_left _ _)
  rw [holExtFull_eq_holExt T hM hA hθ hθψ hψ ⟨hz0, by linarith⟩]
  exact hC z hz0 hz'

/-- The semigroup law `S(z₁ + z₂) = S(z₁) S(z₂)` on the full sector. -/
theorem holExtFull_add (T : C0Semigroup X) {M : ℝ} (hM : ∀ t : NNReal, ‖T t‖ ≤ M)
    (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ) (hθ2 : θ < Real.pi / 2) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ holSector θ) (hz₂ : z₂ ∈ holSector θ) :
    holExtFull θ T.negGen.toFun (z₁ + z₂) =
      holExtFull θ T.negGen.toFun z₁ * holExtFull θ T.negGen.toFun z₂ := by
  set ψ := min (gluedAngle θ z₁) (gluedAngle θ z₂)
  have hθψ : θ < ψ := lt_min (lt_gluedAngle hz₁) (lt_gluedAngle hz₂)
  have hψ : ψ < Real.pi / 2 := (min_le_left _ _).trans_lt (gluedAngle_lt hθ2)
  have hψ0 : 0 ≤ ψ := hθ.trans hθψ.le
  have h1 : z₁ ∈ holSector ψ := holSector_anti (min_le_left _ _) (mem_holSector_gluedAngle hz₁)
  have h2 : z₂ ∈ holSector ψ := holSector_anti (min_le_right _ _) (mem_holSector_gluedAngle hz₂)
  have h12 := add_mem_holSector hψ0 hψ.le h1 h2
  rw [holExtFull_eq_holExt T hM hA hθ hθψ hψ h12, holExtFull_eq_holExt T hM hA hθ hθψ hψ h1,
    holExtFull_eq_holExt T hM hA hθ hθψ hψ h2]
  exact holExt_add T hM hA hθ hθψ hψ h1 h2

/-- **The holomorphic extension to the full sector.** Let `T(t) = e^{-tA}` be a bounded
`C₀`-semigroup on a complex Banach space whose negative generator is sectorial of angle
`0 ≤ θ < π/2`. The glued function `holExtFull` is holomorphic on the sector
`{z ≠ 0, |arg z| < π/2 - θ}`, agrees with `T` on `(0, ∞)`, is bounded on every closed subsector
`|arg z| ≤ β < π/2 - θ`, and satisfies `S(z₁ + z₂) = S(z₁) S(z₂)` there. -/
theorem holomorphic_extension_full_sector (T : C0Semigroup X) {M : ℝ}
    (hM : ∀ t : NNReal, ‖T t‖ ≤ M) (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ)
    (hθ2 : θ < Real.pi / 2) :
    DifferentiableOn ℂ (holExtFull θ T.negGen.toFun) (holSector θ) ∧
    (∀ t : ℝ, 0 < t → holExtFull θ T.negGen.toFun t = T t.toNNReal) ∧
    (∀ β : ℝ, β < Real.pi / 2 - θ →
      ∃ C, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ β → ‖holExtFull θ T.negGen.toFun z‖ ≤ C) ∧
    (∀ z₁ ∈ holSector θ, ∀ z₂ ∈ holSector θ, holExtFull θ T.negGen.toFun (z₁ + z₂) =
      holExtFull θ T.negGen.toFun z₁ * holExtFull θ T.negGen.toFun z₂) :=
  ⟨differentiableOn_holExtFull T hM hA hθ hθ2,
    fun _ ht => holExtFull_ofReal T hM hA hθ hθ2 ht,
    fun _ hβ => exists_norm_holExtFull_le T hM hA hθ hθ2 hβ,
    fun _ hz₁ _ hz₂ => holExtFull_add T hM hA hθ hθ2 hz₁ hz₂⟩

/-- **Strong continuity at `0` within closed subsectors.** For `β < π/2 - θ` and `x ∈ X`,
`S(z) x → x` as `z → 0` with `z ≠ 0`, `|arg z| ≤ β`. -/
theorem tendsto_holExtFull_apply (T : C0Semigroup X) {M : ℝ} (hM : ∀ t : NNReal, ‖T t‖ ≤ M)
    (hA : IsSectorial T.negGen.toFun θ Msec) (hθ : 0 ≤ θ) (hθ2 : θ < Real.pi / 2) {β : ℝ}
    (hβ : β < Real.pi / 2 - θ) (x : X) :
    Tendsto (fun z => holExtFull θ T.negGen.toFun z x)
      (𝓝[{z : ℂ | z ≠ 0 ∧ |arg z| ≤ β}] 0) (𝓝 x) := by
  set S := holExtFull θ T.negGen.toFun
  obtain ⟨C, hC⟩ := exists_norm_holExtFull_le T hM hA hθ hθ2 hβ
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε' : 0 < ε / (2 * (C' + 1)) := by positivity
  -- choose `s > 0` with `‖T(s) x - x‖ < ε / (2 (C' + 1))`
  have hev := (Metric.tendsto_nhds.1 (DefectSufficiency.tendsto_nhdsGT_zero T x)) _ hε'
  obtain ⟨s, hs1, hs0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hs0' : (0 : ℝ) < s := hs0
  rw [dist_eq_norm] at hs1
  have hsS : (s : ℂ) ∈ holSector θ := ofReal_mem_holSector hθ2 hs0'
  -- continuity of `z ↦ S(z) x` at `s`
  have hcont : ContinuousAt (fun z => S z x) s := by
    have hd := (differentiableOn_holExtFull T hM hA hθ hθ2).differentiableAt
      ((isOpen_holSector hθ).mem_nhds hsS)
    exact (ContinuousLinearMap.apply ℂ X x).continuous.continuousAt.comp hd.continuousAt
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun {z} hz hzd => ?_⟩
  obtain ⟨hz0, hzβ⟩ := hz
  have hzS : z ∈ holSector θ := ⟨hz0, by linarith⟩
  have hSs : S s = T s.toNNReal := holExtFull_ofReal T hM hA hθ hθ2 hs0'
  have hadd : S (z + s) = S z * S s := holExtFull_add T hM hA hθ hθ2 hzS hsS
  have h2 : ‖S (z + s) x - T s.toNNReal x‖ < ε / 2 := by
    have := hδc (x := z + s) (by rw [dist_eq_norm, add_sub_cancel_right]; simpa using hzd)
    rwa [dist_eq_norm, hSs] at this
  have hz1 : ‖S z‖ ≤ C' := (hC z hz0 hzβ).trans (le_max_left _ _)
  have e : S z x - x = S z (x - T s.toNNReal x) + (S (z + s) x - T s.toNNReal x) +
      (T s.toNNReal x - x) := by
    rw [hadd, hSs, mul_app, map_sub]; abel
  rw [dist_eq_norm, e]
  have h1 : ‖S z (x - T s.toNNReal x)‖ ≤ C' * ‖T s.toNNReal x - x‖ := by
    rw [← norm_neg (T s.toNNReal x - x), neg_sub]
    exact (S z).le_of_opNorm_le hz1 _
  have h3 : (C' + 1) * ‖T s.toNNReal x - x‖ ≤ (C' + 1) * (ε / (2 * (C' + 1))) :=
    mul_le_mul_of_nonneg_left hs1.le (by positivity)
  have h4 : (C' + 1) * (ε / (2 * (C' + 1))) = ε / 2 := by field_simp
  calc ‖S z (x - T s.toNNReal x) + (S (z + s) x - T s.toNNReal x) + (T s.toNNReal x - x)‖
      ≤ ‖S z (x - T s.toNNReal x)‖ + ‖S (z + s) x - T s.toNNReal x‖ +
          ‖T s.toNNReal x - x‖ := norm_add₃_le
    _ < ε := by nlinarith

end Gluing

end

end BeurlingKatoRevisited.LocalNecessityAndGluing
