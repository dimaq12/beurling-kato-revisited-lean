/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Invariance under equivalent renormings and sharpness of the single-power condition

Let `X` be a normed space and let `S : X ≃L Y` be a continuous linear isomorphism onto a normed
space `Y`. The formula `‖x‖' := ‖S x‖` defines a norm on `X` equivalent to `‖·‖`, and every norm on
`X` that is equivalent to `‖·‖` arises in this way (take `Y` to be `X` with the new norm). The
operator norm of `B : X →L X` for `‖·‖'` is `‖S B S⁻¹‖`; we write `conj S B` for
`S B S⁻¹` and prove that `‖conj S B‖` is the least constant `C ≥ 0` with `‖S (B x)‖ ≤ C ‖S x‖`.

## Statements

* `norm_conj_le_of_bounds`, `norm_le_norm_conj_of_bounds`: if `c₁ ‖x‖ ≤ ‖S x‖ ≤ c₂ ‖x‖`, then
  `‖B‖' ≤ (c₂ / c₁) ‖B‖` and `‖B‖ ≤ (c₂ / c₁) ‖B‖'`.
* `forall_norm_conj_le_of_forall_norm_le`: a uniform bound `‖B_N(t)‖ ≤ C η ^ N` transfers to
  `‖B_N(t)‖' ≤ (c₂ / c₁) C η ^ N`.
* `powerLimsup_sup_conj_eq`, `powerLiminf_sup_conj_eq`, `tendsto_power_sup_conj_iff`: for an
  arbitrary family `B_N(t)` the upper and lower exponential rates
  `limsup / liminf_N (sup_t ‖B_N(t)‖)^{1/N}` (computed in `ℝ≥0∞`, so no boundedness assumption is
  needed) coincide for `‖·‖` and `‖·‖'`, and so does the limit when it exists.
* `tendsto_norm_one_sub_exp_neg_smul`: in a complete normed algebra, `‖1 - exp (-t A)‖ → 0` as
  `t → 0`; `tendsto_norm_conj_one_sub_exp_neg_smul` gives the same for every equivalent norm. In
  particular, for a bounded generator `A` (e.g. on a finite-dimensional space) one always has
  `lim_{t ↓ 0} ‖I - e^{-tA}‖' = 0`, so a small-time violation of the bound `2` is impossible.
* The explicit global example on `ℂ²`: `A = diag(0,1)`, `T(t) = e^{-tA} = diag(1, e^{-t})`,
  a contraction semigroup for the Euclidean norm with `sup_{t > 0} ‖I - T(t)‖ = 1 ≤ 2`, and the
  equivalent norm
  `‖x‖' = ‖S x‖` with `S = [[1, 3], [0, 1]]`. For `N ≥ 1` and `t ≥ 0` one has the exact formula
  `‖(I - T(t))^N‖' = (1 - e^{-t})^N √10`; hence `‖I - T(log 4)‖' = (3/4) √10 > 2`
  (the single-power zero-two condition for `w(z) = 1 - z` is violated for `‖·‖'`), while
  `sup_{t > 0} ‖(I - T(t))^N‖' = √10` for every `N ≥ 1`, so
  `(sup_{t > 0} ‖(I - T(t))^N‖')^{1/N} = 10^{1/(2N)} → 1 < 2`. The identity `T(t) = e^{-tA}` is
  proved both for matrices and for operators (`semigroupMatrix_eq_exp`, `semigroup_eq_exp`).
-/

open Filter Topology
open scoped ENNReal NNReal

namespace BeurlingKatoRevisited.RenormingSharpness

/-! ### Conjugation by an isomorphism -/

section Conj

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The operator `S B S⁻¹` of an operator `B` on `E` by an isomorphism `S : E ≃L F`. Its operator
norm is the operator norm of `B` for the norm `x ↦ ‖S x‖` on `E`. -/
def conj (S : E ≃L[𝕜] F) (B : E →L[𝕜] E) : F →L[𝕜] F :=
  (S : E →L[𝕜] F).comp (B.comp (S.symm : F →L[𝕜] E))

/-- Evaluation of `S B S⁻¹`. -/
@[simp]
theorem conj_apply (S : E ≃L[𝕜] F) (B : E →L[𝕜] E) (y : F) :
    conj S B y = S (B (S.symm y)) := rfl

/-- `S B S⁻¹` maps `S x` to `S (B x)`. -/
theorem conj_apply_apply (S : E ≃L[𝕜] F) (B : E →L[𝕜] E) (x : E) :
    conj S B (S x) = S (B x) := by simp

/-- Conjugation preserves the identity. -/
@[simp]
theorem conj_one (S : E ≃L[𝕜] F) : conj S 1 = 1 := by
  ext y; simp

/-- Conjugation is multiplicative. -/
theorem conj_mul (S : E ≃L[𝕜] F) (B C : E →L[𝕜] E) :
    conj S (B * C) = conj S B * conj S C := by
  ext y; simp

/-- Conjugation is additive. -/
theorem conj_sub (S : E ≃L[𝕜] F) (B C : E →L[𝕜] E) :
    conj S (B - C) = conj S B - conj S C := by
  ext y; simp

/-- Conjugation commutes with scalar multiplication. -/
theorem conj_smul (S : E ≃L[𝕜] F) (c : 𝕜) (B : E →L[𝕜] E) :
    conj S (c • B) = c • conj S B := by
  ext y; simp

/-- Conjugation commutes with powers. -/
theorem conj_pow (S : E ≃L[𝕜] F) (B : E →L[𝕜] E) (N : ℕ) :
    conj S (B ^ N) = conj S B ^ N := by
  induction N with
  | zero => simp
  | succ n ih => rw [pow_succ, conj_mul, ih, pow_succ]

/-- `‖conj S B‖` dominates the ratio `‖S (B x)‖ / ‖S x‖`. -/
theorem norm_apply_le_norm_conj_mul (S : E ≃L[𝕜] F) (B : E →L[𝕜] E) (x : E) :
    ‖S (B x)‖ ≤ ‖conj S B‖ * ‖S x‖ := by
  rw [← conj_apply_apply]; exact (conj S B).le_opNorm _

/-- `‖conj S B‖` is the least constant `C ≥ 0` with `‖S (B x)‖ ≤ C ‖S x‖` for all `x`, i.e. it is
the operator norm of `B` for the norm `x ↦ ‖S x‖`. -/
theorem norm_conj_le_of_forall {S : E ≃L[𝕜] F} {B : E →L[𝕜] E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖S (B x)‖ ≤ C * ‖S x‖) : ‖conj S B‖ ≤ C := by
  refine (conj S B).opNorm_le_bound hC fun y => ?_
  simpa using h (S.symm y)

/-- Crude bound `‖S B S⁻¹‖ ≤ ‖S‖ ‖S⁻¹‖ ‖B‖`. -/
theorem norm_conj_le (S : E ≃L[𝕜] F) (B : E →L[𝕜] E) :
    ‖conj S B‖ ≤ ‖(S : E →L[𝕜] F)‖ * ‖(S.symm : F →L[𝕜] E)‖ * ‖B‖ := by
  unfold conj
  calc _ ≤ ‖(S : E →L[𝕜] F)‖ * ‖B.comp (S.symm : F →L[𝕜] E)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(S : E →L[𝕜] F)‖ * (‖B‖ * ‖(S.symm : F →L[𝕜] E)‖) := by
        gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = _ := by ring

/-- The bound `norm_conj_le` in `ℝ≥0∞`. -/
theorem enorm_conj_le (S : E ≃L[𝕜] F) (B : E →L[𝕜] E) :
    ‖conj S B‖ₑ ≤ ‖(S : E →L[𝕜] F)‖ₑ * ‖(S.symm : F →L[𝕜] E)‖ₑ * ‖B‖ₑ := by
  simp only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  exact_mod_cast norm_conj_le S B

/-- Conjugating back by `S⁻¹` recovers the operator. -/
@[simp]
theorem conj_symm_conj (S : E ≃L[𝕜] F) (B : E →L[𝕜] E) : conj S.symm (conj S B) = B := by
  ext x; simp

/-- Renorming bound: if `c₁ ‖x‖ ≤ ‖S x‖ ≤ c₂ ‖x‖` then `‖B‖' ≤ (c₂ / c₁) ‖B‖`, where
`‖B‖' = ‖conj S B‖` is the operator norm for `‖x‖' = ‖S x‖`. -/
theorem norm_conj_le_of_bounds {S : E ≃L[𝕜] F} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : ∀ x, c₁ * ‖x‖ ≤ ‖S x‖) (h₂ : ∀ x, ‖S x‖ ≤ c₂ * ‖x‖) (B : E →L[𝕜] E) :
    ‖conj S B‖ ≤ c₂ / c₁ * ‖B‖ := by
  refine norm_conj_le_of_forall (by positivity) fun x => ?_
  calc ‖S (B x)‖ ≤ c₂ * ‖B x‖ := h₂ _
    _ ≤ c₂ * (‖B‖ * ‖x‖) := by gcongr; exact B.le_opNorm x
    _ ≤ c₂ * (‖B‖ * (‖S x‖ / c₁)) := by
        gcongr; rw [le_div_iff₀ hc₁, mul_comm]; exact h₁ x
    _ = c₂ / c₁ * ‖B‖ * ‖S x‖ := by field_simp

/-- Reverse renorming bound: if `c₁ ‖x‖ ≤ ‖S x‖ ≤ c₂ ‖x‖` then `‖B‖ ≤ (c₂ / c₁) ‖B‖'`. -/
theorem norm_le_norm_conj_of_bounds {S : E ≃L[𝕜] F} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : ∀ x, c₁ * ‖x‖ ≤ ‖S x‖) (h₂ : ∀ x, ‖S x‖ ≤ c₂ * ‖x‖) (B : E →L[𝕜] E) :
    ‖B‖ ≤ c₂ / c₁ * ‖conj S B‖ := by
  refine B.opNorm_le_bound (by positivity) fun x => ?_
  calc ‖B x‖ ≤ ‖S (B x)‖ / c₁ := by rw [le_div_iff₀ hc₁, mul_comm]; exact h₁ _
    _ ≤ ‖conj S B‖ * ‖S x‖ / c₁ := by gcongr; exact norm_apply_le_norm_conj_mul S B x
    _ ≤ ‖conj S B‖ * (c₂ * ‖x‖) / c₁ := by gcongr; exact h₂ x
    _ = c₂ / c₁ * ‖conj S B‖ * ‖x‖ := by field_simp

/-- Transfer of uniform power bounds: if `‖B_N(t)‖ ≤ C η ^ N` for all `N` and `t`, then
`‖B_N(t)‖' ≤ (c₂ / c₁) C η ^ N`. -/
theorem forall_norm_conj_le_of_forall_norm_le {ι : Type*} {S : E ≃L[𝕜] F} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (h₁ : ∀ x, c₁ * ‖x‖ ≤ ‖S x‖) (h₂ : ∀ x, ‖S x‖ ≤ c₂ * ‖x‖)
    (B : ℕ → ι → E →L[𝕜] E) {C η : ℝ} (hB : ∀ N t, ‖B N t‖ ≤ C * η ^ N) (N : ℕ) (t : ι) :
    ‖conj S (B N t)‖ ≤ c₂ / c₁ * C * η ^ N := by
  rw [mul_assoc]
  exact (norm_conj_le_of_bounds hc₁ hc₂ h₁ h₂ _).trans (by gcongr; exact hB N t)

end Conj

/-! ### Exponential rates -/

section Rates

/-- The upper exponential rate `limsup_N a_N ^ (1 / N)` of a sequence in `ℝ≥0∞`. -/
noncomputable def powerLimsup (a : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  limsup (fun N : ℕ => a N ^ (1 / (N : ℝ))) atTop

/-- The lower exponential rate `liminf_N a_N ^ (1 / N)` of a sequence in `ℝ≥0∞`. -/
noncomputable def powerLiminf (a : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  liminf (fun N : ℕ => a N ^ (1 / (N : ℝ))) atTop

/-- For a constant `0 < K < ∞`, `K ^ (1 / N) → 1`. -/
theorem tendsto_rpow_one_div_nat {K : ℝ≥0∞} (h0 : K ≠ 0) (htop : K ≠ ∞) :
    Tendsto (fun N : ℕ => K ^ (1 / (N : ℝ))) atTop (𝓝 1) := by
  have hk : 0 < K.toReal := ENNReal.toReal_pos h0 htop
  have hK : K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal htop).symm
  have hR : Tendsto (fun N : ℕ => K.toReal ^ (1 / (N : ℝ))) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := K.toReal)).rpow tendsto_one_div_atTop_nhds_zero_nat
      (Or.inl hk.ne')
    simpa using this
  have := (ENNReal.tendsto_ofReal hR)
  rw [ENNReal.ofReal_one] at this
  refine this.congr fun N => ?_
  rw [hK, ENNReal.ofReal_rpow_of_pos hk, ENNReal.toReal_ofReal hk.le]

/-- If `b_N ≤ K a_N` with a finite constant `K`, then the upper rate of `b` is at most that of
`a`. -/
theorem powerLimsup_le_of_le {a b : ℕ → ℝ≥0∞} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h : ∀ N, b N ≤ K * a N) : powerLimsup b ≤ powerLimsup a := by
  have hK1 : K + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hK, ENNReal.one_ne_top⟩
  have hK0 : K + 1 ≠ 0 := by simp
  have hu := tendsto_rpow_one_div_nat hK0 hK1
  have hle : ∀ N : ℕ, b N ^ (1 / (N : ℝ)) ≤
      (K + 1) ^ (1 / (N : ℝ)) * a N ^ (1 / (N : ℝ)) := by
    intro N
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    gcongr
    exact (h N).trans (by gcongr; exact le_self_add)
  unfold powerLimsup
  calc limsup (fun N : ℕ => b N ^ (1 / (N : ℝ))) atTop
      ≤ limsup ((fun N : ℕ => (K + 1) ^ (1 / (N : ℝ))) * fun N : ℕ => a N ^ (1 / (N : ℝ)))
          atTop := limsup_le_limsup (Eventually.of_forall hle)
    _ ≤ limsup (fun N : ℕ => (K + 1) ^ (1 / (N : ℝ))) atTop *
          limsup (fun N : ℕ => a N ^ (1 / (N : ℝ))) atTop :=
        ENNReal.limsup_mul_le' (Or.inl (by rw [hu.limsup_eq]; exact one_ne_zero))
          (Or.inl (by rw [hu.limsup_eq]; exact ENNReal.one_ne_top))
    _ = _ := by rw [hu.limsup_eq, one_mul]

/-- If `b_N ≤ K a_N` with a finite constant `K`, then the lower rate of `b` is at most that of
`a`. -/
theorem powerLiminf_le_of_le {a b : ℕ → ℝ≥0∞} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h : ∀ N, b N ≤ K * a N) : powerLiminf b ≤ powerLiminf a := by
  have hK1 : K + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hK, ENNReal.one_ne_top⟩
  have hK0 : K + 1 ≠ 0 := by simp
  have hu := tendsto_rpow_one_div_nat hK0 hK1
  have hle : ∀ N : ℕ, b N ^ (1 / (N : ℝ)) ≤
      (K + 1) ^ (1 / (N : ℝ)) * a N ^ (1 / (N : ℝ)) := by
    intro N
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    gcongr
    exact (h N).trans (by gcongr; exact le_self_add)
  unfold powerLiminf
  calc liminf (fun N : ℕ => b N ^ (1 / (N : ℝ))) atTop
      ≤ liminf ((fun N : ℕ => (K + 1) ^ (1 / (N : ℝ))) * fun N : ℕ => a N ^ (1 / (N : ℝ)))
          atTop := liminf_le_liminf (Eventually.of_forall hle)
    _ ≤ limsup (fun N : ℕ => (K + 1) ^ (1 / (N : ℝ))) atTop *
          liminf (fun N : ℕ => a N ^ (1 / (N : ℝ))) atTop :=
        ENNReal.liminf_mul_le (Or.inl (by rw [hu.limsup_eq]; exact one_ne_zero))
          (Or.inl (by rw [hu.limsup_eq]; exact ENNReal.one_ne_top))
    _ = _ := by rw [hu.limsup_eq, one_mul]

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- `sup_t ‖S B(t) S⁻¹‖ ≤ ‖S‖ ‖S⁻¹‖ sup_t ‖B(t)‖` in `ℝ≥0∞`. -/
theorem iSup_enorm_conj_le {ι : Type*} (S : E ≃L[𝕜] F) (B : ι → E →L[𝕜] E) :
    ⨆ t, ‖conj S (B t)‖ₑ ≤
      ‖(S : E →L[𝕜] F)‖ₑ * ‖(S.symm : F →L[𝕜] E)‖ₑ * ⨆ t, ‖B t‖ₑ :=
  iSup_le fun t => (enorm_conj_le S (B t)).trans (by gcongr; exact le_iSup (fun t => ‖B t‖ₑ) t)

/-- Invariance of the upper rate `limsup_N (sup_t ‖B_N(t)‖)^{1/N}` under the renorming
`‖x‖' = ‖S x‖`. -/
theorem powerLimsup_sup_conj_eq {ι : Type*} (S : E ≃L[𝕜] F) (B : ℕ → ι → E →L[𝕜] E) :
    powerLimsup (fun N => ⨆ t, ‖conj S (B N t)‖ₑ) = powerLimsup (fun N => ⨆ t, ‖B N t‖ₑ) := by
  apply le_antisymm
  · exact powerLimsup_le_of_le (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)
      fun N => iSup_enorm_conj_le S (B N)
  · refine powerLimsup_le_of_le (K := ‖(S.symm : F →L[𝕜] E)‖ₑ * ‖((S.symm).symm : E →L[𝕜] F)‖ₑ)
      (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) fun N => ?_
    have := iSup_enorm_conj_le S.symm (fun t => conj S (B N t))
    simpa using this

/-- Invariance of the lower rate `liminf_N (sup_t ‖B_N(t)‖)^{1/N}` under the renorming
`‖x‖' = ‖S x‖`. -/
theorem powerLiminf_sup_conj_eq {ι : Type*} (S : E ≃L[𝕜] F) (B : ℕ → ι → E →L[𝕜] E) :
    powerLiminf (fun N => ⨆ t, ‖conj S (B N t)‖ₑ) = powerLiminf (fun N => ⨆ t, ‖B N t‖ₑ) := by
  apply le_antisymm
  · exact powerLiminf_le_of_le (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)
      fun N => iSup_enorm_conj_le S (B N)
  · refine powerLiminf_le_of_le (K := ‖(S.symm : F →L[𝕜] E)‖ₑ * ‖((S.symm).symm : E →L[𝕜] F)‖ₑ)
      (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) fun N => ?_
    have := iSup_enorm_conj_le S.symm (fun t => conj S (B N t))
    simpa using this

/-- The limit `lim_N (sup_t ‖B_N(t)‖)^{1/N}` exists for `‖·‖'` iff it exists for `‖·‖`, with the
same value. -/
theorem tendsto_power_sup_conj_iff {ι : Type*} (S : E ≃L[𝕜] F) (B : ℕ → ι → E →L[𝕜] E)
    (L : ℝ≥0∞) :
    Tendsto (fun N : ℕ => (⨆ t, ‖conj S (B N t)‖ₑ) ^ (1 / (N : ℝ))) atTop (𝓝 L) ↔
      Tendsto (fun N : ℕ => (⨆ t, ‖B N t‖ₑ) ^ (1 / (N : ℝ))) atTop (𝓝 L) := by
  have h1 := powerLimsup_sup_conj_eq S B
  have h2 := powerLiminf_sup_conj_eq S B
  unfold powerLimsup at h1
  unfold powerLiminf at h2
  constructor
  · intro h
    exact tendsto_of_liminf_eq_limsup (h2 ▸ h.liminf_eq) (h1 ▸ h.limsup_eq)
  · intro h
    exact tendsto_of_liminf_eq_limsup (h2.symm ▸ h.liminf_eq) (h1.symm ▸ h.limsup_eq)

end Rates

/-! ### Small-time behaviour for bounded generators -/

section SmallTime

variable {𝕂 : Type*} [RCLike 𝕂]

/-- For every element `A` of a complete normed algebra, `‖1 - exp (-t A)‖ → 0` as `t → 0`. -/
theorem tendsto_norm_one_sub_exp_neg_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) :
    Tendsto (fun t : 𝕂 => ‖1 - NormedSpace.exp (-(t • A))‖) (𝓝 0) (𝓝 0) := by
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ 𝕂 𝔸
  have hc : Continuous (fun t : 𝕂 => 1 - NormedSpace.exp (-(t • A))) :=
    continuous_const.sub (NormedSpace.exp_continuous.comp (by fun_prop))
  simpa [NormedSpace.exp_zero] using (hc.tendsto 0).norm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕂 F]

/-- For a bounded generator `A` and any equivalent norm `‖x‖' = ‖S x‖`,
`‖I - e^{-tA}‖' → 0` as `t ↓ 0`. -/
theorem tendsto_norm_conj_one_sub_exp_neg_smul (S : E ≃L[𝕂] F) (A : E →L[𝕂] E) :
    Tendsto (fun t : ℝ => ‖conj S (1 - NormedSpace.exp (-((t : 𝕂) • A)))‖) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => ‖1 - NormedSpace.exp (-((t : 𝕂) • A))‖) (𝓝 0) (𝓝 0) :=
    (tendsto_norm_one_sub_exp_neg_smul (𝕂 := 𝕂) A).comp
      ((RCLike.continuous_ofReal (K := 𝕂)).tendsto' 0 0 (by simp))
  have h1 := (h0.const_mul (‖(S : E →L[𝕂] F)‖ * ‖(S.symm : F →L[𝕂] E)‖)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [mul_zero] at h1
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => norm_conj_le S _) h1

/-- Consequently a bounded generator never violates the bound `2 = ‖1 - z‖_∞` for small times:
for any equivalent norm and any `ε > 0` (for instance `ε = 2`), `‖I - e^{-tA}‖' < ε` for all
sufficiently small `t > 0`. -/
theorem eventually_norm_conj_one_sub_exp_neg_smul_lt (S : E ≃L[𝕂] F) (A : E →L[𝕂] E)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (t : ℝ) in 𝓝[>] 0, ‖conj S (1 - NormedSpace.exp (-((t : 𝕂) • A)))‖ < ε :=
  (tendsto_norm_conj_one_sub_exp_neg_smul S A).eventually (gt_mem_nhds hε)

end SmallTime

/-! ### The explicit example on `ℂ²` -/

section Example

open Matrix

/-- The generator `A = diag(0, 1)`. -/
noncomputable def genMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- The semigroup `T(t) = diag(1, e^{-t})`. -/
noncomputable def semigroupMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, (Real.exp (-t) : ℂ)]

/-- The shear `S = [[1, 3], [0, 1]]` defining the equivalent norm `‖x‖' = ‖S x‖`. -/
noncomputable def shearMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![1, 3; 0, 1]

/-- The inverse shear `S⁻¹ = [[1, -3], [0, 1]]`. -/
noncomputable def shearInvMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![1, -3; 0, 1]

/-- The rank-one matrix `S A S⁻¹ = [[0, 3], [0, 1]]`. -/
noncomputable def conjGenMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 3; 0, 1]

/-- `S⁻¹ S = I`. -/
theorem shearInvMatrix_mul_shearMatrix : shearInvMatrix * shearMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shearInvMatrix, shearMatrix, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- `S S⁻¹ = I`. -/
theorem shearMatrix_mul_shearInvMatrix : shearMatrix * shearInvMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shearInvMatrix, shearMatrix, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- `A` is idempotent. -/
theorem genMatrix_mul_self : genMatrix * genMatrix = genMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [genMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- `S A S⁻¹ = [[0, 3], [0, 1]]`. -/
theorem shear_conj_genMatrix : shearMatrix * genMatrix * shearInvMatrix = conjGenMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shearInvMatrix, shearMatrix, genMatrix,
    conjGenMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- `I - T(t) = (1 - e^{-t}) A` (matrix form). -/
theorem one_sub_semigroupMatrix (t : ℝ) :
    1 - semigroupMatrix t = (((1 - Real.exp (-t) : ℝ)) : ℂ) • genMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [semigroupMatrix, genMatrix]

/-- Semigroup law (matrix form). -/
theorem semigroupMatrix_add (s t : ℝ) :
    semigroupMatrix (s + t) = semigroupMatrix s * semigroupMatrix t := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [semigroupMatrix, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add, mul_comm]

/-- `T(0) = I` (matrix form). -/
theorem semigroupMatrix_zero : semigroupMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [semigroupMatrix]

/-- `T(t) = e^{-tA}` as matrices. -/
theorem semigroupMatrix_eq_exp (t : ℝ) :
    semigroupMatrix t = NormedSpace.exp (-((t : ℂ) • genMatrix)) := by
  have hA : genMatrix = Matrix.diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [genMatrix]
  rw [hA, ← Matrix.diagonal_smul, Matrix.diagonal_neg, Matrix.exp_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [semigroupMatrix, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

local notation "E2" => EuclideanSpace ℂ (Fin 2)
local notation "toE" => toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)

/-- The generator `A = diag(0, 1)` as an operator on `ℂ²` with the Euclidean norm. -/
noncomputable def gen : E2 →L[ℂ] E2 := toE genMatrix

/-- The semigroup `T(t) = diag(1, e^{-t})` on `ℂ²`. -/
noncomputable def semigroup (t : ℝ) : E2 →L[ℂ] E2 := toE (semigroupMatrix t)

/-- The shear isomorphism `S`; the renormed norm is `‖x‖' = ‖S x‖`. -/
noncomputable def shear : E2 ≃L[ℂ] E2 :=
  ContinuousLinearEquiv.equivOfInverse (toE shearMatrix) (toE shearInvMatrix)
    (fun x => by
      rw [← mul_apply_eq_comp, ← map_mul, shearInvMatrix_mul_shearMatrix, map_one]
      rfl)
    (fun x => by
      rw [← mul_apply_eq_comp, ← map_mul, shearMatrix_mul_shearInvMatrix, map_one]
      rfl)

/-- Conjugation by the shear in matrix form. -/
theorem conj_shear_toEuclideanCLM (M : Matrix (Fin 2) (Fin 2) ℂ) :
    conj shear (toE M) = toE (shearMatrix * M * shearInvMatrix) := by
  rw [map_mul, map_mul, mul_assoc]
  rfl

/-- Semigroup law `T(s + t) = T(s) T(t)`. -/
theorem semigroup_add (s t : ℝ) : semigroup (s + t) = semigroup s * semigroup t := by
  rw [semigroup, semigroupMatrix_add, map_mul]; rfl

/-- `T(0) = I`. -/
theorem semigroup_zero : semigroup 0 = 1 := by
  rw [semigroup, semigroupMatrix_zero, map_one]

/-- `T(t) = e^{-tA}` as operators on `ℂ²`. -/
theorem semigroup_eq_exp (t : ℝ) : semigroup t = NormedSpace.exp (-((t : ℂ) • gen)) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : Algebra ℚ (E2 →L[ℂ] E2) := Algebra.compHom _ (algebraMap ℚ ℂ)
  have hc : Continuous (toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) :=
    LinearMap.continuous_of_finiteDimensional
      (toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)).toAlgEquiv.toLinearEquiv.toLinearMap
  have h := NormedSpace.map_exp _ hc (-((t : ℂ) • genMatrix))
  rw [map_neg, map_smul] at h
  rw [semigroup, gen, ← h]
  congr 1
  exact semigroupMatrix_eq_exp t

/-- `I - T(t) = (1 - e^{-t}) A`. -/
theorem one_sub_semigroup (t : ℝ) :
    1 - semigroup t = (((1 - Real.exp (-t) : ℝ)) : ℂ) • gen := by
  rw [semigroup, gen, ← map_one toE, ← map_sub, one_sub_semigroupMatrix, map_smul]

/-- `A^N = A` for `N ≥ 1`. -/
theorem gen_pow {N : ℕ} (hN : 1 ≤ N) : gen ^ N = gen := by
  induction N, hN using Nat.le_induction with
  | base => exact pow_one _
  | succ n _ ih => rw [pow_succ, ih, gen, ← map_mul, genMatrix_mul_self]

/-- `(I - T(t))^N = (1 - e^{-t})^N A` for `N ≥ 1`. -/
theorem one_sub_semigroup_pow (t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (1 - semigroup t) ^ N = (((1 - Real.exp (-t) : ℝ)) : ℂ) ^ N • gen := by
  rw [one_sub_semigroup, smul_pow, gen_pow hN]

/-- `S A S⁻¹` as an operator. -/
theorem conj_shear_gen : conj shear gen = toE conjGenMatrix := by
  rw [gen, conj_shear_toEuclideanCLM, shear_conj_genMatrix]

/-- `‖S A S⁻¹‖ = √10` (the rank-one matrix `[[0, 3], [0, 1]]`). -/
theorem norm_conjGen : ‖toE conjGenMatrix‖ = √10 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    simp [conjGenMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  · have h := (toE conjGenMatrix).le_opNorm (EuclideanSpace.single 1 (1 : ℂ))
    rw [PiLp.norm_single, norm_one, mul_one] at h
    refine le_trans (le_of_eq ?_) h
    rw [EuclideanSpace.norm_eq]
    simp [conjGenMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

/-- `‖A‖ = 1` for the Euclidean norm. -/
theorem norm_gen : ‖gen‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, one_mul]
    apply Real.sqrt_le_sqrt
    simp [gen, genMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have h := gen.le_opNorm (EuclideanSpace.single 1 (1 : ℂ))
    rw [PiLp.norm_single, norm_one, mul_one] at h
    refine le_trans (le_of_eq ?_) h
    rw [EuclideanSpace.norm_eq]
    simp [gen, genMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `T(t)` is a contraction for the Euclidean norm, `t ≥ 0`. -/
theorem norm_semigroup_le_one {t : ℝ} (ht : 0 ≤ t) : ‖semigroup t‖ ≤ 1 := by
  have he0 : 0 < Real.exp (-t) := Real.exp_pos _
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, one_mul]
  apply Real.sqrt_le_sqrt
  simp [semigroup, semigroupMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Complex.norm_exp]
  have : Real.exp (-t) ^ 2 ≤ 1 := pow_le_one₀ he0.le he1
  nlinarith [sq_nonneg ‖x 1‖]

/-- `0 ≤ 1 - e^{-t}` for `t ≥ 0`. -/
theorem one_sub_exp_neg_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) :=
  sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))

/-- `‖I - T(t)‖ = 1 - e^{-t} ≤ 1` for the Euclidean norm, `t ≥ 0`. -/
theorem norm_one_sub_semigroup {t : ℝ} (ht : 0 ≤ t) :
    ‖1 - semigroup t‖ = 1 - Real.exp (-t) := by
  rw [one_sub_semigroup, norm_smul, norm_gen, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (one_sub_exp_neg_nonneg ht)]

/-- Exact renormed norms: `‖(I - T(t))^N‖' = (1 - e^{-t})^N √10` for `N ≥ 1`, `t ≥ 0`. -/
theorem norm_conj_shear_one_sub_semigroup_pow {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N) :
    ‖conj shear ((1 - semigroup t) ^ N)‖ = (1 - Real.exp (-t)) ^ N * √10 := by
  rw [one_sub_semigroup_pow t hN, conj_smul, conj_shear_gen, norm_smul, norm_conjGen, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (one_sub_exp_neg_nonneg ht)]

/-- The uniform power bound `‖(I - T(t))^N‖' ≤ √10` for all `N ≥ 1`, `t ≥ 0`. -/
theorem norm_conj_shear_one_sub_semigroup_pow_le {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N) :
    ‖conj shear ((1 - semigroup t) ^ N)‖ ≤ √10 := by
  rw [norm_conj_shear_one_sub_semigroup_pow ht hN]
  have h0 := one_sub_exp_neg_nonneg ht
  have h1 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
  calc (1 - Real.exp (-t)) ^ N * √10 ≤ 1 * √10 := by gcongr; exact pow_le_one₀ h0 h1
    _ = √10 := one_mul _

/-- The single-power condition is violated for the renormed norm:
`‖I - T(log 4)‖' = (3/4) √10 > 2`. -/
theorem two_lt_norm_conj_shear_one_sub_semigroup_log_four :
    2 < ‖conj shear (1 - semigroup (Real.log 4))‖ := by
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have := norm_conj_shear_one_sub_semigroup_pow hlog (le_refl 1)
  rw [pow_one, pow_one] at this
  rw [this, Real.exp_neg, Real.exp_log (by norm_num)]
  have h : (8 / 3 : ℝ) < √10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- There is `t > 0` with `‖I - T(t)‖' > 2`. -/
theorem exists_two_lt_norm_conj_shear_one_sub_semigroup :
    ∃ t : ℝ, 0 < t ∧ 2 < ‖conj shear (1 - semigroup t)‖ :=
  ⟨Real.log 4, Real.log_pos (by norm_num), two_lt_norm_conj_shear_one_sub_semigroup_log_four⟩

/-- `sup_{t > 0} (1 - e^{-t})^N M = M` for `M > 0` and `N ≥ 1`. -/
theorem iSup_one_sub_exp_neg_pow_mul {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N) :
    ⨆ t : Set.Ioi (0 : ℝ), (1 - Real.exp (-(t : ℝ))) ^ N * M = M := by
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun t => ?_) (fun w hw => ?_)
  · have h0 := one_sub_exp_neg_nonneg (le_of_lt t.2)
    have h1 : 1 - Real.exp (-(t : ℝ)) ≤ 1 := by linarith [Real.exp_pos (-(t : ℝ))]
    calc _ ≤ 1 * M := by gcongr; exact pow_le_one₀ h0 h1
      _ = M := one_mul M
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    set δ := (M - w) / (N * M) with hδ
    have hδpos : 0 < δ := div_pos (by linarith) (by positivity)
    refine ⟨⟨1 / δ, Set.mem_Ioi.2 (by positivity)⟩, ?_⟩
    show w < (1 - Real.exp (-(1 / δ))) ^ N * M
    set e := Real.exp (-(1 / δ)) with he
    have he0 : 0 < e := Real.exp_pos _
    have h1 : 1 / δ + 1 < Real.exp (1 / δ) := Real.add_one_lt_exp (by positivity)
    have h2 : e < δ := by
      rw [he, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hδpos, ← one_div]; linarith
    have he1 : e ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := one_div_pos.2 hδpos; linarith)
    have hB : 1 + (N : ℝ) * (-e) ≤ (1 + -e) ^ N := one_add_mul_le_pow (by linarith) N
    have hNe : (N : ℝ) * e * M < N * δ * M :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2 hNpos) hM
    have hNδM : (N : ℝ) * δ * M = M - w := by rw [hδ]; field_simp
    calc w = M - N * δ * M := by linarith
      _ < M - N * e * M := by linarith
      _ = (1 + N * (-e)) * M := by ring
      _ ≤ (1 + -e) ^ N * M := by gcongr
      _ = (1 - e) ^ N * M := by rw [← sub_eq_add_neg]

/-- For the Euclidean norm, `sup_{t > 0} ‖I - T(t)‖ = 1 ≤ 2`. -/
theorem iSup_norm_one_sub_semigroup : ⨆ t : Set.Ioi (0 : ℝ), ‖1 - semigroup t‖ = 1 := by
  calc ⨆ t : Set.Ioi (0 : ℝ), ‖1 - semigroup t‖
      = ⨆ t : Set.Ioi (0 : ℝ), (1 - Real.exp (-(t : ℝ))) ^ 1 * 1 :=
        iSup_congr fun t => by rw [norm_one_sub_semigroup (le_of_lt t.2), pow_one, mul_one]
    _ = 1 := iSup_one_sub_exp_neg_pow_mul one_pos le_rfl

/-- For the renormed norm, `sup_{t > 0} ‖(I - T(t))^N‖' = √10` for every `N ≥ 1`. -/
theorem iSup_norm_conj_shear_one_sub_semigroup_pow {N : ℕ} (hN : 1 ≤ N) :
    ⨆ t : Set.Ioi (0 : ℝ), ‖conj shear ((1 - semigroup t) ^ N)‖ = √10 := by
  calc ⨆ t : Set.Ioi (0 : ℝ), ‖conj shear ((1 - semigroup t) ^ N)‖
      = ⨆ t : Set.Ioi (0 : ℝ), (1 - Real.exp (-(t : ℝ))) ^ N * √10 :=
        iSup_congr fun t => norm_conj_shear_one_sub_semigroup_pow (le_of_lt t.2) hN
    _ = √10 := iSup_one_sub_exp_neg_pow_mul (by positivity) hN

/-- In particular `sup_{t > 0} ‖I - T(t)‖' = √10 > 2`. -/
theorem two_lt_iSup_norm_conj_shear_one_sub_semigroup :
    2 < ⨆ t : Set.Ioi (0 : ℝ), ‖conj shear (1 - semigroup t)‖ := by
  have := iSup_norm_conj_shear_one_sub_semigroup_pow (N := 1) le_rfl
  simp only [pow_one] at this
  rw [this, Real.lt_sqrt (by norm_num)]; norm_num

/-- The power-averaged rate for the renormed norm:
`(sup_{t > 0} ‖(I - T(t))^N‖')^{1/N} = 10^{1/(2N)} → 1 < 2`. -/
theorem tendsto_iSup_norm_conj_shear_one_sub_semigroup_pow_rpow :
    Tendsto (fun N : ℕ =>
      (⨆ t : Set.Ioi (0 : ℝ), ‖conj shear ((1 - semigroup t) ^ N)‖) ^ (1 / (N : ℝ)))
      atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ => (√10) ^ (1 / (N : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := √10)).rpow tendsto_one_div_atTop_nhds_zero_nat
      (Or.inl (by positivity))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [iSup_norm_conj_shear_one_sub_semigroup_pow hN]

/-- Summary of the example: `T(t) = e^{-tA}`, `A = diag(0,1)`, is a contraction semigroup on
Euclidean `ℂ²` with `sup_{t>0} ‖I - T(t)‖ = 1`; for the equivalent norm `‖x‖' = ‖S x‖` the
single-power quantity `sup_{t>0} ‖I - T(t)‖'` exceeds `2 = ‖1 - z‖_∞`, while the power-averaged
rate `(sup_{t>0} ‖(I - T(t))^N‖')^{1/N}` tends to `1 < 2`. -/
theorem renorming_example :
    (∀ t, 0 ≤ t → ‖semigroup t‖ ≤ 1) ∧
    (⨆ t : Set.Ioi (0 : ℝ), ‖1 - semigroup t‖) = 1 ∧
    2 < (⨆ t : Set.Ioi (0 : ℝ), ‖conj shear (1 - semigroup t)‖) ∧
    Tendsto (fun N : ℕ =>
      (⨆ t : Set.Ioi (0 : ℝ), ‖conj shear ((1 - semigroup t) ^ N)‖) ^ (1 / (N : ℝ)))
      atTop (𝓝 1) :=
  ⟨fun _ ht => norm_semigroup_le_one ht, iSup_norm_one_sub_semigroup,
    two_lt_iSup_norm_conj_shear_one_sub_semigroup,
    tendsto_iSup_norm_conj_shear_one_sub_semigroup_pow_rpow⟩

end Example

end BeurlingKatoRevisited.RenormingSharpness
