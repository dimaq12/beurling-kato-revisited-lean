/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import BeurlingKatoRevisited.RenormingSharpness
import BeurlingKatoRevisited.ComplexC0Semigroup

/-!
# A local counterexample on `ℓ²(ℕ; ℂ²)` for an equivalent norm

The finite-dimensional example of `BeurlingKatoRevisited.RenormingSharpness` (`ℂ²`,
`A = diag(0, 1)`, `T(t) = diag(1, e^{-t})`, shear `S = [[1, 3], [0, 1]]`, renormed operator norm
`‖B‖' = ‖S B S⁻¹‖`) violates the single-power bound `‖I - T(t)‖' ≤ 2` only at times `t` bounded
away from `0`; for a bounded generator `lim_{t ↓ 0} ‖I - T(t)‖' = 0`. Here the violation is
moved to arbitrarily small times by a direct sum of rescaled copies.

## Block-diagonal operators

For normed spaces `E_i` over `𝕜` (`RCLike`), `1 ≤ p ≤ ∞` and a uniformly bounded family
`B = (B_i)_i ∈ ℓ^∞(ι; L(E_i))`, `blockDiag B` is the operator `(x_i)_i ↦ (B_i x_i)_i` on
`ℓ^p(ι; E)`. We prove `‖blockDiag B‖ = sup_i ‖B_i‖` (`norm_blockDiag`, with the two inequalities
`norm_blockDiag_le` and `norm_le_norm_blockDiag`), that products are computed blockwise
(`blockDiag_mul_blockDiag`), and that `(1 - blockDiag B)^N` is the block-diagonal operator with
blocks `(1 - B_i)^N` (`one_sub_blockDiag_pow`, `one_sub_blockDiag_pow_apply`).

## The example

Let `X = ℓ²(ℕ; ℂ²)` with its standard norm. For `t ≥ 0` (encoded as `t : ℝ≥0`):
* `diagSemigroup t = T(t)` acts on the `n`-th block by `diag(1, e^{-n t})`; it is a contraction
  with `‖I - T(t)‖ ≤ 1` (`norm_diagSemigroup_le_one`, `norm_one_sub_diagSemigroup_le_one`).
* `blockShear = S̃ = ⊕_n S` is an isomorphism of `X`, so `‖x‖' = ‖S̃ x‖` is an equivalent norm.
* `blockSemigroup t = U(t)` acts on the `n`-th block by `U_n(t) = S diag(1, e^{-n t}) S⁻¹`, and
  `U(t) = S̃ T(t) S̃⁻¹` (`blockSemigroup_eq_conj`); hence the standard operator norm of an operator
  built from `U` equals the `‖·‖'`-operator norm of the same expression in `T`.

We prove:
* (a) `‖U(t)‖ ≤ 1 + √10`, `U(0) = 1`, `U(s + t) = U(s) U(t)`, and `(I - U(t))^N` is the
  block-diagonal operator with blocks `(I - U_n(t))^N`; its norm is
  `sup_n (1 - e^{-n t})^N √10` for `N ≥ 1` (`norm_one_sub_blockSemigroup_pow`,
  `norm_one_sub_block_pow`).
* (b) for `t_n = log 4 / n` (`n ≥ 1`), `‖I - U(t_n)‖ ≥ (3/4) √10 > 2`; hence for every `δ > 0`
  there is `t ∈ (0, δ)` with `‖I - U(t)‖ > 2` (`exists_two_lt_norm_one_sub_blockSemigroup`):
  the local single-power condition is violated.
* (c) `‖(I - U(t))^N‖ ≤ √10` for all `N ≥ 1`, `t ≥ 0`; in fact
  `sup_{t > 0} ‖(I - U(t))^N‖ = √10`, so `(sup_{t > 0} ‖(I - U(t))^N‖)^{1/N} = 10^{1/(2N)} → 1 < 2`
  (`tendsto_iSup_norm_one_sub_blockSemigroup_pow_rpow`).
* (d) strong continuity at `0`: `U(t) x → x` as `t → 0⁺` for every `x ∈ X`
  (`tendsto_blockSemigroup_apply`, by dominated convergence for the series
  `‖U(t) x - x‖² = Σ_n ‖U_n(t) x_n - x_n‖²`).

`local_renorming_counterexample` collects these statements.
-/

open Filter Topology
open scoped ENNReal NNReal

namespace BeurlingKatoRevisited.LocalRenormingCounterexample

open BeurlingKatoRevisited.RenormingSharpness

/-! ### Block-diagonal operators on `ℓ^p` -/

section BlockDiag

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- A uniformly bounded family of operators maps `ℓ^p` sequences to `ℓ^p` sequences. -/
theorem memℓp_blockDiag (B : lp (fun i => E i →L[𝕜] E i) ∞) (x : lp E p) :
    Memℓp (fun i => B i (x i)) p := by
  refine ((lp.memℓp x).const_smul ((‖B‖ : ℝ) : 𝕜)).mono' fun i => ?_
  rw [Pi.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  exact ((B i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero B i) (norm_nonneg _))

/-- The block-diagonal operator `(x_i)_i ↦ (B_i x_i)_i` on `ℓ^p(ι; E)` defined by a uniformly
bounded family `B = (B_i)_i ∈ ℓ^∞(ι; L(E_i))`. -/
noncomputable def blockDiag (B : lp (fun i => E i →L[𝕜] E i) ∞) : lp E p →L[𝕜] lp E p :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => B i (x i), memℓp_blockDiag B x⟩
      map_add' := fun x y => lp.ext <| funext fun i => by
        show B i ((x + y) i) = B i (x i) + B i (y i)
        rw [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c x => lp.ext <| funext fun i => by
        show B i ((c • x) i) = c • B i (x i)
        rw [lp.coeFn_smul, Pi.smul_apply, map_smul] }
    ‖B‖ fun x => by
      have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      calc _ ≤ ‖((‖B‖ : ℝ) : 𝕜) • x‖ := lp.norm_mono hp fun i => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, lp.coeFn_smul, Pi.smul_apply, norm_smul,
              RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg B)]
            exact ((B i).le_opNorm _).trans (mul_le_mul_of_nonneg_right
              (lp.norm_apply_le_norm ENNReal.top_ne_zero B i) (norm_nonneg _))
        _ = ‖B‖ * ‖x‖ := by
            rw [lp.norm_const_smul hp, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg B)]

/-- Evaluation of a block-diagonal operator. -/
@[simp]
theorem blockDiag_apply (B : lp (fun i => E i →L[𝕜] E i) ∞) (x : lp E p) (i : ι) :
    blockDiag B x i = B i (x i) := rfl

/-- The operator norm of a block-diagonal operator is at most the supremum of the block norms. -/
theorem norm_blockDiag_le (B : lp (fun i => E i →L[𝕜] E i) ∞) :
    ‖(blockDiag B : lp E p →L[𝕜] lp E p)‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- A block-diagonal operator maps the sequence supported at `i` with value `v` to the sequence
supported at `i` with value `B_i v`. -/
theorem blockDiag_single [DecidableEq ι] (B : lp (fun i => E i →L[𝕜] E i) ∞) (i : ι) (v : E i) :
    (blockDiag B : lp E p →L[𝕜] lp E p) (lp.single p i v) = lp.single p i (B i v) := by
  refine lp.ext <| funext fun j => ?_
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- Each block norm is at most the norm of the block-diagonal operator. -/
theorem norm_le_norm_blockDiag (B : lp (fun i => E i →L[𝕜] E i) ∞) (i : ι) :
    ‖B i‖ ≤ ‖(blockDiag B : lp E p →L[𝕜] lp E p)‖ := by
  classical
  have hp : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  refine (B i).opNorm_le_bound (norm_nonneg _) fun v => ?_
  have h := (blockDiag B : lp E p →L[𝕜] lp E p).le_opNorm (lp.single p i v)
  rwa [blockDiag_single, lp.norm_single hp, lp.norm_single hp] at h

/-- The operator norm of a block-diagonal operator equals the supremum of the block norms. -/
theorem norm_blockDiag (B : lp (fun i => E i →L[𝕜] E i) ∞) :
    ‖(blockDiag B : lp E p →L[𝕜] lp E p)‖ = ‖B‖ :=
  le_antisymm (norm_blockDiag_le B)
    (lp.norm_le_of_forall_le (norm_nonneg _) fun i => norm_le_norm_blockDiag B i)

/-- Products of block-diagonal operators are computed blockwise. -/
theorem blockDiag_mul_blockDiag (B C D : lp (fun i => E i →L[𝕜] E i) ∞)
    (h : ∀ i, D i = B i * C i) :
    (blockDiag B : lp E p →L[𝕜] lp E p) * blockDiag C = blockDiag D :=
  ContinuousLinearMap.ext fun x => lp.ext <| funext fun i => by simp [h]

/-- A block-diagonal operator all of whose blocks are the identity is the identity. -/
theorem blockDiag_eq_one (B : lp (fun i => E i →L[𝕜] E i) ∞) (h : ∀ i, B i = 1) :
    (blockDiag B : lp E p →L[𝕜] lp E p) = 1 :=
  ContinuousLinearMap.ext fun x => lp.ext <| funext fun i => by simp [h]

/-- Powers of `1 - blockDiag B` are computed blockwise. -/
theorem one_sub_blockDiag_pow_apply (B : lp (fun i => E i →L[𝕜] E i) ∞) (N : ℕ) (x : lp E p)
    (i : ι) : ((1 - (blockDiag B : lp E p →L[𝕜] lp E p)) ^ N) x i = ((1 - B i) ^ N) (x i) := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, mul_apply_eq_comp]
    congr 1

/-- `(1 - blockDiag B)^N` is the block-diagonal operator with blocks `(1 - B_i)^N`. -/
theorem one_sub_blockDiag_pow (B C : lp (fun i => E i →L[𝕜] E i) ∞) (N : ℕ)
    (h : ∀ i, C i = (1 - B i) ^ N) :
    (1 - (blockDiag B : lp E p →L[𝕜] lp E p)) ^ N = blockDiag C :=
  ContinuousLinearMap.ext fun x => lp.ext <| funext fun i => by
    rw [one_sub_blockDiag_pow_apply, blockDiag_apply, h]

end BlockDiag

/-! ### The example on `ℓ²(ℕ; ℂ²)` -/

section Example

local notation "E2" => EuclideanSpace ℂ (Fin 2)

/-- The Hilbert space `ℓ²(ℕ; ℂ²)`. -/
local notation "L2" => lp (fun _ : ℕ => EuclideanSpace ℂ (Fin 2)) 2

/-- The `n`-th block `S diag(1, e^{-n t}) S⁻¹` of the semigroup. -/
noncomputable def block (n : ℕ) (t : ℝ) : E2 →L[ℂ] E2 :=
  conj shear (semigroup (n * t))

/-- `1 - U_n(t) = S (I - T(n t)) S⁻¹`. -/
theorem one_sub_block (n : ℕ) (t : ℝ) : 1 - block n t = conj shear (1 - semigroup (n * t)) := by
  rw [block, conj_sub, conj_one]

/-- `(1 - U_n(t))^N = S (I - T(n t))^N S⁻¹`. -/
theorem one_sub_block_pow (n : ℕ) (t : ℝ) (N : ℕ) :
    (1 - block n t) ^ N = conj shear ((1 - semigroup (n * t)) ^ N) := by
  rw [one_sub_block, RenormingSharpness.conj_pow]

/-- Exact block norms: `‖(1 - U_n(t))^N‖ = (1 - e^{-n t})^N √10` for `N ≥ 1`, `t ≥ 0`. -/
theorem norm_one_sub_block_pow (n : ℕ) {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N) :
    ‖(1 - block n t) ^ N‖ = (1 - Real.exp (-(n * t))) ^ N * √10 := by
  rw [one_sub_block_pow, norm_conj_shear_one_sub_semigroup_pow (by positivity) hN]

/-- `‖(1 - U_n(t))^N‖ ≤ √10` for `N ≥ 1`, `t ≥ 0`. -/
theorem norm_one_sub_block_pow_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N) :
    ‖(1 - block n t) ^ N‖ ≤ √10 := by
  rw [one_sub_block_pow]
  exact norm_conj_shear_one_sub_semigroup_pow_le (by positivity) hN

/-- `‖(1 - U_n(t))^N‖ ≤ √10 ^ N` for every `N`, `t ≥ 0`. -/
theorem norm_one_sub_block_pow_le_pow (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    ‖(1 - block n t) ^ N‖ ≤ √10 ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · calc ‖(1 - block n t) ^ N‖ ≤ ‖1 - block n t‖ ^ N := norm_pow_le' _ hN
      _ ≤ √10 ^ N := by
        gcongr
        simpa using norm_one_sub_block_pow_le n ht (N := 1) le_rfl

/-- Uniform bound on the blocks: `‖U_n(t)‖ ≤ 1 + √10` for `t ≥ 0`. -/
theorem norm_block_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : ‖block n t‖ ≤ 1 + √10 := by
  have h : block n t = 1 - (1 - block n t) := (sub_sub_cancel _ _).symm
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  gcongr
  simpa using norm_one_sub_block_pow_le n ht (N := 1) le_rfl

/-- `U_n(0) = 1`. -/
theorem block_zero (n : ℕ) : block n 0 = 1 := by
  rw [block, mul_zero, semigroup_zero, conj_one]

/-- Semigroup law for each block. -/
theorem block_add (n : ℕ) (s t : ℝ) : block n (s + t) = block n s * block n t := by
  rw [block, mul_add, semigroup_add, RenormingSharpness.conj_mul]; rfl

/-- The bounded family of blocks `(U_n(t))_n ∈ ℓ^∞`, for `t ≥ 0`. -/
noncomputable def blockFamily (t : ℝ≥0) : lp (fun _ : ℕ => E2 →L[ℂ] E2) ∞ :=
  ⟨fun n => block n t, memℓp_infty ⟨1 + √10, by
    rintro _ ⟨n, rfl⟩; exact norm_block_le n (NNReal.coe_nonneg t)⟩⟩

/-- The semigroup `U(t)` on `ℓ²(ℕ; ℂ²)` acting on the `n`-th block by `S diag(1, e^{-n t}) S⁻¹`. -/
noncomputable def blockSemigroup (t : ℝ≥0) : L2 →L[ℂ] L2 := blockDiag (blockFamily t)

/-- Evaluation of `U(t)`. -/
@[simp]
theorem blockSemigroup_apply (t : ℝ≥0) (x : L2) (n : ℕ) :
    blockSemigroup t x n = block n t (x n) := rfl

/-- `‖U(t)‖ ≤ 1 + √10`. -/
theorem norm_blockSemigroup_le (t : ℝ≥0) : ‖blockSemigroup t‖ ≤ 1 + √10 :=
  (norm_blockDiag_le _).trans (lp.norm_le_of_forall_le (by positivity) fun n => norm_block_le n (NNReal.coe_nonneg t))

/-- `U(0) = 1`. -/
theorem blockSemigroup_zero : blockSemigroup 0 = 1 :=
  blockDiag_eq_one _ fun n => block_zero n

/-- Semigroup law `U(s + t) = U(s) U(t)`. -/
theorem blockSemigroup_add (s t : ℝ≥0) :
    blockSemigroup (s + t) = blockSemigroup s * blockSemigroup t :=
  (blockDiag_mul_blockDiag _ _ _ fun n => by
    show block n ((s + t : ℝ≥0) : ℝ) = block n s * block n t
    rw [NNReal.coe_add, block_add]).symm

/-- The bounded family of blocks `((1 - U_n(t))^N)_n ∈ ℓ^∞`. -/
noncomputable def oneSubPowFamily (t : ℝ≥0) (N : ℕ) : lp (fun _ : ℕ => E2 →L[ℂ] E2) ∞ :=
  ⟨fun n => (1 - block n t) ^ N, memℓp_infty ⟨√10 ^ N, by
    rintro _ ⟨n, rfl⟩; exact norm_one_sub_block_pow_le_pow n (NNReal.coe_nonneg t) N⟩⟩

/-- `(1 - U(t))^N` is the block-diagonal operator with blocks `(1 - U_n(t))^N`. -/
theorem one_sub_blockSemigroup_pow (t : ℝ≥0) (N : ℕ) :
    (1 - blockSemigroup t) ^ N = blockDiag (oneSubPowFamily t N) :=
  one_sub_blockDiag_pow _ _ N fun _ => rfl

/-- Evaluation of `(1 - U(t))^N`. -/
theorem one_sub_blockSemigroup_pow_apply (t : ℝ≥0) (N : ℕ) (x : L2) (n : ℕ) :
    ((1 - blockSemigroup t) ^ N) x n = ((1 - block n t) ^ N) (x n) :=
  one_sub_blockDiag_pow_apply _ N x n

/-- `‖(1 - U(t))^N‖ = sup_n ‖(1 - U_n(t))^N‖`. -/
theorem norm_one_sub_blockSemigroup_pow (t : ℝ≥0) (N : ℕ) :
    ‖(1 - blockSemigroup t) ^ N‖ = ⨆ n : ℕ, ‖(1 - block n t) ^ N‖ := by
  rw [one_sub_blockSemigroup_pow, norm_blockDiag, lp.norm_eq_ciSup]; rfl

/-- Each block gives a lower bound: `‖(1 - U_n(t))^N‖ ≤ ‖(1 - U(t))^N‖`. -/
theorem norm_one_sub_block_pow_le_norm (t : ℝ≥0) (N n : ℕ) :
    ‖(1 - block n t) ^ N‖ ≤ ‖(1 - blockSemigroup t) ^ N‖ := by
  rw [one_sub_blockSemigroup_pow]
  exact norm_le_norm_blockDiag (oneSubPowFamily t N) n

/-- The global power bound: `‖(1 - U(t))^N‖ ≤ √10` for all `N ≥ 1` and `t ≥ 0`. -/
theorem norm_one_sub_blockSemigroup_pow_le (t : ℝ≥0) {N : ℕ} (hN : 1 ≤ N) :
    ‖(1 - blockSemigroup t) ^ N‖ ≤ √10 := by
  rw [one_sub_blockSemigroup_pow, norm_blockDiag]
  exact lp.norm_le_of_forall_le (by positivity) fun n => norm_one_sub_block_pow_le n (NNReal.coe_nonneg t) hN

/-- The times `t_n = log 4 / n`. -/
noncomputable def badTime (n : ℕ) : ℝ≥0 := ⟨Real.log 4 / n, by
  have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  positivity⟩

/-- `t_n = log 4 / n`. -/
@[simp]
theorem coe_badTime (n : ℕ) : (badTime n : ℝ) = Real.log 4 / n := rfl

/-- For `n ≥ 1`, `‖1 - U(t_n)‖ ≥ (3/4) √10`, the norm of the `n`-th block. -/
theorem le_norm_one_sub_blockSemigroup_badTime {n : ℕ} (hn : 1 ≤ n) :
    3 / 4 * √10 ≤ ‖1 - blockSemigroup (badTime n)‖ := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h := norm_one_sub_block_pow_le_norm (badTime n) 1 n
  have h1 := norm_one_sub_block_pow n (NNReal.coe_nonneg (badTime n)) (N := 1) le_rfl
  have ht : (n : ℝ) * badTime n = Real.log 4 := by rw [coe_badTime, mul_div_cancel₀ _ hn']
  rw [pow_one, pow_one, ht, Real.exp_neg, Real.exp_log (by norm_num)] at h1
  rw [pow_one, pow_one, h1] at h
  linarith

/-- For `n ≥ 1`, `‖1 - U(log 4 / n)‖ > 2`. -/
theorem two_lt_norm_one_sub_blockSemigroup_badTime {n : ℕ} (hn : 1 ≤ n) :
    2 < ‖1 - blockSemigroup (badTime n)‖ := by
  have h : (8 / 3 : ℝ) < √10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have := le_norm_one_sub_blockSemigroup_badTime hn
  linarith

/-- Violation of the local single-power condition: for every `δ > 0` there is `t ∈ (0, δ)` with
`‖1 - U(t)‖ > 2`. -/
theorem exists_two_lt_norm_one_sub_blockSemigroup {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ 2 < ‖1 - blockSemigroup t‖ := by
  rcases exists_nat_gt (Real.log 4 / δ) with ⟨n, hn⟩
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hn0 : (0 : ℝ) < n := (div_pos hlog hδ).trans hn
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  refine ⟨badTime n, ?_, ?_, two_lt_norm_one_sub_blockSemigroup_badTime hn1⟩
  · rw [← NNReal.coe_pos, coe_badTime]; positivity
  · rw [coe_badTime, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith

/-- `sup_{t > 0} ‖(1 - U(t))^N‖ = √10` for every `N ≥ 1`. -/
theorem iSup_norm_one_sub_blockSemigroup_pow {N : ℕ} (hN : 1 ≤ N) :
    ⨆ t : {t : ℝ≥0 // 0 < t}, ‖(1 - blockSemigroup t) ^ N‖ = √10 := by
  have : Nonempty {t : ℝ≥0 // 0 < t} := ⟨⟨1, one_pos⟩⟩
  have hbdd : BddAbove (Set.range fun t : {t : ℝ≥0 // 0 < t} => ‖(1 - blockSemigroup t) ^ N‖) :=
    ⟨√10, by rintro _ ⟨t, rfl⟩; exact norm_one_sub_blockSemigroup_pow_le t hN⟩
  refine le_antisymm (ciSup_le fun t => norm_one_sub_blockSemigroup_pow_le t hN) ?_
  refine le_of_forall_lt fun w hw => ?_
  rw [← iSup_one_sub_exp_neg_pow_mul (M := √10) (by positivity) hN] at hw
  rcases exists_lt_of_lt_ciSup hw with ⟨s, hs⟩
  have hs0 : (0 : ℝ≥0) < ⟨s, le_of_lt s.2⟩ := NNReal.coe_pos.1 s.2
  refine lt_of_lt_of_le hs (le_trans ?_ (le_ciSup hbdd ⟨⟨s, le_of_lt s.2⟩, hs0⟩))
  refine le_trans (le_of_eq ?_) (norm_one_sub_block_pow_le_norm _ N 1)
  rw [norm_one_sub_block_pow 1 (NNReal.coe_nonneg _) hN, Nat.cast_one, one_mul]
  rfl

/-- The global power rate: `(sup_{t > 0} ‖(1 - U(t))^N‖)^{1/N} = 10^{1/(2N)} → 1 < 2`. -/
theorem tendsto_iSup_norm_one_sub_blockSemigroup_pow_rpow :
    Tendsto (fun N : ℕ =>
      (⨆ t : {t : ℝ≥0 // 0 < t}, ‖(1 - blockSemigroup t) ^ N‖) ^ (1 / (N : ℝ)))
      atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ => (√10) ^ (1 / (N : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := √10)).rpow tendsto_one_div_atTop_nhds_zero_nat
      (Or.inl (by positivity))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [iSup_norm_one_sub_blockSemigroup_pow hN]

/-- Blockwise estimate `‖U_n(t) v - v‖ ≤ (1 - e^{-n t}) √10 ‖v‖` for `t ≥ 0`. -/
theorem norm_block_apply_sub_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (v : E2) :
    ‖block n t v - v‖ ≤ (1 - Real.exp (-(n * t))) * √10 * ‖v‖ := by
  have h1 := norm_one_sub_block_pow n ht (N := 1) le_rfl
  rw [pow_one, pow_one] at h1
  calc ‖block n t v - v‖ = ‖(1 - block n t) v‖ := by
        rw [sub_apply, one_apply_eq_self, norm_sub_rev]
    _ ≤ ‖1 - block n t‖ * ‖v‖ := (1 - block n t).le_opNorm v
    _ = (1 - Real.exp (-(n * t))) * √10 * ‖v‖ := by rw [h1]

/-- Strong continuity of `U` at `0`: `U(t) x → x` as `t → 0⁺`, for every `x ∈ ℓ²(ℕ; ℂ²)`. -/
theorem tendsto_blockSemigroup_apply (x : L2) :
    Tendsto (fun t : ℝ≥0 => blockSemigroup t x) (𝓝 0) (𝓝 x) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hrw : ∀ t : ℝ≥0,
      ‖blockSemigroup t x - x‖ ^ 2 = ∑' n, ‖block n t (x n) - x n‖ ^ 2 := by
    intro t
    have h := lp.norm_rpow_eq_tsum hp (blockSemigroup t x - x)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [h]
    rfl
  have hsum : Summable fun n => 10 * ‖x n‖ ^ 2 := by
    have h := (lp.memℓp x).summable hp
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h.mul_left 10
  have hsq : Tendsto (fun t : ℝ≥0 => ‖blockSemigroup t x - x‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simp_rw [hrw]
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 (0 : ℝ≥0))
      (f := fun t n => ‖block n t (x n) - x n‖ ^ 2) (g := fun _ => (0 : ℝ)) hsum ?_ ?_
    · simpa using h
    · intro n
      have hc : Continuous fun t : ℝ≥0 =>
          ((1 - Real.exp (-(n * (t : ℝ)))) * √10 * ‖x n‖) ^ 2 := by fun_prop
      have h0 := hc.tendsto 0
      simp only [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, sub_self, zero_mul,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
      exact squeeze_zero (fun t => by positivity)
        (fun t => pow_le_pow_left₀ (norm_nonneg _)
          (norm_block_apply_sub_le n (NNReal.coe_nonneg t) (x n)) 2) h0
    · refine Eventually.of_forall fun t n => ?_
      have he0 := Real.exp_pos (-(n * (t : ℝ)))
      have he1 : Real.exp (-(n * (t : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ (n : ℝ) * t := by positivity
        linarith)
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖block n t (x n) - x n‖ ^ 2
          ≤ ((1 - Real.exp (-(n * (t : ℝ)))) * √10 * ‖x n‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              (norm_block_apply_sub_le n (NNReal.coe_nonneg t) (x n)) 2
        _ ≤ (1 * √10 * ‖x n‖) ^ 2 := by gcongr; linarith
        _ = 10 * ‖x n‖ ^ 2 := by
            rw [one_mul, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := hsq.sqrt
  simp only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h
  exact h

/-! ### Identification with a renormed contraction semigroup -/

/-- The bounded family of diagonal blocks `diag(1, e^{-n t})`. -/
noncomputable def diagFamily (t : ℝ≥0) : lp (fun _ : ℕ => E2 →L[ℂ] E2) ∞ :=
  ⟨fun n => semigroup (n * t), memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩; exact norm_semigroup_le_one (by positivity)⟩⟩

/-- The diagonal semigroup `T(t)` on `ℓ²(ℕ; ℂ²)`, acting on the `n`-th block by
`diag(1, e^{-n t})`; its generator is the unbounded operator `⊕_n n · diag(0, 1)`. -/
noncomputable def diagSemigroup (t : ℝ≥0) : L2 →L[ℂ] L2 := blockDiag (diagFamily t)

/-- Evaluation of `T(t)`. -/
@[simp]
theorem diagSemigroup_apply (t : ℝ≥0) (x : L2) (n : ℕ) :
    diagSemigroup t x n = semigroup (n * t) (x n) := rfl

/-- `T(t)` is a contraction on `ℓ²(ℕ; ℂ²)`. -/
theorem norm_diagSemigroup_le_one (t : ℝ≥0) : ‖diagSemigroup t‖ ≤ 1 :=
  (norm_blockDiag_le _).trans (lp.norm_le_of_forall_le zero_le_one fun n =>
    norm_semigroup_le_one (by positivity))

/-- For the standard norm of `ℓ²(ℕ; ℂ²)`, `‖I - T(t)‖ ≤ 1`. -/
theorem norm_one_sub_diagSemigroup_le_one (t : ℝ≥0) : ‖1 - diagSemigroup t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine lp.norm_mono (by norm_num) fun n => ?_
  have h : ((1 - diagSemigroup t) x) n = (1 - semigroup (n * t)) (x n) := rfl
  rw [h]
  refine ((1 - semigroup (n * t)).le_opNorm _).trans ?_
  rw [norm_one_sub_semigroup (by positivity)]
  have := Real.exp_pos (-(n * (t : ℝ)))
  nlinarith [norm_nonneg (x n)]

/-- The constant family of shears `(S)_n ∈ ℓ^∞`. -/
noncomputable def shearFamily : lp (fun _ : ℕ => E2 →L[ℂ] E2) ∞ :=
  ⟨fun _ => (shear : E2 →L[ℂ] E2), memℓp_infty ⟨‖(shear : E2 →L[ℂ] E2)‖, by
    rintro _ ⟨n, rfl⟩; exact le_rfl⟩⟩

/-- The constant family of inverse shears `(S⁻¹)_n ∈ ℓ^∞`. -/
noncomputable def shearInvFamily : lp (fun _ : ℕ => E2 →L[ℂ] E2) ∞ :=
  ⟨fun _ => (shear.symm : E2 →L[ℂ] E2), memℓp_infty ⟨‖(shear.symm : E2 →L[ℂ] E2)‖, by
    rintro _ ⟨n, rfl⟩; exact le_rfl⟩⟩

/-- The blockwise shear `S̃ = ⊕_n S`, an isomorphism of `ℓ²(ℕ; ℂ²)`. The norm
`‖x‖' = ‖S̃ x‖` is an equivalent norm on `ℓ²(ℕ; ℂ²)`. -/
noncomputable def blockShear : L2 ≃L[ℂ] L2 :=
  ContinuousLinearEquiv.equivOfInverse (blockDiag shearFamily) (blockDiag shearInvFamily)
    (fun x => lp.ext <| funext fun n => shear.symm_apply_apply (x n))
    (fun x => lp.ext <| funext fun n => shear.apply_symm_apply (x n))

/-- `U(t) = S̃ T(t) S̃⁻¹`: the operator norm of `U(t)` for the standard norm is the operator
norm of `T(t)` for the equivalent norm `‖x‖' = ‖S̃ x‖`. -/
theorem blockSemigroup_eq_conj (t : ℝ≥0) :
    blockSemigroup t = conj blockShear (diagSemigroup t) :=
  ContinuousLinearMap.ext fun _ => lp.ext <| funext fun _ => rfl

/-- Summary. `T(t)` is a strongly continuous contraction semigroup on `ℓ²(ℕ; ℂ²)` (for the standard
norm `‖I - T(t)‖ ≤ 1`), and `U(t) = S̃ T(t) S̃⁻¹` is `T(t)` read in the equivalent norm
`‖x‖' = ‖S̃ x‖`. For `U`: the local single-power condition is violated (there are arbitrarily small
`t > 0` with `‖I - U(t)‖ > 2`), while `‖(I - U(t))^N‖ ≤ √10` for all `t ≥ 0`, `N ≥ 1`, so that
`(sup_{t > 0} ‖(I - U(t))^N‖)^{1/N} → 1 < 2`. -/
theorem local_renorming_counterexample :
    (∀ t, ‖diagSemigroup t‖ ≤ 1) ∧ (∀ t, ‖1 - diagSemigroup t‖ ≤ 1) ∧
    (∀ t, blockSemigroup t = conj blockShear (diagSemigroup t)) ∧
    blockSemigroup 0 = 1 ∧ (∀ s t, blockSemigroup (s + t) = blockSemigroup s * blockSemigroup t) ∧
    (∀ x, Tendsto (fun t : ℝ≥0 => blockSemigroup t x) (𝓝 0) (𝓝 x)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ 2 < ‖1 - blockSemigroup t‖) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ t, ‖(1 - blockSemigroup t) ^ N‖ ≤ √10) ∧
    Tendsto (fun N : ℕ =>
      (⨆ t : {t : ℝ≥0 // 0 < t}, ‖(1 - blockSemigroup t) ^ N‖) ^ (1 / (N : ℝ)))
      atTop (𝓝 1) :=
  ⟨norm_diagSemigroup_le_one, norm_one_sub_diagSemigroup_le_one, blockSemigroup_eq_conj,
    blockSemigroup_zero, blockSemigroup_add, tendsto_blockSemigroup_apply,
    fun _ hδ => exists_two_lt_norm_one_sub_blockSemigroup hδ,
    fun _ hN t => norm_one_sub_blockSemigroup_pow_le t hN,
    tendsto_iSup_norm_one_sub_blockSemigroup_pow_rpow⟩


/-- **`U` as a formal `C₀`-semigroup on `ℓ²(ℕ; ℂ²)`.** Strong continuity at all `t ≥ 0` follows
from strong continuity at `0`, the semigroup law, and the uniform bound `‖U(s)‖ ≤ 1 + √10`. -/
noncomputable def blockC0Semigroup : ComplexC0Semigroup.C0Semigroup L2 where
  operator := blockSemigroup
  operator_zero := blockSemigroup_zero
  operator_add := blockSemigroup_add
  continuous_orbit x := by
    have key : ∀ s t : ℝ≥0, s ≤ t → dist (blockSemigroup t x) (blockSemigroup s x) ≤
        (1 + √10) * ‖blockSemigroup (t - s) x - x‖ := fun s t h => by
      have e : blockSemigroup t = blockSemigroup s * blockSemigroup (t - s) := by
        rw [← blockSemigroup_add, add_tsub_cancel_of_le h]
      have e2 : blockSemigroup t x - blockSemigroup s x =
          blockSemigroup s (blockSemigroup (t - s) x - x) := by rw [e, map_sub]; rfl
      rw [dist_eq_norm, e2]
      exact (blockSemigroup s).le_of_opNorm_le (norm_blockSemigroup_le s) _
    rw [Metric.continuous_iff]
    intro s ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhds_nhds.1 (tendsto_blockSemigroup_apply x)
      (ε / (1 + √10)) (by positivity)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have aux : ∀ a b : ℝ≥0, a ≤ b → dist b a < δ →
        dist (blockSemigroup b x) (blockSemigroup a x) < ε := fun a b hab hd => by
      refine (key a b hab).trans_lt ?_
      have h0 : dist (b - a) 0 < δ := by
        rwa [NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.coe_sub hab, ← NNReal.dist_eq]
      have := h h0
      rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at this
      linarith
    rcases le_total s t with hst | hst
    · exact aux s t hst ht
    · rw [dist_comm]; exact aux t s hst (by rwa [dist_comm])

/-- **`T` as a formal `C₀`-semigroup on `ℓ²(ℕ; ℂ²)`.** -/
noncomputable def diagC0Semigroup : ComplexC0Semigroup.C0Semigroup L2 where
  operator := diagSemigroup
  operator_zero := by
    ext x : 1; refine lp.ext (funext fun n => ?_); simp [semigroup_zero]
  operator_add s t := by
    ext x : 1; refine lp.ext (funext fun n => ?_)
    simp [NNReal.coe_add, mul_add, semigroup_add]
  continuous_orbit x := by
    have h : ∀ t, diagSemigroup t x = blockShear.symm (blockC0Semigroup t (blockShear x)) :=
      fun t => by
        change _ = blockShear.symm (blockSemigroup t (blockShear x))
        rw [blockSemigroup_eq_conj, conj_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    simp_rw [h]
    exact blockShear.symm.continuous.comp (blockC0Semigroup.continuous_orbit _)

end Example

end BeurlingKatoRevisited.LocalRenormingCounterexample
