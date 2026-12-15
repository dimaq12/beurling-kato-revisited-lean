/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Strongly continuous semigroups on complex Banach spaces

We develop the elementary theory of strongly continuous (`C₀`) semigroups
`T : ℝ≥0 → X →L[ℂ] X` on a complex normed space `X` (complete where needed), without any
contraction or global growth assumption.

* `C0Semigroup X`: a family of bounded operators with `T 0 = 1`,
  `T (s + t) = T s ∘ T t` and continuous orbits `t ↦ T t x`.
* `C0Semigroup.exists_norm_le`: on a complete space, `T` is uniformly bounded on every
  interval `[0, t]` (uniform boundedness principle).
* `C0Semigroup.diffQuot`, `C0Semigroup.domain` and `C0Semigroup.negGen`: the negative generator
  `A`, defined on the submodule of vectors whose difference quotients `h⁻¹ (T h x - x)` converge as
  `h ↓ 0`, by `A x := - lim h⁻¹ (T h x - x)`; thus formally `T t = e^{-tA}`.
* `C0Semigroup.map_mem_domain_of_commute` and `C0Semigroup.negGen_map_of_commute`: every bounded
  operator commuting with all `T h` leaves the domain invariant and commutes with `A`; in
  particular this holds for `T t` itself (`operator_mem_domain`, `negGen_operator`).
* `C0Semigroup.hasDerivAt_orbit`: for `x` in the domain and `t > 0`, the orbit `s ↦ T s x` is
  differentiable at `t` with derivative `-T t (A x) = -A (T t x)`; one-sided versions at every
  `t ≥ 0` are `hasDerivWithinAt_orbit_Ici` and `hasDerivWithinAt_orbit_Ioi`.
* `C0Semigroup.operator_sub_eq_neg_orbitIntegral`: `T t x - x = -∫₀ᵗ T s (A x) ds` for `x` in
  the domain.
* `C0Semigroup.orbitIntegral_mem_domain` and `C0Semigroup.negGen_orbitIntegral`:
  `∫₀ᵗ T s x ds` lies in the domain and `A (∫₀ᵗ T s x ds) = x - T t x`.
* `C0Semigroup.rescale`: the semigroup `e^{c t} T t`, whose negative generator is `A - c` on the
  same domain (`mem_domain_rescale_iff`, `negGen_rescale`).
* `C0Semigroup.twistedIntegral`: the bounded operator
  `Q_t(ξ) x := ∫₀ᵗ e^{iξ(t-s)} T s x ds`, with `‖Q_t(ξ)‖ ≤ t M` whenever `‖T s‖ ≤ M` on `[0, t]`
  (`norm_twistedIntegral_le`), and its expression through the rescaled semigroup
  (`twistedIntegral_eq_smul_orbitIntegral`).
-/

namespace BeurlingKatoRevisited.ComplexC0Semigroup

open Filter Set Topology MeasureTheory Complex
open scoped NNReal

/-- If uniformly bounded operators `S i` converge strongly to `L` at `w` and `v i → w`,
then `S i (v i) → L w`. -/
theorem tendsto_apply_of_eventually_norm_le {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {l : Filter ι} (S : ι → X →L[ℂ] X) (L : X →L[ℂ] X) (v : ι → X) (w : X)
    (C : ℝ) (hS : ∀ᶠ i in l, ‖S i‖ ≤ C)
    (hL : Tendsto (fun i => S i w) l (𝓝 (L w))) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => S i (v i)) l (𝓝 (L w)) := by
  have h1 : Tendsto (fun i => S i (v i) - S i w) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hv' : Tendsto (fun i => C * ‖v i - w‖) l (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv'
    filter_upwards [hS] with i hi
    rw [← map_sub]
    calc ‖S i (v i - w)‖ ≤ ‖S i‖ * ‖v i - w‖ := (S i).le_opNorm _
      _ ≤ C * ‖v i - w‖ := mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  simpa using h1.add hL

/-- Right difference quotients of a differentiable function, indexed by `h : ℝ≥0`. -/
theorem tendsto_slope_nnreal_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {F' : E} {u : ℝ} (hF : HasDerivAt F F' u) :
    Tendsto (fun h : ℝ≥0 => (h : ℝ)⁻¹ • (F (u + h) - F u)) (𝓝[>] 0) (𝓝 F') := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hF
  have hmap : Tendsto (fun h : ℝ≥0 => u + (h : ℝ)) (𝓝[>] 0) (𝓝[≠] u) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h0 : Tendsto (fun h : ℝ≥0 => u + (h : ℝ)) (𝓝 0) (𝓝 (u + ((0 : ℝ≥0) : ℝ))) :=
        (continuous_const.add NNReal.continuous_coe).tendsto _
      rw [NNReal.coe_zero, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hpos : (0 : ℝ) < h := NNReal.coe_pos.mpr hh
      exact ne_of_gt (lt_add_of_pos_right u hpos)
  refine (hslope.comp hmap).congr fun h => ?_
  change slope F u (u + h) = (h : ℝ)⁻¹ • (F (u + h) - F u)
  rw [slope_def_module, add_sub_cancel_left]

/-- A strongly continuous semigroup of bounded operators on a complex normed space `X`. -/
structure C0Semigroup (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The operator `T t`. -/
  operator : ℝ≥0 → X →L[ℂ] X
  /-- `T 0 = 1`. -/
  operator_zero : operator 0 = 1
  /-- The semigroup law `T (s + t) = T s ∘ T t`. -/
  operator_add : ∀ s t : ℝ≥0, operator (s + t) = (operator s).comp (operator t)
  /-- Strong continuity: every orbit `t ↦ T t x` is continuous. -/
  continuous_orbit : ∀ x : X, Continuous fun t : ℝ≥0 => operator t x

namespace C0Semigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

instance : CoeFun (C0Semigroup X) (fun _ => ℝ≥0 → X →L[ℂ] X) := ⟨fun T => T.operator⟩

/-- Two semigroups with the same operators are equal. -/
@[ext]
theorem ext {S T : C0Semigroup X} (h : ∀ t, S t = T t) : S = T := by
  cases S with
  | mk S _ _ _ =>
    cases T with
    | mk T _ _ _ =>
      have : S = T := funext h
      cases this
      rfl

variable (T : C0Semigroup X)

/-- The coercion of `T` to a function is `T.operator`. -/
theorem coe_operator (t : ℝ≥0) : T.operator t = T t := rfl

/-- `T 0 x = x`. -/
@[simp]
theorem zero_apply (x : X) : T 0 x = x := by
  rw [T.operator_zero]
  rfl

/-- `T (s + t) x = T s (T t x)`. -/
theorem add_apply (s t : ℝ≥0) (x : X) : T (s + t) x = T s (T t x) := by
  rw [T.operator_add]
  rfl

/-- The operators of a semigroup commute pointwise. -/
theorem commute_apply (s t : ℝ≥0) (x : X) : T s (T t x) = T t (T s x) := by
  rw [← add_apply, ← add_apply, add_comm]

/-- The operators of a semigroup commute. -/
theorem commute_operator (s t : ℝ≥0) : Commute (T s) (T t) := by
  ext x
  exact T.commute_apply s t x

/-- `‖T 0‖ ≤ M` forces `0 ≤ M`. -/
theorem nonneg_of_norm_le {M : ℝ} {t : ℝ≥0} (h : ‖T t‖ ≤ M) : 0 ≤ M :=
  (norm_nonneg _).trans h

/-- Continuity of the real-time orbit `s ↦ T (max s 0) x`. -/
theorem continuous_orbit_toNNReal (x : X) : Continuous fun s : ℝ => T s.toNNReal x :=
  (T.continuous_orbit x).comp continuous_real_toNNReal

/-- Uniform boundedness on compact time intervals (via the Banach–Steinhaus theorem). -/
theorem exists_norm_le [CompleteSpace X] (t : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ≥0, s ≤ t → ‖T s‖ ≤ C := by
  have hb : ∀ x : X, ∃ C, ∀ i : Set.Icc (0 : ℝ≥0) t, ‖T i x‖ ≤ C := by
    intro x
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      (T.continuous_orbit x).continuousOn
    exact ⟨C, fun i => hC i i.2⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun i : Set.Icc (0 : ℝ≥0) t => T i) hb
  exact ⟨max C 0, le_max_right _ _,
    fun s hs => (hC ⟨s, (zero_le : (0:ℝ≥0) ≤ s), hs⟩).trans (le_max_left _ _)⟩

/-! ### Difference quotients and the negative generator -/

/-- The difference quotient `h⁻¹ (T h x - x)`. -/
noncomputable def diffQuot (x : X) (h : ℝ≥0) : X := (h : ℝ)⁻¹ • (T h x - x)

/-- Unfolding of the difference quotient. -/
theorem diffQuot_apply (x : X) (h : ℝ≥0) : T.diffQuot x h = (h : ℝ)⁻¹ • (T h x - x) := rfl

/-- Difference quotients are additive in the vector. -/
theorem diffQuot_add (x y : X) (h : ℝ≥0) :
    T.diffQuot (x + y) h = T.diffQuot x h + T.diffQuot y h := by
  simp only [diffQuot, map_add]
  rw [add_sub_add_comm, smul_add]

/-- Difference quotients are homogeneous in the vector. -/
theorem diffQuot_smul (c : ℂ) (x : X) (h : ℝ≥0) :
    T.diffQuot (c • x) h = c • T.diffQuot x h := by
  simp only [diffQuot, map_smul]
  rw [← smul_sub, smul_comm]

/-- The difference quotients of `0` vanish. -/
theorem diffQuot_zero (h : ℝ≥0) : T.diffQuot 0 h = 0 := by
  simp [diffQuot]

/-- A bounded operator commuting with every `T h` commutes with difference quotients. -/
theorem diffQuot_map_of_commute (C : X →L[ℂ] X) (hC : ∀ h, Commute C (T h)) (x : X)
    (h : ℝ≥0) : T.diffQuot (C x) h = C (T.diffQuot x h) := by
  have hc : T h (C x) = C (T h x) := by
    have := congrArg (fun L : X →L[ℂ] X => L x) (hC h).eq
    simpa using this.symm
  rw [diffQuot, diffQuot, ContinuousLinearMap.map_smul_of_tower, map_sub, hc]

/-- The domain of the generator: vectors whose difference quotients converge as `h ↓ 0`. -/
def domain : Submodule ℂ X where
  carrier := {x | ∃ y : X, Tendsto (T.diffQuot x) (𝓝[>] 0) (𝓝 y)}
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, (ha.add hb).congr fun h => (T.diffQuot_add x y h).symm⟩
  zero_mem' := ⟨0, by
    have : T.diffQuot 0 = fun _ => 0 := funext T.diffQuot_zero
    rw [this]
    exact tendsto_const_nhds⟩
  smul_mem' := by
    rintro c x ⟨a, ha⟩
    exact ⟨c • a, (ha.const_smul c).congr fun h => (T.diffQuot_smul c x h).symm⟩

/-- The value `A x = - lim_{h ↓ 0} h⁻¹ (T h x - x)` of the negative generator. -/
noncomputable def negGenFun (x : T.domain) : X :=
  -limUnder (𝓝[>] (0 : ℝ≥0)) (T.diffQuot x)

/-- The difference quotients of `x ∈ D(A)` converge to `-A x` (subtype form). -/
theorem tendsto_negGenFun (x : T.domain) :
    Tendsto (T.diffQuot x) (𝓝[>] 0) (𝓝 (-T.negGenFun x)) := by
  rw [negGenFun, neg_neg]
  exact tendsto_nhds_limUnder x.2

/-- Uniqueness of the limit defining `A x` (subtype form). -/
theorem negGenFun_eq_of_tendsto (x : T.domain) {y : X}
    (h : Tendsto (T.diffQuot x) (𝓝[>] 0) (𝓝 (-y))) : T.negGenFun x = y :=
  neg_injective (tendsto_nhds_unique (T.tendsto_negGenFun x) h)

/-- The negative generator `A` of the semigroup (so that formally `T t = e^{-tA}`), as a
partially defined linear operator with domain `T.domain`. -/
noncomputable def negGen : X →ₗ.[ℂ] X where
  domain := T.domain
  toFun :=
    { toFun := T.negGenFun
      map_add' := fun x y => by
        apply T.negGenFun_eq_of_tendsto
        rw [neg_add]
        exact ((T.tendsto_negGenFun x).add (T.tendsto_negGenFun y)).congr fun h =>
          (T.diffQuot_add x y h).symm
      map_smul' := fun c x => by
        apply T.negGenFun_eq_of_tendsto
        rw [RingHom.id_apply, ← smul_neg]
        exact ((T.tendsto_negGenFun x).const_smul c).congr fun h =>
          (T.diffQuot_smul c x h).symm }

/-- The domain of `A` is `T.domain`. -/
@[simp]
theorem negGen_domain : T.negGen.domain = T.domain := rfl

/-- Membership in the domain of the negative generator. -/
theorem mem_domain_iff {x : X} :
    x ∈ T.negGen.domain ↔ ∃ y : X, Tendsto (T.diffQuot x) (𝓝[>] 0) (𝓝 y) := Iff.rfl

/-- The difference quotients of `x ∈ D(A)` converge to `-A x`. -/
theorem tendsto_diffQuot_negGen {x : X} (hx : x ∈ T.negGen.domain) :
    Tendsto (T.diffQuot x) (𝓝[>] 0) (𝓝 (-T.negGen ⟨x, hx⟩)) :=
  T.tendsto_negGenFun ⟨x, hx⟩

/-- If the difference quotients of `x` converge to `-y`, then `x ∈ D(A)`. -/
theorem mem_domain_of_tendsto {x y : X} (h : Tendsto (T.diffQuot x) (𝓝[>] 0) (𝓝 (-y))) :
    x ∈ T.negGen.domain := ⟨-y, h⟩

/-- If the difference quotients of `x ∈ D(A)` converge to `-y`, then `A x = y`. -/
theorem negGen_eq_of_tendsto {x y : X} (hx : x ∈ T.negGen.domain)
    (h : Tendsto (T.diffQuot x) (𝓝[>] 0) (𝓝 (-y))) : T.negGen ⟨x, hx⟩ = y :=
  T.negGenFun_eq_of_tendsto ⟨x, hx⟩ h

/-- Congruence for the negative generator applied to equal vectors. -/
theorem negGen_congr {x y : X} (hx : x ∈ T.negGen.domain) (hy : y ∈ T.negGen.domain)
    (h : x = y) : T.negGen ⟨x, hx⟩ = T.negGen ⟨y, hy⟩ := by
  subst h
  rfl

/-- `A (c x) = c (A x)`. -/
theorem negGen_smul (c : ℂ) {x : X} (hx : x ∈ T.negGen.domain) :
    T.negGen ⟨c • x, T.negGen.domain.smul_mem c hx⟩ = c • T.negGen ⟨x, hx⟩ :=
  T.negGen.toFun.map_smul c ⟨x, hx⟩

/-- `A (x + y) = A x + A y`. -/
theorem negGen_add {x y : X} (hx : x ∈ T.negGen.domain) (hy : y ∈ T.negGen.domain) :
    T.negGen ⟨x + y, T.negGen.domain.add_mem hx hy⟩ =
      T.negGen ⟨x, hx⟩ + T.negGen ⟨y, hy⟩ :=
  T.negGen.toFun.map_add ⟨x, hx⟩ ⟨y, hy⟩

/-- A bounded operator commuting with every `T h` maps `D(A)` into itself. -/
theorem map_mem_domain_of_commute (C : X →L[ℂ] X) (hC : ∀ h, Commute C (T h)) {x : X}
    (hx : x ∈ T.negGen.domain) : C x ∈ T.negGen.domain := by
  refine T.mem_domain_of_tendsto (y := C (T.negGen ⟨x, hx⟩)) ?_
  rw [← map_neg]
  exact ((C.continuous.tendsto _).comp (T.tendsto_diffQuot_negGen hx)).congr fun h =>
    (T.diffQuot_map_of_commute C hC x h).symm

/-- A bounded operator commuting with every `T h` commutes with `A` on `D(A)`. -/
theorem negGen_map_of_commute (C : X →L[ℂ] X) (hC : ∀ h, Commute C (T h)) {x : X}
    (hx : x ∈ T.negGen.domain) :
    T.negGen ⟨C x, T.map_mem_domain_of_commute C hC hx⟩ = C (T.negGen ⟨x, hx⟩) := by
  apply T.negGen_eq_of_tendsto
  rw [← map_neg]
  exact ((C.continuous.tendsto _).comp (T.tendsto_diffQuot_negGen hx)).congr fun h =>
    (T.diffQuot_map_of_commute C hC x h).symm

/-- `T t` maps `D(A)` into itself. -/
theorem operator_mem_domain (t : ℝ≥0) {x : X} (hx : x ∈ T.negGen.domain) :
    T t x ∈ T.negGen.domain :=
  T.map_mem_domain_of_commute (T t) (fun h => T.commute_operator t h) hx

/-- `A (T t x) = T t (A x)` for `x ∈ D(A)`. -/
theorem negGen_operator (t : ℝ≥0) {x : X} (hx : x ∈ T.negGen.domain) :
    T.negGen ⟨T t x, T.operator_mem_domain t hx⟩ = T t (T.negGen ⟨x, hx⟩) :=
  T.negGen_map_of_commute (T t) (fun h => T.commute_operator t h) hx

/-! ### Differentiability of orbits -/

/-- Right difference quotients at time `t` converge to `-T t (A x)`. -/
theorem tendsto_diffQuot_add {x : X} (hx : x ∈ T.negGen.domain) (t : ℝ≥0) :
    Tendsto (fun h : ℝ≥0 => (h : ℝ)⁻¹ • (T (t + h) x - T t x)) (𝓝[>] 0)
      (𝓝 (-T t (T.negGen ⟨x, hx⟩))) := by
  rw [← map_neg]
  refine (((T t).continuous.tendsto _).comp (T.tendsto_diffQuot_negGen hx)).congr fun h => ?_
  change T t ((h : ℝ)⁻¹ • (T h x - x)) = (h : ℝ)⁻¹ • (T (t + h) x - T t x)
  rw [ContinuousLinearMap.map_smul_of_tower, map_sub, T.add_apply]

/-- `y ↦ (y - t)₊` maps right neighbourhoods of `t` to right neighbourhoods of `0`. -/
theorem tendsto_toNNReal_sub (t : ℝ≥0) :
    Tendsto (fun y : ℝ => Real.toNNReal (y - t)) (𝓝[>] (t : ℝ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h : Tendsto (fun y : ℝ => Real.toNNReal (y - t)) (𝓝 (t : ℝ))
        (𝓝 (Real.toNNReal ((t : ℝ) - t))) :=
      (continuous_real_toNNReal.tendsto _).comp ((continuous_id.sub continuous_const).tendsto _)
    rw [sub_self, Real.toNNReal_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact Set.mem_Ioi.mpr (Real.toNNReal_pos.mpr (sub_pos.mpr hy))

/-- `y ↦ (t - y)₊` maps left neighbourhoods of `t` to right neighbourhoods of `0`. -/
theorem tendsto_toNNReal_const_sub (t : ℝ) :
    Tendsto (fun y : ℝ => Real.toNNReal (t - y)) (𝓝[<] t) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h : Tendsto (fun y : ℝ => Real.toNNReal (t - y)) (𝓝 t)
        (𝓝 (Real.toNNReal (t - t))) :=
      (continuous_real_toNNReal.tendsto _).comp ((continuous_const.sub continuous_id).tendsto _)
    rw [sub_self, Real.toNNReal_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact Set.mem_Ioi.mpr (Real.toNNReal_pos.mpr (sub_pos.mpr hy))

/-- Right derivative of the orbit `s ↦ T s x` on `(t, ∞)` for `x ∈ D(A)`. -/
theorem hasDerivWithinAt_orbit_Ioi {x : X} (hx : x ∈ T.negGen.domain) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ => T s.toNNReal x) (-T t (T.negGen ⟨x, hx⟩))
      (Set.Ioi (t : ℝ)) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : Set.Ioi (t : ℝ) \ {(t : ℝ)} = Set.Ioi (t : ℝ) := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, and_iff_left_iff_imp]
    exact fun hy => ne_of_gt hy
  rw [hdiff]
  refine ((T.tendsto_diffQuot_add hx t).comp (tendsto_toNNReal_sub t)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyt : (t : ℝ) < y := hy
  have hy0 : (0 : ℝ) ≤ y := le_trans t.coe_nonneg hyt.le
  have hcoe : ((Real.toNNReal (y - t) : ℝ≥0) : ℝ) = y - t :=
    Real.coe_toNNReal _ (sub_nonneg.mpr hyt.le)
  have htoNN : Real.toNNReal y = t + Real.toNNReal (y - t) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, hcoe, Real.coe_toNNReal y hy0]
    ring
  change ((Real.toNNReal (y - t) : ℝ≥0) : ℝ)⁻¹ •
      (T (t + Real.toNNReal (y - t)) x - T t x) =
    slope (fun s : ℝ => T (Real.toNNReal s) x) (t : ℝ) y
  rw [slope_def_module, hcoe, Real.toNNReal_coe, htoNN]

/-- Right derivative of the orbit `s ↦ T s x` at every `t ≥ 0`, for `x ∈ D(A)`:
`d/ds T s x = -T t (A x)`. -/
theorem hasDerivWithinAt_orbit_Ici {x : X} (hx : x ∈ T.negGen.domain) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ => T s.toNNReal x) (-T t (T.negGen ⟨x, hx⟩))
      (Set.Ici (t : ℝ)) t :=
  (T.hasDerivWithinAt_orbit_Ioi hx t).Ici_of_Ioi

/-- The orbit integral `∫₀ᵘ T s x ds`. -/
noncomputable def orbitIntegral (x : X) (u : ℝ) : X :=
  ∫ s in (0 : ℝ)..u, T s.toNNReal x

/-- Unfolding of the orbit integral. -/
theorem orbitIntegral_apply (x : X) (u : ℝ) :
    T.orbitIntegral x u = ∫ s in (0 : ℝ)..u, T s.toNNReal x := rfl

/-- The orbit integral over `[0, 0]` vanishes. -/
theorem orbitIntegral_zero (x : X) : T.orbitIntegral x 0 = 0 :=
  intervalIntegral.integral_same

/-! ### Rescaling -/

/-- The rescaled semigroup `t ↦ e^{c t} T t`. -/
noncomputable def rescale (c : ℂ) : C0Semigroup X where
  operator t := Complex.exp (c * (t : ℝ)) • T t
  operator_zero := by simp [T.operator_zero]
  operator_add s t := by
    ext x
    change Complex.exp (c * ((s + t : ℝ≥0) : ℝ)) • T (s + t) x =
      Complex.exp (c * (s : ℝ)) • T s (Complex.exp (c * (t : ℝ)) • T t x)
    rw [T.add_apply, map_smul, smul_smul, NNReal.coe_add, ofReal_add, mul_add, Complex.exp_add]
  continuous_orbit x := by
    have h1 : Continuous fun t : ℝ≥0 => Complex.exp (c * ((t : ℝ) : ℂ)) := by fun_prop
    exact h1.smul (T.continuous_orbit x)

/-- Unfolding of the rescaled semigroup. -/
theorem rescale_apply (c : ℂ) (t : ℝ≥0) (x : X) :
    T.rescale c t x = Complex.exp (c * (t : ℝ)) • T t x := rfl

/-- Rescaling by `-c` undoes rescaling by `c`. -/
theorem rescale_rescale (c : ℂ) : (T.rescale c).rescale (-c) = T := by
  ext t x
  rw [rescale_apply, rescale_apply, smul_smul, ← Complex.exp_add, neg_mul, neg_add_cancel,
    Complex.exp_zero, one_smul]

/-- Difference quotients of the rescaled semigroup in terms of those of `T`. -/
theorem diffQuot_rescale (c : ℂ) (x : X) (h : ℝ≥0) :
    (T.rescale c).diffQuot x h = Complex.exp (c * (h : ℝ)) • T.diffQuot x h +
      ((h : ℝ)⁻¹ • (Complex.exp (c * (h : ℝ)) - 1)) • x := by
  simp only [diffQuot_apply, rescale_apply, ← Complex.coe_smul]
  module

/-- `h⁻¹ (e^{ch} - 1) → c` as `h ↓ 0`. -/
theorem tendsto_exp_slope (c : ℂ) :
    Tendsto (fun h : ℝ≥0 => (h : ℝ)⁻¹ • (Complex.exp (c * (h : ℝ)) - 1)) (𝓝[>] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun s : ℝ => Complex.exp (c * s)) c 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul c).cexp
    simpa using this
  have := tendsto_slope_nnreal_of_hasDerivAt hd
  simpa using this

/-- For `x ∈ D(A)`, the difference quotients of `e^{ct} T t` at `x` converge to `-(A x - c x)`. -/
theorem tendsto_diffQuot_rescale (c : ℂ) {x : X} (hx : x ∈ T.negGen.domain) :
    Tendsto ((T.rescale c).diffQuot x) (𝓝[>] 0) (𝓝 (-(T.negGen ⟨x, hx⟩ - c • x))) := by
  have h1 : Tendsto (fun h : ℝ≥0 => Complex.exp (c * (h : ℝ))) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun h : ℝ≥0 => Complex.exp (c * ((h : ℝ) : ℂ)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have := (h1.smul (T.tendsto_diffQuot_negGen hx)).add ((tendsto_exp_slope c).smul_const x)
  have e : -(T.negGen ⟨x, hx⟩ - c • x) = (1 : ℂ) • -T.negGen ⟨x, hx⟩ + c • x := by
    rw [one_smul, neg_sub, neg_add_eq_sub]
  rw [e]
  exact this.congr fun h => (T.diffQuot_rescale c x h).symm

/-- The domain of the generator is invariant under rescaling (one inclusion). -/
theorem mem_domain_rescale (c : ℂ) {x : X} (hx : x ∈ T.negGen.domain) :
    x ∈ (T.rescale c).negGen.domain :=
  (T.rescale c).mem_domain_of_tendsto (T.tendsto_diffQuot_rescale c hx)

/-- The rescaled semigroup `e^{c t} T t` has the same generator domain as `T`. -/
theorem mem_domain_rescale_iff (c : ℂ) {x : X} :
    x ∈ (T.rescale c).negGen.domain ↔ x ∈ T.negGen.domain := by
  refine ⟨fun h => ?_, T.mem_domain_rescale c⟩
  have := (T.rescale c).mem_domain_rescale (-c) h
  rwa [rescale_rescale] at this

/-- The negative generator of `e^{c t} T t` is `A - c`. -/
theorem negGen_rescale (c : ℂ) {x : X} (hx : x ∈ T.negGen.domain)
    (hx' : x ∈ (T.rescale c).negGen.domain) :
    (T.rescale c).negGen ⟨x, hx'⟩ = T.negGen ⟨x, hx⟩ - c • x :=
  (T.rescale c).negGen_eq_of_tendsto _ (T.tendsto_diffQuot_rescale c hx)

variable [CompleteSpace X]

/-- Left derivative of the orbit `s ↦ T s x` at `t > 0`, for `x ∈ D(A)`. -/
theorem hasDerivWithinAt_orbit_Iic {x : X} (hx : x ∈ T.negGen.domain) {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt (fun s : ℝ => T s.toNNReal x) (-T t.toNNReal (T.negGen ⟨x, hx⟩))
      (Set.Iic t) t := by
  obtain ⟨C, -, hC⟩ := T.exists_norm_le t.toNNReal
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : Set.Iic t \ {t} = Set.Iio t := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_singleton_iff, Set.mem_Iio]
    exact ⟨fun hy => lt_of_le_of_ne hy.1 hy.2, fun hy => ⟨hy.le, hy.ne⟩⟩
  rw [hdiff]
  have horbit : Tendsto (fun y : ℝ => T y.toNNReal (-T.negGen ⟨x, hx⟩)) (𝓝[<] t)
      (𝓝 (T t.toNNReal (-T.negGen ⟨x, hx⟩))) :=
    ((T.continuous_orbit_toNNReal _).tendsto t).mono_left nhdsWithin_le_nhds
  have hquot : Tendsto (fun y : ℝ => T.diffQuot x (Real.toNNReal (t - y))) (𝓝[<] t)
      (𝓝 (-T.negGen ⟨x, hx⟩)) :=
    (T.tendsto_diffQuot_negGen hx).comp (tendsto_toNNReal_const_sub t)
  have hbd : ∀ᶠ y in 𝓝[<] t, ‖T y.toNNReal‖ ≤ C := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hC _ (Real.toNNReal_le_toNNReal (le_of_lt hy))
  have hmain := tendsto_apply_of_eventually_norm_le (fun y : ℝ => T y.toNNReal)
    (T t.toNNReal) (fun y : ℝ => T.diffQuot x (Real.toNNReal (t - y))) _ C hbd horbit hquot
  rw [map_neg] at hmain
  refine hmain.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with y hy
  have hcoe : ((Real.toNNReal (t - y) : ℝ≥0) : ℝ) = t - y :=
    Real.coe_toNNReal _ (sub_nonneg.mpr hy.2.le)
  have hsum : Real.toNNReal y + Real.toNNReal (t - y) = Real.toNNReal t := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, hcoe, Real.coe_toNNReal y hy.1.le,
      Real.coe_toNNReal t (hy.1.trans hy.2).le]
    ring
  have hinv : (y - t)⁻¹ = -(t - y)⁻¹ := by rw [neg_inv, neg_sub]
  change T y.toNNReal (T.diffQuot x (Real.toNNReal (t - y)))
    = slope (fun s : ℝ => T (Real.toNNReal s) x) t y
  rw [T.diffQuot_apply, ContinuousLinearMap.map_smul_of_tower, map_sub, ← T.add_apply, hsum,
    hcoe, slope_def_module, hinv, neg_smul, ← smul_neg, neg_sub]

/-- **Differentiability of orbits.** For `x ∈ D(A)` and `t > 0`, the orbit `s ↦ T s x` is
differentiable at `t` with derivative `-T t (A x)`. -/
theorem hasDerivAt_orbit {x : X} (hx : x ∈ T.negGen.domain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => T s.toNNReal x) (-T t.toNNReal (T.negGen ⟨x, hx⟩)) t := by
  have hright := T.hasDerivWithinAt_orbit_Ici hx t.toNNReal
  rw [Real.coe_toNNReal t ht.le] at hright
  have hunion := (T.hasDerivWithinAt_orbit_Iic hx ht).union hright
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion

/-- The derivative of the orbit can equally be written as `-A (T t x)`. -/
theorem hasDerivAt_orbit' {x : X} (hx : x ∈ T.negGen.domain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => T s.toNNReal x)
      (-T.negGen ⟨T t.toNNReal x, T.operator_mem_domain _ hx⟩) t := by
  rw [T.negGen_operator]
  exact T.hasDerivAt_orbit hx ht

/-! ### Orbit integrals -/

/-- **Fundamental identity.** For `x ∈ D(A)`, `T t x - x = -∫₀ᵗ T s (A x) ds`. -/
theorem operator_sub_eq_neg_orbitIntegral {x : X} (hx : x ∈ T.negGen.domain) (t : ℝ≥0) :
    T t x - x = -T.orbitIntegral (T.negGen ⟨x, hx⟩) t := by
  have hcont : ContinuousOn (fun s : ℝ => T s.toNNReal x) (Set.Icc 0 t) :=
    (T.continuous_orbit_toNNReal x).continuousOn
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      HasDerivWithinAt (fun s : ℝ => T s.toNNReal x)
        ((fun s : ℝ => -T s.toNNReal (T.negGen ⟨x, hx⟩)) s) (Set.Ioi s) s := by
    intro s hs
    have h := T.hasDerivWithinAt_orbit_Ioi hx s.toNNReal
    rwa [Real.coe_toNNReal s hs.1.le] at h
  have hint : IntervalIntegrable (fun s : ℝ => -T s.toNNReal (T.negGen ⟨x, hx⟩))
      MeasureTheory.volume 0 t :=
    ((T.continuous_orbit_toNNReal _).neg).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.coe_nonneg hcont
    hderiv hint
  rw [intervalIntegral.integral_neg, Real.toNNReal_coe, Real.toNNReal_zero, T.zero_apply]
    at hftc
  rw [← hftc, orbitIntegral_apply]

/-- The orbit integral is differentiable in its upper limit, with derivative `T u x`. -/
theorem hasDerivAt_orbitIntegral (x : X) (u : ℝ) :
    HasDerivAt (T.orbitIntegral x) (T u.toNNReal x) u :=
  ((T.continuous_orbit_toNNReal x).integral_hasStrictDerivAt 0 u).hasDerivAt

/-- `T h (∫₀ᵗ T s x ds) = ∫₀^{t+h} T s x ds - ∫₀ʰ T s x ds`. -/
theorem operator_orbitIntegral (x : X) (t h : ℝ≥0) :
    T h (T.orbitIntegral x t) = T.orbitIntegral x (t + h) - T.orbitIntegral x h := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ => T s.toNNReal x)
      MeasureTheory.volume a b :=
    fun a b => (T.continuous_orbit_toNNReal x).intervalIntegrable a b
  have hshift : Set.EqOn (fun s : ℝ => T h (T s.toNNReal x))
      (fun s : ℝ => T (Real.toNNReal (s + h)) x) (Set.uIcc (0 : ℝ) t) := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := by
      rw [Set.uIcc_of_le t.coe_nonneg] at hs
      exact hs.1
    have hcoe : Real.toNNReal (s + h) = h + Real.toNNReal s := by
      apply NNReal.coe_injective
      rw [NNReal.coe_add, Real.coe_toNNReal s hs0,
        Real.coe_toNNReal _ (add_nonneg hs0 h.coe_nonneg), add_comm]
    change T h (T s.toNNReal x) = T (Real.toNNReal (s + h)) x
    rw [hcoe, T.add_apply]
  rw [orbitIntegral, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hint 0 t),
    intervalIntegral.integral_congr hshift,
    intervalIntegral.integral_comp_add_right (fun s : ℝ => T s.toNNReal x) (h : ℝ), zero_add,
    orbitIntegral, orbitIntegral,
    intervalIntegral.integral_interval_sub_left (hint 0 _) (hint 0 _)]

/-- The difference quotients of `∫₀ᵗ T s x ds` converge to `-(x - T t x)`. -/
theorem tendsto_diffQuot_orbitIntegral (x : X) (t : ℝ≥0) :
    Tendsto (T.diffQuot (T.orbitIntegral x t)) (𝓝[>] 0) (𝓝 (-(x - T t x))) := by
  have ht := tendsto_slope_nnreal_of_hasDerivAt (T.hasDerivAt_orbitIntegral x t)
  have h0 := tendsto_slope_nnreal_of_hasDerivAt (T.hasDerivAt_orbitIntegral x 0)
  rw [Real.toNNReal_coe] at ht
  rw [Real.toNNReal_zero, T.zero_apply] at h0
  rw [neg_sub]
  refine (ht.sub h0).congr fun h => ?_
  rw [diffQuot_apply, T.operator_orbitIntegral, zero_add, T.orbitIntegral_zero, sub_zero,
    ← smul_sub, sub_right_comm]

/-- Every orbit integral `∫₀ᵗ T s x ds` belongs to `D(A)`. -/
theorem orbitIntegral_mem_domain (x : X) (t : ℝ≥0) :
    T.orbitIntegral x t ∈ T.negGen.domain :=
  T.mem_domain_of_tendsto (T.tendsto_diffQuot_orbitIntegral x t)

/-- `A (∫₀ᵗ T s x ds) = x - T t x`. -/
theorem negGen_orbitIntegral (x : X) (t : ℝ≥0) :
    T.negGen ⟨T.orbitIntegral x t, T.orbitIntegral_mem_domain x t⟩ = x - T t x :=
  T.negGen_eq_of_tendsto _ (T.tendsto_diffQuot_orbitIntegral x t)

/-! ### The twisted integral `Q_t(ξ)` -/

/-- The integrand `s ↦ e^{iξ(t-s)} T s x` of the twisted integral. -/
noncomputable def twistedIntegrand (ξ t : ℝ) (x : X) (s : ℝ) : X :=
  Complex.exp (((ξ * (t - s) : ℝ) : ℂ) * I) • T s.toNNReal x

omit [CompleteSpace X] in
/-- Continuity of the twisted integrand. -/
theorem continuous_twistedIntegrand (ξ t : ℝ) (x : X) :
    Continuous (T.twistedIntegrand ξ t x) := by
  have h : Continuous fun s : ℝ => Complex.exp (((ξ * (t - s) : ℝ) : ℂ) * I) := by fun_prop
  exact h.smul (T.continuous_orbit_toNNReal x)

omit [CompleteSpace X] in
/-- The twisted integrand is additive in the vector. -/
theorem twistedIntegrand_add (ξ t : ℝ) (x y : X) :
    T.twistedIntegrand ξ t (x + y) = T.twistedIntegrand ξ t x + T.twistedIntegrand ξ t y := by
  funext s
  simp only [twistedIntegrand, map_add, smul_add, Pi.add_apply]

omit [CompleteSpace X] in
/-- The twisted integrand is homogeneous in the vector. -/
theorem twistedIntegrand_smul (ξ t : ℝ) (c : ℂ) (x : X) :
    T.twistedIntegrand ξ t (c • x) = c • T.twistedIntegrand ξ t x := by
  funext s
  simp only [twistedIntegrand, map_smul, Pi.smul_apply]
  rw [smul_comm]

omit [CompleteSpace X] in
/-- `‖e^{iξ(t-s)} T s x‖ = ‖T s x‖`. -/
theorem norm_twistedIntegrand (ξ t : ℝ) (x : X) (s : ℝ) :
    ‖T.twistedIntegrand ξ t x s‖ = ‖T s.toNNReal x‖ := by
  rw [twistedIntegrand, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

omit [CompleteSpace X] in
/-- `‖∫₀ᵗ e^{iξ(t-s)} T s x ds‖ ≤ t M ‖x‖` when `‖T s‖ ≤ M` on `[0, t]`. -/
theorem norm_integral_twistedIntegrand_le (ξ : ℝ) (t : ℝ≥0) {M : ℝ}
    (hM : ∀ s : ℝ≥0, s ≤ t → ‖T s‖ ≤ M) (x : X) :
    ‖∫ s in (0 : ℝ)..t, T.twistedIntegrand ξ t x s‖ ≤ t * M * ‖x‖ := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
    (C := M * ‖x‖) (f := T.twistedIntegrand ξ t x) (fun s hs => by
      rw [norm_twistedIntegrand]
      have hs' : s.toNNReal ≤ t := by
        rw [Set.uIoc_of_le t.coe_nonneg] at hs
        exact Real.toNNReal_le_iff_le_coe.mpr hs.2
      exact ((T s.toNNReal).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hM _ hs') (norm_nonneg x)))
  rw [sub_zero, abs_of_nonneg t.coe_nonneg] at this
  calc _ ≤ M * ‖x‖ * t := this
    _ = t * M * ‖x‖ := by ring

omit [CompleteSpace X] in
/-- The twisted integral `x ↦ ∫₀ᵗ e^{iξ(t-s)} T s x ds` as a linear map. -/
noncomputable def twistedIntegralLinear (ξ : ℝ) (t : ℝ≥0) : X →ₗ[ℂ] X where
  toFun x := ∫ s in (0 : ℝ)..t, T.twistedIntegrand ξ t x s
  map_add' x y := by
    rw [twistedIntegrand_add]
    exact intervalIntegral.integral_add
      ((T.continuous_twistedIntegrand ξ t x).intervalIntegrable _ _)
      ((T.continuous_twistedIntegrand ξ t y).intervalIntegrable _ _)
  map_smul' c x := by
    rw [twistedIntegrand_smul, RingHom.id_apply]
    exact intervalIntegral.integral_smul c _

/-- The twisted integral `Q_t(ξ) x := ∫₀ᵗ e^{iξ(t-s)} T s x ds`, a bounded operator on `X`. -/
noncomputable def twistedIntegral (ξ : ℝ) (t : ℝ≥0) : X →L[ℂ] X :=
  (T.twistedIntegralLinear ξ t).mkContinuousOfExistsBound (by
    obtain ⟨C, -, hC⟩ := T.exists_norm_le t
    exact ⟨t * C, fun x => T.norm_integral_twistedIntegrand_le ξ t hC x⟩)

/-- Unfolding of the twisted integral. -/
theorem twistedIntegral_apply (ξ : ℝ) (t : ℝ≥0) (x : X) :
    T.twistedIntegral ξ t x = ∫ s in (0 : ℝ)..t, Complex.exp (((ξ * (t - s) : ℝ) : ℂ) * I) •
      T s.toNNReal x := rfl

/-- `‖Q_t(ξ)‖ ≤ t M` whenever `‖T s‖ ≤ M` for `0 ≤ s ≤ t`. -/
theorem norm_twistedIntegral_le (ξ : ℝ) (t : ℝ≥0) {M : ℝ}
    (hM : ∀ s : ℝ≥0, s ≤ t → ‖T s‖ ≤ M) : ‖T.twistedIntegral ξ t‖ ≤ t * M :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg t.coe_nonneg (T.nonneg_of_norm_le (hM 0 (zero_le : (0 : ℝ≥0) ≤ t))))
    (fun x => T.norm_integral_twistedIntegrand_le ξ t hM x)

/-- `Q_t(ξ) x = e^{iξt} ∫₀ᵗ e^{-iξs} T s x ds`, an orbit integral of the rescaled semigroup. -/
theorem twistedIntegral_eq_smul_orbitIntegral (ξ : ℝ) (t : ℝ≥0) (x : X) :
    T.twistedIntegral ξ t x = Complex.exp (((ξ * t : ℝ) : ℂ) * I) •
      (T.rescale (-((ξ : ℂ) * I))).orbitIntegral x t := by
  rw [twistedIntegral_apply, orbitIntegral_apply, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs0 : 0 ≤ s := by
    rw [Set.uIcc_of_le t.coe_nonneg] at hs
    exact hs.1
  simp only [rescale_apply, smul_smul, Real.coe_toNNReal s hs0, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end C0Semigroup

end BeurlingKatoRevisited.ComplexC0Semigroup
