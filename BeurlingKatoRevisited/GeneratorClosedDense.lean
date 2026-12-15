/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import BeurlingKatoRevisited.ComplexC0Semigroup

/-!
# The generator of a `C₀`-semigroup is closed and densely defined

Let `T` be a strongly continuous semigroup on a complex Banach space `X`, with negative
generator `A` (so that formally `T t = e^{-tA}`). We prove:

* `tendsto_average_orbitIntegral`: the averages `t⁻¹ ∫₀ᵗ T s x ds` converge to `x` as `t ↓ 0`
  (time parameter in `ℝ≥0`; `tendsto_average_orbitIntegral_real` is the version with a real
  time parameter).
* `dense_domain`: the domain of `A` is dense in `X`.
* `operator_sub_eq_neg_orbitIntegral_of_mem_closure_graph`: if `(x, y)` lies in the closure of
  the graph of `A`, then `T t x - x = -∫₀ᵗ T s y ds` for every `t ≥ 0`.
* `isClosed_graph_negGen`: the graph `{(x, A x)}` of `A` is closed in `X × X`;
  equivalently, `negGen_isClosed`: `A` is closed in the sense of `LinearPMap.IsClosed`.
-/

namespace BeurlingKatoRevisited.GeneratorClosedDense

open Filter Set Topology
open scoped NNReal
open BeurlingKatoRevisited.ComplexC0Semigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable (T : C0Semigroup X)

/-- The averages `t⁻¹ ∫₀ᵗ T s x ds` converge to `x` as the real time `t ↓ 0`. -/
theorem tendsto_average_orbitIntegral_real (x : X) :
    Tendsto (fun t : ℝ => t⁻¹ • T.orbitIntegral x t) (𝓝[>] 0) (𝓝 x) := by
  have h := (T.hasDerivAt_orbitIntegral x 0).tendsto_slope_zero_right
  rw [Real.toNNReal_zero, T.zero_apply] at h
  refine h.congr fun t => ?_
  rw [zero_add, T.orbitIntegral_zero, sub_zero]

/-- The averages `t⁻¹ ∫₀ᵗ T s x ds` converge to `x` as `t ↓ 0` in `ℝ≥0`. -/
theorem tendsto_average_orbitIntegral (x : X) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • T.orbitIntegral x t) (𝓝[>] 0) (𝓝 x) := by
  have h := tendsto_slope_nnreal_of_hasDerivAt (T.hasDerivAt_orbitIntegral x 0)
  rw [Real.toNNReal_zero, T.zero_apply] at h
  refine h.congr fun t => ?_
  rw [zero_add, T.orbitIntegral_zero, sub_zero]

/-- The averages `t⁻¹ ∫₀ᵗ T s x ds` lie in the domain of the generator. -/
theorem average_orbitIntegral_mem_domain (x : X) (t : ℝ≥0) :
    (t : ℝ)⁻¹ • T.orbitIntegral x t ∈ T.domain :=
  Submodule.smul_of_tower_mem _ _ (T.orbitIntegral_mem_domain x t)

/-- The domain of the generator of a `C₀`-semigroup is dense. -/
theorem dense_domain : Dense (T.domain : Set X) := fun x =>
  mem_closure_of_tendsto (tendsto_average_orbitIntegral T x)
    (Eventually.of_forall fun t => average_orbitIntegral_mem_domain T x t)

/-- The domain of the negative generator `A` is dense (`LinearPMap` form). -/
theorem dense_negGen_domain : Dense (T.negGen.domain : Set X) :=
  dense_domain T

/-- The orbit integral `∫₀ᵗ T s x ds` is the value at `x` of a bounded operator. -/
theorem orbitIntegral_eq_twistedIntegral (x : X) (t : ℝ≥0) :
    T.orbitIntegral x t = T.twistedIntegral 0 t x := by
  rw [C0Semigroup.twistedIntegral_apply, C0Semigroup.orbitIntegral_apply]
  apply intervalIntegral.integral_congr
  intro s _
  simp

/-- For fixed `t ≥ 0`, the map `x ↦ ∫₀ᵗ T s x ds` is continuous. -/
theorem continuous_orbitIntegral (t : ℝ≥0) :
    Continuous fun x : X => T.orbitIntegral x t := by
  simp_rw [orbitIntegral_eq_twistedIntegral T]
  exact (T.twistedIntegral 0 t).continuous

/-- The graph `{(x, A x) | x ∈ D(A)}` of the negative generator, as a set. -/
def graphSet : Set (X × X) :=
  {p | ∃ h : p.1 ∈ T.domain, T.negGen ⟨p.1, h⟩ = p.2}

/-- If `(x, y)` lies in the closure of the graph of `A`, then `T t x - x = -∫₀ᵗ T s y ds`
for every `t ≥ 0`. -/
theorem operator_sub_eq_neg_orbitIntegral_of_mem_closure_graph {p : X × X}
    (hp : p ∈ closure (graphSet T)) (t : ℝ≥0) :
    T t p.1 - p.1 = -T.orbitIntegral p.2 t := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  have h1 : Tendsto (fun n => (u n).1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n => (u n).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hlim
  have hL : Tendsto (fun n => T t (u n).1 - (u n).1) atTop (𝓝 (T t p.1 - p.1)) :=
    (((T t).continuous.tendsto p.1).comp h1).sub h1
  have hR : Tendsto (fun n => -T.orbitIntegral (u n).2 t) atTop
      (𝓝 (-T.orbitIntegral p.2 t)) :=
    (((continuous_orbitIntegral T t).tendsto p.2).comp h2).neg
  refine tendsto_nhds_unique hL (hR.congr fun n => ?_)
  obtain ⟨hmem, hval⟩ := hu n
  rw [T.operator_sub_eq_neg_orbitIntegral hmem t, hval]

/-- The graph of the negative generator of a `C₀`-semigroup is closed in `X × X`. -/
theorem isClosed_graph_negGen :
    IsClosed {p : X × X | ∃ h : p.1 ∈ T.domain, T.negGen ⟨p.1, h⟩ = p.2} := by
  refine isClosed_of_closure_subset fun p hp => ?_
  have hid := operator_sub_eq_neg_orbitIntegral_of_mem_closure_graph T hp
  have hq : Tendsto (T.diffQuot p.1) (𝓝[>] 0) (𝓝 (-p.2)) := by
    refine ((tendsto_average_orbitIntegral T p.2).neg).congr fun t => ?_
    rw [C0Semigroup.diffQuot_apply, hid t, smul_neg]
  exact ⟨T.mem_domain_of_tendsto hq, T.negGen_eq_of_tendsto _ hq⟩

/-- The negative generator of a `C₀`-semigroup is a closed operator. -/
theorem negGen_isClosed : T.negGen.IsClosed := by
  have hset : (T.negGen.graph : Set (X × X)) = graphSet T := by
    ext ⟨a, b⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, graphSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨y, hy⟩, rfl, hy2⟩
      exact ⟨hy, hy2⟩
    · rintro ⟨h, hv⟩
      exact ⟨⟨a, h⟩, rfl, hv⟩
  rw [LinearPMap.IsClosed, hset]
  exact isClosed_graph_negGen T

end BeurlingKatoRevisited.GeneratorClosedDense
