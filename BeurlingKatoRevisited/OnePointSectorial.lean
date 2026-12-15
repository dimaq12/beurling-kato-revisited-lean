/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BeurlingKatoRevisited.DuhamelKatoSufficiency
import BeurlingKatoRevisited.SectorialExtension

/-!
# One-point resolvent condition implies sectoriality

For a bounded `C₀`-semigroup `T(t) = e^{-tA}` on a complex Banach space with
`sup_t ‖T t‖ ≤ M`, assume that for one point `ζ = e^{iφ₀}`, `φ₀ ∈ (0, 2π)`, the operators
`ζ - T t` (`t > 0`) are invertible with `‖(ζ - T t)⁻¹‖ ≤ K`. Then `A` is sectorial of angle
`< π/2` in the explicit form: for every `z ≠ 0` with `|arg z| ≤ π/2 + arctan(1/(4πMK))`,
`z + A` has a bounded inverse `R` with `‖z‖ ‖R‖ ≤ max 1 M · √(1 + 16 π² M² K²)`.

The proof combines the Duhamel identity with the hitting time (imaginary-axis resolvent bound
`2πMK/|ξ|`), the Laplace transform (half-plane bound `M / Re z`) and the Neumann perturbation
argument of `SectorialExtension`.
-/

namespace BeurlingKatoRevisited.OnePointSectorial

open Complex
open scoped NNReal Real
open BeurlingKatoRevisited.ComplexC0Semigroup BeurlingKatoRevisited.DuhamelKatoSufficiency
  BeurlingKatoRevisited.SectorialExtension

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The one-point resolvent operator is a bounded inverse of `iξ + A` with norm
`≤ 2πMK/|ξ|`. -/
theorem onePoint_isBoundedInverse_imag (T : C0Semigroup X) {φ₀ M K : ℝ}
    (hφ₀ : φ₀ ∈ Set.Ioo 0 (2 * π)) (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M)
    (hu : ∀ t : ℝ≥0, 0 < t →
      IsUnit (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t))
    (hK : ∀ t : ℝ≥0, 0 < t →
      ‖Ring.inverse (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t)‖ ≤ K)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∃ R : X →L[ℂ] X, IsBoundedInverse T.negGen.toFun ((ξ : ℂ) * I) R ∧
      ‖R‖ ≤ 2 * π * M * K / |ξ| := by
  rcases global_kato_onePoint_imagResolvent T hφ₀ hM hu hK hξ with ⟨h1, h2, h3⟩
  exact ⟨onePointResolvent T φ₀ ξ,
    ⟨fun x => (h1 x).1, fun x => (h1 x).2, fun y => h2 y.1 y.2⟩, h3⟩

/-- The Laplace transform gives bounded inverses of `z + A` with norm `≤ M / Re z`. -/
theorem laplace_isBoundedInverse (T : C0Semigroup X) {M : ℝ} (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M)
    {z : ℂ} (hz : 0 < z.re) :
    ∃ R : X →L[ℂ] X, IsBoundedInverse T.negGen.toFun z R ∧ ‖R‖ ≤ M / z.re := by
  rcases laplace_resolvent T hM hz with ⟨R, -, h1, h2, h3⟩
  exact ⟨R, ⟨fun x => (h1 x).1, fun x => (h1 x).2, fun y => h2 y.1 y.2⟩, h3⟩

/-- **One-point Kato sufficiency, sectorial form.** A bounded `C₀`-semigroup satisfying the
uniform one-point resolvent condition at `ζ = e^{iφ₀}` has a sectorial negative generator: on the
closed sector `|arg z| ≤ π/2 + arctan(1/(4πMK))`, `z ≠ 0`, the operator `z + A` has a bounded
inverse `R` with `‖z‖ ‖R‖ ≤ max 1 M · √(1 + 4 (2πMK)²)`. -/
theorem onePoint_sectorial (T : C0Semigroup X) {φ₀ M K : ℝ}
    (hφ₀ : φ₀ ∈ Set.Ioo 0 (2 * π)) (hMpos : 0 < M) (hKpos : 0 < K)
    (hM : ∀ t : ℝ≥0, ‖T t‖ ≤ M)
    (hu : ∀ t : ℝ≥0, 0 < t →
      IsUnit (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t))
    (hK : ∀ t : ℝ≥0, 0 < t →
      ‖Ring.inverse (Complex.exp ((φ₀ : ℂ) * I) • (1 : X →L[ℂ] X) - T t)‖ ≤ K)
    {z : ℂ} (hz : z ≠ 0)
    (harg : |arg z| ≤ π / 2 + Real.arctan (1 / (2 * (2 * π * M * K)))) :
    ∃ R : X →L[ℂ] X, IsBoundedInverse T.negGen.toFun z R ∧
      ‖z‖ * ‖R‖ ≤ max 1 M * √(1 + 4 * (2 * π * M * K) ^ 2) :=
  imagResolvent_to_sectorial_arg (by positivity)
    (fun _ hξ => onePoint_isBoundedInverse_imag T hφ₀ hM hu hK hξ)
    (fun _ hz' => laplace_isBoundedInverse T hM hz') hz harg

end BeurlingKatoRevisited.OnePointSectorial
