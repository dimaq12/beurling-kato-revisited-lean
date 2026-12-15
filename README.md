# Continuous-time Beurling–Kato theory: one-point resolvent conditions, two-point Cauchy regularization, and renorming

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25231384.svg)](https://doi.org/10.5281/zenodo.25231384)

Manuscript, Lean 4 formalisation, and numerical verification suite by Dmitry Serikov.

## Contents

- `paper/beurling_kato_revisited.pdf`: the 27-page manuscript, together with its LaTeX source (`paper/beurling_kato_revisited.tex`) and bibliography (`paper/references.bib`).
- `BeurlingKatoRevisited/`: Lean 4 formalisation (Lean `v4.36.0`, Mathlib `v4.36.0`) organized into 15 modules, with a root axiom audit in `AxiomAudit.lean`.
- `scripts/verify_beurling_kato_revisited.py`: deterministic finite-dimensional numerical experiments (seed `20261215`), with recorded output in `scripts/beurling_kato_verification.json`.

## Overview of formalised modules

We work with strongly continuous semigroups `T(t) = e^{-tA}` on complex Banach spaces, building the `C₀`-semigroup and unbounded generator layer directly on top of Mathlib.

| Module | Mathematical content |
|---|---|
| `ComplexC0Semigroup` | `C₀`-semigroups indexed by `ℝ≥0`, negative generator `A`, orbit derivatives and integrals, exponential rescaling, and twisted Duhamel integrals. |
| `GeneratorClosedDense` | Dense domain and closed graph of the negative generator of any `C₀`-semigroup on a Banach space. |
| `DuhamelKatoSufficiency` | Duhamel identities and hitting-time inversion: a uniform one-point resolvent bound `‖(ζ − T(t))⁻¹‖ ≤ K` (`ζ ∈ 𝕋 \ {1}`) yields `‖(iξ + A)⁻¹‖ ≤ 2πMK / \|ξ\|` (globally and locally), together with the Laplace resolvent in the right half-plane. |
| `SectorialExtension` | Neumann resolvent perturbation; extension from the imaginary axis and right half-plane to an obtuse sector with explicit constants; divided-difference transfer from polynomial bounds to one-point resolvent bounds; detection of `\|w(1)\|`. |
| `OnePointSectorial` | Explicit sectoriality bounds for `A` from a uniform one-point resolvent condition on `T(t)`. |
| `DefectSufficiency` | Global polynomial defect sufficiency, and local (small-time) one-point and polynomial defect sufficiency yielding sectoriality of `A + ω` for every `ω > ω₀` without any strip gap. |
| `LaplaceUniqueness` | Uniqueness of Laplace transforms for bounded or exponentially bounded continuous Banach-space-valued functions on `(0, ∞)` via Mellin inversion. |
| `TwoPointCauchyNecessity` | Geometry of `K_ψ = {e^{-s} : \|arg s\| ≤ ψ} ∪ {0}`, strict separation `max_{K_ψ} \|w\| < ‖w‖_∞` when `\|w(1)\| < ‖w‖_∞`, scale-free ray `L¹` bounds for the two-point regularizer `H_Q(s)` with explicit constant `1 + 1 / cos ψ`, and abstract operator power bounds. |
| `DunfordTwoPointBridge` | Unconditional proof of the two-point Dunford–Cauchy representation `T(s) − (1 + tA)⁻¹ = (2πi)⁻¹ ∫_{∂Σ_ψ} (e^{−sλ} − (1 + tλ)⁻¹)(λ − A)⁻¹ dλ` for sectorial generators of angle `< π/2` (allowing `0 ∈ σ(A)`), yielding uniform-in-time geometric bounds `‖w(T(t))^N‖ ≤ C η^N` (`η < ‖w‖_∞`) without a regularizing factor. |
| `FeketeAndWienerAlgebra` | Fekete's lemma in `[0, ∞]` for global power rates (with the alternating `1 / ∞` sharpness counterexample when `a(1) = ∞`), multiplicative closure and two-point representation for the weighted Wiener algebra `A^{1,1}(𝔻)`, and the local divergence counterexample `w(z) = (1 − z) ∑_{m ≥ 1} z^m / m³` on `S(t) = e^t`. |
| `MainEquivalences` | Seven-way global equivalence theorem for bounded `C₀`-semigroups (sectoriality of angle `< π/2`, polynomial defect for one or all `w`, one-point resolvent bound at one or all `ζ ∈ 𝕋 \ {1}`, and Fekete rate `γ_glob(w) < ‖w‖_∞`), together with global `A^{1,1}(𝔻)` necessity and strict geometric decay `η < ‖w‖_∞` on true operator powers `w(T(t))^N`. |
| `HolomorphicExtension` | Construction of the holomorphic extension `S_ψ(z)` on `\|arg z\| < π/2 − ψ` via a regularized Dunford integral, agreement with `T(t)` on `(0, ∞)`, subsector boundedness, and the complex semigroup law `S_ψ(z₁ + z₂) = S_ψ(z₁) S_ψ(z₂)`. |
| `LocalNecessityAndGluing` | Proof that sectoriality of angle `< π/2` automatically forces uniform boundedness of `T(t)`, local small-time necessity for `A + ω` sectorial without any a priori growth hypothesis, and analytic gluing of `S_ψ` across apertures to the full sector `\|arg z\| < π/2 − θ` with strong continuity at `0` on closed subsectors. |
| `RenormingSharpness` | Invariance of exponential power rates under equivalent norms, vanishing of `lim_{t ↓ 0} ‖I − e^{−tA}‖'` for bounded `A`, and an explicit shear renorming on `ℂ²` with `sup_{t > 0} ‖I − T(t)‖' = √10 > 2` while the power rate equals `1`. |
| `LocalRenormingCounterexample` | General block-diagonal operators on `ℓ^p` and a `C₀`-semigroup `U(t) = S̃ T(t) S̃⁻¹` on `ℓ²(ℕ; ℂ²)` satisfying `‖I − U(log 4 / n)‖ ≥ (3/4)√10 > 2` for all `n ≥ 1` while `sup_{t > 0} ‖(I − U(t))^N‖ = √10` for all `N ≥ 1`. |

## Building and auditing

```bash
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`AxiomAudit.lean` verifies that all 624 audited declarations depend solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no `native_decide`, no custom axioms, and no `Lean.ofReduceBool` or `Lean.trustCompiler`.

## Numerical verification suite

```bash
python3 scripts/verify_beurling_kato_revisited.py
```

Requires Python 3 with NumPy (`>= 2.0`, for `numpy.trapezoid`) and SciPy. The script is deterministic (`seed = 20261215`) and exits with code `0` when all 21 checks pass.

## Licence

Released under the Apache-2.0 Licence; see `LICENSE`.
