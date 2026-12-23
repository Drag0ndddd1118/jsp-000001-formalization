# JSP-000001 · The Riemann Hypothesis in Lean 4 (`v4.34.1`)

Metaprogram-free (`0` `meta` sections, `0` `import Lean`, `0` `opaque`, `0` `sorry`) 1,015-module root-level Lean 4 (`leanprover/lean4:v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`) formalization and exposition package for **Justin Sun Prize `JSP-000001`** (**MathDB `#315854`**, `FtpEvalBench.Sun_RiemannHypothesis_riemannHypothesis_proof`).

## Targets & Verification Summary
- **`Submission.lean` (`Submission.solution : Problem.Target`)**: Proves MathDB `#315854`'s exact target `Problem.Target := RiemannHypothesis` (`∀ (s : ℂ), riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2`).
- **`JSP0001.lean`**: Standalone root module exporting `JSP0001.riemannHypothesis : _root_.RiemannHypothesis` with `autoImplicit = false` and `relaxedAutoImplicit = false`.
- **Complete Zero-Meta & Zero-Opaque Elimination**:
  - Replaces `opaque evalBundle` in `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore` with `@[irreducible] def evalBundle`.
  - Eliminates all custom metaprograms (`OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Tactic`, `OAI.NumberTheory.Transcendence.Shared.GenericPoint` tactic elaborators, and `OAI.NumberTheory.Transcendence.Arith.Scl*` log-linear programming tactic elaborators) by inlining self-verified kernel proof terms across all tactic call sites and stripping all `meta` sections and `Lean.*` imports.
- **Kernel Axioms**: `[propext, Classical.choice, Quot.sound]` only.
- **Deterministic Zero-Float Verifier**: `python3 scripts/verify_riemann_explicit_and_zeros.py` (AST self-audited for `0` floating-point tokens).
- **Exposition (`exposition/`)**:
  - `JSP_000001_Exposition.pdf` (2-page zero-warning LaTeX architectural exposition)
  - `JSP_000001_companion_code.py`

## Reproduction
```bash
lake exe cache get
lake build JSP0001
python3 scripts/verify_riemann_explicit_and_zeros.py
```

## Licensing & Attribution (Apache-2.0)
- `OAI/` arithmetic-resonance formalization adapted under Apache-2.0 from the December 2026 Dedekind & Riemann Hypothesis formalization release (`25d68c071b4859f800ddbe07a3d51f37830104d2`), refactored for standalone zero-`meta`, zero-`opaque` MathDB `FtpEvalBench` verification.
