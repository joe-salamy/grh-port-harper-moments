# Harper's sharp moment bound for the Riemann zeta function, unconditionally

This unit ports Theorem 1 of Adam J. Harper, *Sharp conditional bounds for moments of the Riemann
zeta function*, arXiv:1305.4618: assuming RH, for every real `k > 0`,
`∫_0^T |ζ(1/2 + it)|^(2k) dt ≤ C_k T (log T)^(k²)` for all `T ≥ 2` (equivalently on dyadic
intervals `[T, 2T]`). `Claim.lean` states the theorem unconditional of any RH hypothesis;
`ClaimProof.lean` proves it.

## Source

The proof is ported from **ToukoUrsin/zeta-moments** (Apache-2.0), at commit
`99c80b785807fef90d80ebc20e7f540f4fe40504`. Its `ZetaMoments.lean` proves the theorem as
`harper_zeta_moment_bound_of_riemannHypothesis` with an explicit `(hRH : RiemannHypothesis)`
argument, using no non-standard axioms. The import closure of `ZetaMoments/Harper.lean` is
vendored under `ClaimProof/` (130 files: `ClaimProof/ZetaMoments/` and
`ClaimProof/PrimeNumberTheoremAnd/`, the latter from AlexKontorovich/PrimeNumberTheoremAnd).
The repository's licence and notice are preserved in `ClaimProof/LICENSE-zeta-moments`,
`ClaimProof/NOTICE-zeta-moments`, and `ClaimProof/LICENSE-PrimeNumberTheoremAnd`.

## How the hypothesis is discharged

The vendored development is parametric in `RiemannHypothesis` (Mathlib's definition). In
`ClaimProof.lean` the conditional theorems `ZetaMoments.harper_moment_bound_of_RH` and
`ZetaMoments.harperDyadic_of_RH` are applied to
`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis : RiemannHypothesis` from the
proven OAI development, so the resulting theorems have no RH hypothesis and depend only on
Lean's standard axioms `propext`, `Quot.sound`, and `Classical.choice`.

## Declarations

- `harper_zeta_moment_bound`: for every real `k > 0` there is `C` with
  `∫ t in 0..T, ‖riemannZeta (1/2 + I*t)‖^(2k) ≤ C * T * (log T)^(k²)` for all `T ≥ 2`.
- `harper_zeta_moment_bound_dyadic`: the dyadic form on `[T, 2T]` for all `T ≥ T₀`.

## Provenance

The conditional argument is ported from https://github.com/ToukoUrsin/zeta-moments at commit 99c80b785807fef90d80ebc20e7f540f4fe40504. The files under ClaimProof/ (130 Lean files) are taken from this repository (Apache-2.0), whose 62 files in PrimeNumberTheoremAnd/Mathlib/ come, according to its NOTICE, from AlexKontorovich/PrimeNumberTheoremAnd at commit 471f10c8164d59ed782680c5cd5d884e632e43c9. Ignoring module headers, imports and blank lines, 129 files match the commit; the exception is ZetaMoments/Upstream.lean, where the axiom riemannHypothesis is now a theorem obtained from the Lean proof of the Riemann Hypothesis in the dependency. ClaimProof.lean is new and applies the repository's conditional theorems to that proof. Some vendored comments and the copied NOTICE still call the Riemann Hypothesis an axiom; that describes the source repository, not this proof. Its licence and notices are in `ClaimProof/`.
