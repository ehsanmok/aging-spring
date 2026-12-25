# The aging spring, renormalized

Work on Steven Strogatz's [open challenge](https://x.com/stevenstrogatz/status/2136292605516513556): renormalize the generalized aging spring studied by [Krisner and Troy](https://doi.org/10.3934/dcds.2025102), find all its time scales, and explore the transitions analytically.

```math
x'' + e^{-\varepsilon t^{p}}\,x = 0,\qquad 0<\varepsilon\ll 1,\; p>0
```

![Exact motion against the renormalized Bessel law, and the index flow](results/renormalised_spring.png)

## Status

| Part | Status |
|---|---|
| Proofs in [docs/PROOF.md](docs/PROOF.md) | Written out in full; **not independently reviewed** |
| Lean 4 proof in [lean/AgingSpring.lean](lean/AgingSpring.lean) | **Never compiled.** No `sorry`, but expect errors |
| Algebraic identities | Checked exactly with SymPy, for the cases listed in the script |
| Predictions | Checked numerically for 11 pairs (p, ε) |

Until the "Lean proof" workflow passes, nothing here is formally verified.

## Results

1. **Renormalized equation.** Let z be the phase still to come and s = ln z. Exactly, x_ss + 2ν(s) x_s + e^(2s) x = 0. This is Bessel's equation with a running index ν. Every p flows logarithmically slowly to ν = 0, the exponential spring p = 1.
2. **Time scales.** Period 1; phase slip ε^(−1/(p+1)); aging ε^(−1/p); freeze-out T ≈ (2 ln(1/ε)/(pε))^(1/p); crossover width 2/(pεT^(p−1)); then free flight.
3. **Freeze-out law.** The index at z = 1 gives the last crossing, terminal velocity and resonances, with errors of order 1/ln²(1/ε).
4. **No closed form.** For every p > 0 there is no nonzero Liouvillian solution, and the differential Galois group is SL₂.

## Reproduce it

**Python** (about 1–2 minutes; run with Python 3.13):

```sh
python3 -m venv .venv && . .venv/bin/activate
pip install -r requirements.txt
make python
```

| Script | What it does | Output |
|---|---|---|
| `scripts/verify_algebra.py` | Exact checks of the identities in the proofs | `ALL PASS` |
| `scripts/crossover_table.py` | Integrates the equation and compares the last crossing, amplitude and phase with the law | `results/crossover_table.csv` |
| `scripts/make_figure.py` | Draws the figure above | `results/renormalised_spring.png` |

The first two exit with an error if a check fails. Last digits can vary slightly between machines.

**Lean** (install [elan](https://github.com/leanprover/elan) first; downloads several GB of prebuilt Mathlib):

```sh
make lean
```

Lean and Mathlib are pinned to v4.37.1. The proof counts as verified only if the build succeeds **and** each `#print axioms` line lists nothing beyond `propext`, `Classical.choice` and `Quot.sound`. The file was written with newer Mathlib in mind, so some names may differ.

Both sets of checks also run on GitHub Actions at every push. **Expect the Lean workflow to fail at first.**

## Caveats

- **Novelty is unconfirmed.** Only a short literature search was done. The p = 1 case is classical. Freeze-out, the leading Bessel crossover and last-crossing thresholds were found by others. See section 6 of the proof document.
- **The Lean file covers part of the results:** the no-closed-form theorem in abstract form, the renormalized equation, the exact terminal-velocity formula and one solvable damped spring. It does not cover the index flow, the freeze-out law, the asymptotic errors, or the step applying the abstract theorem to e^(−εtᵖ/2).
- **The symbolic checks are finite.** Recursion and discriminant identities are checked up to degree 5 and the positivity argument up to degree 59. The general cases rest on the written proofs.
- **The numerics support the asymptotic laws but do not prove them.** The tolerance in `crossover_table.py` uses an empirical constant.
- **Convergence is slow.** Errors shrink like 1/ln²(1/ε), so small-ε formulas are only rough at moderate ε.
- **AI-assisted.** The mathematics, code and text were produced with Claude (Anthropic). Have a specialist check the proofs before citing them.
- **No licence has been chosen yet.**
