# Where the Semaev bound stops applying

The [paper](../paper/semaev-last-fall-eprint.pdf) charges the total degree of each literal product, even when the derivation reuses an intermediate equation. No note here gives a lower-cap derivation that violates Theorem 1 under its hypotheses.

| Change | What to read | Why it matters |
| --- | --- | --- |
| Represent a polynomial by a circuit | [Quotient circuits](semaev-quotient-circuits.md) · [Extracting witnesses](semaev-compact-indicator-extraction.md) | On a finite grid, \(1-S^{p-1}\) indicates the zeros of \(S\). A small circuit can represent the indicator without expanding it. Locating a zero is a separate task. |
| Introduce auxiliary variables | [Chain coefficient test](semaev-chain-coefficient-test.md) · [Bounded auxiliary multiplication](semaev-chain-bounded-auxiliary-replay.md) · [Localized replay](semaev-chain-localized-replay.md) | A new encoding changes the multipliers that must be controlled. These notes examine which restrictions restore the argument. |
| Change the factor base or search procedure | [Structured grids](semaev-structured-factor-bases.md) · [Fixed-arity decomposition](semaev-kaarelson-decomposition-audit.md) · [Counterexample and scope](semaev-prime-order-counterexample-audit.md#scope-of-the-contradiction) | The square-root counterexample concerns broader coordinate-access index calculus with a structured base. It changes both the task and the model. |
| Use terminal-preserving contraction | [Contraction audit](semaev-terminal-contraction-audit.md#comparison-with-the-original-sampling-law) · [Conditional comparison](semaev-conditional-square-root-counterexample.md) | The notes track the extra premise and why the quoted size estimates do not settle the original random-grid case. |

The remaining files support the linked arguments, including [a coefficient readout reduction](semaev-top-coefficient-ecdlp.md). These are research notes and individual Lean checks. They are outside the paper's formal theorem.

The sources came from `semaev-last-fall-lean/research/`. Two long notes are marked as excerpts. Local links were adjusted for this layout. A comparison in the chain note points to the companion LWE directory. To check a Lean file after building the base library, run `lake env lean ../scope/SemaevChainDimension.lean` from `../lean/`, substituting the desired filename.
