# Algebraic proof complexity

Tux Pacific · [tux@entropy.xyz](mailto:tux@entropy.xyz)

How much can we save by reusing equations we have already derived? We study two costs of algebraic proofs. Degree measures the largest polynomial degree needed along the way. Proof size counts monomial occurrences across the expanded lines.

| Project | Result | Start here |
| --- | --- | --- |
| [Coefficient injectivity for Semaev systems via cohomology](cohomological-coefficient-test/) | For a leading face of a Semaev polynomial, selected coefficients of the grid-reduced product determine the multiplier under a degree inequality. The proof reduces injectivity to positivity on abelian fibres. | [Proof note](cohomological-coefficient-test/paper/coefficient-test.pdf) · [Lean geometry](cohomological-coefficient-test/lean/) |
| [Semaev last-fall degree](semaev-last-fall/) | On the stated random shared grids, the direct encoding has last-fall degree $\\Theta(rN)$ with probability $1-O(r^{-3})$. The proof allows reuse after degree falls. | [Paper](semaev-last-fall/paper/semaev-last-fall-eprint.pdf) · [Lean theorem](semaev-last-fall/lean/external/SemaevStacksFullLowerBound.lean#L18) |
| [Bounded-error LWE](bounded-error-lwe/) | For the direct encoding over growing prime fields, we prove degree and proof-size lower bounds with high probability. At $m=\\lceil n\\log n\\rceil$ samples, deriving one secret coordinate takes stretched-exponential size under the stated sampling and error conditions. | [Preprint](bounded-error-lwe/paper/bounded-error-lwe.pdf) · [Lean theorem](bounded-error-lwe/lean/extension/WideIntervals.lean#L65) |

## How the proofs fit together

The Semaev proof uses the coefficient test to control which monomials can occur in a multiplier throughout a capped derivation. The grid has size $N=r2^{r-1}$, the target is independent and uniform, and $N^r/(r!p)$ stays bounded. The [paper](semaev-last-fall/paper/semaev-last-fall-eprint.pdf) gives the curve hypotheses and a worked example with direct certificate degree 12 and last-fall degree 7.

The LWE proof uses a separate argument about cancellations and restrictions to subsets of variables. The sample matrix has independent uniform entries. The permitted error and secret sets contain $-1,0,1$. The [LWE overview](bounded-error-lwe/) specifies the modulus, sample and uniqueness conditions. Both projects concern particular proof systems and encodings. They give no running-time lower bound for unrestricted algorithms.

## Verification

Each directory has its own instructions. Keep the two geometry and Semaev directories together when checking the Semaev theorem. The LWE project is self-contained apart from pinned dependencies.

- [Coefficient test and geometry](cohomological-coefficient-test/#verification)
- [Semaev base build and full lower-bound check](semaev-last-fall/#verification)
- [Bounded-error LWE build and axiom audit](bounded-error-lwe/#verification)
