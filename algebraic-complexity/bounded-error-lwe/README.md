# Degree and proof-size lower bounds for polynomial calculus on bounded-error LWE

Tux Pacific · [Paper (PDF)](paper/bounded-error-lwe.pdf) · [LaTeX source](paper/bounded-error-lwe.tex)

[Statement and proof guide](lean/extension/bounded-errors.md) · [Lean theorem](lean/extension/WideIntervals.lean#L65) · [Superpolynomial size](lean/extension/WideBounds.lean#L80)

With $m=\\lceil n\\log n\\rceil$ random samples and errors in $[-2,2]$, the secret is unique with overwhelming probability in the model below. Even if the proof is given ternary secret constraints, deriving any one secret coordinate requires

$$
\\exp\\!\\left(\\Omega_\\kappa\\!\\left(\\frac{n^{2/7}}{(\\log n)^{3/7}}\\right)\\right)
$$

monomial occurrences in expanded polynomial calculus. The [five-error theorem](lean/extension/WideExample.lean#L119) proves this specialization, including the exact sample count and the real exponential bound. The proof allows unlimited degree and reuse of earlier equations.

## Model

The matrix $A$ has independent uniform entries over a prime field with $q=n^{\\kappa+o(1)}$ for fixed $\\kappa>0$. Use the original secret coordinates. Each row has an allowed error set $E_i$ and each coordinate has an allowed secret set $S_j$. All these sets contain $-1,0,1$. Setting $S_j=\\mathbb F_q$ leaves the coordinate unrestricted.

The [inputs](lean/extension/WideInputs.lean) encode membership of $b_i-A_iX$ in $E_i$ and of $X_j$ in $S_j$ by products of linear factors, and include the field equations. A [proof](lean/TernaryLWE.lean#L16) consists of input lines, linear combinations and multiplications by one variable. Its size counts the nonzero monomials in every displayed line, including inputs and repetitions.

## Results

Assume $m/n\\to\\infty$ and $m=o(n^3)$. With overwhelming probability over $A$, the following bounds hold simultaneously for every right-hand side and every permitted choice of alphabets.

- **Degree.** No proof of a nonzero polynomial of degree at most two fits within the [growing cutoff](lean/extension/bounded-errors.md#statement).
- **Size.** When $m=o(n^3/(\\log n)^9)$, every such proof has superpolynomial size, even with no degree cap.
- **Targets.** Under the [additional radius condition](lean/extension/bounded-errors.md#when-the-targets-exist), every planted solution is unique. The coordinate equations have proofs, and every proof pays the lower bounds. For inconsistent instances the same holds for a proof of $1$. Every fixed integer radius at least one meets this condition eventually.

For [ternary errors](lean/README.md), the accompanying upper bound gives polynomial-size degree-four proofs with sufficiently many samples of order $n^3$. The [logarithmic gap](lean/extension/README.md#polynomial-size-in-the-logarithmic-gap) for polynomial size remains open. We do not claim a matching upper bound for wider error alphabets.

The argument uses lifted relations and restrictions to subsets of variables. [This note](lean/lwe-coefficient-test.md) discusses why the Semaev geometry does not transfer directly. The lower bounds concern this proof system. They do not establish hardness against arbitrary algorithms, factored circuits or arbitrary auxiliary variables.

## Manuscript

The [standalone paper](paper/bounded-error-lwe.pdf) states the model and results in Section 2, proves the lower bounds in Sections 3–6 and gives the ternary upper bound in Section 7. Section 6 also proves the five-error example. Section 8 maps the steps of the proof to Lean. The final section explains the open sample range for polynomial-size proofs.

To rebuild the PDF with Tectonic, run `cd paper && tectonic bounded-error-lwe.tex` from this directory.

## Verification

With Elan and Python 3.9 or later installed, run from this directory.

```sh
cd lean
lake exe cache get
lake build
lake env python3 -u extension/verify.py --wide
```

The default build includes the ternary companion and the eleven bounded-error modules. The last command rebuilds those eleven modules in a temporary directory, audits 47 declarations and replays their export with the pinned Lean kernel tools. Omit `--wide` to include the separate work on the logarithmic gap. The open estimates there are explicitly conditional.

| What to inspect | Lean source |
| --- | --- |
| Degree and expanded proof-size conditions | [Guarantees](lean/extension/WideMasks.lean#L22) |
| Sample law and modulus growth | [SampleLaw and ModulusLaw](lean/TernaryLWEAsymptotic.lean#L12) |
| Probability and quantitative bounds | [wide_asymptotic](lean/extension/WideBounds.lean#L49) |
| Existence of a proof and cost of every proof | [HardTarget](lean/extension/WideTargets.lean#L75) |
| Uniqueness and the joint guarantee | [bounded_errors](lean/extension/WideIntervals.lean#L65) |
| Five errors at $m=\\lceil n\\log n\\rceil$ | [five_error_example](lean/extension/WideExample.lean#L119) |
