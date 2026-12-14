# The last-fall degree of Semaev systems on random shared grids

Tux Pacific · [Paper](paper/semaev-last-fall-eprint.pdf) · [LaTeX](paper/semaev-last-fall-eprint.tex) · [Lean proof map](lean/README.md) · [Full theorem](lean/external/SemaevStacksFullLowerBound.lean#L18)

For $r$ summands on a smooth short Weierstrass curve of odd prime order over $\\mathbb F_p$ with $p>3$ prime, put $N=r2^{r-1}$. Choose a uniform shared grid of $N$ field elements and an independent uniform field target. If $N^r/(r!p)$ stays bounded, the direct encoding has last-fall degree $\\Theta(rN)$ with probability $1-O(r^{-3})$. This is a joint statement over satisfiable and unsatisfiable draws.

Section 3 distinguishes direct certificates from derivations that reuse intermediate equations. Over $\\mathbb F_{17}$ the example has respective degrees 12 and 7. Sections 4–6 combine the [cohomological coefficient test](../cohomological-coefficient-test/), a support invariant and a low-degree ideal consequence that violates it.

## The same grid with one extra variable per summand

For $r\\ge 6$, keep every equation of the direct system $H$ and add one definition per summand,

$$
H^+ = H \cup \{Y_i-X_i^{2r} : 1\le i\le r\}.
$$

Every solution lifts uniquely, and eliminating the new variables recovers the original ideal. Yet **the last-fall degree of $H^+$ is exactly $N$** for every grid of size $N=r2^{r-1}$ and every finite target. Under the sampling law above, this gives a factor of $\\Theta(r)$ improvement in degree on the same instance with probability $1-O(r^{-3})$.

The new variables let us write high powers at low degree. This makes the interpolation polynomials for individual grid points short enough to multiply by another variable and reduce again at cap $N$. The argument still ranges over $N^r$ grid points, so the degree drop alone gives no running-time improvement.

<details>
<summary>Why the degree is exactly N</summary>

Set $k=2r$ and $M=\\lfloor N/k\\rfloor+k$. At cap $N$ we can replace each power $X_i^e$ with $e\\le N$ by $Y_i^{\\lfloor e/k\\rfloor}X_i^{e\\bmod k}$. This compresses each univariate Lagrange polynomial for a grid label $b$ to a polynomial $T_{i,b}$ of degree at most $M$. The grid equation gives $(X_i-b)T_{i,b}$, and iteration with the new definition gives $(Y_i-b^k)T_{i,b}$, since $M+k\\le N$.

The products $E_a=\\prod_i T_{i,a_i}$ sum to one modulo the capped space. Since $rM+1\\le N$, multiplying $E_a$ by either coordinate variable reduces to multiplying it by the corresponding scalar at $(a,a^k)$. Thus we can reduce each input to its interpolation formula at cap $N$ and keep multiplying the reduced forms one variable at a time. This derives the interpolation formula for every ideal member $f$ at cap $N$. Recovering $f$ itself costs at most $\\max(N,\\deg f)$.

Conversely, compress one grid equation. Its degree drops below $N$, but substituting $Y_i=X_i^k$ recovers a nonzero polynomial. Below cap $N$ only the new definitions are available, and every row they generate vanishes identically under that substitution. The compressed equation therefore requires cap $N$.

</details>

The verification steps below cover the direct system. The power extension is a separate comparison. See the [scope notes](scope/) for other encodings and search models.

## Verification

Keep this directory next to `cohomological-coefficient-test/`. The base build reads its geometry sources directly from that directory. Run from here with Elan installed.

```sh
cd lean
lake exe cache get
lake build
```

The **full lower bound** also uses Lean 4.35.0, [Stacks](https://github.com/AxiomMath/Stacks/tree/c496df0d9beea9deaeabcea8492605f9a0a2313b) and the AINTLIB bridge. From the same `lean/` directory, use a fresh Stacks checkout outside this repository.

```sh
work=$(mktemp -d)
git clone https://github.com/AxiomMath/Stacks.git "$work/stacks"
git -C "$work/stacks" checkout --detach c496df0d9beea9deaeabcea8492605f9a0a2313b
(cd "$work/stacks" && lake exe cache get)
scripts/check-full-lower-bound.sh "$work/stacks"
```

The checker verifies dependency pins, compiles the necessary modules across both directories and audits the axioms of `paperSemaevLowerBound_failure_le_prime`. See [the proof map](lean/README.md) for the scope of each check. The cap-six exclusion in the finite example is a written argument in Section 3.
