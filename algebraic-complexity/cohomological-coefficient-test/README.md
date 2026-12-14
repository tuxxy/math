# Coefficient injectivity for Semaev systems via cohomology

Tux Pacific · [Read the note](paper/coefficient-test.pdf) · [LaTeX](paper/coefficient-test.tex) · [Semaev application](../semaev-last-fall/)

The note collects the notation and proof of Section 4 of the [Semaev paper](../semaev-last-fall/paper/semaev-last-fall-eprint.pdf). The grid and target are fixed throughout.

## What the test recovers

Let $F$ be a leading face of the summation polynomial of individual degree $d$. Test $k$ axes and leave $m$ variables as polynomial parameters. On each tested axis the multiplier has exponents in $[H,N-1]$. Its degree in each remaining variable is at most $b$.

Multiply by $F$ and reduce on the tested axes only. Keep the coefficients with exponents in $[H+d,N-1]$ **jointly** on those axes. Writing $w=N-H-d>0$, these coefficients determine the multiplier whenever

$$
k(b+d)<m(w+1).
$$

The grid pairing transfers multiplication to a map on cohomology. On the signed-sum divisors the difference $m(w+1)-k(b+d)$ controls the sign of the leading polarization coefficient. The resulting vanishing gives injectivity. The [support invariant](../semaev-last-fall/lean/SemaevMaskSlice.lean) uses this injectivity to control reuse.

## Proof map

| Step | Files |
| --- | --- |
| Grid pairing and tensor products | [Pairings](lean/SemaevGeometry.lean) · [Tensor duals](lean/SemaevTensorDual.lean) · [Projective line](lean/external/SemaevStacksP1.lean) |
| Pullback and filtration | [Abscissa](lean/SemaevAbscissa.lean) · [Trace](lean/SemaevGlobalTrace.lean) · [Cartier layers](lean/external/SemaevStacksCartierFiltration.lean) |
| Positivity and vanishing | [Polarization](lean/SemaevPolarization.lean) · [Diagonalization](lean/SemaevIntegralDiagonal.lean) · [Signed components](lean/external/SemaevStacksSignedComponentVanishing.lean) |
| Return to the coefficient map | [Tensor comparison](lean/external/SemaevStacksRectangularBridge.lean) · [Cohomology criterion](lean/external/SemaevStacksPaperCoefficient.lean) · [Geometry](lean/external/SemaevStacksPaperGeometry.lean) |

## Verification

From this directory, with Elan installed, run

```sh
cd lean
lake exe cache get
lake build
```

This checks the 22 geometry modules that depend only on Mathlib and one another. The files in [lean/external](lean/external/) use the Stacks toolchain. The [full checker](../semaev-last-fall/#verification) builds them together with the Semaev sources they reference and checks the coefficient test at the parameters used for the lower bound. The general inequality is stated and proved in the note. The Lean entry point specializes it to the [rectangular slices](../semaev-last-fall/lean/SemaevRectangularSlice.lean#L660) used by the paper.

The Lean module names retain the original Semaev prefix for compatibility with the cited proof.
