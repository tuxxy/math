# Bounded errors and explicit constraints on the secret

Tux Pacific · Lean companion

[Main theorem](WideIntervals.lean#L65) · [Proof-size corollary](WideBounds.lean#L80) · [System](WideInputs.lean#L15) · [Proof rules](../TernaryLWE.lean)

## Statement

Let $q$ be prime with $q=n^{\kappa+o(1)}$, where $\kappa>0$ is fixed. Let $m/n\to\infty$ and $m=o(n^3)$. Draw $A$ uniformly from $\mathbb F_q^{m\times n}$. Write $T=\{-1,0,1\}$. For each row $i$ choose an error alphabet $T\subseteq E_i\subseteq\mathbb F_q$. For each coordinate $j$ choose a secret alphabet $T\subseteq S_j\subseteq\mathbb F_q$. For $b\in\mathbb F_q^m$ our inputs are
$$
  \prod_{r\in E_i}(A_i X-b_i+r),\qquad
  \prod_{u\in S_j}(X_j-u),\qquad X_j^q-X_j.
$$
We set each polynomial equal to zero. The sign of $r$ gives $b_i-A_iX\in E_i$, even for asymmetric sets. Choosing $S_j=T$ gives the explicit equation $X_j^3-X_j=0$. Choosing $S_j=\mathbb F_q$ repeats the field equation. The only variables are the original secret coordinates.

Use the same cutoff as in [the ternary theorem](../TernaryLWERoots.lean). For some $c_\kappa>0$, let
$$
 D=\left\lfloor c_\kappa\max\left\{
 (n^2/m)^{1/4},\ (n^3/m)^{1/9},\
 (n^3/(m\log^2 n))^{1/7}
 \right\}\right\rfloor,\qquad s=\lfloor(D+1)/2\rfloor .
$$
Then $D\to\infty$. For all sufficiently large $n$, except on a fraction at most $n^{-D}$ of matrices, the following statements hold **simultaneously for all $b,E_i,S_j$**.

1. The capped derivation space at $D$ contains no nonzero polynomial of total degree at most two.
2. Every polynomial-calculus proof of any such polynomial, without a degree cap, contains at least $2^{s-3}$ distinct monomial supports of cardinality at least $s$. Its expanded monomial count is at least as large. Inputs, linear combinations and products by a variable are displayed as polynomials. Any earlier line may be reused.

See [Guarantees](WideMasks.lean#L22) and [wide_asymptotic](WideBounds.lean#L49). In particular, if $m=o(n^3/\log^9 n)$, [wide_no_polynomial_size](WideBounds.lean#L80) excludes any fixed polynomial size bound with failure probability eventually at most $n^{-a}$ for each fixed $a$. At $m=\lceil n\log n\rceil$ the displayed formula gives a size lower bound of
$$
  \exp\bigl(\Omega_\kappa(n^{2/7}/(\log n)^{3/7})\bigr).
$$

[WideExample.lean](WideExample.lean#L119) checks this specialization for the five errors in $I_2$ and an explicitly ternary secret. The theorem quantifies over all planted secrets and errors on the same matrix event. It gives the constant $c_\kappa\log(2)/16$ in the exponent using the cutoff constant in the joint bound. The proof includes the sample law and both rounding estimates.

## When the targets exist

The preceding inequalities say what a derivation costs if one exists. Uniqueness needs an additional hypothesis. If all errors are allowed in every row, for example, the sample equations cannot identify the secret.

For an integer radius $B\ge1$, let $I_B$ be the image of $[-B,B]\cap\mathbb Z$ in the field. Suppose $T\subseteq E_i\subseteq I_B$ for each row. For any fixed positive integer $r$ we allow $B$ to grow subject to
$$
 (4B+1)^r\le q^{r-1}.
$$
This numerical condition suffices for the uniqueness estimate. It is automatic eventually for any fixed $B$ by taking $r=2$. For example $B=2$ allows the five errors $-2,-1,0,1,2$, with explicit ternary secret constraints if desired.

[bounded_errors and fixed_errors](WideIntervals.lean#L65) give the following joint event with failure probability eventually at most $n^{-a}$ for every fixed $a$. The bound is uniform in the admissible radius. For a specified radius the event includes all choices of the alphabets inside it.

* For every planted $b=Ax+e$ with $x_j\in S_j$ and $e_i\in E_i$, the solution is unique. For every coordinate $j$, the polynomial $X_j-x_j$ belongs to the ideal, has an explicit polynomial-calculus derivation, and obeys both lower bounds.
* On every inconsistent instance, the same assertions hold for $1$.

[HardTarget](WideTargets.lean#L75) includes existence of a proof as well as a lower bound on every proof. The probability is over $A$ alone. There is no assumption of uniform errors or an independent uniform right-hand side.

## Proof

**Degree.** The ternary polynomial $g(t)=t^3-t$ divides every allowed error polynomial in its scalar argument. The same divisibility holds for the coordinate inputs. A wider input that fits the cap can be derived directly from a ternary equation at that cap. [simulate](WideInputs.lean) transfers the entire derivation. The parent [basis argument](../TernaryLWEBasis.lean) gives the degree estimate for the augmented system with ternary equations on every secret coordinate. An invertible change sends the added coordinates to a uniform ordered basis. Conditioning the first block of independent uniform rows to be a basis costs a factor of at most two. We use this change only for degree, since it can increase the number of terms.

**Proof size.** Divisibility alone does not control the cost of expanding a proof. We use the parent restriction to a random subset of secret coordinates, setting all other coordinates to zero. On the surviving coordinates normalize polynomials modulo $X_j^3-X_j$. If the original proof had too few large supports, a mask can retain a target monomial while killing every large support and leaving a hard restricted system. Every surviving displayed term now uses fewer than $s$ variables, so each normalized row has degree at most $2(s-1)$. A variable multiplication costs at most one more degree.

The new issue is the initial wide equations. Their degree can exceed $D$. After restriction let a sample take the form $P(L)$, where $L$ is affine and $d=\deg P=|E_i|$. We handle the input as follows.

* At $d\le D$, use divisibility and normalize. At $d=q$, the input vanishes on the whole field and normalizes to zero.
* For $D<d<q$, [affine_support](WideSupport.lean) implies that fewer than $s$ active variables remain in $L$. Indeed, for any set of $s$ active variables, differentiate once in each and use any active variable for the remaining $d-s$ derivatives. The result is a nonzero constant since $d<q$. Some original monomial therefore contains all $s$ variables, contrary to the mask.
* In this last case [replay_factors](WideReplay.lean) starts with the ternary equation and multiplies by the remaining linear factors one at a time. Normalize after each multiplication. Every partial product uses only those same active variables. The maximum literal multiplication degree is $2(s-1)+1\le D$.

The secret equations vanish after projection and ternary normalization, including at a discarded coordinate because zero is allowed. [script_replay](WideScript.lean) handles all displayed lines. [wide_masks and wide_count](WideMasks.lean) apply the mask argument after a purported short proof and its alphabets have been selected. This removes any need to union bound over proofs or alphabets. The finite cost is 32 units of the parent rank failure estimate for the mask argument and 2 for the original augmented degree estimate.

**Uniqueness and existence.** For a fixed difference envelope $W$ containing every $E_i-E_i$, two solutions would give a nonzero $v$ with $Av\in W^m$. [The collision count](WideCollision.lean) bounds this probability by $(q^n-1)(|W|/q)^m$. Take $W=I_{2B}$, of cardinality at most $4B+1$. The bound holds simultaneously for all secrets and all errors within the prescribed sets. [WideLaw](WideLaw.lean) combines the counts. [Grid interpolation](WideTargets.lean) proves membership in a sufficiently large cap for every polynomial vanishing on the solutions. The [parent compression theorem](../TernaryLWEShortScript.lean) then supplies an explicit proof list.

## Scope

The result covers the direct expanded equations above. The size estimate includes displayed inputs. It does not imply the same cost for factored representations, arbitrary auxiliary variables, lattice algorithms, or unrestricted computation. The proof uses independent uniform rows over prime fields. It gives no direct security claim for Ring-LWE, Module-LWE, or power-of-two moduli. A distribution with full support needs a separate truncation argument to justify a bounded-error model. We have no matching upper sample threshold here for wider errors.

## Verification

Run the following from the parent companion with its pinned Lean and Mathlib dependencies built.

~~~sh
lake env python3 -u extension/verify.py --wide
~~~

This rebuilds only the eleven modules comprising the extension above, audits 47 declarations, and exports them for the two Lean kernel replay tools. Running the script without the flag also checks the separate work on the logarithmic sample gap.

## Acknowledgment

ChatGPT assisted extensively with the mathematics, formalization and writing under the author's direction.
