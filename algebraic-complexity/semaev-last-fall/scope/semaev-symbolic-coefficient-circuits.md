# Symbolic coefficient extraction and the radix scalar

The [radix instance](semaev-top-coefficient-ecdlp.md) reduces discrete logarithm to evaluating one top grid coefficient of a small quotient circuit. A recent arithmetic-circuit lower bound applies to the corresponding symbolic extraction problem with independently variable input coefficients. This gives a lower bound that survives arbitrary sharing in that symbolic model. The same reduction does not place the fixed elliptic radix instance in that model.

## What the permanent theorem gives

Theorem 1.1 of the November 24, 2026 manuscript *Circuit lower bounds for Hamiltonian cycle and the permanent* gives an absolute \(c>0\). For each characteristic \(\chi\), including zero, there is a threshold \(m_0(\chi)\) such that, over every field \(F\) of characteristic \(\chi\) and for \(m\ge m_0(\chi)\), the directed Hamiltonian cycle polynomial of order \(m\) has degree-\(m\) component border circuit size at least

\[
\exp\!\left(c\,\frac{(\log m)^2}{(\log\log m)^2}\right).
\]

The same holds for the permanent when \(\chi\ne2\). The manuscript defines the degree-\(m\) component border size using the Zariski closure over \(\overline F\) of the degree-\(m\) components of outputs of circuits of the given size. The gates are binary addition, subtraction and multiplication. Input variables and scalars are free, intermediate degrees are unrestricted, and exact formal computation is a special case. The separate Lean scope statement records eventual superpolynomial exact lower bounds and does not claim that Lean checks this quantitative degree-component border bound. The threshold may depend on the characteristic. [Theorem 1.1 and definitions](https://raw.githubusercontent.com/openai/math/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex). [Lean scope](https://github.com/openai/math/blob/main/lean/docs/379.md).

Use the fixed two-point grid \(\{0,1\}\) on each of \(m\) axes \(X_j\), and take independent formal scalars \(a_{ij}\). Define the quotient-circuit input

\[
C(X)=\prod_{i=1}^{m}\left(\sum_{j=1}^{m}a_{ij}X_j\right)
\quad\bmod (X_j^2-X_j)_j .
\]

Its description uses \(O(m^2)\) arithmetic gates. The coefficient of \(X_1\cdots X_m\) in the normal form is the permanent of \(a\). Each term chooses one column for each row. Normalization sends every positive power of \(X_j\) to \(X_j\). With \(m\) choices, the resulting support includes all \(m\) columns exactly when the choices form a permutation. If the extraction interface has an extra multiplier \(\prod_j g_j'(X_j)\), where \(g_j=X_j(X_j-1)\), supply \(C\prod_j g_j'(X_j)\) as the underlying input. The squares of these derivatives are one in the grid quotient.

Consequently any division-free symbolic arithmetic circuit returning that coefficient as a formal polynomial in the \(a_{ij}\) obeys the permanent lower bound, even if it shares arbitrary intermediate results. The same implication holds if only the degree-\(m\) component is required in the stated border sense. A procedure that returns correct numerical answers on matrices over \(\mathbb F_p\) can instead compute a different polynomial agreeing on those inputs. The permanent theorem does not automatically apply to that procedure. Replacing a finite-field function by its formal canonical polynomial is a separate operation. For the growing prime characteristics of the elliptic radix family the stated characteristic-specific threshold also gives no uniform rate without a further estimate.

## Testing the tensor method on the radix instance

The proof of Theorem 1.1 has two characteristic-dependent routes. In the case where the required port expansion fails, the proof compares geometric tensor prices for one placement of many coefficient slots. It shows that the price of an explicit tensor built from minors is too high for the balanced-cut decomposition supplied by a small circuit. When expansion holds, it uses port compression and a clocked universal signed computation count. The contradiction comes from simulating that count and adding one. Neither argument asserts that a large rank across one chosen cut gives a circuit lower bound. [Overview of the two arguments](https://raw.githubusercontent.com/openai/math/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex). [Definition of the universal counting tensor](https://raw.githubusercontent.com/openai/math/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/model.tex).

The most direct attempts to build such a formal witness from the radix instance can be evaluated exactly.

- Fix a target \(Q\), with unique successful digits \(u_i\). Weight a digit choice \(a\) at slot \(i\) by an independent variable \(Z_{i,a}\). The formal weighted selector then gives \(\prod_i Z_{i,u_i}\), optionally multiplied by the scalar \(u\bmod p\). This is one monomial. It has a small circuit once its indices are given.
- Give each group point \(Q\) an independent formal variable \(V_Q\). The diagonal sum over targets and their digit strings can then require \(\Omega(q)\) gates, already because it uses \(\Omega(q)\) distinct input variables. A binary circuit with one output needs at least \(s-1\) gates to link \(s\) distinct inputs to that output. Those formal inputs do not correspond to the two scalar coordinates of the query point.
- Factor the target weights using independent variables \(W_{i,a}\) for its latent digits. The joint formal polynomial in the two sets of digit weights becomes

\[
\sum_{0\le u<q} (u\bmod p)\prod_i Z_{i,u_i}W_{i,u_i}.
\]

This last polynomial has an \(O(rd)\)-gate circuit. Scan the digits from highest to lowest, using the two states in which the current prefix equals or is less than the corresponding prefix of \(q\). In each state store the sum \(A\) of its weights and the sum \(B\) of those weights times the digit values accumulated so far. On appending a digit \(a\) in position \(i\), with \(V=Z_{i,a}W_{i,a}\), add \(AV\) and \((B+ad^i A)V\) to the aggregates in the destination state. There are \(O(d)\) transitions per position. Keep the final less state, or all digit strings in the case \(q=d^r\). All steps are polynomial and work in the given characteristic.

Thus the latent-digit tensor is itself formally easy, while the independent one-hot target version increases the input count. The missing map is the passage from the actual elliptic coordinates to the latent digits or a small formal replacement for the one-hot selector. An arbitrary circuit evaluating the radix scalar at concrete target points supplies neither the balanced-cut tensor required by the price comparison nor the independent program inputs for the counting contradiction.

## Why charging a shifted function once also fails

Let \(G\) have order \(q\) and let \(\delta(Q)\) be the indicator of \(O\). In a model with registers that are functions on \(G\), write \(T_m f(Q)=f(Q-[m]G)\). Suppose applying \(T_m\) to an earlier function register costs one gate, independent of how that function will be evaluated. For \(m\ge1\) put

\[
A_m(Q)=\sum_{0\le k<m}\delta(Q-[k]G),\qquad
B_m(Q)=\sum_{0\le k<m}k\,\delta(Q-[k]G),
\]

with integer coefficients read in \(\mathbb F_p\). Start from \(A_1=\delta\) and \(B_1=0\). Concatenating intervals of lengths \(m,n\) gives

\[
A_{m+n}=A_m+T_mA_n,\qquad
B_{m+n}=B_m+T_mB_n+mT_mA_n.
\]

Binary doubling and concatenation with the one-element interval construct \(B_q\) using \(O(\log q)\) such function gates. Each group point matches exactly one index \(0\le k<q\), so \(B_q(Q)=\log_G(Q)\bmod p\). This shows that a work measure charging each translated-function instruction once cannot give a square-root lower bound for this problem. An ordinary scalar circuit at a single input can reuse an already evaluated value. The translated register generally requires evaluating its former expression at a different input, so it need not have that scalar cost.

The degree-based obstruction has a different scope. The [radix scalar pole bound](semaev-top-coefficient-ecdlp.md#the-output-cannot-be-a-low-degree-rational-function) counts agreement on an actual cyclic elliptic subgroup. Earlier shift-based approximation bounds apply in the multiplicative group, and there are also interpolation results using elliptic endomorphisms. None of these degree bounds converts high output degree to a polynomial lower bound on the number of gates when arbitrary scalar reuse is allowed. Repeated squaring alone can raise degree exponentially. The symbolic permanent reduction avoids that conversion for its own formal inputs. A transfer for the fixed radix readout would require a new argument about the scalar function on the finite elliptic input set. [Coppersmith and Shparlinski, Theorems 1 and 3](https://link.springer.com/content/pdf/10.1007/s001450010002.pdf). [Lange and Winterhof](https://research.tue.nl/en/publications/polynomial-interpolation-of-the-elliptic-curve-and-xtr-discrete-l/). [Kopparty, Kothary and Shankar](https://arxiv.org/abs/2610.33452).
