# Two reductions for the random ternary-error refutation problem

Let \(q>3\) be prime and \(g(U)=U^3-U\). For an \(m\times n\) matrix \(A\) and a right-hand side \(b\in\mathbb F_q^m\), let \(V_D(A,b)\) be the affine degree-capped derivation space for

\[
g(a_i\cdot x-b_i),\qquad x_j^q-x_j .
\]

The cap applies to literal products and allows reuse. The aim is to exclude \(1\) at a larger cap for independently uniform rows and right-hand sides. The results below give new ways to formulate or constrain that proof. The [existing degree bound](ternary-lwe-growing-degree.md) remains the quantitative lower bound in this model.

## Random refutation is marked linear recovery with zero errors

Put \(N=n+1\), \(M=m+1\). Take independent uniform linear forms \(L_0,\dots,L_m\) in \(N\) variables over \(\mathbb F_q\). The symmetric system \(G\) has inputs \(g(L_i)\) and the coordinate field equations. Mark \(L_0\) and condition on \(L_0\ne0\). Choose linear coordinates \((x,w)\) with \(w=L_0\). The change preserves degrees. Its effect on the field equations is an invertible linear change of their span, by Frobenius over \(\mathbb F_q\), so it preserves capped derivations as well.

In these coordinates \(L_i=a_i\cdot x-b_iw\) for \(i>0\). Conditional on \(L_0\), the vectors \((a_i,b_i)\) are independent and uniform. Setting \(w=1\) therefore gives exactly the desired uniform-row, uniform-right-hand-side distribution.

For any cap \(D\ge3\),

\[
w\in V_D(G) \ \Longrightarrow\ 1\in V_D(A,b)
\ \Longrightarrow\ w\in V_{D+2}(G).
\tag{1}
\]

The first implication follows by substitution \(w=1\), which does not raise degree. The equation \(g(w)\) and the field equation for \(w\) become zero. Other field equations remain field equations.

For the second implication set \(p_+(w)=(w^2+w)/2\). For \(F_i(x,w)=g(a_i\cdot x-b_iw)\), the polynomial \(F_i(x,w)-F_i(x,1)\) is divisible by \(w-1\), with quotient of degree at most two. Since \(p_+(w)(w-1)=g(w)/2\), the row \(p_+(w)F_i(x,1)\) is the difference of two direct input multiples of degree at most five. The lift \(p_+(w)(x_j^q-x_j)\) of a branch field input also fits at cap \(D+2\) whenever the branch input fits at cap \(D\). Lift every later branch row \(f(x)\) to \(p_+(w)f(x)\). Linear combinations commute with this lift, and each legal product lifts with degree at most two higher. Thus a branch refutation yields \(p_+(w)\). Global sign change preserves the full input system up to sign, so it also yields \(p_-(w)=(w^2-w)/2\). Subtracting gives \(w\). [Lean check of the guarded derivation and the cubic identity](TernaryLWERHSReductions.lean)

### A probability comparison with full linear recovery

Let \(\mathcal L_D\) be the subspace of homogeneous linear forms in \(V_D(G)\) before marking a row. Write \(p_D\) for the probability of a refutation at cap \(D\) under the original uniform law. Then, for \(D\ge3\), \(m/n\to\infty\), and \(q\to\infty\),

\[
\Pr(\mathcal L_D=(\mathbb F_q^N)^*)-O(q^{-N})
\ \le\ p_D\
\le\Pr(\mathcal L_{D+2}=(\mathbb F_q^N)^*)
+O(n/m+q^{-1/2}+q^{-N}).
\tag{2}
\]

To prove the upper bound, let \(T=\lceil4N+\mathrm eM/\sqrt q\rceil\). For a fixed hyperplane in the coefficient space the probability of containing at least \(T\) sampled forms is at most \(\binom MT q^{-T}\le q^{-T/2}\), using \(T\ge \mathrm eM/\sqrt q\). There are at most \(q^N\) hyperplanes, so except with probability \(q^{-N}\) every proper subspace contains fewer than \(T\) sampled forms. If \(\mathcal L_{D+2}\) is proper, a uniformly marked form belongs to it with conditional probability at most \(T/M\) on this event. Exchangeability allows a uniform mark in place of index zero. Conditioning the marked form to be nonzero costs a factor at most \(1/(1-q^{-N})\). Apply (1). For the lower bound, a full linear space contains the nonzero marked form, so the first implication of (1) applies.

Consequently one can allow many degree falls and even linear consequences. A bound showing only that full linear recovery fails with high probability for the symmetric zero-error law would suffice for the desired random-side lower bound, up to two degrees and the error in (2). The homogeneous-linear part of this system has no even-degree terms in its inputs.

## A restriction on symbolic certificates in the right-hand sides

Represent functions on \(\mathbb F_q^m\) by their unique polynomials with each exponent less than \(q\). Suppose every set of at most \(s\) rows of \(A\) is linearly independent. Then every nonzero reduced polynomial \(P(b)\) vanishing on all planted right-hand sides \(b=Ax+e\), \(e\in\{-1,0,1\}^m\), has a monomial whose exponents are at least two on at least \(s+1\) different coordinates. In particular its total degree is at least \(2(s+1)\).

For the proof, group the monomials of \(P\) by the set of coordinates on which their exponent is at least two. Suppose the largest such sets have size at most \(s\). Pick a maximal set \(J\) with nonzero component \(P_J\). On each \(i\in J\) apply the second difference

\[
\Delta_i f(b)=f(b+\mathbf e_i)-2f(b)+f(b-\mathbf e_i),
\]

where \(\mathbf e_i\) is the coordinate unit vector. This kills components missing a coordinate of \(J\). By maximality it keeps only the component \(P_J\). Its action on a power \(b_i^k\) for \(2\le k<q\) has leading term \(k(k-1)b_i^{k-2}\), with nonzero coefficient. Thus the product of the differences is injective on the span of the monomials in \(P_J\). The resulting polynomial \(Q\) is nonzero and has individual degree at most one off \(J\).

For fixed \(x\), all the noise choices used in the differences belong to the planted set if we center the noise at zero in \(J\). Hence \(Q\) vanishes when \(b_J=A_Jx\) and the other coordinates range over \(A_{\bar J}x+\{-1,0,1\}^{m-|J|}\). Interpolation on the other axes implies \(Q(A_Jx,b_{\bar J})=0\) for all \(b_{\bar J}\). Independence of the rows in \(J\) makes \(A_Jx\) range over all \(\mathbb F_q^J\). Now \(Q\) vanishes on the whole field grid, contradicting nonzero reducedness.

For independent uniform rows the chance of a dependency on at most \(s\) rows is at most \(s(mq)^s q^{-n}\), by the union bound over subsets and nonzero coefficient vectors. Taking \(s=\lfloor n\log q/(2\log(mq))\rfloor\) gives failure at most \(s q^{-n/2}\). For \(q=n^{\kappa+o(1)}\) and \(m\le n^3\), this gives \(s=\Omega_\kappa(n)\).

This applies to a rational-function refutation written over \(\mathbb F_q(b)\). Collect all denominators into a product \(P\). Where \(P\ne0\), substitution of \(b\) specializes the proof and cannot increase its \(x\)-degree. Thus \(P\) vanishes on every planted right-hand side. Either its reduction is zero as a function on the base field, or it has a monomial with at least \(s+1\) coordinates of exponent at least two. It also applies to a polynomial multiple of \(1\) produced by a uniformly sound symbolic derivation. The result gives a linear lower bound on total degree in the right-hand sides for these nonzero certificates. Numerical derivations can use arbitrary scalars depending on the instance, so an upper bound on this parameter dependence is still needed to turn this observation into a lower bound on their degree cap.
