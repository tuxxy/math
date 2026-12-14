# A possible coefficient test for bounded-error LWE

Over \(\mathbb F_q\) for prime \(q\), write \(b=As+e\) with \(A\) an \(m\times n\) matrix of rank \(n\) and each \(e_i\) in a prescribed set \(S\). Set \(g(U)=\prod_{a\in S}(U-a)\). The Arora–Ge representation uses \(g(b_i-(As)_i)=0\) for each sample. Existing work on the solving degree studies this polynomial system. [Arora and Ge](https://users.cs.duke.edu/~rongge/LPSN.pdf), [Steiner, Section 4](https://arxiv.org/abs/2402.07852)

## The error-grid representation preserves capped derivations

Choose a full-row-rank matrix \(H\) whose rows form a basis of the left kernel of \(A\). The equivalent system on the error vector consists of

\[
g(e_i)=0\quad(1\le i\le m),\qquad He=Hb.
\]

In fact, \(\ker H=\operatorname{im}A\), so any vector in the affine linear space \(He=Hb\) has a unique expression \(e=b-As\). This conversion preserves the polynomial degree cap once \(D\ge \max(1,\deg g)\).

To see this, make an invertible affine coordinate change on the error variables that writes the linear checks as \(y_1,\ldots,y_{m-n}\) and the remaining coordinates as \(s_1,\ldots,s_n\). Let \(\pi\) set \(y=0\). A capped derivation in the error system projects to a capped derivation in the Arora–Ge system because projection is multiplicative and does not increase degree. Conversely, each error-grid polynomial \(Q=g(e_i)\) satisfies

\[
Q(s,y)-Q(s,0)=\sum_j y_j h_j(s,y),
\qquad \deg(y_j h_j)\le\deg Q.
\]

This follows by assigning each monomial containing a \(y_j\) to one such factor. Hence \(Q(s,0)\) is derivable within \(D\) in the error system, and any capped derivation in the \(s\) variables lifts unchanged. Every polynomial of degree at most \(D\) in \(\ker\pi\) has the same monomial decomposition by the \(y_j\). Therefore the capped space of the error system is exactly the inverse image of the Arora–Ge capped space inside the polynomials of degree at most \(D\). A degree obstruction above this threshold transfers in either direction.

## What goes wrong with the direct cohomological argument

The error variables give the product grid \(S^m\) on which the grid pairing is available. The remaining relations are linear checks. Homogenizing every check to degree one on every axis of \((\mathbb P^1)^m\) gives

\[
\sum_i h_i X_i\prod_{j\ne i}Z_j - c\prod_j Z_j .
\]

Every such equation vanishes whenever two different \(Z_j\) vanish. Thus with at least three independent checks, their common zero scheme has a codimension-two locus at infinity and cannot have the codimension expected of a complete intersection. The twisted Koszul complex used in the Semaev chain does not resolve this zero scheme. [Lean check of the boundary identity](LinearCheckAtInfinity.lean)

## The coefficient map for the saturated closure

Let \(Y\) be the closure of the affine check space in \((\mathbb P^1)^m\). Its ideal is obtained by saturating the homogenized checks with respect to the product of the boundary coordinates. Ardila and Boocher identify generators given by the homogenized linear dependencies of minimal support, and show that the multigraded shifts of the free resolution are squarefree. [Ardila and Boocher, Theorems 7.3 and 7.5](https://arxiv.org/html/1312.6874)

Twist this resolution by \(L=\mathcal O(a_1,\ldots,a_m)\) with \(a_i\le-2\) on \(k\) tested axes and \(a_i\ge0\) on all others. Every shifted summand has cohomology concentrated in degree \(k\), or is acyclic if some exterior twist becomes \(-1\). When the coefficient windows fit in the tested grids, Serre duality and the grid pairing identify the resolution maps on \(H^k\) with multiplication, grid reduction, and projection to those windows. On a ternary grid, both twists \(a_i=-2\) and \(a_i=-3\) fit even after a shift of one. On exterior axes the maps are ordinary polynomial multiplication within the shifted degree ranges. The homology in degree \(p\) of this projected complex is therefore \(H^{k-p}(Y,L|_Y)\).

This identifies the right cohomology groups for a rectangular test on the saturated check space. A lower bound based on this route would still require an appropriate vanishing theorem and a proof that the rectangular degree restrictions allow control of every legal reuse step under a total-degree cap. The separate [growing-degree proof](ternary-lwe-growing-degree.md) uses specialization and syzygy lifting to give a bound for the stated solver without these vanishing results.
