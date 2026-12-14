# Decision feasibility for the Boolean relation-search interface

Liu, Zhang, and Ren use exact weighted tensor contraction to find fixed-shift relations after constructing a covering factor base. Here we identify a decision-only premise that suffices for the verified relation interface. The premise concerns a SAT algorithm whose width is allowed to grow with its input. The verified relation argument is separate from the truth of that premise. [Liu–Zhang–Ren, §§2–5](https://opencryptology.org/2026/3020.pdf).

## The decision premise and its use

Suppose there is one uniform deterministic algorithm for explicit CNF of arbitrary width, with \(v\) variables and bit length \(L\), running in \(2^{o(v)}\operatorname{poly}(L)\) time. The polynomial exponent is uniform in the width. It is enough to assume this bound for the formulas constructed below. The oracle returns only whether the formula is satisfiable.

Let \(G=\langle P\rangle=E(\mathbb F_p)\) have prime order \(q\), and let \(b=\lceil\log_2p\rceil\). Suppose a block-respecting tuple takes one atom from each of \(m\) tables with \(D=2^{O(b/m)}\) entries. A proposed relation query asks whether a tuple sums to a specified point, or whether two tuples have group sums differing by \(P\) while their proposed scalar label sums do not differ by one modulo \(q\).

Encode each table access by an address and canonical output bits. The output includes the point and, when needed, the scalar supplied by the current candidate log vector. For each address and output bit, one clause says that the bit must have the stored value whenever the address equals that address word. This introduces no extra variables and uses \(O(bD)\) clauses per table. Invalid addresses, if any, are excluded by clauses of the same type. The width is \(O(b/m)\) for these clauses.

The point additions use the Boolean arithmetic relations in Liu–Zhang–Ren's Lemmas 2.3–2.5. A constant number of \(b\)-bit point additions uses \(O(b)\) Boolean edge variables, with maximum local arity \(O(b^{3/4})\) and polynomial-time local evaluation. The full sum chain uses \(O(mb)\) variables. The initial operands are valid points from the tables, and each subsequent operand is the output of a group addition. For the proposed scalar sums, binary modular additions and comparisons also cost \(O(mb)\) variables. Compile a local Boolean relation by adding the clause excluding each forbidden local assignment. This does not add variables and costs at most \(2^{O(b^{3/4})}\operatorname{poly}(b)\) per core relation. The resulting formula parameters are

\[
 v=O(mb),\qquad
 L=\operatorname{poly}(mb)\,2^{O(b/m+b^{3/4})}.
\]

The formula is satisfiable precisely when the requested relation exists. Prefix pinning via decision queries finds a satisfying tuple or pair with at most \(O(mb)\) queries, preserving these bounds. This replaces the nonnegative weighting and exact contraction used to decide separation in the preprint. The added scalar lookup output bits are paid explicitly in the variable count. [Liu–Zhang–Ren, Lemmas 2.3–2.5 and Lemma 4.2](https://opencryptology.org/2026/3020.pdf#page=8).

## A covering base for which no factor log is needed

Choose \(D=2^{\lceil(\log_2q)/m\rceil}\) and points \(S_0,\ldots,S_{m-1}\in G\) using public data before the challenge. Store the blocks

\[
 A_{j,a}=S_j+[aD^j]P,\qquad 0\le a<D.
\]

The shift points can be supplied as public curve points without their logarithms. A deterministic construction can also select a shift by prefix decision on the curve-membership relation, using the same feasibility premise. For instance exclude the identity and the points that would make some atom in the blocks equal to the identity or to \(\pm P\). There are \(O(mD)\) such forbidden points, so this is a subexponential-sized list of fixed-word exclusions with \(O(b)\) variables. For every fixed \(m\ge2\) it excludes fewer than \(q\) points for sufficiently large \(b\). A single chosen shift may serve all blocks. The construction certifies membership and does not compute a shift logarithm. The digit increments within a block do have public logarithms as differences. The claim is that the logarithms of the shifted atoms are neither supplied nor used. It makes no hardness assertion about a particular public shift.

Every target is representable because its difference from \(\sum_j S_j\) has an integer generator coefficient in \([0,q)\), which fits in \(m\) radix-\(D\) digits. This is a coverage proof and does not need those target digits. The decision queries obtain the covering tuples. In particular obtain tuples for the generator and all atoms, then obtain fixed-shift pairs violating tentative scalar label vectors. The [full-rank relation argument](semaev-conditional-square-root-counterexample.md#why-verified-rows-suffice-at-full-rank) applies to any such covering table family, including blocks with coincident point values indexed separately. It supplies the log of every atom by elimination of verified rows, without treating any atom's logarithm as known. This choice of covering tables avoids requiring decision SAT to compute the exact moments of Liu–Zhang–Ren's affine-interval construction. [The shifted-radix coverage and relation interpretation](semaev-shifted-radix-factor-base.md).

Each block is listed using at most \(D\operatorname{poly}(b)\) group-coordinate bit operations. The number of feasibility queries for base certification and final recovery is polynomial in \(mD,b\). For a quantitative decision bound \(2^{O(v/\sqrt{\log v})}\operatorname{poly}(L)\), the choice \(m=\Theta((\log b)^{1/4})\) makes all costs \(2^{o(b)}\). More generally assume only a uniform \(2^{o(v)}\operatorname{poly}(L)\) bound. For each fixed \(m\), the entire procedure has time \(2^{O(b/m)+o_m(b)}\), with the constant in \(O(b/m)\) independent of \(m\). Uniformly interleave the choices \(2\le m\le b\) and return the first verified full-rank answer. For any fixed positive target exponent, a sufficiently large fixed \(m\) eventually meets it, including a polynomial scheduling overhead. This yields a uniform subexponential conditional procedure without needing an effective bound on the convergence rate of the little-oh term. One can handle finitely many small inputs by direct exhaustive verification.

## Why the premise differs from fixed-width SAT or exact counts

Both the table clauses and the arithmetic-predicate clauses have growing width. Converting the explicit formulas to bounded width by auxiliary variables gives no adequate bound on the variable count. The public OpenAI counting theorem is for each fixed clause width and does not state the uniform wide-formula decision bound used here. This argument also does not give a new consequence of the fixed-width theorem alone. [OpenAI, Theorem 1.1 and Lean scope](https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026). [Formal scope](https://github.com/openai/math/blob/main/lean/docs/378.md).

Decision plus prefix pinning gives a positive witness and therefore suffices for the separation queries above. It does not generally give exact counts through those same black-box queries. On an abstract full set of \(v\)-bit assignments every prefix is feasible. Deleting any one assignment leaves all answers unchanged except at that assignment's full-length prefix. An exact counting algorithm using only these queries therefore needs all \(2^v\) singleton queries on this transcript. This limitation is for black-box prefix feasibility. It leaves open additional structure in the preprint's actual moment networks.
