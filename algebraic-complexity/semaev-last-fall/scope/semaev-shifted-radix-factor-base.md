# The unrestricted relation-finder barrier with unknown factor logs

The [fixed radix reduction](semaev-index-calculus-backward-plan.md) uses factor points with known logs. A variant removes the need to know their individual logs, while keeping the factor base independent of the challenge. This applies when the relation finder may run arbitrary coordinate algorithms and is a comparison of the two computational models.

Let \(G\) generate a prime order group of order \(q\). Choose \(r\ge3\) and \(d=\lceil q^{1/r}\rceil\), so \(d^r\ge q\), and assume \((rd)^2=o(q)\). The latter holds for fixed \(r\ge3\) and for the growing balanced radix choice. Draw independent uniform points \(T_0,\ldots,T_{r-1}\), without supplying their logarithms. For \(0\le i<r\), use the slot points

\[
P_{i,a}=T_i+[a d^i]G,\qquad 1\le a\le d.
\]

Take their shared abscissa grid, while keeping these orientations for relation verification. Every point is nonidentity and all abscissae are distinct with probability \(1-O((rd)^2/q)\). A point equaling the identity, opposite signs within a slot, or equality up to sign across slots each fixes one independent shift. Distinct indices within a slot cannot give equal points because \(d<q\), \(q\) is prime and \(d^i\) is invertible modulo \(q\). Reject an invalid grid before the challenge. Preprocessing records the verified difference rows \(P_{i,a}-P_{i,1}=[(a-1)d^i]G\). These specify relative logs and contain no individual slot log.

Let \(C=\sum_i d^i\). For any target \(Q\), if an unrestricted ECDLP routine obtains

\[
u=\log_G\left(Q-\sum_iT_i-[C]G\right),
\]

write its least residue in radix \(d\) with digits \(b_i\) and return the relation \(Q=\sum_i P_{i,b_i+1}\). The routine can verify the returned relation directly. Use one relation to the challenge \(H\) and a second to a fixed target such as \(G\). Subtract them, and eliminate the factor columns with the preprocessed difference rows. If the two digit vectors are \(b,c\), the resulting relation is \(\log_G H=1+\sum_i (b_i-c_i)d^i\pmod q\). This is ordinary linear extraction from relation coefficients. It never needs the individual logarithms of the shifts or factors.

For a solver with constant success on a uniform input, use uniform blinding of each adjusted target and unblind its verified answer, then repeat a constant number of times to get constant joint success. The work is two calls up to constant repetition, plus \(\widetilde O(rd)\) for factor construction, checking and bookkeeping. When \(rd=q^{o(1)}\), this preserves an unrestricted ECDLP exponent. For fixed \(r\ge3\) the preprocessing is already below the square-root scale. Thus merely requiring unknown factor logs, target-independent base construction and actual relation-matrix extraction does not make the unrestricted interface easier to lower-bound.

## A full-rank factor-log matrix

If the interface insists on recovering all factor logs, use one unknown shift \(T\) and independent known offsets \(K_i\), taking \(P_{i,a}=T+[K_i+a d^i]G\). Choose \(T\) uniformly as a point without its log, and choose the \(K_i\) uniformly as scalars. The same distinctness bound holds. Equalities across slots constrain one of the \(K_i\), and opposite points within a slot constrain \(T\). The adjusted target for the unrestricted routine is now \(Q-[r]T-[\sum_i K_i+C]G\).

Use difference rows to one reference factor \(P_\ast\) across the entire base. Their coefficient rank is the number of factors minus one, and their right-hand sides use only known offsets. Every exact \(r\)-term baseline relation to \(G\) has sum of factor coefficients \(r\ne0\bmod q\), while each difference row has sum zero. It therefore supplies the last independent row and determines every factor log. The relation to \(H\) then recovers the challenge log. This uses the same work bound and starts with no supplied individual factor log.

The [Lean check](SemaevLangBankRecovery.lean) proves uniqueness from the difference rows and a baseline row of nonzero coefficient sum. The elliptic construction and radix comparison are the written proof above.

## Complexity consequence at arity three

Take exactly three blocks and \(d=\lceil q^{1/3}\rceil\). This gives a more restrictive consequence than allowing growing arity and subpower-size factor bases. A general square-root lower bound for the coordinate-access index-calculus model described here would separate \(\mathrm P\) from \(\mathrm{UP}\cap\mathrm{coUP}\), even if every relation can involve at most three factor points and all factor logs must be determined by a full-rank set of verified rows.

Indeed, under \(\mathrm P=\mathrm{UP}\cap\mathrm{coUP}\) we can decide each bit of the unique radix index of a relation for a specified point with polynomial bit work. The verifier checks the public elliptic-curve data, guesses the three base-\(d\) digits, checks that their integer value is below \(q\), and verifies the sum of the three named factors. Each target has exactly one such digit tuple. The opposite bit gives the unique witness on valid negative instances, and malformed inputs are rejected by deterministic polynomial-time validation. This is the same unambiguous bit argument as for the [ECDLP bit language](semaev-powered-output.md#limits-of-transfer-to-unrestricted-computation), applied to the tuple itself. The public radix presentation and shifts allow the verifier to compute the three named factors directly, so it need not scan a table of \(3d\) points.

Choose the common shift uniformly as a rational point without its logarithm and choose public offsets before the challenge. One can sample the shift with bounded constant success using uniform abscissae and polynomial-time randomized square-root extraction. The probability of an invalid shared abscissa grid is \(O(q^{-1/3})\). Listing the factor points and verifying their difference rows takes \(d\operatorname{poly}(\log q)\) bit work. Recover the baseline tuple for \(G\) before the challenge and verify its sum. Write each unknown factor log as \(s+c_j\), where \(s\) is the reference factor log and \(c_j\) is its certified difference. The baseline row determines \(s\) by a single division by three, for \(q>3\). This is linear-time recovery from full rank, including explicitly writing every factor log. The challenge then requires one additional verified three-point tuple. The total charged work is \(q^{1/3+o(1)}\) for constant success. Thus the fixed-arity and full-rank requirements alone cannot remove the complexity-class consequence. This implication uses the freedom to choose the shifted radix base and to run arbitrary coordinate algorithms during tuple discovery.
