# An upper bound on the square-lattice hard-core uniqueness threshold

The certified interval is \([2.538,5.2905]\). The upper endpoint follows by bounding the growth of the contours in Blanca, Chen, Galvin, Randall and Tetali using their square-by-square pairing rule. The lower endpoint is the published spatial-mixing bound of Sinclair, Srivastava, Štefankovič and Yin. [Phase coexistence](https://arxiv.org/html/1611.01115) · [Spatial mixing](https://arxiv.org/abs/1410.2595)

The finite-state growth argument uses the same positive-vector inequality as the pending taxi-walk upper-bound certificates. Here the states track the two sides of the actual primal-lattice contour. Some self-avoiding histories are impossible because they assign incompatible sides to a primal vertex or cut off all of its same-side neighbours. [Earlier certificates](https://github.com/lefttosolve2/open-math-agents/pull/229082), [#227285](https://github.com/lefttosolve2/open-math-agents/pull/227285)

## Contour histories

Use the notation of §3.1 of Blanca et al. Let \(R\) be the connected region containing the inner box \(U_m\), and let \(C\) be the infinite component of its complement. The proof uses \(m\ge1\), so \(R\) has more than one vertex. The contour \(\Gamma\) is a simple polygon. Each midpoint on it crosses a lattice edge from an even site in \(R\) to an odd site in \(C\), by (5), the definition of \(\gamma\), and Lemmas 3.1–3.2. Traverse the polygon counterclockwise so that its interior is on the left. [Blanca et al., §3.1](https://arxiv.org/html/1611.01115#S3.SS1)

Use doubled primal coordinates. At midpoint \(p\), let \(d\) be the vector from its even endpoint to \(p\) and let \(t\) be \(d\) rotated counterclockwise by 90 degrees. The outgoing connector lies in the primal square on the \(t\) side of the cut edge. The even endpoint then lies to the left at the crossing. There are two possible connectors in that square.

- A `0` goes around the even endpoint to \(p+t-d\). The other odd corner \(p-d+2t\) is in \(C\) because it is an endpoint of the new cut edge. The diagonally opposite even corner \(p+d+2t\) lies outside \(R\). The paper's pairing rule would have selected the connector around the current odd endpoint if that even corner were in \(R\). The even corner outside \(R\) is adjacent to the current odd endpoint in \(C\), so it also lies in \(C\). The next vector from even endpoint to midpoint is \(t\).
- A `1` goes around the odd endpoint to \(p+t+d\). The diagonally opposite even corner \(p+d+2t\) is in \(R\), since it is the even endpoint of the new cut edge. The odd endpoint is shared with the current cut edge. The next vector from even endpoint to midpoint is \(-t\).

Equal successive bits give a turn in the midpoint polygon. Unequal bits continue along the same heading, which follows by applying the two vector updates. A history with three equal successive bits has consecutive turns, excluded by Lemma 3.9. An open segment shorter than the polygon cannot repeat a midpoint. Rotations by multiples of 90 degrees and translation by the initial even endpoint preserve the checkerboard, the left-side convention and the two bit choices. A normalized history therefore starts with even endpoint at the origin and midpoint one doubled unit to the east. [Blanca et al., Lemma 3.9](https://arxiv.org/html/1611.01115#S3.SS4)

Each geometric fact labels a primal site. The label is `0` for even-in-\(R\) or odd-in-\(C\), and `1` for even-in-\(C\) or odd-in-\(R\). A label `1` implies that all four neighbours have label `0`. For odd-in-\(R\), this follows from (5). For even-in-\(C\), (5) implies every adjacent odd site is outside \(R\), and adjacency then places it in \(C\). A label `0` implies that at least one neighbour has label `1`. This follows from connectedness of \(R\) with more than one vertex and from connectedness of the infinite component \(C\). The program propagates these implications and rejects a conflict. Every rejection follows from a necessary condition, so every true contour history of the tested length survives.

The packed coordinate arithmetic is exact. Each midpoint moves by one doubled unit per axis at every connector, and the geometric seed labels are within three doubled units of a midpoint. A propagated `1` is forced only by a geometric `0` seed. A `0` produced by propagation already has a known `1` neighbour. Thus inferred labels lie within two primal steps of a seed, and all neighbour queries are within another two primal steps. For the longest enumerated words the two packed coordinates stay strictly between 0 and 255 around the starting centre (128,128), including all queries.

## Growth and Peierls tail

The verifier enumerates permissible words of length \(L\) and \(L+1\), with \(L\) set by `WINDOW`. Each longer word gives one transition from its length-\(L\) prefix to its length-\(L\) suffix, labelled by its last bit. Every true contour segment of length \(k\ge L\) induces a path in this graph since all its windows survive. Let \(N\) be the number of states. The program verifies a positive integer vector \(v\) for which \(Av\le r v\), where \(A\) counts transitions by row and \(r\) is the exact rational `RATE`. Induction bounds the number of length-\(j\) continuations from state \(i\) by \(r^jv_i\), since each terminal state has weight at least one. Summing over initial states gives an upper bound \(N\max(v)r^{k-L}\) on the number of possible prefixes of length \(k\).

For a contour of length \(4\ell\) enclosing the origin, each coordinate of its chosen starting midpoint has absolute value at most \(4\ell\) in doubled units. Each coordinate has extrema on opposite sides of the origin and changes by one per connector. There are at most \((8\ell+1)^2\) choices. The first \(4\ell-1\) connectors determine the contour because the last connector returns to the starting midpoint. For \(4\ell-1\ge L\), the number of such contours is at most \(81\ell^2N\max(v)r^{4\ell}\), using \(r>1\) and \(\ell\ge1\).

Insert that count in (8)–(9) of the published Peierls argument. For fixed output configuration and contour, Lemma 3.6 gives at most four preimages, one per shift. Each incoming term has weight at most \((1+\lambda)^{-\ell}\). Write \(C_0=4\cdot81N\max(v)\) and \(q=r^4/(1+\lambda)\). At the rational upper endpoint `UPPER`, the verifier checks \(q<1\) and bounds the incoming flow for contours with \(\ell\ge M\) by

\[
C_0 \sum_{\ell\ge M}\ell^2 q^\ell
= C_0 q^M\left(\frac{M^2}{1-q}+\frac{2Mq}{(1-q)^2}
                    +\frac{q(1+q)}{(1-q)^3}\right).
\]

It takes \(B=\lceil1/(1-q)\rceil\). Bernoulli's inequality gives \(q^{-B}\ge1+B(q^{-1}-1)\ge2\). Thus for \(M=bB\), the program can replace \(q^M\) by \(2^{-b}\) and check the upper bound against \(1/3\) with small rational numbers. The same bound applies at any larger activity. Choose \(m\ge2M\), so Lemma 3.3 ensures that all contours in the Peierls argument have \(\ell\ge M\). The flow criterion then distinguishes the two Gibbs measures, as in the proof of Theorem 2.3. This is an upper bound on \(\lambda_u\) under its definition in the brief. [Blanca et al., §3.2](https://arxiv.org/html/1611.01115#S3.SS2)

## Reproduction

Run `python3.12 -I run.py` with NumPy. The depth-first enumeration and the state transitions use integer coordinate and bit operations. The vector is constructed by rounded integer iteration and accepted only after all inequalities are checked. The verifier bounds each vector entry before the next iteration and checks that scaled sums, products and the ceiling addition fit signed 64-bit integers. The tail and output endpoints use Python fractions. The program reads no data files and makes no network requests.
