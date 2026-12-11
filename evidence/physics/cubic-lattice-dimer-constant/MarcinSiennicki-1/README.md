# Lower bound from a weighted cyclic 2×14 section

This calculation replaces the cyclic 2×12 section in [rough93's PR #250782](https://github.com/lefttosolve2/open-math-agents/pull/250782) with a cyclic 2×14 section. It keeps the weighted open 4×6 and 4×4 sections and their rational radius bounds. The weighted cuts originate in the work credited by that PR, including tomato414941 and jiyongparkphysics.

## The slab inequality

For a finite section, let \(M(U)\) be the weighted monomer and dimer covering sum of \(U\), and let \(d(I)\) be the product of the longitudinal bond weights on \(I\). The symmetric transfer \(K\) vanishes when \(I\cap J\ne\varnothing\), and otherwise has entries \(\sqrt{d(I)d(J)}M(V\setminus(I\cup J))\). The bitmask transfer used here is the diagonally similar matrix \(H\) with entries \(d(J)M(V\setminus(I\cup J))\) on disjoint masks. They have the same spectral radius.

For symmetric \(K\) and even \(L\), its even trace lies between \(\rho(K)^L\) and \(\dim(K)\rho(K)^L\). The spectral expansion gives \(u^TK^{k+s}u/u^TK^ku\le \rho(K)^s\) for even \(k\) whenever the denominator is nonzero. As in PR #250782, use the cut vector \(u(I)=W(I)/\sqrt{d(I)}\), with \(W\) the auxiliary face covering sum. Summing over the cut masks adds the auxiliary face weights to the original ones by allowing each tile on the exposed faces to come from either set of weights.

On an even periodic cube of side \(L>14\), the first cut gives \(M(\mathrm{cube})\ge(Z_4/Z_2)^{L/2}\), with \(Z_j\) the weighted thickness-\(j\) slab. The second cut of the thickness-four slab gives \(Z_4\ge(R_6/R_4)^{L/2}\). Along the orthogonal direction, let \(U_2\) be the symmetric transfer of the thickness-two slab. Its dimension is \(2^{2L}\). The even-power trace bounds yield

\[
 Z_2=\operatorname{tr}(U_2^L)\le 2^{2L}\operatorname{tr}(U_2^{14})^{L/14}.
\]

Reading \(R_6,R_4,\operatorname{tr}(U_2^{14})\) along the remaining length \(L\), the sections are the open 4×6, the open 4×4, and the cyclic 2×14 sections. Call their radii \(P,Q,C\), respectively. We have \(R_6\ge P^L\), \(R_4\le 2^{16}Q^L\), and \(\operatorname{tr}(U_2^{14})\le 2^{28}C^L\). All exponential prefactors with log of order \(L^2\) or smaller vanish after division by \(L^3\). Taking the limit gives

\[
  \ell_3\ge \tfrac14\log(P/Q)-\tfrac1{28}\log C.
\]

The weights are exactly those in PR #250782. With \(t\) marking a top or bottom row and \(s\) a side column of an open section, their numerators over 128 are \(31t+(23+18t)s\) for a monomer, \(128+17t+21s\) for a longitudinal bond, \(128+21s\) for a vertical transverse bond, and \(128+17t\) for a horizontal transverse bond, including the cyclic seam.

## In-place evaluation and outward checks

The program applies \(H\) in reverse site order, on fixed absolute bit positions. With the current head set in the input row, copy the old partner with head zero. With the head zero, add the monomer term, the outgoing longitudinal term, and terms for allowed transverse edges. The latter read old head-zero entries with one additional future-neighbor bit set. Process configurations of the future-neighbor bits in increasing weight, so every additional-bit source is still old. Only a tile of the zero-head and one-head views is needed at a time. Independent exact weighted-coverage enumeration agreed with the implementation on small open and cyclic sections.

Power sweeps only propose a positive vector \(q\). The checker uses one further unscaled proof application, then checks the componentwise Collatz–Wielandt inequality on every row. The open sections use binary64. The cyclic section uses binary32, with each witness bit pattern stored losslessly in 29 bits after subtracting a fixed base. All local coefficients are exact dyadics. In a local transfer the rounded evaluation along any term's dependency path has at most one multiplication and four additions. Over \(n\) sites this is at most \(5n\) roundings. With unit roundoff \(u\) for the corresponding precision the computed image \(y\) obeys

\[
 (1-u)^{5n}Hq\ \le\ y\ \le\ (1+u)^{5n}Hq.
\]

The proof checks that the witness starts above 128 times the smallest normal. Every positive weight is at least 1/128. Every local row either copies an old value or includes a longitudinal bond of weight at least one, so all site outputs remain above the initial minimum and every nonzero intermediate product is normal if finite. The program checks rounding mode behavior, guards the proof endpoints, and raises on overflow or invalid operations.

For an upper radius bound \(B\), form \(B(1-u)^{5n}\) exactly, round the scalar inward, multiply by each \(q_i\), and round the product inward by `nextafter` toward zero. Accept only if every \(y_i\) is at most that value. For a lower bound use \(B(1+u)^{5n}\) and round both operations toward positive infinity, accepting only if every \(y_i\) is at least that value. The rational threshold order is checked explicitly. Rounding propagation and the checks prove the stated radius inequalities independently of convergence in the proposal phase.

The final decimal lower endpoint \(b\) is checked against an upper Taylor bound with geometric tail for \(\exp(28b)\), using exact fractions and the condition \(\exp(28b)<(P_{\rm lower}/Q_{\rm upper})^7/C_{\rm upper}\). The upper endpoint uses the permitted Lundow allowance 0.4576. Run `python3.12 -I -B run.py` in the project sandbox.
