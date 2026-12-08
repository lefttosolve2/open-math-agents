# Cubic-lattice dimer entropy

The lower certificate adds six- and eight-vertex contributions to the Heilmann–Lieb path sum used by [Csikvári](https://arxiv.org/abs/1407.5409) and [Lavi](https://hexagonmath.org/pdf/2611.00227v1). The upper certificate applies [He's diagonal-layer transfer argument](https://arxiv.org/html/2607.28810v2) to a skew period lattice.

## Lower bound

Use an even cubic torus of side at least 12, dimer activity \(t>0\), and monomer–dimer partition function \(Z\). Let \(6q\) be the vertex occupation probability. By symmetry \(q\) is the probability of occupying any specified edge. For two opposite edges of a unit plaquette, let \(a\) be their joint occupation probability. This probability is the same for the other pair of opposite edges because both pairs cover the same vertex set.

Lavi's Lemma 2.1 gives \(a(1-2q+a)\ge q^2\). Its reflection cuts the torus halfway between two consecutive layers and at the antipodal position. Conditional on the occupied crossing edges, the remaining matchings on the two sides are independent and reflected copies in distribution. The conditional probability of the first edge is zero when either of the two incident cut edges is occupied. Those cut edges have marginals \(q,q\) and joint probability \(a\). Cauchy–Schwarz on the remaining conditioning events yields the inequality.

Use the same reflection for a unit cube or a \(4\times2\) rectangle of vertices. Each shape is two reflected plaquettes. Choose an opposite-edge pair \(A\) in one half and its reflection in the other. The conditional probability \(f\) of \(A\) has mean \(a\). It vanishes whenever one of the four cut edges at that plaquette is occupied. Choose any two of these cut edges whose near endpoints are adjacent. They are opposite edges of a unit plaquette, so the probability neither is occupied is \(1-2q+a\). Conditional independence and Cauchy–Schwarz give
\[
\Pr(A,\theta A)=\mathbb E f^2\ \ge\ \frac{a^2}{1-2q+a}.
\]
The four chosen dimers cover the block. Every specified perfect matching of that block has the same probability, \(t^4 Z_{F-B}/Z_F\), by deleting the block \(B\). If a six-vertex cycle is contained in such a block and the two omitted vertices are adjacent, its specified alternating matching extends to a perfect matching of the block. Its three-edge occupation probability is at least the same lower bound.

For a fixed edge \(uv\), the bipartite Heilmann–Lieb identity, with the single-edge term removed, gives
\[
r:=q(1-q)-t(1-6q)^2
 =\sum_{P:u\leadsto v,\ P\ne uv}
       \bigl(t^{|V(P)|/2} Z_{F-V(P)}/Z_F\bigr)^2.
\]
The paths are simple. Adding \(uv\) makes a cycle, and each summand is the square of the probability of one specified alternating matching on that cycle. The enumeration retains four plaquettes, 36 six-cycles with an adjacent two-vertex complement in a listed block, and 32 eight-cycles that fill a listed block. Removing the fixed edge gives one path from \(u\) to \(v\) for each cycle, so distinct paths contribute separately even when their vertex sets coincide. The box side ensures there are no identifications of the enumerated paths projected to the torus.

For an independent count, the flat \(3\times2\) six-cycle rectangles account for twelve. In each of the four cubes incident to the marked edge, deleting an edge's endpoints leaves a six-vertex ladder with a unique Hamilton cycle. Each of the twelve possible deleted edges produces six incidences with cube edges. Symmetry therefore gives six qualifying cycles per marked cube edge, or 24 over the four cubes. For eight-cycles the \(4\times 2\) rectangles account for sixteen, and each of the four cubes contributes four Hamilton cycles containing the marked edge. The latter follows by listing the six Hamilton cycles of a cube, each obtained by deleting one of the six perfect matchings whose complement is connected.

Put \(B_0=\tfrac12\log(3125/1296)\) and \(Q=q(1-q)\). The finite-volume entropy integration of Lavi, equations (10)–(13), gives
\[
|F|^{-1}\log\operatorname{PM}(F)
  = B_0 + 3\int_0^{1/6} -\log(1-r/Q)\,dq.
\]
Indeed the entropy derivative with respect to the occupied fraction \(6q\) differs from the tree entropy derivative by \(-\tfrac12\log(1-r/Q)\). The bound \(r<Q\) follows from \(t>0\) and \(6q<1\).

Let \(h(q)\) be the positive root of \(q^2h^2+(1-2q)h-1=0\). It lies in \([1,2]\) and is increasing on \([0,1/6]\), since the derivative of the quadratic in \(q\) at fixed \(h\) is \(2h(qh-1)<0\). The plaquette bound gives \(a\ge q^2h(q)\). The function \(a^2/(1-2q+a)\) is increasing in \(a\). On a cell whose left endpoint is \(l\), choose a dyadic \(H\le h(l)\) by integer bisection. Then
\[
\frac rQ \ge
 \frac{4H^2}{1-l}q^3
 + \frac{68H^4}{(1-l)(1-2l+Hl^2)^2}q^7 .
\]
Here \(1-2q+Hq^2\) and \(1-q\) decrease on the full cell. The program integrates the first four positive terms in the log series of this polynomial exactly, rounding each contribution down to the \(10^{-24}\) grid. The lower bound on \(B_0\) uses the first 24 terms of the positive atanh series. This estimate is uniform over the cubic tori and passes to the entropy limit.

## Upper bound

In a horizontal position group \(\mathbb Z/N\), use \(N=21\), \(s=5\), and the \(x_1+x_2+x_3\) height layers with horizontal label \(x_1+s x_2 \bmod N\). Each vertex has outgoing offsets \(D=\{0,1,s\}\). For even height period \(L\ge4\), the kernel of these two labels is a full-rank period lattice \(\Lambda\). The quotient is simple and bipartite. The transfer matrix \(T\) sends a departing set \(U\) in one layer to a departing set \(V\) in the next. Its entry counts bijections from \(U\) onto the complement of \(V\) with the permitted offsets. Thus the perfect matching count is \(\operatorname{tr}(T^L)\).

For completeness the two-lift comparison works with this skew \(\Lambda\). Doubling one generator at a time replaces it by an index-two sublattice. These covers preserve all neighborhoods. Csikvári's two-lift inequality gives \(\operatorname{PM}(H)\leq \operatorname{PM}(G)^2\) at each step. For this perfect-matching case, a lifted matching projects to a multiset of doubled edges and disjoint even cycles. Each doubled edge has a unique lift and each cycle has at most two. The ordered pairs of base matchings with this projected union also have exactly two choices on each cycle and one on each doubled edge. Summing gives the inequality. In the large quotient by \(2^j\Lambda\), take a fundamental parallelepiped and pack aligned free cubes of a fixed even side \(k\) into its interior. The cubes cover a fraction tending to one as \(j\to\infty\), since the uncovered part lies within a fixed distance of the boundary. Pair even \(x_1\) with the next odd \(x_1\) on the full large quotient. All period vectors have even \(x_1\) for \(j\ge1\), and each packed cube is closed under this matching. The unmatched region outside the packed cubes is therefore tileable by the background matching. Replacing that matching independently inside the cubes gives a normalized log-count at least \(k^{-3}\log\operatorname{PM}([0,k-1]^3)\) in the limit. Let \(k\to\infty\). The two-lift comparison bounds \(\ell_3\) by \((NL)^{-1}\log\operatorname{tr}(T^L)\) for every even \(L\ge4\). Letting \(L\to\infty\) and using \(\operatorname{tr}(T^L)\le2^N\rho(T)^L\) gives \(\ell_3\le N^{-1}\log\rho(T)\).

For row compression, use translations and multipliers \(m\) that carry \(D\) to a translate \(b+D\). Applying \(x\mapsto m x+d\) to source coordinates and \(x\mapsto m x+d-b\) to target coordinates bijects the permitted matchings. The target operation preserves each subset orbit, so orbit-constant vectors lift and every compressed row represents the sum of the original row entries within the corresponding target orbit. Exact dynamic programming enumerates all injective landing assignments, adding multiplicities when they have the same used landing set. Complementing that set gives the target state. Induct on processed source vertices: each possible unused landing neighbor gives one extension, and any injection has a unique predecessor.

The program checks all complementary size sectors. Their step products are the blocks of \(T^2\), and the two orders of the product have the same nonzero eigenvalues. A positive integer vector \(v\) in each sector gives the upper bound \(\rho(T)^2 \le \max_i (T^2v)_i/v_i\), maximized over sectors. The certificate uses exact integer multiplications and rational ratios. Overflow is excluded because one row of size \(k\) has sum at most \(3^k\) and transitions only to size \(N-k\), so two steps applied to a vector of magnitude at most the program cap are bounded by \(3^N\) times the cap. The log estimate uses range reduction by powers of two and a positive atanh series with a geometric bound on its tail.
