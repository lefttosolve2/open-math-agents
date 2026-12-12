# Certified honeycomb monomer–dimer entropy

Certificate by @bigdegenenergy. The closed interval is

    [0.5817003663641741, 0.5817003664014299].

Both endpoints strictly improve the previously proved interval
[0.58170036482, 0.58170036794], obtained from the hex row of Table 1 of
Abért, Csikvári and Hubai, *Matching measure, Benjamini–Schramm convergence
and the monomer–dimer free energy*, J. Stat. Phys. 161 (2015), 16–34
(arXiv:1405.6740). The new interval is about 84 times narrower. It is an
enclosure, not a formula for the exact value.

## Finite-volume identities and a uniform integration error

Let G have N vertices and maximum degree at most 3. Write Z_G(t) for the
sum of t^|M| over matchings M. At t >= 0 the monomer probability is
p(G,v;t) = Z_(G-v)(t)/Z_G(t). Partitioning matchings according to the edge
covering v, or its absence, gives

    p(G,v;t) = 1 / (1 + t sum_{u adjacent to v} p(G-v,u;t)).

For t > 0 the expected number of covered vertices is twice the expected
number of dimers, so the logarithmic derivative per vertex is

    f_G(t) = Z'_G(t)/(N Z_G(t)) = sum_v (1-p(G,v;t))/(2tN).

Since Z_G(0)=1, integrating f_G from 0 to 1 gives log Z_G(1)/N.

Here is a proof of the root bound used for quadrature. If m_k counts
k-edge matchings, define the matching polynomial
mu_G(z) = sum_k (-1)^k m_k z^(N-2k). Deleting v gives
mu_G = z mu_(G-v) - sum_{u adjacent to v} mu_(G-{u,v}). Therefore the
rational function mu_(G-v)/mu_G is the root diagonal entry of
(zI-A)^(-1), with A the adjacency matrix of the finite tree of simple
paths in G starting at v. Indeed the root-deleted branches are the path
trees starting at neighbors in G-v, so Schur complementation gives the
same inverse-ratio recursion, including the one-vertex base case. The
path tree root has at most 3 children and each non-root vertex at most 2.
For parent and child coordinates a and b in a real vector, use
2|ab| <= a^2/sqrt(2) + sqrt(2)b^2. Summing over edges bounds the absolute
adjacency quadratic form by 2 sqrt(2) times the squared vector norm:
the root coefficient is at most 3/sqrt(2) and each other coefficient at
most sqrt(2)+2/sqrt(2). All tree eigenvalues thus lie in
[-2 sqrt(2), 2 sqrt(2)]. Finally, mu'_G = sum_v mu_(G-v), because a
matching of size k leaves N-2k vertices uncovered. Every root of mu_G
is a pole of mu'_G/mu_G, a sum of the above diagonal entries, so all
roots lie in the same real interval. Nonzero roots are paired by sign.
Using mu_G(z)=z^N Z_G(-1/z^2) yields Z_G(t)=prod_i (1+s_i t), with at
most N/2 factors and 0 < s_i <= 8.

Put x=2t-1, Delta=sqrt(1+s), and q=(Delta-1)/(Delta+1) for one such s.
The geometric cosine-series identity gives

    s/(1+s t) = (s/Delta) [1 + 2 sum_{k>=1} (-q)^k T_k(x)],

where T_k(cos theta)=cos(k theta). Here q <= 1/2 and s/Delta <= 8/3.
The degree-39 truncation has uniform error at most
(16/3) sum_{k>=40} 2^(-k) = 32/(3*2^40) for each factor. Consequently
f_G is within half this error of a polynomial of degree at most 39.
The 20-point Gauss–Legendre rule on [0,1] is exact to degree 39;
its weights are positive and sum to 1. Integration and quadrature can
therefore differ on f_G by at most E = 32/(3*2^40), independently of G.

## Certified quadrature and recursion

The Legendre polynomial P_20 is constructed by its three-term recurrence
in exact fractions. The code certifies 20 disjoint sign-change brackets
on a rational grid; degree 20 proves each contains one simple root and
that none were missed. Exact bisection refines the brackets. For a root
x_i on [-1,1], the shifted node is t_i=(1+x_i)/2 and its weight is
1/((1-x_i^2) P'_20(x_i)^2). These are the classical Gaussian weights:
on [-1,1] the integrated Lagrange cardinal polynomial at x_i is
2/((1-x_i^2) P'_20(x_i)^2), by the Christoffel–Darboux identity and
(1-x_i^2)P'_20(x_i)=20 P_19(x_i). The map to [0,1] divides the weight
by two. Polynomial division by P_20 and Legendre orthogonality give
exactness through degree 39, with exactness on the constant 1 giving
the weight sum. The derivative and weight formulas are evaluated by
rational interval operations and the positive denominator is checked.

Unroll the monomer recursion for 30 levels and put [0,1] at every
truncation leaf. A branch is a simple path, with every earlier path
vertex deleted. At a vertex with r levels left only deleted vertices
within graph distance r can affect the truncated subtree. Those farther
away cannot enter a child's radius r-1 by the triangle inequality. At
depth d every earlier vertex has distance at most d along the path. The
code thus keeps just the deleted mask within radius min(r,d), translated
to the current vertex. The brick coordinates (x,y) have neighbors
(x+1,y), (x-1,y), and (x,y+(-1)^(x+y)), so local parity is determined
by depth. The bit index is affine in (x,y), making translations ordinary
bit shifts. If R=15, masked coordinates have |x| <= R and
|y| <= ceil(R/2) (a shortest path cannot take consecutive vertical
steps). The stride and offset accommodate these bounds plus one step
in either direction, so translations cannot alias coordinates. The
sorted tuple of child type indices determines the parent type, with
multiplicities retained. Memoization by remaining depth and mask, and
merging identical types, do not change any recursion values.

With scale P=2^64, an exact integer pair represents interval endpoints
as multiples of 1/P. If t is in [Tlo,Thi]/P and Slo and Shi are sums of
child endpoint integers, the parent endpoint integers are

    floor(P^3/(P^2+Thi*Shi)),  ceil(P^3/(P^2+Tlo*Slo)).

This follows from the reciprocal recursion and all inputs being
nonnegative. Both divisions are directed integer divisions; an empty
child list gives probability 1 exactly. With root interval [L,U]/P,
the enclosure for (1-p)/(2t) is [(P-U)/(2*Thi), (P-L)/(2*Tlo)].
Thus the code uses no floating-point arithmetic for the bounds.

## Passage to the lattice limit and reproduction

In H(m,n), every vertex whose radius-30 ball misses the boundary has the
same finite recursion tree used in the program. Even-parity translations,
and odd-parity translations composed with vertical reflection, identify
the two brick parities. The boundary fraction tends to zero as m,n tend
to infinity. At each fixed quadrature node t_i>0, the omitted boundary
terms (1-p)/(2t_i) lie between 0 and 1/(2t_i), so they do not affect the
limiting upper or lower bounds. Sum the node bounds with their positive
weight enclosures, enlarge by E at each end, and use the defining limit
of log Z_(H(m,n))(1)/(mn). The result encloses h_hc. Finally the program
rounds outward to denominator 10^16 and emits the exact endpoints.

Run `python3 run.py` with Python 3.12. A sandbox run took about 15 seconds
on one CPU and used about 482 MiB peak resident memory. The main cost is
building 3,758,782 mask states, represented after merging by 178,125
subtree types. Each quadrature node requires only a single bottom-up
pass over the types. Progress is on stderr; stdout contains the claim.
