# Independent review of the marked multiplicity and four-cycle follow-up

## Verdict and exact scope

The frozen follow-up passes independent analytic, source and exact finite
review. The upper multiplicity bound is valid, and eight equal-radius cross
edges between two fan four-cycle components force their parallelogram centers
to coincide. The retained mixed-conic budget supplies the stated bound
\(x\le83\) at \(K=58\). In the specified branch of one saturated fan having
nine four-cycle components, these facts give the marked bound \(3564\), a
reduction of \(468\) from the degree-only marked bound.

All assertions retain their hypotheses. No lower coverage of the global
energy is established. The geometry does not require every saturated fan to
consist of four-cycles. The registered 37-point H3 and its longer-cycle cases
remain open. The author files and earlier dense-fan packet were preserved.

## 1. The multiplicity count is an upper bound only

Fix an ordered distinct equal-radius triangle pair and a common apex.
For edges \(bc,bd\) in the resulting fan, any triangle-component mark
must put \(c,d\) together and \(b\) in the other component. The internal
edge \(cd\), with the fixed apex, uniquely determines the component
radius. The fan is then fixed and each vertex belongs to at most one
component. Consequently there is at most one such mark.

For disjoint edges \(bc,de\), each component must contain exactly two of
their endpoints. There are exactly two unordered splits separating both
edges: \(bd\mid ce\) and \(be\mid cd\). Each split's internal edge
determines its radius and hence both components, if they exist. This gives
at most two marks. A triangular component cannot have an extra attached
vertex because the maximum fan degree is two.

An unordered triangle pair whose union has four points has two possible
common apices and two orders. A pair whose union has five points has one
apex and two orders. Thus the coefficients are exactly

\[
P\le 4N_4+4N_5=E_1+2N_5.
\]

Both this inequality and \(P\le32W\) are upper bounds on the same marked
quantity. They say nothing about a positive proportion of \(E_1\) being
marked. A subtraction of \(4W\) from a global energy upper bound is not
justified by them.

## 2. The geometric cross-edge cap

At a degree-two vertex \(v\) in a fixed-radius fan with apex \(a\), let
\(c_-,c_+\) be the two adjacent triangle circumcenters. They are distinct:
if they coincided, the apex, the vertex and its two distinct neighbors would
be four concyclic points. The two distinct centers of circles with the
same radius through the chord \(av\) are reflections in the chord
midpoint, so

\[
c_-+c_+=a+v.
\]

A diameter chord would give only one possible center and therefore cannot
occur at such a degree-two vertex. No tangent exception is omitted.

On any even fan cycle, alternately adding these equations cancels every
circumcenter and the apex. For a four-cycle this says that the opposite
vertex sums are equal. Its vertices therefore form a parallelogram, with
center one quarter of the sum of all four vertices. General position makes
it nondegenerate and noncyclic.

Now take two disjoint four-cycle components \(U,V\) of one radius fan.
For another radius, their bipartite cross graph has eight vertices and
maximum degree two. Eight cross edges give degree two at every vertex.
The graph is therefore either one eight-cycle or two four-cycles. Apply the
alternating identity on every cycle and add, with \(U\) on the positive
side and \(V\) on the negative side. It follows that

\[
\sum_{u\in U}u=\sum_{v\in V}v,
\]

so their parallelogram centers are equal. Hence different centers force at
most seven edges in any cross-radius class. There is no edge of the original
radius between distinct components, and every one of the sixteen possible
cross edges has its unique circumradius because its triangle is noncollinear.

The convex integer energy \(\sum e_R(e_R-1)\) is therefore bounded by
\(7\cdot6+7\cdot6+2\cdot1=86\) for different centers, and by
\(8\cdot7+8\cdot7=112\) in general. These are numerical upper bounds;
neither partition is claimed to be geometrically realizable.

The independent checker enumerates all 90 labelled degree-two spanning
subgraphs of \(K_{4,4}\), obtaining 72 eight-cycles and 18 pairs of
four-cycles. It also checks the alternating coefficient cancellation directly.
This supports the exhaustive graph cases; the geometric center identity is
proved above rather than inferred from graph enumeration.

## 3. The bound on x comes from the mixed-conic budget

The reviewed source is section 4, equation (5), of
`MIXED_FIVE_FLAG_BUDGET.md` at immutable commit
`4a70269a65ca7e854b93d099f917d0bc956a30c7`, Git blob
`2c55a8f9da0595aa0eea9c5a4ecd689182188bb9`. The symbol \(x=d_{22}\)
counts four-sets with two distinct face radii, each occurring twice. It is
not a count of marked fans or of apex occurrences.

The dependency is explicit. The actual no-rainbow count in
`CONIC_INCIDENCE.md` gives

\[
864K\ge46620+F+19\delta+50x+226y+2H-B.
\]

The mixed-conic argument gives \(B\le8x+3V/8\), and the exact shadow
identity in `PACKING_RESIDUAL.md` is \(5H=2U+V\), with \(U,V\ge0\).
Substitution yields

\[
864K\ge46620+F+19\delta+42x+226y+\frac45U+\frac1{40}V.
\]

In particular, the \(V\) coefficient is \(2/5-3/8=1/40\), so it may
be dropped as a nonnegative term. At \(K=58\), this gives
\(42x\le3492\), and integrality gives \(x\le83\).

The mixed-conic proof assigns every contributing ring its intrinsic
nondegenerate rectangular hyperbola. Five-sets with exactly one antipodal
pair have exactly three bad four-faces, hence weight four in \(V\).
Distinct assigned conics have at most four common points, so those five-set
charges are disjoint. For a conic with \(s\) points and \(p\) full
antipodal pairs, their number is

\[
M_h=p\left[\binom{s-2}{3}-(p-1)(s-4)\right].
\]

With at most \(\binom p2\) assigned rings, the coefficient comparison
\((s-6)\binom p2\le3M_h/8\) for \(s\ge7\), and the direct bound for
\(s\le6\), give the quoted \(B\) inequality. The displayed all-size
argument and every admissible integer case through \(s=37\) were checked.

The later section 5 of that source uses a separate seven-parameter finite
certificate to obtain stronger conic-size statements. That section is not
a premise of \(x\le83\). No such finite geometric theorem is silently
imported into this follow-up. These sources are ordinary mathematical
premises; no new native or Lean verification is asserted.

## 4. The central-parallelogram charge and the endpoint value

Take two distinct antipodal pairs \(h\pm u,h\pm v\). General position
implies \(u,v\) are linearly independent, since otherwise their four
points lie on one line. The four points form a parallelogram. Its four
triangles have equal area, and the two distinct face types have side-length
products

\[
2\|u\|\,\|u-v\|\,\|u+v\|,
\qquad
2\|v\|\,\|u-v\|\,\|u+v\|.
\]

The circumradius formula \(R=abc/(4\Delta)\) therefore makes their
radius ratio \(\|u\|/\|v\|\). Equality would put all four points on
the circle centered at \(h\), forbidden by general position. Thus there
are exactly two distinct paired radii, and this four-set is counted by
\(x\). This direct argument needs only the forward implication from a
GP parallelogram to a two-pair four-set, not the full converse classification.

For \(t\) disjoint rings with one center there are \(2t\) distinct
antipodal pairs. Every pair of these pairs gives a different four-set,
so \(x\ge\binom{2t}{2}\). Seven rings would force \(91>83\),
proving the stated cluster cap six.

There is also a shorter aggregate derivation of the frozen endpoint bound.
For one fixed fan, let its \(c\) four-cycle rings have center-cluster sizes
\(t_i\), and let \(z=\sum_i\binom{t_i}{2}\). A nondegenerate
parallelogram has a unique center, so charges from different center clusters
are distinct. Therefore

\[
x\ge\sum_i\binom{2t_i}{2}=4z+c.
\]

For \(c=9\) and \(x\le83\), this directly gives \(z\le18\).
Among the 36 ring pairs at least 18 have different centers, and hence

\[
P_4(a,S)\le86\binom92+26z\le3564.
\]

The unrefined value is \(112\binom92=4032\); their difference is 468.
The independent derivation proves the same bound as the author. For general
\(c\), it also explains the exact charge \(4z+c\) in the certificate's
center partitions. This charge is for a single fixed fan. The same
parallelogram may appear at many apices, so it must not be summed over fans
as though those occurrences were distinct four-sets.

## 5. Exact checks of the small configurations

The reviewer reconstructs all 120 GP10 squared radii in \(\mathbb Q(\alpha)\)
from

\[
R^2(U,V,W)=\frac{(UV+1)(VW+1)(WU+1)}{4UVW},
\qquad120\alpha^2-271\alpha-1=0.
\]

They agree with every frozen radius entry. An independent union-find
construction gives 60 four-cycle fan components and exactly two component
pair marks, at apices 2 and 3. Each has four radius classes of four cross
edges, so its energy is 48 and the total is 96. Each ring in these two marks
consists of two exact antipodal point pairs, proving its center is the origin.
The reconstructed face-radius patterns give exactly ten two-pair four-sets.

For GP7 the exact equality pattern is taken from the already independently
verified Taylor/Banach packet and its bound receipt. The reconstruction
finds no triangle component, no four-cycle component and zero marked energy.
That prior existence and interval proof was not rerun. Both examples have
zero triangle-component marks. They test the definitions and normalization,
not the attainability or sharpness of the 37-point branch.

Independent coin-change dynamic programming reproduces the 164 partitions
at cross cap seven and 186 at cap eight, with maxima 86 and 112. It also
confirms all 26 center partitions of nine with parts at most six and the
maximum 18 same-center pairs. No floating-point computation is used.

## Reproduction and source identity

Run `python3 independent_four_cycle_review.py` from this directory. It
requires only Python's standard library and the files bound in
`FOUR_CYCLE_INDEPENDENT_REVIEW.json`. The newly copied GP evidence is under
`followup-inputs/`. The exact source paths, commits, Git blobs and SHA-256
hashes are in `followup-review-sources/SOURCE_BINDINGS.json`. The old endpoint
and packing source files remain in their original preserved locations.

The replay verifies frozen input identity and the reported finite checks.
The analytic arguments are this note's ordinary proofs; the replay is not
a formal theorem checker. Numerical searches and the unfinished five-cycle
lead are excluded from both the premises and the receipt.
