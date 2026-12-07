# A self-contained interval for Klarner's constant

Let \(A(n)\) count edge-connected \(n\)-site subsets of the square lattice
modulo translations, and let \(\lambda=\lim_n A(n)^{1/n}\). The certificate
proves \(3.947\leq\lambda\leq4.255\). The upper endpoint improves the
\(4.265\) upper endpoint of [PR #220874](https://github.com/lefttosolve2/open-math-agents/pull/220874).
The lower endpoint is computed independently and is weaker than that PR's
published lower endpoint \(4.00253\).

The root limit follows from supermultiplicativity. Place the rightmost-column
highest site of a first animal immediately to the left of the leftmost-column
lowest site of a second animal, at the same height. Their only contact across
the seam is that edge. Given the first size, the occupied columns and their
strictly increasing prefix sizes recover the seam. This gives
\(A(m+n)\ge A(m)A(n)\) and the root limit by the superadditive lemma.

## Lower bound from a diagonal quotient

Let \(G\) be the graph on the integers with edges of lengths \(a=12\) and
\(b=13\). The map \((x,y)\mapsto ax+by\) is onto because \(\gcd(a,b)=1\).
For a connected finite set of vertices in \(G\) with minimum \(0\), take a
spanning tree rooted at \(0\). Lift its edges of signed length \(\pm a\)
by steps \(\pm(1,0)\), and those of length \(\pm b\) by steps \(\pm(0,1)\),
starting at the lattice origin. The lifted vertices project to the distinct
original vertices, so this gives a plane animal of the same size. A
translation of a plane animal shifts its projection by a constant and
therefore preserves the projection after normalizing its minimum to \(0\).
Thus the sets in \(G\) are no more numerous than the plane animals of each size.

The verifier generates a deterministic automaton on reachable frontiers of
the last \(b\) sites using the bits of the prospective set in increasing
integer order, with the site \(0\) occupied. A frontier stores which sites are
occupied and which of those belong to the same component of the processed
occupied sites. Nibbles encode component labels. Canonicalizing by first
occurrence removes the dependence on temporary names. The next occupied site
joins the components at offsets \(a\) and \(b\) when the corresponding
predecessors are occupied. An empty decision is discarded if the departing
site is the last frontier representative of its component. No later edge
could rescue that component since every edge has length at most \(b\).
Discarding those decisions ensures every component of a valid prefix still
meets the frontier. The zero successor strictly decreases the rightmost
occupied frontier index and therefore zero chains are acyclic.

Let \(M\) count moves consisting of zero or more empty decisions followed by
one occupied decision, with different zero counts counted as separate moves.
Let \(\delta_0,\delta_1\) be the empty and occupied successors and give the
invalid state value zero. Given an integer vector \(v\), the program computes
\(w=Mv\) using \(w_s=w_{\delta_0(s)}+v_{\delta_1(s)}\) in order of increasing
rightmost occupied index. It checks \(v\ge0\), with a positive entry at the
initial state, and \(qw\ge pv\), where \(p/q=3.947\).
The vector is proposed by repeatedly applying \(M\) and rescaling entries by
integer division by four. For the check, each entry of \(w\) is a sum of at
most \(b\) entries of \(v\). The verified bound on the largest entry of \(v\)
rules out signed 64-bit overflow in all additions and both cross products.

If \(u\) is the initial state, the number of paths of \(k\) moves from \(u\)
is at least \((p/q)^k v_u / \max v\). To convert each such path to a connected
set in \(G\), append \(a+b\) successive occupied sites. Each earlier
component has a frontier representative, which has an edge of length \(b\)
to one of the first \(b\) appended sites. The appended interval is connected:
consider the first \(b\) residues in it. The move \(r\mapsto r+a\bmod b\)
is realized either by one edge of length \(a\) or by that edge followed by
one of length \(b\) backwards. This connects all residues, and every appended
site outside those first \(b\) has an edge of length \(b\) to one of them.
The completed set has \(k+1+a+b\) sites and retains the path after removal
of its \(a+b\) largest sites. The number of these sets gives the claimed
lower bound on taking roots.

## Upper bound from deletion and a rational supersolution

For disjoint finite site sets \(S,F\), with \(S\ne\varnothing\), let
\(H(S,F)\) be the generating series of finite sets containing the marks
\(S\), avoiding the forbidden sites \(F\), and having at least one mark in
every component. For empty \(S\) only the empty set is allowed. All
coefficients are finite since each site in an \(n\)-site set has an
occupied path of length at most \(n-1\) to some mark.

Choose a pivot \(p\in S\). Enumerate every occupation pattern on the
neighbors of \(p\) outside \(S\cup F\). Deleting \(p\) replaces it by these
occupied neighbors in \(S\), records \(p\) and the vacant neighbors in
\(F\), and contributes a factor \(z\). This is a bijection for each branch.
Every surviving component either still contains a mark or touches a site
that was a neighbor of \(p\) and is now itself a mark. Conversely, adding
back \(p\) gives the parent set with its specified occupation pattern.

The program further removes all marks with no unresolved neighbors in
the branch. A surviving component touching any such removed mark must
already contain a surviving mark, since a remaining neighbor of a removed
mark is itself marked. Conversely those removed sites can be added back
as marks. This gives one extra factor \(z\) for each removed mark and records
the removed sites in \(F\).

Write \(T\) for the residual marks and partition them into ordered groups.
Assign every nonmark neighbor of \(T\) to the first group touching it.
For each counted occupied set, precolor the marks and the occupied assigned
neighbors with their groups. Each precolored occupied site either is a mark
or directly touches one of its own color. Starting from this precolored set,
give each remaining site the color of a colored occupied neighbor, in a
deterministic order. A next site exists as long as any site is uncolored,
because each component has a mark. The pieces of each color contain the
marks of their group, avoid the other marks and other groups' assigned
neighbors, avoid the inherited forbidden sites, and have a mark in every
component. The union recovers the input set. This size-additive injection
bounds the branch by the product of the group series. An empty group list
gives the constant \(1\).

To keep finitely many group states, retain a subset of the forbidden
sites. The code keeps only sites reached on a bounded exploration from
the marks through the non-forbidden lattice, counting the last step into a
forbidden site. It can reduce the depth when its state budget calls for
it. This discards constraints, giving a coefficientwise upper bound.
Translation and square-lattice symmetries preserve every series. The
group diameter is at most four and the largest exploration depth is eight.
The packed coordinate and bitboard operations implement these translations
and lattice moves. A projected obstacle lies within eight steps of
a mark, so coordinates in the translated bitboard never approach the
edges where shifts could wrap. The initial state is the bottom-row
leftmost site of a plane animal, with its west neighbor and the three
sites immediately below, below-left and below-right forbidden. The
generating series of this state therefore majorizes the fixed-animal
series: each animal has a unique such translation.

Together the constructions prove, coefficientwise, the system
\[
H_i(z)\preceq
\sum_e z^{d_e}\prod_{j\in J_e}H_j(z),
\]
where the generated row \(i\) contains each of its pivot patterns \(e\),
\(d_e\ge1\) counts the sites removed, and \(J_e\) is the child list.
Every stored state has at least one mark. At \(x=1/4.255\), the code
constructs and verifies a finite nonnegative vector \(y\) satisfying
\[
y_i\ge\sum_e x^{d_e}\prod_{j\in J_e}y_j.
\]
To see why this bounds the series, evaluate the degree-\(N\) truncations
at \(x\). The degree-zero values vanish. Each term in a degree-\(N\)
row is bounded by the product of the degree-\((N-1)\) truncations of its
children times \(x^{d_e}\), using nonnegative coefficients and \(d_e\ge1\).
Induction bounds every truncation by \(y\). Hence the fixed-animal series
is finite at \(x\), which implies \(\lambda\le1/x\).

The supersolution calculation uses the grid of multiples of \(1/L\) for
\(L=10^8\). The initial numerator of each term is
\(\lceil L x^{d_e}\rceil\), calculated using Python integers. The next
multiplication by a factor with numerator \(c\) replaces a numerator \(t\)
by \(\lceil tc/L\rceil\). Missing factors have numerator \(L\). The code
checks a product bound before each integer multiplication and a row
bound before each sum. These operations only round upwards, so checking
the rounded row sum against the candidate numerator proves the required
inequality at the exact rational \(x\). Extrapolation from earlier iterates
proposes additional candidate vectors, each of which is checked by the same
upward-rounded row evaluation. Neither bound uses a floating-point
approximation to a mathematical quantity.

## References

The lower construction uses the quotient and frontier method of
[Barequet, Moffie, Ribó and Rote](https://page.mi.fu-berlin.de/rote/Papers/pdf/Counting+polyominoes+on+twisted+cylinders.pdf).
The upper construction follows [Bui's convolution
method](https://arxiv.org/abs/2511.00461) and builds on the marked-site
decomposition and depth budgets of [PR #220874](https://github.com/lefttosolve2/open-math-agents/pull/220874).
The verifier regenerates all transitions and both witnesses from the
lattice rules.
