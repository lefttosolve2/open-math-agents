# Exact lower transfer and upper lifted-cell comparison

The combined exact enclosure is `[0.226961, 13891761864569033482041/40000000000000000000000]`. The lower half reuses the star-factor transfer certificate from [PR #242563](https://github.com/lefttosolve2/open-math-agents/pull/242563), pinned at `1a2c1e796f444d70db296b64dfbd0fd7a21c1f22`. The upper half reuses the lifted-cell comparison of the preceding revision of this draft. The program independently certifies both endpoints in a single offline run.

## Shortest open paths

Write $p=0.226961$ and $q=1-p$. Fix a target vertex and take the lexicographically first shortest open path from the origin to it. At a prefix ending at $v_s$, rank an outgoing step first by whether its destination is adjacent to $v_{s-2}$ when that vertex exists, with a nonadjacent destination preferred. Break ties by the least recently used axis in the full prefix and then by a fixed order on the six directions. A comparison from a suffix is definite when the length-two lookback is visible and decides, or when it ties and the suffix contains at least one of the two compared axes. The latter gives the more recently used of the two axes even if only one appears. The comparison reports uncertainty when the suffix cannot decide. Definite comparisons of perpendicular directions commute with translations and signed permutations of the axes.

The walk is self-avoiding. All its edges are open and all its nonconsecutive nearest-neighbor chords are closed. For a lattice vertex $w$ off the walk, the edges from $w$ to walk vertices form a star with at most six edges. Its neighbors on the walk have indices of one parity. If their indices differ by at least four, at least one bond in the pair is closed, since the open two-step detour would be shorter. When the indices differ by two, the alternative route via $w$ swaps perpendicular steps. A lexicographically preferred swap also requires at least one closed bond in the pair. These events use disjoint edge sets for distinct off-walk stars, chords, and path edges.

## Star factors and refunds

For the earlier neighbors of a star center, let $G$ be the graph with an edge for each forbidden pair. Put $Z(G)=\sum_I p^{|I|}q^{|V(G)|-|I|}$ over the independent sets of $G$. If $N$ is the set of earlier neighbors that conflict with the newest neighbor, the additional factor is

\[
R(G,N)=q+p\frac{\sum_{I\cap N=\varnothing}p^{|I|}q^{|V(G)|-|I|}}{Z(G)}.
\]

Here the numerator sums over independent sets as well. Adding another earlier vertex to $N$ decreases the factor. The numerator gets multiplied by $q$, and the new denominator is at least $q$ times the old one. Adding an internal edge incident to $N$ increases the factor. It can only reduce the denominator. Dropping a member of $N$ also increases the factor. If there is just one earlier vertex outside $N$, deleting it decreases the factor. In this last case, the unnormalized probability that every vertex of $N$ is closed is $q^{|N|}$ with or without that extra vertex, and deleting it only removes constraints from the denominator event.

At each new step keep at least six previous edges of the walk. The program charges $p$ for the step and $q$ for each chord to the retained suffix. It also charges each visible star for the new neighbor, unless the center is itself a visible walk vertex. It retains old star neighbors within 14 steps, places only definite conflicts with the new neighbor in $N$, and keeps all possible old pairs in $G$. This yields an upper bound on the full off-walk star factor. Any dropped neighbor conflicts with the newest one because its gap is at least four. Among retained neighbors, only the one two steps back can fall outside $N$. Thus each extra old pair the program places in $G$ touches $N$. The charged factor is clamped below by the exact rational $r$ returned by `exact_sqrt_ceil`, which verifies $r^2\ge q$.

When a vertex $w$ lands on the path, some previous charges for center $w$ may have treated it as off the path. Each visible prior neighbor after the earliest one receives a refund. The calculation keeps all possibly conflicting neighbors in span, including up to the feasible number of hidden neighbors. It sets every retained or added vertex in $N$. Only provable internal conflicts are inserted in $G$. For the older factor this can be justified by deleting the sole potential nonneighbor outside $N$, making all remaining conflicts with the newest neighbor definite, deleting uncertain internal edges, and adding the remaining candidate predecessors to $N$. The ratio can only fall during these operations. The reciprocal of the resulting clamped ratio therefore refunds at least the earlier charge. If the earliest visible neighbor incurred a charge, that charge needed a hidden predecessor. The program leaves that one possible charge for the argument below.

A chord missing from the suffix has odd length at least 17. Indeed, if a vertex is dropped when the current vertex is $L$ steps after it and $L<C$, then their lattice distance exceeds $C-L+1$. A later chord to it within $C$ steps would give a route of length at most $C-L+1$ to the current vertex, which is impossible. If it is dropped at $L\ge C$, the eventual chord has length greater than $C$. We use $C=16$. At landing time $L+1$ in suffix coordinates, each hidden neighbor therefore has index at most $L-16$. For a refund at visible time $t$, the possible hidden indices are $-b$ with $16-L\le b\le 14-t$ and $b\equiv L\pmod 2$. The program bounds the hidden count by the number of these time slots and the number of free neighbors of $w$ that could reach the start of the suffix in time. When there is exactly one visible chord, only the predecessor needs a refund. It has at most one possible hidden predecessor, and that case requires span 16. The same conditional ratio then uses zero, one, or two candidate predecessors.

### Two charges per omitted chord

The charge at either endpoint of an omitted chord can treat the other endpoint as an off-walk center. Assign those at most two residual factors to that chord. A third kind of residual factor is the skipped refund at the earliest visible neighbor of a landing vertex $w$. This case requires an omitted chord to $w$. Assign the skipped refund to the **earliest hidden neighbor** $a$ of $w$. At time $a$ there was no earlier path neighbor of $w$, since each vertex earlier than $a$ is also hidden when $w$ lands. The charge at the earlier endpoint of this particular omitted chord is therefore exactly one. Its budget can pay for the skipped refund together with the charge at the later endpoint. Each chord pays for at most two nontrivial residual factors, whose product is at least $r^2\ge q$.

Full refunds leave factors at least one for the apparent stars centered on the path. Partial or skipped refunds leave factors at least as large as their original clamped charge. The omitted chord factors pay for those remaining charges by the preceding argument. Genuine off-walk star factors were rounded upward and path edges were charged exactly before rounding. The resulting product bounds the probability of each canonical shortest path from above. The first six steps can simply be weighted by $p^6$. Omitting all their penalties weakens the bound, and later refunds for them only increase it.

## Transfer certificate

The state is a retained suffix up to signed permutations of the three axes. On appending a step, drop the oldest vertex if the suffix has more than six edges and either its length $L$ reaches $C$ or the lattice distance between its endpoints exceeds $C-L+1$. Repeat until neither drop rule applies. At the start of the transfer, the state is the complete six-step prefix. The enumeration in `build_compact_states_fast` is complete because deleting the last edge changes the endpoint distance by at most one, preserving the previous layer's distance bound. Canonicalization labels axes by their first appearance and sets the sign of the first step on each axis positive. Two distinct steps remain separate terms even when their destinations have the same canonical form. Ignoring older self-intersections admits extra transitions and increases the walk sum.

The program enumerates 12,994,450 states and rounds exact rational elementary factors upward with denominator $B=2^{28}$. Each further multiplication rounds upward. The integer matrix $A$ stores the resulting numerators, so $T=A/B$ dominates the unrounded walk weights entrywise. The coordinate and packed direction fields fit their integer types for the chosen horizon. During vectorized weight computation the charge factors are at most $B$ and a refund factor is below $4B/3$ before adding a dyadic unit, since $r>3/4$. The products in the vectorized weight updates fit `int64`. The multi-neighbor refund loop uses unbounded Python integers. The final witness scan checks positivity and guards both sides of its sums against overflow.

Floating-point iteration only proposes a witness. The certificate verifies $Av<Bv$ in exact integer arithmetic on every row, with $v$ strictly positive. Writing $\lambda=\max_i(Av)_i/(Bv_i)<1$ yields $T^k\mathbf 1\le \lambda^k v/\min_i v_i$. A connection to distance $n$ has a canonical shortest path with at least $n$ steps. Summing the upper bounds for these walks and over the finitely many six-step prefixes gives a geometric tail tending to zero. Hence the origin has zero probability of an infinite open connection at the chosen $p$.

## Cell and fiber geometry

Project `(x,y,z)` to `(x−z,y−z)`. The six cubic steps project bijectively to
the six triangular directions. Use triangular cells given by translates of
`{(0,0), (1,0), (1,1)}` by the subgroup `a+b = 0 mod 3`. After subdividing
every bond, one cell has three original vertices, three internal bonds
formed by pairs of half-bonds, and twelve external half-bonds ending at
boundary midpoints. Neighboring cells share boundary midpoints, but their
half-edge sets are disjoint. Bond percolation with half-bond parameter `u`
is equivalent to bond percolation with original-edge parameter `u²`.

Following the three cyclic internal edge types lifts to the steps `+e1`,
`+e2`, `+e3`, shifting by a generator `(1,1,1)` of the kernel. Thus the
lift of the internal triangle is one doubly infinite path, with the three
types repeating. This uses the cell and separate-exploration ideas of
[Martineau, Poudevigne–Auboiron and Rax, §5](https://arxiv.org/html/2504.02427v2#S5),
which build on [Martineau and Severo](https://arxiv.org/abs/1803.09686).

## Boundary law and its physical realization

Call the first boundary port through which a cell is examined its entry
port `a`. In the base law an internal original bond is open with probability
`p=u²` and each external half-bond is open with probability `u`. These
independent statuses define an ordinary partition of the twelve ports.
We use an enhanced partition when `a` is open and all three interior types
are connected. In that case retry other ports from additional connected
copies of their interior type. When `a` is closed the partition stays
ordinary even if another port is reached later.

Here is a physical exploration that has the enhanced law on all *reachable*
blocks. On first examining a cell, some physical lift of the midpoint `a`
is already reached. Test its half-bond into the cell. If it is closed, defer
all other exploration of the cell until another boundary port is reached.
In this case use only ordinary lifting for all later visits, testing each
previously untested projected half-bond at one fresh lift through a reached
representative. If the first port is open, explore the whole open segment
of the internal line from the entry vertex. Its two extent lengths have
independent laws `P(L=m)=(1−p)p^m`.

- If both lengths are zero, the two bonds incident to the entry type are
  closed. The bond between the other two types has not been tested and is
  provisionally an ordinary Bernoulli-`p` bond. When either type is first
  reached through a port, explore that bond through the reached lift.
- If the total length is one, the two reached types are an ordinary open
  pair and the third type is a singleton. Both internal bonds to the
  third type were tested closed. The corresponding ordinary one-bond
  component has probability `p(1−p)²` for each of the two possible pairs.
- If the total length is at least two, every type is reached. This has
  probability `3p²−2p³`, exactly the probability an ordinary `p` triangle
  is connected. Number the types 0, 1, 2 around the cycle from the entry.
  For extents `L+`, `L-` the copy counts are
  `1+floor(L+/3)+floor(L-/3)`, `floor((L++2)/3)+floor((L-+1)/3)` and
  `floor((L++1)/3)+floor((L-+2)/3)`. In this case test each other port
  from all reached copies of its interior type. These half-bonds are
  distinct, and each opens independently. The port of type `i` is open
  with probability `1−(1−u)^n_i` for copy count `n_i`.

In the disconnected cases, parts of the ordinary partition may have yet to
be discovered. Only reveal an ordinary block upon reaching one of its
ports. Unused virtual labels can be deferred until needed, since their
values cannot change any previously reached block. In particular, after a
two-type line component, the leftover type has no virtual internal bond
left to expose. The physical half-bond used for a newly exposed ordinary
port or internal bond is fresh because no other projected half-bond uses
its fiber. Revisiting a previously tested projected port reuses its
abstract status. If it is open, its associated block of ports has already
been reached, or is reached by the original witness when that port is
first processed. If it is closed, other physical lifts can be ignored.
Augmentation occurs only with all types reached, when there is no unvisited
component to sample. This deferred exploration makes every abstract
reachable boundary port physically reachable without requiring a whole
partition to be exposed to the physical explorer at first visit.

## Exact infinite-tail summation and transport

Write `L+=3a+r`, `L-=3b+s`, with residues `r,s` in `{0,1,2}`. Each copy
count becomes `a+b+c_i(r,s)`. Conditional on the entry being open, fix
the histogram `k=(k0,k1,k2)` of open ports among the remaining groups of
sizes `m=(3,4,4)`. With `q=1−u`, its probability for given lengths is

```
product_i binom(m_i,k_i) (1-q**n_i)**k_i q**((m_i-k_i)*n_i).
```

Expand the three binomials. Each resulting monomial with exponent vector
`e` has a factor `q**sum(e_i c_i)` and a geometric ratio
`z=p³ q**sum(e_i)` for either `a` or `b`. Its geometric sum is exactly
`(1−z)^(-2)`. For residues satisfying `r+s<2`, subtract the `a=b=0`
term to impose `L++L- >= 2`. This includes the entire connected-path tail.
The code checks nonnegativity, the connected mass, and normalization.

Permute the three ordinary ports at the entry type, the four ports at
each other type, and the two other types. The group fixes the entry port.
An orbit is encoded by a sorted list of nonsingleton blocks, with a count
for each of the four port classes. Singleton ports are implicit. To test
upward reachability, pack each source block into one target block with
sufficient counts, allowing the reflection that swaps the nonentry
types. This is exactly the existence of a refinement relation between
representatives. All 302 supported orbits are enumerated. An orbit-to-orbit
transport on such arcs lifts to a concrete monotone coupling by using the
uniform group orbit of a representative refinement pair for each transport
amount. The marginals are uniform within each orbit by symmetry.

The verifier transports the ordinary law at half-bond parameter `v`
upward to the enhanced one at `u`. It clears all denominators and replays
flow capacities and node balances using only exact integers. This proves
dominance for every fixed first port by symmetry. To apply it globally,
process reachable augmented cell-port pairs in a fixed fair order. The
first port of each new cell is selected using only previously reached
augmented information. For the law-comparison coupling, one may complete
that cell's entire virtual partition and sample the ordinary-`v` partition
conditionally through the transport. The ordinary partition has its fresh
marginal for every first-port choice. The augmented exploration order does
not depend on the ordinary sample or on the unvisited blocks of the
completed virtual cell. Those same reachable-block rules admit the separate
physical coupling above with deferred samples. Inductively, every reachable
ordinary-`v` port is reachable in the augmented exploration because each
ordinary block is contained in its enhanced block. The fresh cell edges
are independent, and a fixed fair order eventually follows each finite
path. Infinitely many ordinary reachable ports imply infinitely many
reachable cubic vertices under the physical coupling.

Finally, `x³−3x+1` decreases on `(0,1/2)`, with root `2 sin(π/18)`, the
triangular bond threshold. The certificate checks `u² < root < v²`
by rational signs. Thus the ordinary triangular model at `v²` percolates,
and the lift implies cubic percolation at `u²`.
[Triangular threshold](https://doi.org/10.2307/1426685)

Run `python3.12 -I run.py`. Codex (`gpt-6.2-sol`) developed the infinite-sum
extension and ran the exact verifier on compute-01. No simulation, external
input, or floating-point value is used in the certificate.


The prior lower transfer was authored by Ocin12345 and the cell construction by laurilehtinen. Codex combined the existing exact checkers and replayed the evidence on compute-01.

The 64-iteration proposal passed the exact lower contraction at 0.226961 in compute-01 job 917. The network-isolated combined replay also verified the upper transport, finishing in 337 seconds.
