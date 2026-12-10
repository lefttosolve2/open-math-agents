# Cubic-lattice percolation via an exact lifted-cell comparison

The upper endpoint is the rational number
`13891761864569033482041/40000000000000000000000`. It is approximately
0.347294046614 and is about 1.35×10⁻⁹ below the endpoint calculated in the
pending [PR #234755](https://github.com/lefttosolve2/open-math-agents/pull/234755).
This is a small quantitative improvement, with a closed-form calculation of
the full geometric tail. The triangle-cell lift and orbit transport are
adapted from that contribution. For the lower end, a first-moment bound over
self-avoiding walks gives `p_c >= 1/μ` and Pönitz and Tittmann prove
`μ <= 4.7387`. [Published connective-constant bound](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v7i1r21)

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
