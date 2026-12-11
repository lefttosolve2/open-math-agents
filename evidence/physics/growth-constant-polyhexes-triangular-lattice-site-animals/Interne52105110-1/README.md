# A 5.68 upper bound for fixed polyhex growth

The calculation bounds the generating function for triangular-lattice site animals at x=25/142. It gives the upper endpoint 142/25. The opposite endpoint 4.80 is taken from the published comparison permitted by the catalogue, [Vöge and Guttmann](https://www.sciencedirect.com/science/article/pii/S0304397503002299). The proof uses a rooted-component decomposition inspired by [Bui's convolutional approach](https://arxiv.org/abs/2511.00461). No finite animal counts are used as input.

## Root components

Use axial coordinates with six cyclic neighbor directions (1,0),(0,1),(−1,1),(−1,0),(0,−1),(1,−1). For a set S of forbidden sites in the ball of graph radius three, F_S(x) sums x raised to the cardinality over nonempty finite connected site sets containing the origin and avoiding S. A translation class can be represented uniquely by rooting at its lexicographically first site. Its (−1,0) neighbor is empty, so it suffices to bound the state with that single forbidden site. Taking a dihedral image preserves this bound.

Remove the origin from a rooted animal. Each remaining connected component contains at least one of the available neighbors. Label the component by its **first** such neighbor in the fixed cyclic list used by the program. The labels form a subset J. Two labels cannot be adjacent since that would join the components. The program enumerates every possible independent subset of the six-cycle of neighbors. Its empty subset describes the singleton animal.

For each label p in J, its component avoids the old forbidden sites, the removed origin, and every available neighbor earlier than p. It must also avoid every other label q and its entire neighborhood: a site adjacent to q would be joined to q in the remaining animal. No exclusion is made for a later, unlabeled neighbor merely because it is unlabeled; it may belong to the component. Recenter these restrictions at p, discard those outside the radius-three ball and apply a dihedral symmetry to obtain the child state. Forgetting exclusions can only increase the count. The ordered collection of child animals recovers the original by undoing their recorded placements and adjoining the parent root. Independent counting in the child states therefore gives

    F_S ≤ x (1 + Σ_{nonempty J} ∏_{p in J} F_child(S,J,p)).

The code constructs the states reached from the initial state. Its twelve integer coordinate maps take the two axial basis directions to consecutive directions in clockwise or counterclockwise order, hence preserve the lattice and the ball. Inside each state any fixed ordering works; the canonical coordinates specify that ordering afresh. Three is the maximum size of an independent subset of a six-cycle.

## Infinite family and integer check

At x=25/142 the verifier seeks nonnegative bounds v_S on a common grid of spacing 10^−8. It rounds each right-hand side upwards. A stationary vector implies the unrounded inequalities hold simultaneously. To see that they bound the full generating functions, induct on the largest allowed animal size. All child components of an animal of size at most n have size at most n−1. Summing the decomposition and using positivity bounds every truncated generating function by v_S; taking the increasing limit bounds the full sums. The root test then gives λ_H ≤ 142/25.

The program pads each product to degree three with factors equal to one, so the common denominator is the cube of the scale before multiplication by x. All arithmetic and the fixed-point test are exact. Failure to find a stationary vector within the iteration limit raises an exception.
