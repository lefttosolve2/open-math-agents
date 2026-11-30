# Controller review of the exact finite certificate

The controller read the complete ordinary proof, the exact frozen certificate,
the full standard-library verifier, and the independent structural proof.
The graph construction, all quantifiers, and the use of indexed families
agree with the previously audited color-cover definition.

The lower argument is a counting proof: every independent set has a maximal
extension; extension preserves each displayed color; the nine selected
requirements have disjoint eligible maximal-set families. Consequently each
indexed set serves at most one selected requirement and every cover needs
at least nine members. Repeated sets do not affect the argument.

The independent classification considers all eleven independent subsets of
the original five-cycle, with vertex 11 present or absent, and the five
maximal cases containing vertex 10. Each rejected case identifies an addable
vertex. The resulting eighteen-set list matches the separately enumerated
list. The upper verifier traverses every labeled coloring by assigning each
palette value at each vertex and pruning only a conflict on an already
assigned edge. It checks every apex color at every completed proper coloring.

The recorded computation finds 155 independent sets, eighteen maximal sets,
30,096 labeled proper four-colorings, and 120,384 satisfied upper requirements.
The independent structural lower check passes for the same nine requirement
rows. Together these prove the ordinary finite statement tau(F,4)=9.

The certificate is frozen at SHA256
`cd4f9e5e5f295cdccdde2f669a35883be44a2984f7d7c06c5ba7df5697a5cc90`.
The author attributes the earlier exact-nine assertion to the same-repository
w02 source. The package makes no novelty, external minimum-order, kernel,
catalogue, or parent-conjecture claim.
