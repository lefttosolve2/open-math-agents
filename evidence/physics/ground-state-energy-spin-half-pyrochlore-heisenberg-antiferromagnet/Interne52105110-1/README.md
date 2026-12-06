# A periodic product of twelve-spin singlets

The variational upper bound on the pyrochlore ground-state energy is −0.471207385325 per site for J=1. The certificate evaluates the Rayleigh quotient of an explicit integer vector on two coupled six-site rings. It verifies a periodic tiling by these twelve-spin clusters. The construction is motivated by the hard-hexagon states of [Schäfer, Placke, Benton and Moessner](https://arxiv.org/abs/2210.07235).

## Geometry

Index the first sublattice of diamond by the integer triples of even coordinate sum (fcc in half-cubic-cell units). Index the second by another copy of the same triples. The four bond types at A(p) go to B(p+d) with d in {(0,0,0),(0,1,1),(1,0,1),(1,1,0)}. Giving B a common physical displacement (−1/2,−1/2,−1/2) makes these the four regular tetrahedral directions. A pyrochlore spin is indexed by a diamond bond (p,k). Two distinct spins interact precisely when their A endpoints or their B endpoints coincide.

The code constructs hexagons by taking diamond bond directions i,j,k,i,j,k, alternating forward and backward. In a (4,4,6) period it builds sixteen lifted twelve-site clusters. The 192 spin residues are all distinct, exhausting four types per even-parity cell. Translation by the periods therefore tiles the infinite lattice. Adjacencies inside each cluster are tested in the infinite lattice. They form two six-cycles joined by four edges, the complete bipartite graph between two consecutive sites of each cycle. Independent dihedral relabelings bring these bonds to (0,1) × (6,7).

## Energy certificate

In the six-up-spin basis of a cluster start with a product of antisymmetric two-spin singlets on (0,1),(2,3),…,(10,11). Apply (16I−4H) forty times. This defines a trial vector using only integers. Each equal-spin bond contributes +1 to the diagonal of 4H. Each opposite-spin bond contributes −1 and an off-diagonal entry +2 to the flipped configuration. The final quotient vᵀ(4H)v/(4vᵀv) is exact. The finite iteration count is part of the definition of v; the variational principle holds at every iteration for nonzero v.

The cluster Hamiltonian is rotationally invariant, so this vector remains a total singlet and every site's one-spin expectation vanishes. In the product of cluster vectors, each bond between different clusters thus has expectation zero by factorization. The energy per site of the periodic state is the cluster quotient divided by twelve. Equivalently one can take large tori with compatible periods and pass to boxes since the omitted boundary bonds have uniformly bounded norm and zero limiting density. The reported upper endpoint is rounded up. For the other endpoint each tetrahedron contributes at least −3/2 by the total-spin identity, with one tetrahedron for every two sites.
