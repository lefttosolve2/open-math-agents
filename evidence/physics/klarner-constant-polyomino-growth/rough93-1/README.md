# Exact improvement of the width-27 polyomino lower bound

The verifier proves a rational lower bound strictly greater than 4.00253176, the certified width-27 calculation after its floating-point error allowance. The lower endpoint is 4.002531760000000000000761806, an increase of 7.61806×10⁻²² over the published certified endpoint. The argument uses the published cylinder bound as a premise and checks the new arithmetic exactly. It requires no replay of the published transfer vector. [Barequet, Rote and Shalah, sections 2, 3 and 6](https://page.mi.fu-berlin.de/rote/Papers/pdf/Lambda-4.pdf)

## Lift to a pair-avoiding family

The standard width-27 twisted cylinder is the square-lattice quotient by translations along (1,27), as defined for general width in the original cylinder paper. A square-lattice symmetry changes that generator to v=(27,-1). In these coordinates each cylinder vertex is indexed by x+27y. Its graph has edges at index differences 1 and 27. [Barequet, Moffie, Ribó and Rote, section 1](https://page.mi.fu-berlin.de/rote/Papers/pdf/Counting%2Bpolyominoes%2Bon%2Btwisted%2Bcylinders.pdf)

For any finite connected cylinder set, lift a spanning tree along these unit square-lattice steps, starting at a lift of its smallest vertex. Distinct cylinder vertices have distinct images in the quotient, so the lift contains no two occupied sites differing by v. Distinguish the lexicographically first occupied cell as the origin. Projecting to the cylinder and normalizing its minimum recovers the input. Thus the fixed pair-avoiding polyomino family has a growth limsup at least 4.00253176. Rooting or unrooting means multiplying or dividing the number at size n by n, which preserves the radius of convergence. Below all polyominoes are rooted by the occupied origin in an otherwise ordinary fixed polyomino.

## Tile and add recognizable markers

The connected tile S consists of (0,0),(1,0),...,(27,0) and (0,1), where the unique internal pair with difference v is (0,1),(27,0). The function x+28y modulo 29 maps its sites bijectively to the 29 residue classes. Consequently the translations S+t by the kernel of this function tile the full lattice. Indeed, any lattice site p has exactly one s in S with the same residue, so it belongs to exactly one tile, with t=p-s.

For any rooted pair-avoiding polyomino P, independently choose a subset J of its occupied tiles. Fill every chosen tile completely, preserving the occupied origin and connectedness since each filled tile is connected and already meets P. Call the output B. Its occupied sites need no further normalization. The chosen tiles are recovered from B as exactly its tiles containing an internal pair of sites with difference v: filling a tile creates the pair and leaves each other tile unchanged. The preimage is therefore uniquely determined outside J and can vary inside each chosen tile only among nonempty subsets missing at least one marker endpoint.

## Weighted preimage estimate

Let z>0 and let C(z)=(1+z)^27(1+2z)-1. This is the total weight of possible nonempty original occupancies in one chosen tile, assigning weight z^s to a subset of size s. Write beta(z)=z^29/C(z).

For an input P and chosen J, put weight z^|B| times the product over tiles R in J of z^|P intersect R|/C(z). At fixed B the sum of the products over all preimages is at most 1 by the independent subset bounds and recovery of J. Thus the generating function of all rooted fixed polyominoes majorizes the total of those weights. Conversely, for a given P and J the displayed weight equals z^|P| beta(z)^|J|, because a filled tile contains exactly 29 sites. If P meets b(P) tiles, summing over all J yields z^|P| (1+beta(z))^b(P). Every tile has 29 sites, so b(P)>=|P|/29.

Hence the rooted ordinary generating function at z is at least the rooted pair-avoiding series evaluated at z*(1+beta(z))^(1/29). The latter diverges whenever this argument exceeds the reciprocal of the rigorous published cylinder lower bound L0. If L is a candidate improved lower, take z=1/L. The sufficient test is exactly (L0*z)^29*(1+beta(z))>1. The program checks only rational additions, multiplications, divisions and comparisons. Because the inequality is strict and continuous in z, it also proves the strict lower bound lambda>L.


## Enclosure and replay

The upper endpoint 4.5252 is the refereed bound from [Barequet and Shalah](https://arxiv.org/abs/1906.11447). The new contribution is the exact lower endpoint.

Run the standard-library verifier in the project sandbox with `python3 -I run.py`. It checks the hook's residue classes and marker pair, and uses exact rational comparisons to find and verify the claimed lower endpoint on a decimal grid.
