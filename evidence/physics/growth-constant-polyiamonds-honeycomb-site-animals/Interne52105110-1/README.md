# Upper bound 3.42 for the polyiamond growth constant

The program certifies the upper endpoint 171/50 using a finite family of inequalities for rooted honeycomb site animals. The lower endpoint 2.85 is the published bound permitted in the brief, from [Bui, *The number of polyiamonds is supermultiplicative*](https://arxiv.org/abs/2304.10077). The idea of using marked vertices and forbidden sites follows [Bui, *A short proof of an upper bound on the growth constant of polyiamonds*](https://arxiv.org/abs/2510.06806). Here the states remember forbidden sites within four edges and use separation of distinct connected components to exclude neighbors on both sides.

## Counting inequality

Represent the honeycomb as a brick wall with horizontal neighbors in both directions and one vertical neighbor, above at even coordinate sum and below at odd sum. For a finite forbidden set S, let F_S count nonempty connected vertex sets containing the origin and avoiding S, with weight x per vertex. Initially forbid its left neighbor. Every translation class has a representative rooted at a leftmost vertex, ties resolved by height. At odd parity use inversion and, if necessary, horizontal reflection to restore the initial orientation. Up to the two parity choices this rooting is injective, so convergence of F_initial(x) implies the desired growth bound.

Delete the root of an animal, keeping the root forbidden in every child. Each remaining component touches one of its formerly available neighbors. With two such neighbors choose an order a,b. The following cases exhaust all possibilities.

* The empty remainder contributes 1 inside the parentheses below.
* A single component touching a is rooted at a, with no restriction on whether it also contains b.
* A single component missing a must touch b. Root it there and forbid a.
* Two components are uniquely rooted at a and b. The a-component avoids b and all neighbors of b, and conversely. Every edge between these two components would join them after root deletion. Counting their possibilities independently gives an upper bound.

In formulas this gives F_S ≤ x(1+F_a+F_b+F_{a,sep} F_{b,sep}), with the forbidden sets specified above. The factor x restores the deleted vertex. The inverse map on actual decompositions translates the components back to their specified centers and takes their union with the root. When only one neighbor is available the expression is x(1+F_a); when none are available it is x. Both orders in the binary case give valid upper bounds.

The child restriction keeps the inherited forbidden vertices, the removed root, and the extra exclusions of its case. Discarding exclusions beyond graph distance four only enlarges its family. For odd child center c, the coordinate map p ↦ c−p sends its brick-wall neighborhood to that of the even origin. The optional horizontal reflection is another graph symmetry. After these operations every child still excludes its parent. The code constructs exactly the states reachable by these rules.

## Exact certificate and infinite sizes

Set x=50/171. The program finds nonnegative grid values v_S satisfying v_S ≥ x P_S(v), where P_S is the smaller of the two allowed expressions without the outer x (one expression suffices for unary or terminal states). Every calculation is in integers. Dividing by 10⁹ represents the grid values; multiplication uses a common denominator of 10¹⁸. A pass rounds each right side up to the grid. Equality of two successive vectors thus verifies every supersolution inequality. Failure to reach equality raises an error.

To see why this gives convergence, start with animals of size at most zero. If all generating sums through size n−1 are bounded by v, applying the component decomposition bounds the sums through size n by the same v. For each state one may use the order minimizing its expression at v. All terms for that order are nonnegative. Monotone convergence bounds the full infinite generating sum; the root test gives λ ≤ 171/50.
