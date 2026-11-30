# A shadow inequality for the geometric family and the exclusion of K through 56

Let X be 37 points in the registered general position, and let D be the actual family of four-sets with two equal triangle circumradii. Write n_Q for the number of bad four-sets through the triple Q, and let d=|D|. Use g=46620−4d, u(n)=(n−5)(n−6)/2, U=Σ_Q u(n_Q), and H from the retained-shadow argument. Let M_j count the five-sets with exactly j bad four-faces and V=3M₂+4M₃+3M₄. The exact identities are g=Σ_Q(6−n_Q) and 5H=2U+V. The ordinary geometric result below is

    23310 ≤ 3g + (85/4)H.                                      (1)

The proof uses the GP fixed-chord cap in addition to identities valid for arbitrary four-set families. Equation (1) implies K≥57 in the no-rainbow branch. This is an ordinary proof, without a kernel certificate.

## 1. Cover the 35-vertex links

For each pair P, take the link L_P on X outside P with edge uv if and only if P∪{u,v} belongs to D. Its vertex x has degree n_(P∪{x}). Sum over all 666 link graphs. Let N count all components isomorphic to K₇. Let T count all induced three-vertex paths as unordered triples in these links. Then

    23310 ≤ 7N + T + 3g + 3 Σ_{Q:n_Q≥7}(n_Q−5).             (2)

To see this, cover the 35·666 link vertices by the K₇ components, all vertices of degree different from six, and the remaining vertices of degree six. The last ones lie in noncomplete components. In any connected noncomplete component on m vertices, its number t of induced three-vertex paths is at least the number of degree-six vertices. Here is a proof.

First t≥m−2. Start with an induced three-vertex path and grow a connected induced vertex set one vertex at a time. If a new vertex is adjacent to every old vertex, it makes a path with the two original nonneighbors. Otherwise its neighbors and nonneighbors in the old connected set contain adjacent vertices of different kinds, producing a path that uses the new vertex. Each addition gives a new path.

When at least two vertices have degree different from six, t≥m−2 is sufficient. Call a degree-six vertex simplicial if its neighbors are pairwise adjacent. A nonsimplicial degree-six vertex is the middle of an induced path, which counts it uniquely by its middle. If all vertices have degree six, any simplicial vertex and its six neighbors would form an entire K₇ component. The noncomplete component therefore has no such vertex. In the case of exactly one other degree, write w for the exceptional vertex. If a simplicial degree-six vertex v exists, its closed neighborhood is a K₇ and must have some additional edge to the rest of the component. Only w can have such an edge, so w belongs to this neighborhood and has degree j>6. The degree sum forces j even, hence j≥8. At least j−6≥2 neighbors z of w lie outside the neighborhood of v. Each v,w,z is an induced path centered at w. A given such path is used by at most its two endpoints, so these paths count all simplicial sixes in addition to the paths centered at nonsimplicial sixes.

Finally, for each n≥0 one has

    [n≠6] ≤ 6−n + [n≥7](n−5).

Each ground triple occurs at three link vertices. This proves (2). The exact path count is T=3M₂+6M₃+6M₄. For a five-set with j bad faces, the three vertices complementary to the anchor must be the omitted labels of two bad faces and one good face, giving choose(j,2)(5−j) possibilities.

## 2. Charge each K₇ component to mixed five-sets

Fix a component W isomorphic to K₇ with anchor P={a,b}, and consider S=P∪W. Among the 126 four-sets on S at most 108 are bad. For each of the 36 chords there are seven possible third vertices. Since a radius occurs at most twice, they support at most three unordered equal-radius triangle pairs. Each bad four-set supports at least one such pair, uniquely determining that four-set. Thus at least 18 four-sets on S are good. All four-sets containing P are bad by definition of W. Write e_A for the number of good four-sets with one anchor point and three points of W, and e_B for the number of good four-sets contained in W. Then e_A+e_B≥18.

For each good U⊆W of size four and each endpoint a of P, test Y={a}∪U. If its four faces containing a are all bad, Y has exactly four bad faces. Call this a witness from the marked component. A good face of type A can prevent at most four tests from being witnesses, because the remaining point must come from the other four points of W. This yields at least 2e_B−4e_A≥36−6e_A witnesses from the marked component.

Across all marked components, the sum of e_A is at most 2M₃+4M₄. A good face {a}∪{i,j,k} in one component identifies the five-set Y=P∪{i,j,k}. All three faces containing P are bad. With three bad faces in Y, P must be the two labels whose deletion gives the two good faces, and there are two choices of a. With four bad faces in Y, P must contain its unique deleted good-face label and one of the other four labels. For each admissible P there is at most one component containing i,j,k and exactly one good face in this latter case.

For a five-set Y counted by M₄ let U be its unique good four-face and a its unique remaining point. Write m(Y) for the total number of marked components that witness Y. Every such component has anchor {a,b}, where b lies outside Y. For a fixed b the component must contain U and so is unique. For each of the six pairs u,v in U the triple Q={a,u,v} already extends to two bad four-faces of Y, using the two other elements of U. Each candidate b gives another, distinct extension because {a,b,u,v} is an edge of its link component. Therefore m(Y)≤n_Q−2 for each of these six Q. Averaging gives

    m(Y) ≤ 4 + (1/6) Σ_{ {u,v}⊂U } (n_{auv}−6)₊.

For a fixed Q, its appearance in these sums determines a distinguished a∈Q and two distinct fourth vertices both extending Q to a bad four-set. There are at most 3·choose(n_Q,2) ways to choose these data. They determine Y. Consequently

    36N ≤ 12M₃+28M₄+(1/2)Σ_Q choose(n_Q,2)(n_Q−6)₊.         (3)

## 3. Combine the charges

In (2) substitute the upper bound for 7N from (3). The five-set terms cost at most 4V, since

    3M₂+6M₃+6M₄ + (7/36)(12M₃+28M₄) ≤ 4(3M₂+4M₃+3M₄).

For 7≤n≤34 the remaining cost per triple divided by u(n) is

    [3(n−5)+(7/72)choose(n,2)(n−6)]/u(n)
         = 6/(n−6)+(7/72)n(n−1)/(n−5).

At n=7 this is 193/24<17/2. For 8≤n≤34, write n(n−1)/(n−5)=n+4+20/(n−5) and bound the ratio by 3+(7/72)(38+20/3)=793/108<17/2. The upper limit is 34 since a fixed triple has just 34 possible fourth points. It follows that

    23310 ≤ 3g + (17/2)U + 4V ≤ 3g + (17/4)(2U+V)
           = 3g + (85/4)H.

## 4. Retain the mixed five-sets and count conics directly

The exact five-set terms in the calculation leading to (1) are 3M₂+(25/3)M₃+(103/9)M₄. The coefficient on U is at most 17/2. In (85/4)H=(17/4)(2U+V), the M₃ coefficient is 17. The M₂ and M₄ coefficients are each 51/4, at least 3 and 103/9 respectively. Thus (1) strengthens to

    23310 ≤ 3g + (85/4)H − (26/3)M₃.                        (4)

For the actual geometric family let x=d₂₂, y=d₄, δ be the ordered chord deficit, F be the packing slack and B=4C be the four-cycle correction. We prove

    B ≤ 48x + M₃/5.                                            (5)

Use the original four-cycle geometry and conic assignment in `../geometry/CONIC_INCIDENCE.md`. An assigned rectangular hyperbola h contains s points of X and p full antipodal pairs about its center. If q rings are assigned to this conic, then q≤choose(p,2), since each ring is determined by its two antipodal pairs. Each such ring supports at most s−4 apices. Over all conics, Σq≤x.

Choose one full pair on h and three further points from distinct magnitude classes on the same conic. In coordinates (t,1/t) the two elements of the full pair have parameters t and −t. Each of the three faces retaining the pair is bad, since exchanging t and −t preserves the circumradius on the common chord. The remaining two faces each contain four distinct magnitudes. The exact shared-coordinate difference formula for squared radii shows that such a four-set can have a tie only if the product of the four squared parameters is one. If it were one, a suitable sign of t would give four signed parameters of product +1, and hence four concyclic points of X. General position excludes this. Thus exactly three faces are bad.

For a fixed full pair, there are choose(s−2,3) triples among the remaining points. Of these exactly (p−1)(s−4) contain both members of another full pair. Consequently the construction produces

    M_h = p[choose(s−2,3)−(p−1)(s−4)]

distinct M₃ five-sets on h. Their two good faces identify the deleted endpoints of the full pair, making the counting within h injective. Two distinct assigned conics meet in at most four points, so their five-set contributions are disjoint and ΣM_h≤M₃.

If s≤16, the contribution to B from h is at most 48q. For s≥17 we claim 5(4s−64)choose(p,2)≤M_h. The case p=0 is immediate. Dividing by p yields the equivalent bound

    (11s−164)(p−1) ≤ choose(s−2,3).

The coefficient is positive and p−1≤(s−2)/2. It therefore suffices to check 3(11s−164)≤(s−3)(s−4), whose slack is (s−20)²+104>0. Thus 4(s−4)q≤48q+M_h/5 on every conic. Summing gives (5).

## 5. Exclude all K through 56

With R=864K−46620, the retained inequalities and exact collision identity give

    2H+F+19δ+226y ≤ R+B−50x,
    g = 1332 + 4x + 2δ + 20y.

Using (5) and F≥0 gives H≤R/2−x−(19/2)δ−113y+M₃/10. Substitute this and the formula for g into (4). The coefficients of x, δ, y, M₃ become 12−85/4, 6−1615/8, 60−9605/4, and 17/8−26/3, respectively. Each is negative, and the counts are nonnegative. It follows that

    23310 ≤ 3996 + (85/8)(864K−46620).

If K≤56, the right-hand side is at most 3996 + (85/8)·1764 = 45477/2 < 23310, a contradiction. Therefore K≥57. This proof uses neither the seven-label case certificate nor any individual cap on the number of points on a rectangular hyperbola. The remaining registered H1 core is open.
