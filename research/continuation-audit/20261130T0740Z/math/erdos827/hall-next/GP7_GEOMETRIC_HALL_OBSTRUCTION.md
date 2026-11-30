# A seven-point geometric obstruction to universal Hall selection

## The result

There is a set X={0,1,2,3,4,5,6} of seven actual Euclidean points in general position with the following properties:

- Every one of its 21 five-point subsets has exactly one unordered pair of equal-radius triangles.
- The configuration has exactly seven unordered equal-radius pairs in total. Every pair shares an edge; none has a five- or six-point union.
- The family of three five-sets {0,1,2,3,4}, {0,1,2,3,5}, {0,1,2,3,6} has only two available resources of the form “unordered equal-radius triangle pair plus a shared apex.”

Consequently **no injective choice of those resources exists**, even though every five-set is bad and the configuration satisfies the genuine geometric general-position assumptions. This disproves the size-independent geometric Hall statement proposed as a possible repair in the earlier [GP10 note](../next-core/ALL_BAD_GP10_AND_SELECTION.md). That note and its certificate remain unchanged: its particular GP10 example does have an injective choice. The construction here is a different configuration.

The result is an obstruction to a proof method. It is not a counterexample to a bound at n≥37, a solution of the registered H3 core, or a claim of Lean acceptance. Any repair using the actual 37-point cardinality, dense-fan hypotheses, or other stronger structural assumptions remains untouched. No novelty or best-lower-bound claim is made.

The six nonrational coordinates are specified as the unique real solution of explicit rational polynomial equations in a small rational box. Existence is proved by exact interval bounds for a contraction map. The decimal numerals below specify rational box centers, not assumed exact solutions. Every arithmetic inequality in the proof is replayed using Python's standard library and rational numbers only.

## 1. Configuration and equations

Fix four points

\[
p_0=(0,0),\quad p_1=(1,0),\quad p_2=(0,1),\quad
p_3=(3/5,-6/5).
\]

The remaining coordinates z=(x₄,y₄,x₅,y₅,x₆,y₆) lie in the closed box B centered at

\[
c=(0.130252802497175,\ 0.633525215631169,\
0.166629215848263,\ 0.209171319077488,\
0.617102403464958,\ -0.442745209185145)
\]

with common coordinate half-width r=10⁻⁹. All six center coordinates are exact rational numbers with denominator 10¹⁵. Let pᵢ=(xᵢ,yᵢ) for i=4,5,6.

For a chord with endpoints a,b, write v=b−a and define

\[
N_{ab}(w)=\lVert w-a\rVert^2-v\mathbin\cdot(w-a),\qquad
D_{ab}(w)=\det(v,w-a).
\]

For four point labels a,b,c,d set

\[
F_{abcd}(z)=N_{p_ap_b}(p_c)D_{p_ap_b}(p_d)
          +N_{p_ap_b}(p_d)D_{p_ap_b}(p_c). \tag{1}
\]

Use the following six equations, in the stated order:

\[
F(z)=(F_{0145},F_{2345},F_{0246},F_{1346},F_{0356},F_{1256})=0. \tag{2}
\]

Each is a polynomial of degree at most three with rational coefficients, since all chord endpoints belong to the fixed rational core. Equations (1)–(2) specify the polynomials without any numerical fitting. The certificate also records the endpoint indices, coordinate order, exact center, and all twelve rational box endpoints.

The seventh required relation, F₀₁₂₃=0, holds for the fixed core identically: N₀₁(p₂)=D₀₁(p₂)=1, while N₀₁(p₃)=6/5 and D₀₁(p₃)=−6/5.

### Why these cubics give equal circumradii

For a noncollinear triple a,b,w, its circumcenter has the form

\[
O=a+v/2+k v^\perp,\qquad
k=\frac{N_{ab}(w)}{2D_{ab}(w)},
\]

where v⊥=(−vᵧ,vₓ). The expression follows by equating the squared distances of O from a and w. Its squared radius is

\[
R^2(abw)=\lVert v\rVert^2(1/4+k^2). \tag{3}
\]

When both signed areas are nonzero, equation F_abcd=0 says k_c=−k_d. Formula (3) therefore gives R(abc)=R(abd). Section 3 certifies that all such area denominators are nonzero throughout B. Thus an actual solution of (2) supplies the intended equal-radius pairs; it is not merely a solution of a squared equation whose geometric meaning is unspecified.

## 2. Exact existence and uniqueness inside the box

Let J(z) be the Jacobian of F, and take the exact rational inverse

\[
A=J(c)^{-1}.
\]

The verifier obtains A by rational Gaussian elimination and checks both AJ(c)=I and J(c)A=I exactly. Every entry of A and J(c) is included as an exact rational number in the JSON certificate. No approximate matrix inverse is used.

For completeness, the derivatives used to enclose J are immediate from (1). With w a varying endpoint,

\[
\nabla N_{ab}(w)=2(w-a)-v,\qquad
\nabla D_{ab}(w)=v^\perp.
\]

For instance, the two derivatives in the c-coordinate block of F_abcd are the entries of

\[
\nabla N_{ab}(p_c)D_{ab}(p_d)+N_{ab}(p_d)v^\perp,
\]

and the d-coordinate block is obtained by interchanging c,d. All other coordinate blocks are zero.

Using ordinary rational interval arithmetic over B, the verifier encloses every entry of J(z) and then every entry of I−AJ(z). It defines q as the largest row sum of the resulting absolute-value upper bounds. It also computes b=‖AF(c)‖∞ exactly. The certified inequalities are

\[
\sup_{z\in B}\lVert I-AJ(z)\rVert_\infty\le q<10^{-6},
\qquad b<10^{-15}. \tag{4}
\]

It follows, with r=10⁻⁹, that

\[
b+qr<2\cdot10^{-15}<r. \tag{5}
\]

All interval endpoints, all six row bounds, the exact values of q and b, and the exact bound b+qr are saved. The displayed powers of ten are strict rational bounds independently checked against those values.

Define T(z)=z−AF(z). By (4), T has Lipschitz constant at most q<1 on the convex box B. For z∈B,

\[
\lVert T(z)-c\rVert_\infty
\le\lVert T(c)-c\rVert_\infty+q\lVert z-c\rVert_\infty
\le b+qr<r.
\]

Thus T maps B into itself. Starting from c, its iterates stay in B and successive differences decrease geometrically by a factor at most q. They therefore form a Cauchy sequence whose limit z* belongs to the closed box B. Continuity gives T(z*)=z*. Because A is invertible, F(z*)=0. If two fixed points existed, their distance would be at most q times itself, forcing equality. This proves the required existence and uniqueness, using the contraction theorem with all of its numerical hypotheses certified exactly.

We define p₄,p₅,p₆ to be the coordinate pairs of this z*. This is an exact definition of the configuration.

## 3. General position and exclusion of all other equalities

The script next checks interval quantities over the entire box B, so the bounds apply to the actual point z* without needing to approximate it further.

For each of the 35 triples, it computes the signed doubled area

\[
\Delta_{ijk}=\det(p_j-p_i,p_k-p_i).
\]

Each interval lies strictly on one side of zero, with absolute-value lower bound greater than 1/100. In particular every triangle is noncollinear and all seven points are distinct.

For each of the 35 four-sets, it computes the determinant of the rows

\[
(x_i,y_i,x_i^2+y_i^2,1).
\]

Again every interval avoids zero, with absolute-value lower bound greater than 1/100. Concyclic points would give zero in this determinant, so no four points are concyclic. These are the actual general-position conditions, not proxies checked only at the rational center.

For every triangle the squared radius is enclosed using

\[
R^2(ijk)=
\frac{\lVert p_i-p_j\rVert^2\lVert p_i-p_k\rVert^2
      \lVert p_j-p_k\rVert^2}{4\Delta_{ijk}^2}. \tag{6}
\]

The interval denominators are strictly positive. There are 595 unordered pairs of triangles. The seven prescribed pairs have already been proved equal by (1)–(3). For each of the other 588 pairs, the two squared-radius intervals are disjoint. The minimum certified gap exceeds 1/1000.

Consequently there are **exactly** the seven equal-radius pairs listed below, and no others. The 14 triangles appearing in them are all different. The other 21 triangles have individual radii, giving 28 distinct radii among the 35 triangles.

| Equal-radius triangles | Common edge | Four-point union | Complement of that union |
|---|---|---|---|
| 012 and 013 | 01 | 0123 | 456 |
| 014 and 015 | 01 | 0145 | 236 |
| 234 and 235 | 23 | 2345 | 016 |
| 024 and 026 | 02 | 0246 | 135 |
| 134 and 136 | 13 | 1346 | 025 |
| 035 and 036 | 03 | 0356 | 124 |
| 125 and 126 | 12 | 1256 | 034 |

Here a string such as 012 denotes the set of labels {0,1,2}, not a numerical coordinate.

## 4. Every five-set is bad, and Hall fails

The seven triples in the last table column form a Fano plane on the label set: every unordered pair of labels belongs to exactly one of them. This finite assertion is checked for all 21 label pairs and can also be read directly from the table.

A four-set Q lies in a five-set Y exactly when the complement triple X\Q contains the complement pair X\Y. The Fano property therefore says that each five-set contains exactly one of the seven four-point unions in the table. Since the table lists all radius collisions, every five-set has exactly one equal-radius pair. All 21 witnesses are recorded explicitly in the certificate.

Let N_j count unordered equal-radius triangle pairs with j-point union, and let E₁ count ordered equal-radius pairs with a chosen common vertex. We have

\[
(N_4,N_5,N_6)=(7,0,0),\qquad
E_1=4N_4+2N_5=28.
\]

A resource consists of an unordered equal-radius triangle pair together with one shared apex. The whole configuration has only 2N₄+N₅=14 resources for 21 five-sets, so an injection is impossible.

There is also a smaller, explicit Hall obstruction. Take

\[
\mathcal F=\{01234,01235,01236\}.
\]

Each of its members has just the collision {012,013}. The only possible shared apices are 0 and 1. Hence

\[
|\mathcal F|=3>2=|\Gamma(\mathcal F)|.
\]

This disproves the universal Hall claim even for a subfamily of three five-sets. It also disproves the weaker general inequality E₁≥2·choose(n,5) under the assumptions “general position and every five-set bad”: here E₁=28<42. This does not contradict the corrected identity Σq(Y)=(n−4)N₄+N₅, which gives Σq(Y)=3·7=21 exactly.

## 5. What remains open for the registered target

The earlier GP10 packet established that an arbitrary selection can repeat partners even when every five-set is bad; it also preserved a successful injective selection for that example. The present certificate settles the broader proposed repair negatively: there need not exist any injective resource choice at all.

That conclusion is confined to a size-independent statement. The actual registered target assumes 37 points and additional retained counting, hull, and dense-fan hypotheses. This seven-point configuration has maximum fan size two. It neither satisfies those hypotheses nor constructs a way to extend itself to 37 points while keeping every five-set bad. A proof at 37 must use some stronger property than universal injective selection under general position and all-five-bad alone.

The frozen [GP10 note](../next-core/ALL_BAD_GP10_AND_SELECTION.md), section 6, explains why a universal Hall statement would have implied n₅≤35 and compares it with the accepted weighted-link reduction, which selects proper-intersection witnesses only for five-sets with no bad four-subset. Every five-set here contains a bad four-subset, so none contradicts that restricted selection lemma. The existing ordinary K≥58 progress remains unchanged.

## 6. Reproduction and verification status

Run from this directory:

```sh
python certify_gp7_hall_obstruction.py
```

It uses only `fractions`, `dataclasses`, `itertools`, `json`, and `pathlib` from the Python standard library. It writes `GP7_HALL_OBSTRUCTION_CERTIFICATE.json` deterministically, preserving all rational endpoints and matrix bounds needed to replay the argument. It does not call a numerical solver, SymPy, a network service, or a proof assistant.

The earlier file `explore_fano_realization.py` was a numerical search used only to obtain a candidate center. It is not an input to the verifier or a part of the exact proof. The existence argument rests solely on the rational contraction certificate and the mathematical deductions above. No result from that numerical search is assumed true in the certified computation.

This is an ordinary computer-assisted proof with a complete exact arithmetic replay. Independent review, when completed, should bind the final note, script, and JSON hashes in a separate receipt. Lean/kernel acceptance would require a different formalization and is not claimed.
