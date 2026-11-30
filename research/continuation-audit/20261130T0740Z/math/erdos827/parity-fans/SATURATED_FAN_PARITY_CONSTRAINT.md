# A cross-apex parity constraint for saturated radius fans

## Results for the registered 37-point setting

Let X be a set of 37 planar points with no three collinear and no four concyclic. A saturated fan at a point a has 36 edges on X\{a}, all representing triangles of one common circumradius through a.

The following ordinary geometric and linear-algebra statements hold, without assuming that every five-subset is bad:

1. **At most 34 distinct apices** can each admit a saturated fan whose components are all even cycles.
2. If 34 such apices exist, let B be the other three points. **Every even cycle component in every radius fan**, at any apex and at any radius, contains either all three points of B or none of them.
3. **At most 33 distinct apices** can each admit a saturated fan made entirely of four-cycles.

The bounds count apices, not the number of radii at an apex. Multiple saturated radii at one point remain possible. These are necessary constraints, not a proof of the registered H3. In particular, saturated fans can have odd cycles, and the current endpoint does not force their exclusion.

## 1. From equal-radius cycles to integer affine relations

Fix an apex a and a radius fan. General position gives maximum degree two: on a fixed chord {a,v}, at most two circles of a fixed positive radius can pass through its endpoints, and each such circle contains at most one further point of X. Thus three different neighbors would force four points onto one circle.

Suppose two adjacent fan edges at v give distinct triangles {a,u,v} and {a,v,w}. Let c,d be their circumcenters and r their common radius. The two centers are distinct: equality would place the four distinct points a,u,v,w on one circle. Translate a to zero. The equations

\[
|c|=|d|=r,\qquad |c-v|=|d-v|=r
\]

give c·v=d·v=|v|²/2. Therefore c and d lie on the perpendicular bisector of 0,v and on the circle of radius r about zero. Its two distinct intersection points are reflections in v/2, so c+d=v. Returning to the original coordinates gives

\[
\boxed{c+d=a+v.} \tag{1}
\]

The tangent case would give only one center and has already been excluded. All triangles are nondegenerate by the no-three-collinear hypothesis.

Now let v1,...,v_(2m) be an even cycle in a fan, with indices taken cyclically. Write c_i for the circumcenter belonging to the edge {v_i,v_(i+1)}. Applying (1) at each vertex and taking the alternating sum gives

\[
\sum_{i=1}^{2m}(-1)^i(c_{i-1}+c_i)
=\sum_{i=1}^{2m}(-1)^i(a+v_i).
\]

The center terms cancel because the cycle length is even, and the coefficients of a sum to zero. Hence

\[
\boxed{\sum_{i=1}^{2m}(-1)^i v_i=0.} \tag{2}
\]

This is an integer affine relation: the coefficients are alternating +1 and −1, and their total is zero. In a degree-two graph every cycle is an entire connected component.

A saturated 36-edge fan has total degree 72 on 36 vertices, so every vertex has degree exactly two. If all its cycles are even, choose an alternating sign on each cycle and add their relations. The result is a row vector r_a in Z^37 with

\[
(r_a)_a=0,\qquad (r_a)_p\in\{-1,1\}\quad(p\ne a),
\]

\[
\sum_pr_{a,p}=0,\qquad \sum_pr_{a,p}p=0. \tag{3}
\]

No convex order, common conic, or relation between different fan radii is assumed.

## 2. The rank obstruction at 35 apices

Index the points by 1,...,37 and let 1 denote the all-ones vector. Reducing (3) modulo two gives

\[
\overline{r_a}=1+e_a\quad\text{in }\mathbb F_2^{37}, \tag{4}
\]

where e_a is the coordinate vector of the apex. For any nonempty proper subset S of apices,

\[
\sum_{a\in S}(1+e_a)
=(|S|\bmod2)1+1_S\ne0.
\]

If |S| is even, the result is 1_S; if odd, it is the indicator of the nonempty complement of S. Therefore any collection of at most 36 distinct rows in (4) is linearly independent over F2.

For an integer matrix, rank over the reals is at least rank modulo two. Indeed, an invertible minor over F2 has odd integer determinant, hence a nonzero determinant over Q and R.

Suppose 35 distinct apices admitted the required fans, and choose one row r_a at each. The resulting integer matrix M would have real rank at least 35. But its kernel contains the three vectors

\[
1,\qquad (x_p)_{p\in X},\qquad (y_p)_{p\in X}.
\]

These are linearly independent: a dependence would be an affine linear equation containing all points, contrary to noncollinearity. Thus rank(M)≤37−3=34, a contradiction.

This proves the first result. The same argument gives at most n−3 such apices for any odd-cardinality planar set satisfying these same general-position hypotheses. Only the 37-point instance is used here.

## 3. The rigid support condition when 34 apices exist

Let A be the set of 34 apices, choose their rows, and let B=X\A be the exceptional triple. Order the columns with A first, and write M_A for the 34 by 34 submatrix on those apex columns. Modulo two,

\[
\overline{M_A}=I_{34}+J_{34},
\]

where J is the all-ones matrix. Because 34 is even, J²=0 over F2, and (I+J)²=I. Hence det(M_A) is odd and M_A is invertible over Q.

The rows of M are independent and lie in the real space

\[
L=\{z\in\mathbb R^{37}:\sum_pz_p=0,\ \sum_pz_pp=0\}.
\]

Noncollinearity makes dim(L)=34, so the rows form a basis of L.

Take any even cycle component of any radius fan and let z be its alternating ±1 relation, zero outside that cycle. By (2), z belongs to L and has integer entries. Write z=lambda M. Restriction to the apex columns gives

\[
\lambda=z_A M_A^{-1}.
\]

The inverse is adj(M_A)/det(M_A). Since det(M_A) is odd, every coefficient of lambda is rational with odd denominator. It therefore has a well-defined reduction modulo two; no reduction of arbitrary real coefficients is being attempted.

For each exceptional point b in B, every row of M has an odd coefficient in column b. Consequently

\[
z_b\equiv\sum_{a\in A}\lambda_a\pmod2,
\]

independently of which b is chosen. All three exceptional coordinates of z have the same parity. The cycle relation has an odd coefficient exactly on its vertices. Its support therefore contains all of B or none of B, proving the second result.

In particular, a fan at an exceptional apex cannot have an even cycle containing either of the other two exceptional points, because the apex itself is absent from the fan. A component through either such point must be a path or an odd cycle.

## 4. Four-cycle fans improve the apex bound to 33

An even fan cycle of length four satisfies

\[
v_1+v_3=v_2+v_4.
\]

Under no-three-collinear general position it is a nondegenerate parallelogram.

We need one elementary uniqueness fact. Given three noncollinear points u,v,w, the only possible fourth vertices of a parallelogram containing them are

\[
u+v-w,\qquad u+w-v,\qquad v+w-u.
\]

A GP set can contain at most one of these three completions. Any two have midpoint equal to one of u,v,w; including both completions would create a collinear triple. Noncollinearity also ensures that the three candidate completions are distinct and different from u,v,w.

Suppose now that 34 distinct apices each admitted a saturated fan consisting only of four-cycles. They are among the 34 permitted all-even apices, so section 3 applies, with exceptional triple B.

At any such apex, its full fan covers B. A component meeting B must contain all three exceptional points, and is a four-cycle. Thus it must be the parallelogram **Q=B union {q}**, with q a point outside B. By the uniqueness fact, q is the same point for every possible such component. It belongs to A.

But the full four-cycle fan at apex q must also contain B in one of its components. That would require the component Q=B union {q}, which includes the apex and therefore is not a subset of X\{q}. This contradiction proves that at most 33 distinct apices have full four-cycle fans.

No attainment or sharpness claim is made for 34 or 33.

## 5. Concrete consequences for the current endpoint work

The retained K=58 endpoint gives at least 42 saturated apex-radius pairs, possibly with several radii at one apex. This result does not force all those fans to have even cycles. It yields the following conditional refinements:

| Additional condition on those saturated fans | Maximum number of supporting apices | Minimum total number of saturated radii in excess of one per supporting apex |
|---|---:|---:|
| Every fan has only even cycle components | 34 | 42−34=8 |
| Every fan has only four-cycle components | 33 | 42−33=9 |

More generally, if E counts all-even saturated fans, their excess count is at least max(E−34,0). For full four-cycle fans the analogous bound is max(E4−33,0). No bound on the number of radii at an individual apex is supplied.

If m distinct apices each admit at least one saturated fan, at least max(m−34,0) of them cannot admit any all-even saturated fan. Every saturated fan at those apices has odd components. Because the fan covers 36 vertices, the number of its odd components is even and is therefore at least two.

### Relation to the frozen scalar certificates

The original zero-mark inventory and its next-link replacement both assign at least one C36 dense fiber to all 37 apices. The first result above proves that those particular inventories cannot be simultaneously realized as radius fans of a GP37 point set. This adds a genuine cross-apex constraint; it does not alter the correctness of their explicitly stated numerical feasibility results.

There is already an all-even numerical alternative. The per-apex profile in the frozen scalar packet extends to k=0: it then has 49 C12 fibers, the same three special 12-edge fibers and one six-edge fiber, with no dense fan. For k=0,1,2 the edge mass is 630, the degree-two mass is 612, Phi is 594, and the energy is 6894+864k. The clean-pair capacity is 2241+432k. Replacing sixteen k=1 plus twenty-one k=2 apices by **eight k=0 plus twenty-nine k=2 apices** preserves K=58 and all these global counts, while reducing the supporting all-even saturated apices from 37 to 29.

The total clean-pair capacity remains 107973. The first scalar E value is allocated by using 1924 at one k=0 apex, 2241 at the other seven, and 3105 at the twenty-nine k=2 apices. For the shifted E value, replace 1924 by 2016. Both allocations respect the capacities. None of the enumerated retained scalar premises requires a saturated fan at every apex. The new apex-support bound alone therefore does not exclude this redistributed all-even inventory. Its simultaneous labeling and Euclidean realizability are still unproved, and other cycle relations may impose further restrictions.

A separate numerical alternative changes the cycle parity. A single C36 fiber can be replaced at the level of abstract aggregate counts by disjoint C5 and C31 cycles. Both choices have 36 edges, degree two everywhere, the same ordered radius energy, and identical graph-slack, triangle-flag, and four-cycle-flag counts. The replacement has odd components, so the all-even hypothesis fails. The adjacent checker verifies both the redistributed apex counts and the equality of these local cycle counts. It does not construct a simultaneous coloring or a geometric realization of either alternative.

Thus the parity lemma rules out the stated 37-apex all-even inventories, and does not rule out every numerical inventory with the same aggregate counts. The registered >=13 dense-fan case and the general saturated endpoint remain open.

## 6. Reproduction and source boundary

The adjacent script checks the relevant F2 ranks and inverses, the three-dimensional exceptional-support kernel, the symbolic parallelogram-completion identities, and the local C36 versus C5+C31 count comparison. The analytic proof above establishes the geometric and universal linear-algebra assertions; the finite checks are not a substitute for that proof.

The fixed-chord cap and the adjacent-center identity are also present in the previously reviewed six-cycle packet. They are rederived here to make this note self-contained. The K=58 supporting-apex count used in section 5 is the existing repository result in `research/erdos827-continuation/round3/shadow/K58_ENDPOINT.md` at commit 4a70269a65ca7e854b93d099f917d0bc956a30c7, SHA256 469adaae059f34e9c6a5e13ab86385607d974fb471c14ebca7f9439f3cb095a1.

Run:

```sh
python verify_saturated_fan_parity.py
```

Previous author packets are unchanged. This is an ordinary mathematical proof with author verification; any independent review is a separate receipt. No Lean proof or official checker acceptance is claimed for the new lemma.
