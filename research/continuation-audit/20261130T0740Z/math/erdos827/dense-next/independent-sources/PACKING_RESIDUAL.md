# Retained shadow slack on the 39-dense-pair boundary

Status: complete ordinary mathematical derivations, with the source dependencies
listed below. This is not a Lean proof, an elaboration result, a kernel
certificate, or an official checker result. The remaining registered H1 and
the parent problem are not proved here. No novelty claim about the known
37-point rainbow-five theorem is made.

The new conclusion is a stronger necessary structure for a hypothetical
general-position, no-rainbow-five configuration of 37 points whose total
number K of dense vertex-radius pairs is exactly 39:

    H >= 11,
    F <= 682,
    delta <= 34,   delta even,
    d4 <= 2,
    158 <= d22 <= 180,
    at most 12 dense radius fibers have size less than 36,
    at least 27 dense radius fibers have size exactly 36,
    every dense radius fiber has size at least 21,
    at least 649 of the 666 chords attain their ordered-collision cap 34.

Here H is the exact slack in the original four-set shadow inequality and F
is the exact slack in the sharp radius-fiber packing inequality. The new
shadow estimate applies to any family of four-subsets of a 37-element set;
its proof does not use geometry or the no-rainbow assumption.

## 1. Dependencies, notation, and exact scope

The baseline ordinary argument is
`../root/THIRTY_NINE_DENSE_PAIRS.md`, SHA256
`b99598e15b85fd78f849b1387a466b1589ec9ec6cb25eafb32a937cec0c9081b`.
The sharp finite-partition lemma and packing identities are in
`../residual/PARTITION.md`, SHA256
`f0491e554f6147e00f907265b54c29895e7f4c63ee9152e4d6113ce82ea54333`.
These frozen files are unchanged. Their underlying original fork source is
[R3 at commit 9022c04362ddea54f83818720ab39cf3251986c7](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean).

Let X consist of 37 planar points, with no three collinear and no four
concyclic, and suppose that X has no five-subset whose ten triangle
circumradii are distinct. A dense vertex-radius pair (a,r) has at least 13
triangles of radius r through a. Every such multiplicity m is at most 36.
The total number of dense pairs is K; multiple dense radii at a vertex are
allowed throughout.

Use the exact original counts:

- D is the family of bad four-subsets, and d=|D|.
- E counts five-subsets containing no member of D.
- A counts ordered, distinct equal-radius triangle pairs sharing a chord.
- x=d22 counts four-subsets with two distinct equal-radius face pairs.
- y=d4 counts four-subsets with all four face radii equal.
- delta=22644-A is the nonnegative chord-collision deficit.
- Phi is the nonnegative retained graph slack from the baseline note.
- N is the total ordered partner count through specified vertices.

The reviewed exact collision identity is

    A = 2d+2x+10y,       A+delta=22644.                    (1)

In particular delta is even. Define the nonnegative integer slacks

    H = E+25d-389277,
    F = 255078+864K-N.                                   (2)

Their nonnegativity follows from the original shadow bound and the reviewed
sharp packing theorem, respectively. The stronger lower bound H>=11 below
is new to this note and is not presumed by any existing Lean source.

## 2. Retaining both slacks in the geometric budgets

The reviewed actual vertex/graph budget and graph estimate are

    2E+4A+Phi <= N+23310+12y,
    Phi >= 21978-2delta-12y-132x.                         (3)

Substitute E=389277-25d+H and N=255078+864K-F in the first
inequality. Then use (1). This gives

    864K >= 24642+F+2H+21delta+50x+238y+Phi.              (4)

Consequently, on writing T=F+2H, the two useful inequalities are

    864K >= 24642+T+21delta+50x+238y,                     (5)
    864K+82x >= 46620+T+19delta+226y.                     (6)

Multiplying (5) by 41 and (6) by 25 cancels x:

    66*864K >= 2175822+66T+1336delta+15408y.              (7)

No previous inequality is asserted to be an equality; H, F, and Phi are
retained explicitly. When K=39, 864K=33696 and the excess on the right of
(7) above its constant is at most 48114.

At K=39, (5)-(6) first imply

    158 <= x <= 181,
    T <= 9054-50x,
    T <= 82x-12924.                                     (8)

The integrality of x sharpens the continuous maximum of these two affine
bounds. If x<=166, the second bound gives T<=688; if x>=167, the
first gives T<=704. Thus

    F+2H = T <= 704.                                    (9)

This argument does not introduce an assumed numerical bound into a
geometric theorem: all quantities in (4)-(9) are the actual source counts.

## 3. An exact shadow-slack identity for arbitrary four-set families

For this section only, D may be any family of four-subsets of a fixed
37-element set. For a triple Q, let n_Q count members of D containing Q.
For a five-set Y, let k_Y count members of D contained in Y. Then

    0 <= n_Q <= 34,       0 <= k_Y <= 5,
    sum_Q n_Q = 4d,      sum_Y k_Y = 33d.                 (10)

There is an exact pair-shadow identity

    sum_Q choose(n_Q,2) = sum_Y choose(k_Y,2).            (11)

Indeed, both sides count unordered pairs of distinct members of D whose
intersection has size three. Such a pair has a unique common triple and a
unique five-element union. Pairs with smaller intersection contribute to
neither side. This is an equality, not an estimated shadow bound.

Define

    u(n) = choose(n,2)+15-5n = (n-5)(n-6)/2,
    v(k) = 5k-2choose(k,2)-5*[k>0],
    U = sum_Q u(n_Q),
    V = sum_Y v(k_Y).                                    (12)

For integral n, u(n)>=0, with equality exactly at n=5 or n=6.
For k=0,1,2,3,4,5, the values of v(k) are respectively

    0, 0, 3, 4, 3, 0.

Thus U,V>=0. Since there are choose(37,3)=7770 triples and
choose(37,5)=435897 five-sets, equations (10)-(11) give

    U = sum_Q choose(n_Q,2)+116550-20d,
    V = 165d-2sum_Y choose(k_Y,2)-5*(435897-E),
    2U+V = 5*(E+25d-389277) = 5H.                        (13)

The original shadow inequality is the immediate consequence H>=0. The
following argument uses the structure forced by small U and V.

## 4. Clean-pair link graphs force degree six

Call a triple exceptional if n_Q is not 5 or 6, and call a five-set mixed
if k_Y is 2, 3, or 4. Let b count exceptional triples and let M count mixed
five-sets. From (12),

    b <= U,       3M <= V.                              (14)

Call a point-pair dirty if it belongs to at least one exceptional triple or
at least one mixed five-set. Let J count dirty pairs. A union bound gives

    J <= 3b+10M <= 3U+10M.                              (15)

Fix a pair P that is not dirty. Form a simple graph L_P on the other 35
points, with edge {s,t} exactly when P union {s,t} belongs to D.

For any vertex s of L_P, its degree equals n_(P union {s}). Because P is
contained in no exceptional triple, every degree is either 5 or 6.

The graph L_P has no induced three-vertex path. If {s,t} and {t,u} were
edges but {s,u} were not, the five-set Y=P union {s,t,u} would contain
at least two members of D and would omit at least one of its five
four-subsets. Thus 2<=k_Y<=4, making Y mixed and P dirty, a contradiction.

A simple graph with no induced three-vertex path is a disjoint union of
cliques: a shortest path between two nonadjacent vertices in one component
would begin with such an induced path. Since every degree of L_P is 5 or
6, its components are K6 or K7. If their numbers are a and b, then

    6a+7b=35.

Reducing modulo six gives b=5 modulo six; since 0<=b<=5, this forces
b=5 and a=0. Therefore L_P is exactly a disjoint union of five K7
components, and every vertex of L_P has degree six.

It follows that every triple Q with n_Q=5 has all three of its pairs dirty.
If Q had a clean pair P, the remaining point of Q would have degree five
in L_P, contradicting the preceding paragraph.

## 5. A quantitative shadow refinement

Let Z count triples with n_Q=5. Each such triple has three dirty pairs,
while each pair is contained in exactly 35 triples. Double counting yields

    3Z <= 35J <= 105U+350M.                              (16)

Put g=46620-4d, viewed as an integer. From (10),

    g = sum_Q (6-n_Q).

For every integral n>=0,

    6-n <= [n=5]+2u(n).                                 (17)

At n=5 and n=6 this is immediate. For n<=4 it follows from
6-n <= (n-5)(n-6); for n>=7 the left side is negative and the right
side is nonnegative. The coefficient two cannot simply be replaced by one:
n=4 has deficit two and u(4)=1.

Summing (17), and then using (14) and (16), gives

    g <= Z+2U,
    9g <= 9Z+18U
       <= 315U+1050M+18U
       <= 333U+350V
       <= 350*(2U+V)
        = 1750H.                                       (18)

We have therefore proved, for every family D of four-subsets of a
37-element set,

    9*(46620-4d) <= 1750*(E+25d-389277).                 (19)

An equivalent subtraction-free form is

    9*46620 <= 36d+1750H,
    H+389277 = E+25d.

This estimate may be weak when d is large, but is useful at the dense-pair
boundary. It requires no geometric classification and no assertion that
the original shadow inequality is attained.

## 6. Consequences at K=39

Return to the actual geometric family. From (1) and x>=158,

    d = 11322-delta/2-x-5y <= 11164,
    46620-4d >= 1964.

Equation (19) therefore gives 1750H>=17676. As H is an integer,

    H >= 11.                                           (20)

Together with (9), this proves

    F <= 682.                                          (21)

The other numerical restrictions also improve:

- Since T>=22, (5) gives 50x<=9032, hence x<=180. The lower
  bound x>=158 remains valid.
- Equation (7) gives 1336delta<=48114-66*22=46662, so delta<=34.
  The collision identity already makes delta even.
- The baseline weighted inequality gives y<=3. If y=3, (5) gives
  x<=166. But (6) then gives T<=82*166-12924-226*3=10,
  contradicting T>=22. Thus y<=2. The same calculation excludes y>3
  directly if the baseline bound is not used.

These restrictions are simultaneous necessary conditions, not evidence of
existence of any configuration attaining them.

## 7. Packing charges for partially saturated dense fibers

At each vertex a write

    Q_a = sum_(thin m) m*(12-m),
    L_a = sum_(dense m) (36-m)*(m+24),
    F_a = Q_a+L_a-36.

The baseline packing proof gives F_a>=0 and F=sum_a F_a. A dense fiber
is partially saturated if 13<=m<=35. Let q_a count such fibers at a, and
let U_partial=sum_a q_a. This U_partial is different from the shadow
quantity U in (12).

We claim the universal bound

    F_a >= 53q_a,       F >= 53U_partial.                (22)

For q_a=0 this is just F_a>=0. Each partial fiber contributes at least
59 to L_a. If q_a>=6, then

    F_a >= 59q_a-36 >= 53q_a.

Suppose 1<=q_a<=5. If any of these fibers has m<=34, its loss is at
least 116, and all other partial fibers have loss at least 59. Hence

    F_a >= 116+59(q_a-1)-36 = 59q_a+21 >= 53q_a.

Otherwise all q_a partial fibers have size 35 and all other dense fibers
have size 36. The remaining thin mass is congruent to 6+q_a modulo 12,
which lies between 7 and 11. The sharp thin partition bound gives

    Q_a >= (6+q_a)(6-q_a)=36-q_a^2,
    F_a >= 59q_a-q_a^2 >= 53q_a.

This proves (22), allowing arbitrarily many dense radii per vertex. The
coefficient 53 is sharp for numerical partitions: six fibers of size 35
and thirty-five fibers of size 12 have total size 630 and F_a=318=53*6.
No geometric realization of that extremal partition is asserted.

At K=39, (21)-(22) imply U_partial<=12, since 53*13=689>682.
Thus at least 39-12=27 dense radius fibers have the maximum size 36.

## 8. Every dense multiplicity is at least 21

Suppose a dense fiber at a has 13<=m<=20. Its loss is at least
864-20*(20-12)=704. If a has any other partial dense fiber, then

    F_a >= 704+59-36 = 727,

contradicting F<=682. Thus all other dense fibers at a have size 36.

The thin mass is then congruent to 630-m modulo 12. Let r be that
remainder. The partition bound gives

    F_a >= 864-m(m-12)+r(12-r)-36.                       (23)

For 13<=m<=18, the right side equals 720+2m(18-m), at least 720.
At m=19 it is 706, and at m=20 it is 688. All exceed 682.
Consequently every dense fiber has m>=21.

Notice why it would be incorrect to use Q_a>=36 by itself here: that
inequality need not hold when dense fibers are partial. The proof uses the
correct thin-mass residue together with the exact dense loss.

## 9. Saturated chords and the meaning of delta

For a fixed chord B there are 35 third vertices. Each radius occurs at
most twice among their triangles. If p_B radius classes have size two and
s_B have size one, then

    2p_B+s_B=35,
    A_B=2p_B,
    34-A_B=s_B-1.

The local deficit is nonnegative and even, and equals zero exactly when
the chord has 17 doubleton radius classes and one singleton class. Summing
over all choose(37,2)=666 chords gives

    delta = sum_B (34-A_B),
    sum_B s_B = 666+delta.

Any unsaturated chord contributes at least two to delta. Since delta<=34,
at most 17 chords are unsaturated, leaving at least 649 saturated chords.

## 10. A limitation of a purely local saturated-fan argument

General position alone does not exclude a fan of size 36 at one apex.
The companion files `SATURATED_FAN_EXAMPLE.json` and
`check_saturated_fan.py` give an explicit rational 37-point example and
an exact-integer verification. The construction chooses 36 rational unit
vectors o_i, sets a=0, and puts b_i=o_(i-1)+o_i cyclically. The triangle
(a,b_i,b_(i+1)) has center o_i and radius one. General position makes the
36 cycle edges an exact saturated fan by the degree cap.

That example has a rainbow five-subset. It is not a counterexample to the
parent theorem or to the no-rainbow hypotheses in this note. Its role is to
exclude the invalid shortcut that one saturated fan already contradicts
general position. Any closure using the 27 saturated pairs must use their
mutual compatibility or the no-rainbow incidence conditions.

## 11. Remaining obstruction and formalization boundary

The new combinatorial lemma (19), the actual-source slacks, and the packing
charge (22) now reduce the K=39 residual substantially. They do not rule
out K=39, and they do not address all K>=40 cases. In particular, a sparse
set of partial fibers and many saturated fans are not shown to be
geometrically incompatible.

The arbitrary-family shadow refinement admits a direct finite interface:
triples, five-sets, their containment counts, a dirty-pair family, and the
induced-path-free clean link graphs. A formal proof would need the exact
pair-shadow double count and the finite graph fact that a 35-vertex graph
with degrees five or six and no induced three-vertex path is five K7
components. These have been proved above in ordinary mathematics; no
existing uncompiled Lean module is asserted to contain them.

The separate source candidate `RetainedSlack.lean` may preserve H and F
without invoking this new lemma. The source and its compiler status must
be reported separately from the present ordinary proof.
