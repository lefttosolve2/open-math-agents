# A full five-cycle fan need not have rainbow completion points

## Exact result and scope

There is a six-point set in general position with a full unit-radius five-cycle fan at one apex, every five-point subset bad, and no monochromatic four-point subset. Thus the candidate shortcut “a fan five-cycle forces its five completion points to be rainbow” is false, even under the assumption that every five-set is bad and the triangle-component marked count W is zero.

This is a test of that specific size-independent shortcut. It does not concern a 13-edge fan or the full 37-point H3 hypotheses. It is not a counterexample to the sought 37-point theorem, a new best lower bound, or a Lean/kernel result. The preceding reviewed six-cycle and four-cycle compatibility lemmas are unchanged.

## 1. Exact coordinates

Let α be the unique real root of

\[
f(t)=49077t^3-112135t^2+193364t-78127.
\]

The exact isolating interval is

\[
0.528588213195958<\alpha<0.528588213195959. \tag{1}
\]

These endpoints are rational numbers, not tolerances. Exact evaluation gives f at the left endpoint negative and f at the right endpoint positive. Moreover

\[
f'(t)=147231t^2-224270t+193364
\]

has positive leading coefficient and negative discriminant, so it is everywhere positive. The intermediate value theorem and strict monotonicity give existence and uniqueness of α.

Define the rational unit-circle parametrization

\[
u(q)=\left(\frac{1-q^2}{1+q^2},\frac{2q}{1+q^2}\right),
\]

and take q₀=0, q₁=1/5, q₂=7/10, q₃=3/2, q₄=α. Put cᵢ=u(qᵢ), with indices modulo five. The six points are

\[
p_0=(0,0),\qquad p_{i+1}=v_i=c_{i-1}+c_i\quad(0\le i<5). \tag{2}
\]

All coordinates are exact rational functions of α. The certificate records their polynomial numerators over the common positive denominator D=1+α².

## 2. The full five-cycle fan

Each cᵢ has norm one. The distances from cᵢ to the three points 0,vᵢ,vᵢ₊₁ are all one, since

\[
v_i-c_i=c_{i-1},\qquad v_{i+1}-c_i=c_{i+1}.
\]

The corresponding triangle is noncollinear by section 4. Its circumcenter is therefore cᵢ and its circumradius is exactly one. The five fan edges are

\[
12,23,34,45,51
\]

on completion labels 1,…,5. In general position each radius fan has maximum degree two. Every completion point already has its two cycle edges, so the unit-radius fan has exactly these five edges. It is a full C₅ on all five completion vertices.

## 3. An additional exact collision among the completion points

For an arbitrary chord ab and a point w write

\[
N_{ab}(w)=|w-a|^2-(b-a)\cdot(w-a),\qquad
D_{ab}(w)=\det(b-a,w-a).
\]

The signed circumcenter offset for triangle abw is N_ab(w)/(2D_ab(w)). Thus, when the two areas are nonzero, the equation

\[
N_{ab}(c)D_{ab}(d)+N_{ab}(d)D_{ab}(c)=0
\]

means the offsets are negatives and gives equal circumradii for abc and abd.

For a=p₁,b=p₂,c=p₃,d=p₄ in (2), direct rational polynomial expansion gives the identity

\[
N_{12}(p_3)D_{12}(p_4)+N_{12}(p_4)D_{12}(p_3)
=\frac{112(5\alpha-1)f(\alpha)}{3751969(1+\alpha^2)^2}=0. \tag{3}
\]

The script verifies this as a polynomial identity before substituting f(α)=0. Nonzero areas then give R(123)=R(124).

The five-set {1,2,3,4,5} is consequently bad. Every five-set containing p₀ includes four of the five completion vertices. Their induced subgraph in the unit C₅ is a path of three edges, so that five-set contains at least three triangles of unit circumradius. Hence all six five-sets are bad.

## 4. Rational general-position and radius certificate

All remaining checks use exact polynomial bounds over interval (1). For a rational polynomial p(t), the verifier expands at the rational midpoint c of the interval. If r is its half-width, it uses

\[
p(c)-\sum_{k\ge1}|a_k|r^k
\le p(t)\le
p(c)+\sum_{k\ge1}|a_k|r^k,
\qquad p(c+h)=\sum_k a_kh^k.
\]

Every coefficient and endpoint is a rational number. This bound does not assume a decimal approximation to the root is exact.

For all 20 triples the signed doubled-area interval avoids zero; the certified absolute lower bounds exceed 1/100. For all 15 four-sets the determinant with rows (x,y,x²+y²,1) also avoids zero, with absolute lower bounds exceeding 1/100. Therefore the points are distinct, no three are collinear, and no four are concyclic. All coordinate, area, and cyclic-determinant polynomials and their rational bounds are preserved.

For all 20 triangles the squared circumradius is bounded by the exact side-length and area formula. The only equalities are the ten unordered pairs among the five unit-fan triangles and the additional pair {123,124}. All other 179 unordered pairs have disjoint squared-radius intervals. This gives

\[
(N_4,N_5,N_6)=(6,5,0),\qquad E_1=4N_4+2N_5=34.
\]

Every four-set has two triangular faces whose radius intervals are disjoint. Hence no four-set is monochromatic. The number of triangle components in all fans is therefore zero, and W=0. The six five-set collision counts are 1 for one set, 3 for four sets, and 4 for one set. All six complete witness lists are recorded.

## 5. Reproduction

```sh
python certify_gp6_c5.py
```

The verifier uses only the Python standard library and `Fraction` arithmetic. It performs no numerical root-finding and imports no earlier proof code. Its output is `GP6_C5_CERTIFICATE.json`, containing the root isolation, the exact signed-center factorization, all general-position bounds, all twenty squared-radius intervals, all equal-radius pairs, and every five-set witness.

This establishes an ordinary exact certificate for the local obstruction. Longer-cycle arguments for the actual H3 must use more than the existence of one five-cycle and the assumption that every five-set is bad.
