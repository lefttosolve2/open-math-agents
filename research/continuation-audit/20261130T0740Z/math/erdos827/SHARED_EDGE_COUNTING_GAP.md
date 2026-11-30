# Exact shared-edge multiplicity in the Erdős 827 five-set count

## Result and scope

This note proves the exact correction to the elementary five-set counting map and gives an explicit 37-point general-position example where 65 distinct bad five-sets supply only two other equal-radius triangles relative to one fixed triangle and apex. It also derives a valid, weaker 63-point bound from the corrected count alone.

This is an ordinary mathematical proof with reproducible exact integer/rational certificates. It is not a Lean/kernel acceptance, not a counterexample to the 37-point theorem, and not a closure of the registered H3 core. The finite example explicitly contains a rainbow five-set.

Primary source inspected: Martínez and Roldán-Pensado, *Points defining triangles with distinct circumradii*, [arXiv:1402.6276v1](https://arxiv.org/pdf/1402.6276), Section 3, proof of the second part of Theorem 1.2 (PDF page 3). The source first assigns each bad five-set a shared vertex and a pair of triangle-completion pairs. It then treats many five-sets sharing one such pair as giving equally many distinct partner triangles. That distinctness does not follow when the selected triangles share an edge. This note diagnoses that inference in the inspected arXiv version; it does not assert that the theorem is false or make an inference about an uninspected later proof.

The gap itself is already explicitly recorded in the header of the repository's [original R1 reduction](https://github.com/tharunekam/open-math-agents/blob/main/reductions/Erdos827.erdos_827.variants.n_five_le.R1.lean), observed Git blob `b148a6f5eda651dda96e6687c9f37e4ff36b2f66`. This note adds an independently reproducible quantitative example and exact correction; it does not claim to discover that previously recorded issue.

The relevant repository target is `OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1.H3`. Its exact statement remains unchanged. The repo's accepted weighted-link and fan-count leaves retain collision information that the elementary map loses; they cannot be replaced by the uncorrected distinct-partner count.

## 1. Correct local multiplicity

Let X contain n≥5 points in general position (no three collinear and no four concyclic). Write R(T) for the circumradius of a triangle T. Fix an apex a and a two-set B in X minus a. For each other two-set C in X minus a with R(a∪C)=R(a∪B), distinguish:

- s partners with |B∩C|=1;
- t partners with B∩C empty.

For a disjoint partner C, the union a∪B∪C has five elements, so it determines exactly one five-set. For an overlapping partner C, that union has four elements, and there are exactly n−4 ways to add the spare point. Thus the number of incidences `(C,Y)` with a∪B∪C⊆Y and |Y|=5 is exactly

    t + (n−4)s.

If one pair of distinct equal-radius triangles is selected for each bad five-set, and M(a,B) counts those selected five-sets assigned to a for which B is one completion pair, then

    M(a,B) ≤ t + (n−4)s.                                      (1)

The equality for incidences is exact; the inequality for selected five-sets allows different partners to occur in the same five-set.

The fixed-radius fan at a is a graph on n−1 vertices, with an edge bc when R(abc) equals the fixed radius. A vertex has degree at most two: there are at most two circles of the fixed radius through a and b, and each contains at most one additional point of X. Consequently the fan has at most n−1 edges. Each endpoint of B has at most one other incident fan edge, so

    s ≤ 2,            s+t ≤ n−2.

Therefore the general consequence is

    M(a,B) ≤ n−2+(n−5)s ≤ 3n−12.                            (2)

At n=37 the bound is 99. A pigeonhole count of 36 selected five-sets does not imply 36 distinct partner triangles. Even using the precise pair domain gives an average of

    2 choose(37,5) / (37 choose(36,2)) = 187/5,

and hence 38 selected five-sets in one bucket, which still does not exceed the correct bound.

If shared-edge collisions are excluded, s=0 and the distinctness step is valid. The unresolved case is exactly the shared-edge contribution, not rounding in the pigeonhole calculation.

## 2. An exact 37-point example

Take

    A=(0,0), B=(10,0), C=(0,10), D=(6,−12), E=(2,4),
    X={A,B,C,D,E} ∪ {(t,t²): t=100,101,…,131}.

The circles through ABC, ABD and ACE have centers `(5,5)`, `(5,−5)` and `(−5,5)`, respectively, and squared radius 50. The three triangles are distinct. The fixed-radius fan at A consists of exactly these three edges: BC, BD and CE. Any appended point has distance from A greater than 10000, so it cannot belong with A to a triangle of radius √50 (its side from A would exceed the diameter).

Form the family

    F_D = { {A,B,C,D,q} : q ∈ X\{A,B,C,D} },
    F_E = { {A,B,C,E,q} : q ∈ X\{A,B,C,E} }.

Each family has 33 members. Their intersection is the single set ABCDE. Thus their union has 65 distinct bad five-sets.

On F_D select the collision ABC/ABD and choose the common vertex A. On F_E minus ABCDE select ABC/ACE and again choose A. Every selected five-set has the fixed completion pair BC. The only other partner triangles are ABD and ACE, used 33 and 32 times. There are 65 distinct selected five-sets and just three distinct triangles in the fixed-radius fan including ABC.

The generic map from selected bad five-sets to partner triangles is therefore not injective, even on a GP37 set. The example does not satisfy the manuscript's stronger assumption that every five-set is bad. It does not refute an implication that also uses further consequences of that stronger assumption; an additional structural or selection argument could still repair the proof. In particular, A,B,C,(100,10000),(101,10201) is a rainbow five-subset, and the ten distinct exact squared radii are recorded in the audit JSON.

### General position: complete verification and an algebraic certificate

`check_shared_edge_multiplicity.py` uses exact integer determinants for every triple and four-set, and exact `Fraction` radii. It verifies all 7,770 triples are noncollinear and all 66,045 four-sets are nonconcyclic. No numerical tolerance is used.

The following separates the proof into all possible cases, with exact symbolic certificates in `GP_EXTENSION_POLYNOMIALS.json`:

1. **Collinearity.** The five seed points have no collinear triple. Each nonvertical line through two seed points has slope of absolute value at most 4 and intercept of absolute value at most 30, so it cannot contain `(t,t²)` for t≥100. The seed vertical lines have x<100. A line through `(t,t²)` and `(u,u²)` has equation `y=(t+u)x−tu`; at a seed `(x,y)`, its residual is at least `(t−10)(u−10)−112>0`. Three distinct parabola points are never collinear.

2. **Four seed points.** The exact circle centers of all ten seed triangles are pairwise distinct (listed in the certificate), so no four seed points are concyclic.

3. **Three seeds and one parabola point.** Every seed-triangle center has y-coordinate of absolute value at most 40 and squared radius at most 22100. For t≥100 the squared vertical distance alone is at least `(10000−40)²=99201600`, which is larger.

4. **Two seeds and two parabola points.** For every seed pair, divide the exact cyclic determinant by `u−t`. The resulting polynomial Q(t,u), after t=x+100 and u=y+100, has all nonzero coefficients of one strict sign and a nonzero constant of that sign. Thus Q never vanishes for x,y≥0. The ten factorizations and all shifted coefficients are recorded explicitly; `certify_gp_extension.py` checks the polynomial identities exactly.

5. **One seed and three parabola points.** A normalized circle equation is `x²+y²+αx+βy+γ=0`. Substituting `(z,z²)` gives a monic quartic with zero cubic coefficient. If three roots are t,u,v, its fourth root is `−(t+u+v)`, giving

       α=(t+u)(t+v)(u+v),
       β=−1−(t²+u²+v²+tu+tv+uv),
       γ=−tuv(t+u+v).

   For 100≤t,u,v≤131 and every seed point, its circle power is bounded above by

       180 + 10·8·131³ + 12(6·131²+1) − 3·100⁴
         = −118916936 < 0.

   Hence it is never zero.

6. **Four parabola points.** Their four positive parameters cannot be all four roots of a monic quartic whose cubic coefficient is zero, because their sum would have to vanish.

These exhaust the cases.

## 3. The corrected global identity

Let N4 count unordered pairs of distinct equal-radius triangles whose intersection has two vertices; their union has four vertices. Let N5 count such pairs whose intersection has one vertex; their union has five vertices. For a five-set Y, let q(Y) be its number of unordered equal-radius triangle pairs.

Each N4 pair belongs to exactly n−4 five-sets. Each N5 pair belongs to exactly one. Pairs of disjoint triangles belong to no five-set. Double counting therefore gives the exact identity

    Σ_{|Y|=5} q(Y) = (n−4)N4 + N5.                          (3)

Let e(a,r) count triangles of radius r containing a, and define the ordered fan energy

    E1 = Σ_{a,r} e(a,r)(e(a,r)−1).

An unordered pair counted by N4 contributes twice to the unordered fan sum, once for each common vertex; an N5 pair contributes once. Consequently

    E1 = 4N4+2N5,
    2 Σ_{|Y|=5} q(Y) = E1+2(n−6)N4.                        (4)

If no five-set is rainbow, every q(Y)≥1, so the valid bound is

    2 choose(n,5) ≤ E1+2(n−6)N4.                           (5)

For the explicit example the exhaustive audit finds

    N4=2, N5=1, E1=10,
    Σ q(Y)=33·2+1=67,
    exactly 65 bad five-sets.

The set ABCDE has three equal-radius pairs; each other bad five-set has one. The direct five-set enumeration and the independent fan/chord count agree exactly.

## 4. What the corrected elementary argument actually proves

The fixed-chord cap gives

    N4 ≤ choose(n,2) floor((n−2)/2).

The fan cap e(a,r)≤n−1 and the incidence identity `Σ e(a,r)=3 choose(n,3)` give

    E1 ≤ (n−2)·3 choose(n,3).

At n=63, the right side of (5) is therefore at most

    7267113 + 2·57·58590 = 13946373,

whereas `2 choose(63,5)=14057694`. The strict gap is 111321. Thus the corrected argument proves that every GP63 set contains a rainbow five-set. This is a weaker bound than the stated 37-point result and is recorded only to make the repaired argument concrete; no novelty claim is made.

At n=37, these same caps allow a right side as large as 1517814, while the left side is 871794. Hence this calculation does not close the repo's 37-point H3. Replacing the 37-point target by the 63-point consequence would weaken the task and is not proposed.

The immediate useful continuation is to retain actual shared-edge collision multiplicities, as the existing weighted-link/deficit reductions do, or prove an additional selection/structural lemma. The manuscript's distinct-partner inference alone is not such a lemma.

## Reproduction

Run from this directory:

```sh
python3 check_shared_edge_multiplicity.py
python3 certify_gp_extension.py
```

The first uses only Python's standard library and writes `SHARED_EDGE_MULTIPLICITY_AUDIT.json`. The second uses SymPy for exact polynomial expansion and writes `GP_EXTENSION_POLYNOMIALS.json`. Both checks passed. Neither changes a theorem, checker, workflow, or repository status.
