# The no-rainbow branch has at least 58 dense vertex–radius pairs

For 37 GP points, use the notation in `GP_SHADOW_K57.md`. The ordinary inequality proved here is

    23310 ≤ 3996 + (22/3)(864K−46620).                           (1)

At K=57 the right side is 23268. Thus K≥58. The result uses the fixed-chord cap, the rectangular-hyperbola geometry of equal circumradii, and the retained budgets. It requires no seven-label certificate. It is a necessary condition and leaves the H1 core open. No Lean verification is claimed for this extension.

## 1. Disjoint clique blocks cover high degrees at the cost of induced paths

In each 35-vertex link graph L_P, repeatedly select a maximal clique W of size m≥7 in the remaining induced graph, and remove all its vertices. Stop when the remaining graph has no clique of size seven. The blocks for a given P are disjoint and are cliques in L_P. Sum their orders over all links and call the total S.

Each residual vertex v whose original degree is at least six can be assigned a distinct induced three-vertex path. If v touches any removed block, take the first such W. When W was chosen, v was present, so maximality gives a nonneighbor w′ in W. A neighbor w in W gives the path v,w,w′, in which v is the only residual vertex. If v touches no block, all its original neighbors are in the residual graph. Some two are nonadjacent, since otherwise v and six neighbors would be a seven-clique. Assign the resulting wholly residual path with middle v. The assignments in the two cases are disjoint, and each path identifies v within its case.

For integer n≥0, one has [n≤5]≤6−n+(n−6)₊. Summing over link vertices gives

    23310 ≤ 3g + 3Σ_Q(n_Q−6)₊ + T + S,                         (2)

where T=3M₂+6M₃+6M₄ counts all induced three-vertex paths.

## 2. A first upper bound on S from the good four-faces

In a block W with anchor pair P, let S₀=P∪W, of size m+2. Write e_A and e_B for the numbers of good four-sets with one endpoint of P and with no endpoints of P, respectively. All four-sets in S₀ containing P are bad. The fixed-chord cap shows that e_A+e_B≥G_m, where

    G_m = choose(m+2,4) − choose(m+2,2) floor(m/2).

Indeed there are m remaining points at any of the choose(m+2,2) chords, giving at most floor(m/2) unordered collisions per chord. Each bad four-set uses at least one collision.

Each good four-set U⊂W gives two tests Y=U∪{a}, one for each anchor endpoint a. If all four remaining faces are bad, Y is a k=4 witness. Each type-A good four-set can spoil at most m−3 tests. Writing w for the number of surviving witnesses from this block gives

    2G_m ≤ w+(m−1)e_A.

For m=7, G_m=18. For m≥8, using floor(m/2)≤m/2 gives G_m≥(m+2)(m+1)m(m−7)/24. Since m−7≥(m−1)/7 and (m+1)(m+2)≥72, this gives G_m≥3m(m−1)/7 for all m≥7. Consequently

    m ≤ (7/36)w + (7/6)e_A.

The two multiplicity bounds from section 2 of `GP_SHADOW_K57.md` depend only on W being a clique and on the disjointness of W for a fixed anchor P. They therefore apply to this choice of blocks. Summing over blocks gives

    S ≤ (7/36)[28M₄+12M₃+(1/2)Σ_Q choose(n_Q,2)(n_Q−6)₊].     (3)

Specifically, Σe_A≤2M₃+4M₄ and Σw≤4M₄+(1/2)Σ_Q choose(n_Q,2)(n_Q−6)₊. The latter follows by averaging the six inequalities m(Y)≤n_{auv}−2 over pairs u,v in the unique good face of each witnessed Y=U∪{a}.

## 3. A second upper bound on S from the completion pair

Write P={a,b}. Each of the choose(m,2) edges uv of W gives the bad four-set P∪{u,v}, which admits a shared-chord radius tie. At most floor(m/2) edges admit a tie with common chord P, since the partner relation at a fixed chord is a matching. At most 2m edges admit a tie whose common chord uses one vertex of P and one of W. Indeed, for each u∈W, on chord {a,u} the triangle abu has at most one distinct partner, and the same holds on chord {b,u}. A four-set admitting neither kind must have common chord {u,v} with completion pair P.

In complex coordinates put f(z)=(z−a)(z−b). The GP shared-chord angle identity implies that a pair u,v with completion pair P belongs to a common class of arg f(z) modulo π, as derived in `../geometry/COMPLETE_FIVE.md`. Partition W by these classes. Each lies with P on a centered rectangular hyperbola or on its degenerate pair of lines. In the latter case one line contains a,b, and GP allows at most two other points on the other line, so the class size is at most two.

In a class of size d let b₀ count its full antipodal pairs about the midpoint of P. The number of choices of three points without an antipodal pair is L=choose(d,3)−b₀(d−2) (for d=0,1 use L=0). In the nondegenerate case each such choice produces an M₃ five-set containing P, by the sign and concyclicity argument of section 4 of `GP_SHADOW_K57.md`. The degenerate case has L=0. Each antipodal pair in the class forms a GP parallelogram together with P. Such a parallelogram is counted by x. Its opposite face radii occur in pairs by the central half-turn; equality of the two radii would imply equal diagonals and a rectangle, excluded by GP.

For any class,

    choose(d,2) ≤ d/2+2(L+b₀).

Check d≤3 directly. For d≥4, use b₀≤d/2 in L+b₀=choose(d,3)−b₀(d−3). The slack in the displayed inequality is at least d(2d−7)(d−4)/6≥0.

Put h=Σ_classes (L+b₀) for the block. Its edges using P as completion pair number at most Σ choose(d,2)≤m/2+2h. Comparing with the first paragraph of this section gives h≥m(m−7)/4. When m≥8 this implies 7h≥m. When m=7, the number of edges with P as completion pair is at least 21−3−14=4. If h were zero, every class would have at most two points (a larger class gives either b₀>0 or L>0), hence at most three same-class pairs in total, impossible. Again 7h≥m.

When summing h, each constructed M₃ five-set determines P as the two labels whose deletion gives the good faces. Its other three points determine at most one of the disjoint blocks and one class. Each charged parallelogram has at most two possible anchors P, its two diagonals, and for fixed P its other two points determine its unique block. Therefore

    S ≤ 7(M₃+2x).                                                 (4)

## 4. Combine the two block counts and the conic correction

Use the arithmetic mean of (3) and (4) in (2). The five-set coefficients become 3, 32/3 and 157/18 for M₂, M₃ and M₄, respectively, and the coefficient of x is 7. The remaining nonnegative triple charge for n≥7 is

    3(n−6)+(7/144)choose(n,2)(n−6).

Dividing by u(n) gives 6/(n−5)+(7/144)n(n−1)/(n−5). At n=7 this is 193/48. For 8≤n≤34 it is at most 2+(7/144)(38+20/3)<5. In particular it is at most 88/15. Set λ=44/3. Then 88/15=2λ/5, 3≤3λ/5, 157/18≤3λ/5, and 32/3≤4λ/5−λ/14. Using 5H=2U+3M₂+4M₃+3M₄ gives

    23310 ≤ 3g+7x+λH−(λ/14)M₃.                                 (5)

The same conic accounting as in section 4 of `GP_SHADOW_K57.md` gives the sharper global bound

    B ≤ 47x + M₃/7.                                               (6)

For a conic with s points, p full antipodal pairs and q assigned rings, B_h≤4(s−4)q, q≤choose(p,2) and M_h=p[choose(s−2,3)−(p−1)(s−4)]. The M_h sum is at most M₃. For s≤15 the coefficient 4(s−4) is at most 44. For s≥16, the required 7(4s−63)choose(p,2)≤M_h reduces, after cancellation for p>0, to ((30s−449)/2)(p−1)≤choose(s−2,3). Use p−1≤(s−2)/2 and

    2(s−3)(s−4)−3(30s−449) = 2(s−26)²+19 > 0.

This proves (6).

Finally let R=864K−46620. Equation (6) and the retained inequality imply

    H ≤ R/2 − (3/2)x − (19/2)δ − 113y + M₃/14.

Substitute this and g=1332+4x+2δ+20y into (5). The M₃ terms cancel. The remaining coefficients of x,δ,y are 19−3λ/2, 6−19λ/2, and 60−113λ, all negative. This proves (1). At K≤57, R≤2628 and 3996+22·2628/3=23268<23310. Therefore K≥58.
