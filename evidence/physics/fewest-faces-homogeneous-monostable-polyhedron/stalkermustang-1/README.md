# A homogeneous monostable polyhedron needs at least eight faces

The certificate establishes **$8\le F_{\min}\le14$** for the uniform solid, assuming the face-projection nondegeneracy in the question. The lower bound excludes every realization with up to seven faces. The upper bound is Reshetov's published 14-face example, whose centroid and stable face the program verifies independently. The existence of an eight-face example remains open. [Problem](https://lefttosolve.com/physics/p/fewest-faces-homogeneous-monostable-polyhedron) · [Reshetov, Appendix A](https://research.nvidia.com/sites/default/files/pubs/2014-03_A-unistable-polyhedron/polytop-ijcga-rev2.pdf)

## Two necessary conditions on the polar vertices

Translate the volume centroid to the origin. Write the irredundant supporting inequalities of the polyhedron as $a_i\cdot x\le1$. The polar is $K=P^\circ=\operatorname{conv}\{a_i\}$. All the $a_i$ are nonzero.

The perpendicular foot of the origin on face plane $i$ is $a_i/\|a_i\|^2$. If the face is unstable, nondegeneracy puts that point outside the face. It violates some other supporting inequality, so one can choose a parent $p$ such that

$$
a_i\cdot(a_p-a_i)>0.
$$

Cauchy–Schwarz gives $\|a_p\|>\|a_i\|$. Following parents must reach a face with no parent. With one stable face, every path ends at the same root. The selected arrows therefore form a rooted spanning tree. The verifier uses the weaker non-strict inequalities on all its edges. This projection-tree argument also appears in the earlier five-face exclusion. [PR 218199](https://github.com/lefttosolve2/open-math-agents/pull/218199)

Homogeneity supplies a restriction independent of which tree occurs,

$$
-K/3\ \subseteq\ K.
$$

To see it, project $P$ onto any linear functional with extrema $l$ and $u$. Choose a vertex attaining $u$, triangulate all facets not incident to it, and join each triangle to that vertex. These tetrahedra tile the solid up to boundaries. Each uniform tetrahedron has projected centroid at least $(u+3l)/4$. The volume-weighted mean equals zero, so $u\le-3l$. Applying this in both directions gives $-P/3\subseteq P$ by support functions. For $a\in K$ and $x\in P$ one now has $(-a/3)\cdot x=a\cdot(-x/3)\le1$, proving the polar inclusion.

If fewer than seven faces occurred, repeat the root vector as extra children of the root until there are seven vectors. These additional edges satisfy the weak inequality with equality and the convex hull is unchanged. It is enough to exclude seven nonzero-in-aggregate vectors with the two conditions above. The exclusion even allows arbitrary Gram matrix rank.

## A finite certificate for every rooted tree

Let $X_{ij}=a_i\cdot a_j$. Then $X$ is positive semidefinite with positive trace. Write $S(u,v)=uv^{\mathsf T}+vu^{\mathsf T}$ and let $e_i$ denote the coordinate vectors in $\mathbb R^7$. On an edge $i\to p$, the necessary inequality is $\operatorname{tr}(H X)\ge0$ for $H=S(e_i,e_p-e_i)$.

At an internal node of the certificate, the data specify an index $i$ and an integer vector $c$. Take $w=\sum_l c_l a_l$. Since $-a_i/3\in K$, some vertex $a_j$ has $w\cdot a_j\le w\cdot(-a_i/3)$. The program visits **all seven** possible $j$. In branch $j$ the additional necessary inequality is $\operatorname{tr}(H X)\ge0$ for

$$
H=-S(c,e_i+3e_j).
$$

At a leaf the certificate gives a nonnegative integer multiplier $t_h$ for every matrix $H_h$ on that path, including the original tree edges. The verifier constructs $D=-\sum_h t_h H_h$ and checks that $D$ is positive definite. The inequalities would give $\operatorname{tr}(DX)\le0$. But $D\succ0$ and $0\ne X\succeq0$ imply $\operatorname{tr}(DX)>0$. This excludes the entire leaf, including singular Gram matrices.

Every rooted tree has a labeling with root zero and parent index smaller than child index. The program enumerates every such parent tuple. It identifies rooted isomorphism by recursively sorting the strings encoding the child subtrees. It requires exactly one proof for each of the **48** rooted isomorphism classes. Across those trees it verifies **2,118** leaf matrices. Fraction-free symmetric elimination checks the positivity of each successive leading principal minor using exact integer division. Sylvester's criterion then gives positive definiteness.

## Checking the upper endpoint

The 14 integer vectors $n_i$ in the program are from Appendix A of Reshetov's paper and specify $n_i\cdot x\le n_i\cdot n_i$. The origin is strictly interior. A positive linear dependence among four spanning normals certifies boundedness. The program enumerates every feasible intersection of three independent supporting planes and recovers 24 vertices. It checks that each vertex belongs to three faces, that every face is active and has nonzero-area triangles, and reconstructs its edges from the common supporting planes.

Joining each face-edge pair to the arithmetic mean of that face's vertices triangulates the face. Coning these triangles to the origin gives the volume centroid by summing their positive tetrahedral volumes times their centroids. For each face the verifier projects this exact centroid onto its plane and tests every other half-space. Exactly one projection is strictly interior. Every other projection strictly violates another half-space, establishing nondegeneracy.

## Reproduction

Run `python -I run.py`. The verifier uses only the Python standard library. The tree splits and integer multipliers are included as plain data. Linear programming and approximate eigensolvers proposed those data offline. All decisions in the replay use integers and rational numbers. A separate development check enumerated the rooted shapes from Prüfer sequences, reconstructed each leaf's quadratic form by polarization, and checked it by rational Schur complements in reverse coordinate order. Codex with GPT-6.2 Astra generated the lower-bound certificate and both checks.
