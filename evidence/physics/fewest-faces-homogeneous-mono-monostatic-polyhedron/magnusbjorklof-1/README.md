# A uniform mono-monostatic solid with 705 faces

The explicit rational polyhedron in `run.py` has 705 faces, 2109 edges and 1406 vertices. Relative to its own uniform-volume centroid, it has exactly one stable face, one unstable vertex and zero saddle edges. All equilibrium comparisons are strict. Together with the published lower bound of six faces, this gives the integer interval `[6, 705]`. This answers the question about fewer than 1,000 faces affirmatively. The minimum remains open.

## Construction and data

The starting point was Tancredi Schettini Gherardini's published 56,946-face Gömböcedron. I transformed its support distances, selected a sparse subset of its plane directions and adjusted the support distances to control the uniform centroid. The search used the polar hull to restore planes that remove unwanted equilibria, merge neighboring directions, and remove groups of planes. Linear programs adjusted the plane positions while preserving strict equilibrium witnesses and correcting the uniform centroid. The final proposed coordinates were rounded to a dyadic grid. The compressed block in the checker contains all the integer polar points and a proposed list of triangles. Reconstructing the solid and verifying it requires only these two arrays. The floating-point search and triangulation software have no role in the certificate. [Seed paper](https://arxiv.org/abs/2609.07827) · [Data revision](https://github.com/Tancredi-Schettini-Gherardini/certified_gomboc/tree/72aabdb1dc4ab5a42c0cb9b51189778e0b82dfce)

## Exact convex hull and rational vertices

Write the decoded integer points as \(p_i\) and the common coordinate scale as \(L=2^{49}\). The solid is the intersection of \(p_i\cdot x\le L\). For each proposed dual triangle \((a,b,c)\), the checker computes an integer normal \(N=(b-a)\times(c-a)\) and chooses the orientation for which \(H=N\cdot a>0\). It checks that every other point satisfies \(N\cdot p<H\). A coordinate-box tree omits a group only if its exact integer support is strictly below \(H\). This proves that the triangle is an exposed facet and that its three points are genuine vertices. Every point occurs. A three-dimensional convex polytope on \(m\) vertices has at most \(2m-4\) faces by Euler's formula. The list attains that count with distinct triangles, so it is the entire boundary. The strict positive offsets put the origin in the interior. Polarity gives the primal vertex \(L N/H\) for each triangle and one face for each input point. The checker verifies opposite orientations at every edge and a single closed fan at each point, then reads the primal face polygons from these fans.

## Exact uniform centroid

Fan-triangulate each primal face and cone each triangle to the origin. For a tetrahedron with nonzero vertices \(x/a,y/b,z/c\), where the numerators are integer vectors and the denominators are positive, put \(T=|\det(x,y,z)|\). Its sixfold volume is \(T/(abc)\). Its contribution to 24 times the first moment is that sixfold volume multiplied by \(x/a+y/b+z/c\). The checker sums all four rational quantities with a common denominator. At each node of a balanced tree the denominator is the product of the squared homogeneous denominators of the *distinct vertex indices* in that node. Multiplication by the missing factors converts each child's four integer numerators to the parent denominator. The exact centroid coordinates are the three resulting moment numerators divided by four times the volume numerator.

Python's decimal integer multiplication accelerates these large exact operations. `Inexact` is trapped during the computation. A rounded division proposes a narrow dyadic interval for each coordinate of the rational centroid. Two exact integer comparisons verify the endpoints before any sign test uses them. There are no floating-point predicates in the checker.

## Face, vertex and edge tests

For incident planes of normals \(n,m\), let \(g\) be the centroid. The foot on the first plane violates the second precisely when the following scalar is positive.

\[
  (\|n\|^2m-(m\cdot n)n)\cdot g+L(m\cdot n-\|n\|^2).
\]

A convex face is bounded by the adjacent planes. Its foot is interior exactly when all these tests are negative. At a primal vertex \(v\) with positively oriented normals \((n_1,n_2,n_3)\), the coefficient of \(n_1\) in the normal-cone expansion of \(v-g\) has the sign of \((v-g)\cdot(n_2\times n_3)\). Apply the three cyclic tests. All positive coefficients characterize an unstable vertex.

For an edge at the intersection of two planes, the orthogonal foot is interior to the edge segment exactly when the third-normal coefficients at both endpoint vertices are positive. Indeed, the direction into the edge annihilates both shared normals and has strictly negative dot product with the remaining normal. The normal at the projected point is interior to the two-normal cone exactly when the two face-foot tests across the edge are both negative, by solving the two-by-two Gram system. The checker counts each edge satisfying all four signs. Every sign interval excludes zero. This also excludes face-foot boundary contacts, endpoint projections on an edge, vertex-cone boundary contacts and edge-cone boundary contacts.

## Attribution

The seed data are distributed under the following MIT license. The simplification, integer certificate and checker were prepared with OpenAI Codex (GPT-6).

MIT License

Copyright (c) 2026 Tancredi Schettini Gherardini

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
