# Primary literature check for the remaining Erdős 827 H3

Checked 2026-11-30. This is a bounded literature and applicability review, not a proof of the registered target and not a claim that the literature search is exhaustive.

## Result

I did not locate a later primary paper that supplies a repaired proof of the explicit 37-point statement, or a smaller numerical bound that implies it. I did locate a genuine later asymptotic improvement: Martínez-Sandoval, Raggi and Roldán-Pensado's 2015 sunflower anti-Ramsey theorem yields \(n_k=O(k^5/\log k)\) for the planar general-position problem. Its unspecified constant does not establish the required finite threshold. The most relevant Poncelet results require additional hypotheses not established for the radius fans.

The registered H3 therefore remains open in this work. Repeated attribution of 37 to the 2014 paper is not counted as an independent proof.

## 1. Target and exact scope

The target inspected is H3 in:

    reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.lean

The preserved source has Git blob 1248d1e17e49d400e3e317b370a8e9fcf9a16a66 and SHA256 3fd44838529ff0480dd6988bec94d8f551c77bb475546fd1dbe0c7b92b93cc0f. It assumes 37 points, no three collinear and no four concyclic, the retained excess/hull/link/fan inequalities, and one apex with two distinct radii supporting at least 13 triangles each. The conclusion is a rainbow five-set.

The existing K=58 endpoint is a special research branch of this problem, not an extra hypothesis that may be silently imposed on H3. In that branch the retained packing calculation yields at least 42 saturated fans, hence some apex has two saturated fans. These endpoint deductions are already in the repository, not new consequences of this literature check.

## 2. The original bound and repeated citations

[MR14] states \(n_4\le9\) and \(n_5\le37\) in Theorem 1.2. Section 3, printed page 3, chooses an equal-radius witness for each bad five-set and turns repeated selections at a fixed apex and fixed pair into distinct partner triangles. The already reviewed local packets identify the unsupported multiplicity step. This review does not assert that the 37-point theorem is false.

The arXiv record lists only v1, submitted 25 February 2014. The publisher confirms the 2015 journal publication; the publisher page available in this search is a subscription preview, so I did not compare the final typeset proof byte for byte with the preprint. No correction or replacement surfaced in the targeted title/DOI searches.

The authors' March 2014 slides [Slides14] and the Oberwolfach report [OWR14], printed pages 2268–2269, repeat the small bounds. The report announces a sunflower anti-Ramsey theorem, but does not provide a new finite proof of 37. These are useful chronology, not independent repairs.

## 3. Genuine later improvement, and why it does not close 37

[MRR15], Theorem 1, uses uniformity \(r\), common-core size \(h<r\), and monochromatic core multiplicity at most \(\lambda\). In this notation its sufficient condition is

\[
 |V|\ge c_r\lambda
 m^{(2r-1)/(r-h)}(\log m)^{-1/(r-h)}.
\]

Corollary 1(1), with dimension two, gives the distinct-circumradii application. The proof's inputs are the sunflower restriction and general hypergraph results, not the 2014 five-set selection map. Section 2 is a proof sketch referring the logarithmic improvement to Lefmann–Rödl–Wysocka; it does not calculate the constant. The complete nine-page PDF was checked for finite statements; no explicit 37-point theorem occurs.

Here is the direct check of the applicable geometric hypothesis. Colour each triple by its radius. For any fixed distinct points \(a,b\) and fixed radius \(R\), at most two circles of radius \(R\) contain \(a,b\). Each such circle contains at most one further point of a general-position configuration. Thus a monochromatic 2-core family has at most two triples. All triples are nondegenerate under the registered hypothesis. We can therefore use \(r=3,h=2,\lambda=2\), giving

\[
 |V|\ge 2c_3\,m^5/\log m.
\]

For the displayed condition to apply directly at \(m=5,|V|=37\), one would need a valid constant satisfying

\[
 c_3\le \frac{37\log 5}{6250}.
\]

No such numerical constant is supplied or derived here. Replacing an unspecified absolute constant by 1, or by a sufficiently small number, would be invalid.

A second finite-size caution concerns the sketch's auxiliary 6-uniform hypergraph: its edges are six-sets containing a repeated triple colour. A five-set is automatically independent in that hypergraph, including a bad five-set. Thus one cannot obtain the present target merely by finding an independent five-set in the auxiliary object; the implication to rainbow needs a set large enough to contain every collision union. This observation limits that proposed specialization, not the paper's asymptotic conclusion.

## 4. Other direct circumradius leads

| Primary source checked | Exact relevant scope | Consequence for H3 |
|---|---|---|
| Damásdi–Martínez-Sandoval–Nagy–Nagy [DMNN20], Theorem 1.8 and Section 4 | Distinct areas of triangles formed by lines; the stated generality condition excludes six lines tangent to one conic. Circumradii appear as a related question and reference. | No circumradius theorem at 37. A dense fan after inversion already supplies many lines tangent to one circle, so this line-generality hypothesis fails for that direct translation. |
| Kiichi–Shiori–Rin [KSR26], Theorem 1 and Section 9 | The manuscript reports \(n_4=7\), under the same strong general-position convention, with a Lean census. Its stated scope excludes \(k\ge5\). | A result for four-point subsets; it does not prove H3. This review read the paper and did not rebuild its separate code project. |
| Harborth–Mengersen [HM86], publisher abstract | Maximum number of congruent circles determined by small sets, through seven points. | No theorem about simultaneous 36-edge fans was found in the accessible statement. The full article was not obtained, so no claim is made about every lemma in it. |

An indexed aiXiv item, 2609.02602, was also checked. It identifies itself as a problem record imported from the Erdős-problem page and expressly establishes no bounds. It is not a new proof paper. No linked external code repository was accessed.

## 5. Exact conversion of saturated fans to a conic problem

The following elementary derivation records precisely which geometry a literature theorem would have to address.

Translate the apex to \(0\). For each other point \(p\), put \(q=p/|p|^2\). A circle through \(0\) with centre \(c\) and radius \(R=|c|\) has equation

\[
 |p|^2=2c\cdot p.
\]

Its inversion is the line

\[
 c\cdot q=\tfrac12,
\]

whose distance from the origin is \(1/(2R)\). Thus a radius-\(R\) fan becomes a graph whose edge lines are tangent to the origin-centred circle of radius \(1/(2R)\).

General position ensures maximum degree two: three equal-radius triangles on a common chord would force four concyclic points. If a fan has 36 edges on the other 36 points, all degrees are exactly two. Its inverted graph is a disjoint union of cycles, possibly drawn with crossings. The hypotheses do not assert a common outer conic for its vertices, a Hamilton cycle, a convex ordering, or a specified step-size relation between the two fan graphs.

Equivalently, associate to each inverted point \(q_i\) the line

\[
 L_i=\{c:q_i\cdot c=\tfrac12\}.
\]

A saturated radius-\(R\) fan produces 36 pairwise intersection points of these lines on \(|c|=R\), two on each line. Two saturated fans therefore give two such rings on concentric circles. The lines are pairwise nonparallel and no three are concurrent: otherwise the corresponding original points with the apex would violate general position. Establishing a common conic tangent to all \(L_i\), or the appropriate Poncelet indexing, is still an additional problem.

## 6. Structural literature and missing hypotheses

| Primary theorem | What it assumes and provides | Missing bridge to the registered fans |
|---|---|---|
| Schwartz [S05], Theorem 1.1; Levi–Tabachnikov [LT05], Theorem 1 | Starts from a Poncelet polygon, simultaneously inscribed in one conic and circumscribed about another; describes conic rings and projective relations in its side-intersection grid. The displayed treatment is for odd order. | Tangency to a circle alone is insufficient. The required second conic and compatible polygon structure are not supplied by the fan hypotheses. |
| Vallès [V12], Theorem 3.1 | A complex-projective porism for a \(2n\)-gon well inscribed in \(n\) lines and circumscribed about a smooth conic; concludes an infinite family. | A porism supplies no bound excluding our finite configuration, and no proof here identifies the required line arrangement and ordered polygon with the two fan systems. |
| Izosimov [I22], Theorem A | A weakly convex closed polygon of odd order, projectively equivalent to its specifically labelled pentagram image, is Poncelet. | Weak convexity, odd order and the labelled projective equivalence are additional conditions. The saturated endpoint has 36 completion vertices and arbitrary cycle components. |
| Berman–Gévay–Richter-Gebert–Tabachnikov [BGRT26], Theorem 3.1 and Lemma 3.2 | Constructs fourfold concurrences between tangent-line rings generated from a Poncelet grid. | This is a construction from a pre-existing grid, not a converse classifying arbitrary pairs of saturated radius fans. |

One precise obstruction prevents turning generic Poncelet examples into concentric-circle examples by an arbitrary projective change of coordinates. A line \(\alpha x+\beta y+\gamma z=0\) is tangent to the homogeneous circle \(x^2+y^2-R^2z^2=0\) exactly when

\[
 R^2(\alpha^2+\beta^2)-\gamma^2=0.
\]

For two distinct positive radii \(R,S\), simultaneous tangency forces
\(\alpha^2+\beta^2=0\) and \(\gamma=0\). There are only two distinct complex common tangent lines, \(x+iy=0\) and \(x-iy=0\), counted twice in the intersection of the two dual conics. Generic noncircular confocal ellipses have four distinct common complex tangents. An invertible projective map preserves the number of distinct common tangent lines. Such a generic pair therefore cannot both become concentric circles. This leaves the degenerate circular case and other nongeneric cases to analyze; it does not prove that two saturated fans are impossible.

## 7. Search boundary and next mathematical step

The search covered the exact original title and DOI, circumradii with 37/35/five-point/correction/erratum/repair terms, the authors' publication lists, the later sunflower paper and a paper citing it, recent circumradius results, and primary Poncelet/grid/pentagram papers. Both available web search engines were used. Source publication dates were distinguished from crawl dates.

The defensible negative conclusion is that no usable finite repair was located in this searched material. An unindexed manuscript, an inaccessible final article, or a different argument under other terminology could have been missed.

A promising concrete question remains: must a 36-line arrangement with two complete intersection rings on distinct concentric circles satisfy an additional conic or cycle-order constraint, once the original GP37 and all-five-sets-bad hypotheses are imposed? The inspected literature does not answer that question. The already reviewed six-cycle and four-cycle lemmas give special obstructions; the uncovered long-cycle and marked-to-global steps remain necessary.

## References

- [MR14] L. Martínez and E. Roldán-Pensado, *Points defining triangles with distinct circumradii*, [arXiv:1402.6276v1](https://arxiv.org/abs/1402.6276v1), Theorem 1.2 and Section 3; [journal DOI](https://doi.org/10.1007/s10474-014-0443-z).
- [Slides14] Authors' [26 March 2014 slides](https://www.nekomath.com/static/slides/KaleidoscopeCircunradios.pdf), slide 7.
- [OWR14] E. Roldán-Pensado, with L. Martínez and M. Raggi, *Points with distinct circumradii and anti-Ramsey*, [Oberwolfach Report 40/2014](https://ems.press/content/serial-article-files/46530), printed pages 2268–2269.
- [MRR15] L. Martínez-Sandoval, M. Raggi and E. Roldán-Pensado, *A sunflower anti-Ramsey theorem and its applications*, [arXiv:1505.05170v1](https://arxiv.org/abs/1505.05170v1), Theorem 1, Corollary 1(1), Sections 2–3.
- [DMNN20] G. Damásdi, L. Martínez-Sandoval, D. T. Nagy and Z. L. Nagy, *Triangle areas in line arrangements*, [arXiv:1902.03166v2](https://arxiv.org/abs/1902.03166v2), Theorem 1.8, Section 4 and final discussion.
- [KSR26] Kiichi, Shiori and Rin, *A machine-checked proof that \(n_4=7\) for Erdős problem #827*, [author PDF](https://computoergosum.com/en/principia/papers/erdos827-distinct-circumradii.pdf), 3 October 2026.
- [HM86] H. Harborth and I. Mengersen, *Point sets with many unit circles*, Discrete Mathematics 60 (1986), 193–197, [publisher abstract](https://doi.org/10.1016/0012-365X(86)90011-7).
- [S05] R. E. Schwartz, *The Poncelet Grid*, [author preprint](https://www.math.brown.edu/reschwar/Papers/grid.pdf), dated 13 March 2005; published in Advances in Geometry 7 (2007), 157–175.
- [LT05] M. Levi and S. Tabachnikov, *The Poncelet grid and the billiard in an ellipse*, [arXiv:math/0511009](https://arxiv.org/abs/math/0511009), Theorem 1.
- [V12] J. Vallès, *A Poncelet theorem for lines*, [arXiv:1202.2340](https://arxiv.org/abs/1202.2340), Theorem 3.1.
- [I22] A. Izosimov, *The pentagram map, Poncelet polygons, and commuting difference operators*, Compositio Mathematica 158 (2022), 1084–1124, [DOI](https://doi.org/10.1112/S0010437X22007345), Theorem A.
- [BGRT26] L. W. Berman, G. Gévay, J. Richter-Gebert and S. Tabachnikov, *When Grünbaum meets Poncelet: infinite classes of movable \((n_4)\) configurations*, [publisher full text](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/when-grunbaum-meets-poncelet-infinite-classes-of-movable-n4-configurations/B3303AD0D1DE20B9AD18C5089AC085E3), published online 14 July 2026, Sections 2.4 and 3.2.
