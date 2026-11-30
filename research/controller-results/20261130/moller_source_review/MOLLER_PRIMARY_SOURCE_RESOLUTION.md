# Möller (1970): primary-source resolution of the mean-sign citation

## Decision

**Do not use Möller (1970) as a proved all-index positivity or nonnegativity input.** Its mean-value theorem gives existence and a rational formula. The paper explicitly presents the proposed sign/upper bound as a conjecture. Merely changing the index range in the later positivity attribution from `j >= 1` to `j >= 2` is therefore unsupported by this source.

This resolves the original-source attribution gap. It does **not** prove either inequality false, determine the separate present-day status of the lower inequality, or rule out a later theorem. The research target remains unresolved unless another valid proof is supplied.

## Primary source and numbered results

Herbert Möller, *Über die i-ten Koeffizienten der Kreisteilungspolynome*, Math. Ann. **188** (1970), 26–38; [DOI 10.1007/BF01435412](https://doi.org/10.1007/BF01435412). The following descriptions are our own English paraphrases.

| Result | Printed page | Equation | Content |
|---|---:|---:|---|
| Satz 1 | 27 | (7) | Shift-operator coefficient formula. |
| Satz 2 | 28 | (8) | Explicit partition/Möbius coefficient formula. |
| Satz 3 | 30 | (11) | Maximum absolute coefficients eventually exceed each fixed power of the index. |
| Hilfssatz 4 | 30 | (12) | Restricted prime-partition identity supporting Satz 3. |
| Satz 5 | 33 | (13) | Dirichlet-series formula. |
| Satz 6 | 36 | (24)–(25) | Existence and finite rational formula for means. |
| Satz 7 | 36–37 | (26); proof (27)–(28) | Simplification of signed partition weights. |

## Decisive mean-value passage

Equation (22), p.35, defines

\[
m(i)=\lim_{x\to\infty}\frac1x\sum_{n\le x}a_i(n).
\]

[Page 36](https://gdz.sub.uni-goettingen.de/iiif/image/gdz:PPN235181684_0188:00000042/full/1000,/0/default.jpg), equations (24)–(25), gives, for every positive integer \(i\),

\[
m(i)=\frac{e_i}{\zeta(2)}=\frac{6e_i}{\pi^2},\qquad
e_i=E_0(i,1)=\sum_{\mathfrak p\in\mathfrak P_i}
\frac{S_0(\mathfrak p)}{t\prod_{p\mid(v/t)}(p+1)}.
\]

Here \(\mathfrak P_i\) denotes partitions of \(i\); \(t\) and \(v\) are the gcd and lcm of the partition's support, as defined on p.33. Equation (26) permits signed weights \(0,\pm\tfrac12,\pm1\).

At the end of [p.37](https://gdz.sub.uni-goettingen.de/iiif/image/gdz:PPN235181684_0188:00000043/full/1000,/0/default.jpg), the phrase **“die folgenden beiden Vermutungen”** means **“the following two conjectures”**. These are:

\[
\text{(a)}\quad 0\le e_i\le\tfrac12,
\qquad
\text{(b)}\quad(-1)^i(e_i-e_{i+1})>0
\quad(i\in\mathbb N).
\]

The [p.38 table](https://gdz.sub.uni-goettingen.de/iiif/image/gdz:PPN235181684_0188:00000044/full/1000,/0/default.jpg) includes \(e_1=0\), \(e_2=1/2\), and \(e_3=1/6\).

**Interpretation.** Rationality and a finite signed formula do not imply positivity. A finite table cannot supply an all-index theorem. The original placement and explicit conjecture label explain why the later joint-bound conjecture cannot be replaced with an assumed positivity theorem. Nor does a joint conjecture, by itself, logically establish that each component separately remains open.

## Retrieval and reproducibility

The public Göttingen [METS metadata](https://gdz.sub.uni-goettingen.de/mets/PPN235181684_0188.mets.xml) identifies article `GDZPPN002303388`, logical division `LOG_0014`, metadata division `DMDLOG_0014`, in volume `PPN235181684_0188`. Its links map printed pp.26–38 to `PHYS_0033`–`PHYS_0045` and image files `00000032`–`00000044`. The advertised public JPEG links redirect to the public IIIF URLs above. No account, paywall bypass, or restricted endpoint was used.

`MOLLER_SOURCE_MANIFEST.json` records retrieval time, the exact METS SHA256, byte counts, original public URLs, redirected URLs, and SHA256 for all 13 page images. Re-fetch those URLs with ordinary HTTP redirects enabled and hash the response bytes to compare with the recorded snapshot. A future image-service re-encoding may change hashes without changing the printed content.

The central formulas and conjectures were checked visually against the page images; local OCR was used only for navigation. This note and the manifest contain pointers, hashes, and analysis. Scans, the assembled PDF, and OCR are intermediate research material and are excluded from repository publication. The only quoted prose is the four-word German phrase above.
