# Primary-source check for the canonical A086811 sign problem

Checked on 2026-11-30. No remote repository or public page was modified.

## Finding

I found no primary-source proof of the required all-index sign theorem.
The sources below distinguish the sign problem from the integrality
theorem. This is a report of the checked literature, not a claim that a
search can prove that no later result exists.

The current [OEIS A086811 entry](https://oeis.org/A086811) describes
nonnegativity as Möller's unproved conjecture. Its integrality comment
is historical and does not incorporate the later theorem, although the
entry links the relevant paper. The sequence's stated normalizer is the
same \(n\prod_{p\le n}(p+1)\) used in our frozen packet.

[Gong, *On a problem regarding coefficients of cyclotomic polynomials*](https://doi.org/10.1016/j.jnt.2009.04.008),
Journal of Number Theory 129 (2009), 2924–2932, proves integrality of
the scaled averages and eventual divisibility by each fixed positive
integer. I checked the publisher's abstract; full text was not obtained.
The abstract supplies no sign theorem, so no positivity conclusion is
attributed to it.

## The directly relevant published paper

The accessible indexed primary text is
[Gallot–Moree–Hommersom, *Value distribution of cyclotomic polynomial coefficients*](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf),
Uniform Distribution Theory 6 (2011), no. 2, 177–206.
The [2008 author preprint](https://arxiv.org/pdf/0803.2483) was also
read; theorem numbering differs for some lemmas.

The published version states \(0\le e_k\le1/2\) as Conjecture 1
and open problem P5. Its final remark explicitly separates Gong's
resolution of integrality. Theorem 4 is the canonical finite-divisor
formula. Theorem 3 gives signed ordinary-partition weights; it does
not count an unsigned family. Theorem 5 reduces an odd-prime degree
to odd-part partitions with repetition, still signed. Theorem 6
identifies the squarefree average; its positivity is separately listed
as P4. Lemma 21 gives \(h_q=e_q\) at primes and

\[
h_{2q}=e_{2q}+e_q/2-1/(2q(q+1))
\quad(q\text{ an odd prime}).
\]

Here \(h_k\) is exactly our complete squarefree coefficient; the
paper calls it \(g_k\). Its discussion of symmetric-group
representations suggests a possible connection without supplying a
positive representation. The disproof of a Möller conjecture advertised
in the earlier 2003 thesis concerns the separate see-saw inequality,
not nonnegativity.

These are the primary results relevant to the present target. Neither
the all-index full mean nor the squarefree mean acquires a proven sign
from these formulas.

## A misleading secondary sentence

The actual PDF of
[Sanna, *A survey on coefficients of cyclotomic polynomials*](https://arxiv.org/pdf/2111.04034),
version 2, section 9, printed page 14, says that the rational \(e_j\)
is strictly positive for every \(j\ge1\), attributing this to
Möller. I inspected the page image, not just search text.

That literal statement conflicts with \(e_1=0\), recorded in the
primary paper's Table 2, and the cited primary treatment explicitly
leaves the sign assertion open. The survey gives no new proof at this
point. This sentence therefore cannot be used as a theorem proving
our target. I have not assumed that it supplies a corrected proof
after excluding degree one.

The 1970 Möller article's publisher page identifies the paper but
exposes only a subscription preview. The older Göttingen link was
unavailable. I did not inspect its full text and make no claim to
have done so. Its statements are represented here only through the
explicitly identified later primary treatment.

## What the checked formulas suggest for further work

The signed odd-part reduction offers a precise place to seek a weighted
pairing at prime degrees. The restriction to prime degree matters:
composite degrees have extra gcd and prime-power contributions. The
already refuted claim \(a_n\ge0\) for all primitive gcd-one sums
cannot be imported to bridge that gap.

The existing transfer identity provides a different exact target for
even indices: \(B_{2,m}=O_{2m}-O_m/3\), with every odd prime and
its prescribed power retained. None of the checked papers proves that
comparison. A representation-theoretic or probabilistic proposal would
need to reproduce the actual weights and the full cutoff before its
positivity could apply. A general statement that an average of traces
is nonnegative, without such a construction, would not resolve the
signed formulas.

## Additional finite consequences, without another scan

The existing independently reviewed 512 certificate already contains
all exact \(h_n\) as well as \(e_n\). The small script
`check_existing_interval.py` reads that immutable file, with SHA256
`ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb`.
It performs no new coefficient computation and changes none of the
frozen author or review files. Exact comparisons give

\[
\frac1{81}<e_n\le\frac12,\qquad
\frac1{81}<h_n\le\frac12\qquad(2\le n\le512).
\]

Both minima occur at 211 and both maxima at 2. Thus the stored data
verify the upper bound as well as the lower bound in the finite
Möller assertion, and also verify the separately named squarefree
positivity assertion on this interval.

The same script checks every instance of the published odd-prime
doubling identity whose indices lie in the reviewed interval. Finally,
it records the negative correction

\[
e_{30}-h_{30}=-4093/40320,
\]

so squarefree positivity alone cannot be passed to the full canonical
mean merely by declaring the remaining correction positive. These are
finite corollaries of already reviewed exact values, not a universal
sign theorem or catalogue acceptance.

## Retrieval record

The web retrieval references used during this audit are recorded for
the parent reviewer; the URLs above are the durable public references.

| Claim or location | Retrieval reference |
| --- | --- |
| OEIS definition and historical status | `turn187896713search0`, `turn697141371search0` |
| Gong publisher abstract | `turn383613516search0` |
| Published paper Conjecture 1 | `turn697141371view1` |
| Published paper P3–P5 and Gong remark | `turn166019963view0`, `turn187282915search2` |
| Published Theorem 4 and signed partitions | `turn697141371view0` |
| Published odd-prime Theorem 5 | `turn340346132view3` |
| Published Lemma 21 | `turn230161070view0` |
| Preprint Theorem 6 and original correct formulas | `turn457944929view0` |
| Survey sentence, inspected page image | `turn812058113view2` |
| Möller publisher metadata and access limit | `turn260022118view1` |

The published PDF's extracted text contains occasional transcription
errors in formulas and table entries. The preprint and exact matching
normalization were used to resolve those, not an unverified search
snippet. No paid access, login, or other project repository was used.
