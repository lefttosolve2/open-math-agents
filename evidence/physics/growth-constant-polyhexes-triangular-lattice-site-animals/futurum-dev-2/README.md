# A lower certificate for the polyhex growth constant

**Theorem.** For fixed polyhexes (connected finite sets of sites of the triangular lattice, counted up to translation), the growth constant satisfies
\[
\lambda_H\ge 5.065,\qquad \lambda_H\in[5.065,\,5.91].
\]

Run `python -O run.py` with Python 3.12 and NumPy. The program builds the automaton and the witness in memory on one core, with no input files. On success its only stdout line, also the content of `claim.json`, is

~~~json
{"interval": ["5.065", "5.91"]}
~~~

The lower endpoint is checked by the program. The upper endpoint is the citation the problem permits: Vöge and Guttmann, *On the number of hexagonal polyominoes*, Theoret. Comput. Sci. **307** (2003), 433–453, prove \(\lambda_H\le 5.9047<5.91\). The previous refereed lower bound is 4.8049 (same paper). Other open pull requests on this problem (claim values only): 5.052632, 5.032, 5.026. The numerical estimate \(\lambda_H\approx5.1831\) is not used.

## Geometry and normalization

Sites are integer pairs \((x,y)\); the six neighbours of a site are obtained by adding \(\pm(1,0)\), \(\pm(0,1)\), \(\pm(1,-1)\). This is the triangular lattice, and its site animals are the polyhexes. Planar translations add one integer pair to every site.

Quotient by the translation \((W,-1)\), with \(W=23\). The integer \(t=x+Wy\) identifies a site of the quotient, because two pairs with the same \(t\) differ by a multiple of \((W,-1)\). The neighbours of \(t\) are \(t\pm1\), \(t\pm W\), \(t\pm(W-1)\); for \(W\ge3\) these are six different sites. Quotient translations shift \(t\). A finite nonempty cylinder animal has a unique translate whose smallest site is \(t=0\).

Write \(H_W(n)\) for the number of connected \(n\)-site sets of the cylinder up to translation and \(H(n)\) for the planar count. For each normalized cylinder animal choose a spanning tree by breadth-first search from site 0 with a fixed neighbour order. Fix a planar lift of the root and lift each tree edge from its already lifted parent. Distinct tree vertices are distinct cylinder sites, so the lifted set is a connected planar set with exactly \(n\) sites, and its projection is the original animal. If two lifted sets are planar translates, their projections are cylinder translates, hence equal by normalization. Therefore \(H_W(n)\le H(n)\).

## Words, exact update and legality

Sites are decided one at a time in the order \(t=1,2,\ldots\); site 0 is occupied. Just before site \(t\) is decided, the *boundary word* lists the \(W\) sites \(t-W,\ldots,t-1\), oldest first. Entry zero means "not a retained contact"; equal positive labels mean "one block". The new site \(t\) has exactly three earlier neighbours: \(t-W\) (position 0), \(t-W+1\) (position 1) and \(t-1\) (position \(W-1\)). Unlike the honeycomb case, consecutive boundary positions are themselves adjacent sites.

There are two choices \(q\in\{0,1\}\) per step. `exact_successor` implements the update for an arbitrary word, including words that carry only partial information about the past:

1. If \(q=1\), give site \(t\) a fresh label \(W+1\) and relabel with it the whole blocks of the occupied contacts among positions 0, 1 and \(W-1\).
2. Drop position 0, shift, and append the new site's label (or 0 if \(q=0\)).
3. The update is *legal* when the dropped contact was vacant or its (possibly relabelled) label still occurs in the output word. With \(q=1\) and position 0 occupied this always holds, because the new site carries the label.

The update never uses the adjacency of two consecutive contacts carrying different labels. Ignoring a true adjacency can only reject more; it never claims a connection.

## The automaton and its complete audit

The soundness-critical part of `run.py` begins at `decode`. A state ID means exactly the word returned by `decode`, which reads four literal arrays: a sorted list of contact masks (bit \(j\) = position \(j\)), the first ID of each mask, an offset into a code table, and the code table of 64-bit integers. An ID belongs to the mask whose ID range contains it; its code holds one 4-bit label per maximal run of consecutive set bits of the mask, oldest run in the lowest nibble. All contacts of a run therefore share a label (they are genuinely adjacent sites), and a zero nibble decodes as vacant. The source words and the target words of the audit are read by this same function. ID 0 is the rejecting sink and must decode to the all-zero word; the seed must decode to a word whose only contact is the newest position (the history is site 0 alone). `validate_table` checks the array types, that the first-ID list starts at 0 and is strictly increasing, and that every code lookup of every ID is in range.

A heuristic generator chooses the catalogue of states and proposes one successor ID per state and choice. A stored successor may be the sink, or a *weakening* of the exact successor: a word with some contacts removed and some blocks split. **The audit visits every live ID and both choices of the final arrays** (95,999,998 state/choice pairs) and raises unless

- an illegal exact update goes to the sink (a legal one may also be rejected);
- every positive entry of the target word sits at a positive entry of the exact word (no invented contact);
- all target positions carrying one target label carry one exact label (no invented connection);
- every label of the exact word occurs at a position retained by the target (no forgotten block).

It also checks that every live word is nonempty (decoded labels are 4-bit values, so they never collide with the fresh label \(W+1=24\)), and that the number of pairs checked equals twice the number of live IDs. The successor array is read-only from before the audit until the program ends.

## Why accepted words give animals

Let the actual set consist of site 0 and the sites chosen so far. Three invariants hold for every non-sink state reached: (i) every retained contact is an occupied site; (ii) contacts with equal positive labels lie in one connected component of the actual set; (iii) every component of the actual set contains a retained contact. The seed satisfies them. In an exact update with \(q=1\) the three joins use true edges, so (ii) is kept, and the new site is retained. Dropping position 0 threatens (iii) only for the component \(C\) of the dropped contact: legality says its label occurs elsewhere in the output, and by (ii) that contact lies in \(C\). If \(C\) had other retained contacts under different labels they are still there. A weakening keeps (i) and (ii) because it only removes contacts and claims, and it keeps (iii) because each exact label survives at some retained position, and every component had a retained contact carrying some exact label. Rejecting a word that could physically be completed only lowers the count.

*Closing.* After any accepted prefix ending at site \(t-1\), append the \(W\) sites \(t,\ldots,t+W-1\). They form a path. Every retained contact \(c\in[t-W,t-1]\) is adjacent to \(c+W\) in the suffix, so by (iii) the result is connected. It has \(1+k+W\) sites, where \(k\) is the number of occupied choices. No automaton transition is used for the suffix.

*Distinctness.* The finished set is normalized (smallest site 0). Its largest site is \(L+W\) for prefix length \(L\), so \(L\) and then every choice bit can be read off. Each state has one successor per choice, so the choice sequence determines the path. Different accepted choice sequences give different normalized cylinder animals.

## The row inequality

Let \(E\) and \(B\) be the 0/1 matrices of the vacant and occupied choice on live IDs (a successor equal to the sink contributes nothing). `verify` receives \(W+1\) nondecreasing cut points starting at 1 and ending at the number of IDs, which split the live IDs into bands, and it raises unless the vacant successor of every ID lies in a strictly earlier band or is the sink. Hence \(E\) is nilpotent, and
\[
Q(z)=\sum_{j\ge0}E^j\,zB
\]
is a finite sum which counts "zero or more vacant steps, then one occupied step" with weight \(z\) per new site. A choice sequence ending with its \(k\)-th occupied step has a unique decomposition into such pieces, so \([Q(z)^k\mathbf 1]_s\) is \(z^k\) times the number of accepted choice sequences of that kind from the seed \(s\).

Suppose \(x\ge0\), \(x_0=0\) at the sink, \(x_s>0\), and \(Q(z)x\ge x\). Then \(Q(z)^kx\ge x\) for all \(k\) by nonnegativity, so \([Q(z)^k\mathbf 1]_s\ge x_s/\max_i x_i>0\). By closing and distinctness,
\[
\sum_{n}H_W(n)z^n\ \ge\ z^{1+W}\sum_{k\ge0}[Q(z)^k\mathbf 1]_s=\infty,
\]
so the planar series diverges at \(z\) too. Since \(\lambda_H=\lim H(n)^{1/n}\) exists, \(\lambda_H<1/z\) would make \(H(n)z^n\) eventually bounded by a convergent geometric series. Hence \(\lambda_H\ge1/z\). The argument allows zero entries of \(x\) and a reducible graph.

`verify` proves \(Q(z)x\ge x\) row by row in band order. Because \((Qx)_i=z\,x_{B(i)}+(Qx)_{E(i)}\) and \(E(i)\) lies in an earlier band (or is the sink, where both sides vanish), the *short test* \(z\,x_{B(i)}+x_{E(i)}\ge x_i\) suffices by induction. Rows failing the short test (82,709 in the measured run) get the *long test* \(\sum_{j<W}z\,x_{B(E^j(i))}\ge x_i\), following the vacant chain; this sum is at most \((Qx)_i\).

## Rounding analysis

`main` passes the exact rational \(1013/200\) from the fixed decimal string. The witness \(x\) is the binary32 array itself; its entries are exact reals and convert exactly to binary64. `verify` rechecks ID bounds, array shapes, the absorbing sink, the seed, finiteness, nonnegativity, \(x_0=0\) and \(x_s>0\). Numerator and denominator are below \(2^{53}\) and convert exactly.

Write \(\downarrow a\) for one binary64 step toward zero **after** an operation rounded to nearest. For nonnegative operands this is a lower bound for the exact result, including at ties and under underflow, and zero stays zero. The program sets \(z_-=\downarrow(d/N)\le d/N\) and computes \(\downarrow(\downarrow(z_-x_{B(i)})+x_{E(i)})\) for the short test and \(A\gets\downarrow(A+\downarrow(z_-x_{B(\cdot)}))\) for the long test. By monotonicity each computed value is at most the exact expression at \(z=d/N\), and it must be at least the stored \(x_i\). The proof relies only on correctly rounded IEEE-754 binary64 addition, multiplication and division and on `nextafter`; no transcendental function, eigenvalue routine or accuracy assumption enters the accepted inequality.

Everything before `decode` in the file (training on width 18, the choice of masks and of label partitions per mask, the fallback successors, the warm start and the power iteration) only proposes arrays. Errors there can make the run fail, never make it accept a false statement. On another platform the proposal may differ slightly; it must then pass the same audit and the same row test at the same fixed threshold.

## Measured run

Python 3.12.8 and NumPy 2.5.5 on macOS/arm64, one thread, `python -O -B run.py` under the system `time -l`. Width 23, training width 18, 60 warm-up and 130 further iterations. The graph has **47,999,999 live states** plus the sink; the audit checked **95,999,998 state/choice pairs**.

| Measurement | Result |
|---|---:|
| Graph construction | 58.6 s |
| Audit finished at | 102.8 s |
| Whole run, native, exit 0 | 121.5 s wall |
| Peak RSS, native | 1,132,265,472 bytes (1.13 GB) |
| Docker sandbox with the checker's options (python:3.12-slim, NumPy 2.2.6, linux/aarch64, 1 CPU, 2 GB, no network, read-only) | 164 s wall, 863,035,392 bytes peak RSS, exit 0 |

The Docker run produced the same number of live states and the same number of long-test rows (82,709) as the native run, and the same stdout line. The native timing was taken on the release code before docstrings were added to five functions; no executable statement changed afterwards.

## Falsification tests

All tests below were run by the supervisor; the test programs share no code with `run.py` except the functions under test.

- **Brute force counts.** A set-based enumerator reproduces the planar counts 1, 3, 11, 44, 186, 814, 3652, 16689 and gives cylinder counts for widths 2–7 (for example width 5: 1, 3, 11, 44, 182, 750, 3072, 12528), which agree with the planar counts below the width and fall below them from size \(W\) on.
- **`exact_successor` versus actual components.** For widths 3–7 and every choice word of length up to 10–12 that stays legal (16,747 words), the word obtained by iterating `exact_successor` from the seed equals the partition of the window by connected components of the actual cylinder site set computed with Python sets; the legality flag equals "no actual component leaves the window" for both choices at every such word; every closed set is connected, and the number of closed sets of each size does not exceed the brute-force cylinder count.
- **Pruned automata.** For widths 6–12 with tiny budgets (30 to 1,500 states, so that 17 to 967 edges are genuine contact-dropping weakenings) the generator's graph passed `audit`, and every accepted prefix up to length 12–14 (**84,154 visits**) was replayed with sets: invariants (i)–(iii) held, the closed set was connected, and no closed set occurred twice.
- **Row test against exact arithmetic.** On the same small graphs the critical rate \(\min_i (\sum_j x_{B(E^j i)})/x_i\) of the binary32 witness was computed with `fractions.Fraction`; `verify` accepted a rate about \(10^{-9}\) below it and raised about \(2\cdot10^{-9}\) above it, at every width.
- **Mutations of the release under `python -O`**, each a one-edit copy at full size, each exiting non-zero with empty stdout: threshold raised to 5.0725 (row certificate failed); the seed's vacant edge redirected to the seed (invented occupied contact); the generator's legality rule disabled (edge survives illegal update); the generator joining all blocks on an occupied step (invented connection); the occupied edges of the last 1,000 states redirected to the seed (lost exact block). A sixth edit to the generator turned out to be unreachable, changed nothing and passed; it is not counted as a test.
- **Strongest rate.** The same witness passes the row test at 5.0701 and fails at 5.07015. The numerical rate of this graph is about 5.07016. The release claims 5.065 to leave room for platform differences in the proposal stage.

## Caveats

- The bound is for one explicit pruned automaton on one twisted cylinder. Neither the full width-23 cylinder rate nor optimality of the catalogue is claimed, and the exact value of \(\lambda_H\) stays open.
- The certificate is a computation: it relies on the Python/NumPy integer indexing and IEEE-754 binary64 behaviour described above. The witness is regenerated at run time rather than stored, so the fixed threshold 5.065 is deliberately below the best rate the witness passed (5.0701).
- The run needs about 1.1 GB and two to four minutes; it is close to, but inside, the stated limits.

## Provenance

produced with the OpenAI Codex CLI (model gpt-6.2-astra), supervised and reviewed with Claude Code (model claude-opus-5-5)

Division of work: Codex wrote the feasibility study, the catalogue and proposal code, `decode`, `exact_successor`, `check_ids`, `validate_table` and `audit`. Codex's session ended before its release candidate had passed; its `verify` combined the directed test with an integer-quantized witness that failed on small entries. The supervisor (Claude Code) replaced `verify` by the directed-rounding row test documented above, chose the final width, budget, step count and threshold, wrote this README, and ran the tests listed here.
