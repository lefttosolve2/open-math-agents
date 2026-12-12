# A certified lower bound for the growth constant of polycubes

**Theorem.** Let \(A_3(n)\) be the number of fixed polycubes with \(n\) cells (finite face-connected sets of cells of \(\mathbb Z^3\), counted up to translation) and \(\lambda_3=\lim_n A_3(n)^{1/n}\). Then
\[
\lambda_3\ \ge\ 7.2259 ,\qquad \lambda_3\in[\,7.2259,\ 9.3835\,].
\]

Run `python -I run.py` with Python 3.12 and NumPy. The program builds everything in memory on one core and reads no files. On success its only stdout line, which is also the content of `claim.json`, is

~~~json
{"interval": ["7.2259", "9.3835"]}
~~~

The lower endpoint is what the program checks. The upper endpoint is the citation the problem statement permits: Barequet and Shalah, *Improved upper bounds on the growth constants of polyominoes and polycubes*, Algorithmica **84** (2022), prove \(\lambda_3\le 9.3835\). The best earlier lower bounds are \(6.3795\) (same paper, from the count \(A_3(19)\)) and \(6.5542\) (from the unrefereed count \(A_3(22)\) listed in OEIS A001931); no counts are used here. Other open pull requests on this problem (claim values only): \([6.3795,\,9.0781]\), \([6.3795,\,9.006]\) and our own earlier \([7.038,\,9.3835]\); the lower end proved here is above all of them, the upper end is not improved here. The numerical estimate \(\lambda_3\approx 8.34\) is not used.

The existence of the limit \(\lambda_3\) is classical (concatenation gives \(A_3(m)A_3(n)\le A_3(m+n)\) and \(A_3(n)\le C^n\), then Fekete's lemma; this is Klarner's 1967 argument for polyominoes, which works in every dimension) and is taken from the problem statement.

## 1. A twisted cylinder

Fix integers \(1<a<b\); the program uses \(a=18\), \(b=23\). Let \(\varphi(x,y,z)=x+ay+bz\), a surjective group homomorphism \(\mathbb Z^3\to\mathbb Z\). The *cylinder* is the graph on \(\mathbb Z\) in which \(t\) is adjacent to \(t\pm1\), \(t\pm a\), \(t\pm b\) (six different sites). \(\varphi\) maps the six lattice neighbours of a cell onto the six cylinder neighbours of its image. Translations of the cylinder are the shifts of \(t\); a finite nonempty cylinder animal (connected finite set of sites) has exactly one translate whose smallest site is 0, called *normalized*. Let \(H(n)\) be the number of normalized cylinder animals with \(n\) sites.

**Lemma 1.** \(H(n)\le A_3(n)\).

*Proof.* Let \(P\) be a normalized cylinder animal. Take the breadth-first spanning tree of \(P\) from site 0 with the fixed neighbour order \(+1,-1,+a,-a,+b,-b\). Put \(\ell(0)=(0,0,0)\) and, for a tree edge from \(p\) to \(p+g\), put \(\ell(p+g)=\ell(p)\pm e_i\), where \(g=\pm1,\pm a,\pm b\) selects \(i=1,2,3\) and the sign. By induction \(\varphi(\ell(t))=t\), so different sites get different cells; the \(n\) cells \(\ell(P)\) are connected through the lifted tree edges. Thus \(\ell(P)\) is a polycube with \(n\) cells and \(\varphi(\ell(P))=P\). If \(\ell(P')=\ell(P)+v\) for two normalized animals, then \(P'=P+\varphi(v)\); both have smallest site 0, so \(P'=P\). Hence \(P\mapsto\) (translation class of \(\ell(P)\)) is injective. ∎

## 2. Words, the exact update and legality

Site 0 is occupied and the sites \(1,2,\dots\) are decided one at a time. Just before site \(t\) is decided, the *boundary word* has \(b\) entries for the sites \(t-b,\dots,t-1\) (position \(j\) is site \(t-b+j\)). Entry 0 means "not a retained contact"; equal positive entries mean "one block". The earlier neighbours of \(t\) are \(t-b\) (position 0), \(t-a\) (position \(b-a\)) and \(t-1\) (position \(b-1\)).

For a choice \(q\in\{0,1\}\) the function `exact_successor` does the following to an arbitrary word whose labels are at most \(b\):

1. If \(q=1\): every contact whose label equals the label of an occupied contact among positions \(0\), \(b-a\), \(b-1\) is relabelled with the fresh label \(b+1\).
2. Position 0 is dropped, the word is shifted, and the new last entry is \(b+1\) (if \(q=1\)) or 0.
3. The update is *legal* when the dropped entry was 0 or its (possibly relabelled) label still occurs in the output. For \(q=1\) with position 0 occupied this always holds.

## 3. The automaton and its audit

A state is a 64-bit key, and it *means* exactly the word that `decode` returns for it: the high bits are a mask of contact positions, each maximal run of consecutive set bits carries one label, the oldest run has label 1 and each further run reads a 4-bit label from the low bits (a zero nibble makes that run vacant). Only `MAX_RUNS - 1 = 5` nibbles are reserved; a run after the sixth reads a zero nibble and is therefore vacant in the word. The decoder is applied to the source and to the target of every edge, so no property of the encoding is assumed. State IDs index a sorted key table; ID 0 has key 0, decodes to the all-zero word and is the rejecting sink. The seed is the word whose only contact is the newest position (the history is site 0 alone).

A proposal stage fills a table with one successor ID per state and choice. It is the breadth-first closure of the seed under the exact update, **pruned**: a successor word with \(c\) contacts in \(r\) maximal runs is sent to the sink when \(c+2r>\) `SCORE_MAX` \(=20\) (so kept words have at most 6 runs; the block cap `MAX_BLOCKS = 15` is never reached and is inert). This keeps \(44{,}615{,}845\) live states of a cylinder whose unpruned automaton would be far too large for the limits. Pruning is sound because the proof allows any stored successor to be the sink, or any *weakening* of the exact successor, i.e. a word with some contacts removed and some blocks split: it only discards animals. In this release every non-sink edge happens to be the exact successor up to renaming of labels, but the proof below needs only what the audit checks; in particular the pruning rule itself is not trusted or re-checked, it only decides which edges go to the sink. **`audit` visits every live ID and both choices of the final, read-only arrays** (\(89{,}231{,}690\) pairs) and raises unless

- every source word is nonempty and has labels at most \(\min(15,b)\), so no label equals the fresh label \(b+1\);
- an illegal exact update goes to the sink;
- every positive entry of the target word sits at a positive entry of the exact word (no invented contact);
- all target positions with one target label carry one exact label (no invented connection);
- every label of the exact word occurs at a position retained by the target (no forgotten block);
- the number of checked pairs is twice the number of live IDs; the sink is absorbing; the seed and sink decode as stated.

## 4. Accepted words give cylinder animals

Let the *actual set* be site 0 together with the occupied sites decided so far. For every non-sink state reached from the seed:

- (i) every retained contact is an occupied site;
- (ii) contacts with equal positive labels lie in one connected component of the actual set;
- (iii) every component of the actual set contains a retained contact.

The seed satisfies them. In an exact update with \(q=1\) the new site is joined to the blocks of its occupied earlier neighbours along true cylinder edges, which keeps (ii), and the new site is a retained contact of its own component. Dropping position 0 endangers (iii) only for the component \(C\) of the dropped contact; legality says its label occurs in the output, and by (ii) that contact lies in \(C\). A weakening keeps (i) and (ii), since it only removes contacts and claims, and keeps (iii), since every exact label survives at a retained position and every component had a retained contact carrying some exact label. Sending a word to the sink only loses animals.

*Closing.* After an accepted sequence of choices for the sites \(1,\dots,L\), add the \(b\) sites \(L+1,\dots,L+b\). They form a path, and every retained contact \(c\in[L+1-b,L]\) is adjacent to \(c+b\) on that path, so by (iii) the union is connected. It is a normalized cylinder animal with \(1+k+b\) sites, \(k\) being the number of occupied choices.

*Distinctness.* The largest site of the closed animal is \(L+b\), which gives \(L\), and then the occupancy of the sites \(1,\dots,L\) gives every choice. The automaton is deterministic, so different accepted choice sequences give different normalized animals.

## 5. The row inequality

Let \(E\) and \(B\) be the 0/1 matrices of the vacant and of the occupied choice on the live IDs (an edge into the sink contributes nothing). `verify` receives \(b+1\) nondecreasing cut points from 1 to the number of IDs, which split the live IDs into bands, and raises unless the vacant successor of every ID is the sink or lies in a strictly earlier band. Hence \(E\) is nilpotent and
\[
Q(z)=\sum_{j\ge0}E^{j}\,zB
\]
is a finite sum, counting "some vacant steps, then one occupied step" with weight \(z\). A choice sequence that ends with its \(k\)-th occupied step splits uniquely into \(k\) such pieces, so \([Q(z)^k\mathbf 1]_s\) is \(z^k\) times the number of accepted sequences of that kind from the seed \(s\).

**Lemma 2.** If \(z>0\), \(x\ge0\), \(x_s>0\) and \(Q(z)x\ge x\) entrywise, then \(\lambda_3\ge 1/z\).

*Proof.* By nonnegativity \(Q(z)^kx\ge x\) for all \(k\), so \([Q(z)^k\mathbf 1]_s\ge x_s/\max_ix_i>0\). By closing, distinctness and Lemma 1,
\(\sum_nA_3(n)z^n\ge\sum_nH(n)z^n\ge z^{1+b}\sum_{k\ge0}[Q(z)^k\mathbf 1]_s=\infty\). If \(\lambda_3<1/z\), then \(A_3(n)z^n\) would be bounded by a convergent geometric series for large \(n\). ∎

`verify` proves \(Q(z)x\ge x\) at \(z=1/7.2259\) row by row in band order. Since \((Qx)_i=z\,x_{B(i)}+(Qx)_{E(i)}\) and \(E(i)\) is the sink (where \(x=0\)) or lies in an earlier band, the *short test* \(z\,x_{B(i)}+x_{E(i)}\ge x_i\) suffices by induction over the bands. A row failing the short test gets the *long test* \(\sum_{j<b}z\,x_{B(E^j(i))}\ge x_i\), whose left side is a partial sum of \((Qx)_i\).

## 6. Rounding analysis

The threshold is the exact rational `Fraction("7.2259")`; numerator and denominator are below \(2^{53}\) and convert exactly to binary64. The witness \(x\) is a binary32 array; its entries are exact reals and convert exactly to binary64. `verify` rechecks the ID bounds, the absorbing sink, the seed, finiteness, nonnegativity, \(x_0=0\) and \(x_s>0\).

Write \(\downarrow v\) for one binary64 step toward zero applied **after** an operation rounded to nearest. For nonnegative operands this is a lower bound of the exact result (also at ties and under underflow; zero stays zero). The program uses \(z_-=\downarrow(\mathrm{den}/\mathrm{num})\le z\), the short test \(\downarrow(\downarrow(z_-x_{B(i)})+x_{E(i)})\ge x_i\) and the long-test accumulation \(S\gets\downarrow(S+\downarrow(z_-x_{B(\cdot)}))\). By monotonicity every computed left side is at most the exact one. Only correctly rounded IEEE-754 binary64 multiplication, addition, division and `nextafter` are relied on; no eigenvalue routine or transcendental function enters an accepted inequality. All graph checks are integer comparisons.

Everything between the two "soundness-critical" parts of the file (the encoder, the breadth-first search, the edge table, the power iteration) only proposes arrays. An error there can make the run fail, never make it accept a false statement.

## 7. Measured run

Python 3.12.8 and NumPy 2.5.5 on macOS/arm64, one thread, `python -O -B -I run.py` under the system `time -l`. Cylinder \((a,b)=(18,23)\), pruning threshold 20, 100 power iterations. The graph has **44,615,845 live states** plus the sink; the audit checked **89,231,690 state/choice pairs**; 23,318,014 rows needed the long test (in the pruned graph many rows have an occupied successor of very small weight, and the binary32 rounding of the witness then decides the short test; the long test is equally rigorous).

| Measurement | Result |
|---|---:|
| Graph proposal finished at | 134.4 s |
| Audit finished at | 169.3 s |
| Whole run, native, exit 0 | 185.2 s wall |
| Peak RSS, native (macOS accounting) | 2,260,533,248 bytes |
| Docker sandbox with the checker's options (python:3.12-slim, linux/aarch64, 1 CPU, 2 GB, no network, read-only) | 185.9 s, 936,439,808 bytes peak RSS, exit 0 |

Both runs printed the same number of live states and the same stdout line. The native RSS figure is larger than the Docker one because macOS keeps counting freed large blocks; the 2 GB limit of the sandbox was enforced in the Docker run. The largest live arrays are the key table and the successor table (357 MB each) and, after the key table is dropped, the two binary32 vectors (178 MB each).

**What changed with respect to our earlier contribution (\([7.038, 9.3835]\), cylinder \((14,19)\), unpruned).** Only three things: the cylinder is \((18,23)\); the proposal prunes by the rule \(c+2r\le 20\); the key layout reserves 5 label nibbles instead of \(\lfloor (b+1)/2\rfloor-1\), so that \(b=23\) fits in 64 bits. The audit, the row test and the proof are the same.

The parameters were chosen by experiments that are not part of the proof. In the unpruned automaton of the cylinder \((14,19)\) the product of the left and right eigenvectors decays roughly geometrically in the number of contacts and in the number of runs; 99.8 % of that weight sits on about 28 % of the states. Pruning by \(c+2r\) therefore costs little: on \((14,19)\) the rule \(c+2r\le19\) keeps 23 % of the states and gives 7.0149 instead of 7.0382. With pruning, larger cylinders become affordable. Rates found by bisection of the same row test (states in millions): \((15,20)\) unpruned 7.0911 (45.6); \((17,22)\), threshold 20: 7.1804 (27.8); \((18,23)\), thresholds 18, 19, 20: 7.1638 (13.3), 7.2006 (25.6), 7.2259 (44.6); \((19,24)\), 18: 7.1902 (19.1); \((20,25)\), 18: 7.2085 (26.9); \((22,28)\), 17: 7.2080 (28.3). The rate depends strongly on \(a\) (e.g. \((17,23)\) and \((19,23)\) at threshold 18 give 7.139 and 7.093).

## 8. Tests and falsification tests

The test program (not part of this folder; it shares only the functions under test with `run.py`) uses Python sets and brute force:

- **Counts.** A set-based enumerator reproduces \(A_3(n)=1,3,15,86,534,3481\) and, for eight small cylinders \((a,b)\), cylinder counts that never exceed them (e.g. \((3,7)\): 1, 3, 15, 74, 368, 1814, 8904).
- **Lemma 1.** For \((a,b)=(2,3),(2,5),(3,7)\) every normalized 6-site cylinder animal was lifted as in the proof: the lifts are connected, have 6 cells and are pairwise different up to translation (243, 895, 1814 polycubes).
- **`exact_successor` against true components.** For the eight small cylinders and every legal choice word up to length 11-12 (37,785 words) the word obtained by iterating `exact_successor` (with the labels renamed to 1, 2, ... between steps, as the automaton's keys do) equals the partition of the window by the connected components of the actual site set; the legality flag equals "every component keeps a site in the window" for both choices; every closed set is connected and normalized, no closed set occurs twice, and the number of closed sets of each size is at most the brute-force count.
- **Full pipeline at small size, unpruned and pruned.** For \((a,b)=(2,3),(2,5),(3,7),(4,9),(3,10),(4,11)\) without effective pruning, and for \((3,7),(4,9),(4,9),(3,10),(4,11),(8,11),(9,12),(10,13)\) with thresholds \(6,7,9,8,9,10,11,12\) and `MAX_RUNS` set to a third of the threshold (so that both the pruning and the shortened key layout are active), the graph of `propose_graph` passed `audit`, all decoded words were different, and every accepted prefix up to length 12-14 (79,999 visits) was replayed with sets: the stored word equals the partition of the window by true components, each closed set is connected, normalized and new, and each edge goes to the sink exactly when the set-based computation says "a component loses its last window site" or "the next word violates the threshold" (3,987 pruned edges were met).
- **Row test against exact arithmetic.** On the same graphs the critical rate \(\min_i(\sum_jx_{B(E^ji)})/x_i\) of the binary32 witness was computed with `fractions.Fraction`; `verify` accepted a rate \(2\cdot10^{-9}\) below it and raised \(3\cdot10^{-9}\) above it.
- **Mutations of the release under `python -O`**, each a one-edit copy, each exiting non-zero with no stdout line: the threshold raised to 7.226 (row certificate failed); the seed's vacant edge redirected to the seed (invented occupied contact); the legality filter of the proposal removed (edge survives illegal update); the occupied edges of the last 1,000 states redirected to the seed (lost exact block); the witness entry of the seed multiplied by 1.5 (row certificate failed); the proposal encoder giving all contacts one label (invented connection); one mask bit of one stored key flipped (invented occupied contact); `MAX_RUNS` lowered to 5, so that the key layout cannot hold the kept words (too many runs).
- **A mutation the run cannot see.** The proposal and the audit both call `exact_successor`, so an error in that function would not be caught by the run itself; it is covered by the brute-force comparison above. With position \(b-a\) replaced by \(b-a+1\) in `exact_successor`, the test program fails at its first cylinder.
- **Strongest rate.** Bisection of the same row test on the same witness gives about 7.225934; the release claims 7.2259, a relative margin of \(5\cdot10^{-6}\), far above the binary32/binary64 rounding effects (about \(10^{-7}\)).

## 9. Caveats

- The bound is the growth rate of one explicit, pruned finite automaton on one twisted cylinder; it is not claimed to be the growth rate of that cylinder's animals, and \(\lambda_3\) itself stays open. The upper endpoint is cited, not recomputed.
- The pruning rule and the parameters are heuristic choices; they affect only how good the bound is. The run takes about 3 minutes and 0.94 GB in the sandbox, which leaves a margin of a factor 3 in time and 2 in memory.
- The certificate is a computation: it relies on Python/NumPy integer indexing and on IEEE-754 binary64 arithmetic as described. The witness is regenerated at run time, so the fixed threshold is deliberately below the best rate the witness passed.
- The existence of \(\lambda_3\) is used as stated in the problem.

produced with Claude Code (model claude-opus-5-5)
