# A certificate for the cubic-lattice connective constant

**Theorem.** Let $c_n$ count $n$-step nearest-neighbour self-avoiding walks from the origin in $\mathbb Z^3$, and let $\mu_3=\lim c_n^{1/n}$. Then
$$
3\ \le\ \mu_3\ \le\ \frac{4726719}{1000000}=4.726719.
$$
The upper endpoint comes from an exact inequality on 229,530,081 states. The lower endpoint is elementary. Each of the $3^n$ walks using only the three positive coordinate directions is self-avoiding, since its coordinate sum strictly increases. The exact value remains open. The calculation does not improve or recompute the published lower bound 4.572140.

## Reproduction

From this directory, with Python 3.12 and NumPy installed, run

~~~sh
python3.12 -B run.py
~~~

The program uses one computation thread, runs offline, and rebuilds both the graph and the witness. The audits run automatically. A failed check raises an error before the interval is printed. The last line of a successful run is identical to **claim.json**.

~~~json
{"interval": ["3", "4726719/1000000"]}
~~~

The complete single-thread run on an arm64 host with CPython 3.12.8 took **152.6 seconds wall time** (151.9 s user CPU) and **1,384,267,776 bytes peak RSS** (1.38 GB). These measurements include both audits, graph generation, witness construction and every certificate row. Its maximum exact residual $q(Tv)(s)-pv(s)$ was **−122,693**. Two re-runs in the project's Docker sandbox on the same host took 214 and 223 seconds. Timing on a slower public runner has not been measured.

## Why the walk count is an upper bound

Start with the empty word. Store step directions in chronological order. Before moving, refuse each direction that leads to a vertex of the stored path. After an allowed move, append that direction and keep a suffix. Translations and signed axis permutations are changes of coordinates only.

**Soundness needs only the suffix invariant.** Initially the stored path is the origin. Appending the actual step and deleting an initial segment leaves a true suffix of the physical walk, in the current coordinates. Thus all refused vertices have actually been visited. Every next step of a self-avoiding walk is accepted. Induction proves containment of all self-avoiding walks regardless of whether this forgetting rule detects every short loop.

**Exactness of the chosen memory rule.** Fix $K=18$. A suffix of $a$ steps and endpoint Manhattan distance $d$ is eligible when $a+d\le K$. Store the longest eligible suffix. Deleting an end step reduces $a$ by one and changes $d$ by at most one. Eligibility therefore passes to all substrings. Appending a step cannot decrease $a+d$ for a previous starting vertex, so previously discarded starts never regain eligibility. Returning on the next step to a vertex of age $a$ would close a loop of length $a+1$. If $a+1\le K$, that start is currently at distance one and is retained. Conversely, a nonempty stored path is self-avoiding, its endpoints differ, and its length is at most $K-1$. Any step it blocks would repeat a vertex within $K$ steps. This gives exactly the language excluding repeats up to $K$ steps apart. Every eligible self-avoiding word is reachable by reading it from the empty state, since all its prefixes are eligible.

## Symmetry and the exact row identity

Translate the oldest vertex to the origin. Name axes in order of first use, with the first occurrence of each axis positive. This gives one representative under the 48 signed permutations of the axes. Appending a step on a used axis has multiplicity one for each sign. When $j$ axes have been used, a new positive canonical axis stands for $2(3-j)$ physical directions. The geometric tests commute with the symmetry group, so every representative has the same multiset of successor classes. The matrix $T$ counts **physical directions**, including multiplicities.

For a nonempty state $s$, let $Fs$ be its canonical suffix after deleting the oldest step. A child $t$ of $s$ retains the whole appended word. Compare the same physical direction at the heads of $s$ and $Fs$, before either successor is recanonicalised.

1. **Blocked in both.** A move onto a vertex of $Fs$ contributes zero to both rows.
2. **Hits the oldest vertex.** Only $s$ blocks this move. There is at most one physical direction to that vertex. From $Fs$ the move is legal, since the path in $s$ is self-avoiding. Its successor $u_s$ retains the full extension of $Fs$. It has length $a=|s|$ and endpoint distance one, and $a+1\le K$. For $a=1$ this gives the one-step word.
3. **Full extension retained.** The successor from $s$ is its child $t$. From $Fs$ the corresponding full extension $Ft$ is eligible by substring closure. Thus the row difference in that direction is $x(t)-x(Ft)$.
4. **Oldest step discarded.** Both moves are allowed. The longest eligible suffix of the longer extension is already a suffix of the shorter one, so the two successors coincide.

In the third case, directions identified by symmetry give identical pairs of successor classes. Grouping them by the child of $s$ gives its physical multiplicity $m(s,t)$, even if deleting the oldest step changes which axes are used. The second case removes just the one physical direction, even if several directions from $Fs$ lead to the same class. Hence for any vector $x$,
$$
(Tx)(s)=(Tx)(Fs)
+\sum_{t\ \mathrm{child\ of}\ s}m(s,t)[x(t)-x(Ft)]
-\mathbf1_{\mathrm{close}}(s)x(u_s).
$$
At the empty start $s_0$, $(Tx)(s_0)=6x(+x)$.

## Constructing the rows

**Graph** generates the chronological prefix tree in order of length and then lexicographically within a layer. For a proposed child $se$, the existing child mask of $Fs$ tests the corresponding full extension of the suffix. This checks intersections with all vertices except the oldest. The displacement tests the oldest vertex and the budget of $se$ itself. These conditions are necessary and sufficient. If the move closes at the oldest vertex, its rank in the suffix's child mask gives $u_s$. At age 17 every endpoint is a neighbour of the oldest vertex, and the constructor checks the closing direction in the suffix mask.

The frame table expresses directions of $s$ in the canonical coordinates of $Fs$. An axis new to the suffix becomes its next positive canonical axis. Deleting the first step, always $+x$, removes an axis exactly when $x$ was used once. The other suffix axes keep their first-use ordering.

Children occupy consecutive indices. For a child $t$ of $s$, $Ft$ is a child of $Fs$, so a three-bit rank suffices to locate it from the first-child offset of $Fs$. The same byte holds one plus the closing rank, or zero for no closing move. Child offsets are sampled every 32 rows, with a one-byte difference within each group. Shallow suffix links are stored directly. Deeper links are reconstructed from the stored ranks in batches of descendants. Given layer sizes allocate arrays; the generator checks that it fills each allocation exactly. For the terminal layer, the parent age is $K-2$. Its endpoint distance is positive, even, and at most two, hence exactly two. A retained final step must move to distance one, with at most two choices. The terminal closing rank is therefore zero or one. At even ages the two endpoints have the same lattice parity, so a closing move is impossible and the suffix-link rank also fits in a four-bit field. The terminal codes use four bits per word, three for the suffix link and one for the closing rank. For its directory, each pair of consecutive rows uses six bits for the even row's local offset and two bits for its degree, from which the odd offset follows. Construction checks the packing bounds. The small audits exercise both terminal encodings.

**Graph.corrections** evaluates the two non-parent terms of the identity by summing consecutive child contributions and subtracting the closing contribution.

## Finding the witness and checking it

**The search heuristics are irrelevant to the proof.** Any strictly positive integer vector that passes the last read-only check proves the same bound. A poor starting guess could cause an explicit failure but cannot justify printing a false bound.

The deterministic search fixes the root weight at 54,000 during the warm start. It estimates the suffix differences $v(Fs)-v(s)$ from the leaves upward using the row identity, then builds proposed weights from the root downward. It uses 12, 4, 2 and 6 relaxation sweeps through maximum ages 12, 14, 16 and 17 respectively. New layers are seeded from their shorter suffixes with a discount for a closing move. Two rounded integer power steps smooth the candidate. Three further steps compute $w\leftarrow Tw+\mathbf1$ exactly. The latter weights are encoded as a table value indexed by a 16-bit integer plus a signed byte. An entry too far from its table value is recentered, and its exact offset is range-checked. The last pass sees the reconstructed integer weights.

In a tuning run with five full-depth relaxation sweeps, two subsequent rounded power steps gave a maximum row ratio rounded upward to 4.728115, enough for a 4.7285 cap. A third gave 4.727304, enough for both 4.7280 and 4.7275. The schedule above uses exact refinement to reach the fixed tighter endpoint.

**The final test.** The program marks the arrays backing the witness non-writable. With $p=4726719$ and $q=1000000$, **maximum_row_residual** checks positivity and computes $q(Tv)(s)-pv(s)$ at the start and every other state. For each successive length it recovers the exact sum at $Fs$ and adds the row difference above. To save memory it stores
$$
r(s)=(Tv)(s)-\left\lfloor472665\,v(s)/100000\right\rfloor .
$$
Every stored $r$ must lie in $[-256,255]$. The low byte and a sign bit recover it exactly. Subtract 256 from the unsigned low byte if the sign bit is set. Adding it back to the same integer floor recovers the exact row sum. The reference fraction affects only storage. The verifier writes scratch buffers, preserves the graph and witness, checks contiguous coverage of every layer, and returns the maximum integer residual and total number of rows. Printing the fixed claim requires full coverage and a nonpositive maximum.

**Growth lemma.** By positivity of $T$ and $v_{\min}=\min_s v(s)>0$,
$$
c_n\le (T^n\mathbf1)(s_0)
\le (T^nv)(s_0)/v_{\min}
\le (p/q)^n v(s_0)/v_{\min}.
$$
The first comparison uses the suffix invariant, and the start row counts all six first steps. Taking $n$th roots and passing to the limit proves the theorem. This argument also covers transient and blocked states.

## Integer ranges

- For an eligible path, $d\le\min(a,18-a)\le9$. A trial move has Manhattan norm at most ten. Biased coordinates and axis counts fit five bits each; the frame number is below 48. Layer indices fit uint32, since the largest layer has 81,100,527 states. An offset within a 32-row group is at most $31\cdot6=186$.
- The warm-start magnitudes and smoothed weights are bounded by 65,535. At a parent the child multiplicities sum to at most six. Their total magnitude plus a closing term is at most $7\cdot65535$ before normalisation. Integer normalisations use signed 64-bit or Python integers where needed. The smoothing lookup covers every possible row sum from zero to $6\cdot65535$. The new weight and signed remainder are checked before narrowing.
- Starting the exact powers with $v\le65535$, three applications of $Tv+\mathbf1$ give $v\le6^3\cdot65535+43=14,155,603$. Table construction and recentering use signed 64-bit arithmetic. The coarse index and signed adjustment are checked before storage. Even for arbitrary admissible final encoding fields, the last table entry plus 127 is below seven million. Thus the final checker can rely on the representation bounds independently of convergence of the search.
- The magnitude of a child difference is at most the maximum positive weight. Each parent's weighted difference sum and closing subtraction fit signed 32-bit arithmetic, even using the conservative 14,155,603 bound. The region-wide prefix sums use signed 64-bit integers; $229530081\cdot6\cdot14155603<2^{63}$. The final row sums are at most $6\cdot14155603$. Computing $q(Tv)$, $pv$, and the storage reference times $v$ uses signed 64-bit or Python integers. Each is below $10^{14}$. The nine-bit remainder is checked before packing.
- In the small-graph count audit, each input to the tenth multiplication counts at most $6\cdot5^8$ nine-step walks. The next row sum and each parent's difference correction therefore fit signed 32 bits. The independent audit sums also use Python integers. Elapsed times and memory statistics do not enter the certificate.

## Embedded audits

For $K=8,10,12,14$ the coordinate oracle uses ordinary tuples and dictionaries, tries all six physical moves, trims by direct Manhattan distances and renames axes independently. At every state the program compares its weighted row sum with the compressed product on a nonconstant seeded integer vector. A second small positive vector checks the final evaluator's maximum residual against the oracle. At $K=12$, anchor age 6 and anchor batches of 17 force the suffix-link reconstruction across multiple batches; all 46,562 rows are checked. Across the four graphs the weighted comparisons cover 809,657 rows.

All four graphs also reproduce the expected root counts through length ten. For $K\ge10$ they are 6, 30, 150, 726, 3,534, 16,926, 81,390, 387,966, 1,853,886 and 8,809,878. For $K=8$ the first nine agree and the tenth is 8,858,118, an excess of 48,240 closed ten-step walks.

On the actual $K=18$ graph the same oracle checks 141 sampled rows at ages 1–12 and 440 at ages 13–17. The sample includes boundary indices and a fixed-seed selection. It checks child counts along decoded paths, suffix links, and complete weighted rows reconstructed through their shorter suffixes. These coordinate comparisons sample the large graph. The final supersolution inequality is evaluated at **every** state.

**Review test outside the program.** During review a separate script reused **Graph** and **Graph.corrections** from this file on the full $K=18$ graph to compute the root counts $(T^n\mathbf1)(s_0)$ for $n\le20$ modulo the primes 65521, 65519 and 65497, and combined them by the Chinese remainder theorem. The results equal the published self-avoiding walk counts $c_1,\dots,c_{19}$ (for example $c_{19}=10{,}576{,}033{,}219{,}614$), and at $n=20$ give $49{,}988{,}070{,}249{,}534=c_{20}+70{,}742{,}410{,}800$, the excess being the number of rooted, directed 20-step self-avoiding polygons, the only non-self-avoiding walks a memory-18 rule can accept at that length. This test is evidence for the row construction on the large graph. It is not part of the proof and is not repeated by run.py, since it takes about seven minutes.

## Prior work and provenance

Pönitz and Tittmann, *Electronic Journal of Combinatorics* **7** (2000), R21, used finite-memory walk automata and obtained the cubic upper bound 4.7387. Alm, *Combinatorics, Probability and Computing* **2** (1993), 115–136, gives the general transfer-matrix approach to connective-constant upper bounds. The contribution here is the memory-18 computation with a compressed trie and suffix links, together with a reproducible exact integer certificate.

Hara, Slade and Sokal, *Journal of Statistical Physics* **72** (1993), 479, with erratum **78** (1995), 1187, give the cited lower bound 4.572140. Clisby's 2013 numerical estimate is 4.684039931(27). Neither figure enters the verification. The implementation incorporates no external data files, saved eigenvector or third-party source code. NumPy supplies the array operations; the supplied small walk counts are embedded audit checks.

The search, program and write-up were produced with the OpenAI Codex CLI (model gpt-6.2-astra), supervised and reviewed with Claude Code (model claude-opus-5-5).
