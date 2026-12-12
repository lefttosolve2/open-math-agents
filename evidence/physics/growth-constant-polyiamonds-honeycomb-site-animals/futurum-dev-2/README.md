# A lower certificate for the polyiamond growth constant

**Theorem.** For translation classes of edge-connected sets of unit triangles, the growth constant satisfies
\[
\lambda_T\ge 2.9845,\qquad \lambda_T\in[2.9845,3.62].
\]

Run `python -O run.py` with Python 3.12 and NumPy. The program constructs the automaton and witness in memory on one core. On success its only stdout line, also the content of `claim.json`, is

~~~json
{"interval": ["2.9845", "3.62"]}
~~~

The lower endpoint is checked by the program. The problem permits the upper endpoint by citation. Barequet, Rote and Shalah, EuroComb 2019, *Acta Mathematica Universitatis Comenianae* **88** (2019), 429–436, prove \(\lambda_T\le3.6108<3.62\). Bui, arXiv:2510.06806, also gives a hand proof of \(\lambda_T\le1+2z+3z^2=3.6107186\ldots\), where \(z\) is the positive solution of \(2z^3+z^2=1\).

## Geometry and normalization

Use the honeycomb site graph dual to the triangular tiling. Its vertices are \(L_{x,y},R_{x,y}\), for integers \(x,y\). The neighbors of \(L_{x,y}\) are \(R_{x,y},R_{x-1,y},R_{x,y-1}\). The two types are the two triangle orientations. Planar tiling translations add the same integer pair to the subscripts.

Quotient by the translation \((W,-1)\), with \(W=16\). The integer \(t=x+Wy\) identifies a pair in the quotient since two integer pairs with the same \(t\) differ by a multiple of \((W,-1)\). Thus \(L_t\) sees \(R_t,R_{t-1},R_{t-W}\). Quotient translations shift \(t\) by an integer, preserving type. A finite nonempty cylinder animal has a unique translated representative with first occupied pair at \(t=0\).

Write \(T_W(n)\) for the resulting cylinder count and \(T(n)\) for the planar count. For each normalized cylinder animal, choose a spanning tree by breadth-first search, using a fixed root and neighbor order, for example the first occupied vertex in pair/type order as root. Fix a planar representative of that root. Lift each tree edge from its already lifted parent. Its other endpoint projects to the prescribed child. Distinct tree vertices project to distinct cylinder sites, so the lifted set is connected and has exactly \(n\) cells. Its projection recovers the whole original site set. If two lifted sets are planar translates, their projections are cylinder translates and first-pair normalization makes them identical. This injection proves \(T_W(n)\le T(n)\); it requires lifting only the spanning tree.

## The automaton and its complete audit

The soundness-critical section at the end of `run.py` starts at `decode`. A state ID means exactly one row of a materialized byte table. In each of the first seven bytes the low and high nibbles are the literal labels of two successive contacts. The last two contacts each occupy one byte. This leaves room for label 16 at the newest contact. Its boundary word just before pair \(t\) lists \(R_{t-W},\ldots,R_{t-1}\), oldest to newest. Zero means vacant. Equal positive labels mean one block. The label names themselves carry no information. The source enumerator and the edge auditor both call the same `decode`. It reads the same literal label fields for either a source ID or a target ID. ID zero is the rejecting sink. The seed word has a single singleton at its newest position; the initial history occupies only \(R_0\).

There are four choices \(q=2\ell+r\), indicating whether to occupy \(L_t,R_t\), respectively. Here is the exact update of a word, including words whose labels encode only partial information about the past.

1. If \(\ell=1\), insert \(L_t\). Join it to the occupied oldest and newest contacts, its two old neighbors. Relabel those entire blocks and \(L_t\) with a fresh label.
2. If \(r=1\), append \(R_t\), joined to \(L_t\) when present. With \(\ell=0\) it has a fresh singleton label. If \(r=0\), append a vacancy.
3. Forget the oldest position and the temporary \(L_t\). An update is legal exactly when every inserted or previously represented block still has a contact. Only the block of the forgotten oldest position and, if present, the block of \(L_t\) can disappear. `exact_successor` checks both directly in the output word.

The heuristic generator first chooses a catalogue, proposes successor IDs, and compresses the graph. **The audit checks the final compressed arrays.** It checks the seed word, bounds and type of all IDs, the absorbing sink, word dimensions and label range, and that every live word is nonempty. It then visits every live state and all four choices. An illegal exact update must go to the sink. A legal update may also be rejected. For each remaining edge it compares the decoded target \(t'\) with the exact output \(e\), column by column in batches. It checks all three requirements for a weakening:

- Every occupied position of \(t'\) is occupied in \(e\).
- Each positive label of \(t'\) maps to one label of \(e\). The code records an exact label for each target label and checks it against every retained member.
- Each positive label of \(e\) occurs at a retained position. The code marks the labels present in \(e\), clears the labels found under occupied contacts of \(t'\), and checks for leftover positive labels.

These comparisons require no packed catalogue keys, inverse lookup, or assumptions about how states were compressed. The audit count must equal four times the number of live states. All failures raise exceptions, including under `python -O`. The audited successor array is read-only throughout iteration and verification.

## Why accepted words give animals

Inductively, in the actual partial cylinder site set, (i) retained contacts are occupied, (ii) contacts given an equal positive label are actually connected, and (iii) every actual component has a retained contact. The seed satisfies all three. On insertion, each edge used by the exact abstract update exists between the corresponding actual sites. Thus every abstract join is a genuine connection. Before forgetting, each old actual component was represented and each new cell belongs to a represented block or to the temporary block just inserted. Extra actual edges can join such components. If the exact update is legal, every abstract block survives through a contact. Consequently every resulting actual component is represented. Weakening preserves occupancy, preserves every claimed connection, and leaves a representative of every exact block. This proves the induction. Rejecting an abstract update that loses its last representative can discard a physically completable word; the legality rule is conservative in precisely the direction required for a lower bound.

Append exactly \(W\) fully occupied pairs to any accepted prefix. Each old retained \(R_i\) meets its \(L_{i+W}\) in the suffix. The new pairs form a connected chain via \(L_j R_j\) and \(R_j L_{j+1}\). Every actual component therefore joins the suffix. These suffix steps are appended geometrically and need no transition in the automaton. Removing the last \(W\) pairs of the normalized finished animal recovers the prefix duration and all its choices. One successor per state and pair choice makes the history determined by this word, even if several choices lead to the same state. Hence different prefix words give different normalized completed animals.

## The row inequality

On vectors indexed by live IDs, let \(E,B,D\) take the empty choice, the sum of the two single-cell choices, and the two-cell choice, respectively. A lookup to the sink contributes zero. Equivalently extend every vector by a zero entry at ID zero. Equal successors of different choices retain their multiplicity. Each empty step shifts the old contacts and appends a vacancy; weakening can only remove more contacts. No live word can survive \(W\) consecutive empty steps. Therefore \(E^W=0\) on this space, and
\[
 Q(z)=\sum_{j=0}^{W-1} E^j(zB+z^2D)
\]
counts zero or more empty pairs followed by the first nonempty pair, weighted by \(z\) per new cell. A word ending at its \(k\)-th nonempty pair has a unique decomposition into these steps.

Suppose \(x\ge0,\ x_0=0,\ x_s>0\) at the seed, and \(Q(z)x\ge x\). Nonnegativity gives \(Q(z)^k x\ge x\). With \(\mathbf1\) equal to one on live states and zero on the sink,
\[
 [Q(z)^k\mathbf1]_s\ge x_s/\max_i x_i>0
\]
for every \(k\ge0\). This argument allows zero entries in \(x\) and reducibility. The initial \(R_0\) and closing suffix add \(1+2W\) cells. By the recovery argument the families are disjoint across all \(k\). It follows that
\[
 \sum_{n\ge1}T_W(n)z^n
 \ \ge\ z^{1+2W}\sum_{k\ge0}[Q(z)^k\mathbf1]_s
 \ =\ \infty .
\]
The planar series diverges there as well. The limit \(\lambda_T=\lim_n T(n)^{1/n}\) exists by hypothesis. If \(\lambda_T<1/z\), choose \(c\) strictly between the two. Eventually \(T(n)z^n\le(cz)^n\), which is summable. This contradiction proves \(\lambda_T\ge1/z\).

## Numerical acceptance and reproducibility

`main` passes `verify` the exact rational \(N/d\) from the fixed decimal string, here 5969/2000. The verifier independently rechecks ID bounds, graph shape, the absorbing sink, the seed ID, the witness shape and binary32/binary64 type, finiteness, nonnegativity, zero sink value and positive seed value. The numerator and denominator are positive integers below \(2^{53}\), so they convert exactly to binary64.

Write \(\downarrow a\) for one binary64 representable step toward zero **after** rounding an operation to nearest. On nonnegative operands this bounds the exact operation from below, including at a tie or underflow; an exact zero stays zero. First set \(z_-=\downarrow(d/N)\le d/N\). For each row and each successive empty-prefix ID, `verify` computes
\[
 u=\downarrow(x_1+x_2),\qquad v=\downarrow(z_-x_3),\qquad
 h=\downarrow\bigl(z_-\,\downarrow(u+v)\bigr),\qquad
 A\gets\downarrow(A+h),
\]
where \(x_q\) is the entry at the successor for choice \(q\) and \(A\) starts at zero. Then follow choice 0. The loop stops after \(W\) terms, or earlier if the entire batch has reached the absorbing sink. Binary32 entries promote exactly to binary64. Nonnegativity and monotonicity give \(A\le[Q(d/N)x]_i\) by induction through the operations and the sum. Every computed \(A\) must be at least the exact stored \(x_i\). The proof relies on correctly rounded IEEE-754 binary64 addition, multiplication and division, and correctly implemented `nextafter`. It requires no accuracy assumption for any transcendental function, eigenvalue solver or libm approximation.

Training on shorter widths, half-word frequency estimates, packed-digit lookup, relaxation, sparse fallback, reachability compression and power iteration are proposal computations. Their errors can discard useful states, slow a run or cause rejection. A different platform may produce a different catalogue or vector. It must pass both checks at the same fixed decimal threshold before printing the interval. Acceptance depends on the literal audited words and edges and the verified witness. The result is a lower bound obtained from one explicit reduced automaton. The full cylinder growth rate and optimality of the catalogue remain undetermined by this certificate.

## Measured run and falsification tests

Python 3.12.8 and NumPy 2.5.5 on macOS/arm64, one CPU thread. The compressed graph has **16,993,237 live states** plus the sink. The complete audit checked **67,972,948 state/choice pairs**. The proposal used 576 pair updates.

| Measurement | Result |
|---|---:|
| Graph construction and compression | 46.96 s |
| Complete audit | 17.42 s |
| Direct optimized Python child, exit 0 | 123.60 s wall |
| Peak RSS of that child, measured by wait4 | 1,345,175,552 bytes (1.345 GB) |
| Separate optimized run under the native time utility | 126.17 s wall, 1,168,343,040 bytes process peak |
| Docker sandbox of the problem's checker (python:3.12-slim, NumPy 2.2.6, linux/aarch64, 1 CPU, 2 GB, no network) | 194 s wall, 888,664,064 bytes peak RSS, same 16,993,237 live states |

The Docker figures come from a run with the checker's container options, with the program's stderr captured. The native `time -l` utility printed wall time but sandbox restrictions blocked its subsequent `kern.clockrate` query and its RSS table. The program recorded its own peak RSS in that run. A separate parent measured the direct Python child's wall time, peak RSS and exit status with `wait4`.

Both clean runs produced exactly the single JSON line above. In supervision, further one-edit copies were run under `python -O`: making the generator ignore the legality rule for the L-only choice failed the audit (edge survives illegal update); making the generator's fallback merge all retained labels failed the audit (invented connection); each exited non-zero with empty stdout. A separate supervisor test, sharing no code with the generator, compared `exact_successor` (state and legality) with explicit set-based connected components of the cylinder cell set on every word of up to 8-9 cells at widths 3-5, and compared `verify` with an exact rational evaluation of the row inequality at widths 5-8 (accepts just below and rejects just above the exact critical rate). Three independently executed, one-edit copies under `python -O` failed with empty stdout. The rate 2.9865 failed the row check. Redirecting the seed's empty edge to itself failed the occupied-contact check. Allowing a departing singleton on a no-left transition failed the legality check. A separate copy passed the directed test at **2.984892987**, the strongest rate tested for this witness. The release claims the fixed lower value to leave room for differences in numerical proposals across platforms.

An independent brute-force test used widths 5–8, tiny catalogues and a two-contact fallback cap. It visited every accepted prefix of length 0 through 8, **53,769 visits** in total. For each prefix it rebuilt the actual cylinder components with Python sets, checked all three boundary invariants, appended the full suffix and checked connectivity and uniqueness within that width. Each width exercised both one-contact relaxation and the sparse fallback (including transitions dropping at least three contacts).

produced with the OpenAI Codex CLI (model gpt-6.2-astra), supervised and reviewed with Claude Code (model claude-opus-5-5)
