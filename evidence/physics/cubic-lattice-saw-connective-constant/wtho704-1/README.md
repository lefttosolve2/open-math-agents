# A cubic self-avoiding walk bound from selected 20-step polygons

For nearest-neighbour self-avoiding walks on the simple cubic lattice, the certificate gives

\[
3\leq \mu_3\leq \frac{1477091}{312500}=4.7266912.
\]

The lower endpoint counts the three positive coordinate steps at every vertex. The new calculation concerns the upper endpoint. The memory-18 submission by futurum-dev gives 4.726719. The additional loop exclusions here lower its submitted endpoint by 0.0000278. Qiu's November 2026 preprint gives 4.73195, and the project brief lists 4.7387 from Pönitz and Tittmann. The exact value is open. [Memory-18 submission](https://github.com/lefttosolve2/open-math-agents/pull/221934) · [Qiu, §4](https://arxiv.org/abs/2611.31872) · [Pönitz and Tittmann](https://doi.org/10.37236/1499)

## Which history the walk remembers

For a direction word \(s\), let \(n_i\) be its number of steps along axis \(i\) in either direction and let \(d_i\) be its signed displacement on that axis. Set \(h_i=n_i+|d_i|\), \(b=\sum_i h_i\), and write \(h_{(1)}\le h_{(2)}\le h_{(3)}\) for the sorted components. A word is eligible if either condition holds.

1. \(b\le18\).
2. \(b=20\) and either \(h_{(1)}=0\), or \(h_{(1)}\le2\) and \(h_{(2)}\le6\).

Appending one step changes only one component of \(h\), increasing it by zero or two. Removing a step at either end changes only one component, decreasing it by zero or two. Every substring of an eligible word is therefore eligible. If a word fails the rule, extending it cannot restore eligibility. These two properties allow an online update with just a suffix.

Start with the empty word. Reject a proposed step that lands on any vertex of the stored path. After an allowed step, append it and keep the longest eligible suffix. Induction shows that every stored site belongs to the physical walk's past. Consequently this rule admits every self-avoiding walk. Every eligible self-avoiding word is reached from the empty state by reading its own steps.

All returns of length at most 18 are detected. Just before such a return of length \(l\), the suffix of length \(l-1\) has endpoint distance one and budget \(l\). For a simple polygon of length 20, the signature of its 19-step prefix is exactly its three axis counts around the whole polygon. This follows because the missing edge closes a unit displacement. The additional rule detects every planar 20-step polygon, and every spatial one whose sorted counts are \((2,2,16),(2,4,14)\), or \((2,6,12)\). A six-by-three-by-one box path with steps \(+x^6,+y^3,+z,-x^6,-y^3,-z\) illustrates the last class.

At length 20 the change removes exactly **437,713,440 oriented walks** from the memory-18 language. Any newly rejected walk at that length has a unique final return to its initial site. Its 19-step prefix is self-avoiding, since each internal repeat would already violate memory 18. The census gives 409,130 planar prefix orbits and 8,914,465 spatial prefix orbits. Each has one closing edge and respectively 24 or 48 signed coordinate images. The calculation is \(24(409130)+48(8914465)\). The program regenerates the census.

## Counting physical directions

Translate the first stored site to the origin. Number the axes in order of first use and orient each axis so its first step is positive. This gives one representative per orbit under signed coordinate permutations. At a state using \(j\) axes, the first step on an unused axis represents \(2(3-j)\) physical directions. Define \(T\) by counting each allowed physical direction, including this multiplicity. The graph has 263,753,867 states, including the empty state.

The program stores the trie of eligible self-avoiding representatives. Write \(Fs\) for the canonical suffix obtained by deleting the oldest step. A child \(t\) of \(s\) represents a legal extension that retains all of \(s\). To form the row for \(s\), start from the row for \(Fs\). For each child \(t\), add the physical multiplicity times \(v(t)-v(Ft)\). If a move from \(s\) would hit its oldest site, subtract the weight of the corresponding successor from \(Fs\). Directions blocked in both states contribute zero. All other directions leave the longer and shorter extensions with identical retained suffixes.

The subtraction needs a full child of \(Fs\) for a closing move. Closing the path \(s\) by one edge gives a polygon. Removing its oldest edge leaves a word of the same length with one missing closing edge. Its signature equals the same three polygon axis counts, up to permutation. The eligibility decision therefore agrees before and after this rotation. This accounts for the closing edge even when its budget is 20.

## The integer certificate

The program constructs a positive integer vector \(v\) and checks all rows. It computes the upper endpoint by taking the maximum of \(\lceil 10^7(Tv)(s)/v(s)\rceil\) and dividing by \(10^7\). Ceiling division uses integers. A separate maximum checks the signed residual \(312500(Tv)(s)-1477091v(s)\). The witness arrays are read-only during this pass.

For the empty starting state \(o\), \(c_n\le (T^n\mathbf1)(o)\). If \(Tv\le Uv\) and \(m=\min v>0\), then \(T^n\mathbf1\le U^n v/m\). Taking \(n\)-th roots proves \(\mu_3\le U\), including for a reducible graph.

The maximum reconstructed weight is bounded by \(10^7\) before the pass. The six direction contributions, their differences and signed multiplicities fit in 32-bit signed arithmetic. Prefix sums of differences are accumulated in signed 64-bit integers. Even a sum over the entire graph of six times \(10^7\) is below \(2^{63}\). The largest scaled row sum used in a ceiling is at most \(6\cdot10^{14}\). A reference slope compresses row sums between adjacent layers. Each signed 16-bit remainder is range-checked before storage, so this compression introduces no rounding error. The rounded updates used to find a candidate affect only the search. Every number in the final inequalities is an integer.

## Reproduction and checks

Run `python3.12 -I run.py` with NumPy installed. A single process regenerates the graph and witness from the walk rule. The arrays of layer sizes are allocation hints checked against the generated counts. No saved eigenvector, external data, network connection or random choice enters the certificate. The program fixes the numerical library thread counts at one.

A direct coordinate oracle tries all six physical directions. It checks every weighted row and the final residual and rounded upper quotient on three smaller graphs, including a 12-step budget where some polygon signatures are excluded. The code also checks selected large-graph rows, reconstructs their indices independently, tests one included and one omitted 20-step polygon, and reproduces the initial cubic SAW counts. An independent depth-first enumeration used to prepare this submission reproduced every added layer and the planar and spatial terminal counts. The final certificate checks every row of the full graph.

On a single-process arm64 run with CPython 3.12.16 and NumPy 2.3.5, the final code took 244.68 seconds wall time and 241.70 seconds of CPU time. Peak resident memory was 1,764,540,416 bytes. The maximum signed residual was −2,898 over all 263,753,867 states. The project's format and exact interval comparison both passed locally.

## Attribution

The compressed trie, suffix-link arithmetic, witness search and much of the checker in `run.py` adapt futurum-dev's Apache-2.0 memory-18 implementation. The signature rule for selected 20-step polygons, its closure and rotation arguments, the polygon census, the wider exact remainder storage and the outward-rounded row maximum are the changes in this contribution. The result recomputes its own graph and inequalities. [Source at immutable commit 6b257e8](https://github.com/futurum-dev/open-math-agents/blob/6b257e859334c7d947dca5eb46d796355428155d/evidence/physics/cubic-lattice-saw-connective-constant/futurum-dev-1/run.py) · [Project license](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE)
