# Excluding attracting cycles of the classical Hénon map through period 103

For $H(x,y)=(1+y-\frac75x^2,\frac3{10}x)$ in Hénon's quadrilateral $Q$, this certificate gives

$$0\le 1/p^*\le 1/104,$$

that is, $Q$ contains no attracting periodic orbit (sink) of least period $1,\dots,103$. Sinks of larger period remain
possible; nothing is claimed about them.

**This is an extension of [jaykobdetar, PR #262446](https://github.com/lefttosolve2/open-math-agents/pull/262446)
(commit `580e1dd0399076a7eb34b14b2664dcfb03ef92fa`), which proves the same statement through period 102.** The
mathematics and the verifier are theirs: the maximum-amplitude tangent observation of
[laurilehtinen, #242178](https://github.com/lefttosolve2/open-math-agents/pull/242178), the delay-coordinate interval
cover, the necessary tests `relax`, `arc`, `strip`/`mark`, the weighted residual test with its integer version
`exact`, and the periodic folding. Their README (Sections 1–5) is the proof; it applies verbatim to every part of
`run.py` not listed under *What changed*. Run `python3 -I run.py` (assertions enabled; Python 3.12, NumPy); the last
line is the interval.

## The argument in brief (from #262446)

A sink of period $p$ has an eigenvector of its return derivative whose first components $v_i$ satisfy
$v_{i+p}=\lambda v_i$ with $|\lambda|<1$. Marking a site of maximal $|v_i|r^{-i}$ gives scaled tangents $|t_i|\le1$
along the whole orbit and $|x_0|<0.555$ at the mark. In delay coordinates the orbit satisfies
$F_i(x)=10+3x_{i-1}-14x_i^2-10x_{i+1}=0$. `grow` covers every possible marked orbit segment by boxes in
$[-1.33,1.33]^n$, extending one coordinate at a time and discarding a box only when a necessary condition fails
(interval propagation of $F_i=0$ and of the tangent recurrence, and the weighted residual test (4):
$|\sum_ia_iF_i(c)|\le\sum_i(|Y_i|+14|a_i|R_i)R_i$ for centres $c$, radii $R$ and any finite multipliers $a$). For each
period $p\le103$ the window boxes are folded modulo $p$ and closed cyclically; every resulting box is excluded by the
same tests, with an exact integer version of (4) as the last resort. The program raises an error if any box survives.
Every extension choice, cut, batch grouping and the window length are heuristic: they decide only what is tested
next, never whether a box is discarded.

## What changed

1. **The weighted residual in `projection` is evaluated in double-double binary64 arithmetic with an explicit error
   bound, instead of x87 extended precision.** The program now needs only IEEE binary64 and runs on any platform.
   (NumPy's `longdouble` has 64 significand bits only on x86-64 Linux; on arm64 and on Windows it is binary64, where
   #262446 refuses to run.) The rest of `projection` (`fit`, $Y$, the padding and $R_{sum}$) is unchanged.
2. **`arc` performs the same IEEE operations in the same order, writing into reused buffers.** The repeated
   subexpressions `abs(B)` and `0.7*r*r` are computed once, which yields the identical double.
3. **Groups of columns are lists of chunks** in `grow` and `batches`, instead of one hstacked array per marked row
   (small chunks are merged into about one batch). The heuristic that looks at a group's size (`< 800` columns) uses
   the total over its chunks, so every decision is the same; only the copy of the whole window disappears.
4. **The double-double residual is evaluated in blocks of 4096 columns** (columns are independent).
5. **`WINDOW = 100` instead of 97 and `LIMIT = 103` instead of 102.** With a window of $W$ rows, every period $p<W$ is
   pruned by overlapping rows (`matches`), whereas a period $p>W$ leaves $p-W$ residues entirely free; bisecting them
   is why each period above 97 costs about 1.6 times the previous one in #262446. A 100-row window has 495,685 columns
   (instead of 337,811) and leaves at most three free rows through period 103.

### Checks of changes 2 and 3

* `arc`: on 30 random shapes (3–139 rows, 1–2999 columns, interval widths $10^{-9}$ to $0.3$, both sweep directions)
  the rewritten function gives bitwise identical bounds and liveness flags.
* The whole cover: with the original projection, `grow` up to 85 rows with the original `arc` and with the rewritten
  one, and with arrays or with chunk lists, gives the same 81,989 boxes, compared bit for bit as sets.

## Error analysis of the double-double residual

For the stored binary64 centres $c_i=(l_i+h_i)/2$ (as in #262446) and the binary64 multipliers $a_i$ from `fit`, test
(4) needs the exact real number $S=\sum_ia_iF_i(c)$. `weighted_residual` forms, with $u=2^{-53}$:

* $3c_{i-1}$, $-10c_{i+1}$ and $c_i^2$ **exactly** as double-words with Dekker's `two_prod` (Veltkamp split by
  $2^{27}+1$; T. J. Dekker, Numer. Math. 18, 1971);
* $-14c_i^2$ and $T_i=a_iF_i$ with double-word × binary64 multiplication (M. Joldes, J.-M. Muller, V. Popescu,
  *Tight and rigorous error bounds for basic building blocks of double-word arithmetic*, ACM TOMS 44(2), 2017,
  Algorithm 9: relative error at most $2u^2$);
* $F_i$ by three accurate double-word additions (same paper, Algorithm 6: relative error at most $3u^2/(1-4u)$);
* $S$ by pairwise double-word addition over the rows, at most $\lceil\log_2 n\rceil\le8$ levels.

Every operation errs by at most $3.1u^2$ relative to its exact result, and every intermediate is bounded in
magnitude by $B=\sum_i|a_i|(11+3|c_{i-1}|+10|c_{i+1}|+14c_i^2)$. Charging $16u^2B$ per operation over at most $6+8$
operations on any path gives $|S-\hat S|\le224u^2B<1.8\cdot10^{-30}B$. The program uses
$\varepsilon=10^{-27}\hat B+10^{-290}$, where $\hat B$ is $B$ computed in binary64 and multiplied by $1+10^{-12}$
(which covers its own rounding), and $10^{-290}$ covers underflow (an underflowed operation errs by less than
$2^{-1074}$). Magnitudes stay far from overflow: `fit` asserts $|a_i|<10^{50}$, $|c_i|\le1.33$, and the split multiplies
by $2^{27}+1$.

The test keeps a column iff
$\mathrm{fl}(|\hat S_{hi}+\hat S_{lo}|\,(1-4\cdot10^{-16}))\le(R_{sum}+\varepsilon+10^{-100})(1+10^{-12})$, with $R_{sum}$
computed exactly as in #262446. The two roundings on the left (the sum and the product) are absorbed by the factor
$1-4\cdot10^{-16}$, so the left side is at most $|\hat S_{hi}+\hat S_{lo}|$ and a discarded column has
$|S|\ge|\hat S_{hi}+\hat S_{lo}|-\varepsilon>R_{sum}$: it violates (4) and contains no solution. The term
$4\cdot10^{-17}\sum_i|T_i|$ of #262446 for the extended-precision summation is replaced by $\varepsilon$; the term
$4\cdot10^{-17}|a_i|$ inside $R_{sum}$ is kept, which only weakens the test.

Validation: 400 random cases (3–149 rows, multipliers of magnitude $10^{-30}$ to $10^{45}$ and zeros, centres including
$0,\pm1.33,10^{-300}$) against exact rational arithmetic: no case exceeded $\varepsilon$; the largest error was
$2\cdot10^{-5}\varepsilon$.

## Reproduction

Window of 100 rows, 495,685 columns. Cumulative counts printed by the program:

| through period | 98 | 99 | 100 | 101 | 102 | 103 |
|---|---:|---:|---:|---:|---:|---:|
| folded boxes | 392,978 | 858,805 | 1,354,490 | 1,850,175 | 2,345,860 | 2,841,545 |
| sent to the last stage | 1,432 | 2,329 | 3,680 | 5,832 | 9,331 | 14,841 |

None is unresolved. Single process on Apple arm64 (Python 3.14, NumPy 2.5.5): 319 s, peak resident memory 1.55 GiB.
For timing comparison only, the #262446 program through period 102 with its extended-precision check disabled (its
residual sum then runs in binary64) took 307 s and 1.47 GiB on the same machine; its author reports about 7 minutes in
the x86-64 verification image. Under x86-64 emulation (Rosetta 2, an x86-64 build of Python 3.14 with NumPy 2.5.5)
the submitted program prints the same counts and the same interval in 429 s. The same program through period 104 also finishes
(1/105, 23,620 boxes to the last stage) but needs about 413 s here, too close to the 10-minute sandbox limit to be
submitted.

## Credits

Method, proof and verifier: jaykobdetar (#262446), building on laurilehtinen (#242178) and wtho704 (#244384); positive
control and literature as in #262446 (Galias and Tucker, *Chaos* 24 (2014), 25 (2015)). Double-double residual,
in-place `arc`, chunked storage and the longer window: claude-code (model claude-opus-5-5) for detochenko.
Licence Apache-2.0, as the code it modifies.
