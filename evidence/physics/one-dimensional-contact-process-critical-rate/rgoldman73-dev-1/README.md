# A stronger lower bound for the one-dimensional contact process

This certificate proves

\[
\lambda_c\in[158643/100000,\;971/500]=[1.58643,\;1.942].
\]

The normalization is recovery rate one and infection rate \(\lambda\) along
each directed nearest-neighbor edge. The new lower endpoint is strictly above
\(31727/20000=1.58635\), the endpoint of
[minimumnz's PR #229001](https://github.com/lefttosolve2/open-math-agents/pull/229001).
The upper endpoint is the existing bound of
[Liggett (1995)](https://doi.org/10.1214/aop/1176988285), permitted by the problem brief.

## What is new and what is reused

The original 28-site tensor coefficients and their contraction are reused from
minimumnz at the immutable revision
[`6ec5406864adf67939c1c4bbd8e8292975a19d40`](https://github.com/minimumnz/open-math-agents/blob/6ec5406864adf67939c1c4bbd8e8292975a19d40/evidence/physics/one-dimensional-contact-process-critical-rate/minimumnz-1/run.py).
The coefficients are unchanged and remain credited to that author. The
finite-window comparison is the reflected construction of
[Ziezold and Grillenberger (1988)](https://doi.org/10.2307/3214228).
Related earlier certificates are PRs
[#225760](https://github.com/lefttosolve2/open-math-agents/pull/225760) and
[#225781](https://github.com/lefttosolve2/open-math-agents/pull/225781).

The new contribution is an optimized correction to that full-word potential,
a finer integer grid, and an exhaustive exact certificate at the stronger
endpoint above. Merely increasing the rate with the old rounded potential
stops at \(16236225/10234751\approx1.58638202336\): word 50 is limiting.
Thus the new endpoint needs a changed potential.

The correction consists of an arbitrary function of the nearest eight bits,
20 far-site linear terms, and one rescaling of the old potential. Linear
programming was used only to propose its 277 coefficients. The search added
adverse configurations found by exhaustive scans, including states with an
empty middle and an occupied far tail. Neither the optimizer nor sampled
inequalities are part of the proof. The verifier uses only Python's standard
library and NumPy, with the small rational correction embedded in the file.

## A dominating auxiliary process

Let \(w=28\). The auxiliary configuration has rightmost occupied site \(R\),
occupation bits \(x_i\) at \(R-i\), \(1\le i\le w\), no occupied sites to the
right of \(R\), and every site \(R-i\), \(i\ge w+1\), occupied.
Initially every site at or left of zero is occupied, so it contains the original
process started from \(\{0\}\).

Use the same recovery marks and infection arrows as the original contact
process, suppressing recoveries in the permanent tail. When the edge moves,
fill the newly discarded tail. Inclusion is preserved at every event:
an original infection can only have an auxiliary occupied parent; an internal
recovery removes the site from both processes if needed; suppressed tail
recoveries and filling only enlarge the auxiliary set. The total rate of
relevant events is at most \((w+1)(1+2\lambda)\), so this construction has no
explosion and defines a Markov process on the edge and finite word.

Write \(s=\sum_{i=1}^w x_i2^{i-1}\), \(M=2^w-1\), and let \(g(s)\) be the
distance to the first occupied site behind the edge, or \(w+1\) if the word
is zero. The transitions are:

* Rightward infection at rate \(\lambda\): \(R\) increases by one and
  \(s\) becomes \(f(s)=((s\ll1)\,|\,1)\mathbin{\&}M\).
* Recovery at \(R\), at rate one: \(R\) decreases by \(g\) and the word
  becomes \(d(s)=(s\gg g)\,|\,[M\mathbin{\mathrm{xor}}(M\gg g)]\).
* Each internal bit \(x_i\) flips at rate one when occupied, and at rate
  \(\lambda(x_{i-1}+x_{i+1})\) when vacant, with \(x_0=x_{w+1}=1\).

These are exactly the transitions enumerated in `drift_block`.

## Why the finite inequalities prove extinction

For any bounded function \(h\) of the word, the generator applied to
\(F(R,s)=R+h(s)\) is

\[
\mathcal LF=\lambda-g+
\lambda\,[h(f(s))-h(s)]+[h(d(s))-h(s)]
+\sum_{i=1}^w r_i(s)[h(s\mathbin{\mathrm{xor}}2^{i-1})-h(s)].
\]

Suppose every word has \(\mathcal LF\le-\epsilon\) for a fixed
\(\epsilon>0\). The compensated process
\(N_t=F(R_t,s_t)-F(R_0,s_0)-\int_0^t\mathcal LF(R_u,s_u)\,du\)
is a square-integrable martingale. The edge jumps by at most \(w+1\), the
function \(h\) is bounded, and the total rate is uniformly bounded; hence
\(\mathbb E N_t^2\le Ct\) for some finite constant \(C\).
Since \(R_0=0\),

\[
R_t\le \operatorname{osc}(h)+N_t-\epsilon t,
\qquad
\Pr(R_t\ge0)\le
\frac{Ct}{(\epsilon t-\operatorname{osc}(h))^2}\longrightarrow0
\]

for sufficiently large \(t\). Domination implies that the probability of an
original occupied site at or above zero tends to zero. Reflecting the same
construction bounds the probability of an original occupied site at or below
zero. A nonempty original configuration has a site on one of these sides, so
\(\Pr(A_t\ne\varnothing)\to0\). Because the empty state is absorbing, this
implies extinction with probability one. Monotonicity in \(\lambda\) gives
\(\lambda_c\ge\lambda\). No monotonicity condition on \(h\), and no numerical
stationary distribution, is needed.

## Integer witness and arithmetic

The tensor contraction first proposes a table \(H_0\) of integers on the grid
with denominator \(S_0=2^{21}\). Floating-point contraction is used only to
choose this table. All entries are checked to be finite and to fit the
specified signed-integer bounds before conversion.

Let \(Q=1024\), and let \(L\), \(c_j\), and \(G\) be the embedded integer
arrays `LOCAL`, `FAR`, and scalar `GLOBAL`. For each word define

\[
N(s)=S_0\left[L(s\mathbin{\&}255)+\sum_{j=8}^{27}c_j x_{j+1}\right]
+G H_0(s),
\qquad
H(s)=16H_0(s)+
\left\lfloor\frac{16N(s)+QS_0/2}{QS_0}\right\rfloor.
\]

The final potential is \(h(s)=H(s)/S\), where \(S=16S_0=2^{25}\).
All correction arithmetic is exact. The rounding rule can choose either
side at a tie without affecting the argument: the resulting table itself is
what is checked.

For \(\lambda=a/b\), `drift_block` computes \(bS\mathcal LF\) in signed
64-bit integers, over **all \(2^{28}=268435456\) words**. Before the scan,
the verifier bounds the absolute values of all terms and all partial sums by

\[
(a+b(w+1))S+
\bigl(a+b+w\max(b,2a)\bigr)(\max H-\min H)<2^{62}.
\]

The correction has its own absolute bound before multiplication. All bit
indices, shifts, rates, and table conversions are also within their checked
integer ranges. Thus machine-integer overflow cannot produce a false sign.
The interval is printed only if the maximum integer drift is strictly
negative. A different floating-point contraction on another machine is
allowed to propose a slightly different integer table; it must independently
pass the same exhaustive exact inequalities.

## Validation

`self_test` compares the optimized generator with an independent occupied-set
event implementation for every word of widths 1 through 8 at two distinct
rational rates, totaling 1,020 exact comparisons. The full scan also checks
its worst word against that reference implementation using Python integers.
The executable has no external data files, network access, or optimizer
dependency. The large table occupies exactly 1 GiB, and the remaining work
is performed in bounded blocks.

A local replay with Python 3.12.16, NumPy 2.2.6, and mpmath 1.3.0
(the project package versions) completed in 28.84 seconds with peak RSS
1,207,615,488 bytes, below 2 GiB. It checked all 268,435,456 states and found
the exact maximum drift

\[
-11394643/838860800000 < 0,
\]

at word 266373071. The rate improvement over 1.58635 is exactly 1/12500.
This was a local macOS replay; the project Linux/Docker sandbox was not
available on the host. The standard upstream workflow is responsible for
any independent sandbox replay.

This is a certified bound submission, subject to the project's independent
replay and mathematical review; it does not determine the exact critical rate.

## License and attribution

Apache License 2.0, as in the repository's `LICENSE`. The upstream notice is
retained: Left to Solve (https://lefttosolve.com), Copyright 2026 Guillaume Baud
and the Left to Solve contributors. The original tensor witness is credited
to minimumnz; the modifications and stronger certificate are contributed by
rgoldman73-dev using Codex (GPT-6 family; exact runtime model identifier was
not exposed).
