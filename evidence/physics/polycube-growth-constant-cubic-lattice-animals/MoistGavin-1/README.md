# A width-31 cylinder bound for fixed polycubes

For the [growth constant of cubic lattice site animals](https://lefttosolve.com/physics/p/polycube-growth-constant-cubic-lattice-animals) this program certifies

$$
\frac{4608}{625}=7.3728\ \le\ \lambda_3\ \le\ 9.3835 .
$$

The contribution is the **lower** endpoint. The upper endpoint is the one-sided allowance from [Barequet and Shalah, Algorithmica 84 (2022)](https://doi.org/10.1007/s00453-022-00948-6). The exact value remains open. Here $A_3(n)$ counts connected $n$-site subsets of the simple cubic lattice up to translation. We use the existence of $\lambda_3=\lim_n A_3(n)^{1/n}$ from the problem statement.

The lower bound uses no counts from a database and no assumption about uniqueness of shared-site concatenation. It exceeds both the proposed 7.2259 cylinder bound in [#227665](https://github.com/lefttosolve2/open-math-agents/pull/227665) and the numerical endpoint 7.3338640522148703 in [#251318](https://github.com/lefttosolve2/open-math-agents/pull/251318).

## What changed

MoistGavin with Codex (gpt-6.3-astra). The program adapts Apache-2.0 code from [futurum-dev, #227665](https://github.com/lefttosolve2/open-math-agents/pull/227665) at 08e42345951e1596dca0ce8a49a99d9a6ad45c1b. I retained the cylinder lifting argument, the literal word decoder, the exact successor and edge audit, and parts of the search and power iteration. The integer comparison is inspired by the polyhex calculation of [meowalka, #260568](https://github.com/lefttosolve2/open-math-agents/pull/260568) at acc794083c4cb2555baea412e322d4684d2bf3db.

The earlier cubic proposal used steps 1,18,23 and rejected any move exceeding a score limit. Here the steps are 1,25,31. The search computes changes to a partition of **runs** of occupied positions by lookup. To control the much larger boundary it drops selected contacts of a block while preserving at least one representative. An independent site-by-site audit checks every proposed move. Floating-point power iteration supplies a candidate vector and a separate integer test checks the exact rational inequalities.

## 1. From the integer graph to polycubes

On the integers take adjacency by differences $\pm1,\pm a,\pm b$, with $a=25$, $b=31$. The projection

$$
\pi(x,y,z)=x+ay+bz
$$

maps the six signed axial unit steps bijectively onto these differences. For any finite connected integer set with minimum zero, choose a deterministic spanning tree rooted at zero, e.g. breadth first in increasing neighbour order. Lift the root to the origin and every tree step by the unique axial step with its prescribed difference. The projected positions are all distinct, so the resulting polycube is connected and has the same number of sites. Additional adjacencies can do no harm. Two lifts that are translates have projections that are translates. The two minima being zero, their integer sets coincide. This is an injection into fixed polycubes.

## 2. What an accepted path means

Occupy integer 0 and then decide the sites $t=1,2,\ldots$ one at a time. Before deciding $t$, a live state describes a word on the $b$ positions $t-b,\ldots,t-1$. A positive label denotes a retained occupied contact. Equal labels certify connectivity among the sites already chosen. Different labels may lie in the same physical component. Require each physical component to have at least one retained contact. All other sites have label zero, including sites about which we have discarded information.

The seed has just the newest position occupied. At an occupied move join the labels at the previous-neighbour positions $0,b-a,b-1$ (if present) to the new site. A vacant move performs no joins. Forget position zero, shift the others down by one, and place the new label or vacancy last. Losing the last contact of the dropped label after the join would be illegal. This direct operation is implemented by exact_successor.

A move may always go to the rejecting sink. For every move to a live state, audit checks the following facts on the **decoded** source and target.

1. The direct operation is legal.
2. All retained sites in the target occur in the direct output.
3. All sites carrying any one positive target label are from the same direct-output label.
4. Each positive direct-output label has at least one representative retained by the target.

The direct operation makes only true joins. The legality check preserves at least one contact of each component. Conditions 2–4 then maintain the invariant even if some contacts are forgotten or certified connections are weakened. This proves the interpretation for paths of every length by induction. The checker validates the seed and absorbing sink, ranges of indices and labels, and both choices at every live state.

To close a live path that has decided sites 1 through $L$, include all the next $b$ sites. They form a connected interval by the unit step. Every retained contact $c$ has a neighbour $c+b$ in that interval. The result is connected by the invariant and has minimum zero. Its maximum gives $L+b$, so the original $L$ decisions are recoverable exactly. State transitions are deterministic. Distinct accepted decision words therefore give distinct fixed polycubes, including when their lengths differ.

## 3. Generating a tractable graph

A run is a maximal interval of consecutive retained contacts. The proposed graph gives one label to each run. A word with $c$ contacts in $r$ runs has score $c+2r$, limited to 17. Thus there are at most five runs, or temporarily six after a single insertion.

The search stores an occupancy mask and an index into the list W of canonically named run partitions. The tables in rules encode how inserting a site joins the touched runs, when dropping the oldest position removes a run, and which individual runs can be deleted without losing their block. The number of run starts through position $b-a$ determines the middle-neighbour run when present.

If a move exceeds the score limit, keep_selected removes the earliest run head whose block still has another contact. A run with at least two contacts can lose its head. A singleton can be removed if its label occurs in another run. Repeat if necessary. Each removal lowers the score by at least one and insertion increases it by at most three. If no such head can be removed, reject. For instance, at the five-run limit a new isolated sixth run can sometimes be kept by erasing a singleton whose block already has another representative. Rejecting this whole transition would lose all paths using it.

The search closes the seed under the two proposed moves. State zero is the sink. Before checking the edges, expand the proposed keys to an occupancy mask and four-bit labels for the runs after the first, which has label one. The audit reads only these expanded keys and the proposed successor indices. Its direct update operates on the literal 31 positions without the run-transfer tables or the pruning rule. Correctness requires only the four conditions above.

## 4. A lower bound from row inequalities

Write $E$ for the vacant successor, $B$ for the occupied successor and $s$ for the seed. The program checks the ordering of all live states in $b$ bands, with every vacant move entering an earlier band or the sink. Hence $b$ consecutive vacant moves always reach the sink.

For a nonnegative vector $v$ vanishing at the sink define

$$
(Tv)_i=\sum_{j=0}^{b-1}v_{B(E^j(i))}.
$$

This groups a possibly empty run of vacancies with the next occupied choice. Write $p/q=4608/625$. The certificate is $v_s>0$ and

$$
qTv\ \ge\ p v
$$

entrywise. First try the sufficient inequality $qv_{B(i)}+pv_{E(i)}\ge pv_i$. Indeed $(Tv)_i=v_{B(i)}+(Tv)_{E(i)}$ and the full inequality for $E(i)$ is known by induction in band order. On failure of the short comparison the program checks the full sum.

Iterating the certified inequality gives $(T^kv)_s\ge(p/q)^k v_s$. Each nonzero summand is the final weight of a distinct live path with exactly $k$ occupied choices ending immediately after the last one. For $k=0$ use the empty path. The seed and the closing interval add $b+1$ sites. The injections from Sections 1–2 give

$$
A_3(k+b+1)\ \ge\ (p/q)^k\,v_s/\max_i v_i .
$$

Taking roots and passing to the limit proves the lower bound.

## 5. Integer verification and reproduction

Read the proposed 32-bit words as data. Reject a sign bit or exponent 255. For raw exponent $E$ and 23-bit fraction $f$, define $e=\max(E,1)$ and $m=f+2^{23}\mathbf1_{E>0}$. The exact weight is $m2^{e-150}$. The seed must be positive and the sink zero. No accuracy or convergence property of the floating-point iteration is required.

In row $i$ use units of $2^{e_i-150-16}$. The target is the integer $p m_i 2^{16}<2^{63}$. A term with multiplier $h\in\{p,q\}$ and exponent $e$ has size $h m 2^d$ in these units, where $d=e-e_i+16$. Products before shifting are bounded by $p2^{24}$, and the larger target bound is checked with Python integers. Deduct each term rounded down, stopping at zero remaining target.

For negative $d$, a right shift by at most 63 suffices since longer shifts would also give zero. For nonnegative $d$, cap the shift at 63 and compare the unshifted term to the remaining target shifted right by this amount. If larger, it already covers the remainder. In that case the verifier sets the term to zero before evaluating the vectorized left shift and marks the remainder discharged. Otherwise the shifted term fits in the remainder. At shifts of at least 63 only the zero term can fail to cover the remainder. Exponent differences fit in signed 16 bits, and the shifted products and subtractions fit in unsigned 64 bits. Every successful test thus proves the stated rational inequality.

Run **python3 -I run.py** with Python 3.12 and NumPy 2.2.6. No input files or network are used. A local exploratory C implementation and a Python parameter sweep helped select the jumps. Only the supplied Python checker is needed for verification.

As a separate diagnostic I enumerated all 98,304 length-14 decision strings over six smaller graphs with $(a,b)$ from $(2,4),(3,7),(6,9),(8,11),(8,12),(11,14)$. The respective score limits were 17, 17, 17, 9, 11 and 12. All 64,649 accepted completions were directly connected, including 23,371 whose final word discarded at least one actual contact. On each graph I compared the row test with exact Fraction arithmetic and checked rejection of a corrupted vacant edge at the seed. The production proof uses the all-state audit and integer comparisons on the width-31 graph itself.
