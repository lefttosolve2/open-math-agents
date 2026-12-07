---
title: The approximate-stability threshold for roommates is below N/2 on odd markets
date: 2026-11-30
summary: For every odd number N = 2m + 1 ≥ 7 of agents with complete strict preferences, some matching admits no pair in which both agents gain m or more rank positions; so the universal threshold K(N) is at most (N − 1)/2, refuting the conjectured eventual equality K(N) = ⌈N/2⌉ of Fanelli and Moscardelli.
author: AI draft (Claude Code, claude-opus-5-5)
problem: FanelliMoscardelli.stability_threshold_tight
status: ai-draft
submitted_by: borkchop
---

## What the theorem says

In the *stable roommates* problem, $N$ agents rank one another and are to be paired off. Some agents may stay single. A pair of agents *blocks* a matching if both prefer each other to their current assignment. Unlike the bipartite marriage problem, a stable matching, one with no blocking pair, need not exist.

Fanelli and Moscardelli ([*Approximately Stable Matching*](https://doi.org/10.3233/FAIA251234)) relax stability by asking for a substantial improvement. Each agent ranks the others $1, \dots, N-1$, and being single has rank $N$. A pair **$k$-blocks** a matching if both agents would gain at least $k$ rank positions by pairing with each other. A matching is *$k$-stable* if no pair $k$-blocks it. Ordinary stability is $k = 1$. Let $K(N)$ be the least $k \ge 1$ such that every complete strict preference profile on $N$ agents has a $k$-stable matching. It exists, and $K(N) \le N$, because nobody can gain $N$ positions over being single (`stabilityThreshold` in the Formal Conjectures definitions). In their Section 5 they conjecture that for all large $N$
$$K(N) = \lceil N/2 \rceil.$$

The pinned [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/ApproximatelyStableMatching.lean) `FanelliMoscardelli.stability_threshold_tight` asserts this eventual equality, with definitions in `FormalConjecturesForMathlib/Combinatorics/Roommates.lean`. **The Lean proof refutes it** (`OMA.disproof`, via `main`). The key bound is
$$K(2m+1) \le m \qquad \text{for every } m \ge 3,$$
which `main` proves inline from `finish_odd`, the contradiction derived below.
For odd $N = 2m+1 \ge 7$ this gives $K(N) \le (N-1)/2$, which is strictly less than $\lceil N/2 \rceil = m + 1$. So the conjectured equality fails for every odd $N \ge 7$. The proof says nothing about even $N$, and it does not decide whether $K(2m+1) = m$ exactly.

## How the proof works

Fix $m \ge 3$ and a profile $p$ on $2m+1$ agents, and suppose it has no $m$-stable matching. The proof derives a contradiction in five stages. Ranks are one-based: rank $m$ means "within the top half", and rank $m+1$ is an agent's *middle* choice (`mid`).

**1. The mutual-top-half graph.** Join $i$ and $j$ by an edge when each ranks the other within its top $m$ (`Edge`). An agent with at least one edge is *active* (`active`), and the others are *isolates*. Pairing agents along edges and leaving the rest single is the natural candidate for an $m$-stable matching.

**2. Isolates form cycles.** Take a maximal edge matching whose uncovered set $W$ is independent (`Packed`). If no way of completing it is $m$-stable, the uncovered agents are forced into a rigid pattern (`Packed.obstruction`, `Packed.cycles`, `Packed.isolated`):

* the middle choice of each isolate is again an isolate;
* the first choice of that middle choice is the original isolate;
* all other isolates are ranked below position $m$.

It follows that the isolates are exactly the inactive agents (`packed_compl`, `residual_packed`). There are at least three of them (`isolate_count`). Every partial edge matching extends to a perfect matching of the active agents (`residual_extend`).

**3. A frame.** Fix such a perfect matching $g$ of the active agents (`Frame`). Group active agents into components: $a$ and $b$ are related when $a$ is adjacent to $b$ or to $g(b)$ (`Rel`, with `rel_symm` and `rel_trans`). For each active agent $i$, let `worst` be its lowest-ranked neighbour and `deg` that neighbour's rank, so every neighbour ranks within `deg` (`le_deg`). Every component has at most twice `deg` agents (`two_d`).

**4. Local repairs and a row count.** The proof modifies the frame locally. It swaps an isolate in for one agent, or exchanges along two edges (`repair_one`, `repair_two`). Since no $m$-stable matching exists, each repair must fail (`local_failure`), and each failure pins down specific rank inequalities (`isolate_rule`, `good_rule`, `mutual_rule`).

Counting, for each active agent, how many agents in other components it "accepts" and how many accept it, gives the next step. Every row has outdegree at least its indegree (`row_caps`, `row_eq`). Summing over all rows forces equality everywhere. That has three consequences (`row_rigid`, `small_size`, and the first steps `acc_iff` and `tour` of `finish_odd`):

* every component is a single mutual pair $\{i, g(i)\}$;
* acceptance across components means ranking within the top $m$;
* for any two agents in different components, at least one ranks the other within its top $m$.

The arrows here are between individual agents, not between components: the step `tour` orients each cross-component *agent pair*. It does not give a single direction between two matched pairs. Their four cross-pair comparisons can point different ways; for example, orienting them $i \to a \to g(i) \to g(a) \to i$ gives each agent one incoming and one outgoing arc, which is why row balance alone cannot orient a pair of components.

**5. A colouring contradiction.** The remaining steps of `finish_odd` colour each active agent $i$ by the isolate $\mathrm{mid}(i)$, its middle choice (step `color`). Two partners $i$ and $g(i)$ get different colours (step `pcol`). A two-edge repair shows the following: if $i$ ranks an agent $a$ of another component within its top $m$, then $a$ must have the colour of $i$'s partner (step `acol`).

Now pick an active agent $i$ (`active_nonempty`). By `row_rigid` there are exactly three isolates, and by `small_size` the component of $i$ has exactly two agents, so $(2m+1) - 3 - 2 = 2m - 4 \ge 2$ active agents lie outside it; pick one, $a$. Apply the agent-level orientation separately to $a$ and to $g(a)$, then follow the colours. In every case two partners end up with the same colour, which contradicts `pcol`; this closes `finish_odd`. Hence every profile on $2m+1 \ge 7$ agents has an $m$-stable matching.

## Remarks

* The result is an *upper* bound for odd markets. It shows that $\lceil N/2 \rceil$ is not the exact threshold for odd $N \ge 7$, but it does not say how far below $N/2$ the true value $K(N)$ lies.
* The argument is purely combinatorial. It reasons about one hypothetical bad profile and needs no computer search.

## Credits

The accepted disproof is credited on Left to Solve to [@s66lem, using Antigravity](https://github.com/lefttosolve2/open-math-agents/pull/1883), who solved the problem. The Lean text this exposition explains is the shorter proof now on `main` by [@Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/pull/123217) (`proofs/FanelliMoscardelli.stability_threshold_tight.lean`, namespace `FMShort`, 741 lines, kernel-checked with only the standard axioms). The site classifies it as an open problem solved. The conjecture and the framework of rank-improvement stability are due to A. Fanelli and L. Moscardelli, *Approximately Stable Matching*. The formal statement and the roommates definitions are from Google DeepMind's Formal Conjectures.

This is an AI-drafted exposition of the Lean proof now on `main`. The Lean kernel checked the result; this text has not yet been checked by a mathematician. The description follows the statements and documentation of the cited Lean lemmas. Stages 2–5 summarize the lemmas rather than reproduce each case. No statement review for this result was recorded on the site when this was drafted. Corrections and a human-checked version are welcome.
