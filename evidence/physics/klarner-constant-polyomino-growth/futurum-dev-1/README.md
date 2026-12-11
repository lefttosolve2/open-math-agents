# A certified interval for Klarner's constant

**Theorem.** Let A(n) count edge-connected sets of n square-lattice sites up to translation, with rotations and reflections distinguished. For their growth constant,

$$
4.00253 < \lambda = \lim_{n\to\infty} A(n)^{1/n} \le 853/200 = 4.265.
$$

The program certifies the upper endpoint. The strict lower bound is the theorem of Barequet, Rote and Shalah (ESA 2015, journal version 2016), used here as a published input. The evidence file records the closed enclosure [4.00253, 4.265]. [ESA paper and author summary](https://page.mi.fu-berlin.de/rote/Papers/abstract/Lambda-4) · [Communications of the ACM](https://doi.org/10.1145/2851485)

## Counting classes

Use the graph on integer pairs whose edges join sites at Manhattan distance one. Write N(p) for the four neighbors of p. For disjoint finite site sets S and F, let C(S,F) consist of finite sets P such that S is contained in P, P avoids F, and every connected component of P meets S. The elements of S are *marks*. Here P is counted in the fixed coordinates of the marks. A class with several marks can contain disconnected sets. Write

$$
H_{S,F}(z)=\sum_{P\in C(S,F)} z^{|P|}.
$$

By convention C(∅,F) consists only of the empty set, so its series is 1. For nonempty S the constant coefficient vanishes. Every vertex of an n-site member has a path of length at most n−1 to some mark. Thus for each n the sites lie in a finite union of finite diamonds, and the coefficient of degree n is finite. All series inequalities below are coefficientwise until a positive real evaluation point is specified.

## Lemma 1. Exact deletion at a pivot

Choose p in S and let U = N(p) ∖ (S ∪ F). Branch on the subset M of U occupied by P. Set

$$
T=(S\setminus\{p\})\cup M,\qquad D=F\cup\{p\}\cup(U\setminus M).
$$

Within that branch, deletion of p is a bijection onto C(T,D). To see this, take any surviving vertex and a path in P from it to an original mark. If the path reaches p first, the preceding vertex is a surviving mark or belongs to M. Otherwise the vertex can reach a surviving mark directly along the path. Every surviving component therefore meets T. Conversely, adding p to any member of C(T,D) restores all original marks, preserves all original exclusions and realizes exactly the occupancy M on U. A component meeting M then reaches p, and every other component already meets an original mark. These operations are inverse and change the size by one. In particular,

$$
H_{S,F}(z)=z\sum_{M\subseteq U} H_{T,D}(z).
$$

When T is empty, the only possible parent in this branch is the singleton pivot.

## Lemma 2. An injection for a partition of the surviving marks

Fix a branch and an ordered partition of T into nonempty groups G₁,…,Gₖ. For each site outside T adjacent to at least one mark, assign ownership to the first group it touches. Write Oⱼ for the sites owned by group j. Use the barrier set

$$
B_j=\left(D\ \cup\ (T\setminus G_j)\ \cup\ \bigcup_{h\ne j}O_h\right)\setminus G_j.
$$

There is a size-additive injection from C(T,D) into the ordered product of the C(Gⱼ,Bⱼ). Given a member Q, color the marks by group and color every occupied owned site by its owner. Each such site is adjacent to a mark of its color. Extend the coloring in simultaneous rounds. An uncolored vertex with colored neighbors takes the smallest group index among the neighbors colored at the start of the round. Every component of Q meets T, so the process covers Q. By induction over rounds, every colored vertex has a path of its color to a mark of that group. This remains true if a color has several disconnected components.

The piece of color j contains Gⱼ. Containment in Q ensures that the piece avoids D. Precoloring excludes the other marks and every other group's owned sites. It belongs to C(Gⱼ,Bⱼ). The ordered pieces are disjoint and their union recovers Q, proving both injectivity and additivity of size. For T empty the unique image is the empty tuple. Consequently

$$
H_{T,D}(z)\ \preceq\ \prod_{j=1}^{k} H_{G_j,B_j}(z).
$$

## Lemma 3. Relaxation and lattice isometries

If B′ is contained in B, inclusion maps C(G,B) into C(G,B′) without changing size. An integer translation composed with any square-lattice rotation or reflection gives a size-preserving bijection between the classes before and after the coordinate change. Thus a child state (S′,F′) is admissible when a *single* such isometry sends S′ exactly onto G and F′ into B. Both conditions use the same isometry. This coordinate change preserves the count of oriented polyominoes.

For a finite list of states write Hᵢ for their series. In branch b of row i let J(i,b) be its ordered list of admissible child indices, including repetitions. The three lemmas give

$$
H_i(z)\ \preceq\ z\sum_b\prod_{j\in J(i,b)} H_j(z).
$$

## Lemma 4. A finite supersolution bounds all sizes

Suppose x > 0 and finite nonnegative numbers yᵢ satisfy every inequality

$$
y_i\ \ge\ x\sum_b\prod_{j\in J(i,b)} y_j .
$$

Let Tᵢ(N) be the sum of the terms of Hᵢ(x) of degree at most N. The finite-coefficient argument above makes every truncation well-defined. Every stored state has a mark, so Tᵢ(0) = 0. Assume Tⱼ(N−1) ≤ yⱼ for all j. After removing the leading factor z, a product term contributing through degree N uses only degrees at most N−1 in each child. Nonnegativity allows us to include every combination from the truncated factors. Hence

$$
T_i(N)\ \le\ x\sum_b\prod_{j\in J(i,b)}T_j(N-1)\ \le\ y_i.
$$

An empty product contributes 1, so this also covers the singleton term at N = 1. Induction and monotone passage to the limit give Hᵢ(x) ≤ yᵢ. This argument requires neither strict slack nor a convergence-rate estimate for a numerical iteration.

Translate each fixed polyomino so that the leftmost cell in its bottom row is at (0,0). With y increasing upwards, the sites (−1,0), (−1,−1), (0,−1) and (1,−1) are vacant. This translation is uniquely determined, and its image recovers the translation class. The audit verifies that state 0 is exactly this one-mark, four-exclusion pattern up to one lattice isometry. It follows for every n that A(n)xⁿ ≤ H₀(x) ≤ y₀. Taking nth roots yields λ ≤ 1/x. Here x = 200/853.

## How to reproduce the certificate

Run `python -I run.py` with Python 3.12 and NumPy. The program has no sibling-file or network dependencies and writes its interval to standard output only after all checks pass.

1. **Generation.** Choose the pivot with the fewest undecided neighbors, breaking ties by row and then column. Start a group at the first ungrouped mark and add the mark minimizing its maximum Manhattan distance to the current group, with the same tie rule. Stop at four marks or when the diameter would exceed four. Generate reachable states in discovery order, taking the least mark shape and then the least obstacle list over the eight normalized orientations. Each row stores a compass occupancy mask and an ordered child list for every branch.
2. **State budget.** A search outward from the marks retains the blocked sites it encounters within seven steps. For a new state after 140,000 states, try shorter depths. At depth d < 7 the generator can reuse a state or accept a new one below the threshold 140,000 × (1 + 0.18 × (7−d)). Depth one is the final fallback. The program compares integer multiples of these thresholds. These heuristics were selected by testing radii and budgets, then searching for a common supersolution. They determine which constraints survive relaxation and how much work is needed. Lemmas 1–3 apply to every choice the audit accepts.
3. **Geometry audit.** A separate implementation decodes states to ordinary (x,y) pairs. For each row it chooses the pivot again, constructs the power set of undecided neighbors and consumes each legal mask once. It recomputes and checks the entire partition, reconstructs ownership and barriers, and searches all eight orientations and the translations aligning the mark sets. It checks every child's exclusions against its barriers. Missing masks, extra masks, invalid indices and unverified placements raise exceptions. The generator uses local codes x + 256y with coordinate bounds checked before expansion. The audit uses pairwise coordinate arithmetic throughout. Stored marks have coordinate magnitudes at most 4 and stored exclusions at most 11. Two neighbor steps fit in a box of coordinate radius 13, and the difference of two points in this box has horizontal magnitude at most 26, below the signed-digit cutoff of 128. Transformed displacements are clipped to the local window before recentering, and symmetries preserve the coordinate bound. Lattice animals themselves have no such size restriction.
4. **Witness search.** Starting at zero on a grid with denominator L = 10,000,000, NumPy proposes integer numerators qᵢ by multiplying, summing and rounding upwards until a vector repeats. Checked range estimates protect its signed 64-bit operations. The verifier accepts a vector solely on the following separate test.
5. **Exact verification.** Write x = a/b. For each row let k be its largest arity, increased to one if necessary. Verify that the vector consists of nonnegative Python integers and check
   $$
   b q_i L^{k-1}\ \ge\ a\sum_e L^{k-|J(i,e)|}\prod_{j\in J(i,e)}q_j .
   $$
   This clears the denominators in Lemma 4 with yᵢ = qᵢ/L. Python integer products and sums have arbitrary precision. The program checks the witness for the identified initial state and converts the reciprocal of this same x to an exact decimal. All proof-relevant coordinate and inequality checks use Python integers or exact fractions.
6. **Finite sanity tests.** For a small system, enumerate marked sets by growing one site at a time from all marks and deduplicating. This lists each member of a given size because each component can be grown along paths from its marks. Through size seven, compare the direct counts of every state with the one-step products of the children's *direct* counts. Separately, in both the small and full systems, compute the initial coefficients through size ten of the equality recurrence by memoized convolution. Its formal solution with zero constant terms is determined degree by degree. Check that the coefficients dominate the known fixed polyomino counts. These finite tests supplement the all-sizes argument.

On a Python 3.12.8 host with NumPy limited to one thread, an isolated run took **104.46 seconds** and peaked at **392,495,104 bytes (374.3 MiB)** of resident memory. A second run of the installed file took **102.81 seconds** wall time (102.48 seconds user CPU, 0.27 seconds system CPU) according to the system timing utility. Its only stdout line matched the claim file byte for byte. Peak RSS was taken from the operating system’s child resource usage because the host restricted the utility’s extended statistics. The run generated **245,710 states** and **874,590 branches** and found the witness after **1,154 iterations**. Its initial majorant coefficients at degrees one through ten were 1, 2, 6, 20, 71, 261, 982, 3751, 14481 and 56352. These measurements cover the host run. The Docker checker has separate resource limits.

## Provenance and scope

Bui's convolution method uses marked neighborhoods, local decomposition and a rational supersolution. The pinned Épi extension uses 1,186 pattern types and explicit derivations. The system here is generated from square-lattice adjacency using possibly disconnected marked sets, one pivot deletion per branch, and the same ownership rule for every group partition. It uses no external rule table or supplied witness. [Bui, arXiv:2511.00461v2](https://arxiv.org/abs/2511.00461v2) · [Épi result at the cited commit](https://github.com/BakeLab/Epi-results/tree/97fa6a420f417458e11723c8bceb70f1529e447a/mathematics/klarner)

The theorem gives an enclosure. It does not identify the value of λ, establish optimality for this family of recurrences, or recompute the published lower bound. Its computational step depends on the program implementing the stated inequalities correctly. The independent geometric audit checks the generator's proposed rows, and the integer verifier checks the search result. The mathematical justification for using those checks is given in the four lemmas above.

The search, program and write-up were produced with the OpenAI Codex CLI (model gpt-6.2-astra), supervised and reviewed with Claude Code (model claude-opus-5-5).
