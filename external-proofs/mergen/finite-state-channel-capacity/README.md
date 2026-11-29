# Finite-order Markov inputs for a two-state channel

Leonard MacEachern

There exists an indecomposable finite-state channel for which every finite-order Markov input has a rate strictly below nonfeedback capacity. The result allows arbitrary distributions on the initial input window. The channel has two states, four input symbols, and six output symbols.

## Construction and proof

Write an input symbol as two bits, a control and a payload. The output reports the control and either the payload or an erasure. Control one sets the state to one. Under control zero, state zero stays at zero, while state one changes to zero with probability one half. The channel reveals the payload with probability one in new state one and with probability one half in new state zero.

Let $x$ be the probability of state one given the preceding controls. A reset sends $x$ to one and reveals the payload. A zero sends $x$ to $x/2$ and reveals the payload with probability $1/2+x/4$. Over a cycle consisting of a reset followed by $j$ zeros, the expected number of revealed payload bits is therefore
$$R_{j+1}=1+j/2+(1-2^{-j})/2.$$
The capacity in bits per use is the unique $C>1/2$ satisfying
$$\sum_{j\geq 0}2^{R_{j+1}-C(j+1)}=1.$$
The left side decreases continuously from infinity to zero. The summands give a probability distribution on cycle lengths at the root.

For any block input law, the control entropy plus the expected number of revealed payload bits bounds the mutual information. Conditional on the controls, the erasure pattern is independent of the payloads. Independent fair payload bits give equality. To handle blocks beginning or ending inside a cycle, put $a=2^{1/2-C}$, $b=2^{1-C}$ and
$$v(x)=b\sum_{j\ge0}a^j2^{(x/2)(1-2^{-j})}.$$
Then $v(1)=1$ and $v(x)=b+2^{1/2+x/4-C}v(x/2)$. The reset probability $b/v(x)$ and its complement define the optimizing control law. Applying the elementary relative entropy identity to each conditional control probability and summing gives the block objective as $nC$ plus a difference of endpoint values of $\log_2 v$, less the relative entropy from the optimizing law. The endpoint term is uniformly bounded. Using the optimizer for initial state zero with fair payload bits gives a common capacity lower bound for both initial states, since the reveal probabilities increase with $x$.

Under the optimizer, the probability of exactly $j$ zeros following a reset before the next reset is $q_j=2^{R_{j+1}-C(j+1)}$. This has the form $K a^j\exp(-h2^{-j})$, where $K>0$ and $h=(\log 2)/2$. If $\sum_{i=0}^d t_iq_{j+i}=0$ for every sufficiently large $j$, the analytic function $\sum_i t_i a^i\exp(-h2^{-i}z)$ vanishes at $z=2^{-j}$ and hence identically. Its first $d+1$ Taylor coefficients give a Vandermonde system at the distinct points $2^{-i}$. Thus every $t_i$ is zero.

Fix a finite-order Markov kernel on the full four-letter input alphabet. Its finite matrix for a zero control satisfies its characteristic polynomial. The resulting recurrence for the probabilities of a reset, $j$ zeros and a reset holds for every initial distribution on the input windows. For the optimizer these word probabilities are a positive reset probability times $q_j$ and violate that recurrence. A finite selection of word probabilities therefore separates the two laws. Compactness over initial window distributions and $x\in[0,1]$ gives a block length $L$ and a positive lower bound on relative entropy for this fixed kernel. Conditioning on prior controls only changes the incoming distribution and $x$. The relative entropy chain rule adds the lower bounds on successive blocks. The loss per use stays positive while the endpoint contribution per use vanishes, giving strict nonattainment for every initialization.

## Reproduction

Use the [information theory catalogue](https://github.com/gokhanmergen/information-theory-problems/tree/36fb580be8e2d1f941e799bd0fb7614e5e044b97) at the linked revision with its pinned toolchain and dependencies. Copy this package’s `lean/InfoTheory/Solutions/` tree into the corresponding directory of the checkout. From its root run

```sh
python3 scripts/verify_proof.py --check-lock
python3 scripts/verify_proof.py --verify finite-state-channel-capacity
```

The accepted declaration is `InfoTheory.Solutions.FiniteStateChannelCapacity.disproof`. The verification record reproduces the statement-lock and proof-checker output from the recorded run. The 15 Lean source files are byte-identical to the files used for that run.

## Relation to prior work

Chen and Siegel proved that optimized Markov input rates converge to capacity as the order grows. Their result covers finite-state ISI channels and extends to indecomposable finite-state channels with finite output entropy. The required order can depend on the target error tolerance. [Chen and Siegel, Theorem 1, Section IV, and Appendix](https://doi.org/10.1109/TIT.2007.915709)

Marcus, Petersen, and Williams gave a deterministic, input-constrained example in which no finite-order Markov source attains capacity. The inputs in that example must follow paths of a four-spoke graph. Its outputs indicate visits to the central vertex, and the set of allowed output sequences is the golden-mean shift, which forbids adjacent ones. Han, Marcus, and Wu give the graph parameters and a criterion that rules out a finite-order Markov lift of the maximum-entropy output law. In their original proof (pp. 287–289), the two cycles each account separately for the same positive term and both contribute on a third residue class. Corollary 3.3 (p. 292) gives a hidden Markov capacity achiever in the deterministic, constrained setting. [Marcus, Petersen, and Williams, Section 3](https://doi.org/10.1090/conm/026/737408), [Han, Marcus, and Wu, Proposition 4.1, Example 8.6, and Lemma 9.4](https://doi.org/10.1017/etds.2023.103)

The earlier example also yields an unconstrained indecomposable counterexample via the following extension. Accept every sequence of graph vertices. Write $E_t=1$ when the pair $(x_{t-1},x_t)$ violates the graph and $Q_t=1$ when $x_t$ is the central vertex and $x_{t-1}$ is another vertex. Emit $Y_t$ with a one-use delay. If $E_t=1$ and $Y_{t-1}=0$, emit an independent fair bit. If $E_t=1$ and $Y_{t-1}=1$, emit zero. For $E_t=0$, emit $Q_t$ if both adjacent pairs are legal and zero otherwise. The channel needs the last three raw vertices and the previous output. After three common inputs, the next update can reach a common state with probability at least one half. Every output obeys the golden-mean constraint, and a legal path recovers the original labels after the initial boundary.

This extension has capacity equal to the topological entropy of the golden-mean shift. Legal paths attain this rate using a stationary lift of the maximum-entropy output law. Each interior illegal transition contributes at least half a bit to conditional output entropy in expectation, since the preceding output is zero with probability at least one half given the input. For a finite-order kernel, take the stationary law given by the Cesàro limit of its input-window distributions. Positive illegal-transition frequency forces strict loss by this entropy bound. If the frequency is zero, the averaged output block distributions converge to those of the original factor code applied to the stationary law. Block entropy subadditivity and concavity bound the original output entropy rate above by that of this Markov lift, which is strictly below capacity. The two-state reset/erasure construction above gives a separate direct proof, with an explicit renewal law and a per-kernel divergence bound.

Contact: Leonard MacEachern · Department of Electronics, Carleton University, Ottawa, Canada · [Leonard.Maceachern@carleton.ca](mailto:Leonard.Maceachern@carleton.ca) · [@DrMacEachern](https://x.com/DrMacEachern) · ORCID <https://orcid.org/0009-0006-4396-520X>

## License and citation

Original Lean source files (.lean) in this contribution are licensed under the MIT License. The accompanying original proof notes, README, and other original documentation are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). Copyright 2026 Leonard MacEachern. External dependencies and cited works retain their respective terms.

Proof archive: https://doi.org/10.5281/zenodo.24618290
