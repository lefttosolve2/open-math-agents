# An upper bound for the square-lattice hard-core uniqueness threshold

The verifier proves the taxi-walk growth bound 1.5858 over 108,837,588 automaton rows. The new upper endpoint for the activity is 3,327,516,316,259,681/625,000,000,000,000.

The lower endpoint 2.538 is the uniqueness bound of [Sinclair, Srivastava, Štefankovič and Yin](https://arxiv.org/abs/1306.0431). The new upper endpoint follows from a bound on the taxi-walk connective constant, \(\mu_{\rm taxi}\). [Blanca et al., Theorem 2.3](https://arxiv.org/html/1611.01115#S2) prove coexistence for every activity strictly above \(\mu_{\rm taxi}^4-1\). Thus \(\mu_{\rm taxi}\le r\) implies \(\lambda_u\le r^4-1\) under the definition in the problem brief. The argument uses no hypothesis on the number of transitions.

The earlier [PR #227285](https://github.com/lefttosolve2/open-math-agents/pull/227285) also uses a forbidden-word automaton and an integer vector bound. Its generator explores whole paths through length 44 with pruning. This verifier joins pairs of half walks, including all generated polygons through length 48 and the length-52 family whose turn word begins with 00100. The verifier constructs the automaton a layer at a time in integer arrays.

## Forbidden-word enumeration

In the Manhattan lattice the available horizontal edge points east for even rows and west for odd rows, and the vertical edge points north for even columns and south for odd columns. A taxi walk is directed, visits distinct vertices, and never turns on two consecutive steps. Encode the first edge by its axis, then write 0 for straight and 1 for turn. The word 11 is forbidden.

A closed directed simple walk with a specified first east edge supplies another forbidden word. Its straight/turn code cannot occur at any offset in a taxi walk. Indeed, moving the segment's starting point \((a,b)\) to zero by
\[
(x,y)\longmapsto \big((-1)^b(x-a),\;(-1)^a(y-b)\big)
\]
preserves edge directions and straight/turn letters. Swapping the two coordinates, when required, sends the first edge east and preserves the same letters. The closed word would force a repeated vertex.

For length \(2n\) the verifier enumerates simple directed half walks of length \(n\) starting east. It also needs all half walks in the reversed orientation starting at the origin. Negating both coordinates sends an east-starting directed half walk to a west-starting reversed-orientation half walk. Negating and swapping gives the south-starting half walks. These two possibilities cover the reversed outgoing edges at the origin. Group both halves by their terminal coordinate. Matching terminal coordinates gives a candidate closed walk formed by a forward half followed by the reversal of the other half. The interiors must be disjoint, which is checked by exact bitwise intersection of supports on a finite square. Both halves already have distinct vertices. The new turn at the join must be compatible with the adjacent turns on both halves. The resulting word includes the turn at the join and all the internal turns in the second half in reverse order. We can use any subset of these words, since removing forbidden patterns only enlarges the counted language.

## Exact exponential bound for the language

The trie nodes are the distinct prefixes of all the forbidden words. An empty suffix is the root, and a separate index zero denotes a rejected continuation. The sorted integers in each trie layer are words of that layer's fixed length, including any leading zeros. Shifting a child word right by one bit identifies the parent. The layer order therefore gives a breadth-first Aho–Corasick construction. At a valid prefix, the failure state is the longest proper suffix which is a trie prefix. On a missing child, use the already built transition on that suffix. On an existing child, propagate a rejection from the suffix transition or on reaching a forbidden word itself. At the longest layer every child is a forbidden word, so that layer requires no allocated rows. This construction rejects exactly words containing a forbidden pattern.

Let \(A\) be the matrix counting the two surviving transitions from each allocated state. Choose positive integer weights \(v_i\) for all allocated states except the rejection sentinel, whose weight is zero. The verifier checks
\[
(Av)_i \le r v_i
\]
in every row of the automaton. Therefore the number of surviving words of length \(k\) from the root is at most \(r^k v_{\rm root}\), by positivity and induction. Including the two choices for the first edge affects only the constant factor. Every taxi walk is included, so the bound on \(\mu_{\rm taxi}\) follows.

The code uses rounded iterations only to construct the integer candidate vector. The final row check is exact. Weights are stored as 32-bit unsigned integers and sums and scaled comparisons use signed 64-bit integers. For \(r=a/b\), the initial bound on \((a+2b)2^{32}\) covers the products, residuals and ceiling addition. Each next weight is explicitly checked to fit before conversion. The compact transition table and blockwise updates keep memory finite. The final fourth power and output endpoints use Python fractions.
