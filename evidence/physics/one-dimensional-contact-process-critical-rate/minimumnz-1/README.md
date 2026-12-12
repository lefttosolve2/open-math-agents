# A lower bound for the one-dimensional contact process

The critical rate lies in \([31727/20000,\,971/500]\), in the convention where an occupied site recovers at rate one and each directed nearest-neighbor infection arrow has rate \(\lambda\). The lower endpoint is established here. The upper endpoint \(1.942\) is [Liggett's bound](https://doi.org/10.1214/aop/1176988285), as listed in the problem brief.

The finite-window comparison is the reflection of the construction of [Ziezold and Grillenberger](https://doi.org/10.2307/3214228). Related certificates appear in [PR #225760](https://github.com/lefttosolve2/open-math-agents/pull/225760) and [PR #225781](https://github.com/lefttosolve2/open-math-agents/pull/225781). This certificate uses a permanently occupied tail, a wider window, and a potential represented by an embedded tensor train.

## Finite-window comparison

Aggregate the independent rate-one death marks and rate-\(\lambda\) infection arrows in the usual graphical construction. Start an auxiliary process with every site at \(x\le 0\) occupied. Its state is a rightmost occupied site \(R\) together with the \(w\) bits \(x_i\) at \(R-i\), for \(1\le i\le w\). It has no occupied sites to the right of \(R\). All sites at \(R-i\) with \(i\ge w+1\) are permanently occupied for as long as they are outside the window. Use the original marks and arrows for the updates that can change the stored state. When the right edge moves, fill the whole new discarded tail.

The auxiliary chain dominates the contact process from the single seed at the origin under the shared graphical construction. At a death mark in the retained window both processes remove the corresponding infection if present. A death in the auxiliary tail leaves its occupation in place. Every infection arrow into a still-vacant site of the auxiliary process is honored whenever its source is occupied in the auxiliary process. The source is occupied there whenever it is occupied in the original process. Enlarging the auxiliary occupied set by filling the new tail preserves inclusion. All remaining marks and arrows leave the auxiliary configuration unchanged. The total rate of changes of the auxiliary state is uniformly bounded by \((w+1)(1+2\lambda)\), so the coupled auxiliary process is well defined for all finite times.

Write \(s=\sum_{i=1}^w x_i2^{i-1}\) for the word and \(M=2^w-1\). Let \(g\) be the index of the first occupied site behind the edge, taking \(g=w+1\) when \(s=0\). The transitions are as follows.

- At rate \(\lambda\), an infection to the right moves \(R\) forward one and sends \(s\) to \(f(s)=((s\ll1)\mathbin{\vert}1)\mathbin{\&}M\).
- At rate one, recovery at \(R\) moves the right edge backwards \(g\) sites. The new word consists of the old bits beyond index \(g\), followed by ones from the filled tail. Thus it is \(d(s)=(s\gg g)\mathbin{\vert}(M\mathbin{\mathrm{xor}}(M\gg g))\).
- At an internal site \(i\), the bit is flipped at rate one if occupied. At a vacant internal site the flip rate is \(\lambda(x_{i-1}+x_{i+1})\), with \(x_0=x_{w+1}=1\). These flips leave \(R\) fixed.

Let \(h\) be a bounded real function of the word. The generator applied to \(R+h(s)\) is
\[
\lambda-g+\lambda[h(f(s))-h(s)]+[h(d(s))-h(s)]
  +\sum_{i=1}^{w} \operatorname{rate}_i(s)
                [h(s\mathbin{\mathrm{xor}}2^{i-1})-h(s)].
\]
If this is at most \(-\epsilon\) in every word, for some \(\epsilon>0\), the right edge tends to the negative side in probability. Indeed the compensated process for \(R+h(s)\) is a square-integrable martingale with variance \(O(t)\) by the bounded jump size and bounded total rate. The compensator is at most \(-\epsilon t\). Since \(h\) is bounded, Chebyshev's inequality gives \(\Pr(R_t\ge0)\to0\). Reflect the auxiliary construction to bound \(\Pr(\text{some original occupied site at or below }0)\) in the same way. A nonempty original row has a site on at least one of these two sides. Thus its probability tends to zero, and the monotone graphical coupling in \(\lambda\) gives the claimed lower bound on \(\lambda_c\).

## Certificate and arithmetic

The compressed data are a proposal for \(h\). The search approximated solutions of the finite-chain Poisson equation at two nearby rates, interpolated them, and compressed the resulting table by successive low-rank matrix factorizations. The verifier expands the proposal by contracting the factors and rounds each entry onto the grid \(2^{-21}\mathbb Z\). This uses floating point only to select a candidate. The realized integer table, including any rounding differences between machines, is the witness whose generator the program checks.

For the replay, write \(\lambda=a/b\) and \(H=2^{21}h\). The verifier computes the displayed generator times \(b\,2^{21}\) for each of the \(2^w\) words using signed integers. The right-shift and bit operations compute the word transitions exactly. The checked bound
\[
 (a+b(w+1))2^{21}+(a+b+w\max(b,2a))(\max H-\min H)<2^{62}
\]
controls every signed arithmetic term and partial sum. The small integer rate numerators and the width ensure that the unsigned bit masks and parent-count products also fit their storage. The arrays are processed in blocks to stay within the memory limit. The lower endpoint is printed only if the integer maximum is strictly negative.
