# A lower bound for oriented bond percolation on the square lattice

For independent bonds directed up and right, this computation certifies

\[
\frac{167809}{262144} \leq p_c \leq \frac{2}{3}.
\]

The computed lower endpoint is about 0.64014053. The upper endpoint is Liggett's published bound, also cited explicitly for this bond model in Section 2.3 of Gomes, Pereira and Sanchis. [Liggett (1995)](https://doi.org/10.1214/aoap/1177004698) · [Gomes, Pereira and Sanchis](https://arxiv.org/abs/2106.10388)

The width-27 construction and the candidate potential are due to @Interne52105110. That submission checked a depth-three generated tail at \(p=0.6401\). The verifier here uses depth seven and integrates the generated tail directly into the factors of the potential, before enumerating any of the full-width profiles. This permits testing a higher \(p\) with the same potential. The check evaluates the inequalities at the new depth and probability from scratch. Codex (GPT-6) assisted with the implementation and write-up. [Earlier certificate and potential](https://github.com/lefttosolve2/open-math-agents/pull/217812) · [Belitsky and Ritchie (2006)](https://arxiv.org/abs/math/0412348)

## Domination and the drift criterion

Use coordinates \((t,j)=(x+y,x)\). The parents of \((t+1,j)\) are the sites at \(j-1\) and \(j\) on level \(t\). Given \(s\) occupied parents, mark the site occupied if its independent uniform random variable falls below \(1-(1-p)^s\). Each site's incoming bonds are disjoint from the other incoming bonds on its level, so this update has the same law as bond percolation and is monotone in the parent states.

Write \(w=27\) and \(K=7\). At time \(t=K\), start the dominating process with all bits occupied between \(m=0\) and \(b=m+w\). At later times \(m\) is the smallest occupied coordinate of its stored prefix, and \(x_1,\ldots,x_w\) are the bits immediately to its right. To take a step, put zeros at \(j<m\) and retain the stored values through column \(b\). For \(j>b\), begin with all sites occupied at time \(t-K\). Evolve this part for \(K\) levels with the same uniforms as the original process, fixing the boundary at \(j=b\) to one through time \(t-1\). At time \(t\) restore the stored bit at \(b\) and apply the update to the whole layer. The updated layer contains the actual layer because each part of its input contained the corresponding part of the actual input. Keep the prefix beginning at the first new occupied site \(m'\), through column \(m'+w\).

Columns can be revealed in increasing order because an update uses its own column and its left neighbour. Finding the new prefix never requires revealing uniforms beyond its right boundary. The boundary is nondecreasing because no site to the left of \(m\) can become occupied. Thus conditional on the explored history, the uniforms at times up to \(t\) strictly beyond \(b\) still have their independent original laws. All uniforms at time \(t+1\) are fresh. This justifies regenerating the finite-depth tail in each transition.

Let \(k=m'-m\) and \(x'\) be the updated profile. The check establishes a uniform strictly negative upper bound on

\[
\mathbb E[1/2-k+V(x')\mid x]-V(x).
\]

Each tail column has an independent chance \(p^{K+1}\) of producing an occupied output by having all \(K+1\) of its uniforms below \(p\). The waiting time past the explicit prefix therefore has a uniform geometric tail. Since \(V\) is bounded, the centred increments of \(t/2-m_t+V(x_t)\) have uniformly bounded second moment. The sum of those martingale differences has variance \(O(t)\). Negative drift and Chebyshev's inequality imply \(\Pr(m_t\leq t/2)\to0\). The original single-seed cluster is dominated by this process on the left of the diagonal midpoint. Reflection, which sends \(j\) to \(t-j\), gives the same estimate for its right half. Survival to level \(t\) has probability tending to zero. Monotonicity in the bond probability proves the lower endpoint.

## Evaluating every profile

The stored potential is the scalar product of matrices \(A_1[x_1]\cdots A_w[x_w]\), where every entry is a binary32 dyadic rational. In a generated tail column, the hidden state consists of its \(K\) generated bits in time order. Both adjacent columns start occupied. Conditioned on the previous column, the new column's bits are generated in time order by the same one- or two-parent probabilities. The last update is the column's output bit. Let \(T_y(a,b)\) be the probability of hidden state \(b\) and output \(y\) given the preceding state \(a\).

The expected contraction of the final \(r\) factors, given hidden state \(a\), is a vector \(B_r(a)\). Start at \(B_0(a)=1\). For each additional factor apply

\[
B_{r+1}(a)=\sum_{b,y}T_y(a,b)\, A_{w-r}[y] B_r(b).
\]

The program eliminates the hidden bits in reverse time order, so it keeps these vectors without building the dense matrices \(T_y\). At the explicit boundary the initial hidden state is \(K-1\) ones followed by the stored bit \(x_w\). If all explicit outputs fail, the remaining reward is bounded by a supersolution \(h\) of

\[
h\ \geq\ T_1 B_w + T_0(h-1).
\]

The sup-norm contraction factor of this affine map is at most \(1-p^{K+1}\). Thus a verified supersolution bounds the reward including the cost of waiting for the first success.

For a first explicit success at position \(k\), contract the known post-success output bits with \(B_k\) and add \(1/2-k\). Partition the table into blocks by the first four output bits. Inside each block, integrate the remaining explicit outputs from right to left. When summing out output \(y_j\), condition on its already present parent \(x_j\) and introduce \(x_{j-1}\). Weight each block by the exact probability of its fixed four bits, evaluated separately for each input prefix. Subtract the old potential and take the maximum over all \(2^{27}\) input profiles.

## Roundoff bounds

The calculation uses nearest-rounded IEEE binary64. The one- and two-parent probabilities, their complements, and the imported binary32 coefficients are exactly representable. The probability of a block is formed with `Fraction` and converted to binary64 once.

The code checks in exact dyadic arithmetic that the first factor has Frobenius norm at most 12000. For each remaining factor it stacks the transposes of the two slices vertically and bounds every absolute row sum of the resulting Gram matrix by 1.001. Each slice consequently has induced Euclidean norm at most 1.001. The product of these bounds is strictly below 12500. Convex averaging preserves the maximum vector norm. The proposed waiting values are checked to have magnitude at most 15000, and the integer displacement offsets have magnitude at most 28. In the following error bounds, 16000 bounds the norm scale of any partial contraction, full scalar reward, or waiting evaluation.

Let \(u=2^{-53}\). A dot product of length at most 24 has error bounded by \(\gamma_{48}\) times the sum of the absolute products, with \(\gamma_{48}=48u/(1-48u)<50u\). For one matrix-vector multiplication, the absolute-entry matrix has operator norm at most the Frobenius norm, at most \(\sqrt{24}\) times the matrix norm. Allow \(512u\) per matrix-vector multiplication or final dot product on the corresponding norm product. A convex blend contributes at most \(16u\) times the largest input norm, including formation of the two products and their sum. For a vector of states we use its maximum row norm, so previous errors do not grow under averaging. Products of the allowed norm factors bound the propagation through each pair of contractions. The integer displacement addition, block weight conversion and multiplication, and the sum of 16 block terms use at most 64 additional allowances of \(16u\). These bounds also allow absolute errors below \(2^{-990}\) at each stage for underflow.

For either a full conditional reward or the evaluation of the waiting residual, fewer than 30 dot-product allowances and 512 blend allowances suffice. For example, the generated part uses at most \(27(K+1)\) blends along a contraction, and the explicit part at most 27 more. A bound on the total absolute error for one such expression is

\[
16000\bigl((1+512u)^{30}(1+16u)^{512}-1\bigr)+2^{-950} < 5\cdot10^{-8}.
\]

The iteration that proposes \(h\) may have arbitrary error. Only its final binary64 values are used, and its residual must be at most \(-2^{-21}\) in the computed check. This is enough to certify the exact supersolution inequality. For the final drift the subtraction of the old potential adds the error of one more contraction and one rounding. The program rounds the computed maximum up to a multiple of \(2^{-24}\) and adds \(2^{-20}\), which covers the resulting error. It prints the claimed interval only when this exact upper bound on the drift is strictly negative.

Run `python -I run.py` with the project's pinned Python 3.12 and NumPy environment. The only inputs are the parameters and the embedded candidate potential. In the project's network-isolated Docker image the run certified a drift of at most \(-379/16777216\). An independent exact enumeration compared the verifier's maxima for widths 1 through 5 at depths 1 through 3 and two dyadic probabilities.
