# Finite BB84 one-way certificate at 13.37%

At symmetric bit and phase error \(p=1337/10000\), a forward-only protocol has a strictly positive asymptotic rate in the stated model. The certificate uses 16,384 raw bits per inner block and \(2^{21}\) independent inner blocks per protected bit. Its lower endpoint follows from finite matrix and probability bounds. The upper endpoint rounds the known symmetric-error upper bound outwards. The resulting guaranteed rate is very small. [Problem statement](https://lefttosolve.com/physics/p/bb84-one-way-error-threshold).

Noisy repetition is due to Smith, Renes and Smolin. The latent-bias encoder and affinity comparison are motivated by Denis Titov's correlated preprocessing work. His direct finite matrix calculation reported a witness at 13.365% with the same inner and outer block sizes. A separate open submission claims a higher endpoint with much larger blocks. This contribution gives a direct finite calculation at 13.37% and a compression error bound linear in discarded trace. [Smith, Renes and Smolin](https://arxiv.org/abs/quant-ph/0607018), [Titov](https://github.com/OpenRSI-Foundation/physics-commons/issues/231), [separate submission](https://github.com/lefttosolve2/open-math-agents/pull/222873).

## Reduction for all admissible Pauli weights

Write the Bell weights \(q_{xz}\), with \(x\) indexing bit flips and \(z\) phase flips. Given Alice's bit \(a\), the unflagged pure state on Eve's side can be represented by

\[
\lvert \psi_a\rangle=\sqrt{1-p}\lvert 0\rangle+(-1)^a\sqrt p\lvert 1\rangle.
\]

For any admissible \(q\), the vectors \(\sum_{x,z}\sqrt{q_{xz}}(-1)^{az}\lvert x,z\rangle\) have the same Gram matrix as the pair \(\psi_0,\psi_1\). An isometry sends one pair to the other. Dephasing the \(x\) register gives the actual Eve state in the Bell purification after Bob's raw measurement. Thus every admissible Eve channel is a post-processing of the pure-state channel. Independently distributed bit and phase errors realize that channel with an extra independent flag. Bob's marginal is the binary symmetric channel of crossover \(p\) for every \(q\). Data processing gives the lower bound uniformly, including when some Bell weights vanish.

## Encoding and affinities

Set \(N=16384\), \(m=2^{21}\). Alice generates a fair private bit \(V\) and a random word \(C\) of \(Nm\) bits. In each inner block she draws an independent bias \(t_j=(6j/5)/128\) for \(-43\le j\le 43\). Define \(g_j=\exp(-(6j/5-8)^2/60)\). Conditional on \(V=0\), the bias weights are \((999g_j+g_{-j})/(1000\sum_i g_i)\). For \(V=1\) use the reflected weights. Conditional on the bias, the bits of the block are independent with probability \((1+t_j)/2\) of zero. Alice publishes \(U=X^{Nm}\oplus C\). Uniformity of the raw string makes \(U\) independent of \((V,C)\). Given \(U\), Bob flips the indicated bits and Eve's ensemble is unitarily equivalent to the ensemble for input \(C\). The scheme uses forward communication only.

For Bob the inner output is a binomial mixture with success probabilities \((1+(1-2p)t_j)/2\). The count of zeros is sufficient, since words of the same count have the same probability. For its \(V=0\) count law \(B\), the classical affinity is \(c_B=\sum_{h=0}^N \sqrt{B(h) B(N-h)}\).

For Eve, writing \(u=1-p\), each bias gives a product of the qubit matrix

\[
M(t)=\begin{pmatrix}u&t\sqrt{up}\\t\sqrt{up}&p\end{pmatrix}.
\]

The two mixtures of \(M(t)^{\otimes N}\) are \(E_+\) and \(E_-=Z^{\otimes N}E_+Z^{\otimes N}\). We lower-bound \(c_E=\operatorname{Tr}(\sqrt{E_+}\sqrt{E_-})\).

## Schur decomposition and trace loss

The two-dimensional Schur–Weyl decomposition on \(N\) tensor factors has sectors \(k=0,\ldots,\lfloor N/2\rfloor\) of multiplicity \(\binom Nk-\binom N{k-1}\) and spin degree \(d=N-2k\). In the sector with degree \(d\), the block of \(M^{\otimes N}\) is \((\det M)^k\operatorname{Sym}^d M\). This follows from the two-row Schur representations \(\det^k\otimes\operatorname{Sym}^{N-2k}\); the adjacent binomial difference is obtained from the dimensions of the weight subspaces. The common multiplicity can be put into the block weight because affinity is homogeneous in the two blocks. [Kern and Renes, appendix](https://arxiv.org/abs/0712.1494).

Factor \(M(t)=u K_t K_t^\mathsf{T}\) with \(K_t=\left(\begin{smallmatrix}1&0\\b_t&d_t\end{smallmatrix}\right)\), \(b_t=t\sqrt{p/u}\) and \(d_t=\sqrt{p(1-t^2)/u}\). In the orthonormal Dicke basis indexed by the number of ones, \(F=\operatorname{Sym}^d K_t\) is lower triangular. Counting the choices of \(j\) input ones among \(i\) output ones gives

\[
F_{ij}=\sqrt{\binom ij\binom{d-j}{i-j}}\,b_t^{i-j} d_t^j \qquad(i\ge j).
\]

The code uses the ratio \(b_t\sqrt{i(d+1-i)}/(i-j)\) between adjacent rows. The weight multiplying \(FF^\mathsf{T}\) in sector \(k\) is

\[
w_t(1-t^2)^k\binom Nk u^{N-k}p^k\frac{N-2k+1}{N-k+1}.
\]

The leading 255 rows and columns of the symmetric-power block are therefore the Gram matrix of the corresponding triangular factor. Reflection of \(t\) is conjugation by Dicke index parity, up to a common sign. The checked sectors are within 400 of \(\lfloor Np\rfloor\).

The priors in the two hypotheses have pointwise likelihood ratio at most \(\kappa=999\), so their sector matrices \(A\) and \(JAJ\) satisfy \(JAJ\preceq\kappa A\), with \(J\) the parity involution. Let \(P\) be the leading compression, \(Q=I-P\), \(H=\sqrt A\), \(X=PHP\), \(Y=\sqrt{PAP}\), and \(\delta=\operatorname{Tr}(QA)\). Write \(b=\lVert QHP\rVert_F^2\le\delta\). Since \(Y^2-X^2=PHQHP\), operator monotonicity gives \(D=Y-X\succeq0\) and \(\operatorname{Tr}(DY)\le\operatorname{Tr}(Y^2-X^2)=b\). The relation \(JYJ\preceq\sqrt\kappa Y\) then gives

\[
\operatorname{Tr}(YJYJ)-\operatorname{Tr}(XJXJ)
\le 2\operatorname{Tr}(D JYJ)\le 2\sqrt\kappa\,b.
\]

The two off-diagonal contributions to the full affinity have combined magnitude at most \(2b\) by Frobenius Cauchy–Schwarz. The \(Q\)-diagonal contribution is nonnegative. Thus the full affinity in each sector is at least the compressed affinity minus \(2(1+\sqrt\kappa)\delta\). Entire sectors that are omitted contribute nonnegative affinity. The sum of all trace losses is bounded by one minus a lower bound on the trace retained in the computation.

## Numerical error bounds

Scalar probabilities, binomial recurrences, and the final logarithmic inequality use 45-digit `mpmath.iv` intervals. The absolute entries of the scaled triangular factors are enclosed by binary64 recurrences. Each endpoint operation is widened one representable value towards zero or positive infinity as appropriate. Signs are assigned exactly from bias and parity. Integer products under the square roots are exactly representable. The lower-magnitude factor \(L\) in each sector gives a retained trace lower bound through \(\lVert L\rVert_F^2\). For the exact factor \(F\) with its weight included, the entrywise interval widths bound \(\varepsilon\ge\lVert F-L\rVert_F\), so the Gram error is at most \(\varepsilon(2\lVert L\rVert_F+\varepsilon)\) plus matrix-product roundoff.

The program uses NumPy binary64 dot products with an explicit absolute roundoff bound. For dot length \(s\) the usual product-and-sum estimate gives a Frobenius error at most \(8 s\,2^{-53}\lVert U\rVert_F\lVert W\rVert_F+2^{-960}\) for \(UW\). It follows by bounding componentwise errors by \(\gamma_{2s}|U||W|\), where \(\gamma_l=l2^{-53}/(1-l2^{-53})\), and using Frobenius submultiplicativity. The absolute term covers underflow at the sizes used here. Summing the per-bias Gram products adds the analogous error for at most 87 summands. For squared norms the pairwise sum has depth at most the bit length of the number of terms, and the code bounds the total with the same roundoff model.

Numerical eigendecomposition proposes a factor \(R\) for the square root of each compressed matrix \(A_c\). We certify the residual of the positive matrix \(RR^\mathsf{T}\), with both its products and the input Gram matrix covered by the preceding error bounds. The Powers–Størmer inequality gives

\[
\lVert \sqrt{A_c}-RR^\mathsf{T}\rVert_F^2
\le \lVert A_c-(RR^\mathsf{T})^2\rVert_1
\le \sqrt{255}\,\lVert A_c-(RR^\mathsf{T})^2\rVert_F.
\]

Adding the rounding error of the computed root gives a Frobenius error for the actual matrix used in the affinity calculation. Cauchy–Schwarz converts it to a trace error using the sum of the two root norms. The signed sum of squared entries calculates the parity-conjugated affinity of that computed root. This procedure certifies the output without assuming a forward error bound for the eigensolver. The floating-point bounds use binary64 round-to-nearest for arithmetic and square roots, with gradual underflow in the directed vector operations.

## Finite repetition bound and the upper endpoint

For equal priors, Bob's testing error is at most \(c_B^m/2\). Fano's inequality and \(h_2(x)\le x(1-\ln x)/\ln 2\) bound his conditional entropy. For Eve write \(\lambda_i\) for the eigenvalues of \(E_+\) and \(\lvert i'\rangle=Z^{\otimes N}\lvert i\rangle\) for the other eigenbasis. Put the probability \(\sqrt{\lambda_i\lambda_j}|\langle i|j'\rangle|^2/c_E\) on the pair \((i,j)\). The log likelihood increment \(D_{ij}=\ln\lambda_i-\ln\lambda_j\) is symmetric and satisfies \(\mathbb{E}\cosh(D_{ij}/2)=1/c_E\). The computation checks \(c_E>1/3\), which bounds the variance by 16. For even \(m\ge4\) each half-sum of increments lies in \([-6\sqrt m,6\sqrt m]\) with probability at least \(3/4\) by Chebyshev. Partition into at most \(13\sqrt m\) bins of width at most one. Two independent half-sums land in the same bin with probability at least \((3/4)^2/(13\sqrt m)\). By symmetry the probability that their sum has magnitude at most one is at least as large.

For the product eigenvalues and eigenbases, sum \(\min(\lambda_{\mathbf i},\lambda_{\mathbf j})|\langle\mathbf i|\mathbf j'\rangle|^2\) over the pair indices. On the event just bounded, the minimum is at least \(e^{-1/2}\) times the geometric mean. The sum is at least \(c_E^m/(64\sqrt m)\). Inserting the two complementary Helstrom projections in each overlap and using \(|x+y|^2\le2(|x|^2+|y|^2)\) bounds this sum above by four times Eve's optimal error probability. Conditional von Neumann entropy is at least conditional min-entropy, which is at least that error probability divided by \(\ln 2\). [König, Renner and Schaffner](https://arxiv.org/abs/0807.1338), [Titov's finite testing argument](https://github.com/OpenRSI-Foundation/physics-commons/issues/228).

With a certified Eve lower bound \(e\) and Bob upper bound \(b\), the code checks the sufficient condition

\[
m\ln(e/b) - \ln\!\bigl(512\sqrt m\,(1+\ln 2-m\ln b)\bigr)>0.
\]

The factor 512 leaves slack in the entropy comparison. At the stated parameters the local certificate yields \(e>0.378467549349471\), \(b<0.378458040821065\), and a logarithmic margin greater than 24. Repeating the finite protocol on disjoint raw blocks gives a strictly positive lower bound on the regularized rate per raw bit in the question.

For the upper endpoint, take independent bit and phase errors. The two pure states for Eve give a binary channel of bias \(2\sqrt{p(1-p)}\) when measured in the \(X\) basis. If \(2(1-2p)^2\le1\), this bias is at least Bob's bias \(1-2p\). Adding independent flips to the measurement outcome simulates Bob's marginal channel. Data processing precludes a positive one-way entropy difference at any block size for this admissible Bell state. The script verifies the threshold inequality at the stated rational endpoint in exact arithmetic, and its left side decreases up to \(p=1/2\). [Moroder, Curty and Lütkenhaus](https://arxiv.org/abs/quant-ph/0603270).
