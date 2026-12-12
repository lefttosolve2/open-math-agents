# Honeycomb monomer–dimer entropy at unit activity

The entropy per vertex is the natural logarithm of the number of matchings divided by the number of vertices, in the infinite-lattice limit. The two exact decimal endpoints are in `claim.json`. Their difference is **1.52772583617415091965 × 10⁻¹⁰⁵**. Both lie strictly inside the interval in PR 251469, whose width is 2.69889669135596113396 × 10⁻¹⁰⁵. This reduces the width by 43.3944% and fixes the same 104 rounded decimal places. The exact value of the entropy remains open. [Left to Solve problem](https://lefttosolve.com/physics/p/honeycomb-lattice-monomer-dimer-entropy) · [Earlier interval](https://github.com/lefttosolve2/open-math-agents/pull/251469)

## Computation and credit

Run `python3 -I run.py` with Python 3.12 and NumPy 2.2.6. All witness data are embedded. The program needs one CPU and no network. It prints a JSON object with the rational endpoints represented as decimal strings.

Igor Kotenkov (stalkermustang) supplied the rank-196 matrix-product witness and the three certified spectral contractions. NickPlaysCrypto supplied the finite-cylinder proof, mixed traces and two-sided variance method, with complementary eigenvalue bounds −0.103 and 0.217. This extension supplies **two real polynomial filters involving both the eigenvalue and its complex conjugate** and eight additional mixed traces. It tightens the complementary bounds to **−0.04478 and 0.14301**. The earlier finite-cylinder and witness estimates enter with the same constants. [Kotenkov’s witness and proof](https://github.com/lefttosolve2/open-math-agents/tree/1737f6a5262e6a0c7c76ea9459618f34f70f9bce/evidence/physics/honeycomb-lattice-monomer-dimer-entropy/stalkermustang-1) · [NickPlaysCrypto’s verifier and derivation](https://github.com/lefttosolve2/open-math-agents/tree/f33cf8ffb441cf176fdb7ff86cb933101b27aa13/evidence/physics/honeycomb-lattice-monomer-dimer-entropy/NickPlaysCrypto-1)

## Spectral bounds

Use the row transfer matrix R on a periodic cylinder of 2m columns, with m = 192. R is real and strictly positive. Its transpose equals R composed with a cyclic shift, and R commutes with the shift. Thus R is normal, its Perron eigenvalue λ is simple, and R is symmetric on the shift-invariant subspace containing the trial vector f. The cylinder entropy per vertex is log(λ)/(2m).

Let θ = ⟨f,Rf⟩/⟨f,f⟩, and V = ⟨Rf,Rf⟩/⟨f,f⟩ − θ². The inherited exact contractions give 0 < t ≤ θ ≤ u and 0 < vₗ ≤ V ≤ vᵤ. In particular λ/t ≥ 1. For the eigenvalues z of R/t over the *whole* space, including multiplicity, normality gives

    Σ zᵖ conjugate(z)ᑫ = tr(Rᵖ(Rᵀ)ᑫ) / t^(p+q).

The traces are real and unchanged by interchanging p and q. The code bounds each trace for 1 ≤ p ≤ 4 and 0 ≤ q ≤ p. For each of p+q rows, a two-site cell is specified by its two horizontal boundary bits x,y and two vertical bits h,e. A forward row permits h+x ≤ 1 and e+y ≤ 1. A backward row interchanges x and y. An allowed cell has weight two if all four bits vanish (the internal edge is free to be present or absent), and one otherwise. Closing the vertical bits gives the matrix M on horizontal boundary masks. Closing 192 horizontal cells gives the required trace tr(M¹⁹²). This construction also applies when q = 0. Integer limb products, entrywise outward rounding and nonnegativity enclose each trace.

Write P(z) = a(z+z̄) + b(z²+z̄²) + czz̄ + d(z²z̄+zz̄²) + ez²z̄². The two lists of integer coefficients appear in `real_axis_cutoffs`. To test the negative ray take L = 0.04478 and sign = −1. To test the positive ray take L = 0.14301 and sign = +1. For each filter the code performs the following exact checks.

1. For every real y ≥ 0, P(1+y) ≥ P(1) > 0 and P(sign·(L+y)) ≥ P(sign·L) > 0. Expanding each polynomial in y gives positive rational coefficients.
2. Expand Σ |P(z)|² into mixed traces. For each grouped coefficient use the upper bound on the trace when the coefficient is positive and the lower bound when it is negative. The resulting upper bound B satisfies B − P(1)² < P(sign·L)².

The Perron point contributes at least P(1)² to the sum. Every other contribution is nonnegative, so any other real eigenvalue on the tested ray would contradict the strict inequality. This argument bounds every nonleading eigenvalue in the trial vector’s spectral measure, since that measure is supported on the real axis.

## From the spectrum to the entropy

Put b = 0.04478, c = 0.14301. Let X have the spectral probability distribution of R in the normalized trial vector. Its mean is θ and its variance is V. Throughout its support, (λ−X)(X+bt) and (λ−X)(ct−X) are nonnegative. Taking expectations gives

    t + vₗ/(u+bt) ≤ λ ≤ u + vᵤ/[t(1−c)].

For the bulk correction, the squared matching roots lie in [0,8]. The plane and cylinder have identical matching moments in the squared root through degree 2m−1, because a self-avoiding walk of length less than 2m cannot wrap around the cylinder. Writing the squared root as 4+4cos(φ) gives the integrand ½log(1+4+4cos(φ)) = log(2) + Re log(1+exp(iφ)/2). Summing the two absolute Chebyshev tails bounds the plane–cylinder difference by 2/[(2m)2^(2m−1)]. The verifier applies this correction in both directions after taking rationally bounded logarithms and dividing by 2m. It rounds both final endpoints outward to 125 decimal places. [Matching-measure representation](https://arxiv.org/abs/1405.6740) · [Cylinder error derivation](https://github.com/lefttosolve2/open-math-agents/pull/251469)

## Independent checks

A separate calculation on the self-avoiding-walk tree reproduced the published even moments through order 48 and extended them through order 64, obtaining the last moment 856589680942964068986953919. Integrating the degree-32 Chebyshev truncation in the squared root with tail at most 1/(33·2³²) gave [0.581700366372484352, 0.581700366386595301]. This check confirms the first ten rounded decimal places. The higher precision comes from the cylinder argument above. An independent enumeration of the vertical bit masks and unrounded integer powers of the resulting transverse matrices checked all eight added trace enclosures.
