# Certified BCC trial bound for the Lieb–Oxford constant

Credit: @bigdegenenergy.

The endpoint computed here improves the exact lower record `1.4442` specified in the problem. The upper endpoint is the supplied audited bound `1.5338543774` (Physics Commons PC-591); this bundle does not re-prove or improve that upper bound. The gain is in the certified evaluation of the BCC trial, not a proof that BCC minimizes the energy.

## Trial probability measures and normalization

Use the lattice L = Z^3 union (Z^3 + (1/2,1/2,1/2)), with primitive basis (1,0,0), (0,1,0), (1/2,1/2,1/2). Its centered primitive parallelepiped Q has volume V = 1/2. Let A_n consist of lattice vectors with primitive coordinates in {0,...,n-1}^3, N = n^3, and let Omega_n be the union of Q+p over p in A_n. Let Omega'_n be the analogous union for coordinates in {-1,...,n}^3, so Omega_n+t is contained in Omega'_n for all t in Q, up to null boundaries.

Use the screened floating-crystal construction of Lewin, Lieb and Seiringer (*Floating Wigner crystal with no boundary charge fluctuations*), as follows. Draw t uniformly in Q. Put one particle at each p+t for p in A_n, and put M = (n+2)^3 - N independent uniform particles in Omega'_n minus (Omega_n+t). Then symmetrize the joint law. Write mu_t = sum_{p in A_n} delta_{p+t}, a_t = (1/V) 1_{Omega_n+t}, b = (1/V) 1_{Omega'_n}, and q_t = mu_t - a_t. The cloud density conditional on t is b-a_t, since that region has volume M V. Write a bar for the average in t. The one-body density is rho = b + bar(q), with bar(mu) = (1/V) 1_{Omega_n}. It equals 1/V on the union of the cells with primitive indices in {1,...,n-2}^3, is supported in Omega'_n, and is bounded by 2/V. Thus the integral of rho^(4/3) is N V^(-1/3) + O(n^2).

For the energy comparison use D(f,g) = (1/2) integral integral f(x) g(y) / |x-y| dx dy (also for point–density interactions), and let J_n be the energy of the N lattice points with negative background -(1/V) 1_{Omega_n}, excluding point self-energies. Translating points and background together gives the same J_n at every t. The conditional expected pair energy is the point–point energy plus 2 D(mu_t,b-a_t) plus (1-1/M) D(b-a_t,b-a_t). Replacing the last prefactor by 1 makes this at most J_n + 2 D(q_t,b) + D(b,b). Averaging and subtracting D(rho,rho) gives E_ind <= J_n - D(bar(q),bar(q)) <= J_n. Here bar(q) is a bounded, compactly supported signed density and the Coulomb form is nonnegative (for example, use the integral representation by positive-definite Gaussians). In particular, if e = lim J_n/N, the optimal constant satisfies C_LO >= -e V^(1/3) = -e / 2^(1/3).

## Limit and Ewald formula

A cell is the charge q = delta_0 - (1/V) 1_Q dx, with zero total charge and zero dipole. Its self energy omitting point self-interaction is finite. The mutual Coulomb energy of two such cells separated by R in L minus {0} is the integral of 1/|R+x-y| against dq(x)dq(y). For large |R| this is O(|R|^-5): expand the kernel through degree three in x-y, and in every monomial at least one of x and y has degree zero or one, which kills that term after integration. The remainder is bounded using fourth derivatives of the Coulomb kernel and bounded support. This bound is summable on L. For each fixed R the count of ordered pairs of cells at separation R divided by N tends to 1 and is at most 1. Dominated convergence gives e as the cell self energy plus half the sum of all mutual cell energies.

For an Ewald parameter alpha > 0, split the Coulomb kernel as s(r) + ell(r), where s(r) = erfc(alpha r)/r and ell(r) = erf(alpha r)/r with ell(0) = 2 alpha/sqrt(pi). In the short-range cell sum, the translates of Q tile space. The point-background and background-background pieces therefore combine to -(1/(2V)) integral s = -pi/(2 V alpha^2), where the last integral follows by integrating 4 pi r erfc(alpha r) over r >= 0. The point-point piece is half the sum of s(|R|) over nonzero R.

For the long-range sum let F(z) be the integral of ell(|z+x-y|) against dq(x)dq(y). It is continuous and O(|z|^-5) by the same moment cancellations (ell differs from Coulomb by a Gaussian-decaying short-range term away from the origin). With Fourier convention exp(-i k dot x), its transform for k nonzero is

```
F_hat(k) = |q_hat(k)|^2 (4 pi/|k|^2) exp(-|k|^2/(4 alpha^2)).
```

Indeed, write ell(r) = (2/sqrt(pi)) integral from 0 to alpha of exp(-u^2 r^2) du and use the Gaussian Fourier transform. In the inverse Fourier integral the absolute integral over k of u^(-3) exp(-|k|^2/(4u^2)) is constant in u, and q_hat is bounded, so exchange of integrals is justified. At k=0 the transform has continuous value zero because q_hat(k)=O(|k|^2). The periodization of F over L converges uniformly on compact sets and has Fourier coefficients F_hat(k)/V on the angular reciprocal lattice L*. Those coefficients are absolutely summable, so its value at zero is their sum. The integral of exp(-i k dot x) over Q vanishes at every nonzero k in L*, by integrating along a primitive coordinate with nonzero integer frequency, so q_hat(k)=1 there. Finally subtract ell(0)/2 from the long-range energy to remove the point self-interaction. The resulting formula is

```
e = (1/2) sum_{R in L, R != 0} erfc(alpha |R|)/|R|
    + (2 pi/V) sum_{k in L*, k != 0} exp(-|k|^2/(4 alpha^2))/|k|^2
    - alpha/sqrt(pi) - pi/(2 V alpha^2).
```

With alpha=2 the doubled direct coordinates n=2R have all entries of the same parity. A reciprocal vector is k=2 pi m with integer m and even sum of entries, by the primitive basis. Thus `run.py` computes `e = real/2 + reciprocal/pi - 2/sqrt(pi) - pi/4`, where the summands of `real` are `2 erfc(sqrt(d))/sqrt(d)` with d=|n|^2, and those of `reciprocal` are `exp(-pi^2 d/4)/d` with d=|m|^2.

## Exact endpoint arithmetic and tails

The direct sum is enumerated by squared norm in the cube |n|_infinity <= 10, and the reciprocal sum in |m|_infinity <= 7. For r >= 1, the defining Gaussian integral gives erfc(2r)/r <= exp(-4r^2)/(2 sqrt(pi) r^2) <= exp(-4r^2). This bounds the omitted direct terms by 2^(-|n|^2), using exp(1)>2. It also bounds the direct terms inside the cube with d>128 by 2^(-d), which are enclosed individually rather than evaluated by series. For the reciprocal terms the code certifies pi>3, so exp(-pi^2 d/4)/d <= 2^(-2d) for integer d>=1. To majorize either omitted tail, for integer a>=1 the full one-dimensional sum of 2^(-a j^2) is at most 3, and the sum over |j|>=h is at most 4 times 2^(-a h^2) for h>=1. These follow by geometric comparison, using j^2>=j for j>=1 and (h+s)^2>=h^2+s for s>=0. A union bound over the three coordinates gives 108 times 2^(-a h^2), used with (a,h)=(1,11) and (2,8). All tails are given lower endpoint zero.

Arithmetic uses exact fractions and integer endpoints on a 2^(-512) grid. Products take the extrema of the four endpoint products and round outward; division uses an outward reciprocal of a positive interval. Square roots use integer square roots, and the cube root of two is bracketed by integer bisection. Pi uses Machin's identity pi=16 atan(1/5)-4 atan(1/239) and adjacent alternating-series sums. For the direct terms with d<=128, integrate the exponential series to obtain erf(sqrt(d)) as 2 sqrt(d)/sqrt(pi) times the series with terms (-d)^j/[j!(2j+1)]. The exact rational partial sums through degrees 512 and 513 bracket its value because the series tail has decreasing absolute terms there. For exp(-t), first evaluate the alternating exponential series at t/1024 in [0,1] using adjacent degrees 100 and 101 with outward interval operations, then square ten times. The final lower endpoint is the certified lower endpoint of -e/2^(1/3) rounded down to 30 decimal places. No floating-point rounding or precomputed lattice sum is used.

Run with `python3 run.py` from any working directory; it needs only the standard library. The work is two small three-dimensional enumerations and short series per distinct squared norm, taking under a few seconds on one CPU with negligible memory relative to the sandbox limit. Progress goes to stderr; stdout contains only the final interval JSON.
