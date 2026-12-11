# Certified upper bound for the spin-2 Haldane gap

**Claim.** For $H_L=\sum_{i\in\mathbb Z/L\mathbb Z}\mathbf S_i\cdot\mathbf S_{i+1}$ with spin 2
($\mathbf S_i^2=6$), $J=1$, distinct eigenvalues $E_0(L)<E_1(L)$ and
$\Delta=\liminf_{L\ \mathrm{even}}\Delta(L)$, this program certifies

$$\Delta \in [0,\ 0.545570].$$

Nothing is claimed below 0 (the lower end is the trivial one: $\Delta\ge0$ because $E_1>E_0$).
The numerical value of the gap is about $0.0876$, so this is a rigorous but far from sharp upper
end: it does **not** prove Haldane's conjecture for spin 2, and no positive lower end is claimed.

## The reduction

1. **One finite ring suffices.** $\Delta=\liminf$, so $\Delta\le\Delta(8)$: no limit is taken.
   Every statement below is about the fixed ring $L=8$.

2. **The $S^z=0$ sector is enough.** $H_8$ commutes with $S^z_{\rm tot}$ and with $SU(2)$. Each
   irreducible component of $H_8$ carries an integer total spin (a sum of eight integer spins),
   so it contains a vector with $S^z=0$; hence every distinct eigenvalue of $H_8$ already occurs
   in the $S^z=0$ sector. That sector has dimension 38165 (all $(m_1,\dots,m_8)\in\{-2,\dots,2\}^8$
   with $\sum m_i=0$). Its lowest eigenvalue is simple by Perron–Frobenius (step 4 below), so the
   two lowest eigenvalues of the sector are exactly $E_0(8)<E_1(8)$ — in particular the second
   one is the second *distinct* eigenvalue, as the statement requires.

3. **An integer matrix with the same spectrum.** Put $w(\sigma)=\prod_i\binom{4}{2+m_i}$ and
   $D=\operatorname{diag}(\sqrt w)$, and let $A=D^{-1}(2H)D$. A bond move raises $m_i$ (factor
   $\sqrt{(2-m)(3+m)}$) and lowers $m_j$ (factor $\sqrt{(2+m)(3-m)}$); the diagonal scaling
   contributes $\sqrt{w_{m+1}/w_m}=\sqrt{(2-m)/(3+m)}$ and
   $\sqrt{w_{m-1}/w_m}=\sqrt{(2+m)/(3-m)}$. The products are the integers $(2-m_i)(2+m_j)$ and
   $(2+m_i)(2-m_j)$, and the diagonal is $2m_im_j$, so $A$ is an integer matrix. Since $A$ is
   similar to $2H$, its eigenvalues are $2E$; its eigenvectors are $x=a/\sqrt w$ with $a$ an
   eigenvector of $2H$.

4. **Lower end: Collatz–Wielandt.** $\Omega(\sigma)=(-1)^{\sum_i i\,m_i}$ flips the sign of every
   off-diagonal entry of $A$ (a bond move changes $\sum_i i\,m_i$ by an odd number), so
   $A'=\Omega A\Omega$ has off-diagonal entries $\le0$ and the same spectrum. With $c\ge\max_i
   A'_{ii}$ the matrix $cI-A'$ is entrywise nonnegative and irreducible (the exchange graph on
   $S^z=0$ configurations is connected), and Perron–Frobenius plus Collatz–Wielandt give, for
   **any** rational $x>0$,
   $\min_i (A'x)_i/x_i\le\lambda_{\min}(A')=2E_0(8)$.
   This also proves the simplicity of the lowest eigenvalue used in step 2.

5. **Upper end: a 2-dimensional min–max.** Courant–Fischer gives
   $\lambda_2(2H)=\min_{\dim W=2}\max_{0\ne v\in W}\langle v,2Hv\rangle/\langle v,v\rangle$.
   For the explicit rational subspace spanned by $a_i=Dx_i$ $(i=1,2)$ that largest quotient is
   the largest generalised eigenvalue of the $2\times2$ integer pencil
   $A_{ij}=x_i^{\mathsf T}D^2A'x_j=a_i^{\mathsf T}(2H)a_j$, $B_{ij}=x_i^{\mathsf T}D^2x_j$,
   which is enclosed from above by a rational using an integer square root. Hence
   $2E_1(8)\le$ that bound.

6. **Conclusion.** $\Delta\le\Delta(8)\le(\lambda_2^{\rm upper}-\lambda_{\min}^{\rm lower})/2$,
   the last number being computed exactly and rounded **up**.

## Error analysis

* The trial vectors $x_1,x_2$ come from a double-precision Lanczos run on $2H$ (100 steps,
  deflation-free, followed by inverse iteration on the tridiagonal) and are then rounded to
  integer vectors with a dynamic range of $2^{40}$. **No inequality depends on that precision:**
  Collatz–Wielandt and the min–max both hold for arbitrary rational vectors, so any rounding can
  only make the bound weaker, never wrong.
* Every quantity in the certificate — $(A'x)_i$, the six pencil entries, the quadratic
  coefficients, the discriminant, the square-root bound, the final difference — is computed in
  exact integer or `fractions.Fraction` arithmetic. The square root
  $\sqrt{\text{disc}}$ is bounded above by $(\lfloor\sqrt{\text{disc}\cdot 4^{80}}\rfloor+2)/2^{80}$,
  which is exact integer arithmetic; the final bound is rounded up to 10 decimal places by an
  exact ceiling division.
* The printed interval is $[0,0.5455693187]$; `claim.json` claims $[0,0.545570]$, a margin of
  $7\cdot10^{-7}$ for the last bits of the floating-point trial vectors on a different machine.
  The run is deterministic (fixed seed, fixed iteration counts) and takes about 12 s and a few
  hundred MB on one core.
* `run.py` contains two self-tests whose values are known in closed form and are asserted before
  the real computation: $L=2$ reproduces $2E_0=-24$, $2E_1=-20$ (the two-site spectrum is
  $E=S(S+1)-12$, $S=0,\dots,4$, so $\Delta(2)=2$), and $L=4$ gives $\Delta(4)=1$ exactly. These
  check the weights, the sign rotation, the Collatz–Wielandt step and the pencil.

## What this is not

The bound is a rigorous upper end only. It says nothing about $\Delta>0$, it does not reprove
the spin-1 theorem, and it is a finite-size bound: $\Delta(8)\approx0.5456$ is much larger than
the numerically estimated $\Delta\approx0.0876$ (Wang–Qin–Yu, arXiv:cond-mat/9903035;
Nakano–Sakai, arXiv:1809.01393). Sharper bounds need larger rings (the $S^z=0$ sectors grow like
$5^L/\sqrt{8\pi L/3}$), which is out of reach for exact integer certificates here.

Files: `run.py` (computation and certificate), `claim.json` (the claimed interval), this README.
No network, no files read, standard library only.
