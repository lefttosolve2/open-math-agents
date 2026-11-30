# Independent review of the signed fixed-modulus corollary

**PASS for the ordinary existential statements at the stated fixed
modulus.** This review reuses the previous independent Fourier
certificate as a bound premise. It does not recompute the sine
intervals or exhibit the unknown witness residues or degrees.

For each d dividing the odd squarefree M, C_d divides 1-x^M under
the convention C_1=1-x. Its quotient is a polynomial of degree
M-degree(C_d)<M. Thus the signed inverse sum in the author note has
at most M real rational coefficients. Evaluating at 1 leaves exactly
the d=1 term, with value M. At a primitive Mth root, all proper-divisor
terms vanish. Cancellation of the simple root in the d=M term gives
-mu(M) zeta^(M-1)/C'_M(zeta). Its magnitude is independent of that
Mobius sign, so the previously certified derivative bound implies
a value of magnitude greater than 30M.

The triangle inequality gives total coefficient absolute mass greater
than 30M. If P and N are its positive and negative masses, P-N=M
and P+N>30M imply P>31M/2 and N>29M/2. Since at most M coefficient
positions are available, some coefficient exceeds 31/2 and another
is less than -29/2. There is no inference that a coefficient at a
particular residue has either sign.

The constant coefficient is sum mu(d)/d=product(1-1/p), which lies
strictly between zero and one. At degree one the reciprocal coefficient
is mu(d), so the extra mu(d) makes the sum equal to sum 1/d=Z(M)<3.
Neither of these two residues can be an extreme witness. The witness
residues therefore satisfy 2<=r<=M-1.

Dividing the signed inverse polynomial by 1-x^M makes the inverse
sum periodic from degree zero. For n>M every C_d polynomial term
has vanished. The fixed-modulus even kernel is consequently
-t_(n mod M)/(6 Z(M)). For each witness r, exactly one of M+r and
2M+r is even, because M is odd. Both choices lie strictly between
M and 3M for the allowed residues. They yield precisely the two
opposite strict bounds displayed in the author note. The rational
normalization is positive, and the sign reversal in this last step
has been checked explicitly.

The checker binds the author inputs and the prior independent
Fourier receipt and implementation. It independently enumerates the
1,024 squarefree divisors to verify normalization, the two initial
coefficients, polynomial degree bounds and all rational inequalities.
It reads the actual recorded derivative enclosure, rather than only
assuming that a file with a familiar name contains the right bound.
The universal mass and parity arguments above establish the
existential claims; a coefficient search is neither performed nor
needed.

Every resulting witness degree exceeds M while the modulus omits
37. The complete canonical odd-prime cutoff is therefore absent.
These opposite signed values disprove the corresponding uniform
arbitrary-modulus bounds, but neither the source signed-mean
conjecture nor canonical coefficient positivity. No assertion of
new Lean or catalogue acceptance follows.
