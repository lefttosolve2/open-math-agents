# Critical nuclear charge of the two-electron atom: Z_c ≥ 53/100

**Problem:** `two-electron-atom-critical-nuclear-charge`
**Claim:** Z_c ∈ [53/100, 1]. The new content is the rigorous lower bound
**Z_c ≥ 0.53**, beating the stated progress threshold (a rigorous lower
bound a > 1/2). The upper end 1 is the standard one-sided completion
(the hydrogen anion H⁻ at Z = 1 is bound; Bethe 1929, see e.g. Lieb–Seiringer,
*The Stability of Matter in Quantum Mechanics*, Ch. 12).

The proof is an explicit positive supersolution plus an exact
integer interval-arithmetic certificate (`run.py`, Python standard library
only, deterministic, no network, about 2¾ minutes).

## 1. Setup and reduction

In atomic units, infinite nuclear mass,

  H_Z = −Δ₁/2 − Δ₂/2 − Z/r₁ − Z/r₂ + 1/r₁₂   on L²(R⁶),

whose essential spectrum starts at −Z²/2 (HVZ theorem). "Binding" means
inf spec H_Z < −Z²/2. We show inf spec H_Z ≥ −Z²/2 for Z = 53/100; §4 then
gives the same for every Z ≤ 53/100 by scaling, so Z_c ≥ 53/100.

Two reductions, both one-way and elementary:

1. **Triangle inequality.** r₁₂ ≤ r₁ + r₂, hence 1/r₁₂ ≥ 1/(r₁+r₂), and it
   suffices to prove the bound for the operator with repulsion 1/(r₁+r₂).
   This covers *all* symmetry sectors and angular momenta; no singlet or
   s-wave reduction of the original problem is used.
2. **Supersolution / ground-state transform.** Let x = r₁, y = r₂ and let
   Φ(x,y) > 0 be smooth for x,y > 0. Write L for the reduced operator at
   threshold energy, acting on functions of (x,y) with the 3-D radial
   Laplacians:
     LΦ = (−∂ₓₓ/2 − ∂ₓ/x − ∂_yy/2 − ∂_y/y − Z/x − Z/y + 1/(x+y) + Z²/2) Φ.
   If LΦ > 0 for all x,y > 0, then the reduced operator plus Z²/2 is
   nonnegative. Indeed, for ψ ∈ C_c^∞(R⁶ minus the two axes
   {x₁=0} ∪ {x₂=0}) and u = ψ/Φ, integration by parts (the usual
   ground-state transform; Φ depends only on r₁,r₂ and is smooth and
   positive on the support of ψ) gives
     ⟨ψ, (−Δ₁/2−Δ₂/2 −Z/r₁−Z/r₂ +1/(r₁+r₂) +Z²/2) ψ⟩
       = ∫ Φ²|∇u|²/2 + ∫ (LΦ/Φ)|ψ|²  ≥ 0.
   Such ψ are dense in H¹(R⁶) (the axes have codimension 3, hence zero
   H¹-capacity), and the Coulomb form is H¹-continuous (Kato), so the
   inequality extends to the form domain. Combined with step 1,
   H_Z + Z²/2 ≥ 0 as a form.

So everything is reduced to exhibiting Φ and certifying LΦ > 0 on
(0,∞)².

## 2. The supersolution

Φ is a symmetric sum of 13 separable terms with positive rational
coefficients, Φ = Σ c (f(x)g(y) + f(y)g(x)), where each 1-D factor is
either exp(−a r) or (1 + r/d)^(−p). The full exact list (exponents as
Fractions, coefficients as exact decimals) is the table `TERMS` in
`run.py`. The structurally important term is the channel term
0.228380142683 · (e^(−Zx) + e^(−Zy)): exp(−Z r) is the exact 1-D threshold
solution, which is what makes the tails at infinity certifiable in closed
form (§3). The coefficients were found by linear programming (LΦ is linear
in the coefficients; constraints were imposed on grids in the coordinates
of §3, including the axis and the limits at infinity), then rounded to
12 decimals. The certificate does not depend on how they were found:
`run.py` re-proves positivity for the rounded exact values from scratch.

Φ > 0 is obvious (positive coefficients, positive factors).

## 3. The certificate

By symmetry assume x ≤ y. For a separable term f(x)g(y) write
A_f(r) = r·(−f″(r)/2 − f′(r)/r), so that
  L(fg) = A_f(x)g(y)/x + f(x)A_g(y)/y + (Z²/2 − Z/x − Z/y + 1/(x+y)) f(x)g(y),
with the closed forms used in the code:
  f = e^(−a r):        A_f = f·(a − a²r/2);
  f = (1+r/d)^(−p):    A_f = f·(p/(r+d) − p(p+1)r/(2(r+d)²)).

Four domains, each with a scaling that is positive in the interior and
extends continuously to the closed domain (so a positive interval lower
bound on the closed domain gives LΦ > 0 inside):

- **Core:** y ≤ 8, t = x/y ∈ [0,1]. Certify
  G = xy(x+y)LΦ/y² = Σ c[ (t+1)A_f g + t(t+1) f A_g
      + (t(t+1)yZ²/2 − Z(t+1) − Zt(t+1) + t) fg ].
- **Mid:** 8 ≤ y ≤ 64, x ∈ [0,64], v = 1/y. Certify S₁ = x(1+x/y)LΦ:
  with w = 1+xv, each term is
  wA_f g + xwv f A_g + (xwZ²/2 − Zw − Zxwv + xv) fg.
- **Strip tail:** y ≥ 64, x ∈ [0,64]. Certify S₁/v, v ∈ [0,1/64].
  The outer-constant channel term is exact: since exp(−Zx) solves the
  1-D threshold equation, its contribution to S₁ is exactly
  x v (1 − Z(1+xv)) e^(−Zx), i.e. x(1−Z(1+xv))e^(−Zx) after dividing by v.
  Every other outer factor satisfies: g(1/v)/v and A_g(1/v) are enclosed
  in closed form (powers: g/v = v^(p−1)d^p/(1+dv)^p; exponentials:
  y e^(−a y) and A_g with the monotone tail bounds asserted in the code,
  valid because a·y ≥ 2 on the box touching v = 0).
- **Both large:** x,y ≥ 64, u = 1/x, v = 1/y. Certify xy·LΦ. Non-channel
  terms are A_f·(g/v) + (f/u)·A_g + (Z²/2 − Zu − Zv + uv/(u+v))(f/u)(g/v).
  The two channel terms are exactly
  c[ x e^(−Zx)·((1−Z)u − Zv)/(u+v) + y e^(−Zy)·((1−Z)v − Zu)/(u+v) ],
  and each fraction lies in [−Z, 1−Z], which is the enclosure used.

These cover x ≤ y: y ≤ 8 (core); 8 ≤ y ≤ 64 with x ≤ 64 (mid);
y ≥ 64 with x ≤ 64 (strip); x ≥ 64, hence y ≥ 64 (both).

**Arithmetic.** All interval arithmetic is exact integer arithmetic:
fixed-point intervals with scale 2^55, outward rounding in every
operation (add/sub/mul/div/power), box coordinates and constants as
`Fraction`s converted outward. exp(−t) comes from a rigorously enclosed
table (step 1/4096, t ∈ [0,48]): exp(−1/4096) by Taylor series with an
explicit remainder bound, then outward-rounded interval recurrence;
lookup rounds t outward to the grid, and t beyond the table is enclosed
by [0, table end]. Branch-and-bound subdivides a box until the interval
lower bound is > 0; the script raises if a box ever becomes tiny without
resolving (it does not).

**Output of the verification run** (this machine, 2m41s wall):

```
core  t in [0,1], y in [0,8]: 67126 boxes, all lower bounds > 0  (111.6s)
mid   x in [0,64], y in [8,64]: 27304 boxes, all lower bounds > 0  (47.8s)
strip x in [0,64], y >= 64 (S1/v): 374 boxes, all lower bounds > 0  (0.8s)
both  x,y >= 64 (xy L): 36 boxes, all lower bounds > 0  (0.1s)
TOTAL 94840 boxes; L Phi > 0 on all domains; Z = 53/100
{"interval": ["53/100", "1"]}
```

## 4. From Z = 53/100 to Z_c ≥ 53/100

Dilation x ↦ x/Z shows H_Z is unitarily equivalent to
Z²[ −Δ₁/2−Δ₂/2 −1/r₁−1/r₂ + (1/Z)/r₁₂ ], with threshold −Z²/2. For
Z ≤ 53/100 the repulsion coefficient 1/Z is at least 100/53, so the
bracketed operator is at least the one at Z = 53/100, whose infimum is
≥ −1/2 by §§1–3. Hence no Z ≤ 53/100 binds two electrons, i.e.
Z_c ≥ 53/100 = 0.53 > 1/2.

## 5. Context and citations

- E. H. Lieb, *Bound on the maximum negative ionization of atoms and
  molecules*, Phys. Rev. A 29 (1984) 3018–3028: N_c < 2Z+1, which for
  N = 2 is exactly Z_c > 1/2 — the threshold this result improves on.
- P. T. Nam, *New bounds on the maximum ionization of atoms*, Commun.
  Math. Phys. 312 (2012) 427–445 (N_c < 1.22Z + 3Z^{1/3}), and
  D. Hundertmark, N. Pattakos, M. R. Schulz, *On the excess charge
  problem of atoms*, arXiv:2504.18487 (2025): explicit but asymptotic in
  character; evaluated at N = 2, Z ≈ 0.5–0.6 the Z^{1/3} terms are far too
  large (and the 2025 bounds are stated for Z ≥ 2 or Z ≥ 4), so they do
  not imply Z_c > 1/2. A system-specific certificate is needed, which is
  what is supplied here.
- M. Hoffmann-Ostenhof, T. Hoffmann-Ostenhof, B. Simon, *A multiparticle
  Coulomb system with bound state at threshold*, J. Phys. A 16 (1983)
  1125–1131: the critical coupling and threshold bound state.
- B. Estienne et al., *Critical nuclear charge for two-electron atoms*,
  Phys. Rev. Lett. 112 (2014) 173001: numerical Z_c ≈ 0.9110282241
  (context only; not used).
- Ground-state transform / supersolution criterion: e.g. M. Allegretto,
  Pacific J. Math. 55 (1974); Y. Pinchover's reviews of criticality
  theory. Only the elementary direction is used, proved inline in §1.

## 6. Honest scope

0.53 is well below the numerical 0.911028…; the loss comes mostly from
1/r₁₂ ≥ 1/(r₁+r₂) (that radial model's own critical charge is roughly
0.65 numerically) and from the separable positive dictionary. The claim
is exactly what is certified: a rigorous, reproducible Z_c ≥ 53/100.
Nothing here is a variational upper bound, and no site scripts were run.
