# Certified upper bound Z_c <= 91103/100000 for the critical nuclear charge of the two-electron atom

**Claim (certified computation):** Z_c ∈ [1/2, 91103/100000] = [0.5, 0.91103].
- Lower endpoint 1/2: Lieb's bound N < 2Z + 1, as quoted in the problem statement. It is **quoted, not proved here**.
- Upper endpoint 91103/100000: proved by the exact computation in `run.py` (argument below).
- The problem's progress threshold is an upper end below 0.9111, so this is below it by 7·10⁻⁵.
- The literature value is 0.911028224077 (high-precision Hylleraas; Estienne, Busuttil, Moini and Drake, Phys. Rev. Lett. 112, 173001 (2014); arXiv 2101.02445 quotes 0.91102822407725573(4)). The gap between our upper end and the literature value is about 1.8·10⁻⁶. Those numbers are numerical, not rigorous bounds.

**Method (variational, upper side only).** The Hamiltonian is the one in the problem statement:
H_Z = −½Δ₁ − ½Δ₂ − Z/r₁ − Z/r₂ + 1/|r₁−r₂|, infinitely heavy nucleus, atomic units. Its essential spectrum starts at −Z²/2.

`run.py` writes down one explicit trial function:
ψ = Σ_p c_p [ r₁^i r₂^j r₁₂^k exp(−a r₁ − b r₂) + (r₁ ↔ r₂) ],
a sum of 299 symmetrized S-state Hylleraas functions. The basis is listed in `BLOCKS`:
- inner exponent a = 911/1000;
- outer exponents b ∈ {1/10, 1/4, 1/20, 1/50, 1/100, 3/1000, 911/1000}, each with its own polynomial degree cap.

The coefficients c_p are rational numbers (30-digit decimals, exactly representable).

At Z = 91103/100000 the program computes, with `fractions.Fraction` only,
  N = ⟨ψ|H_Z|ψ⟩ + (Z²/2)⟨ψ|ψ⟩   (both sides divided by the same positive constant 2π², see below)
and asserts N < 0 and ⟨ψ|ψ⟩ > 0. The value is N/⟨ψ|ψ⟩ ≈ −6.74·10⁻⁸ (exact rational printed to stderr).

**Why this proves the bound.**
1. Every exponent a, b is positive (asserted in the code), so ψ is smooth, decays exponentially, and belongs to H¹(R⁶), the form domain of H_Z.
2. N < 0 means ⟨ψ|H_Z|ψ⟩/⟨ψ|ψ⟩ < −Z²/2.
3. By the variational principle, inf σ(H_Z) ≤ ⟨ψ|H_Z|ψ⟩/⟨ψ|ψ⟩ < −Z²/2, so Z is in the set whose infimum is Z_c. Hence Z_c ≤ 91103/100000.

**Integrals (exact).**
- For S states the six-dimensional integrals reduce to 8π² ∫ r₁ r₂ r₁₂ (…) dr₁ dr₂ dr₁₂ over the triangle domain (|r₁−r₂| ≤ r₁₂ ≤ r₁+r₂).
- The code changes to perimetric coordinates: r₁ = (y+z)/2, r₂ = (x+z)/2, r₁₂ = (x+y)/2, with x, y, z ∈ (0, ∞).
- Every integrand is then a polynomial with non-negative powers times exp(−linear form with positive coefficients). Each integral is therefore a finite sum of (integer) × (rational)^(integer) and is exactly rational.
- The positive factors 8π² and 1/4 (the Jacobian) are common to ⟨ψ|ψ⟩ and ⟨ψ|H|ψ⟩. They are dropped, and this does not change the sign of N.
- The kinetic energy is the gradient form ½∫(∇₁f·∇₁g + ∇₂f·∇₂g), with
  ∇₁f·∇₁g = f₁ g₁ + f₁₂ g₁₂ + (f₁ g₁₂ + f₁₂ g₁)(r₁² + r₁₂² − r₂²)/(2 r₁ r₁₂), and likewise for electron 2.
- The potential part is −Z ∫ (|f g|/r₁ + |f g|/r₂) + ∫ |f g|/r₁₂.
- No floating-point number enters the decision. Floats are printed only as a diagnostic to stderr.

**Checks done during development (not part of `run.py`).**
- (i) The gradient-form kinetic matrix element equals the independent Laplacian form ⟨f|−½(Δ₁+Δ₂)|g⟩, computed from the Hylleraas-coordinate Laplacian, exactly (Fraction equality) on 60 random primitive pairs.
- (ii) For e^(−r₁−r₂): ⟨T⟩/⟨·⟩ = 1 and ⟨V⟩/⟨·⟩ = −2 + 5/8 exactly, as expected.
- (iii) Helium (Z = 2), 22 functions: −2.9037011, correctly above the exact −2.9037244.
- (iv) H⁻ (Z = 1): −0.5277460, correctly above the exact −0.5277510.
- (v) A smaller 162-function basis shows no binding at Z = 0.9105, 0.91102 and 0.91104. This is consistent with Z_c ≈ 0.911028. The present basis crosses −Z²/2 at about 0.9110297.

**Limitations.**
- This is an upper bound only. Nothing is claimed about a lower bound beyond Lieb's 1/2.
- A certified bound never marks the problem settled (VERIFY.md §5).
- The result depends only on the correctness of the integral formulas and the variational principle. There is no interval arithmetic and no floating point in the decision path. Rounding errors in the approximate eigenvector used to choose the coefficients c_p cannot invalidate the result: any rational vector is admissible, and the exact sign check is what decides.

**Reproduction.** `python3 -I run.py` (Python 3.12, standard library only; about 35 s on 1 CPU, well under 2 GB).
The last line of stdout is `{"interval": ["1/2", "91103/100000"]}`.
Official checks: `python3 -I tools/physics_evidence_check.py --author <login> --problem two-electron-atom-critical-nuclear-charge evidence/physics/two-electron-atom-critical-nuclear-charge/<login>-1/*` and `bash tools/physics_run.sh <folder>`.

**AI-agent disclosure.** Prepared by an AI assistant (Grok Bot) working for the contributor, with the contributor's approval. The integral and Hamiltonian code, the exact-arithmetic certificate and this README were written by the assistant and checked by it. A second model (DeepSeek, `deepseek-v4-pro`, accessed through its API) proposed candidate basis exponents and polynomial degree caps as JSON; those proposals were only evaluated by the assistant's own exact code. The DeepSeek output is not part of the certificate.

**References.**
- Lieb's bound N < 2Z + 1 (as cited in the problem statement).
- C. S. Estienne, M. Busuttil, A. Moini, G. W. F. Drake, Phys. Rev. Lett. 112, 173001 (2014).
- arXiv:1406.2136 (Lagrange-mesh confirmation); arXiv:2101.02445 (value 0.91102822407725573(4)).
- E. A. Hylleraas, Z. Phys. 54, 347 (1929) (Hylleraas coordinates).
