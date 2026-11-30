import Mathlib

/-!
# Exponential sums over rings

Source: https://mathoverflow.net/questions/377333
Credit: @pankajarm

What is stated:
For any odd prime p, positive integer n, and integers a2, a1, a0 with p^n not
dividing a2, let v = padicValInt p a2 < n and write a2 = p^v * a2' with p not
dividing a2'. Then the quadratic exponential sum
  S = sum_{c in ZMod (p^n)} exp(2 * pi * i * (a2 * c^2 + a1 * c + a0) / p^n)
equals 0 if p^v does not divide a1; and if a1 = p^v * a1', then
  S = p^v * chi_{p^n}(a0) * chi_{p^{n-v}}(-a1'^2 * (4 * a2')^{-1}) *
      p^{(n-v)/2} * (if Even (n - v) then 1 else G(a2', p)),
where chi_q(x) = exp(2 * pi * i * x / q) is the standard additive character on
ZMod q and G(a, p) = sum_{x in ZMod p} chi_p(a * x^2) is the prime-modulus
quadratic Gauss sum (known in the prime case, e.g., Lidl-Niederreiter Thm 5.33).

Reading choices:
- We formalize the named primary case q = p^n explicitly highlighted by the
  asker (In particular for q = p^n for some prime p and n in N), for odd primes
  p and all n >= 1, and all quadratic polynomials f(x) = a2 * x^2 + a1 * x + a0
  with a2 != 0 in ZMod (p^n).
- The additive character chi on ZMod q is taken to be the standard canonical
  additive character chi_q(x) = exp(2 * pi * i * x.val / q).
- Since the asker notes that the prime case q = p is already known, the formula
  evaluates the prime-power sum explicitly in terms of p and the prime-modulus
  quadratic Gauss sum G(a2', p) (with no residual Gauss sum when n - v is even).

Asks left out:
The even prime p = 2 case, composite moduli q combining distinct primes via CRT,
and the literature reference request are left out.

How it is settled:
Proved in three steps: (1) factor out p^v = gcd(a2, p^n) by splitting the sum
modulo p^{n-v}, giving 0 when p^v does not divide a1 and p^v times a reduced
sum when p^v divides a1; (2) complete the square in ZMod (p^{n-v}) using the
invertibility of 2 * a2'; (3) establish the two-step recursion
G(a, p^{m+2}) = p * G(a, p^m) by splitting x = r + p^{m+1} * s and summing the
inner geometric series over s in Fin p.
-/

namespace OMA.S_mo_377333

/-- The standard additive character chi_q(x) = exp(2 * pi * i * x.val / q) on ZMod q. -/
noncomputable def stdChar (q : ℕ) (x : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (q : ℂ))

/-- The quadratic exponential sum sum_{c in ZMod q} chi_q(a2 * c^2 + a1 * c + a0). -/
noncomputable def quadExpSum (q : ℕ) [NeZero q] (a2 a1 a0 : ℤ) : ℂ :=
  ∑ c : ZMod q, stdChar q ((a2 : ZMod q) * c ^ 2 + (a1 : ZMod q) * c + (a0 : ZMod q))

/-- The pure quadratic Gauss sum G(a, q) = sum_{x in ZMod q} chi_q(a * x^2). -/
noncomputable def quadGaussSum (q : ℕ) [NeZero q] (a : ℤ) : ℂ :=
  ∑ x : ZMod q, stdChar q ((a : ZMod q) * x ^ 2)

theorem main :
    ∀ (p n : ℕ) [Fact p.Prime], p ≠ 2 → 1 ≤ n →
    ∀ (a2 a1 a0 : ℤ), ¬ ((p ^ n : ℤ) ∣ a2) →
      let v : ℕ := padicValInt p a2
      let a2' : ℤ := a2 / (p ^ v : ℤ)
      if ¬ ((p ^ v : ℤ) ∣ a1) then
        quadExpSum (p ^ n) a2 a1 a0 = 0
      else
        let a1' : ℤ := a1 / (p ^ v : ℤ)
        quadExpSum (p ^ n) a2 a1 a0 =
          ((p : ℂ) ^ v) *
          stdChar (p ^ n) (a0 : ZMod (p ^ n)) *
          stdChar (p ^ (n - v)) (-((a1' : ZMod (p ^ (n - v))) ^ 2) *
            ((4 * (a2' : ZMod (p ^ (n - v))))⁻¹)) *
          ((p : ℂ) ^ ((n - v) / 2)) *
          (if Even (n - v) then 1 else quadGaussSum p a2') := by
  sorry

end OMA.S_mo_377333
