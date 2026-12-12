import OMAStatements.S_mse_2148523

/-!
# mse-2148523, R1: split by the number of factors

Target: if n! = a (a+1) ... (a+k-1) with a > n and k >= 2 factors, then n = 6
(equivalently, the non-trivial case of a! b! = c!, Suranyi's conjecture; see Erdos-Graham,
Old and New Problems and Results in Combinatorial Number Theory, and Guy, UPINT B23).

This reduction separates the three structurally different regimes:

* H1 (two factors). For k = 2 the equation a (a+1) = n! is the same as
  (2a+1)^2 = 4 n! + 1, a Brocard-Ramanujan type equation x^2 = 4 n! + 1 (cf. Berndt-Galway,
  On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2). The proof below checks that
  a > n forces n > 3, so H1 only asks that 4 n! + 1 is never a square for n > 3
  (the solutions n = 2, 3 are exactly the ones excluded by a > n).
* H2 (three factors). For k = 3, with m = a + 1, the equation is m^3 - m = n!; H2 asks that
  m^3 = n! + m with m >= n + 2 forces n = 6 (the known solution 9^3 - 9 = 720 = 6!).
* H3 (four or more factors) asks that no such representation exists at all.

main performs the algebraic translations and the small-case analysis.
-/

namespace OMA.R_mse_2148523_R1

/-- Two factors: 4 n! + 1 is not a perfect square once n > 3. -/
def H1 : Prop := ∀ n x : ℕ, 3 < n → x ^ 2 = 4 * n.factorial + 1 → False

/-- Three factors: m^3 - m = n! with m >= n + 2 only for n = 6 (m = 9). -/
def H2 : Prop := ∀ n m : ℕ, n + 2 ≤ m → m ^ 3 = n.factorial + m → n = 6

/-- Four or more factors: n! is never a product of at least four consecutive integers
all larger than n. -/
def H3 : Prop := ∀ n a k : ℕ, n < a → 4 ≤ k →
  ∏ i ∈ Finset.range k, (a + i) = n.factorial → False

/-- If a (a+1) = n! with a > n, then n > 3. -/
theorem two_factor_big (n a : ℕ) (hna : n < a) (h : a * (a + 1) = n.factorial) :
    3 < n := by
  by_contra hn'
  have hn : n ≤ 3 := Nat.le_of_not_lt hn'
  have h6 : n.factorial ≤ 6 := (Nat.factorial_le hn).trans (by decide)
  rcases le_or_gt 3 a with ha | ha
  · nlinarith
  · have hn1 : n ≤ 1 := by omega
    have h1 : n.factorial ≤ 1 := (Nat.factorial_le hn1).trans (by decide)
    nlinarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_2148523.main := by
  intro h1 h2 h3 n a k hna hk hprod
  rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | hk4
  · exfalso
    have e : ∏ i ∈ Finset.range 2, (a + i) = a * (a + 1) := by
      simp [Finset.prod_range_succ]
    rw [e] at hprod
    exact h1 n (2 * a + 1) (two_factor_big n a hna hprod) (by rw [← hprod]; ring)
  · have e : ∏ i ∈ Finset.range 3, (a + i) = a * (a + 1) * (a + 2) := by
      simp [Finset.prod_range_succ]
    rw [e] at hprod
    exact h2 n (a + 1) (by omega) (by rw [← hprod]; ring)
  · exact (h3 n a k hna hk4 hprod).elim

end OMA.R_mse_2148523_R1
