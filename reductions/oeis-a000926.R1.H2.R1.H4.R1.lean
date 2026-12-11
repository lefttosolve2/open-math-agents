import OMAReductions.R_oeis_a000926_R1_H2_R1

/-!
An unequal factorization `n + 1 = u * v` with both factors at least three
produces the forbidden triple `1, u - 1, v - 1`, ordered by size. This proves
the prime, prime-square and twice-prime sieve for the surviving idoneal tail.
The `n + 1` test is recorded in OEIS A000926.
-/

namespace OMA.R_oeis_a000926_R1_H2_R1_H4_R1

open OMA.S_oeis_a000926

private theorem not_idoneal_of_ordered_factors {n u v : ℕ}
    (hu : 3 ≤ u) (huv : u < v) (hprod : n + 1 = u * v) : ¬ IsIdoneal n := by
  apply OMA.R_oeis_a000926_R1.not_idoneal_of_rep (a := 1) (b := u - 1) (c := v - 1)
    (by omega) (by omega) (by omega)
  have hu' : u - 1 + 1 = u := Nat.sub_add_cancel (by omega)
  have hv' : v - 1 + 1 = v := Nat.sub_add_cancel (by omega)
  have h : n + 1 = 1 * (u - 1) + (u - 1) * (v - 1) + (v - 1) * 1 + 1 := by
    calc
      n + 1 = u * v := hprod
      _ = (u - 1 + 1) * (v - 1 + 1) := by rw [hu', hv']
      _ = _ := by ring
  omega

private theorem equal_factors {n u v : ℕ} (hn : IsIdoneal n)
    (hu : 3 ≤ u) (hv : 3 ≤ v) (hprod : n + 1 = u * v) : u = v := by
  rcases lt_trichotomy u v with h | h | h
  · exact (not_idoneal_of_ordered_factors hu h hprod hn).elim
  · exact h
  · exact (not_idoneal_of_ordered_factors hv h (hprod.trans (Nat.mul_comm u v)) hn).elim

private theorem odd_composite_factors {m : ℕ} (hm : 1 < m) (hodd : m % 2 = 1)
    (hnp : ¬ m.Prime) : ∃ p q : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ q ∧ p % 2 = 1 ∧ m = p * q := by
  let p := m.minFac
  let q := m / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) hnp
  have hprod : m = p * q := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hmod : m % 2 = (p % 2 * (q % 2)) % 2 := by
    conv_lhs => rw [hprod]
    exact Nat.mul_mod p q 2
  have hoddp : p % 2 = 1 := by
    by_contra h
    have hz : p % 2 = 0 := by omega
    simp only [hz, Nat.zero_mul, Nat.zero_mod] at hmod
    omega
  exact ⟨p, q, hp, by have := hp.two_le; omega, hpq, hoddp, hprod⟩

/-- The tail in which `n + 1` is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ∉ knownIdoneal →
    ¬ (n % 3 = 2 ∧ 11 ≤ n) → ¬ (n % 4 = 3 ∧ 19 ≤ n) →
    ¬ (n % 5 = 4 ∧ 29 ≤ n) → ¬ (n % 5 = 1 ∧ 26 ≤ n) →
    (n + 1).Prime → ¬ IsIdoneal n

/-- The tail parametrized by an odd prime whose square is `n + 1`. -/
def H2 : Prop :=
  ∀ (n p : ℕ), 10000 < n → n ∉ knownIdoneal →
    ¬ (n % 3 = 2 ∧ 11 ≤ n) → ¬ (n % 4 = 3 ∧ 19 ≤ n) →
    ¬ (n % 5 = 4 ∧ 29 ≤ n) → ¬ (n % 5 = 1 ∧ 26 ≤ n) →
    p.Prime → n + 1 = p ^ 2 → ¬ IsIdoneal n

/-- The odd tail parametrized by a prime whose double is `n + 1`. -/
def H3 : Prop :=
  ∀ (n p : ℕ), 10000 < n → n ∉ knownIdoneal →
    ¬ (n % 3 = 2 ∧ 11 ≤ n) → ¬ (n % 4 = 3 ∧ 19 ≤ n) →
    ¬ (n % 5 = 4 ∧ 29 ≤ n) → ¬ (n % 5 = 1 ∧ 26 ≤ n) →
    p.Prime → n + 1 = 2 * p → ¬ IsIdoneal n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000926_R1_H2_R1.H4 := by
  intro hprime hsquare hdouble n hn hknown h3 h4 h5a h5b hid
  by_cases heven : n % 2 = 0
  · by_cases hp : (n + 1).Prime
    · exact hprime n hn hknown h3 h4 h5a h5b hp hid
    · obtain ⟨p, q, hpp, hp3, hpq, _, hprod⟩ :=
        odd_composite_factors (m := n + 1) (by omega) (by omega) hp
      have heq := equal_factors hid hp3 (hp3.trans hpq) hprod
      have hs : n + 1 = p ^ 2 := by simpa only [← heq, pow_two] using hprod
      exact hsquare n p hn hknown h3 h4 h5a h5b hpp hs hid
  · have hmod : n % 4 = 1 := by omega
    let m := (n + 1) / 2
    have hm : 1 < m := by dsimp [m]; omega
    have hm2 : n + 1 = 2 * m := by dsimp [m]; omega
    have hodd : m % 2 = 1 := by dsimp [m]; omega
    by_cases hp : m.Prime
    · exact hdouble n m hn hknown h3 h4 h5a h5b hp hm2 hid
    · obtain ⟨p, q, _, hp3, hpq, hop, hprod⟩ := odd_composite_factors hm hodd hp
      have hprod' : n + 1 = p * (2 * q) := by rw [hm2, hprod]; ring
      have heq := equal_factors hid hp3 (by omega) hprod'
      omega

end OMA.R_oeis_a000926_R1_H2_R1_H4_R1
