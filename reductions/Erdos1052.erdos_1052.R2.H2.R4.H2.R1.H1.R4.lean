import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R4

-- A prime above c cannot occur twice in a positive integer passing the
-- marked test. Mark that prime and use two to the power of its valuation.
def H1 : Prop :=
  ∀ c x : ℕ, 0 < c → 0 < x →
    (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
        (∀ q, Nat.Prime q → 3 ≤ q →
          g q ≤ (if q = r then 2 else 1) * g (1+q)) →
        g x ≤ 2 * g c) →
    ∀ q : ℕ, q.Prime → c < q → 2 < q → ¬ q^2 ∣ x

-- Every prime divisor of this cyclotomic value is at least the index:
-- the exceptional divisor is the index itself, and the others have
-- multiplicative order 2*p for the base modulo the divisor.
def H2 : Prop :=
  ∀ k p q : ℕ, p.Prime → Odd p → q.Prime →
    q ∣ ((2^((2^k)*p) + 1) / (2^(2^k : ℕ) + 1)) → p ≤ q

-- The remaining finiteness problem concerns squarefree values only.
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ k : ℕ, {p : ℕ | p.Prime ∧ Odd p ∧
      let x := (2^((2^k)*p) + 1) / (2^(2^k : ℕ) + 1)
      Squarefree x ∧
      (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
        (∀ q, Nat.Prime q → 3 ≤ q → f q ≤ f (1+q)) →
        f x ≤ 2 * f c * x) ∧
      (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
        (∀ q, Nat.Prime q → 3 ≤ q →
          g q ≤ (if q = r then 2 else 1) * g (1+q)) →
        g x ≤ 2 * g c)}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1.H1 := by
  intro hmark horder hfree c hc hpow k
  apply ((Set.finite_Iic (max c 2)).union (hfree c hc hpow k)).subset
  intro p hp
  obtain ⟨hprime, hodd, hf, hg⟩ := hp
  by_cases hsmall : p ≤ max c 2
  · exact Or.inl hsmall
  right
  refine ⟨hprime, hodd, ?_, hf, hg⟩
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q hq hd
  rw [← sq] at hd
  have hdvd := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  have hpq := horder k p q hprime hodd hq hdvd
  have hpos : 0 < ((2^((2^k)*p) + 1) / (2^(2^k : ℕ) + 1)) := by
    apply Nat.div_pos _ (by positivity)
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ hodd.pos)) 1
  exact hmark c _ hc.pos hpos hg q hq (by omega) (by omega) hd

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R4
