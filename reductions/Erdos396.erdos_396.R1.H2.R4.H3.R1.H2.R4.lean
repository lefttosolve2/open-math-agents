import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1

/-! A density reduction for runs of integers dividing their own central binomial coefficients. -/
namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R4

/-- On arbitrarily large initial intervals a positive proportion of windows
pass the one-carry test at every prime occurring exactly once in a member. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ D : ℕ, ∀ B : ℕ, ∃ N ≥ B, ∃ F : Finset ℕ,
    N < D * F.card ∧ ∀ a ∈ F, a < N ∧ ∀ j < K, ∀ p : ℕ, p.Prime →
      (a + 1 + j).factorization p = 1 →
      ∃ s ∈ Finset.Ico 1 (Nat.log p ((a + 1 + j) + (a + 1 + j)) + 1),
        p ^ s ≤ (a + 1 + j) % p ^ s + (a + 1 + j) % p ^ s

/-- Windows failing at a repeated prime factor have density zero.
For large primes the square divisors have a summable tail. For each fixed
prime the valuation has a geometric tail while the carry count grows in
probability. A finite union over the offsets preserves density zero. -/
def H2 : Prop :=
  ∀ K D : ℕ, ∃ B : ℕ, ∀ N ≥ B, ∃ E : Finset ℕ,
    D * E.card ≤ N ∧ ∀ a < N, a ∉ E → ∀ j < K, ∀ p : ℕ, p.Prime →
      2 ≤ (a + 1 + j).factorization p →
      (a + 1 + j).factorization p ≤ (a + 1 + j).centralBinom.factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1.H2 := by
  intro single repeated K
  obtain ⟨D, dense⟩ := single K
  obtain ⟨B, sparse⟩ := repeated K D
  obtain ⟨N, hN, F, many, good⟩ := dense B
  obtain ⟨E, few, outside⟩ := sparse N hN
  have intact : ∃ a ∈ F, a ∉ E := by
    by_contra! sub
    exact (not_lt_of_ge ((Nat.mul_le_mul_left D (Finset.card_le_card sub)).trans few)) many
  obtain ⟨a, ha, he⟩ := intact
  obtain ⟨inside, carries⟩ := good a ha
  refine ⟨a, ?_⟩
  intro j hj
  let n := a + 1 + j
  apply (Nat.factorization_le_iff_dvd (by dsimp [n]; omega : n ≠ 0)
    (Nat.centralBinom_ne_zero n)).1
  intro p
  by_cases hp : p.Prime
  · by_cases hr : 2 ≤ n.factorization p
    · exact outside a inside he j hj p hp hr
    · by_cases hz : n.factorization p = 0
      · simp [hz]
      · have hv : n.factorization p = 1 := by omega
        obtain ⟨s, hs, hc⟩ := carries j hj p hp hv
        change n.factorization p ≤ n.centralBinom.factorization p
        rw [hv, Nat.centralBinom_eq_two_mul_choose, two_mul,
          Nat.factorization_choose' hp (Nat.lt_add_one (Nat.log p (n + n)))]
        exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hc⟩⟩
  · simp [Nat.factorization_eq_zero_of_not_prime n hp]

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R4
